// ============================================================================
//  ROB RUN - single-file external : ESP + Silent Aim + Aimbot + Overlay Menu
// ============================================================================
#include <windows.h>
#include <tlhelp32.h>
#include <d3d11.h>
#include <dxgi.h>
#include <cfloat>
#include <cstdlib>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
#include <mutex>
#include "imgui.h"
#include "imgui_impl_win32.h"
#include "imgui_impl_dx11.h"

#pragma comment(lib, "d3d11.lib")
#pragma comment(lib, "dxgi.lib")
#pragma comment(lib, "dwmapi.lib")

struct Vec3 { float x, y, z; };
struct Quat { float x, y, z, w; };
static inline Vec3  operator-(Vec3 a, Vec3 b) { return { a.x - b.x, a.y - b.y, a.z - b.z }; }
static inline float dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static inline float len(Vec3 a) { return sqrtf(dot(a, a)); }
static inline Vec3  rotq(Quat q, Vec3 v) {
    Vec3 u{ q.x, q.y, q.z };
    Vec3 t{ 2.f * (u.y * v.z - u.z * v.y), 2.f * (u.z * v.x - u.x * v.z), 2.f * (u.x * v.y - u.y * v.x) };
    return { v.x + q.w * t.x + (u.y * t.z - u.z * t.y),
             v.y + q.w * t.y + (u.z * t.x - u.x * t.z),
             v.z + q.w * t.z + (u.x * t.y - u.y * t.x) };
}

namespace off {
    constexpr uintptr_t GOM_RVA            = 0x2230768;
    constexpr uintptr_t UE_GAME            = 0x28;
    constexpr uintptr_t GAME_MODEL         = 0xD0;
    constexpr uintptr_t GAME_MODEL_BATTLE  = 0x10;
    constexpr uintptr_t B_ROTATION         = 0x40;
    constexpr uintptr_t B_ENTITIES         = 0x90;
    constexpr uintptr_t B_AIM              = 0x198;
    constexpr uintptr_t B_CAMERA           = 0x358;
    constexpr uintptr_t E_MODELS           = 0x50;
    constexpr uintptr_t E_WORLD            = 0x60;
    constexpr uintptr_t W_CHARS            = 0x18;
    constexpr uintptr_t W_CONTAINERS       = 0x20;
    constexpr uintptr_t W_LOOTS            = 0x38;
    constexpr uintptr_t C_POS              = 0x60;
    constexpr uintptr_t C_DEAD             = 0xF0;
    constexpr uintptr_t C_SKEL             = 0x138;
    constexpr uintptr_t C_ROLE             = 0x208;
    constexpr uintptr_t CAM_POS            = 0x10;
    constexpr uintptr_t CAM_FWD            = 0x3C;
    constexpr uintptr_t CAM_RIGHT          = 0x48;
    constexpr uintptr_t CAM_UP             = 0x54;
    constexpr uintptr_t CAM_FOV            = 0xB0;
    constexpr uintptr_t ROT_YAW            = 0x10;
    constexpr uintptr_t ROT_PITCH          = 0x14;
    constexpr uintptr_t AIM_ID             = 0x10;
    constexpr uintptr_t AIM_TYPE           = 0x14;
    constexpr int       AIM_TYPE_CHAR      = 3;
    constexpr uintptr_t PTR_VALUE          = 0x18;
    constexpr uintptr_t ARR_LEN            = 0x18;
    constexpr uintptr_t ARR_DATA           = 0x20;
    constexpr uintptr_t DICT_DATA          = 0x20;
    constexpr uintptr_t DICT_COUNT         = 0x20;
    constexpr size_t    DICT_STRIDE        = 0x18;
    constexpr uintptr_t POS_X              = 0x10;
}

struct Config {
    bool  esp = true, esp_bones = true, esp_names = true, esp_dist = true;
    bool  esp_loot = true, esp_containers = true, esp_self = false;
    float esp_fov = 400.f, max_dist = 400.f;
    bool  team_filter = true;
    bool  aimbot = false, silent = false, aim_head = true;
    float aim_fov = 120.f, aim_smooth = 6.f, aim_dist = 300.f;
    int   aim_key = VK_XBUTTON2;
    bool  invert_pitch = false;
};
static Config cfg;

struct Entity { int id; Vec3 feet, head; std::string role, name; bool dead, self; float dist; };

static HANDLE          hProc    = nullptr;
static DWORD           g_pid    = 0;
static uintptr_t       modUnity = 0, modGA = 0;
static size_t          szUnity  = 0;
static uintptr_t       g_gom    = 0, g_inst = 0, g_game = 0, g_battle = 0;
static bool            chain_ok = false;
static HWND            g_game_wnd = nullptr, g_ovl = nullptr;
static int             g_cw = 0, g_ch = 0;
static bool            g_menu = false, g_run = true;
static std::mutex      g_mtx;
static std::vector<Entity> g_ents;
static std::vector<Vec3>   g_loot;
static Vec3 g_cam_pos, g_cam_fwd, g_cam_right, g_cam_up;
static float g_fov = 70.f;
static ID3D11Device* g_dev = nullptr; static ID3D11DeviceContext* g_ctx = nullptr;
static IDXGISwapChain* g_sc = nullptr; static ID3D11RenderTargetView* g_rtv = nullptr;
static char g_status[192] = "init...";

static inline bool plausible(uintptr_t p) { return p > 0x10000 && p < 0x7FFFFFFFFFFF; }

template <class T> static inline bool rpm(uintptr_t a, T& o) {
    return plausible(a) && ReadProcessMemory(hProc, (LPCVOID)a, &o, sizeof(T), nullptr);
}
template <class T> static inline T rpm(uintptr_t a) { T v{}; rpm(a, v); return v; }
template <class T> static inline void wpm(uintptr_t a, T v) {
    if (plausible(a)) WriteProcessMemory(hProc, (LPVOID)a, &v, sizeof(T), nullptr);
}
static bool rbuf(uintptr_t a, void* d, size_t n) {
    return plausible(a) && ReadProcessMemory(hProc, (LPCVOID)a, d, n, nullptr);
}
static bool class_is(uintptr_t obj, const char* name) {
    uintptr_t c = rpm<uintptr_t>(obj);
    if (!plausible(c)) return false;
    char b[64]{};
    if (!rbuf(c + 0x10, b, 63)) return false;
    return strcmp(b, name) == 0;
}
static std::string rstr16(uintptr_t arrObj) {
    if (!plausible(arrObj)) return {};
    uintptr_t data = rpm<uintptr_t>(arrObj + off::ARR_DATA);
    int n = rpm<int>(arrObj + off::ARR_LEN);
    if (!plausible(data) || n <= 0 || n > 64) return {};
    wchar_t w[65]{};
    if (!rbuf(data, w, (size_t)n * 2)) return {};
    char o[130]{}; WideCharToMultiByte(CP_UTF8, 0, w, n, o, 129, 0, 0);
    return o;
}

static DWORD find_pid(const wchar_t* exe) {
    HANDLE s = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (s == INVALID_HANDLE_VALUE) return 0;
    PROCESSENTRY32W p{ sizeof(p) }; DWORD r = 0;
    if (Process32FirstW(s, &p)) do {
        if (!_wcsicmp(p.szExeFile, exe)) { r = p.th32ProcessID; break; }
    } while (Process32NextW(s, &p));
    CloseHandle(s); return r;
}
static uintptr_t module_base(DWORD pid, const wchar_t* name, size_t* outSize = nullptr) {
    HANDLE s = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
    if (s == INVALID_HANDLE_VALUE) return 0;
    MODULEENTRY32W m{ sizeof(m) }; uintptr_t r = 0;
    if (Module32FirstW(s, &m)) do {
        if (!_wcsicmp(m.szModule, name)) { r = (uintptr_t)m.modBaseAddr; if (outSize) *outSize = m.modBaseSize; break; }
    } while (Module32NextW(s, &m));
    CloseHandle(s); return r;
}
static HWND find_game_window(DWORD pid) {
    struct C { DWORD pid; HWND w; } c{ pid, nullptr };
    EnumWindows([](HWND h, LPARAM l) -> BOOL {
        auto* c = (C*)l; DWORD p = 0; GetWindowThreadProcessId(h, &p);
        if (p == c->pid && IsWindowVisible(h) && GetWindow(h, GW_OWNER) == nullptr) { c->w = h; return FALSE; }
        return TRUE;
        }, (LPARAM)&c);
    return c.w;
}

static uintptr_t aob(uintptr_t base, size_t size, const char* sig) {
    if (!base || !size) return 0;
    std::vector<uint8_t> img(size), pat; std::vector<bool> wild;
    if (!rbuf(base, img.data(), size)) return 0;
    for (const char* p = sig; *p;) {
        while (*p == ' ') ++p;
        if (!*p) break;
        if (*p == '?') { pat.push_back(0); wild.push_back(true); ++p; if (*p == '?') ++p; }
        else { pat.push_back((uint8_t)strtoul(std::string(p, 2).c_str(), 0, 16)); wild.push_back(false); p += 2; }
    }
    if (pat.size() < 4 || pat.size() > img.size()) return 0;
    for (size_t i = 0; i + pat.size() <= img.size(); ++i) {
        size_t k = 0;
        for (; k < pat.size(); ++k) if (!wild[k] && img[i + k] != pat[k]) break;
        if (k == pat.size()) return base + i;
    }
    return 0;
}

static bool find_unityentry(uintptr_t gom, uintptr_t& out) {
    uintptr_t node = rpm<uintptr_t>(gom + 0x18);
    for (int i = 0; i < 4000 && plausible(node); ++i) {
        uintptr_t go = rpm<uintptr_t>(node + 0x10);
        if (plausible(go)) {
            wchar_t nm[32]{};
            if (rbuf(go + 0x50, nm, 62) && !wcscmp(nm, L"UnityEntry")) { out = go; return true; }
        }
        uintptr_t nxt = rpm<uintptr_t>(node + 0x8);
        if (nxt == node) break;
        node = nxt;
    }
    return false;
}
static bool build_chain() {
    g_inst = g_game = g_battle = 0; chain_ok = false;
    if (!g_gom) {
        g_gom = modUnity + off::GOM_RVA;
        uintptr_t probe = 0;
        if (!plausible(rpm<uintptr_t>(g_gom)) || !find_unityentry(g_gom, probe)) g_gom = 0;
    }
    if (!g_gom) {
        g_gom = aob(modUnity, szUnity, "48 8B 05 ?? ?? ?? ?? 48 8B 88 ?? ?? ?? ?? 48 85 C9");
        uintptr_t probe = 0;
        if (!g_gom || !find_unityentry(g_gom, probe)) g_gom = 0;
    }
    if (!g_gom) {
        IMAGE_DOS_HEADER dh{}; IMAGE_NT_HEADERS nh{};
        if (rbuf(modUnity, &dh, sizeof(dh)) && rbuf(modUnity + dh.e_lfanew, &nh, sizeof(nh))) {
            auto* sec = IMAGE_FIRST_SECTION(&nh);
            for (int i = 0; i < nh.FileHeader.NumberOfSections && !g_gom; ++i)
                if (sec[i].Characteristics & IMAGE_SCN_MEM_WRITE)
                    for (size_t o = 0; o + 8 < sec[i].Misc.VirtualSize; o += 8) {
                        uintptr_t c = rpm<uintptr_t>(modUnity + sec[i].VirtualAddress + o);
                        uintptr_t probe = 0;
                        if (plausible(c) && plausible(rpm<uintptr_t>(c + 0x18)) && find_unityentry(c, probe)) { g_gom = c; break; }
                    }
        }
    }
    if (!g_gom) { strcpy_s(g_status, "GOM not found"); return false; }

    uintptr_t go = 0;
    if (!find_unityentry(g_gom, go)) { strcpy_s(g_status, "UnityEntry missing"); return false; }
    uintptr_t comps = rpm<uintptr_t>(go + 0x20);
    uintptr_t nat   = rpm<uintptr_t>(comps + 0x18);
    uintptr_t inst  = rpm<uintptr_t>(nat + 0x18) & ~7ULL;
    if (!class_is(inst, "UnityEntry")) { strcpy_s(g_status, "UnityEntry invalid"); return false; }
    g_inst = inst;

    uintptr_t game = rpm<uintptr_t>(inst + off::UE_GAME);
    if (!class_is(game, "Game")) { strcpy_s(g_status, "Game invalid"); return false; }
    g_game = game;

    uintptr_t gm = rpm<uintptr_t>(game + off::GAME_MODEL);
    if (!class_is(gm, "GameModel")) gm = rpm<uintptr_t>(game + 0xD8);
    if (!class_is(gm, "GameModel")) { strcpy_s(g_status, "GameModel invalid"); return false; }

    uintptr_t bt = rpm<uintptr_t>(gm + off::GAME_MODEL_BATTLE);
    if (!class_is(bt, "BattleModel")) { strcpy_s(g_status, "BattleModel invalid"); return false; }
    g_battle = bt;
    chain_ok = true;
    sprintf_s(g_status, "chain OK  pid %lu  battle %llX", g_pid, (unsigned long long)g_battle);
    return true;
}

static bool bone_world(uintptr_t ch, int want, Vec3& out) {
    uintptr_t skel = rpm<uintptr_t>(ch + off::C_SKEL);
    if (!plausible(skel)) return false;
    uintptr_t cfg = rpm<uintptr_t>(skel + 0x10);
    if (!plausible(cfg)) return false;
    int count = rpm<int>(cfg + 0x10), stride = rpm<int>(cfg + 0x14);
    int pOff = rpm<int>(cfg + 0x18), qOff = rpm<int>(cfg + 0x1C);
    if (count < 1 || count > 256 || stride < 6 || stride > 64) return false;
    if (want >= count) return false;

    uintptr_t hier = rpm<uintptr_t>(cfg + 0x28), bones = rpm<uintptr_t>(skel + 0x18);
    if (!plausible(hier) || !plausible(bones)) return false;
    uintptr_t hd = rpm<uintptr_t>(hier + off::ARR_DATA), bd = rpm<uintptr_t>(bones + off::ARR_DATA);
    if (!plausible(hd) || !plausible(bd)) return false;

    std::vector<int> hierBuf(count * 8 + 8), parent(count, -1);
    if (!rbuf(hd, hierBuf.data(), hierBuf.size() * 4)) return false;
    size_t c = 0;
    for (int i = 0; i < count && c < hierBuf.size(); ++i) {
        int kids = hierBuf[c++];
        for (int k = 0; k < kids && c < hierBuf.size(); ++k) {
            int ch2 = hierBuf[c++];
            if (ch2 >= 0 && ch2 < count) parent[ch2] = i;
        }
    }
    int root = -1;
    for (int i = 0; i < count; ++i) if (parent[i] < 0) { if (root >= 0) return false; root = i; }
    if (root < 0) return false;

    Vec3 p{}; Quat q{ 0,0,0,1 };
    int idx = root; int guard = 0;
    while (idx >= 0 && guard++ < 96) {
        float lp[3]{}, lq[4]{};
        uintptr_t bp = bd + (size_t)idx * stride;
        if (!rbuf(bp + pOff, lp, 12) || !rbuf(bp + qOff, lq, 16)) return false;
        Vec3 local{ lp[0], lp[1], lp[2] };
        if (p.x || p.y || p.z) { Vec3 r = rotq(q, local); p = { p.x + r.x, p.y + r.y, p.z + r.z }; }
        else p = local;
        idx = parent[idx];
    }
    uintptr_t rtm = rpm<uintptr_t>(ch + off::C_POS);
    uintptr_t hold = rpm<uintptr_t>(rtm + 0x10);
    float base[3]{};
    if (!rbuf(hold + off::PTR_VALUE, base, 12)) return false;
    out = { base[0] + p.x, base[1] + p.y, base[2] + p.z };
    return true;
}

static void read_world() {
    std::vector<Entity> ents; std::vector<Vec3> loot;
    if (chain_ok) {
        uintptr_t cam = rpm<uintptr_t>(g_battle + off::B_CAMERA);
        if (plausible(cam)) {
            g_cam_pos   = { rpm<float>(cam + off::CAM_POS), rpm<float>(cam + off::CAM_POS + 4), rpm<float>(cam + off::CAM_POS + 8) };
            g_cam_fwd   = { rpm<float>(cam + off::CAM_FWD), rpm<float>(cam + off::CAM_FWD + 4), rpm<float>(cam + off::CAM_FWD + 8) };
            g_cam_right = { rpm<float>(cam + off::CAM_RIGHT), rpm<float>(cam + off::CAM_RIGHT + 4), rpm<float>(cam + off::CAM_RIGHT + 8) };
            g_cam_up    = { rpm<float>(cam + off::CAM_UP), rpm<float>(cam + off::CAM_UP + 4), rpm<float>(cam + off::CAM_UP + 8) };
            float f = rpm<float>(cam + off::CAM_FOV);
            if (f > 10.f && f < 160.f) g_fov = f;
        }
        uintptr_t ents_m = rpm<uintptr_t>(g_battle + off::B_ENTITIES);
        uintptr_t world  = rpm<uintptr_t>(ents_m + off::E_WORLD);
        if (plausible(world)) {
            uintptr_t dict = rpm<uintptr_t>(world + off::W_CHARS);
            int n = rpm<int>(dict + off::DICT_COUNT);
            if (n > 0 && n < 512) {
                uintptr_t arr = rpm<uintptr_t>(dict + off::DICT_DATA);
                std::vector<uint8_t> buf((size_t)n * off::DICT_STRIDE);
                if (rbuf(arr, buf.data(), buf.size())) {
                    for (int i = 0; i < n; ++i) {
                        auto* e = buf.data() + (size_t)i * off::DICT_STRIDE;
                        int32_t hash; memcpy(&hash, e, 4);
                        if (hash < 0) continue;
                        int32_t id; memcpy(&id, e + 0x8, 4);
                        uintptr_t ch; memcpy(&ch, e + 0x10, 8);
                        if (!plausible(ch) || !class_is(ch, "BattleCharacterModel")) continue;

                        uintptr_t rtm = rpm<uintptr_t>(ch + off::C_POS);
                        uintptr_t hold = rpm<uintptr_t>(rtm + 0x10);
                        float fp[3]{};
                        if (!rbuf(hold + off::PTR_VALUE, fp, 12)) continue;
                        Vec3 feet{ fp[0], fp[1], fp[2] };
                        if (!feet.x && !feet.y && !feet.z) continue;

                        Entity en{}; en.id = id; en.feet = feet;
                        en.role = rstr16(rpm<uintptr_t>(ch + off::C_ROLE));
                        if (en.role.empty()) continue;
                        uintptr_t dh = rpm<uintptr_t>(ch + off::C_DEAD);
                        uintptr_t dhp = rpm<uintptr_t>(dh + 0x10);
                        en.dead = rpm<uint8_t>(dhp + off::PTR_VALUE) != 0;
                        en.dist = len(feet - g_cam_pos);
                        en.head = feet;
                        if (cfg.esp_bones) bone_world(ch, 0x48, en.head);
                        if (len(en.head - g_cam_pos) < 0.6f) en.self = true;
                        ents.push_back(en);
                    }
                }
            }
            if (cfg.esp_loot) {
                for (uintptr_t field : { off::W_LOOTS, off::W_CONTAINERS }) {
                    uintptr_t d = rpm<uintptr_t>(world + field);
                    int n = rpm<int>(d + off::DICT_COUNT);
                    if (n <= 0 || n > 512) continue;
                    uintptr_t arr = rpm<uintptr_t>(d + off::DICT_DATA);
                    std::vector<uint8_t> b((size_t)n * off::DICT_STRIDE);
                    if (!rbuf(arr, b.data(), b.size())) continue;
                    for (int i = 0; i < n; ++i) {
                        auto* e = b.data() + (size_t)i * off::DICT_STRIDE;
                        int32_t h; memcpy(&h, e, 4); if (h < 0) continue;
                        uintptr_t m; memcpy(&m, e + 0x10, 8);
                        uintptr_t pm = rpm<uintptr_t>(m + 0x28);
                        float p[3]{};
                        if (!rbuf(pm + off::POS_X, p, 12)) continue;
                        loot.push_back({ p[0], p[1], p[2] });
                    }
                }
            }
        }
    }
    std::lock_guard<std::mutex> lk(g_mtx);
    g_ents = std::move(ents); g_loot = std::move(loot);
}

static bool w2s(Vec3 w, ImVec2& out) {
    Vec3 d = w - g_cam_pos;
    float z = dot(d, g_cam_fwd);
    if (z < 0.05f) return false;
    float x = dot(d, g_cam_right), y = dot(d, g_cam_up);
    float tanH = tanf(g_fov * 0.5f * 3.14159265f / 180.f);
    float asp = (float)g_cw / (float)(g_ch ? g_ch : 1);
    out.x = g_cw * 0.5f + (x / (z * tanH * asp)) * (g_cw * 0.5f);
    out.y = g_ch * 0.5f - (y / (z * tanH)) * (g_ch * 0.5f);
    return out.x > -50 && out.x < g_cw + 50 && out.y > -50 && out.y < g_ch + 50;
}

static void combat(const std::vector<Entity>& ents) {
    if (!chain_ok) return;
    static bool was = false;
    bool held = (GetAsyncKeyState(cfg.aim_key) & 0x8000) != 0;

    Entity* best = nullptr; float bestA = FLT_MAX;
    for (auto& e : ents) {
        if (e.dead || e.self || e.dist > cfg.aim_dist) continue;
        Vec3 t = cfg.aim_head ? e.head : e.feet;
        ImVec2 s;
        if (!w2s(t, s)) continue;
        float dx = s.x - g_cw * 0.5f, dy = s.y - g_ch * 0.5f;
        float a = sqrtf(dx * dx + dy * dy);
        if (a < bestA) { bestA = a; best = (Entity*)&e; }
    }
    if (!best || bestA > cfg.aim_fov) {
        if (cfg.silent && was) { uintptr_t a = rpm<uintptr_t>(g_battle + off::B_AIM); wpm<int32_t>(a + off::AIM_TYPE, 0); }
        was = false; return;
    }
    was = true;

    if (cfg.silent) {
        uintptr_t a = rpm<uintptr_t>(g_battle + off::B_AIM);
        wpm<int32_t>(a + off::AIM_ID, best->id);
        wpm<int32_t>(a + off::AIM_TYPE, off::AIM_TYPE_CHAR);
    }
    if (cfg.aimbot && held) {
        Vec3 t = cfg.aim_head ? best->head : best->feet;
        Vec3 d = t - g_cam_pos;
        float yaw = atan2f(d.x, d.z);
        float pitch = -atan2f(d.y, sqrtf(d.x * d.x + d.z * d.z));
        if (cfg.invert_pitch) pitch = -pitch;
        uintptr_t rot = rpm<uintptr_t>(g_battle + off::B_ROTATION);
        if (cfg.aim_smooth > 1.f) {
            float cy = rpm<float>(rot + off::ROT_YAW), cp = rpm<float>(rot + off::ROT_PITCH);
            yaw = cy + (yaw - cy) / cfg.aim_smooth;
            pitch = cp + (pitch - cp) / cfg.aim_smooth;
        }
        wpm<float>(rot + off::ROT_YAW, yaw);
        wpm<float>(rot + off::ROT_PITCH, pitch);
    }
}

static void draw() {
    auto* bg = ImGui::GetBackgroundDrawList();
    std::lock_guard<std::mutex> lk(g_mtx);
    for (auto& e : g_ents) {
        if (e.dead || (!cfg.esp_self && e.self) || e.dist > cfg.max_dist) continue;
        ImVec2 h, f;
        if (!w2s(e.head, h) || !w2s(e.feet, f)) continue;
        float hgt = f.y - h.y; if (hgt < 3.f || hgt > g_ch) continue;
        float w = hgt * 0.42f;
        ImU32 col = e.self ? IM_COL32(90, 255, 140, 235) : IM_COL32(255, 90, 90, 235);
        bg->AddRect(ImVec2(h.x - w * 0.5f, h.y), ImVec2(h.x + w * 0.5f, f.y), col, 0, 0, 1.4f);
        if (cfg.esp_bones) bg->AddLine(ImVec2(h.x - w * 0.6f, h.y + hgt * 0.12f), ImVec2(h.x + w * 0.6f, h.y + hgt * 0.12f), col, 1.4f);
        if (cfg.esp_names) {
            char t[96]; sprintf_s(t, "%s", e.role.c_str());
            bg->AddText(ImVec2(h.x - w * 0.5f, h.y - 15), IM_COL32_WHITE, t);
        }
        if (cfg.esp_dist) {
            char t[32]; sprintf_s(t, "%dm", (int)e.dist);
            bg->AddText(ImVec2(h.x - w * 0.5f, f.y + 2), IM_COL32(200, 200, 200, 255), t);
        }
    }
    if (cfg.esp_loot) for (auto& l : g_loot) {
        ImVec2 s; if (!w2s(l, s)) continue;
        if (len(l - g_cam_pos) > cfg.max_dist) continue;
        bg->AddCircleFilled(s, 3.5f, IM_COL32(255, 200, 60, 220));
    }
    if (chain_ok) {
        char t[160]; sprintf_s(t, "%s  |  ents %zu", g_status, g_ents.size());
        bg->AddText(ImVec2(12, 10), IM_COL32(120, 255, 150, 255), t);
    }
}

static void menu() {
    if (!g_menu) return;
    ImGui::SetNextWindowSize(ImVec2(360, 470), ImGuiCond_FirstUseEver);
    ImGui::Begin("ROB RUN", &g_menu, ImGuiWindowFlags_NoCollapse);
    ImGui::TextColored(chain_ok ? ImVec4(.4f, 1, .5f, 1) : ImVec4(1, .4f, .4f, 1), "%s", g_status);
    ImGui::Text("PID %lu   insert = menu", g_pid);
    ImGui::Separator();
    if (ImGui::BeginTabBar("t")) {
        if (ImGui::BeginTabItem("Visuals")) {
            ImGui::Checkbox("ESP", &cfg.esp);
            ImGui::Checkbox("bones", &cfg.esp_bones);
            ImGui::Checkbox("names", &cfg.esp_names);
            ImGui::Checkbox("distance", &cfg.esp_dist);
            ImGui::Checkbox("show self", &cfg.esp_self);
            ImGui::SliderFloat("max dist", &cfg.max_dist, 20.f, 900.f, "%.0f");
            ImGui::EndTabItem();
        }
        if (ImGui::BeginTabItem("Aim")) {
            ImGui::Checkbox("aimbot", &cfg.aimbot);
            ImGui::Checkbox("silent aim", &cfg.silent);
            ImGui::Checkbox("target head", &cfg.aim_head);
            ImGui::Checkbox("invert pitch", &cfg.invert_pitch);
            ImGui::SliderFloat("fov px", &cfg.aim_fov, 10.f, 500.f, "%.0f");
            ImGui::SliderFloat("smooth", &cfg.aim_smooth, 1.f, 20.f, "%.1f");
            ImGui::SliderFloat("max dist", &cfg.aim_dist, 20.f, 600.f, "%.0f");
            ImGui::Text("hold key: %s", cfg.aim_key == VK_XBUTTON2 ? "mouse5" : "mouse4");
            if (ImGui::Button("toggle key")) cfg.aim_key = cfg.aim_key == VK_XBUTTON2 ? VK_XBUTTON1 : VK_XBUTTON2;
            ImGui::EndTabItem();
        }
        if (ImGui::BeginTabItem("World")) {
            ImGui::Checkbox("loot", &cfg.esp_loot);
            ImGui::Checkbox("containers", &cfg.esp_containers);
            if (ImGui::Button("re-probe chain")) build_chain();
            if (ImGui::Button("save config")) {
                FILE* f = nullptr; fopen_s(&f, "rr_config.ini", "w");
                if (f) { fwrite(&cfg, sizeof(cfg), 1, f); fclose(f); }
            }
            ImGui::EndTabItem();
        }
        ImGui::EndTabBar();
    }
    ImGui::End();
}

static LRESULT CALLBACK wndproc(HWND h, UINT m, WPARAM w, LPARAM l) {
    if (ImGui_ImplWin32_WndProcHandler(h, m, w, l)) return 1;
    if (m == WM_DESTROY) { g_run = false; return 0; }
    return DefWindowProcW(h, m, w, l);
}
static bool init_d3d(HWND h) {
    DXGI_SWAP_CHAIN_DESC sd{};
    sd.BufferCount = 2; sd.BufferDesc.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT; sd.OutputWindow = h;
    sd.SampleDesc.Count = 1; sd.Windowed = TRUE; sd.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;
    D3D_FEATURE_LEVEL fl;
    if (FAILED(D3D11CreateDeviceAndSwapChain(nullptr, D3D_DRIVER_TYPE_HARDWARE, nullptr, 0, nullptr, 0,
        D3D11_SDK_VERSION, &sd, &g_sc, &g_dev, &fl, &g_ctx))) return false;
    ID3D11Texture2D* bb = nullptr; g_sc->GetBuffer(0, IID_PPV_ARGS(&bb));
    g_dev->CreateRenderTargetView(bb, nullptr, &g_rtv); bb->Release();
    return true;
}
static void create_overlay() {
    WNDCLASSEXW wc{ sizeof(wc) };
    wc.lpfnWndProc = wndproc; wc.hInstance = GetModuleHandleW(nullptr);
    wc.hCursor = LoadCursor(nullptr, IDC_ARROW); wc.lpszClassName = L"rrovl";
    RegisterClassExW(&wc);
    g_ovl = CreateWindowExW(WS_EX_TOPMOST | WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_TRANSPARENT,
        L"rrovl", L"", WS_POPUP | WS_VISIBLE, 0, 0, 800, 600, nullptr, nullptr, wc.hInstance, nullptr);
    SetLayeredWindowAttributes(g_ovl, RGB(0, 0, 0), 255, LWA_COLORKEY);
    init_d3d(g_ovl);
    IMGUI_CHECKVERSION(); ImGui::CreateContext();
    ImGui::GetIO().IniFilename = nullptr;
    ImGui::StyleColorsDark();
    ImGui::GetStyle().WindowRounding = 6.f;
    ImGui_ImplWin32_Init(g_ovl); ImGui_ImplDX11_Init(g_dev, g_ctx);
}
static void sync_overlay() {
    if (!g_game_wnd || !IsWindow(g_game_wnd)) return;
    RECT r{}; GetClientRect(g_game_wnd, &r);
    POINT tl{ r.left, r.top }; ClientToScreen(g_game_wnd, &tl);
    int w = r.right - r.left, h = r.bottom - r.top;
    if (w < 8 || h < 8) return;
    if (w != g_cw || h != g_ch) {
        g_cw = w; g_ch = h;
        if (g_rtv) { g_rtv->Release(); g_rtv = nullptr; }
        g_sc->ResizeBuffers(0, w, h, DXGI_FORMAT_UNKNOWN, 0);
        ID3D11Texture2D* bb = nullptr; g_sc->GetBuffer(0, IID_PPV_ARGS(&bb));
        g_dev->CreateRenderTargetView(bb, nullptr, &g_rtv); bb->Release();
    }
    SetWindowPos(g_ovl, HWND_TOPMOST, tl.x, tl.y, w, h, SWP_NOACTIVATE);
}

int main() {
    SetPriorityClass(GetCurrentProcess(), HIGH_PRIORITY_CLASS);
    FILE* f = nullptr; fopen_s(&f, "rr_config.ini", "r");
    if (f) { fread(&cfg, sizeof(cfg), 1, f); fclose(f); }

    while (g_run && !(g_pid = find_pid(L"ROB RUN.exe"))) Sleep(400);
    if (!g_run) return 0;
    hProc = OpenProcess(PROCESS_VM_READ | PROCESS_VM_WRITE | PROCESS_QUERY_INFORMATION, FALSE, g_pid);
    if (!hProc) { MessageBoxA(0, "OpenProcess failed - run as admin", "rob run", MB_ICONERROR); return 1; }

    for (int i = 0; i < 300 && g_run; ++i) {
        modUnity = module_base(g_pid, L"UnityPlayer.dll", &szUnity);
        modGA    = module_base(g_pid, L"GameAssembly.dll");
        if (modUnity && modGA && (g_game_wnd = find_game_window(g_pid))) break;
        Sleep(200);
    }
    if (!modUnity || !modGA || !g_game_wnd) { MessageBoxA(0, "modules/window not found", "rob run", MB_ICONERROR); return 1; }

    create_overlay();
    build_chain();

    ULONGLONG tRead = 0, tChain = 0;
    while (g_run) {
        MSG msg; while (PeekMessageW(&msg, nullptr, 0, 0, PM_REMOVE)) { TranslateMessage(&msg); DispatchMessageW(&msg); }
        if (WaitForSingleObject(hProc, 0) == WAIT_OBJECT_0) break;

        if (GetAsyncKeyState(VK_INSERT) & 1) {
            g_menu = !g_menu;
            LONG ex = GetWindowLongW(g_ovl, GWL_EXSTYLE);
            SetWindowLongW(g_ovl, GWL_EXSTYLE, g_menu ? (ex & ~WS_EX_TRANSPARENT) : (ex | WS_EX_TRANSPARENT));
            if (g_menu) SetForegroundWindow(g_ovl);
        }

        ULONGLONG now = GetTickCount64();
        if (now - tChain > 1500) {
            tChain = now;
            if (!chain_ok || !class_is(g_battle, "BattleModel")) { if (!build_chain()) chain_ok = false; }
        }
        if (now - tRead > 3) { tRead = now; read_world(); }

        sync_overlay();
        if (!g_rtv) { Sleep(5); continue; }
        std::vector<Entity> snap; { std::lock_guard<std::mutex> lk(g_mtx); snap = g_ents; }
        combat(snap);

        ImGui_ImplDX11_NewFrame(); ImGui_ImplWin32_NewFrame(); ImGui::NewFrame();
        draw(); menu();
        ImGui::Render();
        const float black[4]{ 0,0,0,1 };
        g_ctx->OMSetRenderTargets(1, &g_rtv, nullptr);
        g_ctx->ClearRenderTargetView(g_rtv, black);
        ImGui_ImplDX11_RenderDrawData(ImGui::GetDrawData());
        g_sc->Present(0, 0);
        Sleep(1);
    }

    ImGui_ImplDX11_Shutdown(); ImGui_ImplWin32_Shutdown(); ImGui::DestroyContext();
    if (g_rtv) g_rtv->Release();
    if (g_sc) g_sc->Release();
    if (g_dev) g_dev->Release();
    if (g_ctx) g_ctx->Release();
    CloseHandle(hProc);
    return 0;
}