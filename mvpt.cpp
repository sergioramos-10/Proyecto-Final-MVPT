// Simulador de MVPT (Multi-Vantage Point Tree) - Bozkaya & Ozsoyoglu, 1997
// Autor: Mamani Ramos Sergio Fernando
// Compilar: g++ -std=c++17 -O2 -o mvpt mvpt.cpp
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <queue>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

struct Punto { int id; double x, y; };

// ---------------- Configuracion global ----------------
int  M = 2;            // particiones por cada vantage point (fanout = M*M)
int  K = 2;            // puntos de datos por hoja (sin contar sus 2 VP)
int  P = 2;            // distancias de camino (PATH) guardadas por punto de hoja
int  METRICA = 1;      // 1 = Manhattan (L1), 2 = Euclidiana (L2)
bool TRAZA = true;     // imprimir paso a paso
long long CALC = 0;    // evaluaciones de distancia

double dist(const Punto& a, const Punto& b) {
    ++CALC;
    double dx = fabs(a.x - b.x), dy = fabs(a.y - b.y);
    return METRICA == 1 ? dx + dy : sqrt(dx * dx + dy * dy);
}
string num(double v) {
    ostringstream s;
    if (fabs(v - round(v)) < 1e-9) s << (long long)llround(v);
    else s << fixed << setprecision(2) << v;
    return s.str();
}
string nom(const Punto& p) { return "P" + to_string(p.id); }

// Punto de trabajo: acumula sus distancias a los VP ancestros
struct Item { Punto p; vector<double> path; double d = 0; };
struct EntradaHoja { Punto p; double d1, d2; vector<double> path; };
struct Rango { double lo = 1e18, hi = -1e18;
    void add(double v) { lo = min(lo, v); hi = max(hi, v); }
    bool corta(double d, double r) const { return d - r <= hi + 1e-9 && d + r >= lo - 1e-9; }
    string str() const { return "[" + num(lo) + "," + num(hi) + "]"; } };

struct Nodo {
    bool hoja = false, hayV1 = false, hayV2 = false;
    Punto v1{}, v2{};
    vector<EntradaHoja> datos;                  // solo en hojas
    // solo en internos: hijos[i][j], rango r1[i] (a v1) y r2[i][j] (a v2)
    vector<Rango> r1;
    vector<vector<Rango>> r2;
    vector<vector<unique_ptr<Nodo>>> hijos;
};
using PNodo = unique_ptr<Nodo>;

// Parte 'v' (ya ordenado por d) en M grupos de tamano casi igual
vector<vector<Item>> partir(const vector<Item>& v) {
    vector<vector<Item>> g(M);
    size_t n = v.size(), ini = 0;
    for (int i = 0; i < M; ++i) {
        size_t tam = n / M + (i < (int)(n % M) ? 1 : 0);
        g[i].assign(v.begin() + ini, v.begin() + ini + tam);
        ini += tam;
    }
    return g;
}
void ordenar(vector<Item>& v) {
    sort(v.begin(), v.end(), [](const Item& a, const Item& b) {
        return a.d != b.d ? a.d < b.d : a.p.id < b.p.id; });
}
string lista(const vector<Item>& v) {
    string s = "{";
    for (size_t i = 0; i < v.size(); ++i) s += (i ? ", " : "") + nom(v[i].p) + ":" + num(v[i].d);
    return s + "}";
}

// ---------------- Construccion ----------------
PNodo construir(vector<Item> S, int nivel, const string& ruta) {
    if (S.empty()) return nullptr;
    auto n = make_unique<Nodo>();
    string sang(nivel * 2, ' ');

    // VP1 = primer punto (menor id)
    auto it = min_element(S.begin(), S.end(), [](const Item& a, const Item& b) { return a.p.id < b.p.id; });
    Item v1 = *it; S.erase(it);
    n->v1 = v1.p; n->hayV1 = true;

    if ((int)S.size() + 1 <= K + 2) {                      // ----- HOJA -----
        n->hoja = true;
        for (auto& x : S) x.d = dist(x.p, n->v1);
        if (!S.empty()) {                                  // VP2 = el mas lejano de VP1
            ordenar(S);
            Item v2 = S.back(); S.pop_back();
            n->v2 = v2.p; n->hayV2 = true;
            for (auto& x : S) n->datos.push_back({x.p, x.d, dist(x.p, n->v2), x.path});
        }
        if (TRAZA) {
            cout << sang << "HOJA " << ruta << ": VP1=" << nom(n->v1);
            if (n->hayV2) cout << " VP2=" << nom(n->v2);
            cout << "\n";
            for (auto& e : n->datos) {
                cout << sang << "    " << nom(e.p) << "  D1=" << num(e.d1) << " D2=" << num(e.d2) << " PATH=[";
                for (size_t i = 0; i < e.path.size(); ++i) cout << (i ? "," : "") << num(e.path[i]);
                cout << "]\n";
            }
        }
        return n;
    }

    // ----- NODO INTERNO -----
    n->r1.assign(M, {}); n->r2.assign(M, vector<Rango>(M));
    n->hijos.resize(M);
    for (auto& h : n->hijos) h.resize(M);
    for (auto& x : S) { x.d = dist(x.p, n->v1); if ((int)x.path.size() < P) x.path.push_back(x.d); }
    ordenar(S);
    if (TRAZA) cout << sang << "INTERNO " << ruta << ": VP1=" << nom(n->v1) << "\n"
                    << sang << "  orden por d(VP1): " << lista(S) << "\n";
    auto grupos = partir(S);
    for (int i = 0; i < M; ++i) for (auto& x : grupos[i]) n->r1[i].add(x.d);

    // VP2 = el mas lejano a VP1 (ultimo del ultimo grupo con elementos)
    int u = M - 1; while (u > 0 && grupos[u].empty()) --u;
    Item v2 = grupos[u].back(); grupos[u].pop_back();
    n->v2 = v2.p; n->hayV2 = true;
    if (TRAZA) cout << sang << "  VP2=" << nom(n->v2) << " (el mas lejano de VP1)\n";

    for (int i = 0; i < M; ++i) {
        for (auto& x : grupos[i]) { x.d = dist(x.p, n->v2); if ((int)x.path.size() < P) x.path.push_back(x.d); }
        ordenar(grupos[i]);
        if (TRAZA) cout << sang << "  grupo " << i + 1 << " d(VP1) en " << n->r1[i].str()
                        << ", orden por d(VP2): " << lista(grupos[i]) << "\n";
        auto sub = partir(grupos[i]);
        for (int j = 0; j < M; ++j) {
            for (auto& x : sub[j]) n->r2[i][j].add(x.d);
            n->hijos[i][j] = construir(sub[j], nivel + 2, ruta + "." + to_string(i + 1) + to_string(j + 1));
        }
    }
    return n;
}

// ---------------- Impresion del arbol ----------------
void imprimir(const Nodo* n, const string& pref) {
    if (!n) return;
    cout << (n->hoja ? "[hoja] " : "[interno] ") << nom(n->v1);
    if (n->hayV2) cout << ", " << nom(n->v2);
    if (n->hoja) {
        cout << " -> {";
        for (size_t i = 0; i < n->datos.size(); ++i) cout << (i ? ", " : "") << nom(n->datos[i].p);
        cout << "}\n";
        return;
    }
    cout << "\n";
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j) {
            if (!n->hijos[i][j]) continue;
            cout << pref << "  |- d1 en " << n->r1[i].str() << ", d2 en " << n->r2[i][j].str() << ": ";
            imprimir(n->hijos[i][j].get(), pref + "  |  ");
        }
}

// ---------------- Busqueda (rango y kNN) ----------------
struct Consulta {
    Punto q; double r; size_t k = 0;                 // k = 0 -> rango
    vector<pair<double, int>> res;                   // rango
    priority_queue<pair<double, int>> heap;          // kNN (max-heap)

    double probar(const Punto& p, const string& sang) {
        double d = dist(q, p);
        bool ok = d <= r + 1e-9;
        if (k == 0) { if (ok) res.push_back({d, p.id}); }
        else {
            heap.push({d, p.id});
            if (heap.size() > k) heap.pop();
            if (heap.size() == k) r = heap.top().first;   // el radio se encoge
        }
        if (TRAZA) {
            cout << sang << "  d(Q," << nom(p) << ") = " << num(d);
            if (k == 0) cout << (ok ? "  <= r  -> RESULTADO" : "  > r");
            else if (heap.size() == k) cout << "  (radio actual " << num(r) << ")";
            cout << "\n";
        }
        return d;
    }

    void buscar(const Nodo* n, vector<double> qpath, int nivel) {
        if (!n) return;
        string sang(nivel * 2, ' ');
        if (TRAZA) cout << sang << (n->hoja ? "Visita HOJA" : "Visita INTERNO") << "\n";
        double d1 = probar(n->v1, sang);
        if (!n->hayV2) return;
        double d2 = probar(n->v2, sang);

        if (n->hoja) {
            for (auto& e : n->datos) {
                string motivo;
                if (fabs(d1 - e.d1) > r + 1e-9) motivo = "|" + num(d1) + "-D1(" + num(e.d1) + ")| > r";
                else if (fabs(d2 - e.d2) > r + 1e-9) motivo = "|" + num(d2) + "-D2(" + num(e.d2) + ")| > r";
                else for (size_t i = 0; i < e.path.size() && i < qpath.size(); ++i)
                    if (fabs(qpath[i] - e.path[i]) > r + 1e-9) {
                        motivo = "|" + num(qpath[i]) + "-PATH" + to_string(i + 1) + "(" + num(e.path[i]) + ")| > r";
                        break;
                    }
                if (motivo.empty()) probar(e.p, sang);
                else if (TRAZA) cout << sang << "  " << nom(e.p) << " descartado SIN calcular: " << motivo << "\n";
            }
            return;
        }
        if ((int)qpath.size() < P) qpath.push_back(d1);
        if ((int)qpath.size() < P) qpath.push_back(d2);
        for (int i = 0; i < M; ++i)
            for (int j = 0; j < M; ++j) {
                if (!n->hijos[i][j]) continue;
                bool a = n->r1[i].corta(d1, r), b = n->r2[i][j].corta(d2, r);
                if (TRAZA) cout << sang << " hijo " << i + 1 << j + 1 << ": [" << num(d1 - r) << "," << num(d1 + r)
                                << "] vs " << n->r1[i].str() << (a ? " si" : " NO") << " ; [" << num(d2 - r) << ","
                                << num(d2 + r) << "] vs " << n->r2[i][j].str() << (b ? " si" : " NO")
                                << (a && b ? "  -> entrar" : "  -> PODAR") << "\n";
                if (a && b) buscar(n->hijos[i][j].get(), qpath, nivel + 2);
            }
    }
};

// ---------------- Datos y utilidades ----------------
vector<Punto> toy() {
    const int c[17][2] = {{2,2},{4,3},{3,6},{6,2},{5,7},{8,4},{2,10},{7,8},
                          {12,6},{9,11},{14,4},{4,14},{13,10},{16,8},{11,15},{17,13},{18,18}};
    vector<Punto> v;
    for (int i = 0; i < 17; ++i) v.push_back({i + 1, (double)c[i][0], (double)c[i][1]});
    return v;
}
PNodo armar(const vector<Punto>& pts) {
    vector<Item> S;
    for (auto& p : pts) S.push_back({p, {}, 0});
    CALC = 0;
    return construir(S, 0, "raiz");
}
vector<pair<double, int>> fuerzaBruta(const vector<Punto>& pts, const Punto& q) {
    vector<pair<double, int>> v;
    for (auto& p : pts) v.push_back({dist(q, p), p.id});
    sort(v.begin(), v.end());
    return v;
}
vector<pair<double, int>> consultar(const Nodo* raiz, Punto q, double r, size_t k) {
    Consulta c; c.q = q; c.k = k; c.r = k ? numeric_limits<double>::infinity() : r;
    CALC = 0;
    c.buscar(raiz, {}, 0);
    while (!c.heap.empty()) { c.res.push_back(c.heap.top()); c.heap.pop(); }
    sort(c.res.begin(), c.res.end());
    return c.res;
}
void mostrar(const vector<pair<double, int>>& res, size_t n) {
    long long usados = CALC;
    cout << "\nResultado:";
    for (auto& [d, id] : res) cout << " P" << id << "(" << num(d) << ")";
    if (res.empty()) cout << " (vacio)";
    cout << "\nDistancias calculadas: " << usados << "  |  fuerza bruta: " << n << "\n";
}

// Prueba automatica: compara contra fuerza bruta
int autotest() {
    TRAZA = false;
    mt19937 g(123);
    int fallos = 0, casos = 0;
    for (int t = 0; t < 3000; ++t) {
        M = 2 + g() % 3; K = 1 + g() % 6; P = g() % 7; METRICA = 1 + g() % 2;
        vector<Punto> pts;
        int n = 1 + g() % 200, lim = 5 + g() % 100;
        for (int i = 0; i < n; ++i) pts.push_back({i + 1, double(g() % lim), double(g() % lim)});
        auto raiz = armar(pts);
        Punto q{0, double(g() % lim), double(g() % lim)};
        auto todos = fuerzaBruta(pts, q);
        double r = g() % 30;
        vector<pair<double, int>> esp;
        for (auto& x : todos) if (x.first <= r) esp.push_back(x);
        if (consultar(raiz.get(), q, r, 0) != esp) ++fallos;
        size_t k = 1 + g() % 8;
        auto knn = consultar(raiz.get(), q, 0, k);
        // con empates pueden variar los ids: se comparan distancias
        if (knn.size() != min(k, todos.size())) ++fallos;
        else for (size_t i = 0; i < knn.size(); ++i) if (knn[i].first != todos[i].first) { ++fallos; break; }
        casos += 2;
    }
    cout << "Autotest: " << casos << " consultas, " << fallos << " fallos\n";
    return fallos ? 1 : 0;
}

template <class T> bool leer(const string& msg, T& v) {
    while (true) {
        cout << msg;
        if (cin >> v) return true;
        if (cin.eof()) return false;
        cin.clear(); cin.ignore(10000, '\n');
        cout << "  Valor invalido.\n";
    }
}

int main(int argc, char** argv) {
    if (argc > 1 && string(argv[1]) == "--test") return autotest();
    vector<Punto> pts = toy();
    TRAZA = false;
    PNodo raiz = armar(pts);
    while (true) {
        cout << "\n===== SIMULADOR MVPT =====  n=" << pts.size() << " m=" << M << " k=" << K << " p=" << P
             << " metrica=" << (METRICA == 1 ? "Manhattan" : "Euclidiana") << "\n"
             << " 1) Ver puntos            5) Busqueda kNN\n"
             << " 2) Construir paso a paso 6) Cargar toy example\n"
             << " 3) Ver arbol             7) Puntos aleatorios\n"
             << " 4) Busqueda por rango    8) Ingresar puntos\n"
             << " 9) Cambiar parametros    0) Salir\n";
        int op;
        if (!leer("Opcion: ", op) || op == 0) break;
        bool rehacer = false;
        if (op == 1) for (auto& p : pts) cout << " " << nom(p) << " (" << num(p.x) << "," << num(p.y) << ")\n";
        else if (op == 2) { TRAZA = true; raiz = armar(pts); TRAZA = false;
                            cout << "Distancias calculadas al construir: " << CALC << "\n"; }
        else if (op == 3) imprimir(raiz.get(), "");
        else if (op == 4 || op == 5) {
            Punto q{0, 0, 0}; double r = 0; int k = 0;
            if (!leer("Q.x: ", q.x) || !leer("Q.y: ", q.y)) break;
            if (op == 4) { if (!leer("Radio r: ", r)) break; if (r < 0) { cout << "r >= 0\n"; continue; } }
            else { if (!leer("k vecinos: ", k)) break; if (k < 1) { cout << "k >= 1\n"; continue; } }
            TRAZA = true;
            auto res = consultar(raiz.get(), q, r, op == 5 ? k : 0);
            TRAZA = false;
            mostrar(res, pts.size());
        }
        else if (op == 6) { pts = toy(); M = 2; K = 2; P = 2; METRICA = 1; rehacer = true; }
        else if (op == 7 || op == 8) {
            int n;
            if (!leer("Cantidad de puntos: ", n)) break;
            if (n < 1 || n > 100000) { cout << "Entre 1 y 100000\n"; continue; }
            vector<Punto> nuevos;
            mt19937 g(random_device{}());
            for (int i = 0; i < n; ++i) {
                Punto p{i + 1, double(g() % 101), double(g() % 101)};
                if (op == 8 && (!leer("P" + to_string(i + 1) + " x y: ", p.x) || !leer("", p.y))) return 0;
                nuevos.push_back(p);
            }
            pts = nuevos; rehacer = true;
        }
        else if (op == 9) {
            int m, k, p, met;
            if (!leer("m (>=2): ", m) || !leer("k (>=1): ", k) || !leer("p (>=0): ", p) ||
                !leer("metrica (1=Manhattan, 2=Euclidiana): ", met)) break;
            if (m < 2 || m > 10 || k < 1 || p < 0 || (met != 1 && met != 2)) cout << "Parametros invalidos (m entre 2 y 10)\n";
            else { M = m; K = k; P = p; METRICA = met; rehacer = true; }
        }
        if (rehacer) { raiz = armar(pts); cout << "Arbol reconstruido.\n"; }
    }
}
