"""Generate Lean proof terms for the finite planar arrangement calculation.

An oriented area is stored under its sorted triple of labels. A three-line
determinant is stored under its sorted matching. The emitted symmetry lemmas
recover every ordering used in the geometry. All output is checked by Lean.
"""

from collections import Counter
from functools import cmp_to_key
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "SierksmaSevenPoints" / "Cases"
OUT.mkdir(exist_ok=True)
LABELS = tuple(range(7))
TRIPLES = list(combinations(LABELS, 3))
FREE = [t for t in TRIPLES if t[0]]
MATCHINGS = sorted(
    {
        tuple(sorted(zip(z[::2], z[1::2])))
        for z in permutations(LABELS, 6)
        if all(a < b for a, b in zip(z[::2], z[1::2]))
    }
)


def write(name, imports, body):
    header = "module\n\n" + "".join(
        "public import SierksmaSevenPoints." + s + "\n" for s in imports
    )
    text = (
        header + "\n@[expose] public section\n\nnamespace SierksmaSevenPoints.Cases\n\n"
    )
    text += body + "\nend SierksmaSevenPoints.Cases\n"
    assert len(text.splitlines()) < 10000
    file = OUT / (name + ".lean")
    if not file.exists() or file.read_text() != text:
        file.write_text(text)


def digits(z):
    return "".join(map(str, z))


def flatten(z):
    return tuple(t for p in z for t in p)


def parity(z):
    return (-1) ** sum(a > b for a, b in combinations(z, 2))


def bit(s):
    return "true" if s == 1 else "false"


def unroll(z):
    return " ".join("(x " + str(i) + ")" for i in z)


def area(z):
    return "area " + unroll(z)


def bracket(z):
    return "bracket " + unroll(flatten(z))


def alabel(z):
    return "h" + digits(sorted(z))


def dlabel(z):
    return "d" + digits(flatten(z))


def sign(s, atom):
    return "Sgn " + bit(s) + " (" + atom + ")"


def canonical(d):
    return tuple(sorted(tuple(sorted(e)) for e in d))


def perm_indices(src, dst):
    return tuple(src.index(a) for a in dst)


def cvt_area(src, dst, h):
    k = perm_indices(src, dst)
    return h if k == (0, 1, 2) else "(pa" + digits(k) + " " + h + ")"


def cvt_dual(src, dst, h):
    # Repeated labels in two edges cannot be flattened before finding the permutation.
    ix = []
    for edge in dst:
        j = next(k for k, c in enumerate(src) if c == edge or c == edge[::-1])
        i0, i1 = 2 * j, 2 * j + 1
        ix += [i0, i1] if src[j] == edge else [i1, i0]
    return h if ix == list(range(6)) else "(pd" + digits(ix) + " " + h + ")"


def ah(z):
    return cvt_area(tuple(sorted(z)), z, alabel(z))


def dpar(d):
    return parity([tuple(sorted(e)) for e in d]) * prod_sign(parity(e) for e in d)


def prod_sign(seq):
    p = 1
    for s in seq:
        p *= s
    return p


def generate_symmetry():
    out = []
    for mode in ["a", "d"]:
        n = 3 if mode == "a" else 6
        zs = (
            permutations(range(3))
            if mode == "a"
            else (
                flatten(tuple(e[::v] for e, v in zip(p, rev)))
                for p in permutations(((0, 1), (2, 3), (4, 5)))
                for rev in product((1, -1), repeat=3)
            )
        )
        for z in zs:
            if tuple(z) == tuple(range(n)):
                continue
            fac = parity(z) if mode == "a" else dpar(list(zip(z[::2], z[1::2])))
            vs = "abcdef"[:n]
            orig = ("area" if mode == "a" else "bracket") + " " + " ".join(vs)
            dest = (
                ("area" if mode == "a" else "bracket")
                + " "
                + " ".join(vs[i] for i in z)
            )
            out.append(
                f"theorem p{mode}{digits(z)} {{s : Bool}} {{{' '.join(vs)} : Point}} (h : Sgn s ({orig})) :\n"
                f"    Sgn {'s' if fac == 1 else '(!s)'} ({dest}) := by\n"
                f"  have he : {dest} = {'' if fac == 1 else '-'}({orig}) := by unfold "
                f"{'area' if mode == 'a' else 'bracket area'}; ring\n  rw [he]\n"
                f"  exact {'h' if fac == 1 else 'sign_negate h'}\n"
            )
    # Test values are rational points with no accidental line concurrences.
    fixture = [(0, 0), (2, 13), (7, 3), (13, 29), (19, 11), (31, 17), (37, 41)]

    def det(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    def o(a, b, c):
        return det(fixture[a], fixture[b], fixture[c])

    for m in MATCHINGS:
        (a, b), (c, d), (e, f) = m
        assert o(c, d, a) * o(e, f, b) != o(c, d, b) * o(e, f, a)
    out.append(
        "def fixture : Fin 7 → Point := !["
        + ", ".join(f"![{a},{b}]" for a, b in fixture)
        + "]\n"
    )
    out.append(
        "theorem bracket_ne {x : Fin 7 → Point} (hg : Generic x) (a b c d e f : Fin 7)\n"
        "    (h : bracket (fixture a) (fixture b) (fixture c) (fixture d) (fixture e) (fixture f) ≠ 0) :\n"
        "    bracket (x a) (x b) (x c) (x d) (x e) (x f) ≠ 0 :=\n"
        "  hg 2 ![a,b,c,d,e,f,a] ⟨fixture, h⟩\n"
    )
    write("Symmetry", ["SignRules"], "\n".join(out))
    out = []
    for m in MATCHINGS:
        z = flatten(m)
        out.append(
            "theorem split" + digits(z) + " {x : Fin 7 → Point} (hg : Generic x) :\n"
            "    " + sign(1, bracket(m)) + " ∨ " + sign(-1, bracket(m)) + " :=\n"
            "  signs (bracket_ne hg "
            + " ".join(map(str, z))
            + " (by norm_num [fixture, bracket, area]))\n"
        )
    write("Branch", ["Cases.Symmetry"], "\n".join(out))


def point_types():
    vals = {t: 1 for t in TRIPLES if not t[0]}
    quads = list(combinations(range(1, 7), 4))

    def rec(i):
        if i == len(FREE):
            yield vals.copy()
            return
        for s in (1, -1):
            vals[FREE[i]] = s
            if not bad_quad(vals, quads):
                yield from rec(i + 1)
        del vals[FREE[i]]

    yield from rec(0)


def bad_quad(vals, quads):
    for q in quads:
        ts = list(combinations(q, 3))
        for w in combinations(range(4), 3):
            if all(ts[j] in vals for j in w):
                x, y, z = (vals[ts[j]] for j in w)
                if x == -y == z:
                    return q, w, x
    return None


def generate_impossible():
    out = []
    for w in combinations(range(4), 3):
        missing = next(i for i in range(4) if i not in w)
        q = list(range(1, 5))
        ts = list(combinations(q, 3))
        a = q[3 - missing]
        # Dot the homogeneous dependence with the line through 0 and a.
        for first in [1, -1]:
            par = []
            terms = []
            for j, s in zip(w, [first, -first, first]):
                tri = ts[j]
                om = next(v for v in q if v not in tri)
                small = (0, *sorted([a, om]))
                par += [(alabel(tri), s, tri), (alabel(small), 1, small)]
                coef = (-1) ** (3 - j) * (1 if a < om else -1)
                terms.append((coef, tri, small))
            expr = " + ".join(
                ("" if coef == 1 else "-") + "((" + area(t) + ") * (" + area(u) + "))"
                for coef, t, u in terms
            )
            code = (
                "theorem impossible" + digits(w) + bit(first) + " (x : Fin 7 → Point)\n"
            )
            # Use abstract vertices so the same lemma works on every quadruple.
            code = code.replace("(x : Fin 7 → Point)", "{v0 v1 v2 v3 v4 : Point}")

            def sub(s):
                for i in range(5):
                    s = s.replace("(x " + str(i) + ")", "v" + str(i))
                return s

            code += (
                "    "
                + " ".join(
                    "(" + n + " : " + sub(sign(s, area(t))) + ")" for n, s, t in par
                )
                + " : False := by\n"
            )
            code += "  have he : " + sub(expr) + " = 0 := by unfold area; ring\n"
            for j, (coef, tri, small) in enumerate(terms):
                code += f"  have p{j} := sign_mul {alabel(tri)} {alabel(small)}\n"
                sgn = first if j != 1 else -first
                value = "(" + area(tri) + ") * (" + area(small) + ")"
                code += (
                    "  change "
                    + sub("0 < " + value if sgn == 1 else value + " < 0")
                    + f" at p{j}\n"
                )
            code += "  linarith only [he, p0, p1, p2]\n"
            out.append(code)
    write("Impossible", ["Cases.Symmetry"], "\n".join(out))


def oracle(T):
    return lambda *z: parity(z) * T[tuple(sorted(z))]


def diagrams(T):
    """Compute enough sign conditions to certify segment intersections and triangles.

    Each unit follows by comparing two products of known opposite signs.
    A cycle is a forbidden strict three-cycle of intersection parameters
    on a single line. The associated label tuples supply the Lean proof.
    """
    o = oracle(T)
    units = {}
    for m in MATCHINGS:
        for ab, cd, ef in permutations(m):
            if o(*cd, ab[0]) == o(*cd, ab[1]) or o(*ef, ab[0]) != o(*ef, ab[1]):
                continue
            sig = o(*cd, ab[0]) * o(*ef, ab[0]) * dpar((ab, cd, ef))
            assert m not in units or sig == units[m][0]
            units.setdefault(m, (sig, (ab, cd, ef)))
    cycles = []
    for ab in combinations(LABELS, 2):
        cuts = [
            cd
            for cd in combinations([i for i in LABELS if i not in ab], 2)
            if o(*cd, ab[0]) != o(*cd, ab[1])
        ]
        for triple in combinations(cuts, 3):
            for direction in [triple, triple[::-1]]:
                needs = {}
                for cd, ef in zip(direction, direction[1:] + direction[:1]):
                    m = (ab, cd, ef)
                    common = set(cd) & set(ef)
                    required = o(*cd, ab[0]) * o(*ef, ab[0])
                    if common:
                        c = common.pop()
                        j = next(i for i in cd if i != c)
                        k = next(i for i in ef if i != c)
                        if (
                            o(*ab, c) * o(c, j, k) * parity([c, j]) * parity([c, k])
                            != required
                        ):
                            break
                    else:
                        key = canonical(m)
                        true_at = required * dpar(m)
                        if key in units:
                            if units[key][0] != true_at:
                                break
                        else:
                            needs[key] = true_at
                else:
                    assert needs
                    cycles.append((needs, (ab, direction)))
    parts = []
    for i in LABELS:
        for t in combinations([v for v in LABELS if v != i], 3):
            u = tuple(v for v in LABELS if v not in t + (i,))
            if t > u:
                continue
            rows = []
            for tri in (t, u):
                a, b, c = tri
                if not o(a, b, i) == o(b, c, i) == o(c, a, i):
                    break
                rows.append(tri if o(a, b, i) == 1 else (b, a, c))
            else:
                parts.append(({}, ("s", (i,) + flatten(rows))))
    for tri in combinations(LABELS, 3):
        rest = tuple(i for i in LABELS if i not in tri)
        for j in rest[1:]:
            ab = (rest[0], j)
            cd = tuple(i for i in rest if i not in ab)
            if o(*cd, ab[0]) == o(*cd, ab[1]) or o(*ab, cd[0]) == o(*ab, cd[1]):
                continue
            if o(*cd, ab[0]) < 0:
                ab = ab[::-1]
            assert o(*ab, cd[0]) < 0
            e, f, g = tri if o(*tri) > 0 else (tri[1], tri[0], tri[2])
            needs = {}
            for ef in [(f, g), (g, e), (e, f)]:
                raw = (ab, cd, ef)
                key = canonical(raw)
                v = dpar(raw)
                if key in units and units[key][0] != v:
                    break
                if key not in units:
                    needs[key] = v
            else:
                parts.append((needs, ("c", ab + cd + (e, f, g))))
    return units, cycles, parts


WITNESSES = {}


def witness(z):
    kind, labels = z
    if kind == "s":
        i, a, b, c, d, e, f = labels
        triples = [(b, c, i), (c, a, i), (a, b, i), (e, f, i), (f, d, i), (d, e, i)]
        signs = [1] * 6
        duals = []
        blocks = [(i,), (a, b, c), (d, e, f)]
    else:
        a, b, c, d, e, f, g = labels
        triples = [(c, d, a), (c, d, b), (a, b, c), (a, b, d)]
        signs = [1, -1, -1, 1]
        duals = [((a, b), (c, d), uv) for uv in [(f, g), (g, e), (e, f)]]
        blocks = [(a, b), (c, d), (e, f, g)]
    name = "w" + kind + digits(labels)
    if name not in WITNESSES:
        args = []
        calls = []
        for t, s in zip(triples, signs):
            args.append(
                "(" + alabel(t) + " : " + sign(s * parity(t), area(sorted(t))) + ")"
            )
            calls.append(ah(t))
        for raw in duals:
            key = canonical(raw)
            n = dlabel(key)
            sig = dpar(raw)
            args.append("(" + n + " : " + sign(sig, bracket(key)) + ")")
            calls.append(cvt_dual(key, raw, n))
        obj = "{" + ", ".join("{" + ",".join(map(str, b)) + "}" for b in blocks) + "}"
        call = "singletonWitness" if kind == "s" else "crossingWitness"
        body = (
            f"theorem {name} {{x : Fin 7 → Point}}\n    "
            + "\n    ".join(args)
            + f" : IsTverbergPartition x {obj} :=\n"
        )
        body += (
            "  "
            + call
            + " x "
            + " ".join(map(str, labels))
            + " (partCheck (by decide))\n    "
            + " ".join(calls)
            + "\n"
        )
        WITNESSES[name] = body
    return name, triples, [canonical(raw) for raw in duals]


def matches(needed, assigned):
    return all(assigned.get(k) == v for k, v in needed.items())


def possible(needed, assigned):
    return all(k not in assigned or assigned[k] == v for k, v in needed.items())


def make_tree(cycles, parts, facts):
    """Split undetermined determinants until there are four witnesses or a strict cycle."""
    for needed, cycle in cycles:
        if matches(needed, facts):
            return "contr", cycle
    good = [w for needed, w in parts if matches(needed, facts)]
    if len(good) >= 4:
        return "done", good[:4]
    # Prefer a test that settles many nearly known witnesses or contradictions.
    weights = Counter()
    for needed, w in parts + cycles:
        if not possible(needed, facts):
            continue
        todo = [k for k in needed if k not in facts]
        for k in todo:
            weights[k] += 4 ** (3 - len(todo))
    assert weights
    key = max(weights, key=weights.get)
    return "split", key, *(make_tree(cycles, parts, {**facts, key: v}) for v in (1, -1))


def tree_proof(tree, units, T):
    """Translate the search tree into Lean eliminators and geometric witnesses."""
    o = oracle(T)
    rows = []

    def emit(depth, s):
        rows.append("  " * depth + s)

    def do(t, depth, names):
        def ensure(k):
            if k in names:
                return dlabel(k)
            _, raw = units[k]
            ab, cd, ef = raw
            label = dlabel(k)
            premises = [(*cd, ab[0]), (*cd, ab[1]), (*ef, ab[0]), (*ef, ab[1])]
            h = "(sign_unit " + " ".join(ah(z) for z in premises) + ")"
            emit(depth, "have " + label + " := " + cvt_dual(raw, k, h))
            names.add(k)
            return label

        def dual(raw):
            k = canonical(raw)
            return cvt_dual(k, raw, ensure(k))

        if t[0] == "done":
            calls = []
            for part in t[1]:
                n, areas, keys = witness(part)
                calls.append(
                    "("
                    + n
                    + " "
                    + " ".join([alabel(z) for z in areas] + [ensure(k) for k in keys])
                    + ")"
                )
            emit(depth, "exact four " + " ".join(calls) + " (by decide)")
        elif t[0] == "contr":
            ab, direction = t[1]
            cuts = []
            for cd, ef in zip(direction, direction[1:] + direction[:1]):
                raw = ab, cd, ef
                common = set(cd) & set(ef)
                if common:
                    c = common.pop()
                    j = next(i for i in cd if i != c)
                    k = next(i for i in ef if i != c)
                    base = (ab, (c, j), (c, k))
                    h = cvt_dual(
                        base,
                        raw,
                        f"(sign_shared (s := {bit(o(*ab, c))}) (t := {bit(o(c, j, k))}) "
                        + ah((*ab, c))
                        + " "
                        + ah((c, j, k))
                        + ")",
                    )
                else:
                    h = dual(raw)
                inputs = [(*cd, ab[0]), (*cd, ab[1]), (*ef, ab[0]), (*ef, ab[1])]
                cuts.append(
                    f"(cut_lt (s := {bit(o(*inputs[0]))}) (t := {bit(o(*inputs[2]))}) "
                    + " ".join(ah(z) for z in inputs)
                    + " "
                    + h
                    + ")"
                )
            emit(
                depth,
                "exact False.elim (lt_asymm ("
                + cuts[0]
                + ".trans "
                + cuts[1]
                + ") "
                + cuts[2]
                + ")",
            )
        else:
            _, key, t1, t2 = t
            n = dlabel(key)
            emit(
                depth,
                "rcases split" + digits(flatten(key)) + " hg with " + n + " | " + n,
            )
            for kid in (t1, t2):
                start = len(rows)
                do(kid, depth + 1, names | {key})
                rows[start] = (
                    rows[start][: (2 * depth)] + "· " + rows[start][2 * depth + 2 :]
                )

    do(tree, 1, set())
    return "\n".join(rows)


def hypothesis(T, keep):
    return "\n    ".join(
        "(" + alabel(t) + " : " + sign(T[t], area(t)) + ")" for t in keep
    )


PARAMS = {}


def generate_leaf(number, T):
    units, cycles, parts = diagrams(T)
    tree = make_tree(cycles, parts, {})
    proof = tree_proof(tree, units, T)
    keep = [t for t in TRIPLES if alabel(t) in proof]
    needs_gp = " hg " in proof
    PARAMS[number] = (keep, needs_gp)
    return (
        "theorem case"
        + str(number)
        + " {x : Fin 7 → Point}"
        + (" (hg : Generic x)" if needs_gp else "")
        + "\n    "
        + hypothesis(T, keep)
        + " : 4 ≤ (tverbergPartitions x).card := by\n"
        + proof
        + "\n"
    )


def orbit(T):
    # An extreme point can be chosen as the anchor precisely when its six
    # other rays admit a linear order with every oriented pair positive.
    o = oracle(T)
    for i in LABELS:
        rest = tuple(
            sorted(
                [v for v in LABELS if i != v],
                key=cmp_to_key(lambda a, b, pivot=i: -o(pivot, a, b)),
            )
        )
        if all(o(i, a, b) > 0 for a, b in combinations(rest, 2)):
            p = (i,) + rest
            yield p, tuple(o(*(p[v] for v in z)) for z in FREE)


def generate_representatives():
    ts = list(point_types())
    assert len(ts) == 908
    references = {}
    reps = {}
    for i, T in enumerate(ts):
        options = [(references[key], p) for p, key in orbit(T) if key in references]
        if not options:
            reps[i] = (i, LABELS)
            references[tuple(T[t] for t in FREE)] = i
        else:
            reps[i] = options[0]
    actual = [i for i in reps if reps[i][0] == i]
    batch = {}
    for j, i in enumerate(actual):
        k = j // 32
        batch.setdefault(k, []).append(generate_leaf(i, ts[i]))
    witness_files = []
    ws = sorted(WITNESSES)
    for start in range(0, len(ws), 70):
        fname = "Witness" + str(start // 70)
        write(
            fname,
            ["Cases.Symmetry", "PartCheck"],
            "\n".join(WITNESSES[k] for k in ws[start : start + 70]),
        )
        witness_files.append("Cases." + fname)
    write("Witnesses", witness_files, "")
    for k, items in batch.items():
        write("Group" + str(k), ["Cases.Witnesses", "Cases.Branch"], "\n".join(items))
    print(
        f"{len(actual)} representative order types, {len(ws)} oriented witness patterns"
    )
    return ts, reps, list(batch)


def dispatch(ts, reps, groups):
    """Prove exhaustiveness by splitting each oriented area in the kernel."""
    import re
    from collections import defaultdict

    inverse = {tuple(t[z] for z in FREE): i for i, t in enumerate(ts)}
    quads = list(combinations(range(1, 7), 4))
    subgroups = defaultdict(list)
    allreps = ["Cases.Group" + str(g) for g in groups]
    write("Representatives", allreps, "")
    subs = []

    def node_name(prefix):
        return "node" + "".join("p" if v == 1 else "n" for v in prefix)

    def render(prefix, stop_at):
        rows = []

        def emit(depth, s):
            rows.append("  " * depth + s)

        def rec(pref, depth):
            vals = dict(zip(FREE, pref))
            bad = bad_quad(vals, quads)
            if bad:
                q, w, sg = bad
                facet = list(combinations(q, 3))
                missing = next(i for i in range(4) if i not in w)
                a = q[3 - missing]
                args = []
                for k in w:
                    t = facet[k]
                    b = next(v for v in q if v not in t)
                    args.extend([alabel(t), alabel((0, a, b))])
                emit(
                    depth,
                    "exact False.elim (impossible"
                    + digits(w)
                    + bit(sg)
                    + " "
                    + " ".join(args)
                    + ")",
                )
            elif len(pref) == len(FREE):
                i = inverse[tuple(pref)]
                rep, p = reps[i]
                keep, generic = PARAMS[rep]
                if i == rep:
                    args = (["hg"] if generic else []) + [alabel(t) for t in keep]
                    emit(depth, "exact case" + str(i) + " " + " ".join(args))
                else:
                    v = "![" + ",".join(map(str, p)) + "]"
                    emit(
                        depth,
                        "let e : Equiv.Perm (Fin 7) := Equiv.ofBijective ("
                        + v
                        + " : Fin 7 → Fin 7) (by decide)",
                    )
                    args = (["(hg.comp e)"] if generic else []) + [
                        ah(tuple(p[z] for z in t)) for t in keep
                    ]
                    emit(
                        depth,
                        "exact (case"
                        + str(rep)
                        + " (x := x ∘ e) "
                        + " ".join(args)
                        + ").trans (count_comp_le x e)",
                    )
            elif len(pref) == stop_at:
                n = node_name(pref)
                subs.append(pref)
                emit(
                    depth,
                    "exact "
                    + n
                    + " hg hr "
                    + " ".join(alabel(t) for t in FREE[: len(pref)]),
                )
            else:
                t = FREE[len(pref)]
                emit(
                    depth,
                    "rcases signs (hg.area_ne (i := "
                    + str(t[0])
                    + ") (j := "
                    + str(t[1])
                    + ") (k := "
                    + str(t[2])
                    + ") (by decide) (by decide) (by decide)) with "
                    + alabel(t)
                    + " | "
                    + alabel(t),
                )
                for v in [1, -1]:
                    start = len(rows)
                    rec(pref + (v,), depth + 1)
                    rows[start] = (
                        rows[start][: 2 * depth] + "· " + rows[start][2 * depth + 2 :]
                    )

        rec(prefix, 1)
        body = "\n".join(rows)
        argused = lambda n: re.search(r"\b" + n + r"\b", body)
        anchors = [t for t in TRIPLES if not t[0] and argused(alabel(t))]
        name = node_name(prefix) if prefix else "radial_bound"
        inputs = "".join(
            "\n    (" + alabel(t) + " : " + sign(s, area(t)) + ")"
            for t, s in zip(FREE, prefix)
        )
        base = (
            ("set_option maxHeartbeats 800000 in\n" if prefix else "")
            + "theorem "
            + name
            + " {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)"
            + inputs
            + " :\n    4 ≤ (tverbergPartitions x).card := by\n"
        )
        for t in anchors:
            _, a, b = t
            base += (
                "  have "
                + alabel(t)
                + " : "
                + sign(1, area(t))
                + f" := hr {a} {b} (by decide) (by decide)\n"
            )
        return base + body + "\n"

    top = render((), 7)
    for k, pref in enumerate(subs):
        subgroups[k // 8].append(render(pref, 21))
    for g, items in subgroups.items():
        write(
            "Dispatch" + str(g),
            ["Cases.Representatives", "Cases.Impossible"],
            "\n".join(items),
        )
    write("Exhaustion", ["Cases.Dispatch" + str(k) for k in subgroups], top)
    print(len(subs), "prefixes;", len(subgroups), "dispatch modules")


if __name__ == "__main__":
    generate_symmetry()
    generate_impossible()
    ts, reps, groups = generate_representatives()
    dispatch(ts, reps, groups)
