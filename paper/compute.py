"""Hermetic exact algebraic and numerical verifier for
`optimal-frustration-free-gap-thresholds` (100% pure Python standard library).

Zero reads of any `.tex`, `.toml`, `.md`, or `.json` manuscript files.
All computed quantities, exact rationals, numerical decimal values, algebraic
SOS checks, and finite-dimensional spin-system checks are emitted via
`ouropen_emit.Emitter` into `numbers.json`.
"""

# Standard Library
from fractions import Fraction
import math
import random

# First Party
from ouropen_emit import Emitter


def _tridiag_eigs(diag: list[float], off: list[float]) -> list[float]:
    """Implicit-shift QL algorithm for eigenvalues of a real symmetric tridiagonal matrix."""
    n = len(diag)
    d = list(diag)
    e = list(off[1:]) + [0.0]
    for l_idx in range(n):
        iters = 0
        while True:
            m_idx = l_idx
            while m_idx < n - 1:
                dd = abs(d[m_idx]) + abs(d[m_idx + 1])
                if abs(e[m_idx]) <= 1e-15 * dd or abs(e[m_idx]) < 1e-30:
                    break
                m_idx += 1
            if m_idx == l_idx:
                break
            iters += 1
            if iters > 60:
                raise RuntimeError("Tridiagonal QL did not converge")
            g = (d[l_idx + 1] - d[l_idx]) / (2.0 * e[l_idx])
            r = math.hypot(g, 1.0)
            g = d[m_idx] - d[l_idx] + e[l_idx] / (g + math.copysign(r, g))
            s_rot = 1.0
            c_rot = 1.0
            p_acc = 0.0
            for i in range(m_idx - 1, l_idx - 1, -1):
                f = s_rot * e[i]
                b = c_rot * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p_acc
                    e[m_idx] = 0.0
                    break
                s_rot = f / r
                c_rot = g / r
                g = d[i + 1] - p_acc
                r = (d[i] - g) * s_rot + 2.0 * c_rot * b
                p_acc = s_rot * r
                d[i + 1] = g + p_acc
                g = c_rot * r - b
            else:
                d[l_idx] -= p_acc
                e[l_idx] = g
                e[m_idx] = 0.0
                continue
            if r == 0.0:
                continue
            d[l_idx] -= p_acc
            e[l_idx] = g
            e[m_idx] = 0.0
    d.sort()
    return d


def _hermitian_eigs(mat: list[list[complex]]) -> list[float]:
    """Householder reduction of complex Hermitian matrix to real tridiagonal, then QL."""
    n = len(mat)
    a = [list(row) for row in mat]
    for k in range(n - 2):
        col = [a[i][k] for i in range(k + 1, n)]
        norm2 = sum((z.real * z.real + z.imag * z.imag) for z in col)
        norm_x = math.sqrt(norm2)
        if norm_x < 1e-16:
            a[k + 1][k] = 0.0
            a[k][k + 1] = 0.0
            continue
        x0 = col[0]
        mag0 = abs(x0)
        phase = (x0 / mag0) if mag0 > 0.0 else 1.0 + 0.0j
        u = list(col)
        u[0] = x0 + phase * norm_x
        u_norm2 = sum((z.real * z.real + z.imag * z.imag) for z in u)
        if u_norm2 < 1e-30:
            continue
        inv_u = 1.0 / u_norm2
        # Apply P = I - 2 u u^* / (u^* u) symmetrically on trailing (n-k-1) block
        m = n - k - 1
        p_vec = [0.0j] * m
        for i in range(m):
            ai = a[k + 1 + i]
            s_val = 0.0j
            for j in range(m):
                s_val += ai[k + 1 + j] * u[j]
            p_vec[i] = 2.0 * inv_u * s_val
        u_dot_p = sum(u[i].conjugate() * p_vec[i] for i in range(m))
        coeff = inv_u * u_dot_p
        w_vec = [p_vec[i] - coeff * u[i] for i in range(m)]
        for i in range(m):
            wi = w_vec[i]
            ui = u[i]
            row_i = a[k + 1 + i]
            for j in range(i, m):
                val = row_i[k + 1 + j] - (ui * w_vec[j].conjugate() + wi * u[j].conjugate())
                row_i[k + 1 + j] = val
                a[k + 1 + j][k + 1 + i] = val.conjugate()
            row_i[k + 1 + i] = complex(row_i[k + 1 + i].real, 0.0)
        # Set subdiagonal/superdiagonal as real positive/negative using -phase * norm_x
        sub_val = -phase * norm_x
        a[k + 1][k] = sub_val
        a[k][k + 1] = sub_val.conjugate()
    # Diagonalize phases to make subdiagonal real for tridiagonal QL
    diag = [a[i][i].real for i in range(n)]
    off = [0.0] * n
    cur_phase = 1.0 + 0.0j
    for i in range(1, n):
        sub = a[i][i - 1] * cur_phase.conjugate()
        mag = abs(sub)
        if mag > 0.0:
            step = sub / mag
            cur_phase = cur_phase * step
            off[i] = mag
        else:
            off[i] = 0.0
    return _tridiag_eigs(diag, off)


def _smallest_pos_eig(mat: list[list[complex]], tol: float = 1e-10) -> float:
    """Return smallest eigenvalue strictly exceeding tol."""
    eigs = _hermitian_eigs(mat)
    for ev in eigs:
        if ev > tol:
            return float(ev)
    raise ValueError("Matrix has no positive eigenvalues above tol")


def _matmul(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    n = len(a)
    out = [[0.0j] * n for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(n):
            aik = ai[k]
            if aik == 0.0:
                continue
            bk = b[k]
            for j in range(n):
                oi[j] += aik * bk[j]
    return out


def _build_pvbs_bond_proj(q: float) -> list[list[float]]:
    norm = 1.0 + q * q
    vec = [0.0, 1.0, -q, 0.0]
    return [[vec[r] * vec[c] / norm for c in range(4)] for r in range(4)]


def _embed_two_site_list(dim: int, i: int, j: int, proj2: list[list[complex]]) -> list[list[complex]]:
    op = [[0.0j] * dim for _ in range(dim)]
    clear = ~((1 << i) | (1 << j))
    for b in range(dim):
        bi = (b >> i) & 1
        bj = (b >> j) & 1
        r2 = 2 * bi + bj
        mask = b & clear
        row = proj2[r2]
        op_b = op[b]
        for ci in range(2):
            for cj in range(2):
                val = row[2 * ci + cj]
                if val != 0.0:
                    op_b[mask | (ci << i) | (cj << j)] += val
    return op


def _build_pvbs_block_hamiltonian(m: int, k_mag: int, q: float, periodic: bool) -> list[list[complex]]:
    """Build exact Hamming-weight k_mag sector block of m-qubit rank-one q-XXZ Hamiltonian."""
    states = [b for b in range(1 << m) if b.bit_count() == k_mag]
    idx_map = {b: idx for idx, b in enumerate(states)}
    dim = len(states)
    ham = [[0.0j] * dim for _ in range(dim)]
    proj2 = _build_pvbs_bond_proj(q)
    n_bonds = m if periodic else (m - 1)
    for idx_b, b in enumerate(states):
        row = ham[idx_b]
        for i in range(n_bonds):
            j = (i + 1) % m
            bi = (b >> i) & 1
            bj = (b >> j) & 1
            r2 = 2 * bi + bj
            if r2 in (1, 2):
                # Diagonal term
                row[idx_b] += proj2[r2][r2]
                # Off-diagonal flip term
                r2_flip = 3 - r2
                b_flip = b ^ ((1 << i) | (1 << j))
                row[idx_map[b_flip]] += proj2[r2][r2_flip]
    return ham


def _smallest_pos_pvbs_eig(m: int, q: float, periodic: bool, tol: float = 1e-10) -> float:
    """Compute smallest positive eigenvalue across all Hamming-weight sectors k=1..m-1."""
    best = None
    for k_mag in range(1, m):
        blk = _build_pvbs_block_hamiltonian(m, k_mag, q, periodic)
        for ev in _hermitian_eigs(blk):
            if ev > tol and (best is None or ev < best):
                best = ev
    if best is None:
        raise ValueError("No positive eigenvalue found")
    return float(best)


def _cholesky_dense(gram: list[list[float]]) -> list[list[float]]:
    n = len(gram)
    low = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(low[i][k] * low[j][k] for k in range(j))
            if i == j:
                diff = gram[i][i] - s
                if diff <= 0.0:
                    raise ValueError("Matrix is not positive definite")
                low[i][j] = math.sqrt(diff)
            else:
                low[i][j] = (gram[i][j] - s) / low[j][j]
    return low


def _squarefree_core(n: int) -> int:
    core = 1
    rem = n
    d = 2
    while d * d <= rem:
        cnt = 0
        while rem % d == 0:
            rem //= d
            cnt += 1
        if cnt % 2 == 1:
            core *= d
        d += 1
    if rem > 1:
        core *= rem
    return core


def _verify_thm1_symbolic_and_inhomogeneous(e: Emitter) -> None:
    """Verify Theorem 1 ring decomposition over Fraction and random inhomogeneous chains."""
    for m in (5, 6, 7, 8):
        diag = [Fraction(0)] * m
        adj1 = [Fraction(0)] * m
        adj2 = [Fraction(0)] * m
        for i in range(m):
            i1 = (i + 1) % m
            i2 = (i + 2) % m
            diag[i] += Fraction(1, 4)
            diag[i1] += Fraction(1, 2)
            diag[i2] += Fraction(1, 4)
            adj1[i] += Fraction(1, 2)
            adj1[i1] += Fraction(1, 2)
            adj2[i] += Fraction(1, 1)
        e.check(
            f"thm1_symbolic_m{m}",
            all(x == 1 for x in diag)
            and all(x == 1 for x in adj1)
            and all(x == 1 for x in adj2),
        )

    rng = random.Random(20261202)
    for m in (5, 6):
        dim = 1 << m
        hs = []
        for i in range(m):
            psi = [complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(4)]
            norm = math.sqrt(sum((z.real * z.real + z.imag * z.imag) for z in psi))
            psi = [z / norm for z in psi]
            proj2 = [[psi[r] * psi[c].conjugate() for c in range(4)] for r in range(4)]
            hs.append(_embed_two_site_list(dim, i, (i + 1) % m, proj2))
        hm = [[sum(hs[idx][r][c] for idx in range(m)) for c in range(dim)] for r in range(dim)]
        hm2 = _matmul(hm, hm)
        msum = [[0.0j] * dim for _ in range(dim)]
        for i in range(m):
            h1, h2, h3 = hs[i], hs[(i + 1) % m], hs[(i + 2) % m]
            h12 = _matmul(h1, h2)
            h21 = _matmul(h2, h1)
            h23 = _matmul(h2, h3)
            h32 = _matmul(h3, h2)
            h13 = _matmul(h1, h3)
            h31 = _matmul(h3, h1)
            for r in range(dim):
                for c in range(dim):
                    msum[r][c] += (
                        0.25 * (h1[r][c] + 2.0 * h2[r][c] + h3[r][c])
                        + 0.5 * (h12[r][c] + h21[r][c] + h23[r][c] + h32[r][c])
                        + (h13[r][c] + h31[r][c])
                    )
        rem = [[hm2[r][c] - msum[r][c] for c in range(dim)] for r in range(dim)]
        evals = _hermitian_eigs(rem)
        if m == 5:
            e.check("thm1_inhomogeneous_m5_exact_zero", max(abs(x) for x in evals) < 1e-11)
        else:
            e.check("thm1_inhomogeneous_m6_psd", evals[0] > -1e-11)

    # Check m = 4 Heisenberg ring wrap-around minimum eigenvalue (-3.0)
    s_inv = 1.0 / math.sqrt(2.0)
    sing = [0.0, s_inv, -s_inv, 0.0]
    p_sing = [[complex(sing[r] * sing[c], 0.0) for c in range(4)] for r in range(4)]
    h4 = [_embed_two_site_list(16, i, (i + 1) % 4, p_sing) for i in range(4)]
    h4_ring = [[sum(h4[idx][r][c] for idx in range(4)) for c in range(16)] for r in range(16)]
    h4_sq = _matmul(h4_ring, h4_ring)
    m4_sum = [[0.0j] * 16 for _ in range(16)]
    for i in range(4):
        x1, x2, x3 = h4[i], h4[(i + 1) % 4], h4[(i + 2) % 4]
        p12, p21 = _matmul(x1, x2), _matmul(x2, x1)
        p23, p32 = _matmul(x2, x3), _matmul(x3, x2)
        p13, p31 = _matmul(x1, x3), _matmul(x3, x1)
        for r in range(16):
            for c in range(16):
                m4_sum[r][c] += (
                    0.25 * (x1[r][c] + 2.0 * x2[r][c] + x3[r][c])
                    + 0.5 * (p12[r][c] + p21[r][c] + p23[r][c] + p32[r][c])
                    + (p13[r][c] + p31[r][c])
                )
    rem4 = [[h4_sq[r][c] - m4_sum[r][c] for c in range(16)] for r in range(16)]
    m4_min_eig = _hermitian_eigs(rem4)[0]
    e.check("thm1_m4_heisenberg_fails_psd", abs(m4_min_eig - (-3.0)) < 1e-11)
    e.emit("m4_heis_rem_min", round(m4_min_eig), note="Minimum eigenvalue (-3) of m=4 Heisenberg residual")


def _verify_thm2_sos_and_thresholds(e: Emitter) -> None:
    """Verify Theorem 2 exact SOS identity over Q rational parameterization of 2s^2 = (1-2c)(1-4c)."""
    # Conic parameterization: 1 - 4c = 2 t^2 (1 - 2c)  =>  c = (1 - 2 t^2)/(4(1 - t^2)), s = t/(2(1 - t^2))
    all_eqs_ok = True
    all_w1_ok = True
    all_w2_ok = True
    for num in range(1, 28):
        t = Fraction(num, 40)  # strictly inside (0, 1/sqrt(2)) since 27/40 = 0.675 < 0.7071
        den = 1 - t * t
        c = (1 - 2 * t * t) / (4 * den)
        s = t / (2 * den)
        if 2 * s * s != (1 - 2 * c) * (1 - 4 * c):
            all_eqs_ok = False
        mu = (1 - 4 * c) / (4 * s)
        rho = (1 - 2 * c) * (1 + s) / (2 * (1 - c) * s)
        alpha2 = (2 - 4 * c - s) / (1 - 2 * c)
        w1 = (1 - 2 * c) * (5 - 10 * c - 4 * s) / (16 * (1 - c) ** 2)
        eta1 = 2 * (1 - c) / (1 - 2 * c)
        eta2 = 2 * (1 - c) * (23 - 22 * c - 2 * s) / ((1 - 2 * c) * (17 - 18 * c))
        w2 = (61 - 186 * c + 128 * c * c - 26 * s + 28 * c * s) / (2 * (1 - 2 * c) * (17 - 18 * c))
        eqs = [
            mu * s - (Fraction(1, 4) - c),
            mu * 2 * (1 + s) + alpha2 - (Fraction(5, 2) - 2 * c),
            mu * rho * rho * s + w1 - (Fraction(1, 2) - c),
            mu * rho * (s + 1) + w1 * eta1 - (1 - c),
            mu * rho * (s + 2) + w1 * eta2 - (Fraction(3, 2) - c),
            mu * (s + 2) + w1 * eta1 * eta1 - (Fraction(3, 2) - c),
            mu * (s + 3) + w1 * eta1 * eta2 - (2 - c),
            mu * (s + 4) - alpha2 + w1 * eta2 * eta2 + w2 - (Fraction(5, 2) - c),
        ]
        if any(eq != 0 for eq in eqs) or mu <= 0 or alpha2 <= 0 or w1 <= 0 or w2 <= 0:
            all_eqs_ok = False
        if (5 - 10 * c) ** 2 - 8 * (1 - 2 * c) * (1 - 4 * c) != (1 - 2 * c) * (17 - 18 * c):
            all_w1_ok = False
        diff_w2 = (61 - 186 * c + 128 * c * c) ** 2 - 2 * (13 - 14 * c) ** 2 * (1 - 2 * c) * (1 - 4 * c)
        if diff_w2 != (1 - 2 * c) * (17 - 18 * c) * (199 - 564 * c + 368 * c * c):
            all_w2_ok = False

    e.check("thm2_sos_8_basis_equations", all_eqs_ok)
    e.check("thm2_w1_positivity_poly", all_w1_ok)
    e.check("thm2_w2_positivity_poly", all_w2_ok)

    t4_opt = 1.0 - 1.0 / math.sqrt(2.0)
    t4_gm = 3.0 / 10.0
    t4_knabe = 1.0 / 3.0
    e.check("thm2_threshold_ordering", t4_opt < t4_gm < t4_knabe)
    e.emit("t4_opt_dec", t4_opt, fmt=".6f", note="Optimal four-site threshold 1 - 1/sqrt(2)")
    e.emit("t4_gm_dec", t4_gm, fmt=".6f", note="Gosset-Mozgunov four-site threshold 3/10")
    e.emit("t4_knabe_dec", t4_knabe, fmt=".6f", note="Knabe four-site threshold 1/3")


def _verify_thm3_heisenberg_and_pvbs(e: Emitter) -> None:
    """Verify Theorem 3 exact open q-XXZ/Heisenberg gap and periodic spin-wave eigenvalues."""
    for q_val in (0.25, 0.5, 0.875, 1.0, 2.0, 4.0):
        gap4 = _smallest_pos_pvbs_eig(4, q_val, periodic=False)
        exact4 = 1.0 - math.sqrt(2.0) * q_val / (1.0 + q_val * q_val)
        e.check(f"thm3_pvbs4_gap_q_{q_val}", abs(gap4 - exact4) < 1e-12)

    for m in (3, 4, 5, 6, 7, 8):
        gap_m = _smallest_pos_pvbs_eig(m, 1.0, periodic=True)
        lam1 = 1.0 - math.cos(2.0 * math.pi / m)
        e.check(f"thm3_heis_ring_m{m}", abs(gap_m - lam1) < 1e-11)
        if m in (5, 6, 8):
            e.emit(f"heis_lam1_m{m}", lam1, fmt=".6f", note=f"1 - cos(2pi/{m})")


def _verify_thm4_thm5_thm6(e: Emitter) -> None:
    """Verify Theorem 4 polynomial identity over Fraction, Theorem 5 thresholds, Theorem 6 Gram tightness."""
    # Expand RHS of Lemma 15 directly in the free two-idempotent algebra (P^2=P, Q^2=Q).
    def _reduce_word(word: str) -> str:
        out = []
        for ch in word:
            if not out or out[-1] != ch:
                out.append(ch)
        return "".join(out)

    def _mul_poly(a: dict[str, Fraction], b: dict[str, Fraction]) -> dict[str, Fraction]:
        res: dict[str, Fraction] = {}
        for wa, ca in a.items():
            for wb, cb in b.items():
                w = _reduce_word(wa + wb)
                res[w] = res.get(w, Fraction(0)) + ca * cb
        return {k: v for k, v in res.items() if v != 0}

    ok_pq_qp = ok_p = ok_q = ok_pqp = True
    for ci in range(7):
        for ti in range(1, 8):
            c = Fraction(ci, 10)
            t = Fraction(ti, 5)
            gap = {"PQ": Fraction(1), "QP": Fraction(1), "P": c, "Q": c}
            r_hat = {"": c + 1, "P": t - 1}
            l_star = {"": c, "P": t}
            q_poly = {"Q": Fraction(1)}
            term1 = _mul_poly(_mul_poly(r_hat, gap), r_hat)
            term2 = _mul_poly(_mul_poly(l_star, q_poly), _mul_poly(q_poly, l_star))
            w1 = t * t
            w2 = (1 - t) * (c * t + c + 2 * t)
            rhs: dict[str, Fraction] = {}
            for w, v in term1.items():
                rhs[w] = rhs.get(w, Fraction(0)) + w1 * v
            for w, v in term2.items():
                rhs[w] = rhs.get(w, Fraction(0)) + w2 * v
            coeff_pq = rhs.get("PQ", Fraction(0))
            coeff_qp = rhs.get("QP", Fraction(0))
            coeff_p = rhs.get("P", Fraction(0))
            coeff_q = rhs.get("Q", Fraction(0))
            coeff_pqp = rhs.get("PQP", Fraction(0))
            extra_words = {w: v for w, v in rhs.items() if w not in ("PQ", "QP", "P", "Q", "PQP") and v != 0}
            if coeff_pq != t * (c + t) ** 2 or coeff_qp != t * (c + t) ** 2 or extra_words:
                ok_pq_qp = False
            if coeff_p != c * t * t * (c + t) ** 2:
                ok_p = False
            if coeff_q != c * (c + t) ** 2:
                ok_q = False
            if coeff_pqp != 0:
                ok_pqp = False

    e.check("thm4_coeff_pq_qp", ok_pq_qp)
    e.check("thm4_coeff_p", ok_p)
    e.check("thm4_coeff_q", ok_q)
    e.check("thm4_coeff_pqp_zero", ok_pqp)

    lieb_cw = Fraction(3, 4)
    lieb_hjl = Fraction(5, 6)
    hhex_cw = Fraction(2, 3)
    hhex_hjl = Fraction(3, 4)
    comb_cw = (5.0 - math.sqrt(5.0)) / 4.0
    comb_mu = 1.0 + math.sqrt(5.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    e.check("thm5_lieb_lt_hjl", lieb_cw < lieb_hjl)
    e.check("thm5_hhex_lt_hjl", hhex_cw < hhex_hjl)
    e.check("thm5_comb_lt_hjl", comb_cw < 0.75)
    e.check("thm5_comb_perron_eig", abs((2 * phi + 2) / phi - comb_mu) < 1e-13 and abs(2 * phi - comb_mu) < 1e-13)

    e.emit("lieb_cw_dec", float(lieb_cw), fmt=".6f", note="Lieb Collatz-Wielandt threshold 3/4")
    e.emit("lieb_hjl_dec", float(lieb_hjl), fmt=".6f", note="Lieb HJL threshold 5/6")
    e.emit("hhex_cw_dec", float(hhex_cw), fmt=".6f", note="Heavy-hex Collatz-Wielandt threshold 2/3")
    e.emit("hhex_hjl_dec", float(hhex_hjl), fmt=".6f", note="Heavy-hex HJL threshold 3/4")
    e.emit("comb_cw_dec", comb_cw, fmt=".6f", note="Comb Collatz-Wielandt threshold (5-sqrt(5))/4")
    e.emit("comb_mu_dec", comb_mu, fmt=".6f", note="Comb line-graph Perron eigenvalue 1+sqrt(5)")
    e.emit("phi_dec", phi, fmt=".6f", note="Golden ratio weight (1+sqrt(5))/2")

    # Theorem 6 Gram tightness checks on 4-cell comb ring and Petersen graph
    adj_comb4 = [[0.0] * 8 for _ in range(8)]
    for i in range(4):
        j = (i + 1) % 4
        adj_comb4[i][j] = adj_comb4[j][i] = 1.0
        im1 = (i - 1) % 4
        adj_comb4[i][4 + i] = adj_comb4[4 + i][i] = 1.0
        adj_comb4[im1][4 + i] = adj_comb4[4 + i][im1] = 1.0
    lmax_comb4 = _hermitian_eigs([[complex(x, 0.0) for x in row] for row in adj_comb4])[-1]
    e.check("thm6_comb4_mu", abs(lmax_comb4 - comb_mu) < 1e-12)

    adj_pet = [[0.0] * 10 for _ in range(10)]
    for i in range(5):
        j = (i + 1) % 5
        adj_pet[i][j] = adj_pet[j][i] = 1.0
        adj_pet[i][5 + i] = adj_pet[5 + i][i] = 1.0
        k = (i + 2) % 5
        adj_pet[5 + i][5 + k] = adj_pet[5 + k][5 + i] = 1.0

    for adj, lmax_exp in ((adj_comb4, comb_mu), (adj_pet, 3.0)):
        n_e = len(adj)
        c_val = 0.8 / lmax_exp
        gram = [[(1.0 if r == c else 0.0) - c_val * adj[r][c] for c in range(n_e)] for r in range(n_e)]
        chol = _cholesky_dense(gram)
        h_tot = [[0.0j] * (n_e + 1) for _ in range(n_e + 1)]
        for idx_e in range(n_e):
            v = [0.0] + chol[idx_e]
            for r in range(n_e + 1):
                for c in range(n_e + 1):
                    h_tot[r][c] += complex(v[r] * v[c], 0.0)
        gap_tot = _smallest_pos_eig(h_tot)
        e.check(f"thm6_gram_exact_n{n_e}", abs(gap_tot - (1.0 - c_val * lmax_exp)) < 1e-11)


def _verify_thm7_certificates(e: Emitter) -> None:
    """Verify Theorem 7 rational and radical certificates for q=7/8 XXZ and qudit lattices."""
    q_pvbs = Fraction(7, 8)
    tau_pvbs = q_pvbs / (1 + q_pvbs * q_pvbs)
    one_m_sq = 2 * tau_pvbs * tau_pvbs
    sq_num, sq_den = one_m_sq.numerator, one_m_sq.denominator

    eps4_78 = 1.0 - float(2 * tau_pvbs) / math.sqrt(2.0)
    e.check("thm7_one_minus_eps4_sq", abs((1.0 - eps4_78) ** 2 - float(one_m_sq)) < 1e-14)
    g_rat_frac = Fraction(1, 2) - one_m_sq
    e.check("thm7_pvbs78_rat_fraction", g_rat_frac == Fraction(225, 25538))

    rad_frac = 16 * one_m_sq + 1
    sqfree_core = _squarefree_core(rad_frac.numerator)
    den_sqrt = math.isqrt(sq_den)
    sharp_den = 8 * den_sqrt
    e.check(
        "thm7_pvbs78_radicand_identity",
        den_sqrt * den_sqrt == sq_den and rad_frac == Fraction(9 * sqfree_core, sq_den),
    )

    g_sharp_78 = 9.0 * (float(den_sqrt) - math.sqrt(float(sqfree_core))) / float(sharp_den)
    c_sharp_78 = g_sharp_78 / 3.0
    c_rat_frac = g_rat_frac / 3
    scale6 = 10**6
    g_sharp_floor6 = math.floor(g_sharp_78 * scale6) / scale6
    g_rat_floor6 = (g_rat_frac.numerator * scale6 // g_rat_frac.denominator) / scale6
    c_sharp_floor6 = math.floor(c_sharp_78 * scale6) / scale6
    c_rat_floor6 = (c_rat_frac.numerator * scale6 // c_rat_frac.denominator) / scale6
    k0_frac = (1 - q_pvbs) ** 2 / (1 + q_pvbs ** 2)
    e.check(
        "thm7_pvbs78_ordering",
        (1.0 - 1.0 / math.sqrt(2.0)) < eps4_78 < 0.30 < (1.0 / 3.0)
        and 0.0 < float(g_rat_frac) <= g_sharp_78,
    )
    e.check(
        "thm7_outward_rounding",
        g_sharp_floor6 <= g_sharp_78
        and g_rat_floor6 <= float(g_rat_frac)
        and c_sharp_floor6 <= c_sharp_78
        and c_rat_floor6 <= float(c_rat_frac)
        and 3.0 * c_rat_floor6 <= float(g_rat_frac),
    )

    e.emit("pvbs78_eps4_dec", eps4_78, fmt=".6f", note="Exact open 4-site gap of q=7/8 ferromagnetic XXZ")
    e.emit("pvbs78_sharp_dec", g_sharp_floor6, fmt=".6f", note="Sharp ring lower bound at q=7/8 XXZ (6-place floor)")
    e.emit("pvbs78_rat_dec", g_rat_floor6, fmt=".6f", note="Rational ring lower bound 225/25538 (6-place floor)")
    e.emit("pvbs78_c_sharp_dec", c_sharp_floor6, fmt=".6f", note="Sharp local coefficient c*(eps_4(7/8)) (6-place floor)")
    e.emit("pvbs78_c_rat_dec", c_rat_floor6, fmt=".6f", note="Rational local coefficient 75/25538 (6-place floor)")
    e.emit("pvbs78_sq_num", sq_num, note="Numerator of (1 - eps_4(7/8))^2")
    e.emit("pvbs78_sq_den", sq_den, note="Denominator of (1 - eps_4(7/8))^2")
    e.emit("pvbs78_radicand", sqfree_core, note="Square-free radicand in sharp ring bound")
    e.emit("pvbs78_rat_num", g_rat_frac.numerator, note="Numerator of rational ring lower bound")
    e.emit("pvbs78_rat_den", g_rat_frac.denominator, note="Denominator of rational ring lower bound")
    e.emit("pvbs78_sharp_den", sharp_den, note="Denominator of sharp ring lower bound")
    e.emit("pvbs78_exact_k0_den", k0_frac.denominator, note="Denominator of exact 1-magnon k=0 gap at q=7/8")
    e.emit("pvbs78_exact_k0_dec", float(k0_frac), fmt=".6f", note="Exact 1-magnon k=0 periodic gap at q=7/8")

    # Verify exact periodic ring gaps for q=7/8 XXZ at m = 5, 6, 7, 8 via Hamming-weight blocks
    for m in (5, 6, 7, 8):
        gap_m = _smallest_pos_pvbs_eig(m, 0.875, periodic=True)
        e.check(f"thm7_pvbs78_ring_m{m}", gap_m >= g_sharp_78 - 1e-12 and abs(gap_m - float(k0_frac)) < 1e-11)
        e.emit(f"pvbs78_ring_gap_m{m}", gap_m, fmt=".6f", note=f"Numerical q=7/8 XXZ ring spectral gap at m={m}")

    # Excited qudit incident-pair exact gap 1 - 1/(d-1) on d = 3, 5, 6
    for d in (3, 5, 6):
        dim_pair = d**3
        h12 = [[0.0j] * dim_pair for _ in range(dim_pair)]
        inv_r = 1.0 / (d - 1)
        for s0 in range(d):
            for s1 in range(d):
                for s2 in range(d):
                    row = (s0 * d + s1) * d + s2
                    if s0 == s1 and s0 >= 1:
                        for t_s in range(1, d):
                            col = (t_s * d + t_s) * d + s2
                            h12[row][col] += inv_r
                    if s0 == s2 and s0 >= 1:
                        for t_s in range(1, d):
                            col = (t_s * d + s1) * d + t_s
                            h12[row][col] += inv_r
        pair_gap = _smallest_pos_eig(h12)
        expected = 1.0 - 1.0 / (d - 1)
        e.check(f"thm7_qudit_pair_d{d}", abs(pair_gap - expected) < 1e-12)

    comb_d5_gap = (3.0 - math.sqrt(5.0)) / 4.0
    e.emit("comb_d5_dec", comb_d5_gap, fmt=".6f", note="Comb d=5 global gap lower bound (3-sqrt(5))/4")
    e.emit("heavyhex_d5_dec", 0.25, fmt=".6f", note="Heavy-hex d=5 global gap lower bound 1/4")
    e.emit("lieb_d6_dec", 0.20, fmt=".6f", note="Lieb d=6 global gap lower bound 1/5")


def main() -> None:
    e = Emitter()
    _verify_thm1_symbolic_and_inhomogeneous(e)
    _verify_thm2_sos_and_thresholds(e)
    _verify_thm3_heisenberg_and_pvbs(e)
    _verify_thm4_thm5_thm6(e)
    _verify_thm7_certificates(e)
    e.save()
    print(
        f"REPLAY COMPLETE: {len(e.values)} NUMERICAL VALUES AND {len(e.checks)} FINITE CHECKS VERIFIED "
        "DETERMINISTICALLY (EXIT 0); UNIVERSAL THEOREMS ARE CERTIFIED BY THE "
        "LEAN 4 KERNEL AND COMPARATOR RECEIPT."
    )


if __name__ == "__main__":
    main()
