#!/usr/bin/env python3
"""
50-digit high-precision verification (mpmath) + independent Laguerre-FEM 4D PDE
verification for:
"Sharp Dimensional Dichotomy and Asymptotically Sharp Critical Coupling for
Negative Robin Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).
"""

import mpmath as mp
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import eval_laguerre
from numpy.polynomial.laguerre import laggauss


def verify_50_digit_benchmarks():
    mp.mp.dps = 65

    # 1. Exact 50-digit roots for phi_pw in n=4 (d=3)
    s7 = mp.sqrt(7)
    f_out = lambda mu: s7 * mp.cos(s7 * mu) * mp.cosh(mu) + mp.sin(s7 * mu) * mp.sinh(mu)
    f_in = lambda mu: s7 * mp.cosh(s7 * mu) * mp.cos(mu) - mp.sinh(s7 * mu) * mp.sin(mu)

    mu_out = mp.findroot(f_out, mp.mpf("0.6765334935"))
    kappa_out = 4 * mu_out * mu_out
    assert abs(f_out(mu_out)) < mp.mpf("1e-60")

    mu_in = mp.findroot(f_in, mp.mpf("1.2105208664"))
    kappa_in = 4 * mu_in * mu_in
    assert abs(f_in(mu_in)) < mp.mpf("1e-60")

    ratio = kappa_in / kappa_out

    print(f"mu_out    = {mp.nstr(mu_out, 50)}")
    print(f"kappa_out = {mp.nstr(kappa_out, 50)}")
    print(f"mu_in     = {mp.nstr(mu_in, 50)}")
    print(f"kappa_in  = {mp.nstr(kappa_in, 50)}")
    print(f"ratio     = {mp.nstr(ratio, 50)}")

    assert mp.mpf("1.830790271") < kappa_out < mp.mpf("1.830790272")
    assert mp.mpf("5.861443071") < kappa_in < mp.mpf("5.861443072")
    assert mp.mpf("3.2015917") < ratio < mp.mpf("3.2015918")

    # 2. Verify sharp 1D orthogonal-complement trace constant 2*beta to 50 digits
    for beta_str in ["0.5", "1.0", "2.7", "5.0"]:
        beta = mp.mpf(beta_str)
        orth = mp.quad(lambda t: (1 - 2 * beta * t) * mp.exp(-2 * beta * t), [0, mp.inf])
        assert abs(orth) < mp.mpf("1e-55")
        lhs_norm2 = mp.quad(lambda t: (2 * beta * mp.exp(-beta * t)) ** 2, [0, mp.inf])
        assert abs(lhs_norm2 - 2 * beta) < mp.mpf("1e-55")

        orth2 = mp.quad(
            lambda t: (1 - 4 * beta * t + 2 * beta * beta * t * t) * mp.exp(-2 * beta * t),
            [0, mp.inf],
        )
        assert abs(orth2) < mp.mpf("1e-55")
        norm2_w2 = mp.quad(
            lambda t: ((-4 * beta + 4 * beta * beta * t) * mp.exp(-beta * t)) ** 2,
            [0, mp.inf],
        )
        assert abs(norm2_w2 - 4 * beta) < mp.mpf("1e-55")
        assert norm2_w2 > 2 * beta

    # 3. Direct first-principles 50-digit verification of Corollary 1.4 (eps=1/4, beta=1):
    #    Evaluate the TRUE functions s(r) = sqrt(1 + (9/4)*r^2*(1-r^2)^4) - 1 and r^2 * s(r)!
    eps = mp.mpf("0.25")
    M2 = mp.mpf(576) / mp.mpf(3125)
    R_M = mp.sqrt(1 + M2)
    K_M = R_M * R_M - (R_M - 1) / 2
    pref_exact = (32 * K_M / ((3 - R_M) ** 2)) * mp.exp(2 * eps)

    s_true = lambda r: mp.sqrt(1 + (mp.mpf(9) / 4) * r * r * ((1 - r * r) ** 4)) - 1

    # (a) Exact Hardy supremum sup_{r in [0,1]} r^2 * s_true(r) (solving derivative = 0 near r = 1/sqrt(3)):
    #     d/dt [ t * (sqrt(1 + (9/4)*t*(1-t)^4) - 1) ] = 0
    g_t = lambda t: t * (mp.sqrt(1 + (mp.mpf(9) / 4) * t * ((1 - t) ** 4)) - 1)
    dg_t = lambda t: mp.diff(g_t, t)
    t_star = mp.findroot(dg_t, mp.mpf("0.335"))
    sup_r2_s_exact = g_t(t_star)
    hardy_lhs_exact = pref_exact * sup_r2_s_exact
    print(f"Exact sup r^2 s(r)            = {mp.nstr(sup_r2_s_exact, 50)}")
    print(f"Exact Hardy LHS (eps=1/4)     = {mp.nstr(hardy_lhs_exact, 50)}")
    # Confirm Hardy LHS > 1/4 (fails at n=4) and < 110/243 < 1 (passes for all n >= 5)!
    assert hardy_lhs_exact > mp.mpf("0.25")
    assert hardy_lhs_exact < mp.mpf(110) / mp.mpf(243) < mp.mpf(1)

    # (b) Exact n=4 Sobolev norm ||s_true||_{L^{3/2}(R^3)} and S_3 = 3*(pi/2)^{4/3}:
    int_s32 = 4 * mp.pi * mp.quad(lambda r: (s_true(r) ** mp.mpf("1.5")) * r * r, [0, 1])
    norm_s_32 = int_s32 ** (mp.mpf(2) / mp.mpf(3))
    S_3 = 3 * ((mp.pi / 2) ** (mp.mpf(4) / mp.mpf(3)))
    sobolev_lhs_exact = pref_exact * norm_s_32
    sobolev_ratio_exact = sobolev_lhs_exact / S_3
    print(f"Exact ||s||_{{L^{{3/2}}(R^3)}}   = {mp.nstr(norm_s_32, 50)}")
    print(f"Exact S_3                     = {mp.nstr(S_3, 50)}")
    print(f"Exact n=4 Sobolev LHS         = {mp.nstr(sobolev_lhs_exact, 50)}")
    print(f"Exact n=4 Sobolev LHS / S_3   = {mp.nstr(sobolev_ratio_exact, 50)}")
    assert sobolev_lhs_exact < S_3
    assert sobolev_ratio_exact < mp.mpf(11) / mp.mpf(32) < mp.mpf(1)

    # 4. Verify n=3 logarithmic radial integral bound to 50 digits
    for R0_s, R_s in [("1.0", "2.0"), ("1.0", "10.0"), ("0.5", "50.0")]:
        R0, R = mp.mpf(R0_s), mp.mpf(R_s)
        L = mp.log(R / R0)
        exact_int = mp.quad(lambda r: 2 * mp.pi * r * (mp.log(R / r) / L) ** 2, [R0, R])
        bound = mp.pi * R * R / (2 * L * L)
        closed = (mp.pi / (2 * L * L)) * (R * R - R0 * R0 * (2 * L * L + 2 * L + 1))
        assert abs(exact_int - closed) < mp.mpf("1e-52")
        assert exact_int < bound

    print("[PASS] 50-digit mpmath certifications passed.")


def laguerre_fem_4d_min_eig(eps, beta, sign=-1, Nr=48, K=6, Rmax=3.0):
    nodes_s, weights_s = laggauss(2 * K + 4)
    P = np.zeros((K, len(nodes_s)))
    DP = np.zeros((K, len(nodes_s)))
    for k in range(K):
        P[k] = eval_laguerre(k, nodes_s)
        if k > 0:
            DP[k] = -2.0 * np.sum(P[:k], axis=0)
    M_t = (P * weights_s) @ P.T
    C_t = (P * weights_s) @ DP.T
    D_t = (DP * weights_s) @ DP.T
    B0_t = np.ones((K, K))

    r1 = np.linspace(0.0, 1.0, int(Nr * 0.75) + 1)
    r2 = np.linspace(1.0, Rmax, Nr - int(Nr * 0.75) + 1)[1:]
    rs = np.concatenate([r1, r2])
    nr = len(rs)
    N = nr * K
    A = np.zeros((N, N))
    gp = [-1.0 / np.sqrt(3.0), 1.0 / np.sqrt(3.0)]
    for i in range(nr - 1):
        r0, r1_ = rs[i], rs[i + 1]
        hr = r1_ - r0
        for sr in gp:
            r = 0.5 * (r0 + r1_) + 0.5 * hr * sr
            fp = sign * eps * (-6.0 * r * (1.0 - r ** 2) ** 2) if r < 1.0 else 0.0
            s_val = np.sqrt(1.0 + fp ** 2) - 1.0
            wt = 0.5 * hr * (r ** 2)
            pr = [0.5 * (1.0 - sr), 0.5 * (1.0 + sr)]
            dpr = [-1.0 / hr, 1.0 / hr]
            for a in range(2):
                cP_a = dpr[a] + beta * fp * pr[a]
                cD_a = -beta * fp * pr[a]
                ia = (i + a) * K
                for b in range(2):
                    cP_b = dpr[b] + beta * fp * pr[b]
                    cD_b = -beta * fp * pr[b]
                    ib = (i + b) * K
                    block = (
                        (cP_a * cP_b) * M_t
                        + (cP_a * cD_b) * C_t
                        + (cD_a * cP_b) * C_t.T
                        + (cD_a * cD_b) * D_t
                        + (beta ** 2 * pr[a] * pr[b]) * D_t
                        - (2.0 * beta ** 2 * s_val * pr[a] * pr[b]) * B0_t
                    )
                    A[ia : ia + K, ib : ib + K] += wt * block
    i0 = (nr - 1) * K
    A[i0 : i0 + K, i0 : i0 + K] += Rmax * M_t
    vals = eigh(A, eigvals_only=True, subset_by_index=[0, 0])
    return float(vals[0])


def verify_4d_pde_convergence():
    v_out = laguerre_fem_4d_min_eig(0.25, 1.0, sign=-1, Nr=40, K=6, Rmax=3.0)
    v_in = laguerre_fem_4d_min_eig(0.25, 1.0, sign=+1, Nr=40, K=6, Rmax=3.0)
    assert v_out > 0.0 and v_in > 0.0
    print(f"[PASS] 4D PDE eps=0.25, beta=1.0: outward min_eig={v_out:+.6e}, inward min_eig={v_in:+.6e}")

    k_out_th = 0.9709096505
    k_in_th = 2.9782369431
    kc_out = brentq(
        lambda k: laguerre_fem_4d_min_eig(0.02, k / 0.02, sign=-1, Nr=48, K=6, Rmax=3.0),
        0.8 * k_out_th,
        1.2 * k_out_th,
        xtol=1e-5,
    )
    kc_in = brentq(
        lambda k: laguerre_fem_4d_min_eig(0.02, k / 0.02, sign=+1, Nr=48, K=6, Rmax=3.0),
        0.8 * k_in_th,
        1.2 * k_in_th,
        xtol=1e-5,
    )
    # Check insensitivity to exterior cutoff radius Rmax = 6.0 (keeping radial resolution comparable)
    kc_out_r6 = brentq(
        lambda k: laguerre_fem_4d_min_eig(0.02, k / 0.02, sign=-1, Nr=72, K=6, Rmax=6.0),
        0.8 * k_out_th,
        1.2 * k_out_th,
        xtol=1e-5,
    )
    assert abs(kc_out - k_out_th) / k_out_th < 0.005
    assert abs(kc_in - k_in_th) / k_in_th < 0.005
    assert abs(kc_out_r6 - kc_out) / kc_out < 0.003
    print(
        f"[PASS] 4D PDE critical coupling (eps=0.02): "
        f"outward={kc_out:.6f} (Rmax=6: {kc_out_r6:.6f}, th {k_out_th:.6f}), "
        f"inward={kc_in:.6f} (th {k_in_th:.6f})"
    )


def main():
    verify_50_digit_benchmarks()
    verify_4d_pde_convergence()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
