#!/usr/bin/env python3
"""
50-digit high-precision verification (mpmath) + independent Laguerre-FEM 4D PDE
verification for:
"Sharp Dimensional Dichotomy and Exact Critical Coupling for Negative Robin
Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).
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

    # Check consistency with zero-float intervals:
    assert mp.mpf("1.830790271") < kappa_out < mp.mpf("1.830790272")
    assert mp.mpf("5.861443071") < kappa_in < mp.mpf("5.861443072")
    assert mp.mpf("3.2015917") < ratio < mp.mpf("3.2015918")

    # 2. Verify sharp 1D orthogonal-complement trace constant 2*beta to 50 digits:
    # For w(t) = (1 - 2*beta*t) * exp(-beta*t), int_0^inf w(t)*exp(-beta*t) dt = 0,
    # and ||w' + beta*w||^2 = 2*beta * |w(0)|^2!
    for beta_str in ["0.5", "1.0", "2.7", "5.0"]:
        beta = mp.mpf(beta_str)
        orth = mp.quad(lambda t: (1 - 2 * beta * t) * mp.exp(-2 * beta * t), [0, mp.inf])
        assert abs(orth) < mp.mpf("1e-55")
        # w'(t) + beta*w(t) = -2*beta*exp(-beta*t)
        lhs_norm2 = mp.quad(lambda t: (2 * beta * mp.exp(-beta * t)) ** 2, [0, mp.inf])
        assert abs(lhs_norm2 - 2 * beta) < mp.mpf("1e-55")

        # Non-extremal orthogonal perturbation: w_2(t) = (1 - 4*beta*t + 2*beta^2*t^2) * exp(-beta*t)
        # Check int_0^inf (1 - 4*b*t + 2*b^2*t^2) e^{-2bt} dt = 1/(2b) - 4b/(4b^2) + 2b^2*(2/(8b^3)) = 0!
        orth2 = mp.quad(
            lambda t: (1 - 4 * beta * t + 2 * beta * beta * t * t) * mp.exp(-2 * beta * t),
            [0, mp.inf],
        )
        assert abs(orth2) < mp.mpf("1e-55")
        # w_2' + beta*w_2 = (-4*b + 4*b^2*t) e^{-bt}
        norm2_w2 = mp.quad(
            lambda t: ((-4 * beta + 4 * beta * beta * t) * mp.exp(-beta * t)) ** 2,
            [0, mp.inf],
        )
        # Exact value is 4*beta > 2*beta = 2*beta*|w_2(0)|^2!
        assert abs(norm2_w2 - 4 * beta) < mp.mpf("1e-55")
        assert norm2_w2 > 2 * beta

    # 3. Verify exact universal n>=4 counterexample chain (eps = 1/4, beta = 1) to 50 digits:
    eps = mp.mpf("0.25")
    M2 = mp.mpf(576) / mp.mpf(3125)
    R_M = mp.sqrt(1 + M2)
    K_M = R_M * R_M - (R_M - 1) / 2
    exact_lhs = (32 * K_M / ((3 - R_M) ** 2)) * mp.exp(2 * eps) * (mp.mpf(9) / mp.mpf(2048))
    print(f"Exact n>=4 counterexample LHS = {mp.nstr(exact_lhs, 50)}")
    assert exact_lhs < mp.mpf("0.08056640625")  # 165/2048
    assert exact_lhs < mp.mpf("0.25")

    # 4. Verify n=3 logarithmic radial integral bound to 50 digits:
    # int_{R0}^R 2*pi*r * (log(R/r)/log(R/R0))^2 dr <= pi*R^2 / (2 * (log(R/R0))^2)
    for R0_s, R_s in [("1.0", "2.0"), ("1.0", "10.0"), ("0.5", "50.0")]:
        R0, R = mp.mpf(R0_s), mp.mpf(R_s)
        L = mp.log(R / R0)
        exact_int = mp.quad(lambda r: 2 * mp.pi * r * (mp.log(R / r) / L) ** 2, [R0, R])
        bound = mp.pi * R * R / (2 * L * L)
        closed = (mp.pi / (2 * L * L)) * (R * R - R0 * R0 * (2 * L * L + 2 * L + 1))
        assert abs(exact_int - closed) < mp.mpf("1e-52")
        assert exact_int < bound

    print("[PASS] 50-digit mpmath certifications passed.")


def laguerre_fem_4d_min_eig(eps, beta, sign=-1, Nr=48, K=6):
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
    r2 = np.linspace(1.0, 3.0, Nr - int(Nr * 0.75) + 1)[1:]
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
    Rmax = rs[-1]
    i0 = (nr - 1) * K
    A[i0 : i0 + K, i0 : i0 + K] += Rmax * M_t
    vals = eigh(A, eigvals_only=True, subset_by_index=[0, 0])
    return float(vals[0])


def verify_4d_pde_convergence():
    # 1. Absence of bound states at eps=0.25, beta=1.0 (both outward and inward)
    v_out = laguerre_fem_4d_min_eig(0.25, 1.0, sign=-1, Nr=40, K=6)
    v_in = laguerre_fem_4d_min_eig(0.25, 1.0, sign=+1, Nr=40, K=6)
    assert v_out > 0.0 and v_in > 0.0
    print(f"[PASS] 4D PDE eps=0.25, beta=1.0: outward min_eig={v_out:+.6e}, inward min_eig={v_in:+.6e}")

    # 2. Exact convergence eps*beta_c -> kappa_*(phi_3) at eps=0.02
    k_out_th = 0.9709096505
    k_in_th = 2.9782369431
    kc_out = brentq(
        lambda k: laguerre_fem_4d_min_eig(0.02, k / 0.02, sign=-1, Nr=48, K=6),
        0.8 * k_out_th,
        1.2 * k_out_th,
        xtol=1e-5,
    )
    kc_in = brentq(
        lambda k: laguerre_fem_4d_min_eig(0.02, k / 0.02, sign=+1, Nr=48, K=6),
        0.8 * k_in_th,
        1.2 * k_in_th,
        xtol=1e-5,
    )
    assert abs(kc_out - k_out_th) / k_out_th < 0.005
    assert abs(kc_in - k_in_th) / k_in_th < 0.005
    print(
        f"[PASS] 4D PDE critical coupling (eps=0.02): "
        f"outward={kc_out:.6f} (th {k_out_th:.6f}), inward={kc_in:.6f} (th {k_in_th:.6f})"
    )


def main():
    verify_50_digit_benchmarks()
    verify_4d_pde_convergence()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()