# Sharp Dimensional Dichotomy and Asymptotically Sharp Critical Coupling for Negative Robin Eigenvalues on Locally Deformed Half-Spaces

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and the complete multi-layer verification suite accompanying the resolution of **AIM Problem List `shapesurface` Problem 1.4** (*Negative Robin eigenvalues on a locally deformed half-space*, posed by V. Lotoreichik at the 2017 AIM Workshop on *Shape Optimization with Surface Interactions*, extending Exner and Minakov 2014 and Pankrashkin and Popoff 2015, 2016).

## Main Results

Let $\Omega \subset \mathbb{R}^n$ ($n \ge 2$) be a nontrivial locally deformed Lipschitz half-space ($\Omega \setminus \overline{B_{R_0}} = \mathbb{R}^n_+ \setminus \overline{B_{R_0}}$ for some $R_0 > 0$, $\Omega \ne \mathbb{R}^n_+$), and let $-\Delta_\alpha^\Omega$ ($\alpha = -\beta < 0$, $\beta > 0$) be the self-adjoint Robin Laplacian associated with
$$Q_{-\beta}^\Omega[u] = \int_\Omega |\nabla u|^2 \, dx - \beta \int_{\partial\Omega} |u|^2 \, d\sigma, \qquad u \in H^1(\Omega).$$

1. **Essential spectrum stability in all dimensions $n \ge 2$ (Theorem 1.1):** $\sigma_{\mathrm{ess}}(-\Delta_{-\beta}^\Omega) = [-\beta^2, \infty)$ for every locally deformed Lipschitz half-space $\Omega \subset \mathbb{R}^n$ and every $\beta > 0$.
2. **Affirmative resolution in dimensions $n \in \{2, 3\}$ (Theorem 1.2):** Via an exact normal-tilt divergence identity, every nontrivial Lipschitz locally deformed half-space (with no smoothness or graph hypothesis) possesses discrete eigenvalues strictly below $-\beta^2$ for every $\beta > 0$, with explicit quantitative binding bounds.
3. **Definitive refutation in all dimensions $n \ge 4$ (Theorem 1.3 and Corollary 1.4):** Via exact gauge-factorized flattening, a sharp 1D orthogonal-complement trace inequality ($2\beta |w(0)|^2 \le \|w' + \beta w\|_{L^2(0,\infty)}^2$), exact pointwise Schur-complement elimination (valid for all slopes $|\nabla' f| < 2\sqrt{2}$), and the sharp $(n-1)$-dimensional Hardy and Sobolev inequalities, every compactly supported Lipschitz graph with $\|\nabla' f\|_\infty < 2\sqrt{2}$ has an explicit positive absence threshold $\beta_0(f, n) > 0$. In particular, for every $n \ge 4$ and every $\alpha = -\beta < 0$, the explicit $C^{2,1}$ domains $\Omega_{n,\beta}^\pm = \{x_n > \pm \frac{1}{4\beta}(1 - \beta^2 |x'|^2)_+^3\}$ satisfy $\sigma(-\Delta_\alpha^{\Omega_{n,\beta}^\pm}) = [-\alpha^2, \infty)$ with empty discrete spectrum (certified via the Sobolev criterion in $n = 4$ and the Hardy criterion in all $n \ge 5$).
4. **Strong-coupling existence in all dimensions $n \ge 4$ (Theorem 1.5):** Every Lipschitz domain protruding into $\{x_n < 0\}$ and every nontrivial $C^2$ compactly supported graph $\Omega_f$ has nonempty discrete spectrum below $-\beta^2$ for all sufficiently large $\beta$, proved self-containedly via the divergence identity and Fermi tubular coordinates.
5. **Asymptotically sharp weak-deformation critical coupling law in all dimensions $n \ge 4$ (Theorem 1.6 and Proposition 1.7):** For every $\varphi \in C_c^2(\mathbb{R}^{n-1}) \setminus \{0\}$ and $\Omega_\varepsilon = \{x_n > \varepsilon \varphi(x')\}$, both the absence threshold $\beta_-(\Omega_\varepsilon)$ and the existence threshold $\beta_+(\Omega_\varepsilon)$ satisfy $\lim_{\varepsilon \to 0^+} \varepsilon \beta_\pm(\Omega_\varepsilon) = \kappa_*(\varphi)$, the principal Birman-Schwinger threshold of $-\Delta' - \kappa (\Delta' \varphi)$ on $\mathbb{R}^{n-1}$, with strict radial attainment and quantitative outward versus inward binding asymmetry.
6. **Effective Schrödinger eigenvalue-count lower bound (Theorem 1.8):** $N(-\beta^2; -\Delta_{-\beta}^{\Omega_f}) \ge N_-(H_{\mathrm{eff}}(\beta, f))$ for all $n \ge 2$ and all $f \in W^{1,\infty}_c(\mathbb{R}^{n-1})$.

## Verification Architecture

- `verify/verify_zero_float.py`: AST-pure `(0, 0, 0)` exact integer and rational interval verifier (`fractions.Fraction` only).
- `verify/hp_check.py`: 50-digit `mpmath` first-principles certification plus independent Laguerre-FEM 4D axisymmetric Robin PDE convergence check.
- `tests/test_verification.py`: `pytest -W error` test suite with adversarial negative controls (including regression verification of $n = 4$ Sobolev vs Hardy).
- `verify/check_paper_constants.py`: Automated digit-by-digit and citation cross-check of `paper/main.tex`.
- `lean/`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, all 19 audited theorems strictly within `{propext, Quot.sound}`).

## Quick Start

```bash
python -W error verify/verify_zero_float.py
python -W error verify/hp_check.py
pytest -W error -v tests/test_verification.py
python -W error verify/check_paper_constants.py
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
