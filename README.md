# Sharp Komlós Constants in $\ell_\infty^m(\ell_2^k)$ and All-Roots-of-Unity Discrepancy

Companion verification repository for **Mission #11** (resolving Open Problems 1–3 of `ARR-2026-60WTENCYA59E2A0T`).

## Highlights
- **Theorem 1 (OP3):** Exact radial-slice Fubini identity, optimal Ball-Beta Fisher exponent $p^*(k) = 1 + \sqrt{1+k/2}$, exact 4th-order surplus positivity at $p^*(k)$ for all $k \ge 1$, exact closed-form $H_4^{(2)}(2\sin\phi)$, and asymptotic Komlós prefactor $\limsup_{k\to\infty} K_{\ell_\infty^m(\ell_2^k)}/\sqrt{k} \le 2.1968$ (`-23%` vs `2.855`).
- **Theorem 2 (OP1):** Positive rational Gaussian-mixture minorants $m(L) \le e^{-|L|/2}$ with exact closed-form $\xi$-integrals and zero-wrapping 2D continuum Fourier certification (`src/cert_fourier_boxes.cpp`, pure `__int128`, 0 floats) yielding $K_2 \le 8.29$, $K_3 \le 8.95$, $K_4 \le 9.57$.
- **Theorem 3 (OP2):** Complete zero-gap exact-$\mathbb{Q}$ convex-avoidance coverage of all integers $q \ge 2$ via 6 pure-`Fraction` branch-and-bound certificates over $H_{9/2,16/5}$ and $P_{12}(R)$, lowering $\sup_{q\ge 2}\mathrm{Udisc}_q(C)$ from `146` to `48.5` (pure Hellinger) and `43.0` (Gaussian-mixture lift, `>3.39×` sharper), with $\mathrm{Udisc}_{3r}(C) \le 36.5$ and $\mathrm{Udisc}_{5r}(C) \le 22.0$.

## Reproducibility
```bash
# 1. Zero-float Python certificates C01-C05 (AST-audited: 0/0/0)
python3 src/verify_zero_float.py

# 2. Zero-float C++17 __int128 continuum 2D Fourier certifier (C06)
g++ -O3 -fopenmp -Wall -Wextra -Werror src/cert_fourier_boxes.cpp -o src/cert_fourier_boxes
./src/cert_fourier_boxes

# 3. 50-digit independent mpmath cross-verification
python3 src/verify_mpmath_iv.py

# 4. Constructive Init-only Lean 4.36.0 formalization (0 sorryAx, 0 Classical.choice)
(cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean)

# 5. Hostile adversarial test suite
pytest -W error -v tests/test_komlos_sharp.py
```

## License
MIT License — see [LICENSE](LICENSE).
