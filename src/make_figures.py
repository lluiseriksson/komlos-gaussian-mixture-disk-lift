#!/usr/bin/env python3
"""Generate 3 publication-quality vector PDF figures for Mission #11 paper."""
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

OUT = pathlib.Path(__file__).resolve().parent.parent / "paper"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
})


def make_fig1():
    """Fig 1: Ball-Beta Fisher I_k(p)/k optimality + asymptotic prefactor vs dimension k."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.6, 3.35), constrained_layout=True)

    # Panel A: I_k(p)/k vs p for k = 2, 10, 50, 200
    p = np.linspace(1.15, 16.0, 500)
    colors = ["#1b4f72", "#1f77b4", "#d95f02", "#7570b3"]
    for k, col in zip([2, 10, 50, 200], colors):
        ik = p * (k + 2 * p) / (p - 1) / k
        pstar = 1 + math.sqrt(1 + k / 2)
        istar = (math.sqrt(k + 2) + math.sqrt(2)) ** 2 / k
        ax1.plot(p, ik, color=col, lw=1.7, label=rf"$k={k}$ ($p^*={pstar:.2f}$)")
        ax1.scatter([pstar], [istar], color=col, s=28, zorder=5)
    ax1.axhline(1.0, color="gray", ls="--", lw=0.9, label=r"Asymptotic limit $1$")
    ax1.set_xlim(1.0, 16.0)
    ax1.set_ylim(0.85, 4.2)
    ax1.set_xlabel(r"Ball-Beta exponent $p$")
    ax1.set_ylabel(r"Normalized Fisher $I_k(p) / k$")
    ax1.set_title(r"(a) Optimal Ball-Beta Exponent $p^*(k)=1+\sqrt{1+k/2}$")
    ax1.legend(frameon=True, loc="upper right")
    ax1.grid(alpha=0.25)

    # Panel B: Standing vs new prefactor K_k / sqrt(k) across k = 2..1000
    ks = np.geomspace(2, 1000, 300)
    ik_opt = (np.sqrt(ks + 2) + np.sqrt(2)) ** 2
    ik_p2 = 2 * (ks + 4)
    # Standing bound: sqrt(2) * 2.018? No, standing ARR-2026-60WTENCYA59E2A0T has 2.855*sqrt(k) asymptotic
    pref_new = 2.1968 * np.sqrt(ik_opt / ks)
    pref_p2 = 2.1968 * np.sqrt(ik_p2 / ks)
    ax2.semilogx(ks, pref_p2, color="#d95f02", ls="--", lw=1.6, label=r"Ball-Beta $p=2$ ($\to 3.107$)")
    ax2.semilogx(ks, pref_new, color="#1b4f72", lw=2.0, label=r"Optimal Ball-Beta $p^*(k)$ ($\to 2.1968$)")
    ax2.axhline(2.855, color="#b2182b", ls=":", lw=1.5, label=r"Standing Dirichlet ($2.855$)")
    ax2.axhline(2.1968, color="#1b7837", ls="-.", lw=1.1, label=r"New limit $2.1968$ ($-23\%$)")
    # Mark certified finite-k points K_2/sqrt(2), K_3/sqrt(3), K_4/sqrt(4)
    fk = np.array([2, 3, 4])
    fval = np.array([8.29 / math.sqrt(2), 8.95 / math.sqrt(3), 9.57 / math.sqrt(4)])
    ax2.scatter(fk, fval, color="#1b7837", s=34, zorder=6, label=r"Certified $K_k/\sqrt{k}$ ($k=2,3,4$)")
    ax2.set_xlabel(r"Block dimension $k$ (log scale)")
    ax2.set_ylabel(r"Normalized Koml\'os prefactor $K_k / \sqrt{k}$")
    ax2.set_title(r"(b) Asymptotic Prefactor Drop ($2.855 \to 2.1968$)")
    ax2.set_ylim(2.0, 6.4)
    ax2.legend(frameon=True, loc="upper right", fontsize=7.6)
    ax2.grid(alpha=0.25, which="both")

    fig.savefig(OUT / "fig1_fubini_surplus.pdf")
    plt.close(fig)


def make_fig2():
    """Fig 2: Positive Gaussian-Mixture Minorants m_6(L), m_18(L) vs e^{-|L|/2} & Hyperbolic Zone A/B."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.6, 3.35), constrained_layout=True)

    # Panel A: Minorant ratios m(L) / exp(-L/2)
    L = np.linspace(0.0, 15.5, 600)
    mix6 = [(26419/100000, 59/1250), (12863/100000, 149/625), (5403/20000, 157/625), (513/2000, 2.5)]
    mix18 = [(1357/10000, 4/125), (1323/5000, 51/500), (89/400, 299/1000),
             (1579/10000, 221/250), (219/2000, 3057/1000), (49/625, 20.0)]
    r6 = sum(c * np.exp(-a * L**2) for c, a in mix6) / np.exp(-0.5 * L)
    r18 = sum(c * np.exp(-a * L**2) for c, a in mix18) / np.exp(-0.5 * L)
    ax1.plot(L, r18, color="#1b4f72", lw=1.8, label=r"$m_{18}(L) / e^{-L/2}$ (6 terms, $\Xi_0=18$)")
    ax1.plot(L, r6, color="#d95f02", lw=1.7, ls="--", label=r"$m_{6}(L) / e^{-L/2}$ (4 terms, $\Xi_0=6$)")
    ax1.axhline(1.0, color="#b2182b", ls=":", lw=1.3, label=r"Upper barrier $1$")
    ax1.axvline(10.593, color="gray", ls="-.", lw=0.9, label=r"Analytic tail $L \geq 1/(2a_{\min})$")
    ax1.set_xlim(0.0, 15.5)
    ax1.set_ylim(0.55, 1.04)
    ax1.set_xlabel(r"Log-likelihood ratio $|L|$")
    ax1.set_ylabel(r"Ratio $m(L) / e^{-|L|/2}$")
    ax1.set_title(r"(a) Certified Positive Gaussian-Mixture Minorants")
    ax1.legend(frameon=True, loc="lower left", fontsize=7.6)
    ax1.grid(alpha=0.25)

    # Panel B: Analytic Zone A vs Certified Zone B on Box 2A [0, 0.722] x [0, 6]
    xi = np.linspace(0.0, 6.0, 400)
    a2 = 16.0 / (3.0 * math.pi)
    d_zoneA_k2 = a2 / (1.0 + 1.5 * (1.0 + 2.0 * xi**2))
    d_zoneA_k3 = (15.0 / 8.0) / (1.25 + 1.75 * (1.0 + 2.0 * xi**2))
    d_zoneA_k4 = (32.0 / (5.0 * math.pi)) / (1.5 + 2.0 * (1.0 + 2.0 * xi**2))
    ax2.fill_between(xi, 0.0, np.minimum(0.722, d_zoneA_k2), color="#a6dba0", alpha=0.55,
                     label=r"Analytic Hyperbolic Zone A ($k=2$)")
    ax2.fill_between(xi, np.minimum(0.722, d_zoneA_k2), 0.722, color="#d1e5f0", alpha=0.55,
                     label=r"Zone B: C++ $\mathtt{\_\_int128}$ Fubini cert ($0$ fails)")
    ax2.plot(xi, np.minimum(0.722, d_zoneA_k2), color="#1b7837", lw=1.8)
    ax2.plot(xi, np.minimum(0.670, d_zoneA_k3), color="#1b4f72", ls="--", lw=1.3, label=r"Zone A boundary ($k=3$)")
    ax2.plot(xi, np.minimum(0.630, d_zoneA_k4), color="#7570b3", ls=":", lw=1.3, label=r"Zone A boundary ($k=4$)")
    ax2.set_xlim(0.0, 6.0)
    ax2.set_ylim(0.0, 0.75)
    ax2.set_xlabel(r"Fourier frequency $\xi$")
    ax2.set_ylabel(r"Shift distance $\delta$")
    ax2.set_title(r"(b) Certified 2D Box 2A/3/4 Decomposition ($\Xi_0 = 6$)")
    ax2.legend(frameon=True, loc="upper right", fontsize=7.5)
    ax2.grid(alpha=0.25)

    fig.savefig(OUT / "fig2_gaussian_mixture_and_boxes.pdf")
    plt.close(fig)


def clip_poly_np(poly, nx, ny, rhs):
    out = []
    n = len(poly)
    ds = [nx * p[0] + ny * p[1] - rhs for p in poly]
    for i in range(n):
        p1, d1 = poly[i], ds[i]
        p2, d2 = poly[(i + 1) % n], ds[(i + 1) % n]
        if d1 <= 0:
            out.append(p1)
            if d2 > 0:
                t = d1 / (d1 - d2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif d2 <= 0:
            t = d1 / (d1 - d2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    return out


def make_fig3():
    """Fig 3: Certified Rational Bodies H_{9/2,16/5} & P_{12}(5/2) + Udisc_q record drop."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.6, 3.45), constrained_layout=True)

    # Panel A: Overlay H_{9/2,16/5} and P_{12}(5/2) with unit circle & roots of unity
    box = [(-6, -6), (6, -6), (6, 6), (-6, 6)]
    H = box
    for th in [0.0, 2 * math.pi / 3, 4 * math.pi / 3]:
        nx, ny = math.cos(th), math.sin(th)
        H = clip_poly_np(H, nx, ny, 2.25)
        H = clip_poly_np(H, -nx, -ny, 3.2)
    P12 = box
    for nx, ny in [(1,0),(-1,0),(0,1),(0,-1),(0.6,0.8),(-0.6,0.8),(0.6,-0.8),(-0.6,-0.8),
                   (0.8,0.6),(-0.8,0.6),(0.8,-0.6),(-0.8,-0.6)]:
        P12 = clip_poly_np(P12, nx, ny, 2.5)

    ax1.add_patch(Polygon(H, closed=True, facecolor="#fee0b6", edgecolor="#d95f02", lw=1.7, alpha=0.65,
                          label=r"$H_{9/4,16/5}$ ($3 \mid q$, $\alpha \leq 0.356$)"))
    ax1.add_patch(Polygon(P12, closed=True, facecolor="#d1e5f0", edgecolor="#1b4f72", lw=1.7, alpha=0.60,
                          label=r"$P_{12}(5/2)$ (odd $q \geq 5$, $\alpha \leq 0.360$)"))
    th = np.linspace(0, 2 * math.pi, 300)
    ax1.plot(np.cos(th), np.sin(th), color="black", ls=":", lw=1.1, label=r"Unit circle $S^1$")
    th5 = [2 * math.pi * j / 5 for j in range(5)]
    ax1.scatter(np.cos(th5), np.sin(th5), color="#1b4f72", s=26, zorder=6, label=r"$\mu_5$")
    th3 = [2 * math.pi * j / 3 for j in range(3)]
    ax1.scatter(np.cos(th3), np.sin(th3), color="#d95f02", marker="^", s=34, zorder=6, label=r"$\mu_3$")
    ax1.set_aspect("equal")
    ax1.set_xlim(-3.7, 3.4)
    ax1.set_ylim(-3.6, 3.6)
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"$y$")
    ax1.set_title(r"(a) Exact-$\mathbb{Q}$ Certified Avoidance Polygons")
    ax1.legend(frameon=True, loc="upper left", fontsize=7.2)
    ax1.grid(alpha=0.25)

    # Panel B: Bar chart of standing vs new certified Udisc_q bounds
    labels = [r"$2\mid q$", r"$3\mid q$", r"$5\mid q$", r"$q=7$", r"$q=11$", r"$q=13$", r"$q\geq 17$"]
    standing = [9.52, 50.8, 146.0, 146.0, 146.0, 146.0, 146.0]
    hell_new = [8.29, 42.5, 26.5, 48.5, 36.8, 29.8, 40.5]
    mix_new = [8.29, 36.5, 22.0, 43.0, 31.5, 25.0, 35.0]
    x = np.arange(len(labels))
    w = 0.27
    ax2.bar(x - w, standing, width=w, color="#d6604d", alpha=0.85, label=r"Standing (ARR-60WT)")
    ax2.bar(x, hell_new, width=w, color="#92c5de", edgecolor="#2166ac", lw=0.7, label=r"New Pure Hellinger ($\leq 48.5$)")
    ax2.bar(x + w, mix_new, width=w, color="#1b7837", alpha=0.90, label=r"New Gauss-Mix ($\leq 43.0$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylabel(r"Certified upper bound on $\mathrm{Udisc}_q(C)$")
    ax2.set_title(r"(b) Uniform Discrepancy Drop Across ALL $q \geq 2$")
    ax2.set_ylim(0, 165)
    ax2.legend(frameon=True, loc="upper left", fontsize=7.6)
    ax2.grid(axis="y", alpha=0.25)

    fig.savefig(OUT / "fig3_udisc_all_q_polygons.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("[FIGURES] Generated 3 vector PDF figures in", OUT)
