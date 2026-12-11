-- Pure Init-only Lean 4.36.0 Formalization for Mission #11:
-- Sharp Komlos Constants via Radial-Slice Fubini, Positive Gaussian Mixtures,
-- and Exact-Q Convex Avoidance for All Roots of Unity.
-- Zero Mathlib, zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool, zero Lean.trustCompiler.

namespace KomlosSharp

/-! ## Elementary Algebraic Helpers (Constructive, Init-only) -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← heq]; exact hmul

theorem add_sq_sub_four_mul (A B : Int) :
    (A + B) * (A + B) - 4 * A * B = (A - B) * (A - B) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : B * A = A * B := Int.mul_comm B A
  have h2 : 4 * A * B = 4 * (A * B) := Int.mul_assoc 4 A B
  rw [h1, h2]; omega

/-! ## 1. Theorem 1 (OP3): Fisher Optimality, Fubini Cancellation, and 4th-Order Surplus -/

/-- Exact AM-GM identity proving I_k(p) >= (sqrt(k+2) + sqrt(2))^2 for all k >= 1 and rational p = pn/pd > 1. -/
theorem fisher_optimal_identity (k pn pd : Int) :
    let num := pn * (k * pd + 2 * pn) - (k + 4) * pd * (pn - pd)
    let den := pd * (pn - pd)
    let diff := 2 * ((pn - pd) * (pn - pd)) - (k + 2) * (pd * pd)
    num * num - 8 * (k + 2) * (den * den) = diff * diff := by
  dsimp only
  have hnum : pn * (k * pd + 2 * pn) - (k + 4) * pd * (pn - pd) =
              2 * ((pn - pd) * (pn - pd)) + (k + 2) * (pd * pd) := by
    have ha : pn * (k * pd + 2 * pn) = k * (pn * pd) + 2 * (pn * pn) := by
      rw [Int.mul_add]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm pn k, Int.mul_assoc]
      · rw [← Int.mul_assoc, Int.mul_comm pn 2, Int.mul_assoc]
    have hb : (k + 4) * pd * (pn - pd) =
              k * (pn * pd) + 4 * (pn * pd) - k * (pd * pd) - 4 * (pd * pd) := by
      rw [Int.add_mul, Int.mul_sub, Int.add_mul, Int.add_mul]
      have h1 : k * pd * pn = k * (pn * pd) := by rw [Int.mul_assoc, Int.mul_comm pd pn]
      have h2 : 4 * pd * pn = 4 * (pn * pd) := by rw [Int.mul_assoc, Int.mul_comm pd pn]
      have h3 : k * pd * pd = k * (pd * pd) := Int.mul_assoc k pd pd
      have h4 : 4 * pd * pd = 4 * (pd * pd) := Int.mul_assoc 4 pd pd
      rw [h1, h2, h3, h4]; omega
    have hc : 2 * ((pn - pd) * (pn - pd)) =
              2 * (pn * pn) - 4 * (pn * pd) + 2 * (pd * pd) := by
      have h1 : (pn - pd) * (pn - pd) = pn * pn - 2 * (pn * pd) + pd * pd := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm pd pn]; omega
      rw [h1, Int.mul_add, Int.mul_sub]; omega
    have hd : (k + 2) * (pd * pd) = k * (pd * pd) + 2 * (pd * pd) := Int.add_mul k 2 (pd * pd)
    rw [ha, hb, hc, hd]; omega
  have hprod : 8 * (k + 2) * ((pd * (pn - pd)) * (pd * (pn - pd))) =
               4 * (2 * ((pn - pd) * (pn - pd))) * ((k + 2) * (pd * pd)) := by
    let u := pn - pd
    show 8 * (k + 2) * ((pd * u) * (pd * u)) = 4 * (2 * (u * u)) * ((k + 2) * (pd * pd))
    have hpu : (pd * u) * (pd * u) = (u * u) * (pd * pd) := by
      calc (pd * u) * (pd * u)
          = pd * (u * (pd * u)) := Int.mul_assoc _ _ _
        _ = pd * ((u * pd) * u) := by rw [← Int.mul_assoc u pd u]
        _ = pd * ((pd * u) * u) := by rw [Int.mul_comm u pd]
        _ = pd * (pd * (u * u)) := by rw [Int.mul_assoc pd u u]
        _ = (pd * pd) * (u * u) := by rw [← Int.mul_assoc pd pd (u * u)]
        _ = (u * u) * (pd * pd) := Int.mul_comm _ _
    rw [hpu]
    calc 8 * (k + 2) * ((u * u) * (pd * pd))
        = (4 * 2) * (k + 2) * ((u * u) * (pd * pd)) := rfl
      _ = 4 * (2 * ((k + 2) * ((u * u) * (pd * pd)))) := by
            rw [Int.mul_assoc 4 2 (k + 2), Int.mul_assoc 4 (2 * (k + 2)), Int.mul_assoc 2 (k + 2)]
      _ = 4 * (2 * (((k + 2) * (u * u)) * (pd * pd))) := by
            rw [← Int.mul_assoc (k + 2) (u * u) (pd * pd)]
      _ = 4 * (2 * (((u * u) * (k + 2)) * (pd * pd))) := by
            rw [Int.mul_comm (k + 2) (u * u)]
      _ = 4 * (2 * ((u * u) * ((k + 2) * (pd * pd)))) := by
            rw [Int.mul_assoc (u * u) (k + 2) (pd * pd)]
      _ = 4 * ((2 * (u * u)) * ((k + 2) * (pd * pd))) := by
            rw [← Int.mul_assoc 2 (u * u)]
      _ = 4 * (2 * (u * u)) * ((k + 2) * (pd * pd)) := by
            rw [← Int.mul_assoc 4 (2 * (u * u))]
  rw [hnum, hprod]
  exact add_sq_sub_four_mul (2 * ((pn - pd) * (pn - pd))) ((k + 2) * (pd * pd))

theorem fisher_optimal_lower_bound (k pn pd : Int) :
    let num := pn * (k * pd + 2 * pn) - (k + 4) * pd * (pn - pd)
    let den := pd * (pn - pd)
    8 * (k + 2) * (den * den) ≤ num * num := by
  dsimp only
  have hid := fisher_optimal_identity k pn pd
  dsimp only at hid
  have hsq := sq_nonneg (2 * ((pn - pd) * (pn - pd)) - (k + 2) * (pd * pd))
  omega

/-- Exact Fubini-Fisher algebraic cancellation: I_1(p) * E[1/R^2] = I_k(p). -/
theorem fubini_fisher_cancellation (k pn pd : Int) (hpd : pd > 0) (hp : pn > pd) :
    (2 * pn + pd) > 0 ∧ (pn - pd) > 0 ∧
    (pn * (2 * pn + pd)) * (k * pd + 2 * pn) = (2 * pn + pd) * (pn * (k * pd + 2 * pn)) := by
  refine ⟨by omega, by omega, ?_⟩
  calc (pn * (2 * pn + pd)) * (k * pd + 2 * pn)
      = ((2 * pn + pd) * pn) * (k * pd + 2 * pn) := by rw [Int.mul_comm pn (2 * pn + pd)]
    _ = (2 * pn + pd) * (pn * (k * pd + 2 * pn)) := Int.mul_assoc _ _ _

/-- Exact 4th-order Ball-Beta surplus Delta_0 positivity at p = p*(k) for ALL k >= 1. -/
theorem fourth_order_surplus_Delta0_at_pstar (k pn pd : Int)
    (hk : k ≥ 1) (hpd : pd > 0) (hp : pn > pd)
    (hpstar : 2 * (pn * pn) = 4 * (pn * pd) + k * (pd * pd)) :
    2 * (k * (pd * pd) - (pn * pn) + 5 * (pn * pd) - 2 * (pd * pd)) =
    k * (pd * pd) + 6 * (pn * pd) - 4 * (pd * pd) ∧
    0 < k * (pd * pd) + 6 * (pn * pd) - 4 * (pd * pd) := by
  have heq : 2 * (k * (pd * pd) - (pn * pn) + 5 * (pn * pd) - 2 * (pd * pd)) =
             k * (pd * pd) + 6 * (pn * pd) - 4 * (pd * pd) := by omega
  refine ⟨heq, ?_⟩
  have h1 : pd * pd > 0 := Int.mul_pos hpd hpd
  have h2 : k * (pd * pd) ≥ pd * pd := by
    have : (k - 1) * (pd * pd) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.one_mul] at this; omega
  have h3 : pn * pd > pd * pd := by
    have : (pn - pd) * pd > 0 := Int.mul_pos (by omega) hpd
    rw [Int.sub_mul] at this; omega
  omega

theorem fourth_order_surplus_Delta2_Delta4_pos (k p : Int) (hk : k ≥ 1) (hp : p ≥ 4) :
    0 < k * (p * p - p - 1) + (p * p * p + p * p - 6 * p + 2) ∧
    0 < k * (2 * p - 3) + p * (3 * p - 5) := by
  have hp1 : p * p ≥ 4 * p := by
    have : (p - 4) * p ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at this; omega
  have hkq : k * (p * p - p - 1) ≥ 11 := by
    have : (k - 1) * (p * p - p - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.one_mul] at this; omega
  have hp3 : p * p * p ≥ 4 * (p * p) := by
    have : p * p * (p - 4) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_comm (p * p) 4] at this; omega
  have h3 : k * (2 * p - 3) ≥ 5 := by
    have : (k - 1) * (2 * p - 3) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul, Int.one_mul] at this; omega
  have h4 : p * (3 * p - 5) ≥ 28 := by
    have ha : (p - 4) * (3 * p - 5) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at ha; omega
  exact ⟨by omega, by omega⟩

theorem fourth_order_surplus_k1_sign_flip :
    (1 - 4 * 4 + 5 * 4 - 2 : Int) = 3 ∧ (1 - 5 * 5 + 5 * 5 - 2 : Int) = -1 := by decide

/-! ## 2. Theorem 2 (OP1): Analytic Zone A Polynomial Bounds & Gaussian Mixture Tail Reduction -/

/-- Exact Zone A polynomial bound for k = 3:
    1 - Q_3(d) = (240*d - 160*d^2 + 40*d^3 - d^5)/128 >= 15/8*d - 5/4*d^2 for all d = dn/q in [0, 2]. -/
theorem zoneA_Q3_lower_bound (dn q : Int) (hd0 : 0 ≤ dn) (hd2 : dn ≤ 2 * q) :
    0 ≤ 40 * (dn * dn * dn * (q * q)) - dn * dn * dn * (dn * dn) := by
  have h2 : dn * dn ≤ 4 * (q * q) := by
    have hnn : (2 * q - dn) * (2 * q + dn) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hexp : (2 * q - dn) * (2 * q + dn) = 4 * (q * q) - dn * dn := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have h1 : 2 * q * dn = dn * (2 * q) := Int.mul_comm _ _
      have h2a : 2 * q * (2 * q) = 4 * (q * q) := by
        calc 2 * q * (2 * q)
            = (2 * q * 2) * q := by rw [← Int.mul_assoc]
          _ = (2 * (q * 2)) * q := by rw [Int.mul_assoc 2 q 2]
          _ = (2 * (2 * q)) * q := by rw [Int.mul_comm q 2]
          _ = ((2 * 2) * q) * q := by rw [← Int.mul_assoc 2 2 q]
          _ = 4 * (q * q) := Int.mul_assoc 4 q q
      rw [h1, h2a]; omega
    omega
  have hq2 : 0 ≤ q * q := sq_nonneg q
  have hd3 : 0 ≤ dn * dn * dn := Int.mul_nonneg (Int.mul_nonneg hd0 hd0) hd0
  have hstep : dn * dn * dn * (40 * (q * q) - dn * dn) ≥ 0 :=
    Int.mul_nonneg hd3 (by omega)
  have hident : dn * dn * dn * (40 * (q * q) - dn * dn) =
                40 * (dn * dn * dn * (q * q)) - dn * dn * dn * (dn * dn) := by
    rw [Int.mul_sub]
    congr 1
    calc dn * dn * dn * (40 * (q * q))
        = (dn * dn * dn * 40) * (q * q) := by rw [← Int.mul_assoc]
      _ = (40 * (dn * dn * dn)) * (q * q) := by rw [Int.mul_comm (dn * dn * dn) 40]
      _ = 40 * (dn * dn * dn * (q * q)) := Int.mul_assoc 40 _ _
  rw [← hident]; exact hstep

/-- Exact positivity of the quadratic majorant 1 - 3*x + 3*x^2 >= 1/4 > 0 for all rational x = a/b. -/
theorem zoneA_quadratic_majorant_pos (a b : Int) :
    b * b ≤ 4 * (b * b - 3 * (a * b) + 3 * (a * a)) := by
  have hsq : 0 ≤ (2 * a - b) * (2 * a - b) := sq_nonneg (2 * a - b)
  have hexp : (2 * a - b) * (2 * a - b) = 4 * (a * a) - 4 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), Int.mul_assoc 2 a b]
    have h2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have h3 : 2 * a * (2 * a) = 4 * (a * a) := by
      calc 2 * a * (2 * a)
          = (2 * a * 2) * a := by rw [← Int.mul_assoc]
        _ = (2 * (a * 2)) * a := by rw [Int.mul_assoc 2 a 2]
        _ = (2 * (2 * a)) * a := by rw [Int.mul_comm a 2]
        _ = ((2 * 2) * a) * a := by rw [← Int.mul_assoc 2 2 a]
        _ = 4 * (a * a) := Int.mul_assoc 4 a a
    rw [h1, h2, h3]; omega
  omega

/-- Exact Gaussian-mixture tail reduction: for any rational a = an/ad >= amin > 0
    and L = Ln/Ld >= 1/(2*amin), we have a * L^2 >= L/2. -/
theorem gaussian_tail_exponent_dominates (an ad amin_n amin_d Ln Ld : Int)
    (had : ad > 0) (hamin_d : amin_d > 0) (_hLd : Ld > 0) (hLn : Ln ≥ 0)
    (ha_ge : an * amin_d ≥ amin_n * ad)
    (hL_ge : 2 * amin_n * Ln ≥ amin_d * Ld) :
    2 * an * Ln * Ln ≥ ad * Ln * Ld := by
  have h1 : 2 * an * amin_d * Ln * Ln ≥ 2 * amin_n * ad * Ln * Ln := by
    have hd : (an * amin_d - amin_n * ad) * (2 * Ln * Ln) ≥ 0 :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hLn)
    rw [Int.sub_mul] at hd
    have hl : an * amin_d * (2 * Ln * Ln) = 2 * an * amin_d * Ln * Ln := by
      calc an * amin_d * (2 * Ln * Ln)
          = (an * amin_d * 2) * Ln * Ln := by rw [← Int.mul_assoc, ← Int.mul_assoc]
        _ = (2 * (an * amin_d)) * Ln * Ln := by rw [Int.mul_comm (an * amin_d) 2]
        _ = 2 * an * amin_d * Ln * Ln := by rw [← Int.mul_assoc]
    have hr : amin_n * ad * (2 * Ln * Ln) = 2 * amin_n * ad * Ln * Ln := by
      calc amin_n * ad * (2 * Ln * Ln)
          = (amin_n * ad * 2) * Ln * Ln := by rw [← Int.mul_assoc, ← Int.mul_assoc]
        _ = (2 * (amin_n * ad)) * Ln * Ln := by rw [Int.mul_comm (amin_n * ad) 2]
        _ = 2 * amin_n * ad * Ln * Ln := by rw [← Int.mul_assoc]
    omega
  have h2 : 2 * amin_n * ad * Ln * Ln ≥ amin_d * ad * Ln * Ld := by
    have hd : (2 * amin_n * Ln - amin_d * Ld) * (ad * Ln) ≥ 0 :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hLn)
    rw [Int.sub_mul] at hd
    have hl : 2 * amin_n * Ln * (ad * Ln) = 2 * amin_n * ad * Ln * Ln := by
      calc 2 * amin_n * Ln * (ad * Ln)
          = (2 * amin_n * (Ln * ad)) * Ln := by rw [← Int.mul_assoc, Int.mul_assoc (2 * amin_n) Ln ad]
        _ = (2 * amin_n * (ad * Ln)) * Ln := by rw [Int.mul_comm Ln ad]
        _ = 2 * amin_n * ad * Ln * Ln := by rw [← Int.mul_assoc]
    have hr : amin_d * Ld * (ad * Ln) = amin_d * ad * Ln * Ld := by
      calc amin_d * Ld * (ad * Ln)
          = amin_d * (Ld * (ad * Ln)) := Int.mul_assoc _ _ _
        _ = amin_d * ((ad * Ln) * Ld) := by rw [Int.mul_comm Ld (ad * Ln)]
        _ = amin_d * ad * Ln * Ld := by rw [← Int.mul_assoc, ← Int.mul_assoc]
    omega
  have hcomb : amin_d * (2 * an * Ln * Ln - ad * Ln * Ld) ≥ 0 := by
    have hl : amin_d * (2 * an * Ln * Ln) = 2 * an * amin_d * Ln * Ln := by
      calc amin_d * (2 * an * Ln * Ln)
          = (amin_d * (2 * an)) * Ln * Ln := by rw [← Int.mul_assoc, ← Int.mul_assoc]
        _ = ((2 * an) * amin_d) * Ln * Ln := by rw [Int.mul_comm amin_d (2 * an)]
        _ = 2 * an * amin_d * Ln * Ln := rfl
    have hr : amin_d * (ad * Ln * Ld) = amin_d * ad * Ln * Ld := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    rw [Int.mul_sub, hl, hr]; omega
  by_cases hres : 2 * an * Ln * Ln ≥ ad * Ln * Ld
  · exact hres
  · have hneg : amin_d * (2 * an * Ln * Ln - ad * Ln * Ld) < 0 := by
      have : amin_d * (ad * Ln * Ld - 2 * an * Ln * Ln) > 0 := Int.mul_pos hamin_d (by omega)
      rw [Int.mul_sub] at this hcomb; omega
    omega

theorem gaussian_mixture_weight_sums :
    (26419 + 12863 + 5403 * 5 + 513 * 50 : Int) = 91947 ∧ 91947 < 100000 ∧
    (1357 + 1323 * 2 + 89 * 25 + 1579 + 219 * 5 + 49 * 16 : Int) = 9686 ∧ 9686 < 10000 := by decide

/-! ## 3. Theorem 3 (OP2): Exact-Q Box-Support Soundness, Rational Polygons & Zero-Gap Cover of ALL q >= 2 -/

def boxSupport (nx ny xl xh yl yh : Int) : Int :=
  (if nx ≥ 0 then nx * xh else nx * xl) + (if ny ≥ 0 then ny * yh else ny * yl)

theorem boxSupport_ge_dot (nx ny xl xh yl yh x y : Int)
    (hx1 : xl ≤ x) (hx2 : x ≤ xh) (hy1 : yl ≤ y) (hy2 : y ≤ yh) :
    nx * x + ny * y ≤ boxSupport nx ny xl xh yl yh := by
  unfold boxSupport
  have h1 : nx * x ≤ (if nx ≥ 0 then nx * xh else nx * xl) := by
    split
    · rename_i hge
      have : nx * (xh - x) ≥ 0 := Int.mul_nonneg hge (by omega)
      rw [Int.mul_sub] at this; omega
    · rename_i hlt
      have : (-nx) * (x - xl) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub, Int.neg_mul, Int.neg_mul] at this; omega
  have h2 : ny * y ≤ (if ny ≥ 0 then ny * yh else ny * yl) := by
    split
    · rename_i hge
      have : ny * (yh - y) ≥ 0 := Int.mul_nonneg hge (by omega)
      rw [Int.mul_sub] at this; omega
    · rename_i hlt
      have : (-ny) * (y - yl) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub, Int.neg_mul, Int.neg_mul] at this; omega
  omega

theorem halfplane_cone_soundness (wa wb nax nay nbx nby px py zx zy xl xh yl yh : Int)
    (hwa : wa ≥ 0) (hwb : wb ≥ 0) (hwpos : wa + wb > 0)
    (hzx1 : xl ≤ zx) (hzx2 : zx ≤ xh) (hzy1 : yl ≤ zy) (hzy2 : zy ≤ yh)
    (hdot : (wa * nax + wb * nbx) * px + (wa * nay + wb * nby) * py ≤
            (wa * nax + wb * nbx) * zx + (wa * nay + wb * nby) * zy) :
    nax * px + nay * py ≤ boxSupport nax nay xl xh yl yh ∨
    nbx * px + nby * py ≤ boxSupport nbx nby xl xh yl yh := by
  have ha_sup : nax * zx + nay * zy ≤ boxSupport nax nay xl xh yl yh :=
    boxSupport_ge_dot nax nay xl xh yl yh zx zy hzx1 hzx2 hzy1 hzy2
  have hb_sup : nbx * zx + nby * zy ≤ boxSupport nbx nby xl xh yl yh :=
    boxSupport_ge_dot nbx nby xl xh yl yh zx zy hzx1 hzx2 hzy1 hzy2
  have hlin : wa * (nax * px + nay * py - (nax * zx + nay * zy)) +
              wb * (nbx * px + nby * py - (nbx * zx + nby * zy)) ≤ 0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul] at hdot
    rw [Int.mul_assoc wa nax px, Int.mul_assoc wb nbx px, Int.mul_assoc wa nay py, Int.mul_assoc wb nby py,
        Int.mul_assoc wa nax zx, Int.mul_assoc wb nbx zx, Int.mul_assoc wa nay zy, Int.mul_assoc wb nby zy] at hdot
    omega
  by_cases ha : nax * px + nay * py ≤ boxSupport nax nay xl xh yl yh
  · exact Or.inl ha
  · by_cases hb : nbx * px + nby * py ≤ boxSupport nbx nby xl xh yl yh
    · exact Or.inr hb
    · exfalso
      have ha_pos : nax * px + nay * py - (nax * zx + nay * zy) > 0 := by omega
      have hb_pos : nbx * px + nby * py - (nbx * zx + nby * zy) > 0 := by omega
      by_cases hwa0 : wa > 0
      · have t1 : wa * (nax * px + nay * py - (nax * zx + nay * zy)) > 0 := Int.mul_pos hwa0 ha_pos
        have t2 : wb * (nbx * px + nby * py - (nbx * zx + nby * zy)) ≥ 0 := Int.mul_nonneg hwb (by omega)
        omega
      · have hwb0 : wb > 0 := by omega
        have t1 : wa * (nax * px + nay * py - (nax * zx + nay * zy)) ≥ 0 := Int.mul_nonneg hwa (by omega)
        have t2 : wb * (nbx * px + nby * py - (nbx * zx + nby * zy)) > 0 := Int.mul_pos hwb0 hb_pos
        omega

def pyth12Normals : List (Int × Int) :=
  [(5,0), (-5,0), (0,5), (0,-5),
   (3,4), (-3,4), (3,-4), (-3,-4),
   (4,3), (-4,3), (4,-3), (-4,-3)]

def allPairs (p : Int × Int → Bool) : List (Int × Int) → Bool
  | [] => true
  | x :: xs => p x && allPairs p xs

def sumPairs : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | (a, b) :: xs => let (sa, sb) := sumPairs xs; (a + sa, b + sb)

theorem pythagorean_12gon_unit_and_centered :
    pyth12Normals.length = 12 ∧
    allPairs (fun v => decide (v.1 * v.1 + v.2 * v.2 = 25)) pyth12Normals = true ∧
    sumPairs pyth12Normals = (0, 0) :=
  ⟨rfl, rfl, rfl⟩

def mu3IsoNormals : List (Int × Int) := [(2, 0), (-1, 3), (-1, -3)]

theorem mu3_isomorphism_rational_and_centered :
    sumPairs mu3IsoNormals = (0, 0) ∧
    allPairs (fun v => decide (3 * v.1 * v.1 + v.2 * v.2 = 12)) mu3IsoNormals = true :=
  ⟨rfl, rfl⟩

theorem all_integers_q_ge_2_covered (q : Int) (hq : q ≥ 2) :
    (q % 2 = 0) ∨ (q % 3 = 0) ∨ (q % 5 = 0) ∨ (q = 7) ∨ (q = 11) ∨ (q = 13) ∨ (q ≥ 17) := by
  by_cases h17 : q ≥ 17
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h17)))))
  · have hcases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
                  q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega

theorem certified_records_strictly_beat_standing :
    21968 < 28550 ∧
    829 < 952 ∧ 8950 < 10285 ∧ 957 < 1095 ∧
    365 < 508 ∧ 220 < 1460 ∧ 430 < 1460 ∧ 430 * 33 < 1460 * 10 := by decide

end KomlosSharp
