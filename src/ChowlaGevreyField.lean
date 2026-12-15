/-
  ChowlaGevreyField.lean — Lean 4.36.0 + Mathlib v4.36.0
  Single-Level Gevrey Algebra, Elementary Phragmén–Lindelöf Watson's Lemma (without Hankel contours),
  `RateExpansionSystem d` Builder (with coupled `asymp`), and Universal Sectorial Borel–Laplace
  Theorem for Polynomially-Bounded Sectorial Kernels (`κ ∈ {1/2, 1}`).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaChowlaDiffIndep

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: Elementary Gamma Inequalities & Sector Utilities
-/

/-- Principal argument of `Complex.exp z` equals `z.im` whenever `z.im ∈ (-π, π]`. -/
theorem arg_exp_eq_im {z : ℂ} (h1 : -Real.pi < z.im) (h2 : z.im ≤ Real.pi) :
    Complex.arg (Complex.exp z) = z.im := by
  rw [Complex.arg_exp, toIocMod_eq_self]
  exact ⟨h1, by linarith⟩

/-- Uniform lower bound `exp(-1) ≤ Γ(1 + x)` for all `x ≥ 0`. -/
theorem gamma_one_add_ge_exp_neg_one_b {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-1) ≤ Real.Gamma (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  rw [Real.Gamma_eq_integral hpos]
  have hint_full : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (1 + x - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hpos
  have hint_sub : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 1) := by
    simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1
  have h1 : Real.exp (-1) = ∫ u in Ioi (1 : ℝ), Real.exp (-u) := by
    have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u :=
      fun u _ => (((hasDerivAt_neg u).exp).neg).congr_deriv (by ring)
    have htend : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sub htend]
  rw [h1]
  calc ∫ u in Ioi (1 : ℝ), Real.exp (-u)
      ≤ ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ (1 + x - 1) := by
        refine setIntegral_mono_on hint_sub (hint_full.mono_set (Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi fun u hu => ?_
        nlinarith [Real.exp_pos (-u), Real.one_le_rpow hu.le (by linarith : 0 ≤ 1 + x - 1)]
    _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 + x - 1) := by
        refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)

/-- Log-superadditivity `Γ(1 + a) * Γ(1 + b) ≤ Γ(1 + a + b)` for `a, b ≥ 0`. -/
theorem gamma_one_add_mul_le_b {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.Gamma (1 + a) * Real.Gamma (1 + b) ≤ Real.Gamma (1 + a + b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [Real.Gamma_one]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hconv := Real.convexOn_log_Gamma
    have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
    have h2_mem : (1 + a + b : ℝ) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    have ht1 : a / (a + b) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).mpr (by linarith)⟩
    have ht2 : b / (a + b) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hb hab_pos.le, (div_le_one hab_pos).mpr (by linarith)⟩
    have hsum1 : b / (a + b) + a / (a + b) = 1 := by field_simp [hab_pos.ne']; ring
    have hpt1 : (b / (a + b)) • (1 : ℝ) + (a / (a + b)) • (1 + a + b) = 1 + a := by
      simp only [smul_eq_mul]; field_simp [hab_pos.ne']; ring
    have hpt2 : (a / (a + b)) • (1 : ℝ) + (b / (a + b)) • (1 + a + b) = 1 + b := by
      simp only [smul_eq_mul]; field_simp [hab_pos.ne']; ring
    have hineq1 := hconv.2 h1_mem h2_mem ht2.1 ht1.1 hsum1
    have hineq2 := hconv.2 h1_mem h2_mem ht1.1 ht2.1 (by linarith)
    rw [hpt1] at hineq1; rw [hpt2] at hineq2
    simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, smul_eq_mul, mul_zero, zero_add] at hineq1 hineq2
    have hlog : Real.log (Real.Gamma (1 + a)) + Real.log (Real.Gamma (1 + b)) ≤
        Real.log (Real.Gamma (1 + a + b)) := by
      calc Real.log (Real.Gamma (1 + a)) + Real.log (Real.Gamma (1 + b))
          ≤ a / (a + b) * Real.log (Real.Gamma (1 + a + b)) +
              b / (a + b) * Real.log (Real.Gamma (1 + a + b)) := add_le_add hineq1 hineq2
        _ = (a / (a + b) + b / (a + b)) * Real.log (Real.Gamma (1 + a + b)) := by ring
        _ = 1 * Real.log (Real.Gamma (1 + a + b)) := by rw [add_comm, hsum1]
        _ = Real.log (Real.Gamma (1 + a + b)) := one_mul _
    rw [← Real.log_mul (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'] at hlog
    exact (Real.log_le_log_iff (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))).mp hlog

/-- Elementary upper bound `Γ(1 + x) ≤ (1 + x)^x` for all `x ≥ 0`. -/
theorem gamma_one_add_le_pow_b {x : ℝ} (hx : 0 ≤ x) : Real.Gamma (1 + x) ≤ (1 + x) ^ x := by
  have h01 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.Gamma (1 + y) ≤ 1 := fun y hy0 hy1 => by
    have hconv := Real.convexOn_Gamma
    have hpt : (1 - y) • (1 : ℝ) + y • (2 : ℝ) = 1 + y := by simp only [smul_eq_mul]; ring
    have hineq := hconv.2 (Set.mem_Ioi.mpr zero_lt_one : (1 : ℝ) ∈ Ioi 0)
      (Set.mem_Ioi.mpr two_pos : (2 : ℝ) ∈ Ioi 0)
      (show (0 : ℝ) ≤ 1 - y by linarith) hy0 (show (1 - y) + y = 1 by ring)
    rw [hpt, Real.Gamma_one, Real.Gamma_two] at hineq
    simpa [smul_eq_mul] using hineq
  have hind : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ (n : ℝ) + 1 → Real.Gamma (1 + y) ≤ (1 + y) ^ y := by
    intro n
    induction n with
    | zero =>
      intro y hy0 hy1
      rw [Nat.cast_zero, zero_add] at hy1
      exact (h01 y hy0 hy1).trans (Real.one_le_rpow (by linarith) hy0)
    | succ n ih =>
      intro y hy0 hy1
      by_cases hy_small : y ≤ 1
      · exact (h01 y hy0 hy_small).trans (Real.one_le_rpow (by linarith) hy0)
      · push Not at hy_small
        have hrec : Real.Gamma (1 + y) = y * Real.Gamma (1 + (y - 1)) := by
          rw [show (1 + y : ℝ) = (1 + (y - 1)) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
        have hstep := ih (y - 1) (by linarith) (by push_cast at hy1; linarith)
        have hpow_le : y * y ^ (y - 1) = y ^ y := by
          rw [← Real.rpow_one_add' (by linarith) (by linarith), show 1 + (y - 1) = y by ring]
        calc Real.Gamma (1 + y) = y * Real.Gamma (1 + (y - 1)) := hrec
          _ ≤ y * (1 + (y - 1)) ^ (y - 1) := mul_le_mul_of_nonneg_left hstep (by linarith)
          _ = y ^ y := by rw [show (1 + (y - 1) : ℝ) = y by ring, hpow_le]
          _ ≤ (1 + y) ^ y := Real.rpow_le_rpow (by linarith) (by linarith) hy0
  exact hind (Nat.ceil x) x hx (by linarith [Nat.le_ceil x])

/-- Comparison `Γ(1 + x) ≤ exp 1 * Γ(1 + y)` when `0 ≤ x ≤ y`. -/
theorem gamma_one_add_le_exp_mul_b {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.Gamma (1 + x) ≤ Real.exp 1 * Real.Gamma (1 + y) := by
  have h1 := gamma_one_add_mul_le_b hx (show 0 ≤ y - x by linarith)
  rw [show 1 + x + (y - x) = 1 + y by ring] at h1
  have hlow := gamma_one_add_ge_exp_neg_one_b (show 0 ≤ y - x by linarith)
  have hmul : Real.Gamma (1 + x) * Real.exp (-1) ≤ Real.Gamma (1 + y) :=
    (mul_le_mul_of_nonneg_left hlow (Real.Gamma_pos_of_pos (by linarith)).le).trans h1
  calc Real.Gamma (1 + x) = Real.exp 1 * (Real.Gamma (1 + x) * Real.exp (-1)) := by
        rw [mul_left_comm, ← Real.exp_add]; simp
    _ ≤ Real.exp 1 * Real.Gamma (1 + y) := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le

/-- Integer shift bound `Γ(1 + x + n) ≤ (exp 1)^(n * (x + n)) * Γ(1 + x)` for `x ≥ 0`, `n : ℕ`. -/
theorem gamma_one_add_nat_shift_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.Gamma (1 + x + (n : ℝ)) ≤ Real.exp ((n : ℝ) * (x + (n : ℝ))) * Real.Gamma (1 + x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Real.Gamma (1 + x + ((n + 1 : ℕ) : ℝ)) =
        (1 + x + (n : ℝ)) * Real.Gamma (1 + x + (n : ℝ)) := by
      push_cast
      rw [show 1 + x + ((n : ℝ) + 1) = (1 + x + (n : ℝ)) + 1 by ring, Real.Gamma_add_one (by positivity)]
    have hlin : 1 + x + (n : ℝ) ≤ Real.exp (x + (n : ℝ)) := by linarith [Real.add_one_le_exp (x + (n : ℝ))]
    calc Real.Gamma (1 + x + ((n + 1 : ℕ) : ℝ))
        = (1 + x + (n : ℝ)) * Real.Gamma (1 + x + (n : ℝ)) := hrec
      _ ≤ Real.exp (x + (n : ℝ)) * (Real.exp ((n : ℝ) * (x + (n : ℝ))) * Real.Gamma (1 + x)) :=
          mul_le_mul hlin ih (Real.Gamma_pos_of_pos (by positivity)).le (Real.exp_pos _).le
      _ = Real.exp ((x + (n : ℝ)) + (n : ℝ) * (x + (n : ℝ))) * Real.Gamma (1 + x) := by
          rw [← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (x + ((n + 1 : ℕ) : ℝ))) * Real.Gamma (1 + x) := by
          gcongr; push_cast; nlinarith

theorem nhdsWithin_one_Iio_neBot_b : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε =>
    ⟨1 - ε / 2, show (1 - ε / 2 : ℝ) < 1 by linarith, by
      rw [Real.dist_eq, show (1 : ℝ) - (1 - ε / 2) = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith⟩

theorem tendsto_neg_log_rpow_zero {M : ℕ} (hM : 0 < M) :
    Tendsto (fun t : ℝ => (-Real.log t) ^ ((1 : ℝ) / (M : ℝ)))
      (nhdsWithin (1 : ℝ) (Iio 1)) (nhdsWithin (0 : ℝ) (Ioi 0)) := by
  have hlog : Tendsto (fun t : ℝ => -Real.log t) (nhdsWithin (1 : ℝ) (Iio 1)) (nhdsWithin (0 : ℝ) (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => neg_pos.mpr (Real.log_neg ht.1 ht.2)⟩
    have h1 : Tendsto (fun t : ℝ => -Real.log t) (𝓝 (1 : ℝ)) (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).neg.tendsto
    rw [Real.log_one, neg_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun s : ℝ => s ^ ((1 : ℝ) / (M : ℝ))) (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhdsWithin (0 : ℝ) (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun s hs => Real.rpow_pos_of_pos hs _⟩
    have hc : Continuous (fun s : ℝ => s ^ ((1 : ℝ) / (M : ℝ))) :=
      Real.continuous_rpow_const (by positivity)
    have h0 : (0 : ℝ) ^ ((1 : ℝ) / (M : ℝ)) = 0 := Real.zero_rpow (by positivity)
    have h1 : Tendsto (fun s : ℝ => s ^ ((1 : ℝ) / (M : ℝ))) (𝓝 (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / (M : ℝ)))) := hc.continuousAt.tendsto
    rw [h0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact hpow.comp hlog

/-!
## Section 2: Elementary Phragmén–Lindelöf Watson's Lemma & Single-Level Gevrey Algebra
-/

/-- Optimal Gevrey truncation: zero formal expansion implies `exp(-c₁ |z|^{-k})` sectorial decay. -/
private lemma gevrey_zero_exp_decay {k : ℕ} (hk : 0 < k) {r₀ δ C A : ℝ} {N₀ : ℤ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hA : 0 < A)
    (hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, (0 : HahnSeries ℤ ℂ).coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :
    let c₁ : ℝ := (2 * Real.exp 1 * A) ^ (-(k : ℝ)) / 2
    let r₁ : ℝ := min r₀ (1 / (2 * Real.exp 1 * A * (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
    0 < c₁ ∧ 0 < r₁ ∧ r₁ ≤ r₀ ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ →
        ‖z ^ (-N₀) * g z‖ ≤ C * Real.exp 1 * Real.exp (-c₁ * ‖z‖ ^ (-(k : ℝ))) := by
  intro c₁ r₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  refine ⟨hc₁, hr₁, min_le_left _ _, fun z hz0 hzr hza => ?_⟩
  let X : ℝ := (2 * Real.exp 1 * A * ‖z‖) ^ (-(k : ℝ))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hX_ge2 : 2 ≤ X := by
    have hzr2 : ‖z‖ < 1 / (2 * Real.exp 1 * A * (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
      lt_of_lt_of_le hzr (min_le_right _ _)
    have hmul : 2 * Real.exp 1 * A * ‖z‖ < (2 : ℝ) ^ (-((1 : ℝ) / (k : ℝ))) := by
      rw [Real.rpow_neg zero_le_two, ← one_div]
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1 * A * (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)))).mp hzr2
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      linarith
    have hinv : (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (2 * Real.exp 1 * A * ‖z‖)⁻¹ := by
      have h1 := one_div_lt_one_div_of_lt (by positivity) hmul
      rw [one_div, Real.rpow_neg zero_le_two, inv_inv] at h1
      simpa only [one_div] using h1.le
    calc (2 : ℝ) = ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ (k : ℝ) := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ ((2 * Real.exp 1 * A * ‖z‖)⁻¹) ^ (k : ℝ) :=
          Real.rpow_le_rpow (by positivity) hinv hk_pos.le
      _ = X := by dsimp [X]; rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  let N : ℕ := Nat.floor ((k : ℝ) * X)
  have hN_le : (N : ℝ) / (k : ℝ) ≤ X := by
    rw [div_le_iff₀ hk_pos]; exact (Nat.floor_le (by positivity)).trans (by linarith)
  have hN_ge : X - 1 ≤ (N : ℝ) / (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((k : ℝ) * X)
    rw [le_div_iff₀ hk_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hstep := hB z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza N
  simp only [HahnSeries.coeff_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hstep
  have hgam := gamma_one_add_le_pow_b (show 0 ≤ (N : ℝ) / (k : ℝ) by positivity)
  have hbase_le : 1 + (N : ℝ) / (k : ℝ) ≤ 2 * X := by linarith
  have hA_comb : A ^ N * (1 + (N : ℝ) / (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) * ‖z‖ ^ N ≤
      Real.exp (-((N : ℝ) / (k : ℝ))) := by
    have hN_eq : (N : ℝ) = (k : ℝ) * ((N : ℝ) / (k : ℝ)) := (mul_div_cancel₀ (N : ℝ) hk_pos.ne').symm
    have hAz : A ^ N * ‖z‖ ^ N = ((A * ‖z‖) ^ (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) := by
      calc A ^ N * ‖z‖ ^ N = (A * ‖z‖) ^ (N : ℝ) := by rw [← mul_pow, ← Real.rpow_natCast]
        _ = (A * ‖z‖) ^ ((k : ℝ) * ((N : ℝ) / (k : ℝ))) := by congr 1
        _ = ((A * ‖z‖) ^ (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) := Real.rpow_mul (by positivity) _ _
    have hprod_le : (A * ‖z‖) ^ (k : ℝ) * (2 * X) ≤ Real.exp (-1) := by
      have hX_eq : X = (2 * Real.exp 1) ^ (-(k : ℝ)) * (A * ‖z‖) ^ (-(k : ℝ)) := by
        dsimp [X]; rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
      rw [hX_eq, show (A * ‖z‖) ^ (k : ℝ) * (2 * ((2 * Real.exp 1) ^ (-(k : ℝ)) * (A * ‖z‖) ^ (-(k : ℝ)))) =
        2 * (2 * Real.exp 1) ^ (-(k : ℝ)) * ((A * ‖z‖) ^ (k : ℝ) * (A * ‖z‖) ^ (-(k : ℝ))) by ring,
        ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2e : 2 * Real.exp 1 ≤ (2 * Real.exp 1) ^ (k : ℝ) := by
        calc 2 * Real.exp 1 = (2 * Real.exp 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (2 * Real.exp 1) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hk1
      rw [Real.rpow_neg (by positivity), Real.exp_neg]
      calc 2 * ((2 * Real.exp 1) ^ (k : ℝ))⁻¹ ≤ 2 * (2 * Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2e) zero_le_two
        _ = (Real.exp 1)⁻¹ := by field_simp [(Real.exp_pos 1).ne']
    calc A ^ N * (1 + (N : ℝ) / (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) * ‖z‖ ^ N
        = (A ^ N * ‖z‖ ^ N) * (1 + (N : ℝ) / (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) := by ring
      _ ≤ ((A * ‖z‖) ^ (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) * (2 * X) ^ ((N : ℝ) / (k : ℝ)) := by
          rw [hAz]; gcongr
      _ = ((A * ‖z‖) ^ (k : ℝ) * (2 * X)) ^ ((N : ℝ) / (k : ℝ)) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ (Real.exp (-1)) ^ ((N : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
      _ = Real.exp (-((N : ℝ) / (k : ℝ))) := by rw [← Real.exp_mul]; congr 1; ring
  have hX_c1 : c₁ * ‖z‖ ^ (-(k : ℝ)) = X / 2 := by
    dsimp [c₁, X]; rw [Real.mul_rpow (by positivity) (norm_nonneg z)]; ring
  have hexp_step : Real.exp (-((N : ℝ) / (k : ℝ))) ≤ Real.exp 1 * Real.exp (-c₁ * ‖z‖ ^ (-(k : ℝ))) := by
    rw [← Real.exp_add, show -c₁ * ‖z‖ ^ (-(k : ℝ)) = -(c₁ * ‖z‖ ^ (-(k : ℝ))) by ring, hX_c1]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ‖z ^ (-N₀) * g z‖
      ≤ C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := hstep
    _ ≤ C * (A ^ N * (1 + (N : ℝ) / (k : ℝ)) ^ ((N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
        have : C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N =
            C * (A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by ring
        rw [this]; gcongr
    _ ≤ C * Real.exp (-((N : ℝ) / (k : ℝ))) := mul_le_mul_of_nonneg_left hA_comb hC.le
    _ ≤ C * (Real.exp 1 * Real.exp (-c₁ * ‖z‖ ^ (-(k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_step hC.le
    _ = C * Real.exp 1 * Real.exp (-c₁ * ‖z‖ ^ (-(k : ℝ))) := by ring

/-- Openness and closure inclusion for the bounded sectorial annulus `{R₁ < ‖v‖ < R₂, |arg v| < β}`. -/
private lemma sector_annulus_open_and_closed {R₁ R₂ β : ℝ} (hR₁ : 0 < R₁) (hβ_pos : 0 < β)
    (hβ_lt_pi : β < Real.pi) :
    let U : Set ℂ := {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₂ ∧ |Complex.arg v| < β}
    IsOpen U ∧ closure U ⊆ {v : ℂ | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂ ∧ |Complex.arg v| ≤ β} := by
  intro U
  have hopen : IsOpen U := by
    have h1 : IsOpen {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₂} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have h2 : U = {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₂} ∩ {v : ℂ | ‖v‖ * Real.cos β < v.re} := by
      ext w; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
      · have hwpos : 0 < ‖w‖ := lt_trans hR₁ h1
        have hlt : Real.cos β < Real.cos |Complex.arg w| :=
          Real.strictAntiOn_cos ⟨abs_nonneg _, le_trans h3.le hβ_lt_pi.le⟩
            ⟨hβ_pos.le, hβ_lt_pi.le⟩ h3
        rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hwpos), lt_div_iff₀ hwpos] at hlt; linarith
      · have hwpos : 0 < ‖w‖ := lt_trans hR₁ h1
        have hlt : Real.cos β < Real.cos |Complex.arg w| := by
          rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hwpos)]
          exact (lt_div_iff₀ hwpos).mpr (by linarith)
        by_contra hge; push Not at hge
        have hle : Real.cos |Complex.arg w| ≤ Real.cos β :=
          Real.strictAntiOn_cos.antitoneOn ⟨hβ_pos.le, hβ_lt_pi.le⟩
            ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩ hge
        linarith
    rw [h2]; exact h1.inter (isOpen_lt (continuous_norm.mul continuous_const) Complex.continuous_re)
  have hclosed : IsClosed {v : ℂ | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂ ∧ |Complex.arg v| ≤ β} := by
    have h1 : IsClosed {v : ℂ | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have h2 : {v : ℂ | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂ ∧ |Complex.arg v| ≤ β} =
        {v : ℂ | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂} ∩ {v : ℂ | ‖v‖ * Real.cos β ≤ v.re} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
      · have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hR₁ h1
        have hcos_le : Real.cos β ≤ Real.cos |Complex.arg v| :=
          Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, le_trans h3 hβ_lt_pi.le⟩
            ⟨hβ_pos.le, hβ_lt_pi.le⟩ h3
        rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hvpos), le_div_iff₀ hvpos] at hcos_le
        linarith
      · have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hR₁ h1
        have hcos_le : Real.cos β ≤ Real.cos |Complex.arg v| := by
          rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hvpos)]
          exact (le_div_iff₀ hvpos).mpr (by linarith)
        by_contra hgt; push Not at hgt
        have hlt : Real.cos |Complex.arg v| < Real.cos β :=
          Real.strictAntiOn_cos ⟨hβ_pos.le, hβ_lt_pi.le⟩
            ⟨abs_nonneg _, Complex.abs_arg_le_pi v⟩ hgt
        linarith
    rw [h2]; exact h1.inter (isClosed_le (continuous_norm.mul continuous_const) Complex.continuous_re)
  exact ⟨hopen, closure_minimal (fun v hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩) hclosed⟩

/-- Phragmén–Lindelöf vanishing on a sector of half-opening `β ∈ (π/2, π)` with `O(exp(-c₁ |v|))` decay. -/
private lemma phragmen_lindelof_sector_zero {R₁ β c₁ M₀ : ℝ} {H : ℂ → ℂ}
    (hR₁_pos : 0 < R₁) (hβ_gt : Real.pi / 2 < β) (hβ_lt_pi : β < Real.pi)
    (hc₁ : 0 < c₁) (hM₀ : 0 < M₀)
    (hH_diff : ∀ v : ℂ, R₁ ≤ ‖v‖ → |Complex.arg v| ≤ β → DifferentiableAt ℂ H v)
    (hH_bound : ∀ v : ℂ, R₁ ≤ ‖v‖ → |Complex.arg v| ≤ β → ‖H v‖ ≤ M₀ * Real.exp (-c₁ * ‖v‖)) :
    ∀ x : ℝ, R₁ < x → H (x : ℂ) = 0 := by
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ_gt
  let γ : ℝ := (Real.pi / (2 * β) + 1) / 2
  have hγ_gt : Real.pi / (2 * β) < γ := by
    have h1 : Real.pi / (2 * β) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by
    have h1 : Real.pi / (2 * β) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp [γ]; linarith
  have hγ_pos : 0 < γ := lt_trans (div_pos Real.pi_pos (by positivity)) hγ_gt
  have hcos_neg : Real.cos (γ * β) < 0 := by
    have h1 : Real.pi / 2 < γ * β := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * β)).mp hγ_gt; linarith
    have h2 : γ * β < Real.pi := by nlinarith
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [Real.pi_pos])
  intro x hx
  suffices hle0 : ∀ ε : ℝ, 0 < ε → ‖H (x : ℂ)‖ ≤ ε by
    exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle0 ε hε) (norm_nonneg _))
  intro ε hε
  have hdiff_pos : 0 < x ^ γ - R₁ ^ γ := sub_pos.mpr (Real.rpow_lt_rpow hR₁_pos.le hx hγ_pos)
  let lam : ℝ := max 1 ((Real.log (M₀ / ε) + 1) / (x ^ γ - R₁ ^ γ))
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₂ : ℝ := max (x + 1) ((lam / c₁) ^ (1 / (1 - γ)) + 1)
  have hR₁_lt_R₂ : R₁ < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₂_dom : lam * R₂ ^ γ ≤ c₁ * R₂ := by
    have hge : (lam / c₁) ^ (1 / (1 - γ)) ≤ R₂ := le_trans (by linarith) (le_max_right _ _)
    have hpow : lam / c₁ ≤ R₂ ^ (1 - γ) := by
      calc lam / c₁ = ((lam / c₁) ^ (1 / (1 - γ))) ^ (1 - γ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ R₂ ^ (1 - γ) := Real.rpow_le_rpow (by positivity) hge (by linarith)
    have hmul := (div_le_iff₀ hc₁).mp hpow
    calc lam * R₂ ^ γ ≤ (R₂ ^ (1 - γ) * c₁) * R₂ ^ γ := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = c₁ * (R₂ ^ (1 - γ) * R₂ ^ γ) := by ring
      _ = c₁ * R₂ := by
          rw [← Real.rpow_add (lt_trans hR₁_pos hR₁_lt_R₂), show (1 - γ) + γ = 1 by ring, Real.rpow_one]
  let U : Set ℂ := {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₂ ∧ |Complex.arg v| < β}
  let F_lam : ℂ → ℂ := fun v => H v * Complex.exp ((lam : ℂ) * Complex.exp ((γ : ℂ) * Complex.log v))
  have hU_bdd : Bornology.IsBounded U :=
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := R₂)).subset fun v hv => by
      rw [Metric.mem_ball, dist_zero_right]; exact hv.2.1
  obtain ⟨hU_open, hclos_sub⟩ := sector_annulus_open_and_closed (R₂ := R₂) hR₁_pos hβ_pos hβ_lt_pi
  have hF_diff_cl : ∀ v ∈ closure U, DifferentiableAt ℂ F_lam v := fun v hv => by
    have ⟨h1, _, h3⟩ := hclos_sub hv
    have hv_ne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR₁_pos h1)
    have hslit : v ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero]
      intro hle
      have harg_pi : |Complex.arg v| = Real.pi := by
        rw [Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hle.1 (fun h0 => hv_ne (Complex.ext h0 hle.2)), hle.2⟩,
          abs_of_pos Real.pi_pos]
      linarith
    exact (hH_diff v h1 h3).mul (((Complex.differentiableAt_log hslit).const_mul _).cexp.const_mul _).cexp
  have hF_dcl : DiffContOnCl ℂ F_lam U :=
    ⟨fun v hv => (hF_diff_cl v (subset_closure hv)).differentiableWithinAt,
     fun v hv => (hF_diff_cl v hv).continuousAt.continuousWithinAt⟩
  let M_bd : ℝ := M₀ * Real.exp (lam * R₁ ^ γ)
  have hfront : ∀ v ∈ frontier U, ‖F_lam v‖ ≤ M_bd := fun v hv => by
    have hv_cl := hclos_sub hv.1
    have hv_nint : v ∉ U := by have hv2 := hv.2; rwa [hU_open.interior_eq] at hv2
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hR₁_pos hv_cl.1
    have hF_norm : ‖F_lam v‖ = ‖H v‖ * Real.exp (lam * ‖v‖ ^ γ * Real.cos (γ * Complex.arg v)) := by
      dsimp [F_lam]; rw [norm_mul, Complex.norm_exp]; congr 2
      have hexp_re : ((lam : ℂ) * Complex.exp ((γ : ℂ) * Complex.log v)).re =
          lam * (Real.exp (γ * Real.log ‖v‖) * Real.cos (γ * Complex.arg v)) := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
        simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im]
      rw [hexp_re, mul_comm γ (Real.log ‖v‖), ← Real.rpow_def_of_pos hv_pos]; ring
    rw [hF_norm]
    have hH_v := hH_bound v hv_cl.1 hv_cl.2.2
    by_cases hR1_eq : ‖v‖ = R₁
    · have h1 : Real.cos (γ * Complex.arg v) ≤ 1 := Real.cos_le_one _
      have hexp1 : Real.exp (-c₁ * ‖v‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖H v‖ * Real.exp (lam * ‖v‖ ^ γ * Real.cos (γ * Complex.arg v))
          ≤ (M₀ * Real.exp (-c₁ * ‖v‖)) * Real.exp (lam * R₁ ^ γ) := by
            refine mul_le_mul hH_v (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
            rw [hR1_eq]; exact mul_le_of_le_one_right (by positivity) h1
        _ ≤ (M₀ * 1) * Real.exp (lam * R₁ ^ γ) := by gcongr
        _ = M_bd := by dsimp [M_bd]; ring
    · by_cases hR2_eq : ‖v‖ = R₂
      · have h1 : Real.cos (γ * Complex.arg v) ≤ 1 := Real.cos_le_one _
        have h2 : -c₁ * R₂ + lam * R₂ ^ γ * Real.cos (γ * Complex.arg v) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * R₂ ^ γ)
          linarith [hR₂_dom]
        calc ‖H v‖ * Real.exp (lam * ‖v‖ ^ γ * Real.cos (γ * Complex.arg v))
            ≤ (M₀ * Real.exp (-c₁ * R₂)) *
                Real.exp (lam * R₂ ^ γ * Real.cos (γ * Complex.arg v)) := by
              rw [← hR2_eq]; exact mul_le_mul_of_nonneg_right hH_v (Real.exp_pos _).le
          _ = M₀ * Real.exp (-c₁ * R₂ + lam * R₂ ^ γ * Real.cos (γ * Complex.arg v)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ M₀ * Real.exp 0 := by gcongr
          _ ≤ M_bd := by dsimp [M_bd]; rw [Real.exp_zero]; gcongr; exact Real.one_le_exp (by positivity)
      · have harg_eq : |Complex.arg v| = β := by
          by_contra hne
          exact hv_nint ⟨lt_of_le_of_ne hv_cl.1 (Ne.symm hR1_eq),
            lt_of_le_of_ne hv_cl.2.1 hR2_eq, lt_of_le_of_ne hv_cl.2.2 hne⟩
        have hcos_eq : Real.cos (γ * Complex.arg v) = Real.cos (γ * β) := by
          rw [← Real.cos_abs (γ * Complex.arg v), abs_mul, abs_of_pos hγ_pos, harg_eq]
        rw [hcos_eq]
        have hexp1 : Real.exp (-c₁ * ‖v‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hexp2 : Real.exp (lam * ‖v‖ ^ γ * Real.cos (γ * β)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos_neg.le)
        calc ‖H v‖ * Real.exp (lam * ‖v‖ ^ γ * Real.cos (γ * β))
            ≤ (M₀ * Real.exp (-c₁ * ‖v‖)) * 1 :=
              mul_le_mul hH_v hexp2 (Real.exp_pos _).le (by positivity)
          _ ≤ (M₀ * 1) * 1 := by gcongr
          _ ≤ M_bd := by
              dsimp [M_bd]; rw [mul_one, mul_one]
              exact le_mul_of_one_le_right hM₀.le (Real.one_le_exp (by positivity))
  have hx_mem : (x : ℂ) ∈ U := ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hx,
    by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _),
    by rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]; exact hβ_pos⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hF_dcl hfront (subset_closure hx_mem)
  have hx_norm : ‖F_lam (x : ℂ)‖ = ‖H (x : ℂ)‖ * Real.exp (lam * x ^ γ) := by
    dsimp [F_lam]
    have hx_pos : 0 < x := lt_trans hR₁_pos hx
    rw [norm_mul, Complex.norm_exp]; congr 2
    rw [← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm γ (Real.log x), ← Real.rpow_def_of_pos hx_pos]
  rw [hx_norm] at hmax
  have hlam_ge : (Real.log (M₀ / ε) + 1) ≤ lam * (x ^ γ - R₁ ^ γ) :=
    (div_le_iff₀ hdiff_pos).mp (le_max_right _ _)
  have hdiv : ‖H (x : ℂ)‖ ≤ M₀ * Real.exp (-(lam * (x ^ γ - R₁ ^ γ))) := by
    have h1 : ‖H (x : ℂ)‖ * Real.exp (lam * x ^ γ) ≤
        (M₀ * Real.exp (-(lam * (x ^ γ - R₁ ^ γ)))) * Real.exp (lam * x ^ γ) := by
      calc ‖H (x : ℂ)‖ * Real.exp (lam * x ^ γ) ≤ M_bd := hmax
        _ = M₀ * (Real.exp (-(lam * (x ^ γ - R₁ ^ γ))) * Real.exp (lam * x ^ γ)) := by
            dsimp [M_bd]; rw [← Real.exp_add]; congr 2; ring
        _ = (M₀ * Real.exp (-(lam * (x ^ γ - R₁ ^ γ)))) * Real.exp (lam * x ^ γ) := by ring
    exact le_of_mul_le_mul_right h1 (Real.exp_pos _)
  calc ‖H (x : ℂ)‖ ≤ M₀ * Real.exp (-(lam * (x ^ γ - R₁ ^ γ))) := hdiv
    _ ≤ M₀ * Real.exp (-(Real.log (M₀ / ε))) := by gcongr; linarith
    _ = M₀ * (M₀ / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = ε := by rw [inv_div, mul_div_cancel₀ _ hM₀.ne']

/-- **Elementary Phragmén–Lindelöf Watson's Lemma (without Hankel contours):**
If `HasSectorGevreyAsymp k M f 0` (`k ≥ 1`, `M ≥ 1`), then `f = 0` in `GermOneMinus`. -/
theorem hasSectorGevreyAsymp_eq_zero_of_series_zero {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {f : GermOneMinus} (hf : HasSectorGevreyAsymp k M f 0) : f = 0 := by
  rcases hf with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, _, hdiff, hf_eq, hB⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hc₁, hr₁, hr₁_le, hexp_decay⟩ := gevrey_zero_exp_decay hk hr₀ hC hA hB
  let c₁ : ℝ := (2 * Real.exp 1 * A) ^ (-(k : ℝ)) / 2
  let r₁ : ℝ := min r₀ (1 / (2 * Real.exp 1 * A * (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
  let θ : ℝ := min ((k : ℝ) * δ) (3 * Real.pi / 4)
  have hθ_gt : Real.pi / 2 < θ := by
    refine lt_min ?_ (by linarith [Real.pi_pos])
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hδ
    linarith
  have hθ_lt : θ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  let β : ℝ := (Real.pi / 2 + θ) / 2
  have hβ_gt : Real.pi / 2 < β := by dsimp [β]; linarith
  have hβ_lt : β < θ := by dsimp [β]; linarith
  have hβ_lt_pi : β < Real.pi := lt_trans hβ_lt hθ_lt
  let R₁ : ℝ := (r₁ / 2) ^ (-(k : ℝ)) + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  let φ : ℂ → ℂ := fun v => Complex.exp (((-(1 / (k : ℝ)) : ℝ) : ℂ) * Complex.log v)
  let H : ℂ → ℂ := fun v => (φ v) ^ (-N₀) * g (φ v)
  have hφ_props : ∀ v : ℂ, R₁ ≤ ‖v‖ → |Complex.arg v| ≤ β →
      v ∈ Complex.slitPlane ∧ 0 < ‖φ v‖ ∧ ‖φ v‖ = ‖v‖ ^ (-(1 : ℝ) / (k : ℝ)) ∧
        ‖φ v‖ < r₁ ∧ |Complex.arg (φ v)| < δ := by
    intro v hvR hvA
    have hv_ne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR₁_pos hvR)
    have hslit : v ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero]
      intro hle
      have harg_pi : |Complex.arg v| = Real.pi := by
        rw [Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hle.1 (fun h0 => hv_ne (Complex.ext h0 hle.2)), hle.2⟩,
          abs_of_pos Real.pi_pos]
      linarith
    have hnorm_φ : ‖φ v‖ = ‖v‖ ^ (-(1 : ℝ) / (k : ℝ)) := by
      dsimp [φ]
      rw [Complex.norm_exp,
        show (((-(1 / (k : ℝ)) : ℝ) : ℂ) * Complex.log v).re = -(1 / (k : ℝ)) * Real.log ‖v‖ by
          simp [Complex.mul_re, Complex.log_re],
        Real.rpow_def_of_pos (lt_of_lt_of_le hR₁_pos hvR)]
      congr 1; ring
    have hφ_pos : 0 < ‖φ v‖ := by rw [hnorm_φ]; exact Real.rpow_pos_of_pos (lt_of_lt_of_le hR₁_pos hvR) _
    have hφ_lt : ‖φ v‖ < r₁ := by
      rw [hnorm_φ]
      have hv_gt : (r₁ / 2) ^ (-(k : ℝ)) < ‖v‖ := by dsimp [R₁] at hvR; linarith
      calc ‖v‖ ^ (-(1 : ℝ) / (k : ℝ))
          < ((r₁ / 2) ^ (-(k : ℝ))) ^ (-(1 : ℝ) / (k : ℝ)) := by
            rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_strictAnti₀ (by positivity) (Real.rpow_lt_rpow (by positivity) hv_gt (by positivity))
        _ = r₁ / 2 := by
            rw [← Real.rpow_mul (by positivity), show -(k : ℝ) * (-(1 : ℝ) / (k : ℝ)) = 1 by field_simp [hk_pos.ne'],
              Real.rpow_one]
        _ < r₁ := half_lt_self hr₁
    have harg_φ : |Complex.arg (φ v)| < δ := by
      dsimp [φ]
      have him : (((-(1 / (k : ℝ)) : ℝ) : ℂ) * Complex.log v).im = -(1 / (k : ℝ)) * Complex.arg v := by
        simp [Complex.mul_im, Complex.log_im]
      have hbd_im : |-(1 / (k : ℝ)) * Complex.arg v| < Real.pi := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc (1 / (k : ℝ)) * |Complex.arg v| ≤ 1 * |Complex.arg v| := by
              gcongr; exact div_le_one_of_le₀ hk1 hk_pos.le
          _ = |Complex.arg v| := one_mul _
          _ ≤ β := hvA
          _ < Real.pi := hβ_lt_pi
      have harg_eq : Complex.arg (Complex.exp (((-(1 / (k : ℝ)) : ℝ) : ℂ) * Complex.log v)) =
          -(1 / (k : ℝ)) * Complex.arg v := by
        rw [← him]
        exact arg_exp_eq_im (by rw [him]; exact (abs_lt.mp hbd_im).1) (by rw [him]; exact le_of_lt (abs_lt.mp hbd_im).2)
      rw [harg_eq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (k : ℝ)), one_div, inv_mul_eq_div,
        div_lt_iff₀ hk_pos, mul_comm]
      exact lt_of_le_of_lt hvA (lt_of_lt_of_le hβ_lt (min_le_left _ _))
    exact ⟨hslit, hφ_pos, hnorm_φ, hφ_lt, harg_φ⟩
  have hH_diff : ∀ v : ℂ, R₁ ≤ ‖v‖ → |Complex.arg v| ≤ β → DifferentiableAt ℂ H v := by
    intro v hvR hvA
    obtain ⟨hslit, hφ_pos, _, hφ_lt, harg_φ⟩ := hφ_props v hvR hvA
    have hφ_diff : DifferentiableAt ℂ φ v := ((Complex.differentiableAt_log hslit).const_mul _).cexp
    exact (DifferentiableAt.zpow hφ_diff (Or.inl (norm_pos_iff.mp hφ_pos))).mul
      ((hdiff (φ v) hφ_pos (lt_of_lt_of_le hφ_lt hr₁_le) harg_φ).comp v hφ_diff)
  have hH_bound : ∀ v : ℂ, R₁ ≤ ‖v‖ → |Complex.arg v| ≤ β →
      ‖H v‖ ≤ (C * Real.exp 1) * Real.exp (-c₁ * ‖v‖) := by
    intro v hvR hvA
    obtain ⟨_, hφ_pos, hnorm_φ, hφ_lt, harg_φ⟩ := hφ_props v hvR hvA
    have h1 := hexp_decay (φ v) hφ_pos hφ_lt harg_φ
    have hpow_back : ‖φ v‖ ^ (-(k : ℝ)) = ‖v‖ := by
      rw [hnorm_φ, ← Real.rpow_mul (by linarith [hR₁_pos]),
        show (-(1 : ℝ) / (k : ℝ)) * (-(k : ℝ)) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]
    simpa [H, c₁, hpow_back] using h1
  have hH_zero : ∀ x : ℝ, R₁ < x → H (x : ℂ) = 0 :=
    phragmen_lindelof_sector_zero hR₁_pos hβ_gt hβ_lt_pi hc₁ (mul_pos hC (Real.exp_pos 1)) hH_diff hH_bound
  rw [hf_eq]
  change (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) =
    (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus)
  refine Filter.Germ.coe_eq.mpr ?_
  have htend := tendsto_neg_log_rpow_zero hM
  let s₀ : ℝ := R₁ ^ (-(1 : ℝ) / (k : ℝ))
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hR₁_pos _
  filter_upwards [htend.eventually (Ioo_mem_nhdsGT hs₀)] with t ht
  set u : ℝ := (-Real.log t) ^ ((1 : ℝ) / (M : ℝ))
  have hu_pos : 0 < u := ht.1
  let v : ℝ := u ^ (-(k : ℝ))
  have hv_gt : R₁ < v := by
    have h1 : s₀ ^ (-(k : ℝ)) < u ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hs₀.le, Real.rpow_neg hu_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_lt_rpow hu_pos.le ht.2 hk_pos)
    have hs₀k : s₀ ^ (-(k : ℝ)) = R₁ := by
      dsimp [s₀]; rw [← Real.rpow_mul hR₁_pos.le,
        show (-(1 : ℝ) / (k : ℝ)) * (-(k : ℝ)) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]
    rwa [hs₀k] at h1
  have hφv : φ (v : ℂ) = (u : ℂ) := by
    dsimp [φ]
    have hv_pos : 0 < v := lt_trans hR₁_pos hv_gt
    rw [← Complex.ofReal_log hv_pos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1; rw [mul_comm, ← Real.rpow_def_of_pos hv_pos]
    dsimp [v]; rw [← Real.rpow_mul hu_pos.le, show -(k : ℝ) * -(1 / (k : ℝ)) = 1 by field_simp [hk_pos.ne'],
      Real.rpow_one]
  have hH0 := hH_zero v hv_gt
  dsimp [H] at hH0; rw [hφv] at hH0
  exact (mul_eq_zero.mp hH0).resolve_left (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hu_pos.ne'))

/-- Clean shift-down helper taking explicit witness parameters. -/
private lemma gevrey_shift_down_witness {k M : ℕ} (hk : 0 < k) {f : GermOneMinus} {S : HahnSeries ℤ ℂ}
    {r₀ δ C A : ℝ} {N₀ N₁ : ℤ} {g : ℂ → ℂ} (hr₀ : 0 < r₀) (_hδ : Real.pi / (2 * (k : ℝ)) < δ)
    (hC : 0 < C) (hA : 0 < A) (hN : N₁ ≤ N₀)
    (hS0 : ∀ m : ℤ, m < N₀ → S.coeff m = 0)
    (_hdiff : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → DifferentiableAt ℂ g z)
    (_hf : f = (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus))
    (hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :
    ∃ (r₁ C₁ A₁ : ℝ), 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < C₁ ∧ 0 < A₁ ∧
      (∀ m : ℤ, m < N₁ → S.coeff m = 0) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ → ∀ N : ℕ,
        ‖z ^ (-N₁) * g z - ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n‖ ≤
          C₁ * A₁ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
  let d_s : ℕ := Int.toNat (N₀ - N₁)
  have hd_eq : (d_s : ℤ) = N₀ - N₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨min r₀ 1, C * Real.exp 1, max A 1, lt_min hr₀ zero_lt_one, min_le_left _ _,
    mul_pos hC (Real.exp_pos 1), lt_of_lt_of_le hA (le_max_left _ _),
    fun m hm => hS0 m (lt_of_lt_of_le hm hN), fun z hz0 hzr hza N => ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hz_r0 : ‖z‖ < r₀ := lt_of_lt_of_le hzr (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzr (min_le_right _ _))
  have hA1 : 1 ≤ max A 1 := le_max_right _ _
  have hAA : A ≤ max A 1 := le_max_left _ _
  by_cases hNd : N ≤ d_s
  · have h0 := hB z hz0 hz_r0 hza 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, Nat.cast_zero,
      zero_div, add_zero, Real.Gamma_one] at h0
    have hsum0 : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hS0 _ (by have := Finset.mem_range.mp hn; omega), zero_mul]
    rw [hsum0, sub_zero]
    have hfac : z ^ (-N₁) * g z = z ^ d_s * (z ^ (-N₀) * g z) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 2; omega
    rw [hfac, norm_mul, norm_pow]
    have hpow : ‖z‖ ^ d_s ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg z) hz1 hNd
    have hgam1 : (1 : ℝ) ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) := by
      have hlow := gamma_one_add_ge_exp_neg_one_b (show 0 ≤ (N : ℝ) / (k : ℝ) by positivity)
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    have hAN : (1 : ℝ) ≤ (max A 1) ^ N := one_le_pow₀ hA1
    calc ‖z‖ ^ d_s * ‖z ^ (-N₀) * g z‖
        ≤ ‖z‖ ^ N * C := mul_le_mul hpow h0 (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)
      _ = C * 1 * 1 * ‖z‖ ^ N := by ring
      _ ≤ C * (max A 1) ^ N * (Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ))) * ‖z‖ ^ N := by
          gcongr
      _ = C * Real.exp 1 * (max A 1) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring
  · let m : ℕ := N - d_s
    have hNm : N = d_s + m := by dsimp [m]; omega
    have hbm := hB z hz0 hz_r0 hza m
    have hsum_eq : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n =
        z ^ d_s * ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j := by
      rw [hNm, Finset.sum_range_add, Finset.mul_sum]
      have hleft : ∑ j ∈ Finset.range d_s, S.coeff (N₁ + (j : ℤ)) * z ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hS0 _ (by have := Finset.mem_range.mp hj; omega), zero_mul]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show N₁ + ((d_s + j : ℕ) : ℤ) = N₀ + (j : ℤ) by push_cast; omega, pow_add]; ring
    have hfac : z ^ (-N₁) * g z - ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n =
        z ^ d_s * (z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j) := by
      rw [hsum_eq, mul_sub, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 3; omega
    rw [hfac, norm_mul, norm_pow]
    have hAm : A ^ m ≤ (max A 1) ^ N :=
      (pow_le_pow_left₀ hA.le hAA m).trans (pow_le_pow_right₀ hA1 (by omega))
    have hgm : Real.Gamma (1 + (m : ℝ) / (k : ℝ)) ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) :=
      gamma_one_add_le_exp_mul_b (by positivity) (by gcongr; exact_mod_cast (by omega : m ≤ N))
    calc ‖z‖ ^ d_s * ‖z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j‖
        ≤ ‖z‖ ^ d_s * (C * A ^ m * Real.Gamma (1 + (m : ℝ) / (k : ℝ)) * ‖z‖ ^ m) :=
          mul_le_mul_of_nonneg_left hbm (pow_nonneg (norm_nonneg z) _)
      _ = C * A ^ m * Real.Gamma (1 + (m : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by rw [hNm, pow_add]; ring
      _ ≤ C * (max A 1) ^ N * (Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ))) * ‖z‖ ^ N := by gcongr
      _ = C * Real.exp 1 * (max A 1) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring

/-- Constant germ `c` has `HasSectorGevreyAsymp k M` with `HahnSeries.C c`. -/
theorem hasSectorGevreyAsymp_const_b {k M : ℕ} (hk : 0 < k) (c : ℂ) :
    HasSectorGevreyAsymp k M (↑(fun _ : ℝ => c) : GermOneMinus) (HahnSeries.C c) := by
  refine ⟨1, Real.pi / (2 * (k : ℝ)) + 1, ‖c‖ + 1, 1, 0, fun _ => c, zero_lt_one, by linarith,
    by positivity, zero_lt_one, fun m hm => by simp [HahnSeries.C_apply, ne_of_lt hm],
    fun _ _ _ _ => differentiableAt_const c, rfl, fun z _ _ _ N => ?_⟩
  cases N with
  | zero =>
    simp only [neg_zero, zpow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero,
      pow_zero, mul_one, Nat.cast_zero, zero_div, add_zero, Real.Gamma_one]
    linarith
  | succ N =>
    have hsum : ∑ n ∈ Finset.range (N + 1), (HahnSeries.C c).coeff (0 + (n : ℤ)) * z ^ n = c := by
      rw [Finset.sum_eq_single 0]
      · simp [HahnSeries.C_apply]
      · intro b _ hb0; simp [HahnSeries.C_apply, hb0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    rw [neg_zero, zpow_zero, one_mul, hsum, sub_self, norm_zero]
    positivity

/-- Laurent monomial `c * w^m` (`w = (-log t)^(1/M)`) has `HasSectorGevreyAsymp k M` with `single m c`. -/
theorem hasSectorGevreyAsymp_single_b {k M : ℕ} (hk : 0 < k) (m : ℤ) (c : ℂ) :
    HasSectorGevreyAsymp k M
      (↑(fun t : ℝ => c * ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ m) : GermOneMinus)
      (HahnSeries.single m c) := by
  refine ⟨1, Real.pi / (2 * (k : ℝ)) + 1, ‖c‖ + 1, 1, m, fun z => c * z ^ m, zero_lt_one, by linarith,
    by positivity, zero_lt_one, fun n hn => by rw [HahnSeries.coeff_single_of_ne (ne_of_lt hn)],
    fun z hz0 _ _ => (differentiableAt_zpow.mpr (Or.inl (norm_pos_iff.mp hz0))).const_mul c, rfl,
    fun z hz0 _ _ N => ?_⟩
  have hzm : z ^ (-m) * (c * z ^ m) = c := by
    rw [mul_left_comm, ← zpow_add₀ (norm_pos_iff.mp hz0), neg_add_cancel, zpow_zero, mul_one]
  rw [hzm]
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, Nat.cast_zero,
      zero_div, add_zero, Real.Gamma_one]; linarith
  | succ N =>
    have hsum : ∑ n ∈ Finset.range (N + 1), (HahnSeries.single m c).coeff (m + (n : ℤ)) * z ^ n = c := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb0
        rw [HahnSeries.coeff_single_of_ne (by omega : m + (b : ℤ) ≠ m), zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    rw [hsum, sub_self, norm_zero]; positivity

/-- Negation closure of `HasSectorGevreyAsymp`. -/
theorem hasSectorGevreyAsymp_neg_b {k M : ℕ} {f : GermOneMinus} {S : HahnSeries ℤ ℂ}
    (hf : HasSectorGevreyAsymp k M f S) : HasSectorGevreyAsymp k M (-f) (-S) := by
  rcases hf with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hS0, hdiff, hf_eq, hB⟩
  refine ⟨r₀, δ, C, A, N₀, fun z => -g z, hr₀, hδ, hC, hA, fun m hm => by simp [hS0 m hm],
    fun z hz0 hzr hza => (hdiff z hz0 hzr hza).neg, by rw [hf_eq]; rfl, fun z hz0 hzr hza N => ?_⟩
  have heq : z ^ (-N₀) * (-g z) - ∑ n ∈ Finset.range N, (-S).coeff (N₀ + (n : ℤ)) * z ^ n =
      -(z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n) := by
    simp [Finset.sum_neg_distrib]; ring
  rw [heq, norm_neg]
  exact hB z hz0 hzr hza N

/-- Addition closure of `HasSectorGevreyAsymp`. -/
theorem hasSectorGevreyAsymp_add_b {k M : ℕ} (hk : 0 < k) {f₁ f₂ : GermOneMinus}
    {S₁ S₂ : HahnSeries ℤ ℂ} (h₁ : HasSectorGevreyAsymp k M f₁ S₁)
    (h₂ : HasSectorGevreyAsymp k M f₂ S₂) : HasSectorGevreyAsymp k M (f₁ + f₂) (S₁ + S₂) := by
  rcases h₁ with ⟨r₁, δ₁, C₁, A₁, N₁, g₁, hr₁, hδ₁, hC₁, hA₁, hS1, hd1, hf1, hB1⟩
  rcases h₂ with ⟨r₂, δ₂, C₂, A₂, N₂, g₂, hr₂, hδ₂, hC₂, hA₂, hS2, hd2, hf2, hB2⟩
  let N₀ := min N₁ N₂
  obtain ⟨r₁', C₁', A₁', hr₁', hr₁'_le, hC₁', hA₁', hS1', hB1'⟩ :=
    gevrey_shift_down_witness hk hr₁ hδ₁ hC₁ hA₁ (min_le_left N₁ N₂) hS1 hd1 hf1 hB1
  obtain ⟨r₂', C₂', A₂', hr₂', hr₂'_le, hC₂', hA₂', hS2', hB2'⟩ :=
    gevrey_shift_down_witness hk hr₂ hδ₂ hC₂ hA₂ (min_le_right N₁ N₂) hS2 hd2 hf2 hB2
  refine ⟨min r₁' r₂', min δ₁ δ₂, C₁' + C₂', max A₁' A₂', N₀, fun z => g₁ z + g₂ z,
    lt_min hr₁' hr₂', lt_min hδ₁ hδ₂, add_pos hC₁' hC₂', lt_of_lt_of_le hA₁' (le_max_left _ _),
    fun m hm => by rw [HahnSeries.coeff_add, hS1' m hm, hS2' m hm, add_zero],
    fun z hz0 hzr hza => (hd1 z hz0 (lt_of_lt_of_le (lt_of_lt_of_le hzr (min_le_left _ _)) hr₁'_le)
      (lt_of_lt_of_le hza (min_le_left _ _))).add
      (hd2 z hz0 (lt_of_lt_of_le (lt_of_lt_of_le hzr (min_le_right _ _)) hr₂'_le)
        (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf1, hf2]; rfl, fun z hz0 hzr hza N => ?_⟩
  have h1 := hB1' z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _)) N
  have h2 := hB2' z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _)) N
  have hrew : z ^ (-N₀) * (g₁ z + g₂ z) - ∑ n ∈ Finset.range N, (S₁ + S₂).coeff (N₀ + (n : ℤ)) * z ^ n =
      (z ^ (-N₀) * g₁ z - ∑ n ∈ Finset.range N, S₁.coeff (N₀ + (n : ℤ)) * z ^ n) +
      (z ^ (-N₀) * g₂ z - ∑ n ∈ Finset.range N, S₂.coeff (N₀ + (n : ℤ)) * z ^ n) := by
    simp only [HahnSeries.coeff_add, add_mul, Finset.sum_add_distrib]; ring
  rw [hrew]
  have hA1 : A₁' ^ N ≤ (max A₁' A₂') ^ N := pow_le_pow_left₀ hA₁'.le (le_max_left _ _) N
  have hA2 : A₂' ^ N ≤ (max A₁' A₂') ^ N := pow_le_pow_left₀ hA₂'.le (le_max_right _ _) N
  have hgnn : 0 ≤ Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
    mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (norm_nonneg z) _)
  calc ‖(z ^ (-N₀) * g₁ z - _) + (z ^ (-N₀) * g₂ z - _)‖
      ≤ ‖z ^ (-N₀) * g₁ z - _‖ + ‖z ^ (-N₀) * g₂ z - _‖ := norm_add_le _ _
    _ ≤ C₁' * A₁' ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N +
        C₂' * A₂' ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := add_le_add h1 h2
    _ ≤ C₁' * (max A₁' A₂') ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N +
        C₂' * (max A₁' A₂') ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by gcongr
    _ = (C₁' + C₂') * (max A₁' A₂') ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring

/-- Coefficient Gevrey bound extracted from `HasSectorGevreyAsymp`. -/
theorem hasSectorGevreyAsymp_coeff_bound_b {k : ℕ} (hk : 0 < k)
    {S : HahnSeries ℤ ℂ} {r₀ δ C A : ℝ} {N₀ : ℤ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hδ : Real.pi / (2 * (k : ℝ)) < δ) (hC : 0 < C) (hA : 0 < A)
    (hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) (n : ℕ) :
    ‖S.coeff (N₀ + (n : ℤ))‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlim : ∀ ε : ℝ, 0 < ε → ‖S.coeff (N₀ + (n : ℤ))‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) + ε := by
    intro ε hε
    let B1 : ℝ := C * A ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ))
    have hB1_pos : 0 < B1 := mul_pos (mul_pos hC (pow_pos hA _)) (Real.Gamma_pos_of_pos (by positivity))
    let t : ℝ := min (r₀ / 2) (ε / (2 * B1))
    have ht_pos : 0 < t := lt_min (half_pos hr₀) (by positivity)
    have ht_lt : t < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    have hz_norm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hz_arg : |Complex.arg (t : ℂ)| < δ := by
      rw [Complex.arg_ofReal_of_nonneg ht_pos.le, abs_zero]
      exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ
    have h1 := hB (t : ℂ) (by rwa [hz_norm]) (by rwa [hz_norm]) hz_arg n
    have h2 := hB (t : ℂ) (by rwa [hz_norm]) (by rwa [hz_norm]) hz_arg (n + 1)
    have hdiff : S.coeff (N₀ + (n : ℤ)) * (t : ℂ) ^ n =
        ((t : ℂ) ^ (-N₀) * g (t : ℂ) - ∑ j ∈ Finset.range n, S.coeff (N₀ + (j : ℤ)) * (t : ℂ) ^ j) -
        ((t : ℂ) ^ (-N₀) * g (t : ℂ) - ∑ j ∈ Finset.range (n + 1), S.coeff (N₀ + (j : ℤ)) * (t : ℂ) ^ j) := by
      rw [Finset.sum_range_succ]; ring
    have hnorm_t : ‖S.coeff (N₀ + (n : ℤ))‖ * t ^ n ≤
        C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) * t ^ n + B1 * t ^ (n + 1) := by
      rw [← hz_norm, ← norm_pow, ← norm_mul, hdiff]
      refine (norm_sub_le _ _).trans ?_
      simpa [hz_norm, B1] using add_le_add h1 h2
    have hdiv := le_of_mul_le_mul_right (a := t ^ n) (by
      calc ‖S.coeff (N₀ + (n : ℤ))‖ * t ^ n
          ≤ (C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) + B1 * t) * t ^ n := by
            rw [pow_succ'] at hnorm_t; linarith [hnorm_t]
        _ ≤ (C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) + ε) * t ^ n := by
            gcongr
            calc B1 * t ≤ B1 * (ε / (2 * B1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB1_pos.le
              _ = ε / 2 := by field_simp [hB1_pos.ne']
              _ ≤ ε := by linarith) (pow_pos ht_pos n)
    exact hdiv
  exact le_of_forall_pos_le_add hlim

/-- Multiplication closure of `HasSectorGevreyAsymp`. -/
theorem hasSectorGevreyAsymp_mul_b {k M : ℕ} (hk : 0 < k) {f₁ f₂ : GermOneMinus}
    {S₁ S₂ : HahnSeries ℤ ℂ} (h₁ : HasSectorGevreyAsymp k M f₁ S₁)
    (h₂ : HasSectorGevreyAsymp k M f₂ S₂) : HasSectorGevreyAsymp k M (f₁ * f₂) (S₁ * S₂) := by
  rcases h₁ with ⟨r₁, δ₁, C₁, A₁, N₁, g₁, hr₁, hδ₁, hC₁, hA₁, hS1, hd1, hf1, hB1⟩
  rcases h₂ with ⟨r₂, δ₂, C₂, A₂, N₂, g₂, hr₂, hδ₂, hC₂, hA₂, hS2, hd2, hf2, hB2⟩
  let r₀ := min r₁ r₂
  let δ := min δ₁ δ₂
  let A₀ := max A₁ A₂
  let C₀ := 2 * C₁ * C₂
  let A := 2 * A₀
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le hA₁ (le_max_left _ _)
  have hS_mul0 : ∀ m : ℤ, m < N₁ + N₂ → (S₁ * S₂).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hp := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < N₁
    · rw [hS1 ij.1 h1, zero_mul]
    · rw [hS2 ij.2 (by omega), mul_zero]
  have hcoeff_mul : ∀ n : ℕ, (S₁ * S₂).coeff (N₁ + N₂ + (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), S₁.coeff (N₁ + (j : ℤ)) * S₂.coeff (N₂ + ((n - j : ℕ) : ℤ)) := fun n => by
    rw [HahnSeries.coeff_mul]
    let φ : ℕ → ℤ × ℤ := fun j => (N₁ + (j : ℤ), N₂ + ((n - j : ℕ) : ℤ))
    have hsub : Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)) ⊆
        (Finset.range (n + 1)).image φ := fun ij hij => by
      have hp := Finset.mem_antidiagonal.mp hij
      have hge1 : N₁ ≤ ij.1 := by by_contra hlt; exact hp.1 (hS1 ij.1 (lt_of_not_ge hlt))
      have hge2 : N₂ ≤ ij.2 := by by_contra hlt; exact hp.2.1 (hS2 ij.2 (lt_of_not_ge hlt))
      let j : ℕ := Int.toNat (ij.1 - N₁)
      have hj_eq : (j : ℤ) = ij.1 - N₁ := Int.toNat_of_nonneg (by omega)
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), Prod.ext (by dsimp [φ]; omega) (by dsimp [φ]; omega)⟩
    have hsum_img : ∑ ij ∈ (Finset.range (n + 1)).image φ, S₁.coeff ij.1 * S₂.coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)),
          S₁.coeff ij.1 * S₂.coeff ij.2 := by
      refine (Finset.sum_subset hsub fun ij hij hnot => ?_).symm
      rcases Finset.mem_image.mp hij with ⟨j, hj, rfl⟩
      by_contra hne
      have hmem : φ j ∈ Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)) :=
        Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by
          dsimp [φ]; have := Finset.mem_range.mp hj; omega⟩
      exact hnot hmem
    rw [← hsum_img, Finset.sum_image fun a _ b _ hab => by
      have := (Prod.mk.inj hab).1; omega]
  refine ⟨r₀, δ, C₀, A, N₁ + N₂, fun z => g₁ z * g₂ z, lt_min hr₁ hr₂, lt_min hδ₁ hδ₂,
    by positivity, by positivity, hS_mul0,
    fun z hz0 hzr hza => (hd1 z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))).mul
      (hd2 z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf1, hf2]; rfl, fun z hz0 hzr hza N => ?_⟩
  have hzr1 : ‖z‖ < r₁ := lt_of_lt_of_le hzr (min_le_left _ _)
  have hzr2 : ‖z‖ < r₂ := lt_of_lt_of_le hzr (min_le_right _ _)
  have hza1 : |Complex.arg z| < δ₁ := lt_of_lt_of_le hza (min_le_left _ _)
  have hza2 : |Complex.arg z| < δ₂ := lt_of_lt_of_le hza (min_le_right _ _)
  set u₁ : ℂ := z ^ (-N₁) * g₁ z
  set u₂ : ℂ := z ^ (-N₂) * g₂ z
  have hprod_z : z ^ (-(N₁ + N₂)) * (g₁ z * g₂ z) = u₁ * u₂ := by
    dsimp [u₁, u₂]; rw [neg_add, zpow_add₀ (norm_pos_iff.mp hz0)]; ring
  -- Algebraic Cauchy-truncation identity:
  -- u₁ u₂ - ∑_{n<N} (∑_{j≤n} a_j b_{n-j}) z^n = (u₁ - ∑_{j<N} a_j z^j) u₂ + ∑_{j<N} a_j z^j (u₂ - ∑_{m<N-j} b_m z^m)
  have halg : u₁ * u₂ - ∑ n ∈ Finset.range N, (S₁ * S₂).coeff (N₁ + N₂ + (n : ℤ)) * z ^ n =
      (u₁ - ∑ j ∈ Finset.range N, S₁.coeff (N₁ + (j : ℤ)) * z ^ j) * u₂ +
      ∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
        (u₂ - ∑ m ∈ Finset.range (N - j), S₂.coeff (N₂ + (m : ℤ)) * z ^ m) := by
    have hdouble : ∑ n ∈ Finset.range N, (S₁ * S₂).coeff (N₁ + N₂ + (n : ℤ)) * z ^ n =
        ∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
          ∑ m ∈ Finset.range (N - j), S₂.coeff (N₂ + (m : ℤ)) * z ^ m := by
      simp_rw [hcoeff_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 - p.2⟩ : (j : ℕ) × ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
          have := congrArg Sigma.snd h; simpa using this
        exact Sigma.ext (by omega) (heq_of_eq h1)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_range.mpr (by dsimp only; omega)⟩, Sigma.ext rfl (heq_of_eq (by simp))⟩
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hz : z ^ p.1 = z ^ p.2 * z ^ (p.1 - p.2) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hz]; ring
    rw [hdouble, sub_mul, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hprod_z, halg]
  have hu2_bd : ‖u₂‖ ≤ C₂ := by
    have h0 := hB2 z hz0 hzr2 hza2 0
    simpa [u₂, Real.Gamma_one] using h0
  have hterm1 : ‖(u₁ - ∑ j ∈ Finset.range N, S₁.coeff (N₁ + (j : ℤ)) * z ^ j) * u₂‖ ≤
      C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by
    rw [norm_mul]
    have h1 := hB1 z hz0 hzr1 hza1 N
    calc ‖u₁ - _‖ * ‖u₂‖
        ≤ (C₁ * A₁ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) * C₂ :=
          mul_le_mul h1 hu2_bd (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) * C₂ := by
          gcongr; exact le_max_left _ _
      _ = C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring
  have hterm2 : ‖∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
      (u₂ - ∑ m ∈ Finset.range (N - j), S₂.coeff (N₂ + (m : ℤ)) * z ^ m)‖ ≤
      (N : ℝ) * (C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range N, ‖(S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
            (u₂ - ∑ m ∈ Finset.range (N - j), S₂.coeff (N₂ + (m : ℤ)) * z ^ m)‖
        ≤ ∑ _j ∈ Finset.range N, C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < N := Finset.mem_range.mp hj
          have hc1 := hasSectorGevreyAsymp_coeff_bound_b hk hr₁ hδ₁ hC₁ hA₁ hB1 j
          have hb2 := hB2 z hz0 hzr2 hza2 (N - j)
          have hgam := gamma_one_add_mul_le_b (show 0 ≤ (j : ℝ) / (k : ℝ) by positivity)
            (show 0 ≤ ((N - j : ℕ) : ℝ) / (k : ℝ) by positivity)
          have hadd_arg : 1 + (j : ℝ) / (k : ℝ) + ((N - j : ℕ) : ℝ) / (k : ℝ) = 1 + (N : ℝ) / (k : ℝ) := by
            rw [Nat.cast_sub hj_lt.le]; field_simp [(by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]; ring
          rw [hadd_arg] at hgam
          rw [norm_mul, norm_mul, norm_pow]
          calc ‖S₁.coeff (N₁ + (j : ℤ))‖ * ‖z‖ ^ j *
                  ‖u₂ - ∑ m ∈ Finset.range (N - j), S₂.coeff (N₂ + (m : ℤ)) * z ^ m‖
              ≤ (C₁ * A₁ ^ j * Real.Gamma (1 + (j : ℝ) / (k : ℝ))) * ‖z‖ ^ j *
                  (C₂ * A₂ ^ (N - j) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ)) * ‖z‖ ^ (N - j)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hc1 (pow_nonneg (norm_nonneg z) j)) hb2
                  (norm_nonneg _) (by positivity)
            _ ≤ (C₁ * A₀ ^ j * Real.Gamma (1 + (j : ℝ) / (k : ℝ))) * ‖z‖ ^ j *
                  (C₂ * A₀ ^ (N - j) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ)) * ‖z‖ ^ (N - j)) := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = C₁ * C₂ * (A₀ ^ j * A₀ ^ (N - j)) *
                  (Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ))) *
                  (‖z‖ ^ j * ‖z‖ ^ (N - j)) := by ring
            _ = C₁ * C₂ * A₀ ^ N *
                  (Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ))) *
                  ‖z‖ ^ N := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hj_lt.le]
            _ ≤ C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by gcongr
      _ = (N : ℝ) * (C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have h1N : (1 + (N : ℝ)) ≤ 2 * (2 : ℝ) ^ N := by
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    have : (N : ℝ) + 1 ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this
    linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
  calc ‖(u₁ - _) * u₂ + ∑ j ∈ Finset.range N, _‖
      ≤ ‖(u₁ - _) * u₂‖ + ‖∑ j ∈ Finset.range N, _‖ := norm_add_le _ _
    _ ≤ (1 + (N : ℝ)) * (C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
        linarith [hterm1, hterm2]
    _ ≤ (2 * (2 : ℝ) ^ N) * (C₁ * C₂ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
        gcongr
    _ = C₀ * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by
        dsimp [C₀, A]; rw [mul_pow]; ring

/-- Order-preserving multiplication embedding `n ↦ q * n` on `ℤ` (`q > 0`). -/
private def mulOrderEmb {q : ℕ} (hq : 0 < q) : ℤ ↪o ℤ where
  toFun n := (q : ℤ) * n
  inj' _ _ h := mul_left_cancel₀ (by exact_mod_cast hq.ne') h
  map_rel_iff' := by
    intro a b
    exact mul_le_mul_iff_right₀ (by exact_mod_cast hq : (0 : ℤ) < (q : ℤ))

/-- Pullback of `HasSectorGevreyAsymp k₀ M₀` to `HasSectorGevreyAsymp (q * k₀) (q * M₀)` (`q ≥ 1`). -/
theorem hasSectorGevreyAsymp_pullback_pow {k₀ M₀ q : ℕ} (hk₀ : 0 < k₀) (hM₀ : 0 < M₀) (hq : 0 < q)
    {f : GermOneMinus} {S : HahnSeries ℤ ℂ} (h : HasSectorGevreyAsymp k₀ M₀ f S) :
    HasSectorGevreyAsymp (q * k₀) (q * M₀) f (HahnSeries.embDomain (mulOrderEmb hq) S) := by
  let k_emb : ℤ ↪o ℤ := mulOrderEmb hq
  change HasSectorGevreyAsymp (q * k₀) (q * M₀) f (HahnSeries.embDomain k_emb S)
  rcases h with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hS0, hdiff, hf_eq, hB⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀
  let r₁ : ℝ := min (r₀ ^ ((1 : ℝ) / (q : ℝ))) 1
  have hr₁ : 0 < r₁ := lt_min (Real.rpow_pos_of_pos hr₀ _) zero_lt_one
  let δ₁ : ℝ := min (δ / (q : ℝ)) (Real.pi / (q : ℝ))
  have hδ_lt_pi : Real.pi / (2 * ((q * k₀ : ℕ) : ℝ)) < δ₁ := by
    refine lt_min ?_ ?_
    · push_cast
      have := (div_lt_div_iff_of_pos_right hq_pos).mpr hδ
      convert this using 1; field_simp [hq_pos.ne', hk₀_pos.ne']
    · push_cast
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
      have hlt : (q : ℝ) < 2 * ((q : ℝ) * (k₀ : ℝ)) := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) hq_pos]
      nlinarith [Real.pi_pos]
  let A₁ : ℝ := max A 1 * Real.exp 1
  let C₁ : ℝ := C * max A 1 * Real.exp 2
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  refine ⟨r₁, δ₁, C₁, A₁, (q : ℤ) * N₀, fun z => g (z ^ q), hr₁, hδ_lt_pi, hC₁, hA₁, ?_, ?_, ?_, ?_⟩
  · intro m hm
    by_cases hmem : m ∈ Set.range k_emb
    · rcases hmem with ⟨n, rfl⟩
      rw [HahnSeries.embDomain_coeff]
      have hm' : (q : ℤ) * n < (q : ℤ) * N₀ := hm
      exact hS0 n (by nlinarith [show (0 : ℤ) < q by exact_mod_cast hq])
    · exact HahnSeries.embDomain_of_notMem_range hmem
  · intro z hz0 hzr hza
    have hz_pow0 : 0 < ‖z ^ q‖ := by rw [norm_pow]; exact pow_pos hz0 q
    have hz_powr : ‖z ^ q‖ < r₀ := by
      rw [norm_pow]
      have hlt : ‖z‖ < r₀ ^ ((1 : ℝ) / (q : ℝ)) := lt_of_lt_of_le hzr (min_le_left _ _)
      calc ‖z‖ ^ q < (r₀ ^ ((1 : ℝ) / (q : ℝ))) ^ q := pow_lt_pow_left₀ hlt (norm_nonneg z) hq.ne'
        _ = r₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hz_powa : |Complex.arg (z ^ q)| < δ := by
      have hqarg : |((q : ℝ) * Complex.arg z)| < Real.pi := by
        rw [abs_mul, abs_of_pos hq_pos]
        have := lt_of_lt_of_le hza (min_le_right _ _)
        rwa [lt_div_iff₀' hq_pos] at this
      have harg_pow : Complex.arg (z ^ q) = (q : ℝ) * Complex.arg z := by
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
        rw [show z ^ q = Complex.exp ((q : ℂ) * Complex.log z) by
          rw [Complex.exp_nat_mul, Complex.exp_log hz_ne]]
        have him : ((q : ℂ) * Complex.log z).im = (q : ℝ) * Complex.arg z := by
          simp [Complex.mul_im, Complex.log_im]
        rw [← him]
        exact arg_exp_eq_im (by rw [him]; exact (abs_lt.mp hqarg).1) (by rw [him]; exact le_of_lt (abs_lt.mp hqarg).2)
      rw [harg_pow, abs_mul, abs_of_pos hq_pos]
      have := lt_of_lt_of_le hza (min_le_left _ _)
      rwa [lt_div_iff₀' hq_pos] at this
    exact (hdiff (z ^ q) hz_pow0 hz_powr hz_powa).comp z (differentiableAt_pow q)
  · rw [hf_eq]
    refine Filter.Germ.coe_eq.mpr (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
    have hs_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    dsimp only
    congr 1
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
    congr 2; push_cast; field_simp [hq_pos.ne', (by exact_mod_cast hM₀.ne' : (M₀ : ℝ) ≠ 0)]
  · intro z hz0 hzr hza N
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzr (min_le_right _ _))
    have hz_pow0 : 0 < ‖z ^ q‖ := by rw [norm_pow]; exact pow_pos hz0 q
    have hz_powr : ‖z ^ q‖ < r₀ := by
      rw [norm_pow]
      have hlt : ‖z‖ < r₀ ^ ((1 : ℝ) / (q : ℝ)) := lt_of_lt_of_le hzr (min_le_left _ _)
      calc ‖z‖ ^ q < (r₀ ^ ((1 : ℝ) / (q : ℝ))) ^ q := pow_lt_pow_left₀ hlt (norm_nonneg z) hq.ne'
        _ = r₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hz_powa : |Complex.arg (z ^ q)| < δ := by
      have hqarg : |((q : ℝ) * Complex.arg z)| < Real.pi := by
        rw [abs_mul, abs_of_pos hq_pos]
        have := lt_of_lt_of_le hza (min_le_right _ _)
        rwa [lt_div_iff₀' hq_pos] at this
      have harg_pow : Complex.arg (z ^ q) = (q : ℝ) * Complex.arg z := by
        rw [show z ^ q = Complex.exp ((q : ℂ) * Complex.log z) by
          rw [Complex.exp_nat_mul, Complex.exp_log hz_ne]]
        have him : ((q : ℂ) * Complex.log z).im = (q : ℝ) * Complex.arg z := by
          simp [Complex.mul_im, Complex.log_im]
        rw [← him]
        exact arg_exp_eq_im (by rw [him]; exact (abs_lt.mp hqarg).1) (by rw [him]; exact le_of_lt (abs_lt.mp hqarg).2)
      rw [harg_pow, abs_mul, abs_of_pos hq_pos]
      have := lt_of_lt_of_le hza (min_le_left _ _)
      rwa [lt_div_iff₀' hq_pos] at this
    let N' : ℕ := (N + q - 1) / q
    have hN'_ge : N ≤ q * N' := by
      dsimp [N']; have hdiv := Nat.div_add_mod (N + q - 1) q
      have hmod := Nat.mod_lt (N + q - 1) hq; omega
    have hN'_le_real : (N' : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 := by
      have h1 : q * N' ≤ N + q - 1 := Nat.mul_div_le (N + q - 1) q
      have h2 : (q : ℝ) * (N' : ℝ) ≤ (N : ℝ) + (q : ℝ) := by
        have : q * N' ≤ N + q := by omega
        exact_mod_cast this
      rw [le_iff_lt_or_eq] at h2
      have h3 : (N' : ℝ) ≤ ((N : ℝ) + (q : ℝ)) / (q : ℝ) := (le_div_iff₀' hq_pos).mpr (by rcases h2 with h | h <;> linarith)
      simpa [add_div, div_self hq_pos.ne'] using h3
    have hsum_eq : ∑ n ∈ Finset.range N, (HahnSeries.embDomain k_emb S).coeff ((q : ℤ) * N₀ + (n : ℤ)) * z ^ n =
        ∑ m ∈ Finset.range N', S.coeff (N₀ + (m : ℤ)) * (z ^ q) ^ m := by
      have hsub : (Finset.range N').image (fun m => q * m) ⊆ Finset.range N ∪
          (Finset.range N').image (fun m => q * m) := Finset.subset_union_right
      have hfilt : ∀ m ∈ Finset.range N', q * m < N := fun m hm => by
        have hm_lt : m < N' := Finset.mem_range.mp hm
        dsimp [N'] at hm_lt
        have h1 : m + 1 ≤ (N + q - 1) / q := hm_lt
        have h2 : q * (m + 1) ≤ N + q - 1 := le_trans (Nat.mul_le_mul_left q h1) (Nat.mul_div_le _ _)
        rw [mul_add, mul_one] at h2
        omega
      have hinj : Set.InjOn (fun m : ℕ => q * m) (Finset.range N') :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
      rw [← Finset.sum_subset (show (Finset.range N').image (fun m => q * m) ⊆ Finset.range N from by
        intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩; exact Finset.mem_range.mpr (hfilt m hm))]
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hidx : (q : ℤ) * N₀ + ((q * m : ℕ) : ℤ) = k_emb (N₀ + (m : ℤ)) := by
          change (q : ℤ) * N₀ + ((q * m : ℕ) : ℤ) = (q : ℤ) * (N₀ + (m : ℤ))
          push_cast; ring
        rw [hidx, HahnSeries.embDomain_coeff, pow_mul]
      · intro n hn hnot
        have hnr : (q : ℤ) * N₀ + (n : ℤ) ∉ Set.range k_emb := by
          rintro ⟨r, hr⟩
          have hr' : (q : ℤ) * r = (q : ℤ) * N₀ + (n : ℤ) := hr
          have hr_ge : N₀ ≤ r := by nlinarith [show (0 : ℤ) < q by exact_mod_cast hq]
          let m : ℕ := Int.toNat (r - N₀)
          have hm_eq : (m : ℤ) = r - N₀ := Int.toNat_of_nonneg (by omega)
          have hqm : q * m = n := by
            have : (q : ℤ) * (m : ℤ) = (n : ℤ) := by nlinarith
            exact_mod_cast this
          have hm_lt : m < N' := by
            have hn_lt : n < N := Finset.mem_range.mp hn
            have : q * m < q * N' := lt_of_lt_of_le (hqm.symm ▸ hn_lt) hN'_ge
            exact lt_of_mul_lt_mul_left this (Nat.zero_le q)
          exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, hqm⟩)
        rw [HahnSeries.embDomain_of_notMem_range hnr, zero_mul]
    rw [hsum_eq, show z ^ (-((q : ℤ) * N₀)) = (z ^ q) ^ (-N₀) by
      rw [← zpow_natCast z q, ← zpow_mul]; congr 1; ring]
    have hstep := hB (z ^ q) hz_pow0 hz_powr hz_powa N'
    rw [norm_pow, ← pow_mul] at hstep
    have hpow_z : ‖z‖ ^ (q * N') ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg z) hz1 hN'_ge
    have hA_le : A ^ N' ≤ (max A 1) * (max A 1) ^ N := by
      have hN'_le_nat : N' ≤ N + 1 := by
        dsimp [N']
        calc (N + q - 1) / q ≤ (N + q) / q := Nat.div_le_div_right (by omega)
          _ = N / q + 1 := Nat.add_div_right N hq
          _ ≤ N + 1 := Nat.add_le_add_right (Nat.div_le_self N q) 1
      calc A ^ N' ≤ (max A 1) ^ N' := pow_le_pow_left₀ hA.le (le_max_left _ _) N'
        _ ≤ (max A 1) ^ (N + 1) := pow_le_pow_right₀ (le_max_right _ _) hN'_le_nat
        _ = (max A 1) * (max A 1) ^ N := by rw [pow_succ']
    have hgam_le : Real.Gamma (1 + (N' : ℝ) / (k₀ : ℝ)) ≤
        Real.exp 2 * (Real.exp 1) ^ N *
          Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ)) := by
      have harg_le : (N' : ℝ) / (k₀ : ℝ) ≤ (N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1 := by
        have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
        have h1 : (N' : ℝ) / (k₀ : ℝ) ≤ ((N : ℝ) / (q : ℝ) + 1) / (k₀ : ℝ) :=
          div_le_div_of_nonneg_right hN'_le_real hk₀_pos.le
        have h2 : ((N : ℝ) / (q : ℝ) + 1) / (k₀ : ℝ) = (N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1 / (k₀ : ℝ) := by
          push_cast; field_simp [hq_pos.ne', hk₀_pos.ne']
        have h3 : 1 / (k₀ : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 hk₀_pos.le
        linarith
      have hstep1 := gamma_one_add_le_exp_mul_b (show 0 ≤ (N' : ℝ) / (k₀ : ℝ) by positivity) harg_le
      have hstep2 := gamma_one_add_nat_shift_le (x := (N : ℝ) / ((q * k₀ : ℕ) : ℝ)) (by positivity) 1
      have hcast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      rw [hcast1] at hstep2
      have hmerge : Real.exp 1 * Real.exp (1 * ((N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1)) ≤
          Real.exp 2 * (Real.exp 1) ^ N := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiv_le : (N : ℝ) / ((q * k₀ : ℕ) : ℝ) ≤ (N : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ ((q * k₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hq hk₀)
          nlinarith
        linarith
      calc Real.Gamma (1 + (N' : ℝ) / (k₀ : ℝ))
          ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1) := by
            simpa [add_assoc] using hstep1
        _ ≤ Real.exp 1 * (Real.exp (1 * ((N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1)) *
              Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos 1).le
        _ = (Real.exp 1 * Real.exp (1 * ((N : ℝ) / ((q * k₀ : ℕ) : ℝ) + 1))) *
              Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ)) := by ring
        _ ≤ (Real.exp 2 * (Real.exp 1) ^ N) *
              Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hmerge (Real.Gamma_pos_of_pos (by positivity)).le
    calc ‖(z ^ q) ^ (-N₀) * g (z ^ q) - ∑ m ∈ Finset.range N', S.coeff (N₀ + (m : ℤ)) * (z ^ q) ^ m‖
        ≤ C * A ^ N' * Real.Gamma (1 + (N' : ℝ) / (k₀ : ℝ)) * ‖z‖ ^ (q * N') := hstep
      _ ≤ C * ((max A 1) * (max A 1) ^ N) *
            (Real.exp 2 * (Real.exp 1) ^ N *
              Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ))) * ‖z‖ ^ N := by gcongr
      _ = C₁ * A₁ ^ N * Real.Gamma (1 + (N : ℝ) / ((q * k₀ : ℕ) : ℝ)) * ‖z‖ ^ N := by
          dsimp [C₁, A₁]; rw [mul_pow]; ring

/-- Uniqueness of the Gevrey asymptotic series (`HasSectorGevreyAsymp k M f S₁` and `S₂` imply `S₁ = S₂`). -/
theorem hasSectorGevreyAsymp_unique_series_b {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {f : GermOneMinus} {S₁ S₂ : HahnSeries ℤ ℂ}
    (h₁ : HasSectorGevreyAsymp k M f S₁) (h₂ : HasSectorGevreyAsymp k M f S₂) : S₁ = S₂ := by
  have hdiff : HasSectorGevreyAsymp k M (0 : GermOneMinus) (S₁ - S₂) := by
    simpa [sub_eq_add_neg] using hasSectorGevreyAsymp_add_b hk h₁ (hasSectorGevreyAsymp_neg_b h₂)
  rcases hdiff with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hS0, _, hf0, hB⟩
  have hg0 : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
      g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) = 0 :=
    Filter.Germ.coe_eq.mp hf0.symm
  have hS_zero : ∀ m : ℤ, (S₁ - S₂).coeff m = 0 := fun m => by
    by_cases hm : m < N₀
    · exact hS0 m hm
    · let n : ℕ := Int.toNat (m - N₀)
      have hn_eq : N₀ + (n : ℤ) = m := by have := Int.toNat_of_nonneg (show 0 ≤ m - N₀ by omega); omega
      rw [← hn_eq]
      -- Strong induction on `n` using real `t → 1⁻` where `g(w(t)) = 0`!
      have hind : ∀ j : ℕ, (S₁ - S₂).coeff (N₀ + (j : ℤ)) = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          suffices hnorm : ∀ ε : ℝ, 0 < ε → ‖(S₁ - S₂).coeff (N₀ + (j : ℤ))‖ ≤ ε by
            exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hnorm ε hε) (norm_nonneg _))
          intro ε hε
          let B1 : ℝ := C * A ^ (j + 1) * Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) / (k : ℝ))
          have hB1 : 0 < B1 := mul_pos (mul_pos hC (pow_pos hA _)) (Real.Gamma_pos_of_pos (by positivity))
          let s_bd : ℝ := min r₀ (ε / (B1 + 1))
          have hs_bd : 0 < s_bd := lt_min hr₀ (by positivity)
          have hev_all : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
              g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) = 0 ∧
              0 < (-Real.log t) ^ ((1 : ℝ) / (M : ℝ)) ∧
              (-Real.log t) ^ ((1 : ℝ) / (M : ℝ)) < s_bd :=
            hg0.and ((tendsto_neg_log_rpow_zero hM).eventually (Ioo_mem_nhdsGT hs_bd))
          have : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot := nhdsWithin_one_Iio_neBot_b
          obtain ⟨t, ht0, htu_pos, htu_lt⟩ := hev_all.exists
          set u : ℝ := (-Real.log t) ^ ((1 : ℝ) / (M : ℝ))
          have hu_norm : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg htu_pos.le]
          have hu_arg : |Complex.arg (u : ℂ)| < δ := by
            rw [Complex.arg_ofReal_of_nonneg htu_pos.le, abs_zero]
            exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ
          have hstep := hB (u : ℂ) (by rwa [hu_norm]) (by rw [hu_norm]; exact lt_of_lt_of_le htu_lt (min_le_left _ _)) hu_arg (j + 1)
          have hsum_single : ∑ r ∈ Finset.range (j + 1), (S₁ - S₂).coeff (N₀ + (r : ℤ)) * (u : ℂ) ^ r =
              (S₁ - S₂).coeff (N₀ + (j : ℤ)) * (u : ℂ) ^ j := by
            rw [Finset.sum_range_succ]
            have hprev : ∑ r ∈ Finset.range j, (S₁ - S₂).coeff (N₀ + (r : ℤ)) * (u : ℂ) ^ r = 0 :=
              Finset.sum_eq_zero fun r hr => by rw [ih r (Finset.mem_range.mp hr), zero_mul]
            rw [hprev, zero_add]
          rw [ht0, mul_zero, zero_sub, norm_neg, hsum_single, norm_mul, norm_pow, hu_norm, pow_succ] at hstep
          have hdiv := le_of_mul_le_mul_right (show ‖(S₁ - S₂).coeff (N₀ + (j : ℤ))‖ * u ^ j ≤ (B1 * u) * u ^ j by
            have : B1 * (u ^ j * u) = (B1 * u) * u ^ j := by ring
            rw [← this]; exact hstep) (pow_pos htu_pos j)
          calc ‖(S₁ - S₂).coeff (N₀ + (j : ℤ))‖ ≤ B1 * u := hdiv
            _ ≤ B1 * (ε / (B1 + 1)) := mul_le_mul_of_nonneg_left (le_trans htu_lt.le (min_le_right _ _)) hB1.le
            _ ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by linarith)]
                nlinarith
      exact hind n
  exact sub_eq_zero.mp (by ext m; exact hS_zero m)

/-- Every germ with nonzero Gevrey asymptotic series is a unit in `GermOneMinus`. -/
theorem hasSectorGevreyAsymp_isUnit_of_ne_zero {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {f : GermOneMinus} {S : HahnSeries ℤ ℂ}
    (hf : HasSectorGevreyAsymp k M f S) (hS : S ≠ 0) : IsUnit f := by
  rcases hf with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hS0, _, hf_eq, hB⟩
  have hord_ge : N₀ ≤ S.order := by
    by_contra hlt
    exact HahnSeries.leadingCoeff_ne_zero.mpr hS (by rw [HahnSeries.leadingCoeff_eq]; exact hS0 S.order (lt_of_not_ge hlt))
  let j : ℕ := Int.toNat (S.order - N₀)
  have hj_eq : N₀ + (j : ℤ) = S.order := by have := Int.toNat_of_nonneg (show 0 ≤ S.order - N₀ by omega); omega
  have hlc_ne : S.coeff (N₀ + (j : ℤ)) ≠ 0 := by
    rw [hj_eq, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hS
  have hlc_pos : 0 < ‖S.coeff (N₀ + (j : ℤ))‖ := norm_pos_iff.mpr hlc_ne
  let B1 : ℝ := C * A ^ (j + 1) * Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) / (k : ℝ))
  have hB1 : 0 < B1 := mul_pos (mul_pos hC (pow_pos hA _)) (Real.Gamma_pos_of_pos (by positivity))
  let s_bd : ℝ := min r₀ (‖S.coeff (N₀ + (j : ℤ))‖ / (2 * B1))
  have hs_bd : 0 < s_bd := lt_min hr₀ (by positivity)
  have hne_ev : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Iio 1),
      g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [(tendsto_neg_log_rpow_zero hM).eventually (Ioo_mem_nhdsGT hs_bd)] with t ht
    set u : ℝ := (-Real.log t) ^ ((1 : ℝ) / (M : ℝ))
    have hu_pos : 0 < u := ht.1
    have hu_norm : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    have hu_arg : |Complex.arg (u : ℂ)| < δ := by
      rw [Complex.arg_ofReal_of_nonneg hu_pos.le, abs_zero]
      exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ
    have hstep := hB (u : ℂ) (by rwa [hu_norm]) (by rw [hu_norm]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)) hu_arg (j + 1)
    have hsum_single : ∑ r ∈ Finset.range (j + 1), S.coeff (N₀ + (r : ℤ)) * (u : ℂ) ^ r =
        S.coeff (N₀ + (j : ℤ)) * (u : ℂ) ^ j := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ r ∈ Finset.range j, S.coeff (N₀ + (r : ℤ)) * (u : ℂ) ^ r = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hr_lt : N₀ + (r : ℤ) < S.order := by have := Finset.mem_range.mp hr; omega
          have h0 : S.coeff (N₀ + (r : ℤ)) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hS]; exact WithTop.coe_lt_coe.mpr hr_lt)
          rw [h0, zero_mul]
      rw [hprev, zero_add]
    rw [hsum_single, hu_norm] at hstep
    intro hg0
    rw [hg0, mul_zero, zero_sub, norm_neg, norm_mul, norm_pow, hu_norm, pow_succ] at hstep
    have hdiv := le_of_mul_le_mul_right (show ‖S.coeff (N₀ + (j : ℤ))‖ * u ^ j ≤ (B1 * u) * u ^ j by
      have : B1 * (u ^ j * u) = (B1 * u) * u ^ j := by ring
      rw [← this]; exact hstep) (pow_pos hu_pos j)
    have hlt2 : B1 * u < ‖S.coeff (N₀ + (j : ℤ))‖ / 2 := by
      calc B1 * u < B1 * (‖S.coeff (N₀ + (j : ℤ))‖ / (2 * B1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le ht.2 (min_le_right _ _)) hB1
        _ = ‖S.coeff (N₀ + (j : ℤ))‖ / 2 := by field_simp [hB1.ne']
    linarith
  rw [hf_eq]
  refine isUnit_iff_exists_inv.mpr ⟨(↑(fun t : ℝ => (g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ))⁻¹) : GermOneMinus), ?_⟩
  change (↑(fun t : ℝ => g _ * (g _)⁻¹) : GermOneMinus) = (↑(fun _ : ℝ => (1 : ℂ)) : GermOneMinus)
  exact Filter.Germ.coe_eq.mpr (hne_ev.mono fun _ ht => mul_inv_cancel₀ ht)

/-!
## Section 3: Intrinsic Gevrey Subring `GevreySubring d`, Fraction Field `GevreyField d`, & `RateExpansionSystem d`
-/

/-- Intrinsic ramification order `M₀(d) = lcm(d, 2(d - 1))`. -/
def intrinsicRamif (d : ℕ) : ℕ := Nat.lcm d (2 * (d - 1))

/-- Intrinsic Gevrey level `k₀(d) = M₀(d) / (d - 1)`. -/
def intrinsicLevel (d : ℕ) : ℕ := intrinsicRamif d / (d - 1)

/-- Half-level `K₀(d) = M₀(d) / (2(d - 1))`. -/
def intrinsicHalfLevel (d : ℕ) : ℕ := intrinsicRamif d / (2 * (d - 1))

theorem intrinsicRamif_pos {d : ℕ} (hd : 3 ≤ d) : 0 < intrinsicRamif d :=
  Nat.lcm_pos (by omega) (by omega)

theorem intrinsicLevel_pos {d : ℕ} (hd : 3 ≤ d) : 0 < intrinsicLevel d := by
  unfold intrinsicLevel intrinsicRamif
  have hdvd : d - 1 ∣ Nat.lcm d (2 * (d - 1)) := dvd_trans (dvd_mul_left (d - 1) 2) (Nat.dvd_lcm_right _ _)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) hdvd) (by omega)

theorem intrinsicHalfLevel_pos {d : ℕ} (hd : 3 ≤ d) : 0 < intrinsicHalfLevel d := by
  unfold intrinsicHalfLevel intrinsicRamif
  have hdvd : 2 * (d - 1) ∣ Nat.lcm d (2 * (d - 1)) := Nat.dvd_lcm_right _ _
  exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) hdvd) (by omega)

theorem intrinsicLevel_eq_two_mul_half {d : ℕ} (hd : 3 ≤ d) :
    intrinsicLevel d = 2 * intrinsicHalfLevel d := by
  unfold intrinsicLevel intrinsicHalfLevel intrinsicRamif
  have hdvd : 2 * (d - 1) ∣ Nat.lcm d (2 * (d - 1)) := Nat.dvd_lcm_right _ _
  rcases hdvd with ⟨q, hq⟩
  rw [hq, show 2 * (d - 1) * q = (d - 1) * (2 * q) by ring, Nat.mul_div_cancel_left _ (by omega : 0 < d - 1),
    show (d - 1) * (2 * q) = 2 * (d - 1) * q by ring, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * (d - 1))]

private lemma hasSectorGevreyAsymp_zero_b {k M : ℕ} (hk : 0 < k) :
    HasSectorGevreyAsymp k M (0 : GermOneMinus) (0 : HahnSeries ℤ ℂ) := by
  have h := hasSectorGevreyAsymp_const_b (M := M) hk (0 : ℂ)
  rw [HahnSeries.C_zero] at h
  exact h

private lemma hasSectorGevreyAsymp_one_b {k M : ℕ} (hk : 0 < k) :
    HasSectorGevreyAsymp k M (1 : GermOneMinus) (1 : HahnSeries ℤ ℂ) := by
  have h := hasSectorGevreyAsymp_const_b (M := M) hk (1 : ℂ)
  rw [HahnSeries.C_one] at h
  exact h

/-- Subring of `GermOneMinus` consisting of germs admitting a level-`k₀(d)` Gevrey expansion in `u_d`. -/
def GevreySubring (d : ℕ) (hd : 3 ≤ d) : Subring GermOneMinus where
  carrier := {f : GermOneMinus | ∃ S : HahnSeries ℤ ℂ,
    HasSectorGevreyAsymp (intrinsicLevel d) (intrinsicRamif d) f S}
  zero_mem' := ⟨0, hasSectorGevreyAsymp_zero_b (intrinsicLevel_pos hd)⟩
  one_mem' := ⟨1, hasSectorGevreyAsymp_one_b (intrinsicLevel_pos hd)⟩
  add_mem' := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ => ⟨S₁ + S₂, hasSectorGevreyAsymp_add_b (intrinsicLevel_pos hd) h₁ h₂⟩
  neg_mem' := fun ⟨S, h⟩ => ⟨-S, hasSectorGevreyAsymp_neg_b h⟩
  mul_mem' := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ => ⟨S₁ * S₂, hasSectorGevreyAsymp_mul_b (intrinsicLevel_pos hd) h₁ h₂⟩

/-- Unique asymptotic series homomorphism `GevreySubring d →+* HahnSeries ℤ ℂ`. -/
def gevreySubringAsymp (d : ℕ) (hd : 3 ≤ d) : GevreySubring d hd →+* HahnSeries ℤ ℂ where
  toFun x := Classical.choose x.property
  map_zero' := hasSectorGevreyAsymp_unique_series_b (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
    (Classical.choose_spec (0 : GevreySubring d hd).property)
    (hasSectorGevreyAsymp_zero_b (intrinsicLevel_pos hd))
  map_one' := hasSectorGevreyAsymp_unique_series_b (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
    (Classical.choose_spec (1 : GevreySubring d hd).property)
    (hasSectorGevreyAsymp_one_b (intrinsicLevel_pos hd))
  map_add' x y := hasSectorGevreyAsymp_unique_series_b (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
    (Classical.choose_spec (x + y).property)
    (hasSectorGevreyAsymp_add_b (intrinsicLevel_pos hd) (Classical.choose_spec x.property) (Classical.choose_spec y.property))
  map_mul' x y := hasSectorGevreyAsymp_unique_series_b (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
    (Classical.choose_spec (x * y).property)
    (hasSectorGevreyAsymp_mul_b (intrinsicLevel_pos hd) (Classical.choose_spec x.property) (Classical.choose_spec y.property))

theorem gevreySubringAsymp_spec {d : ℕ} (hd : 3 ≤ d) (x : GevreySubring d hd) :
    HasSectorGevreyAsymp (intrinsicLevel d) (intrinsicRamif d) x.val (gevreySubringAsymp d hd x) :=
  Classical.choose_spec x.property

theorem gevreySubringAsymp_eq {d : ℕ} (hd : 3 ≤ d) {x : GevreySubring d hd} {S : HahnSeries ℤ ℂ}
    (h : HasSectorGevreyAsymp (intrinsicLevel d) (intrinsicRamif d) x.val S) :
    gevreySubringAsymp d hd x = S :=
  hasSectorGevreyAsymp_unique_series_b (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
    (gevreySubringAsymp_spec hd x) h

theorem gevreySubringAsymp_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (gevreySubringAsymp d hd) := fun x y hxy => by
  have hsub : gevreySubringAsymp d hd (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hxmy0 : (x - y).val = 0 :=
    hasSectorGevreyAsymp_eq_zero_of_series_zero (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
      (hsub ▸ gevreySubringAsymp_spec hd (x - y))
  exact sub_eq_zero.mp (Subtype.ext hxmy0)

instance instIsDomainGevreySubring (d : ℕ) (hd : 3 ≤ d) : IsDomain (GevreySubring d hd) :=
  (gevreySubringAsymp_injective hd).isDomain (gevreySubringAsymp d hd)

instance instCharZeroGevreySubring (d : ℕ) (hd : 3 ≤ d) : CharZero (GevreySubring d hd) :=
  charZero_of_injective_algebraMap (R := ℤ) fun m n hmn => by
    have h1 := congrArg (gevreySubringAsymp d hd) hmn
    simp only [eq_intCast, map_intCast] at h1
    have h2 : HahnSeries.C (Γ := ℤ) (m : ℂ) = HahnSeries.C (Γ := ℤ) (n : ℂ) := by
      simpa only [map_intCast] using h1
    have h3 := congrArg (fun S : HahnSeries ℤ ℂ => S.coeff 0) h2
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same] at h3
    exact Int.cast_injective h3

/-- Canonical intrinsic Gevrey amplitude field `GevreyField d := FractionRing (GevreySubring d hd)`. -/
abbrev GevreyField (d : ℕ) (hd : 3 ≤ d) : Type := FractionRing (GevreySubring d hd)

/-- Canonical `GermOneMinus` evaluation homomorphism `GevreyField d →+* GermOneMinus`. -/
def gevreyFieldEval (d : ℕ) (hd : 3 ≤ d) : GevreyField d hd →+* GermOneMinus :=
  IsLocalization.lift (M := nonZeroDivisors (GevreySubring d hd)) (g := (GevreySubring d hd).subtype) fun y => by
    have hy_ne : y.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
    have hS_ne : gevreySubringAsymp d hd y.val ≠ 0 := fun h0 =>
      hy_ne (gevreySubringAsymp_injective hd (h0.trans (map_zero _).symm))
    exact hasSectorGevreyAsymp_isUnit_of_ne_zero (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
      (gevreySubringAsymp_spec hd y.val) hS_ne

/-- Canonical asymptotic series homomorphism `GevreyField d →+* HahnSeries ℤ ℂ`. -/
def gevreyFieldAsymp (d : ℕ) (hd : 3 ≤ d) : GevreyField d hd →+* HahnSeries ℤ ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (GevreySubring d hd)) (g := gevreySubringAsymp d hd) fun y => by
    have hy_ne : y.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
    have hS_ne : gevreySubringAsymp d hd y.val ≠ 0 := fun h0 =>
      hy_ne (gevreySubringAsymp_injective hd (h0.trans (map_zero _).symm))
    exact isUnit_iff_ne_zero.mpr hS_ne

theorem gevreyFieldEval_algebraMap {d : ℕ} (hd : 3 ≤ d) (x : GevreySubring d hd) :
    gevreyFieldEval d hd (algebraMap (GevreySubring d hd) (GevreyField d hd) x) = x.val :=
  IsLocalization.lift_eq _ x

theorem gevreyFieldAsymp_algebraMap {d : ℕ} (hd : 3 ≤ d) (x : GevreySubring d hd) :
    gevreyFieldAsymp d hd (algebraMap (GevreySubring d hd) (GevreyField d hd) x) =
      gevreySubringAsymp d hd x :=
  IsLocalization.lift_eq _ x

/-- Universal builder of a `RateExpansionSystem d` (with coupled `asymp` and `hGevrey`) from
ANY ordered rate group `(Γ, val)`. -/
def mkGevreyRateSystem (d : ℕ) (hd : 3 ≤ d) (Γ : Type)
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (val : Γ →+ ℂ) (hval_inj : Function.Injective val) : RateExpansionSystem d where
  Γ := Γ
  instAddCommGroup := inferInstance
  instLinearOrder := inferInstance
  instOrdered := inferInstance
  val := val
  hval_inj := hval_inj
  Ld := GevreyField d hd
  instField := inferInstance
  instCharZero := IsFractionRing.charZero (GevreySubring d hd)
  eval := gevreyFieldEval d hd
  asymp := gevreyFieldAsymp d hd
  hasymp := (gevreyFieldAsymp d hd).injective
  hGevrey := fun M hMpos hdM h2dm1M a => by
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (GevreySubring d hd)) a
    have hy_ne : y.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
    have hSy0_ne : gevreySubringAsymp d hd y.val ≠ 0 := fun h0 =>
      hy_ne (gevreySubringAsymp_injective hd (h0.trans (map_zero _).symm))
    have hM0_dvd : intrinsicRamif d ∣ M := Nat.lcm_dvd hdM h2dm1M
    let q : ℕ := M / intrinsicRamif d
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hMpos hM0_dvd) (intrinsicRamif_pos hd)
    have hqM0 : q * intrinsicRamif d = M := Nat.div_mul_cancel hM0_dvd
    have hqk0 : q * intrinsicLevel d = M / (d - 1) := by
      unfold intrinsicLevel
      have hd1_dvd : d - 1 ∣ intrinsicRamif d :=
        dvd_trans (dvd_mul_left (d - 1) 2) (Nat.dvd_lcm_right d (2 * (d - 1)))
      calc q * (intrinsicRamif d / (d - 1)) = (q * intrinsicRamif d) / (d - 1) :=
            (Nat.mul_div_assoc q hd1_dvd).symm
        _ = M / (d - 1) := by rw [hqM0]
    let k_emb : ℤ ↪o ℤ := mulOrderEmb hq_pos
    have hx_pb := hasSectorGevreyAsymp_pullback_pow (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
      hq_pos (gevreySubringAsymp_spec hd x)
    have hy_pb := hasSectorGevreyAsymp_pullback_pow (intrinsicLevel_pos hd) (intrinsicRamif_pos hd)
      hq_pos (gevreySubringAsymp_spec hd y.val)
    rw [hqk0, hqM0] at hx_pb hy_pb
    refine ⟨x.val, y.val.val, HahnSeries.embDomain k_emb (gevreySubringAsymp d hd x),
      HahnSeries.embDomain k_emb (gevreySubringAsymp d hd y.val), k_emb, ?_,
      fun _ => rfl, hx_pb, hy_pb, ?_, ?_⟩
    · intro h0
      apply hSy0_ne; ext m
      have hm := congrArg (fun s : HahnSeries ℤ ℂ => s.coeff (k_emb m)) h0
      simpa [HahnSeries.embDomain_coeff] using hm
    · have h1 := congrArg (gevreyFieldEval d hd) hxy
      rw [map_mul, gevreyFieldEval_algebraMap, gevreyFieldEval_algebraMap] at h1
      exact h1
    · have h1 := congrArg (gevreyFieldAsymp d hd) hxy
      rw [map_mul, gevreyFieldAsymp_algebraMap, gevreyFieldAsymp_algebraMap] at h1
      let embHom : HahnSeries ℤ ℂ →+* HahnSeries ℤ ℂ :=
        HahnSeries.embDomainRingHom
          (⟨⟨fun n : ℤ => (q : ℤ) * n, mul_zero _⟩, fun _ _ => mul_add _ _ _⟩ : ℤ →+ ℤ)
          (fun _ _ h => mul_left_cancel₀ (by exact_mod_cast hq_pos.ne') h)
          (fun _ _ => mul_le_mul_iff_right₀ (by exact_mod_cast hq_pos : (0 : ℤ) < q))
      have h2 := congrArg embHom h1
      rw [map_mul] at h2
      exact h2

end ChowlaChowla
