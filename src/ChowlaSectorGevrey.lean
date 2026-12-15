/-
  ChowlaSectorGevrey.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Formalization of Sectorial Gevrey Algebra & Elementary Gamma Bounds
  (paper Section 3.1).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.

  Architecture:
  - **Stage-1 Import (`ChowlaChowlaDiffIndep`):** Imports `GermOneMinus`, `polyToGermOneMinus`,
    `complex_poly_eventually_ne_zero_one_minus`, `polyToGermOneMinus_injective`,
    `polyToGermOneMinus_isUnit`, and `HasSectorGevreyAsymp` directly from `ChowlaChowlaDiffIndep`.
  - **Section 1:** Elementary `Real.Gamma` convexity & two-sided Stirling bounds, open sector
    connectivity & identity theorem, Poincaré asymptotic uniqueness, Gevrey coefficient bounds,
    and algebraic closure of `HasSectorGevreyAsymp k M` under constants, `+`, `-`, `*`, and `ℂ[X]`.
-/

import ChowlaChowlaDiffIndep

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Topology
open MeasureTheory

noncomputable section

namespace ChowlaChowla

/-!
## Section 0: Local Filter Utility (`nhdsWithin_one_Iio_neBot`)
-/

lemma nhdsWithin_one_Iio_neBot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε =>
    ⟨1 - ε / 2, show (1 - ε / 2 : ℝ) < 1 by linarith, by
      rw [Real.dist_eq, show (1 : ℝ) - (1 - ε / 2) = ε / 2 by ring,
        abs_of_pos (by linarith : 0 < ε / 2)]
      linarith⟩

/-!
## Section 1: Elementary `Real.Gamma` Bounds, Sector Identity Theorem, & Gevrey Algebra Closure
-/

/-- On `[0, 1]`, `Γ(1 + x) ≤ 1` by convexity of `Real.Gamma` between `Γ(1) = 1` and `Γ(2) = 1`. -/
theorem gamma_one_add_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.Gamma (1 + x) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  have hpt : (1 - x) • (1 : ℝ) + x • (2 : ℝ) = 1 + x := by simp only [smul_eq_mul]; ring
  rw [hpt, smul_eq_mul, smul_eq_mul, Real.Gamma_one,
    show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at hconv
  linarith

/-- Uniform positive lower bound `e⁻¹ ≤ Γ(1 + x)` for all `x ≥ 0`. -/
theorem gamma_one_add_ge_exp_neg_one {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-1) ≤ Real.Gamma (1 + x) := by
  rw [Real.Gamma_eq_integral (by linarith : (0 : ℝ) < 1 + x)]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht => Set.mem_Ioi.mpr (lt_trans zero_lt_one ht)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (1 + x - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < 1 + x)
  have hle1 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) ≤
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (1 + x - 1) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_Ioi 1) (hint.mono_set hsub)
      measurableSet_Ioi fun t ht => ?_
    have hpow : (1 : ℝ) ≤ t ^ (1 + x - 1) := by
      rw [show (1 + x - 1 : ℝ) = x by ring]
      exact Real.one_le_rpow (le_of_lt ht) hx0
    nlinarith [Real.exp_pos (-t)]
  have hle2 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (1 + x - 1) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (1 + x - 1) := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    exact mul_nonneg (Real.exp_pos (-t)).le (Real.rpow_nonneg (le_of_lt ht) _)
  rw [integral_exp_neg_Ioi 1] at hle1
  exact le_trans hle1 hle2

/-- Supermultiplicativity `Γ(1 + a) Γ(1 + b) ≤ Γ(1 + a + b)` for `a, b ≥ 0` via log-convexity. -/
theorem gamma_one_add_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.Gamma (1 + a) * Real.Gamma (1 + b) ≤ Real.Gamma (1 + (a + b)) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hconv := Real.convexOn_log_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + (a + b)))
    have h1 := hconv (div_nonneg hb hab_pos.le) (div_nonneg ha hab_pos.le)
      (by field_simp [hab_pos.ne']; ring)
    have h2 := hconv (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
      (by field_simp [hab_pos.ne'])
    have hp1 : (b / (a + b)) • (1 : ℝ) + (a / (a + b)) • (1 + (a + b)) = 1 + a := by
      simp only [smul_eq_mul]; field_simp [hab_pos.ne']; ring
    have hp2 : (a / (a + b)) • (1 : ℝ) + (b / (a + b)) • (1 + (a + b)) = 1 + b := by
      simp only [smul_eq_mul]; field_simp [hab_pos.ne']; ring
    rw [hp1] at h1; rw [hp2] at h2
    simp only [Function.comp_apply, smul_eq_mul, Real.Gamma_one, Real.log_one, mul_zero,
      zero_add] at h1 h2
    have hsum : Real.log (Real.Gamma (1 + a)) + Real.log (Real.Gamma (1 + b)) ≤
        Real.log (Real.Gamma (1 + (a + b))) := by
      have hadd := add_le_add h1 h2
      have hfrac : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      rw [← add_mul, hfrac, one_mul] at hadd; exact hadd
    have hga : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
    have hgb : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
    have hgab : 0 < Real.Gamma (1 + (a + b)) := Real.Gamma_pos_of_pos (by linarith)
    rw [← Real.log_mul hga.ne' hgb.ne'] at hsum
    exact (Real.log_le_log_iff (mul_pos hga hgb) hgab).mp hsum

/-- Quasi-monotonicity `Γ(1 + a) ≤ e * Γ(1 + b)` for all `0 ≤ a ≤ b`. -/
theorem gamma_one_add_le_exp_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.Gamma (1 + a) ≤ Real.exp 1 * Real.Gamma (1 + b) := by
  have hmul := gamma_one_add_mul_le ha (show 0 ≤ b - a by linarith)
  rw [show a + (b - a) = b by ring] at hmul
  have hge := gamma_one_add_ge_exp_neg_one (show 0 ≤ b - a by linarith)
  have h1 : Real.Gamma (1 + a) * Real.exp (-1) ≤ Real.Gamma (1 + b) :=
    le_trans (mul_le_mul_of_nonneg_left hge (Real.Gamma_pos_of_pos (by linarith)).le) hmul
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  calc
    Real.Gamma (1 + a) = Real.exp 1 * (Real.Gamma (1 + a) * Real.exp (-1)) := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp 1 * Real.Gamma (1 + b) := h2

/-- Upper Stirling bound `Γ(1 + x) ≤ (1 + x) ^ x` for all `x ≥ 0`. -/
theorem gamma_one_add_le_pow {x : ℝ} (hx : 0 ≤ x) :
    Real.Gamma (1 + x) ≤ (1 + x) ^ x := by
  have haux : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ (n : ℝ) + 1 → Real.Gamma (1 + y) ≤ (1 + y) ^ y := by
    intro n
    induction n with
    | zero =>
      intro y hy0 hy1
      exact le_trans (gamma_one_add_le_one hy0 (by simp at hy1; linarith)) (Real.one_le_rpow (by linarith) hy0)
    | succ n ih =>
      intro y hy0 hy1
      by_cases hy_small : y ≤ 1
      · exact le_trans (gamma_one_add_le_one hy0 hy_small) (Real.one_le_rpow (by linarith) hy0)
      · have hy_gt : 1 < y := lt_of_not_ge hy_small
        have hy_sub : 0 ≤ y - 1 := by linarith
        have hy_sub_le : y - 1 ≤ (n : ℝ) + 1 := by push_cast at hy1; linarith
        have hstep : Real.Gamma (1 + y) = y * Real.Gamma (1 + (y - 1)) := by
          rw [show (1 + y : ℝ) = (1 + (y - 1)) + 1 by ring, Real.Gamma_add_one (by linarith)]
          ring
        rw [hstep]
        have hrec := ih (y - 1) hy_sub hy_sub_le
        have hpow_le : (1 + (y - 1)) ^ (y - 1) ≤ (1 + y) ^ (y - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hy_sub
        calc
          y * Real.Gamma (1 + (y - 1)) ≤ y * (1 + (y - 1)) ^ (y - 1) :=
            mul_le_mul_of_nonneg_left hrec (by linarith)
          _ ≤ (1 + y) * (1 + y) ^ (y - 1) :=
            mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg (by linarith) _) (by linarith)
          _ = (1 + y) ^ (1 + (y - 1)) := by
            rw [Real.rpow_add (by linarith : (0 : ℝ) < 1 + y), Real.rpow_one]
          _ = (1 + y) ^ y := by ring_nf
  exact haux (Nat.floor x) x hx (le_of_lt (Nat.lt_floor_add_one x))

/-- Elementary lower Stirling bound `e⁻¹ ((1 + x) / (2 e)) ^ x ≤ Γ(1 + x)` for all `x ≥ 0`. -/
theorem gamma_one_add_ge_stirling {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-1) * ((1 + x) / (2 * Real.exp 1)) ^ x ≤ Real.Gamma (1 + x) := by
  by_cases hx1 : x ≤ 1
  · have hbase_le : (1 + x) / (2 * Real.exp 1) ≤ 1 := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [div_le_one (by positivity)]; linarith
    have hpow_le : ((1 + x) / (2 * Real.exp 1)) ^ x ≤ 1 :=
      Real.rpow_le_one (div_nonneg (by linarith) (by positivity)) hbase_le hx
    calc
      Real.exp (-1) * ((1 + x) / (2 * Real.exp 1)) ^ x ≤ Real.exp (-1) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = Real.exp (-1) := mul_one _
      _ ≤ Real.Gamma (1 + x) := gamma_one_add_ge_exp_neg_one hx
  · have hx_gt : 1 < x := lt_of_not_ge hx1
    rw [Real.Gamma_eq_integral (by linarith : (0 : ℝ) < 1 + x)]
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (1 + x - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < 1 + x)
    have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ ht => Set.mem_Ioi.mpr (lt_trans (by linarith : (0 : ℝ) < x) ht.1)
    have hle1 : ∫ t in Set.Ioc x (x + 1), (Real.exp (-(x + 1)) * x ^ x) ≤
        ∫ t in Set.Ioc x (x + 1), Real.exp (-t) * t ^ (1 + x - 1) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
        measurableSet_Ioc fun t ht => ?_
      rw [show (1 + x - 1 : ℝ) = x by ring]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2]))
        (Real.rpow_le_rpow (by linarith) (le_of_lt ht.1) hx)
        (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    have hle2 : ∫ t in Set.Ioc x (x + 1), Real.exp (-t) * t ^ (1 + x - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (1 + x - 1) := by
      refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      exact mul_nonneg (Real.exp_pos (-t)).le (Real.rpow_nonneg (le_of_lt ht) _)
    have hconst : ∫ _ in Set.Ioc x (x + 1), (Real.exp (-(x + 1)) * x ^ x) =
        Real.exp (-(x + 1)) * x ^ x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, show (x + 1) - x = 1 by ring,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    rw [hconst] at hle1
    have hbase : (1 + x) / (2 * Real.exp 1) ≤ x / Real.exp 1 := by
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]; nlinarith [Real.exp_pos 1]
    have hrpow : ((1 + x) / (2 * Real.exp 1)) ^ x ≤ (x / Real.exp 1) ^ x :=
      Real.rpow_le_rpow (div_nonneg (by linarith) (by positivity)) hbase hx
    have hrew : Real.exp (-1) * (x / Real.exp 1) ^ x = Real.exp (-(x + 1)) * x ^ x := by
      rw [Real.div_rpow (by linarith) (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
        div_eq_mul_inv, ← Real.exp_neg]
      have : Real.exp (-1) * (x ^ x * Real.exp (-x)) = (Real.exp (-1) * Real.exp (-x)) * x ^ x := by ring
      rw [this, ← Real.exp_add]; congr 2; ring
    exact le_trans (by rw [← hrew]; exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)
      (le_trans hle1 hle2)

/-- Open sector `{z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ |arg z| < δ}`. -/
def openSector (r₁ r₂ δ : ℝ) : Set ℂ :=
  {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ |Complex.arg z| < δ}

/-- Unbounded open sector `{z : ℂ | R < ‖z‖ ∧ |arg z| < δ}`. -/
def openOuterSector (R δ : ℝ) : Set ℂ :=
  {z : ℂ | R < ‖z‖ ∧ |Complex.arg z| < δ}

theorem isOpen_openSector {r₁ r₂ δ : ℝ} (hr₁ : 0 ≤ r₁) (hδ : δ ≤ Real.pi) :
    IsOpen (openSector r₁ r₂ δ) := by
  have hslit : ∀ z ∈ openSector r₁ r₂ δ, z ∈ Complex.slitPlane := fun z hz => by
    by_cases hre : 0 < z.re
    · exact Or.inl hre
    · refine Or.inr fun him => ?_
      have hne : z ≠ 0 := fun h0 => by have hz1 := hz.1; rw [h0, norm_zero] at hz1; linarith
      have hre_neg : z.re < 0 := lt_of_le_of_ne (le_of_not_gt hre) fun h0 =>
        hne (Complex.ext h0 him)
      have harg : Complex.arg z = Real.pi := by
        rw [Complex.arg_eq_pi_iff]; exact ⟨hre_neg, him⟩
      have hz2 := hz.2.2
      rw [harg, abs_of_pos Real.pi_pos] at hz2
      linarith
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hcont_arg : ContinuousAt Complex.arg z := Complex.continuousAt_arg (hslit z hz)
  exact Filter.inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz.1)
    (Filter.inter_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz.2.1)
      (hcont_arg.abs.preimage_mem_nhds (Iio_mem_nhds hz.2.2)))

theorem isOpen_openOuterSector {R δ : ℝ} (hR : 0 ≤ R) (hδ : δ ≤ Real.pi) :
    IsOpen (openOuterSector R δ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact Filter.mem_of_superset
    ((isOpen_openSector hR hδ).mem_nhds ⟨hz.1, lt_add_one ‖z‖, hz.2⟩) (fun _ hw => ⟨hw.1, hw.2.2⟩)

theorem isPreconnected_openSector {r₂ δ : ℝ} (hr₂ : 0 < r₂) (_hδ0 : 0 < δ) (hδ : δ ≤ Real.pi) :
    IsPreconnected (openSector 0 r₂ δ) := by
  let S : Set (ℝ × ℝ) := Set.Iio (Real.log r₂) ×ˢ Set.Ioo (-δ) δ
  have hS_pre : IsPreconnected S :=
    ((convex_Iio (Real.log r₂)).isPreconnected).prod ((convex_Ioo (-δ) δ).isPreconnected)
  let φ : ℝ × ℝ → ℂ := fun p => Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have himg : φ '' S = openSector 0 r₂ δ := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, rfl⟩
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      refine ⟨?_, ?_, ?_⟩
      · dsimp [φ]; rw [Complex.norm_exp, hre]; exact Real.exp_pos x
      · dsimp [φ]; rw [Complex.norm_exp, hre]
        exact lt_of_lt_of_eq (Real.exp_lt_exp.mpr hx) (Real.exp_log hr₂)
      · have harg : Complex.arg (φ (x, y)) = y := by
          dsimp [φ]; rw [Complex.arg_exp, him, toIocMod_eq_self]
          exact ⟨by linarith, by linarith⟩
        rw [harg, abs_lt]; exact ⟨hy1, hy2⟩
    · intro ⟨hpos, hlt, harg⟩
      refine ⟨(Real.log ‖z‖, Complex.arg z),
        ⟨Real.log_lt_log hpos hlt, (abs_lt.mp harg).1, (abs_lt.mp harg).2⟩, ?_⟩
      dsimp [φ]
      have hlog : (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I = Complex.log z := by
        apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
      rw [hlog, Complex.exp_log (norm_pos_iff.mp hpos)]
  rw [← himg]
  exact hS_pre.image φ hφ_cont.continuousOn

theorem isPreconnected_openOuterSector {R δ : ℝ} (hR : 0 < R) (_hδ0 : 0 < δ) (hδ : δ ≤ Real.pi) :
    IsPreconnected (openOuterSector R δ) := by
  let S : Set (ℝ × ℝ) := Set.Ioi (Real.log R) ×ˢ Set.Ioo (-δ) δ
  have hS_pre : IsPreconnected S :=
    ((convex_Ioi (Real.log R)).isPreconnected).prod ((convex_Ioo (-δ) δ).isPreconnected)
  let φ : ℝ × ℝ → ℂ := fun p => Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have himg : φ '' S = openOuterSector R δ := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, rfl⟩
      have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      refine ⟨?_, ?_⟩
      · dsimp [φ]; rw [Complex.norm_exp, hre]
        exact lt_of_eq_of_lt (Real.exp_log hR).symm (Real.exp_lt_exp.mpr hx)
      · have harg : Complex.arg (φ (x, y)) = y := by
          dsimp [φ]; rw [Complex.arg_exp, him, toIocMod_eq_self]
          exact ⟨by linarith, by linarith⟩
        rw [harg, abs_lt]; exact ⟨hy1, hy2⟩
    · intro ⟨hgt, harg⟩
      refine ⟨(Real.log ‖z‖, Complex.arg z),
        ⟨Real.log_lt_log hR hgt, (abs_lt.mp harg).1, (abs_lt.mp harg).2⟩, ?_⟩
      dsimp [φ]
      have hlog : (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I = Complex.log z := by
        apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
      rw [hlog, Complex.exp_log (norm_pos_iff.mp (lt_trans hR hgt))]
  rw [← himg]
  exact hS_pre.image φ hφ_cont.continuousOn

/-- Identity theorem on `openSector 0 r₂ δ`: a holomorphic function vanishing on `(0, ε)` vanishes
identically on the whole open sector. -/
theorem eqOn_zero_openSector_of_Ioo {r₂ δ ε : ℝ} (hr₂ : 0 < r₂) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hε : 0 < ε) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openSector 0 r₂ δ))
    (hzero : ∀ x : ℝ, 0 < x → x < ε → g (x : ℂ) = 0) :
    Set.EqOn g 0 (openSector 0 r₂ δ) := by
  let r₀ : ℝ := min (r₂ / 2) (ε / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_mem : (r₀ : ℂ) ∈ openSector 0 r₂ δ :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_pos,
      by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; linarith [min_le_left (r₂ / 2) (ε / 2)],
      by rw [Complex.arg_ofReal_of_nonneg hr₀_pos.le, abs_zero]; exact hδ0⟩
  have hana : AnalyticOnNhd ℂ g (openSector 0 r₂ δ) :=
    (Complex.analyticOnNhd_iff_differentiableOn (isOpen_openSector le_rfl hδ)).mpr hg
  refine hana.eqOn_zero_of_preconnected_of_mem_closure
    (isPreconnected_openSector hr₂ hδ0 hδ) hr₀_mem ?_
  rw [Metric.mem_closure_iff]
  intro ρ hρ
  let x : ℝ := r₀ + min (ρ / 2) (r₀ / 2)
  have hm_pos : 0 < min (ρ / 2) (r₀ / 2) := lt_min (by linarith) (by linarith)
  have hx_lt : x < ε := by
    dsimp [x]; linarith [min_le_right (r₂ / 2) (ε / 2), min_le_right (ρ / 2) (r₀ / 2)]
  refine ⟨(x : ℂ), ⟨hzero x (by dsimp [x]; linarith) hx_lt, fun h => by
    have := Complex.ofReal_injective h; dsimp [x] at this; linarith⟩, ?_⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  dsimp [x]
  rw [show r₀ - (r₀ + min (ρ / 2) (r₀ / 2)) = -min (ρ / 2) (r₀ / 2) by ring, abs_neg,
    abs_of_pos hm_pos]
  linarith [min_le_left (ρ / 2) (r₀ / 2)]

/-- Identity theorem on `openOuterSector R δ`: a holomorphic function vanishing on `(X₀, ∞)`
vanishes identically on the entire open outer sector. -/
theorem eqOn_zero_openOuterSector_of_Ioi {R δ X₀ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openOuterSector R δ))
    (hzero : ∀ x : ℝ, X₀ < x → g (x : ℂ) = 0) :
    Set.EqOn g 0 (openOuterSector R δ) := by
  let x₀ : ℝ := max R X₀ + 1
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith [le_max_left R X₀]
  have hx₀_mem : (x₀ : ℂ) ∈ openOuterSector R δ :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]; dsimp [x₀]; linarith [le_max_left R X₀],
      by rw [Complex.arg_ofReal_of_nonneg hx₀_pos.le, abs_zero]; exact hδ0⟩
  have hana : AnalyticOnNhd ℂ g (openOuterSector R δ) :=
    (Complex.analyticOnNhd_iff_differentiableOn (isOpen_openOuterSector hR.le hδ)).mpr hg
  refine hana.eqOn_zero_of_preconnected_of_mem_closure
    (isPreconnected_openOuterSector hR hδ0 hδ) hx₀_mem ?_
  rw [Metric.mem_closure_iff]
  intro ρ hρ
  let x : ℝ := x₀ + ρ / 2
  refine ⟨(x : ℂ), ⟨hzero x (by dsimp [x, x₀]; linarith [le_max_right R X₀]), fun h => by
    have := Complex.ofReal_injective h; dsimp [x] at this; linarith⟩, ?_⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  dsimp [x]
  rw [show x₀ - (x₀ + ρ / 2) = -(ρ / 2) by ring, abs_neg, abs_of_pos (by linarith : 0 < ρ / 2)]
  linarith

/-- Change-of-variable bridge between `t → 1⁻` and `w = (-Real.log t)^(1/M) → 0⁺`. -/
theorem germ_eq_iff_small_w {M : ℕ} (hM : 0 < M) {g₁ g₂ : ℂ → ℂ} :
    ((↑(fun t : ℝ => g₁ ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) =
      (↑(fun t : ℝ => g₂ ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus)) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w < ε → g₁ (w : ℂ) = g₂ (w : ℂ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [Filter.Germ.coe_eq]
  constructor
  · intro hev
    change ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), _ at hev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨η, hη, hmem⟩
    let ε : ℝ := (-Real.log (max (1 / 2) (1 - η / 2))) ^ ((1 : ℝ) / (M : ℝ))
    have hmax_pos : 0 < max (1 / 2 : ℝ) (1 - η / 2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hmax_lt1 : max (1 / 2 : ℝ) (1 - η / 2) < 1 := max_lt (by norm_num) (by linarith)
    have hlog_pos : 0 < -Real.log (max (1 / 2 : ℝ) (1 - η / 2)) :=
      neg_pos.mpr (Real.log_neg hmax_pos hmax_lt1)
    refine ⟨ε, Real.rpow_pos_of_pos hlog_pos _, fun w hw0 hwε => ?_⟩
    let t : ℝ := Real.exp (-(w ^ M))
    have ht_lt1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hw0 M))
    have hwM_lt : w ^ M < -Real.log (max (1 / 2 : ℝ) (1 - η / 2)) := by
      have hpow : w ^ M < ε ^ M := pow_lt_pow_left₀ hwε hw0.le hM.ne'
      have hεM : ε ^ M = -Real.log (max (1 / 2 : ℝ) (1 - η / 2)) := by
        dsimp [ε]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le,
          show (1 : ℝ) / (M : ℝ) * (M : ℝ) = 1 by field_simp [hMpos.ne'], Real.rpow_one]
      rwa [hεM] at hpow
    have ht_gt : max (1 / 2 : ℝ) (1 - η / 2) < t := by
      dsimp [t]; rw [← Real.exp_log hmax_pos]; exact Real.exp_lt_exp.mpr (by linarith)
    have hdist : dist t 1 < η := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2)]
    have hinv : (-Real.log t) ^ ((1 : ℝ) / (M : ℝ)) = w := by
      dsimp [t]
      rw [Real.log_exp, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le,
        show (M : ℝ) * ((1 : ℝ) / (M : ℝ)) = 1 by field_simp [hMpos.ne'], Real.rpow_one]
    have hmt := hmem hdist ht_lt1; dsimp only at hmt; rwa [hinv] at hmt
  · rintro ⟨ε, hε, hEq⟩
    let t₀ : ℝ := Real.exp (-(ε ^ M))
    have ht₀_lt1 : t₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hε M))
    have ht₀_pos : 0 < t₀ := Real.exp_pos _
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_lt1) fun t ht => ?_
    have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg (lt_trans ht₀_pos ht.1) ht.2)
    have hlog_lt : -Real.log t < ε ^ M := by
      have h := Real.log_lt_log ht₀_pos ht.1
      dsimp [t₀] at h; rw [Real.log_exp] at h; linarith
    have hw_lt : (-Real.log t) ^ ((1 : ℝ) / (M : ℝ)) < ε := by
      have h1 : ((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) ^ M < ε ^ M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le,
          show (1 : ℝ) / (M : ℝ) * (M : ℝ) = 1 by field_simp [hMpos.ne'], Real.rpow_one]
        exact hlog_lt
      exact lt_of_pow_lt_pow_left₀ M hε.le h1
    exact hEq _ (Real.rpow_pos_of_pos hlog_pos _) hw_lt

/-- Shift the lower truncation index `N₀` downward to any `N₁ ≤ N₀` in `HasSectorGevreyAsymp`. -/
lemma hasSectorGevreyAsymp_shift_N₀ {k : ℕ} (hk : 0 < k)
    {S : HahnSeries ℤ ℂ} {r₀ δ C A : ℝ} {N₀ N₁ : ℤ} {g : ℂ → ℂ}
    (hr₀ : 0 < r₀) (hC : 0 < C) (hA : 0 < A)
    (hN₁ : N₁ ≤ N₀) (hSlow : ∀ m < N₀, S.coeff m = 0)
    (hdiff : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → DifferentiableAt ℂ g z)
    (hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :
    ∃ (r₁ C₁ A₁ : ℝ), 0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < C₁ ∧ 0 < A₁ ∧
      (∀ m < N₁, S.coeff m = 0) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ → DifferentiableAt ℂ g z) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ → ∀ N : ℕ,
        ‖z ^ (-N₁) * g z - ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n‖ ≤
          C₁ * A₁ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
  let r₁ : ℝ := min r₀ 1
  let d_s : ℕ := Int.toNat (N₀ - N₁)
  have hd_eq : N₁ + (d_s : ℤ) = N₀ := by dsimp [d_s]; omega
  refine ⟨r₁, C * Real.exp 1, max A 1, lt_min hr₀ zero_lt_one, min_le_left _ _,
    mul_pos hC (Real.exp_pos 1), lt_of_lt_of_le zero_lt_one (le_max_right A 1),
    fun m hm => hSlow m (lt_of_lt_of_le hm hN₁),
    fun z hz0 hzr hza => hdiff z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza,
    fun z hz0 hzr hza N => ?_⟩
  have hzr₀ : ‖z‖ < r₀ := lt_of_lt_of_le hzr (min_le_left _ _)
  have hz_le1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzr (min_le_right _ _))
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hA1 : 1 ≤ max A 1 := le_max_right A 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hNd : N < d_s
  · have hsum0 : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [hSlow _ (by have := Finset.mem_range.mp hn; omega), zero_mul]
    rw [hsum0, sub_zero]
    have hfac : z ^ (-N₁) * g z = z ^ (d_s : ℕ) * (z ^ (-N₀) * g z) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 2; omega
    rw [hfac, norm_mul, norm_pow]
    have hb0 : ‖z ^ (-N₀) * g z‖ ≤ C := by simpa using hB z hz0 hzr₀ hza 0
    have hpow : ‖z‖ ^ d_s ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg z) hz_le1 (le_of_lt hNd)
    have hgam : 1 ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) := by
      have h := gamma_one_add_ge_exp_neg_one (div_nonneg (Nat.cast_nonneg N) hk_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; exact h2
    have hAN : 1 ≤ (max A 1) ^ N := one_le_pow₀ hA1
    have hpos : 0 ≤ C * Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
      mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_pos 1).le)
        (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg (norm_nonneg z) N)
    calc
      ‖z‖ ^ d_s * ‖z ^ (-N₀) * g z‖ ≤ ‖z‖ ^ N * C :=
        mul_le_mul hpow hb0 (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)
      _ ≤ (C * (Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)))) * ‖z‖ ^ N := by
        nlinarith [mul_nonneg hC.le (pow_nonneg (norm_nonneg z) N)]
      _ ≤ (C * Real.exp 1) * (max A 1) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by
        nlinarith
  · let m : ℕ := N - d_s
    have hNm : N = d_s + m := by dsimp [m]; omega
    have hsum_eq : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n =
        z ^ d_s * ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j := by
      rw [hNm, Finset.sum_range_add, Finset.mul_sum]
      have hleft : ∑ j ∈ Finset.range d_s, S.coeff (N₁ + (j : ℤ)) * z ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hSlow _ (by have := Finset.mem_range.mp hj; omega), zero_mul]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show N₁ + ((d_s + j : ℕ) : ℤ) = N₀ + (j : ℤ) by push_cast; omega, pow_add]; ring
    rw [hsum_eq]
    have hfac : z ^ (-N₁) * g z - z ^ d_s * ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j =
        z ^ d_s * (z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j) := by
      rw [mul_sub, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 3; omega
    rw [hfac, norm_mul, norm_pow]
    have hbm := hB z hz0 hzr₀ hza m
    have hgam := gamma_one_add_le_exp_mul (div_nonneg (Nat.cast_nonneg m) hk_pos.le)
      (div_le_div_of_nonneg_right (show (m : ℝ) ≤ (N : ℝ) by exact_mod_cast (show m ≤ N by omega)) hk_pos.le)
    have hAm : A ^ m ≤ (max A 1) ^ N :=
      le_trans (pow_le_pow_left₀ hA.le (le_max_left A 1) m) (pow_le_pow_right₀ hA1 (by omega))
    have h1 : A ^ m * Real.Gamma (1 + (m : ℝ) / (k : ℝ)) ≤
        (max A 1) ^ N * (Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ))) :=
      mul_le_mul hAm hgam (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (by positivity) _)
    calc
      ‖z‖ ^ d_s * ‖z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j‖
          ≤ ‖z‖ ^ d_s * (C * A ^ m * Real.Gamma (1 + (m : ℝ) / (k : ℝ)) * ‖z‖ ^ m) :=
            mul_le_mul_of_nonneg_left hbm (pow_nonneg (norm_nonneg z) _)
      _ = C * (A ^ m * Real.Gamma (1 + (m : ℝ) / (k : ℝ))) * ‖z‖ ^ N := by
            rw [hNm, pow_add]; ring
      _ ≤ C * ((max A 1) ^ N * (Real.exp 1 * Real.Gamma (1 + (N : ℝ) / (k : ℝ)))) * ‖z‖ ^ N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) (pow_nonneg (norm_nonneg z) N)
      _ = (C * Real.exp 1) * (max A 1) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring

/-- Exact Gevrey coefficient bound from `HasSectorGevreyAsymp` (paper Section 3.1). -/
theorem hasSectorGevreyAsymp_coeff_bound {k : ℕ} (hk : 0 < k) {r₀ δ C A : ℝ} {N₀ : ℤ}
    {g : ℂ → ℂ} {S : HahnSeries ℤ ℂ}
    (hr₀ : 0 < r₀) (hδ : Real.pi / (2 * (k : ℝ)) < δ) (hC : 0 < C) (hA : 0 < A)
    (hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) (n : ℕ) :
    ‖S.coeff (N₀ + (n : ℤ))‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) := by
  by_contra hgt
  have hlt : C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) < ‖S.coeff (N₀ + (n : ℤ))‖ := lt_of_not_ge hgt
  let ε : ℝ := ‖S.coeff (N₀ + (n : ℤ))‖ - C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ))
  have hε : 0 < ε := sub_pos.mpr hlt
  let B₁ : ℝ := C * A ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) + 1
  have hB₁ : 0 < B₁ := by
    have : 0 < Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  let w : ℝ := min (r₀ / 2) (ε / (2 * B₁))
  have hw0 : 0 < w := lt_min (by linarith) (div_pos hε (by linarith))
  have hnw : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]
  have hw_r : ‖(w : ℂ)‖ < r₀ := by rw [hnw]; linarith [min_le_left (r₀ / 2) (ε / (2 * B₁))]
  have hw_arg : |Complex.arg (w : ℂ)| < δ := by
    rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]
    exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ
  have hbn := hB (w : ℂ) (by rw [hnw]; exact hw0) hw_r hw_arg n
  have hbn1 := hB (w : ℂ) (by rw [hnw]; exact hw0) hw_r hw_arg (n + 1)
  rw [hnw] at hbn hbn1
  have hdiff : S.coeff (N₀ + (n : ℤ)) * (w : ℂ) ^ n =
      ((w : ℂ) ^ (-N₀) * g (w : ℂ) - ∑ j ∈ Finset.range n, S.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j) -
      ((w : ℂ) ^ (-N₀) * g (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j) := by
    rw [Finset.sum_range_succ]; ring
  have hnorm_le : ‖S.coeff (N₀ + (n : ℤ))‖ * w ^ n ≤
      (C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) +
        C * A ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) * w) * w ^ n := by
    have h1 : ‖S.coeff (N₀ + (n : ℤ))‖ * w ^ n ≤
        C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k : ℝ)) * w ^ n +
        C * A ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) * w ^ (n + 1) := by
      calc
        ‖S.coeff (N₀ + (n : ℤ))‖ * w ^ n = ‖S.coeff (N₀ + (n : ℤ)) * (w : ℂ) ^ n‖ := by
          rw [norm_mul, norm_pow, hnw]
        _ ≤ ‖(w : ℂ) ^ (-N₀) * g (w : ℂ) - ∑ j ∈ Finset.range n, S.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j‖ +
            ‖(w : ℂ) ^ (-N₀) * g (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j‖ := by
              rw [hdiff]; exact norm_sub_le _ _
        _ ≤ _ := add_le_add hbn hbn1
    rw [pow_succ w n] at h1; linarith
  have hdiv := le_of_mul_le_mul_right hnorm_le (pow_pos hw0 n)
  have hw_le : B₁ * w ≤ ε / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (r₀ / 2) (ε / (2 * B₁))) hB₁.le
    rw [show B₁ * (ε / (2 * B₁)) = ε / 2 by field_simp [hB₁.ne']] at h2
    exact h2
  have hB1_gt : C * A ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) * w ≤ B₁ * w := by
    dsimp [B₁]; nlinarith
  linarith

/-- Poincaré uniqueness of formal Laurent expansion for `HasSectorGevreyAsymp`. -/
theorem hasSectorGevreyAsymp_unique_series {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    {f : GermOneMinus} {S₁ S₂ : HahnSeries ℤ ℂ}
    (h1 : HasSectorGevreyAsymp k M f S₁) (h2 : HasSectorGevreyAsymp k M f S₂) : S₁ = S₂ := by
  rcases h1 with ⟨r₁, δ₁, C₁, A₁, N₁, g₁, hr₁, hδ₁, hC₁, hA₁, hS₁_low, hd₁, hf₁, hB₁⟩
  rcases h2 with ⟨r₂, δ₂, C₂, A₂, N₂, g₂, hr₂, hδ₂, hC₂, hA₂, hS₂_low, hd₂, hf₂, hB₂⟩
  let N₀ : ℤ := min N₁ N₂
  obtain ⟨r₁', C₁', A₁', hr₁', _, hC₁', hA₁', hS₁', _, hB₁'⟩ :=
    hasSectorGevreyAsymp_shift_N₀ hk hr₁ hC₁ hA₁ (min_le_left N₁ N₂) hS₁_low hd₁ hB₁
  obtain ⟨r₂', C₂', A₂', hr₂', _, hC₂', hA₂', hS₂', _, hB₂'⟩ :=
    hasSectorGevreyAsymp_shift_N₀ hk hr₂ hC₂ hA₂ (min_le_right N₁ N₂) hS₂_low hd₂ hB₂
  obtain ⟨ε, hε, hEq⟩ := (germ_eq_iff_small_w hM).mp (hf₁.symm.trans hf₂)
  have hstep : ∀ n : ℕ, S₁.coeff (N₀ + (n : ℤ)) = S₂.coeff (N₀ + (n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra hne
      let d_val : ℂ := S₁.coeff (N₀ + (n : ℤ)) - S₂.coeff (N₀ + (n : ℤ))
      have hd_pos : 0 < ‖d_val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let B : ℝ := C₁' * A₁' ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) +
        C₂' * A₂' ^ (n + 1) * Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) + 1
      have hB_pos : 0 < B := by
        have : 0 < Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          Real.Gamma_pos_of_pos (by positivity)
        positivity
      let w : ℝ := min (min (r₁' / 2) (r₂' / 2)) (min (ε / 2) (‖d_val‖ / (2 * B)))
      have hw0 : 0 < w := lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (div_pos hd_pos (by linarith)))
      have hnw : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]
      have hw_ε : w ≤ ε / 2 :=
        le_trans (min_le_right (min (r₁' / 2) (r₂' / 2)) _) (min_le_left (ε / 2) _)
      have hw_r1 : w ≤ r₁' / 2 :=
        le_trans (min_le_left _ (min (ε / 2) (‖d_val‖ / (2 * B)))) (min_le_left (r₁' / 2) (r₂' / 2))
      have hw_r2 : w ≤ r₂' / 2 :=
        le_trans (min_le_left _ (min (ε / 2) (‖d_val‖ / (2 * B)))) (min_le_right (r₁' / 2) (r₂' / 2))
      have hgw : g₁ (w : ℂ) = g₂ (w : ℂ) := hEq w hw0 (by linarith)
      have hb1 := hB₁' (w : ℂ) (by rw [hnw]; exact hw0)
        (by rw [hnw]; linarith)
        (by rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]
            exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ₁) (n + 1)
      have hb2 := hB₂' (w : ℂ) (by rw [hnw]; exact hw0)
        (by rw [hnw]; linarith)
        (by rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]
            exact lt_trans (div_pos Real.pi_pos (by positivity)) hδ₂) (n + 1)
      rw [hnw] at hb1 hb2
      have hprev : ∑ j ∈ Finset.range n, S₁.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j =
          ∑ j ∈ Finset.range n, S₂.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
      have hdiff : d_val * (w : ℂ) ^ n =
          ((w : ℂ) ^ (-N₀) * g₂ (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S₂.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j) -
          ((w : ℂ) ^ (-N₀) * g₁ (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S₁.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j) := by
        dsimp [d_val]; rw [hgw, Finset.sum_range_succ, Finset.sum_range_succ, hprev]; ring
      have hle : ‖d_val‖ * w ^ n ≤ (B * w) * w ^ n := by
        have h1 : ‖d_val‖ * w ^ n ≤ B * w ^ (n + 1) := by
          calc
            ‖d_val‖ * w ^ n = ‖d_val * (w : ℂ) ^ n‖ := by rw [norm_mul, norm_pow, hnw]
            _ ≤ ‖(w : ℂ) ^ (-N₀) * g₂ (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S₂.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j‖ +
                ‖(w : ℂ) ^ (-N₀) * g₁ (w : ℂ) - ∑ j ∈ Finset.range (n + 1), S₁.coeff (N₀ + (j : ℤ)) * (w : ℂ) ^ j‖ := by
                  rw [hdiff]; exact norm_sub_le _ _
            _ ≤ _ := by dsimp [B]; nlinarith [pow_pos hw0 (n + 1)]
        rw [pow_succ w n] at h1; linarith
      have hle2 := le_of_mul_le_mul_right hle (pow_pos hw0 n)
      have hwB : B * w ≤ ‖d_val‖ / 2 := by
        have hw_d : w ≤ ‖d_val‖ / (2 * B) :=
          le_trans (min_le_right (min (r₁' / 2) (r₂' / 2)) _) (min_le_right (ε / 2) _)
        have h2 := mul_le_mul_of_nonneg_left hw_d hB_pos.le
        rw [show B * (‖d_val‖ / (2 * B)) = ‖d_val‖ / 2 by field_simp [hB_pos.ne']] at h2
        exact h2
      linarith
  ext m
  by_cases hm : m < N₀
  · rw [hS₁' m hm, hS₂' m hm]
  · rw [show m = N₀ + ((Int.toNat (m - N₀) : ℕ) : ℤ) by omega]
    exact hstep (Int.toNat (m - N₀))

theorem hasSectorGevreyAsymp_const {k M : ℕ} (hk : 0 < k) (c : ℂ) :
    HasSectorGevreyAsymp k M (↑(fun _ : ℝ => c) : GermOneMinus) (HahnSeries.C c) := by
  refine ⟨1, Real.pi, ‖c‖ + 1, 1, 0, fun _ => c, zero_lt_one, ?_, by positivity, zero_lt_one,
    fun m hm => by rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt hm)],
    fun _ _ _ _ => differentiableAt_const c, rfl, fun z _ _ _ N => ?_⟩
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]; nlinarith [Real.pi_pos]
  · cases N with
    | zero => simp
    | succ N =>
      have hsum : ∑ n ∈ Finset.range (N + 1), (HahnSeries.C c).coeff (0 + (n : ℤ)) * z ^ n = c := by
        rw [Finset.sum_eq_single 0]
        · simp [HahnSeries.C_apply]
        · intro b _ hb
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) + (b : ℤ) ≠ 0), zero_mul]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim
      rw [neg_zero, zpow_zero, one_mul, hsum, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg zero_le_one _))
        (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg (norm_nonneg z) _)

theorem hasSectorGevreyAsymp_add {k M : ℕ} (hk : 0 < k) {f₁ f₂ : GermOneMinus}
    {S₁ S₂ : HahnSeries ℤ ℂ}
    (h1 : HasSectorGevreyAsymp k M f₁ S₁) (h2 : HasSectorGevreyAsymp k M f₂ S₂) :
    HasSectorGevreyAsymp k M (f₁ + f₂) (S₁ + S₂) := by
  rcases h1 with ⟨r₁, δ₁, C₁, A₁, N₁, g₁, hr₁, hδ₁, hC₁, hA₁, hS₁_low, hd₁, hf₁, hB₁⟩
  rcases h2 with ⟨r₂, δ₂, C₂, A₂, N₂, g₂, hr₂, hδ₂, hC₂, hA₂, hS₂_low, hd₂, hf₂, hB₂⟩
  let N₀ : ℤ := min N₁ N₂
  obtain ⟨r₁', C₁', A₁', hr₁', _, hC₁', hA₁', hS₁', hd₁', hB₁'⟩ :=
    hasSectorGevreyAsymp_shift_N₀ hk hr₁ hC₁ hA₁ (min_le_left N₁ N₂) hS₁_low hd₁ hB₁
  obtain ⟨r₂', C₂', A₂', hr₂', _, hC₂', hA₂', hS₂', hd₂', hB₂'⟩ :=
    hasSectorGevreyAsymp_shift_N₀ hk hr₂ hC₂ hA₂ (min_le_right N₁ N₂) hS₂_low hd₂ hB₂
  refine ⟨min r₁' r₂', min δ₁ δ₂, C₁' + C₂', max A₁' A₂', N₀, fun z => g₁ z + g₂ z,
    lt_min hr₁' hr₂', lt_min hδ₁ hδ₂, add_pos hC₁' hC₂',
    lt_of_lt_of_le hA₁' (le_max_left _ _),
    fun m hm => by rw [HahnSeries.coeff_add, hS₁' m hm, hS₂' m hm, add_zero],
    fun z hz0 hzr hza => (hd₁' z hz0 (lt_of_lt_of_le hzr (min_le_left _ _))
      (lt_of_lt_of_le hza (min_le_left _ _))).add
      (hd₂' z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf₁, hf₂]; rfl,
    fun z hz0 hzr hza N => ?_⟩
  have hb1 := hB₁' z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _)) N
  have hb2 := hB₂' z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _)) N
  have hsplit : z ^ (-N₀) * (g₁ z + g₂ z) - ∑ n ∈ Finset.range N, (S₁ + S₂).coeff (N₀ + (n : ℤ)) * z ^ n =
      (z ^ (-N₀) * g₁ z - ∑ n ∈ Finset.range N, S₁.coeff (N₀ + (n : ℤ)) * z ^ n) +
      (z ^ (-N₀) * g₂ z - ∑ n ∈ Finset.range N, S₂.coeff (N₀ + (n : ℤ)) * z ^ n) := by
    simp_rw [HahnSeries.coeff_add, add_mul, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have hgam_pos : 0 ≤ Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
    mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (norm_nonneg z) N)
  have hA1N : A₁' ^ N ≤ (max A₁' A₂') ^ N := pow_le_pow_left₀ hA₁'.le (le_max_left _ _) N
  have hA2N : A₂' ^ N ≤ (max A₁' A₂') ^ N := pow_le_pow_left₀ hA₂'.le (le_max_right _ _) N
  have hterm1 : C₁' * A₁' ^ N ≤ C₁' * (max A₁' A₂') ^ N := mul_le_mul_of_nonneg_left hA1N hC₁'.le
  have hterm2 : C₂' * A₂' ^ N ≤ C₂' * (max A₁' A₂') ^ N := mul_le_mul_of_nonneg_left hA2N hC₂'.le
  have hsumC : C₁' * A₁' ^ N + C₂' * A₂' ^ N ≤ (C₁' + C₂') * (max A₁' A₂') ^ N := by linarith
  calc
    ‖(z ^ (-N₀) * g₁ z - ∑ n ∈ Finset.range N, S₁.coeff (N₀ + (n : ℤ)) * z ^ n) +
     (z ^ (-N₀) * g₂ z - ∑ n ∈ Finset.range N, S₂.coeff (N₀ + (n : ℤ)) * z ^ n)‖
        ≤ C₁' * A₁' ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N +
          C₂' * A₂' ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
            le_trans (norm_add_le _ _) (add_le_add hb1 hb2)
    _ = (C₁' * A₁' ^ N + C₂' * A₂' ^ N) * (Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by ring
    _ ≤ ((C₁' + C₂') * (max A₁' A₂') ^ N) * (Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :=
          mul_le_mul_of_nonneg_right hsumC hgam_pos
    _ = (C₁' + C₂') * (max A₁' A₂') ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring

theorem hasSectorGevreyAsymp_neg {k M : ℕ} {f : GermOneMinus} {S : HahnSeries ℤ ℂ}
    (h : HasSectorGevreyAsymp k M f S) : HasSectorGevreyAsymp k M (-f) (-S) := by
  rcases h with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hSlow, hd, hf, hB⟩
  refine ⟨r₀, δ, C, A, N₀, fun z => -g z, hr₀, hδ, hC, hA,
    fun m hm => by simp [hSlow m hm], fun z hz0 hzr hza => (hd z hz0 hzr hza).neg,
    by rw [hf]; rfl, fun z hz0 hzr hza N => ?_⟩
  have hrew : z ^ (-N₀) * (-g z) - ∑ n ∈ Finset.range N, (-S).coeff (N₀ + (n : ℤ)) * z ^ n =
      -(z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n) := by
    simp only [HahnSeries.coeff_neg, neg_mul, Finset.sum_neg_distrib]; ring
  rw [hrew, norm_neg]
  exact hB z hz0 hzr hza N

private lemma cauchy_trunc_identity (h₁ h₂ z : ℂ) (a b : ℕ → ℂ) (N : ℕ) :
    h₁ * h₂ - ∑ n ∈ Finset.range N, (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * z ^ n =
      (h₁ - ∑ j ∈ Finset.range N, a j * z ^ j) * h₂ +
        ∑ j ∈ Finset.range N, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (N - j), b l * z ^ l) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => a j * z ^ j),
      Finset.sum_range_succ (f := fun j => (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (N + 1 - j), b l * z ^ l)),
      show N + 1 - N = 1 by omega, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    have hsplit : ∑ j ∈ Finset.range N, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (N + 1 - j), b l * z ^ l) =
        (∑ j ∈ Finset.range N, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (N - j), b l * z ^ l)) -
          ∑ j ∈ Finset.range N, a j * b (N - j) * z ^ N := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      rw [show N + 1 - j = (N - j) + 1 by omega, Finset.sum_range_succ]
      have hpow : z ^ j * z ^ (N - j) = z ^ N := by rw [← pow_add, Nat.add_sub_of_le hjN.le]
      linear_combination -(a j * b (N - j)) * hpow
    rw [hsplit, Finset.sum_range_succ (f := fun j => a j * b (N - j)), Nat.sub_self,
      add_mul, Finset.sum_mul]
    linear_combination ih

theorem hasSectorGevreyAsymp_mul {k M : ℕ} (hk : 0 < k) {f₁ f₂ : GermOneMinus}
    {S₁ S₂ : HahnSeries ℤ ℂ}
    (h1 : HasSectorGevreyAsymp k M f₁ S₁) (h2 : HasSectorGevreyAsymp k M f₂ S₂) :
    HasSectorGevreyAsymp k M (f₁ * f₂) (S₁ * S₂) := by
  rcases h1 with ⟨r₁, δ₁, C₁, A₁, N₁, g₁, hr₁, hδ₁, hC₁, hA₁, hS₁_low, hd₁, hf₁, hB₁⟩
  rcases h2 with ⟨r₂, δ₂, C₂, A₂, N₂, g₂, hr₂, hδ₂, hC₂, hA₂, hS₂_low, hd₂, hf₂, hB₂⟩
  have hprod_low : ∀ m : ℤ, m < N₁ + N₂ → (S₁ * S₂).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hp := Finset.mem_antidiagonal.mp hij
    by_cases h1lt : ij.1 < N₁
    · rw [hS₁_low ij.1 h1lt, zero_mul]
    · rw [hS₂_low ij.2 (by omega), mul_zero]
  have hprod_coeff : ∀ n : ℕ, (S₁ * S₂).coeff (N₁ + N₂ + (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), S₁.coeff (N₁ + (j : ℤ)) * S₂.coeff (N₂ + ((n - j : ℕ) : ℤ)) := fun n => by
    rw [HahnSeries.coeff_mul]
    let Bset : Finset (ℤ × ℤ) := (Finset.range (n + 1)).image fun j : ℕ =>
      (N₁ + (j : ℤ), N₂ + ((n - j : ℕ) : ℤ))
    have hsub : Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)) ⊆ Bset := by
      intro ij hij
      have hp := Finset.mem_antidiagonal.mp hij
      have h1ge : N₁ ≤ ij.1 := by by_contra hlt; exact hp.1 (hS₁_low ij.1 (lt_of_not_ge hlt))
      have h2ge : N₂ ≤ ij.2 := by by_contra hlt; exact hp.2.1 (hS₂_low ij.2 (lt_of_not_ge hlt))
      refine Finset.mem_image.mpr ⟨Int.toNat (ij.1 - N₁), Finset.mem_range.mpr (by omega), ?_⟩
      ext <;> dsimp <;> omega
    have hsum_eq : ∑ ij ∈ Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)),
        S₁.coeff ij.1 * S₂.coeff ij.2 = ∑ ij ∈ Bset, S₁.coeff ij.1 * S₂.coeff ij.2 := by
      refine Finset.sum_subset hsub fun ij hij hnot => ?_
      rcases Finset.mem_image.mp hij with ⟨j, hj, rfl⟩
      have hsum : (N₁ + (j : ℤ)) + (N₂ + ((n - j : ℕ) : ℤ)) = N₁ + N₂ + (n : ℤ) := by
        have := Finset.mem_range.mp hj; omega
      by_contra hne
      exact hnot (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, hsum⟩)
    rw [hsum_eq, Finset.sum_image]
    intro j₁ _ j₂ _ h12
    have hfst := congrArg Prod.fst h12
    dsimp at hfst; omega
  have ha_bd := hasSectorGevreyAsymp_coeff_bound hk hr₁ hδ₁ hC₁ hA₁ hB₁
  refine ⟨min r₁ r₂, min δ₁ δ₂, C₁ * C₂, 2 * max A₁ A₂, N₁ + N₂, fun z => g₁ z * g₂ z,
    lt_min hr₁ hr₂, lt_min hδ₁ hδ₂, mul_pos hC₁ hC₂, by positivity, hprod_low,
    fun z hz0 hzr hza => (hd₁ z hz0 (lt_of_lt_of_le hzr (min_le_left _ _))
      (lt_of_lt_of_le hza (min_le_left _ _))).mul
      (hd₂ z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf₁, hf₂]; rfl,
    fun z hz0 hzr hza N => ?_⟩
  have hzr₁ := lt_of_lt_of_le hzr (min_le_left _ _)
  have hzr₂ := lt_of_lt_of_le hzr (min_le_right _ _)
  have hza₁ := lt_of_lt_of_le hza (min_le_left _ _)
  have hza₂ := lt_of_lt_of_le hza (min_le_right _ _)
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hfac : z ^ (-(N₁ + N₂)) * (g₁ z * g₂ z) = (z ^ (-N₁) * g₁ z) * (z ^ (-N₂) * g₂ z) := by
    rw [neg_add, zpow_add₀ hz_ne]; ring
  rw [hfac]
  simp_rw [hprod_coeff]
  rw [cauchy_trunc_identity (z ^ (-N₁) * g₁ z) (z ^ (-N₂) * g₂ z) z
    (fun j => S₁.coeff (N₁ + (j : ℤ))) (fun l => S₂.coeff (N₂ + (l : ℤ))) N]
  have hA := le_max_left A₁ A₂
  have hA' := le_max_right A₁ A₂
  have hA_pos : 0 < max A₁ A₂ := lt_of_lt_of_le hA₁ hA
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht0 : ‖(z ^ (-N₁) * g₁ z - ∑ j ∈ Finset.range N, S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
      (z ^ (-N₂) * g₂ z)‖ ≤
      C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by
    rw [norm_mul]
    have hb1 := hB₁ z hz0 hzr₁ hza₁ N
    have hb20 : ‖z ^ (-N₂) * g₂ z‖ ≤ C₂ := by simpa using hB₂ z hz0 hzr₂ hza₂ 0
    have hA1N : A₁ ^ N ≤ (max A₁ A₂) ^ N := pow_le_pow_left₀ hA₁.le hA N
    have hgam_z : 0 ≤ Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
      mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (norm_nonneg z) N)
    calc
      _ ≤ (C₁ * A₁ ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) * C₂ :=
        mul_le_mul hb1 hb20 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂ * (Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N)) * A₁ ^ N := by ring
      _ ≤ (C₁ * C₂ * (Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N)) * (max A₁ A₂) ^ N :=
        mul_le_mul_of_nonneg_left hA1N (mul_nonneg (mul_pos hC₁ hC₂).le hgam_z)
      _ = C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by ring
  have htsum : ‖∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
      (z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l)‖ ≤
      (N : ℝ) * (C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ j ∈ Finset.range N,
        ‖(S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
          (z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l)‖ ≤
          C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := fun j hj => by
      have hjN : j < N := Finset.mem_range.mp hj
      rw [norm_mul, norm_mul, norm_pow]
      have h1j := ha_bd j
      have h2j := hB₂ z hz0 hzr₂ hza₂ (N - j)
      have hgam_mul := gamma_one_add_mul_le (div_nonneg (Nat.cast_nonneg j) hk_pos.le)
        (div_nonneg (Nat.cast_nonneg (N - j)) hk_pos.le)
      have hgam_arg : (j : ℝ) / (k : ℝ) + ((N - j : ℕ) : ℝ) / (k : ℝ) = (N : ℝ) / (k : ℝ) := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hjN.le]
      rw [hgam_arg] at hgam_mul
      have hApow : A₁ ^ j * A₂ ^ (N - j) ≤ (max A₁ A₂) ^ N := by
        calc
          A₁ ^ j * A₂ ^ (N - j) ≤ (max A₁ A₂) ^ j * (max A₁ A₂) ^ (N - j) :=
            mul_le_mul (pow_le_pow_left₀ hA₁.le hA j) (pow_le_pow_left₀ hA₂.le hA' _) (by positivity) (by positivity)
          _ = (max A₁ A₂) ^ N := by rw [← pow_add, Nat.add_sub_of_le hjN.le]
      have hzpow : ‖z‖ ^ j * ‖z‖ ^ (N - j) = ‖z‖ ^ N := by rw [← pow_add, Nat.add_sub_of_le hjN.le]
      have h12 := mul_le_mul (mul_le_mul_of_nonneg_right h1j (pow_nonneg (norm_nonneg z) j)) h2j
        (norm_nonneg _) (by positivity)
      have hcomb : (A₁ ^ j * A₂ ^ (N - j)) *
          (Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ))) ≤
          (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) :=
        mul_le_mul hApow hgam_mul (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
          (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg hA_pos.le N)
      have hcomb2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (mul_pos hC₁ hC₂).le)
        (pow_nonneg (norm_nonneg z) N)
      calc
        ‖S₁.coeff (N₁ + (j : ℤ))‖ * ‖z‖ ^ j *
            ‖z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l‖
            ≤ C₁ * A₁ ^ j * Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * ‖z‖ ^ j *
              (C₂ * A₂ ^ (N - j) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ)) * ‖z‖ ^ (N - j)) := h12
        _ = C₁ * C₂ * ((A₁ ^ j * A₂ ^ (N - j)) *
              (Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ)))) *
              (‖z‖ ^ j * ‖z‖ ^ (N - j)) := by ring
        _ = C₁ * C₂ * ((A₁ ^ j * A₂ ^ (N - j)) *
              (Real.Gamma (1 + (j : ℝ) / (k : ℝ)) * Real.Gamma (1 + ((N - j : ℕ) : ℝ) / (k : ℝ)))) *
              ‖z‖ ^ N := by rw [hzpow]
        _ ≤ C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by linarith
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have h1N : (1 : ℝ) + (N : ℝ) ≤ (2 : ℝ) ^ N := by
    have : 1 + N ≤ 2 ^ N := by
      have := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N)); omega
    exact_mod_cast this
  have hpow2 : (2 * max A₁ A₂) ^ N = (2 : ℝ) ^ N * (max A₁ A₂) ^ N := mul_pow 2 (max A₁ A₂) N
  have hnonneg : 0 ≤ C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hC₁ hC₂).le (pow_nonneg hA_pos.le N))
      (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg (norm_nonneg z) N)
  calc
    ‖_ + _‖ ≤ C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N +
        (N : ℝ) * (C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :=
          le_trans (norm_add_le _ _) (add_le_add ht0 htsum)
    _ = (1 + (N : ℝ)) * (C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) := by ring
    _ ≤ (2 : ℝ) ^ N * (C₁ * C₂ * (max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N) :=
          mul_le_mul_of_nonneg_right h1N hnonneg
    _ = C₁ * C₂ * (2 * max A₁ A₂) ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N := by rw [hpow2]; ring

/-- Every polynomial `Q ∈ ℂ[X]` (evaluated at `q = exp(-w^M)`) satisfies `HasSectorGevreyAsymp k M`
for EVERY `k ≥ 1` and `M ≥ 1` (paper Section 3.1, convergent Laurent germs). -/
theorem hasSectorGevreyAsymp_X {k M : ℕ} (hk : 0 < k) (hM : 0 < M) :
    ∃ SX : HahnSeries ℤ ℂ, HasSectorGevreyAsymp k M (polyToGermOneMinus Polynomial.X) SX := by
  let pX : PowerSeries ℂ := PowerSeries.mk fun n =>
    if M ∣ n then ((-1 : ℂ) ^ (n / M)) / ((n / M).factorial : ℂ) else 0
  let SX : HahnSeries ℤ ℂ := HahnSeries.ofPowerSeries ℤ ℂ pX
  refine ⟨SX, 1, Real.pi, Real.exp 2, 1, 0, fun z => Complex.exp (-(z ^ M)), zero_lt_one, ?_,
    Real.exp_pos 2, zero_lt_one, ?_, fun z _ _ _ => (differentiableAt_pow M).neg.cexp, ?_,
    fun z _ hzr _ N => ?_⟩
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]; nlinarith [Real.pi_pos]
  · intro m hm
    show (HahnSeries.ofPowerSeries ℤ ℂ pX).coeff m = 0
    rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨n, hn⟩; change (n : ℤ) = m at hn; omega)
  · refine Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    have hpow : (((-Real.log t) ^ ((1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) ^ M = ((-Real.log t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le,
        show (1 : ℝ) / (M : ℝ) * (M : ℝ) = 1 by field_simp [hMpos.ne'], Real.rpow_one]
    simp only [Polynomial.eval_X]
    rw [hpow, ← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log ht.1]
  · have hz_le1 : ‖z‖ ≤ 1 := le_of_lt hzr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hgam : Real.exp (-1) ≤ Real.Gamma (1 + (N : ℝ) / (k : ℝ)) :=
      gamma_one_add_ge_exp_neg_one (div_nonneg (Nat.cast_nonneg N) hk_pos.le)
    rw [neg_zero, zpow_zero, one_mul, one_pow, mul_one]
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_div, add_zero,
        Real.Gamma_one, pow_zero, mul_one]
      rw [Complex.norm_exp]
      have hre : (-(z ^ M)).re ≤ 1 := by
        calc (-(z ^ M)).re ≤ ‖-(z ^ M)‖ := Complex.re_le_norm _
          _ = ‖z‖ ^ M := by rw [norm_neg, norm_pow]
          _ ≤ 1 ^ M := pow_le_pow_left₀ (norm_nonneg z) hz_le1 M
          _ = 1 := one_pow M
      exact le_trans (Real.exp_le_exp.mpr hre) (Real.exp_le_exp.mpr (by norm_num))
    | succ N =>
      let J : ℕ := N / M + 1
      have hJpos : 0 < J := Nat.succ_pos _
      have hMJ : N + 1 ≤ M * J := by
        dsimp [J]; rw [mul_add, mul_one, mul_comm M (N / M)]
        have := Nat.lt_div_mul_add hM (a := N); omega
      have hsum_eq : ∑ n ∈ Finset.range (N + 1), SX.coeff (0 + (n : ℤ)) * z ^ n =
          ∑ m ∈ Finset.range J, (-(z ^ M)) ^ m / (m.factorial : ℂ) := by
        let Bset : Finset ℕ := (Finset.range J).image (fun m => M * m)
        have hsub : Bset ⊆ Finset.range (N + 1) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm ⊢
          have hmle : m ≤ N / M := by dsimp [J] at hm; omega
          have hmul : M * m ≤ M * (N / M) := Nat.mul_le_mul_left M hmle
          have hdiv : M * (N / M) ≤ N := Nat.mul_div_le N M
          omega
        have h1 : ∑ n ∈ Finset.range (N + 1), SX.coeff (0 + (n : ℤ)) * z ^ n =
            ∑ n ∈ Bset, SX.coeff (0 + (n : ℤ)) * z ^ n := by
          symm
          refine Finset.sum_subset hsub fun n hn hnot => ?_
          rw [zero_add]
          have hcoeff : SX.coeff (n : ℤ) = PowerSeries.coeff n pX :=
            HahnSeries.ofPowerSeries_apply_coeff pX n
          rw [hcoeff, PowerSeries.coeff_mk]
          by_cases hdvd : M ∣ n
          · exfalso; apply hnot
            rcases hdvd with ⟨m, rfl⟩
            refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩
            have hlt : M * m < N + 1 := Finset.mem_range.mp hn
            have hmle : m ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; omega)
            dsimp [J]; omega
          · simp [hdvd]
        rw [h1, Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hM h)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [zero_add, show SX.coeff ((M * m : ℕ) : ℤ) = PowerSeries.coeff (M * m) pX from
          HahnSeries.ofPowerSeries_apply_coeff pX (M * m), PowerSeries.coeff_mk]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hM]
        rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, show (-1 : ℂ) * z ^ M = -(z ^ M) by ring]
      rw [hsum_eq]
      have hxle : ‖-(z ^ M)‖ ≤ 1 := by
        rw [norm_neg, norm_pow]; exact le_trans (pow_le_pow_left₀ (norm_nonneg z) hz_le1 M) (one_pow M).le
      have hbd := Complex.exp_bound hxle hJpos
      have hfac_le : ((J.succ : ℝ) * ((J.factorial : ℝ) * (J : ℝ))⁻¹) ≤ 2 := by
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJpos
        have hJf : (1 : ℝ) ≤ (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
        rw [mul_inv_le_iff₀ (by positivity)]
        push_cast; nlinarith
      have hpow_le : ‖-(z ^ M)‖ ^ J ≤ ‖z‖ ^ (N + 1) := by
        rw [norm_neg, norm_pow, ← pow_mul]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz_le1 hMJ
      have h2le : (2 : ℝ) ≤ Real.exp 2 * Real.Gamma (1 + ((N + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : Real.exp 1 ≤ Real.exp 2 * Real.exp (-1) := by
          rw [← Real.exp_add]; norm_num
        exact le_trans h2e (le_trans h1 (mul_le_mul_of_nonneg_left hgam (Real.exp_pos 2).le))
      calc
        ‖Complex.exp (-(z ^ M)) - ∑ m ∈ Finset.range J, (-(z ^ M)) ^ m / (m.factorial : ℂ)‖
            ≤ ‖-(z ^ M)‖ ^ J * ((J.succ : ℝ) * ((J.factorial : ℝ) * (J : ℝ))⁻¹) := hbd
        _ ≤ ‖z‖ ^ (N + 1) * 2 :=
            mul_le_mul hpow_le hfac_le (by positivity) (pow_nonneg (norm_nonneg z) _)
        _ ≤ Real.exp 2 * Real.Gamma (1 + ((N + 1 : ℕ) : ℝ) / (k : ℝ)) * ‖z‖ ^ (N + 1) := by
            nlinarith [pow_nonneg (norm_nonneg z) (N + 1)]

theorem hasSectorGevreyAsymp_poly {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (Q : ℂ[X]) :
    ∃ SQ : HahnSeries ℤ ℂ, HasSectorGevreyAsymp k M (polyToGermOneMinus Q) SQ := by
  induction Q using Polynomial.induction_on with
  | C a =>
    refine ⟨HahnSeries.C a, ?_⟩
    have hC : polyToGermOneMinus (Polynomial.C a) = (↑(fun _ : ℝ => a) : GermOneMinus) :=
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
    rw [hC]; exact hasSectorGevreyAsymp_const (M := M) hk a
  | add p q ihp ihq =>
    rcases ihp with ⟨Sp, hp⟩; rcases ihq with ⟨Sq, hq⟩
    exact ⟨Sp + Sq, by rw [map_add]; exact hasSectorGevreyAsymp_add hk hp hq⟩
  | monomial n a ih =>
    rcases ih with ⟨Sp, hp⟩
    rcases hasSectorGevreyAsymp_X hk hM with ⟨SX, hX⟩
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ]; ring
    exact ⟨Sp * SX, by rw [hmul, map_mul]; exact hasSectorGevreyAsymp_mul hk hp hX⟩


end ChowlaChowla
