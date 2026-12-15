/-
  ChowlaAmplitudeField.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Discharge of Stage-2 Obligation A (`AnalyticRateExpansionUniqueness`,
  paper Section 3.4).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.

  Architecture:
  - **Stage-1 Import (transitive via `ChowlaMultisummation` → `ChowlaChowlaDiffIndep`):**
    Imports `hahnMapRingHom`, `hahnMapRingHom_coeff`, `piSingleAddHom`, `liftCoordSeries`,
    `ratFuncToGermOneMinus`, `ratFuncToGermOneMinus_algebraMap`, `HasExactRateExpansion`,
    `RateExpansionSystem`, and `AnalyticRateExpansionUniqueness` directly from `ChowlaChowlaDiffIndep`.
  - **Section 4:** Common ramification `M`, strictly ordered levels `k_ord`, `IsMultiLevelRat`,
    `HasSectorPoincareAsymp` (uniform angle `> π/(2M)`), common amplitude domain `R_alg`,
    fraction field `L := FractionRing R_alg`, and `build_amplitude_field`.
  - **Section 5:** Generic tilt angle `exists_generic_angle`, finite step-by-step lexicographic
    minimum & strict gaps `exists_lex_min_and_gaps`, exact multi-scale product expansion
    `finset_prod_liftCoordSeries_coeff_clean`, multi-scale tail domination, and
    **`theorem analyticRateExpansionUniqueness_proved`**.
-/

import ChowlaMultisummation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Topology
open MeasureTheory

noncomputable section

namespace ChowlaChowla

/-!
## Section 4: Common Multi-Level Amplitude Field `L` & Uniform-Angle Tilted-Ray Lower Bounds
-/

/-- Predicate characterizing germs in the multi-level rational amplitude algebra at strictly
increasing levels `k_ord : Fin s → ℕ` in common ramified variable `w = (-log t)^(1/M)`. -/
def IsMultiLevelRat (M s : ℕ) (k_ord : Fin s → ℕ) (g : GermOneMinus) : Prop :=
  ∃ (denom : Fin s → GermOneMinus) (S_den : Fin s → HahnSeries ℤ ℂ),
    (∀ j, HasSectorGevreyAsymp (k_ord j) M (denom j) (S_den j) ∧ S_den j ≠ 0) ∧
    ∃ (m : ℕ) (fac : Fin m → Fin s → GermOneMinus) (S_fac : Fin m → Fin s → HahnSeries ℤ ℂ),
      (∀ i j, HasSectorGevreyAsymp (k_ord j) M (fac i j) (S_fac i j)) ∧
      g * (∏ j : Fin s, denom j) = ∑ i : Fin m, ∏ j : Fin s, fac i j

/-- Ordinary Poincaré sectorial asymptotic bound with uniform half-opening `δ > π / (2 * M)`. -/
def HasSectorPoincareAsymp (M : ℕ) (f : GermOneMinus) (S : HahnSeries ℤ ℂ) : Prop :=
  ∃ (r₀ δ : ℝ) (N₀ : ℤ) (g : ℂ → ℂ),
    0 < r₀ ∧ Real.pi / (2 * (M : ℝ)) < δ ∧
    (∀ m : ℤ, m < N₀ → S.coeff m = 0) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → DifferentiableAt ℂ g z) ∧
    f = (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
    (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ →
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤ C_N * ‖z‖ ^ N)

private lemma hasSectorPoincareAsymp_of_gevrey {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    {f : GermOneMinus} {S : HahnSeries ℤ ℂ} (h : HasSectorGevreyAsymp k M f S) :
    HasSectorPoincareAsymp M f S := by
  rcases h with ⟨r₀, δ, C, A, N₀, g, hr₀, hδ, hC, hA, hSl, hd, hf, hB⟩
  have hδM : Real.pi / (2 * (M : ℝ)) < δ := by
    have hle : Real.pi / (2 * (M : ℝ)) ≤ Real.pi / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by have hkM' : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkM; linarith)
    exact lt_of_le_of_lt hle hδ
  refine ⟨r₀, δ, N₀, g, hr₀, hδM, hSl, hd, hf, fun N => ?_⟩
  exact ⟨C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)),
    mul_nonneg (mul_nonneg hC.le (pow_nonneg hA.le N)) (Real.Gamma_pos_of_pos (by positivity)).le,
    fun z hz0 hzr hza => hB z hz0 hzr hza N⟩

private lemma hasSectorPoincareAsymp_shift_N₀ {S : HahnSeries ℤ ℂ}
    {r₀ δ : ℝ} {N₀ N₁ : ℤ} {g : ℂ → ℂ} (hr₀ : 0 < r₀) (hN : N₁ ≤ N₀)
    (hSl : ∀ m : ℤ, m < N₀ → S.coeff m = 0)
    (hP : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ →
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤ C_N * ‖z‖ ^ N) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
      (∀ m : ℤ, m < N₁ → S.coeff m = 0) ∧
      (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ →
        ‖z ^ (-N₁) * g z - ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n‖ ≤ C_N * ‖z‖ ^ N) := by
  let d_s : ℕ := Int.toNat (N₀ - N₁)
  have hd_eq : (d_s : ℤ) = N₀ - N₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, min_le_left _ _, fun m hm => hSl m (lt_of_lt_of_le hm hN), fun N => ?_⟩
  by_cases hNd : N ≤ d_s
  · obtain ⟨C0, hC0, hb0⟩ := hP 0
    refine ⟨C0, hC0, fun z hz0 hzr hza => ?_⟩
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hzr (min_le_right _ _))
    have hsum0 : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [hSl _ (by have := Finset.mem_range.mp hn; omega), zero_mul]
    rw [hsum0, sub_zero]
    have hfac : z ^ (-N₁) * g z = z ^ d_s * (z ^ (-N₀) * g z) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 2; omega
    rw [hfac, norm_mul, norm_pow]
    have h0 := hb0 z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h0
    have hpow : ‖z‖ ^ d_s ≤ ‖z‖ ^ N := pow_le_pow_of_le_one (norm_nonneg z) hz1 hNd
    exact le_trans (mul_le_mul hpow h0 (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)) (by linarith)
  · let m : ℕ := N - d_s
    have hNm : N = d_s + m := by dsimp [m]; omega
    obtain ⟨Cm, hCm, hbm⟩ := hP m
    refine ⟨Cm, hCm, fun z hz0 hzr hza => ?_⟩
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
    have hsum_eq : ∑ n ∈ Finset.range N, S.coeff (N₁ + (n : ℤ)) * z ^ n =
        z ^ d_s * ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j := by
      rw [hNm, Finset.sum_range_add, Finset.mul_sum]
      have hleft : ∑ j ∈ Finset.range d_s, S.coeff (N₁ + (j : ℤ)) * z ^ j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hSl _ (by have := Finset.mem_range.mp hj; omega), zero_mul]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show N₁ + ((d_s + j : ℕ) : ℤ) = N₀ + (j : ℤ) by push_cast; omega, pow_add]; ring
    rw [hsum_eq]
    have hfac : z ^ (-N₁) * g z - z ^ d_s * ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j =
        z ^ d_s * (z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j) := by
      rw [mul_sub, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz_ne]; congr 3; omega
    rw [hfac, norm_mul, norm_pow]
    have hm := hbm z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza
    calc ‖z‖ ^ d_s * ‖z ^ (-N₀) * g z - ∑ j ∈ Finset.range m, S.coeff (N₀ + (j : ℤ)) * z ^ j‖
        ≤ ‖z‖ ^ d_s * (Cm * ‖z‖ ^ m) := mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg z) _)
      _ = Cm * ‖z‖ ^ N := by rw [hNm, pow_add]; ring

private lemma hasSectorGevreyAsymp_one {k M : ℕ} (hk : 0 < k) :
    HasSectorGevreyAsymp k M 1 1 := by
  have h1g : (↑(fun _ : ℝ => (1 : ℂ)) : GermOneMinus) = (1 : GermOneMinus) :=
    Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  have h1s : (HahnSeries.C (1 : ℂ) : HahnSeries ℤ ℂ) = 1 := map_one HahnSeries.C
  rw [← h1g, ← h1s]; exact hasSectorGevreyAsymp_const hk (1 : ℂ)

private lemma hasSectorPoincareAsymp_const {M : ℕ} (hM : 0 < M) (c : ℂ) :
    HasSectorPoincareAsymp M (↑(fun _ : ℝ => c) : GermOneMinus) (HahnSeries.C c) :=
  hasSectorPoincareAsymp_of_gevrey zero_lt_one hM (hasSectorGevreyAsymp_const zero_lt_one c)

private lemma hasSectorPoincareAsymp_one {M : ℕ} (hM : 0 < M) :
    HasSectorPoincareAsymp M 1 1 :=
  hasSectorPoincareAsymp_of_gevrey zero_lt_one hM (hasSectorGevreyAsymp_one zero_lt_one)

private lemma hasSectorPoincareAsymp_zero {M : ℕ} (hM : 0 < M) :
    HasSectorPoincareAsymp M 0 0 := by
  have h0g : (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus) = (0 : GermOneMinus) :=
    Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  have h0s : (HahnSeries.C (0 : ℂ) : HahnSeries ℤ ℂ) = 0 := map_zero HahnSeries.C
  rw [← h0g, ← h0s]; exact hasSectorPoincareAsymp_const hM (0 : ℂ)

private lemma hasSectorPoincareAsymp_add {M : ℕ} {f₁ f₂ : GermOneMinus} {S₁ S₂ : HahnSeries ℤ ℂ}
    (h1 : HasSectorPoincareAsymp M f₁ S₁) (h2 : HasSectorPoincareAsymp M f₂ S₂) :
    HasSectorPoincareAsymp M (f₁ + f₂) (S₁ + S₂) := by
  rcases h1 with ⟨r₁, δ₁, N₁, g₁, hr₁, hδ₁, hSl₁, hd₁, hf₁, hP₁⟩
  rcases h2 with ⟨r₂, δ₂, N₂, g₂, hr₂, hδ₂, hSl₂, hd₂, hf₂, hP₂⟩
  let N₀ : ℤ := min N₁ N₂
  obtain ⟨r₁', hr₁', hr₁'le, hSl₁', hP₁'⟩ := hasSectorPoincareAsymp_shift_N₀ hr₁ (min_le_left _ _) hSl₁ hP₁
  obtain ⟨r₂', hr₂', hr₂'le, hSl₂', hP₂'⟩ := hasSectorPoincareAsymp_shift_N₀ hr₂ (min_le_right _ _) hSl₂ hP₂
  refine ⟨min r₁' r₂', min δ₁ δ₂, N₀, fun z => g₁ z + g₂ z, lt_min hr₁' hr₂', lt_min hδ₁ hδ₂,
    fun m hm => by rw [HahnSeries.coeff_add, hSl₁' m hm, hSl₂' m hm, add_zero],
    fun z hz0 hzr hza => (hd₁ z hz0 (lt_of_lt_of_le (lt_of_lt_of_le hzr (min_le_left _ _)) hr₁'le)
      (lt_of_lt_of_le hza (min_le_left _ _))).add
      (hd₂ z hz0 (lt_of_lt_of_le (lt_of_lt_of_le hzr (min_le_right _ _)) hr₂'le)
        (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf₁, hf₂]; rfl, fun N => ?_⟩
  obtain ⟨C1, hC1, hb1⟩ := hP₁' N
  obtain ⟨C2, hC2, hb2⟩ := hP₂' N
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun z hz0 hzr hza => ?_⟩
  have hsplit : z ^ (-N₀) * (g₁ z + g₂ z) - ∑ n ∈ Finset.range N, (S₁ + S₂).coeff (N₀ + (n : ℤ)) * z ^ n =
      (z ^ (-N₀) * g₁ z - ∑ n ∈ Finset.range N, S₁.coeff (N₀ + (n : ℤ)) * z ^ n) +
      (z ^ (-N₀) * g₂ z - ∑ n ∈ Finset.range N, S₂.coeff (N₀ + (n : ℤ)) * z ^ n) := by
    simp_rw [HahnSeries.coeff_add, add_mul, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have h1z := hb1 z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))
  have h2z := hb2 z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))
  linarith [norm_add_le (z ^ (-N₀) * g₁ z - ∑ n ∈ Finset.range N, S₁.coeff (N₀ + (n : ℤ)) * z ^ n)
    (z ^ (-N₀) * g₂ z - ∑ n ∈ Finset.range N, S₂.coeff (N₀ + (n : ℤ)) * z ^ n)]

private lemma hasSectorPoincareAsymp_mul {M : ℕ} {f₁ f₂ : GermOneMinus} {S₁ S₂ : HahnSeries ℤ ℂ}
    (h1 : HasSectorPoincareAsymp M f₁ S₁) (h2 : HasSectorPoincareAsymp M f₂ S₂) :
    HasSectorPoincareAsymp M (f₁ * f₂) (S₁ * S₂) := by
  rcases h1 with ⟨r₁, δ₁, N₁, g₁, hr₁, hδ₁, hSl₁, hd₁, hf₁, hP₁⟩
  rcases h2 with ⟨r₂, δ₂, N₂, g₂, hr₂, hδ₂, hSl₂, hd₂, hf₂, hP₂⟩
  have hprod_low : ∀ m : ℤ, m < N₁ + N₂ → (S₁ * S₂).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hp := Finset.mem_antidiagonal.mp hij
    by_cases h1lt : ij.1 < N₁
    · rw [hSl₁ ij.1 h1lt, zero_mul]
    · rw [hSl₂ ij.2 (by omega), mul_zero]
  have hprod_coeff : ∀ n : ℕ, (S₁ * S₂).coeff (N₁ + N₂ + (n : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), S₁.coeff (N₁ + (j : ℤ)) * S₂.coeff (N₂ + ((n - j : ℕ) : ℤ)) := fun n => by
    rw [HahnSeries.coeff_mul]
    let Bset : Finset (ℤ × ℤ) := (Finset.range (n + 1)).image fun j : ℕ =>
      (N₁ + (j : ℤ), N₂ + ((n - j : ℕ) : ℤ))
    have hsub : Finset.antidiagonal S₁.isPWO_support S₂.isPWO_support (N₁ + N₂ + (n : ℤ)) ⊆ Bset := by
      intro ij hij
      have hp := Finset.mem_antidiagonal.mp hij
      have h1ge : N₁ ≤ ij.1 := by by_contra hlt; exact hp.1 (hSl₁ ij.1 (lt_of_not_ge hlt))
      have h2ge : N₂ ≤ ij.2 := by by_contra hlt; exact hp.2.1 (hSl₂ ij.2 (lt_of_not_ge hlt))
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
    intro j₁ _ j₂ _ h12; have := congrArg Prod.fst h12; dsimp at this; omega
  refine ⟨min r₁ r₂, min δ₁ δ₂, N₁ + N₂, fun z => g₁ z * g₂ z, lt_min hr₁ hr₂, lt_min hδ₁ hδ₂, hprod_low,
    fun z hz0 hzr hza => (hd₁ z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))).mul
      (hd₂ z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))),
    by rw [hf₁, hf₂]; rfl, fun N => ?_⟩
  obtain ⟨C1N, hC1N, hb1N⟩ := hP₁ N
  obtain ⟨C20, hC20, hb20⟩ := hP₂ 0
  choose C2_of hC2_nn hb2_of using hP₂
  let C_tot : ℝ := C1N * C20 + ∑ j ∈ Finset.range N, ‖S₁.coeff (N₁ + (j : ℤ))‖ * C2_of (N - j)
  refine ⟨C_tot, add_nonneg (mul_nonneg hC1N hC20) (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hC2_nn _)),
    fun z hz0 hzr hza => ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hzr₁ := lt_of_lt_of_le hzr (min_le_left _ _)
  have hzr₂ := lt_of_lt_of_le hzr (min_le_right _ _)
  have hza₁ := lt_of_lt_of_le hza (min_le_left _ _)
  have hza₂ := lt_of_lt_of_le hza (min_le_right _ _)
  have hfac : z ^ (-(N₁ + N₂)) * (g₁ z * g₂ z) = (z ^ (-N₁) * g₁ z) * (z ^ (-N₂) * g₂ z) := by
    rw [neg_add, zpow_add₀ hz_ne]; ring
  rw [hfac]; simp_rw [hprod_coeff]
  have hid : ∀ (h₁ h₂ : ℂ) (a b : ℕ → ℂ) (K : ℕ),
      h₁ * h₂ - ∑ n ∈ Finset.range K, (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * z ^ n =
        (h₁ - ∑ j ∈ Finset.range K, a j * z ^ j) * h₂ +
          ∑ j ∈ Finset.range K, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (K - j), b l * z ^ l) := by
    intro h₁ h₂ a b K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => a j * z ^ j),
        Finset.sum_range_succ (f := fun j => (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (K + 1 - j), b l * z ^ l)),
        show K + 1 - K = 1 by omega, Finset.sum_range_one, pow_zero, mul_one]
      have hsplit : ∑ j ∈ Finset.range K, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (K + 1 - j), b l * z ^ l) =
          (∑ j ∈ Finset.range K, (a j * z ^ j) * (h₂ - ∑ l ∈ Finset.range (K - j), b l * z ^ l)) -
            ∑ j ∈ Finset.range K, a j * b (K - j) * z ^ K := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjK : j < K := Finset.mem_range.mp hj
        rw [show K + 1 - j = (K - j) + 1 by omega, Finset.sum_range_succ]
        have hpow : z ^ j * z ^ (K - j) = z ^ K := by rw [← pow_add, Nat.add_sub_of_le hjK.le]
        linear_combination -(a j * b (K - j)) * hpow
      rw [hsplit, Finset.sum_range_succ (f := fun j => a j * b (K - j)), Nat.sub_self, add_mul, Finset.sum_mul]
      linear_combination ih
  rw [hid (z ^ (-N₁) * g₁ z) (z ^ (-N₂) * g₂ z) (fun j => S₁.coeff (N₁ + (j : ℤ))) (fun l => S₂.coeff (N₂ + (l : ℤ))) N]
  have h1b := hb1N z hz0 hzr₁ hza₁
  have h2b0 : ‖z ^ (-N₂) * g₂ z‖ ≤ C20 := by simpa using hb20 z hz0 hzr₂ hza₂
  have ht0 : ‖(z ^ (-N₁) * g₁ z - ∑ j ∈ Finset.range N, S₁.coeff (N₁ + (j : ℤ)) * z ^ j) * (z ^ (-N₂) * g₂ z)‖ ≤
      C1N * C20 * ‖z‖ ^ N := by
    rw [norm_mul]; have hmul := mul_le_mul h1b h2b0 (norm_nonneg _) (by positivity); linarith
  have hts : ‖∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
      (z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l)‖ ≤
      (∑ j ∈ Finset.range N, ‖S₁.coeff (N₁ + (j : ℤ))‖ * C2_of (N - j)) * ‖z‖ ^ N := by
    rw [Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hjN : j < N := Finset.mem_range.mp hj
    rw [norm_mul, norm_mul, norm_pow]
    have h2j := hb2_of (N - j) z hz0 hzr₂ hza₂
    have hpow : ‖z‖ ^ j * ‖z‖ ^ (N - j) = ‖z‖ ^ N := by rw [← pow_add, Nat.add_sub_of_le hjN.le]
    have hmul := mul_le_mul_of_nonneg_left h2j
      (mul_nonneg (norm_nonneg (S₁.coeff (N₁ + (j : ℤ)))) (pow_nonneg (norm_nonneg z) j))
    calc ‖S₁.coeff (N₁ + (j : ℤ))‖ * ‖z‖ ^ j *
          ‖z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l‖
        ≤ ‖S₁.coeff (N₁ + (j : ℤ))‖ * ‖z‖ ^ j * (C2_of (N - j) * ‖z‖ ^ (N - j)) := hmul
      _ = ‖S₁.coeff (N₁ + (j : ℤ))‖ * C2_of (N - j) * (‖z‖ ^ j * ‖z‖ ^ (N - j)) := by ring
      _ = ‖S₁.coeff (N₁ + (j : ℤ))‖ * C2_of (N - j) * ‖z‖ ^ N := by rw [hpow]
  dsimp [C_tot]
  linarith [norm_add_le
    ((z ^ (-N₁) * g₁ z - ∑ j ∈ Finset.range N, S₁.coeff (N₁ + (j : ℤ)) * z ^ j) * (z ^ (-N₂) * g₂ z))
    (∑ j ∈ Finset.range N, (S₁.coeff (N₁ + (j : ℤ)) * z ^ j) *
      (z ^ (-N₂) * g₂ z - ∑ l ∈ Finset.range (N - j), S₂.coeff (N₂ + (l : ℤ)) * z ^ l))]

private lemma hasSectorPoincareAsymp_finset_prod {ι : Type*} {M : ℕ} (hM : 0 < M) (s : Finset ι)
    (f : ι → GermOneMinus) (S : ι → HahnSeries ℤ ℂ)
    (h : ∀ i ∈ s, HasSectorPoincareAsymp M (f i) (S i)) :
    HasSectorPoincareAsymp M (∏ i ∈ s, f i) (∏ i ∈ s, S i) := by
  induction s using Finset.induction with
  | empty => exact hasSectorPoincareAsymp_one hM
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hasSectorPoincareAsymp_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasSectorPoincareAsymp_finset_sum {ι : Type*} {M : ℕ} (hM : 0 < M) (s : Finset ι)
    (f : ι → GermOneMinus) (S : ι → HahnSeries ℤ ℂ)
    (h : ∀ i ∈ s, HasSectorPoincareAsymp M (f i) (S i)) :
    HasSectorPoincareAsymp M (∑ i ∈ s, f i) (∑ i ∈ s, S i) := by
  induction s using Finset.induction with
  | empty => exact hasSectorPoincareAsymp_zero hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasSectorPoincareAsymp_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Any germ with a nonzero Poincaré sectorial expansion `S ≠ 0` has two-sided leading-power
bounds on a sector of half-opening `δ₁ > π / (2 * M)` AND is a unit in `GermOneMinus`. -/
private lemma hasSectorPoincareAsymp_nonzero_bounds {M : ℕ} (hM : 0 < M) {f : GermOneMinus}
    {S : HahnSeries ℤ ℂ} (hP : HasSectorPoincareAsymp M f S) (hS : S ≠ 0) :
    (∃ (r₁ δ₁ c_lo C_hi : ℝ) (N_lead : ℤ) (g : ℂ → ℂ),
      0 < r₁ ∧ Real.pi / (2 * (M : ℝ)) < δ₁ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ₁ → DifferentiableAt ℂ g z) ∧
      f = (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ₁ →
        c_lo * ‖z‖ ^ N_lead ≤ ‖g z‖ ∧ ‖g z‖ ≤ C_hi * ‖z‖ ^ N_lead) ∧
    IsUnit f := by
  rcases hP with ⟨r₀, δ, N₀, g, hr₀, hδ, hSl, hd, hf, hB⟩
  have hδ_pos : 0 < δ := lt_trans (div_pos Real.pi_pos (by positivity)) hδ
  have hex : ∃ n : ℕ, S.coeff (N₀ + (n : ℤ)) ≠ 0 := by
    by_contra hall
    apply hS; ext m
    by_cases hm : m < N₀
    · exact hSl m hm
    · have hrew : m = N₀ + ((Int.toNat (m - N₀) : ℕ) : ℤ) := by omega
      rw [hrew]; by_contra hne; exact hall ⟨Int.toNat (m - N₀), hne⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_ne : S.coeff (N₀ + (n₀ : ℤ)) ≠ 0 := Nat.find_spec hex
  have hn₀_min : ∀ j : ℕ, j < n₀ → S.coeff (N₀ + (j : ℤ)) = 0 := fun j hj => by
    by_contra hne; exact Nat.find_min hex hj hne
  let c : ℂ := S.coeff (N₀ + (n₀ : ℤ))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hn₀_ne
  obtain ⟨C1, hC1_nn, hB1⟩ := hB (n₀ + 1)
  let r₁ : ℝ := min r₀ (‖c‖ / (2 * (C1 + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (div_pos hc_pos (by linarith))
  have hbounds : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ →
      (‖c‖ / 2) * ‖z‖ ^ (N₀ + (n₀ : ℤ)) ≤ ‖g z‖ ∧ ‖g z‖ ≤ (3 * ‖c‖ / 2) * ‖z‖ ^ (N₀ + (n₀ : ℤ)) :=
      fun z hz0 hzr hza => by
    have hsum : ∑ j ∈ Finset.range (n₀ + 1), S.coeff (N₀ + (j : ℤ)) * z ^ j = c * z ^ n₀ := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by rw [hn₀_min j (Finset.mem_range.mp hj), zero_mul],
        zero_add]
    have hrem := hB1 z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza
    rw [hsum] at hrem
    have hC1z : C1 * ‖z‖ ≤ ‖c‖ / 2 := by
      have hz_le : ‖z‖ ≤ ‖c‖ / (2 * (C1 + 1)) := le_of_lt (lt_of_lt_of_le hzr (min_le_right _ _))
      have h1 : C1 * ‖z‖ ≤ (C1 + 1) * (‖c‖ / (2 * (C1 + 1))) := by
        nlinarith [mul_le_mul_of_nonneg_left hz_le (by linarith : (0 : ℝ) ≤ C1 + 1)]
      have hC1_ne : C1 + 1 ≠ 0 := by linarith
      rw [show (C1 + 1) * (‖c‖ / (2 * (C1 + 1))) = ‖c‖ / 2 by
        rw [div_eq_mul_inv ‖c‖, div_eq_mul_inv ‖c‖, mul_inv]
        calc (C1 + 1) * (‖c‖ * (2⁻¹ * (C1 + 1)⁻¹)) = (‖c‖ * 2⁻¹) * ((C1 + 1) * (C1 + 1)⁻¹) := by ring
          _ = ‖c‖ * 2⁻¹ := by rw [mul_inv_cancel₀ hC1_ne, mul_one]] at h1
      exact h1
    have hrem2 : ‖z ^ (-N₀) * g z - c * z ^ n₀‖ ≤ (‖c‖ / 2) * ‖z‖ ^ n₀ := by
      calc ‖z ^ (-N₀) * g z - c * z ^ n₀‖ ≤ C1 * ‖z‖ ^ (n₀ + 1) := hrem
        _ = (C1 * ‖z‖) * ‖z‖ ^ n₀ := by rw [pow_succ]; ring
        _ ≤ (‖c‖ / 2) * ‖z‖ ^ n₀ := mul_le_mul_of_nonneg_right hC1z (pow_nonneg hz0.le n₀)
    have hlo1 : (‖c‖ / 2) * ‖z‖ ^ n₀ ≤ ‖z ^ (-N₀) * g z‖ := by
      have htri := norm_sub_norm_le (c * z ^ n₀) (z ^ (-N₀) * g z)
      rw [norm_sub_rev, norm_mul, norm_pow] at htri; linarith
    have hhi1 : ‖z ^ (-N₀) * g z‖ ≤ (3 * ‖c‖ / 2) * ‖z‖ ^ n₀ := by
      have htri := norm_add_le (z ^ (-N₀) * g z - c * z ^ n₀) (c * z ^ n₀)
      rw [sub_add_cancel] at htri; rw [norm_mul c (z ^ n₀), norm_pow] at htri; linarith
    have hgz_eq : ‖g z‖ = ‖z‖ ^ N₀ * ‖z ^ (-N₀) * g z‖ := by
      rw [norm_mul, norm_zpow, ← mul_assoc, ← zpow_add₀ hz0.ne', add_neg_cancel, zpow_zero, one_mul]
    have hpow_add : ‖z‖ ^ N₀ * ‖z‖ ^ n₀ = ‖z‖ ^ (N₀ + (n₀ : ℤ)) := by
      rw [← zpow_natCast ‖z‖ n₀, ← zpow_add₀ hz0.ne']
    rw [hgz_eq]
    constructor
    · calc (‖c‖ / 2) * ‖z‖ ^ (N₀ + (n₀ : ℤ)) = ‖z‖ ^ N₀ * ((‖c‖ / 2) * ‖z‖ ^ n₀) := by rw [← hpow_add]; ring
        _ ≤ ‖z‖ ^ N₀ * ‖z ^ (-N₀) * g z‖ := mul_le_mul_of_nonneg_left hlo1 (zpow_nonneg hz0.le _)
    · calc ‖z‖ ^ N₀ * ‖z ^ (-N₀) * g z‖ ≤ ‖z‖ ^ N₀ * ((3 * ‖c‖ / 2) * ‖z‖ ^ n₀) :=
            mul_le_mul_of_nonneg_left hhi1 (zpow_nonneg hz0.le _)
        _ = (3 * ‖c‖ / 2) * ‖z‖ ^ (N₀ + (n₀ : ℤ)) := by rw [← hpow_add]; ring
  refine ⟨⟨r₁, δ, ‖c‖ / 2, 3 * ‖c‖ / 2, N₀ + (n₀ : ℤ), g, hr₁_pos, hδ, by linarith, by linarith,
    fun z hz0 hzr hza => hd z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) hza, hf, hbounds⟩, ?_⟩
  refine isUnit_iff_exists_inv.mpr
    ⟨(↑(fun t : ℝ => (g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ))⁻¹) : GermOneMinus), ?_⟩
  rw [hf]
  have h1g : (1 : GermOneMinus) = (↑(fun _ : ℝ => (1 : ℂ)) : GermOneMinus) :=
    Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  rw [h1g]
  refine (germ_eq_iff_small_w hM (g₁ := fun z => g z * (g z)⁻¹) (g₂ := fun _ => (1 : ℂ))).mpr ?_
  refine ⟨r₁, hr₁_pos, fun w hw0 hwr => ?_⟩
  have hwn : 0 < ‖(w : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw0
  have hwn_lt : ‖(w : ℂ)‖ < r₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hwr
  have hlo := (hbounds (w : ℂ) hwn hwn_lt
    (by rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]; exact hδ_pos)).1
  have hgw_ne : g (w : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlo
    linarith [mul_pos (by linarith : 0 < ‖c‖ / 2) (zpow_pos hwn (N₀ + (n₀ : ℤ)))]
  exact mul_inv_cancel₀ hgw_ne

/-- Every nonzero `IsMultiLevelRat` germ has two-sided sectorial power bounds on a sector of
half-opening `δ₁ > π / (2 * M)` and is a unit in `GermOneMinus` (paper Section 3.4). -/
theorem isMultiLevelRat_nonzero_sector_bounds {M s : ℕ} (hM : 0 < M)
    {k_ord : Fin s → ℕ} (hk_pos : ∀ j, 0 < k_ord j) (hk_le : ∀ j, k_ord j ≤ M) (hk_mono : StrictMono k_ord)
    {g : GermOneMinus} (hg_rat : IsMultiLevelRat M s k_ord g) (hg_ne : g ≠ 0) :
    (∃ (r₁ δ₁ c_lo C_hi : ℝ) (N_lead : ℤ) (h : ℂ → ℂ),
      0 < r₁ ∧ Real.pi / (2 * (M : ℝ)) < δ₁ ∧ 0 < c_lo ∧ 0 < C_hi ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ₁ → DifferentiableAt ℂ h z) ∧
      g = (↑(fun t : ℝ => h ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ → |Complex.arg z| < δ₁ →
        c_lo * ‖z‖ ^ N_lead ≤ ‖h z‖ ∧ ‖h z‖ ≤ C_hi * ‖z‖ ^ N_lead) ∧
    IsUnit g := by
  rcases hg_rat with ⟨denom, S_den, hden, m, fac, S_fac, hfac, heq⟩
  have hP_den : HasSectorPoincareAsymp M (∏ j : Fin s, denom j) (∏ j : Fin s, S_den j) :=
    hasSectorPoincareAsymp_finset_prod hM Finset.univ denom S_den fun j _ =>
      hasSectorPoincareAsymp_of_gevrey (hk_pos j) (hk_le j) (hden j).1
  have hSden_ne : ∏ j : Fin s, S_den j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hden j).2
  obtain ⟨⟨r_d, δ_d, c_d, C_d, N_d, g_d, hr_d, hδ_d, hc_d, hC_d, hd_d, hf_d, hb_d⟩, hden_unit⟩ :=
    hasSectorPoincareAsymp_nonzero_bounds hM hP_den hSden_ne
  have hSnum_ne : ∑ i : Fin m, ∏ j : Fin s, S_fac i j ≠ 0 := by
    intro h0
    have hnum0 : ∑ i : Fin m, ∏ j : Fin s, fac i j = 0 :=
      multisummation_uniqueness hM hk_pos hk_mono hfac h0
    rw [hnum0] at heq
    exact hg_ne (hden_unit.mul_left_eq_zero.mp heq)
  have hP_num : HasSectorPoincareAsymp M (∑ i : Fin m, ∏ j : Fin s, fac i j)
      (∑ i : Fin m, ∏ j : Fin s, S_fac i j) :=
    hasSectorPoincareAsymp_finset_sum hM Finset.univ _ _ fun i _ =>
      hasSectorPoincareAsymp_finset_prod hM Finset.univ (fac i) (S_fac i) fun j _ =>
        hasSectorPoincareAsymp_of_gevrey (hk_pos j) (hk_le j) (hfac i j)
  obtain ⟨⟨r_n, δ_n, c_n, C_n, N_n, g_n, hr_n, hδ_n, hc_n, hC_n, hd_n, hf_n, hb_n⟩, hnum_unit⟩ :=
    hasSectorPoincareAsymp_nonzero_bounds hM hP_num hSnum_ne
  have hδ_d_pos : 0 < δ_d := lt_trans (div_pos Real.pi_pos (by positivity)) hδ_d
  have hg_unit : IsUnit g := by
    rcases hnum_unit with ⟨u_n, hu_n⟩
    refine isUnit_iff_exists_inv.mpr ⟨(∏ j : Fin s, denom j) * ((u_n⁻¹ : GermOneMinusˣ) : GermOneMinus), ?_⟩
    rw [← mul_assoc, heq, ← hu_n]; exact u_n.mul_inv
  refine ⟨⟨min r_n r_d, min δ_n δ_d, c_n / C_d, C_n / c_d, N_n - N_d, fun z => g_n z / g_d z,
    lt_min hr_n hr_d, lt_min hδ_n hδ_d, div_pos hc_n hC_d, div_pos hC_n hc_d, fun z hz0 hzr hza => ?_, ?_,
    fun z hz0 hzr hza => ?_⟩, hg_unit⟩
  · have hlo_d := (hb_d z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))).1
    have hgd_ne : g_d z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlo_d; linarith [mul_pos hc_d (zpow_pos hz0 N_d)]
    exact (hd_n z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))).div
      (hd_d z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))) hgd_ne
  · apply hden_unit.mul_right_cancel
    rw [heq, hf_n, hf_d]
    refine (germ_eq_iff_small_w hM (g₁ := g_n) (g₂ := fun z => (g_n z / g_d z) * g_d z)).mpr ?_
    refine ⟨min r_n r_d, lt_min hr_n hr_d, fun w hw0 hwr => ?_⟩
    have hwn : 0 < ‖(w : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw0
    have hwn_lt : ‖(w : ℂ)‖ < r_d := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]
      exact lt_of_lt_of_le hwr (min_le_right _ _)
    have hlo_d := (hb_d (w : ℂ) hwn hwn_lt
      (by rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]; exact hδ_d_pos)).1
    have hgd_ne : g_d (w : ℂ) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hlo_d
      linarith [mul_pos hc_d (zpow_pos hwn N_d)]
    exact (div_mul_cancel₀ _ hgd_ne).symm
  · have hbn := hb_n z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))
    have hbd := hb_d z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))
    have hgd_pos : 0 < ‖g_d z‖ := lt_of_lt_of_le (mul_pos hc_d (zpow_pos hz0 N_d)) hbd.1
    rw [norm_div, zpow_sub₀ hz0.ne']
    constructor
    · rw [show c_n / C_d * (‖z‖ ^ N_n / ‖z‖ ^ N_d) = (c_n * ‖z‖ ^ N_n) / (C_d * ‖z‖ ^ N_d) by ring]
      exact div_le_div₀ (by positivity) hbn.1 hgd_pos hbd.2
    · rw [show C_n / c_d * (‖z‖ ^ N_n / ‖z‖ ^ N_d) = (C_n * ‖z‖ ^ N_n) / (c_d * ‖z‖ ^ N_d) by ring]
      exact div_le_div₀ (by positivity) hbn.2 (mul_pos hc_d (zpow_pos hz0 N_d)) hbd.1

private lemma isMultiLevelRat_closure {M s : ℕ} (hs : 0 < s)
    {k_ord : Fin s → ℕ} (hk_pos : ∀ j, 0 < k_ord j)
    {gen : Set GermOneMinus} (hgen : ∀ g ∈ gen, IsMultiLevelRat M s k_ord g) :
    ∀ g ∈ Subring.closure gen, IsMultiLevelRat M s k_ord g := by
  intro g hg
  refine Subring.closure_induction (p := fun x _ => IsMultiLevelRat M s k_ord x)
    (fun x hx => hgen x hx) ?_ ?_ ?_ ?_ ?_ hg
  · refine ⟨fun _ => 1, fun _ => 1, fun j => ⟨hasSectorGevreyAsymp_one (hk_pos j), one_ne_zero⟩,
      0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  · refine ⟨fun _ => 1, fun _ => 1, fun j => ⟨hasSectorGevreyAsymp_one (hk_pos j), one_ne_zero⟩,
      1, fun _ _ => 1, fun _ _ => 1, fun _ j => hasSectorGevreyAsymp_one (hk_pos j), by simp⟩
  · intro x y _ _ hx hy
    rcases hx with ⟨d₁, Sd₁, hd₁, m₁, f₁, Sf₁, hf₁, heq₁⟩
    rcases hy with ⟨d₂, Sd₂, hd₂, m₂, f₂, Sf₂, hf₂, heq₂⟩
    refine ⟨fun j => d₁ j * d₂ j, fun j => Sd₁ j * Sd₂ j,
      fun j => ⟨hasSectorGevreyAsymp_mul (hk_pos j) (hd₁ j).1 (hd₂ j).1, mul_ne_zero (hd₁ j).2 (hd₂ j).2⟩,
      m₁ + m₂,
      fun i j => Fin.addCases (fun i₁ => f₁ i₁ j * d₂ j) (fun i₂ => f₂ i₂ j * d₁ j) i,
      fun i j => Fin.addCases (fun i₁ => Sf₁ i₁ j * Sd₂ j) (fun i₂ => Sf₂ i₂ j * Sd₁ j) i,
      fun i j => by
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa using hasSectorGevreyAsymp_mul (hk_pos j) (hf₁ i₁ j) (hd₂ j).1
        · simpa using hasSectorGevreyAsymp_mul (hk_pos j) (hf₂ i₂ j) (hd₁ j).1, ?_⟩
    rw [Finset.prod_mul_distrib, add_mul, Fin.sum_univ_add]
    have h1 : x * ((∏ j : Fin s, d₁ j) * ∏ j : Fin s, d₂ j) = ∑ i₁ : Fin m₁, ∏ j : Fin s, (f₁ i₁ j * d₂ j) := by
      simp_rw [Finset.prod_mul_distrib, ← Finset.sum_mul, ← heq₁]; ring
    have h2 : y * ((∏ j : Fin s, d₁ j) * ∏ j : Fin s, d₂ j) = ∑ i₂ : Fin m₂, ∏ j : Fin s, (f₂ i₂ j * d₁ j) := by
      simp_rw [Finset.prod_mul_distrib, ← Finset.sum_mul, ← heq₂]; ring
    simp only [Fin.addCases_left, Fin.addCases_right]; rw [h1, h2]
  · intro x _ hx
    rcases hx with ⟨d, Sd, hd, m, f, Sf, hf, heq⟩
    let j0 : Fin s := ⟨0, hs⟩
    refine ⟨d, Sd, hd, m,
      fun i j => if j = j0 then -(f i j) else f i j,
      fun i j => if j = j0 then -(Sf i j) else Sf i j,
      fun i j => by
        by_cases hj : j = j0
        · simp only [hj, ↓reduceIte]; exact hasSectorGevreyAsymp_neg (hf i j0)
        · simp only [hj, ↓reduceIte]; exact hf i j, ?_⟩
    have hprod_neg : ∀ i : Fin m, ∏ j : Fin s, (if j = j0 then -(f i j) else f i j) = -(∏ j : Fin s, f i j) := fun i => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ (f i) (Finset.mem_univ j0)]
      simp only [↓reduceIte, neg_mul]
      congr 2; exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    simp_rw [hprod_neg, Finset.sum_neg_distrib, neg_mul, heq]
  · intro x y _ _ hx hy
    rcases hx with ⟨d₁, Sd₁, hd₁, m₁, f₁, Sf₁, hf₁, heq₁⟩
    rcases hy with ⟨d₂, Sd₂, hd₂, m₂, f₂, Sf₂, hf₂, heq₂⟩
    refine ⟨fun j => d₁ j * d₂ j, fun j => Sd₁ j * Sd₂ j,
      fun j => ⟨hasSectorGevreyAsymp_mul (hk_pos j) (hd₁ j).1 (hd₂ j).1, mul_ne_zero (hd₁ j).2 (hd₂ j).2⟩,
      m₁ * m₂,
      fun i j => f₁ (finProdFinEquiv.symm i).1 j * f₂ (finProdFinEquiv.symm i).2 j,
      fun i j => Sf₁ (finProdFinEquiv.symm i).1 j * Sf₂ (finProdFinEquiv.symm i).2 j,
      fun i j => hasSectorGevreyAsymp_mul (hk_pos j) (hf₁ _ j) (hf₂ _ j), ?_⟩
    rw [Finset.prod_mul_distrib]
    have hmul_eq : (x * y) * ((∏ j : Fin s, d₁ j) * ∏ j : Fin s, d₂ j) =
        (x * ∏ j : Fin s, d₁ j) * (y * ∏ j : Fin s, d₂ j) := by ring
    rw [hmul_eq, heq₁, heq₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m₁ × Fin m₂ => ∏ j : Fin s, (f₁ p.1 j * f₂ p.2 j))).symm

private lemma subring_isDomain_of_units (R : Subring GermOneMinus)
    (hR_unit : ∀ x : R, x ≠ 0 → IsUnit (x : GermOneMinus)) : IsDomain R := by
  let _ : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      by_cases ha : a = 0
      · exact Or.inl ha
      · right; exact Subtype.ext ((hR_unit a ha).mul_right_eq_zero.mp (congrArg Subtype.val hab))⟩
  let _ : Nontrivial R :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (polyToGermOneMinus_injective (by
      rw [map_zero, map_one]; exact congrArg Subtype.val h01))⟩⟩
  exact NoZeroDivisors.to_isDomain R

private lemma build_amplitude_field_of_domain {M s : ℕ} (hM_pos : 0 < M)
    {k_ord : Fin s → ℕ} (hk_ord_pos : ∀ j, 0 < k_ord j) (hk_ord_le : ∀ j, k_ord j ≤ M)
    (hk_ord_mono : StrictMono k_ord)
    (R : Subring GermOneMinus) [IsDomain R]
    (hR_rat : ∀ x : R, IsMultiLevelRat M s k_ord x.1) :
    ∃ (L : Type) (_ : Field L) (evalL : L →+* GermOneMinus) (ιR : R →+* L),
      evalL.comp ιR = R.subtype ∧
      (∀ x : L, x ≠ 0 →
        ∃ (r_x δ_x c_x : ℝ) (N_x : ℤ) (h_x : ℂ → ℂ),
          0 < r_x ∧ Real.pi / (2 * (M : ℝ)) < δ_x ∧ 0 < c_x ∧
          (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → DifferentiableAt ℂ h_x z) ∧
          evalL x = (↑(fun t : ℝ => h_x ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
          ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → c_x * ‖z‖ ^ N_x ≤ ‖h_x z‖) := by
  have hR_unit : ∀ x : R, x ≠ 0 → IsUnit (x : GermOneMinus) := fun x hx =>
    (isMultiLevelRat_nonzero_sector_bounds hM_pos hk_ord_pos hk_ord_le hk_ord_mono
      (hR_rat x) (fun h0 => hx (Subtype.ext h0))).2
  have hLift : ∀ y : nonZeroDivisors R, IsUnit (R.subtype y) := fun y =>
    hR_unit y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2)
  let evalL : FractionRing R →+* GermOneMinus :=
    IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R) (g := R.subtype) hLift
  have heval_comp : evalL.comp (algebraMap R (FractionRing R)) = R.subtype :=
    IsLocalization.lift_comp (M := nonZeroDivisors R) (S := FractionRing R) (g := R.subtype) hLift
  have heval_alg : ∀ y : R, evalL (algebraMap R (FractionRing R) y) = (y : GermOneMinus) := fun y =>
    RingHom.congr_fun heval_comp y
  refine ⟨FractionRing R, inferInstance, evalL, algebraMap R (FractionRing R), heval_comp, fun x hx => ?_⟩
  obtain ⟨⟨u, ⟨v, hv_mem⟩⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors R) x
  change x * algebraMap R (FractionRing R) v = algebraMap R (FractionRing R) u at huv
  have hv_ne : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv_mem
  have hu_ne : u ≠ 0 := fun hu0 => by
    rw [hu0, map_zero] at huv
    have hval_ne : algebraMap R (FractionRing R) v ≠ 0 := fun hv0 =>
      hv_ne (IsFractionRing.injective R (FractionRing R) (hv0.trans (map_zero _).symm))
    exact hx ((mul_eq_zero.mp huv).resolve_right hval_ne)
  obtain ⟨⟨r_u, δ_u, c_u, _, N_u, h_u, hr_u, hδ_u, hc_u, _, hd_u, hf_u, hb_u⟩, _⟩ :=
    isMultiLevelRat_nonzero_sector_bounds hM_pos hk_ord_pos hk_ord_le hk_ord_mono
      (hR_rat u) (fun h0 => hu_ne (Subtype.ext h0))
  obtain ⟨⟨r_v, δ_v, c_v, C_v, N_v, h_v, hr_v, hδ_v, hc_v, hC_v, hd_v, hf_v, hb_v⟩, hv_unit⟩ :=
    isMultiLevelRat_nonzero_sector_bounds hM_pos hk_ord_pos hk_ord_le hk_ord_mono
      (hR_rat v) (fun h0 => hv_ne (Subtype.ext h0))
  have hδ_v_pos : 0 < δ_v := lt_trans (div_pos Real.pi_pos (mul_pos two_pos (Nat.cast_pos.mpr hM_pos))) hδ_v
  refine ⟨min r_u r_v, min δ_u δ_v, c_u / C_v, N_u - N_v, fun z => h_u z / h_v z,
    lt_min hr_u hr_v, lt_min hδ_u hδ_v, div_pos hc_u hC_v, fun z hz0 hzr hza => ?_, ?_, fun z hz0 hzr hza => ?_⟩
  · have hlo_v := (hb_v z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))).1
    have hgv_ne : h_v z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlo_v; linarith [mul_pos hc_v (zpow_pos hz0 N_v)]
    exact (hd_u z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))).div
      (hd_v z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))) hgv_ne
  · have heval_eq : evalL x * (v : GermOneMinus) = (u : GermOneMinus) := by
      have h1 := congrArg evalL huv
      rw [map_mul, heval_alg, heval_alg] at h1
      exact h1
    apply hv_unit.mul_right_cancel
    rw [heval_eq, hf_u, hf_v]
    refine (germ_eq_iff_small_w hM_pos (g₁ := h_u) (g₂ := fun z => (h_u z / h_v z) * h_v z)).mpr ?_
    refine ⟨min r_u r_v, lt_min hr_u hr_v, fun w hw0 hwr => ?_⟩
    have hwn : 0 < ‖(w : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw0
    have hwn_lt : ‖(w : ℂ)‖ < r_v := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]
      exact lt_of_lt_of_le hwr (min_le_right _ _)
    have hlo_v := (hb_v (w : ℂ) hwn hwn_lt
      (by rw [Complex.arg_ofReal_of_nonneg hw0.le, abs_zero]; exact hδ_v_pos)).1
    have hgv_ne : h_v (w : ℂ) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hlo_v
      linarith [mul_pos hc_v (zpow_pos hwn N_v)]
    exact (div_mul_cancel₀ _ hgv_ne).symm
  · have hbu := (hb_u z hz0 (lt_of_lt_of_le hzr (min_le_left _ _)) (lt_of_lt_of_le hza (min_le_left _ _))).1
    have hbv := hb_v z hz0 (lt_of_lt_of_le hzr (min_le_right _ _)) (lt_of_lt_of_le hza (min_le_right _ _))
    have hgv_pos : 0 < ‖h_v z‖ := lt_of_lt_of_le (mul_pos hc_v (zpow_pos hz0 N_v)) hbv.1
    rw [norm_div, zpow_sub₀ hz0.ne', show c_u / C_v * (‖z‖ ^ N_u / ‖z‖ ^ N_v) = (c_u * ‖z‖ ^ N_u) / (C_v * ‖z‖ ^ N_v) by ring]
    exact div_le_div₀ (norm_nonneg (h_u z)) hbu hgv_pos hbv.2

/-- Construction of the common multi-level amplitude fraction field `L` with uniform-angle
(`> π / (2 * M)`) tilted-ray lower bounds for every nonzero `x ∈ L` (paper Section 3.4). -/
theorem build_amplitude_field {s : ℕ} (hs_pos : 0 < s)
    (ds : Fin s → {d : ℕ // 3 ≤ d}) (hds_inj : Function.Injective ds)
    (sys : ∀ a : Fin s, RateExpansionSystem (ds a).val) :
    ∃ (M : ℕ) (k_deg : Fin s → ℕ) (a_ord : Fin s ≃ Fin s)
      (L : Type) (_ : Field L) (evalL : L →+* GermOneMinus)
      (ιPoly : ℂ[X] →+* L) (ιDeg : ∀ a : Fin s, (sys a).Ld →+* L),
      0 < M ∧
      (∀ a, 0 < k_deg a ∧ k_deg a ≤ M ∧ k_deg a * ((ds a).val - 1) = M) ∧
      (∀ l₁ l₂ : Fin s, l₁ < l₂ → k_deg (a_ord l₂) < k_deg (a_ord l₁)) ∧
      evalL.comp ιPoly = polyToGermOneMinus ∧
      (∀ a, evalL.comp (ιDeg a) = (sys a).eval) ∧
      (∀ x : L, x ≠ 0 →
        ∃ (r_x δ_x c_x : ℝ) (N_x : ℤ) (h_x : ℂ → ℂ),
          0 < r_x ∧ Real.pi / (2 * (M : ℝ)) < δ_x ∧ 0 < c_x ∧
          (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → DifferentiableAt ℂ h_x z) ∧
          evalL x = (↑(fun t : ℝ => h_x ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
          ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → c_x * ‖z‖ ^ N_x ≤ ‖h_x z‖) := by
  let M : ℕ := 2 * ∏ a : Fin s, (ds a).val * ((ds a).val - 1)
  have hM_pos : 0 < M :=
    Nat.mul_pos two_pos (Finset.prod_pos fun a _ => Nat.mul_pos (by have := (ds a).2; omega) (by have := (ds a).2; omega))
  have hd_dvd : ∀ a : Fin s, (ds a).val ∣ M := fun a =>
    dvd_trans (dvd_mul_right (ds a).val ((ds a).val - 1))
      (dvd_trans (Finset.dvd_prod_of_mem (fun b : Fin s => (ds b).val * ((ds b).val - 1)) (Finset.mem_univ a))
        (dvd_mul_left (∏ b : Fin s, (ds b).val * ((ds b).val - 1)) 2))
  have h2d_dvd : ∀ a : Fin s, 2 * ((ds a).val - 1) ∣ M := fun a =>
    Nat.mul_dvd_mul_left 2 (dvd_trans (dvd_mul_left ((ds a).val - 1) (ds a).val)
      (Finset.dvd_prod_of_mem (fun b : Fin s => (ds b).val * ((ds b).val - 1)) (Finset.mem_univ a)))
  let k_deg : Fin s → ℕ := fun a => M / ((ds a).val - 1)
  have hk_mul : ∀ a : Fin s, k_deg a * ((ds a).val - 1) = M := fun a =>
    Nat.div_mul_cancel (dvd_trans (dvd_mul_left ((ds a).val - 1) 2) (h2d_dvd a))
  have hk_pos : ∀ a : Fin s, 0 < k_deg a := fun a => by
    have h1 := hk_mul a
    by_contra h0
    have hk0 : k_deg a = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, zero_mul] at h1
    exact hM_pos.ne' h1.symm
  have hk_le_M : ∀ a : Fin s, k_deg a ≤ M := fun a => Nat.div_le_self M _
  have hk_inj : Function.Injective k_deg := fun a b hab => by
    have ha := hk_mul a; have hb := hk_mul b; rw [hab] at ha
    have hsub := Nat.eq_of_mul_eq_mul_left (hk_pos b) (ha.trans hb.symm)
    have := (ds a).2; have := (ds b).2; exact hds_inj (Subtype.ext (by omega))
  let k_img : Finset ℕ := Finset.univ.image k_deg
  have hk_card : k_img.card = s := by
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
  let k_ord_emb : Fin s ↪o ℕ := k_img.orderEmbOfFin hk_card
  let k_ord : Fin s → ℕ := fun j => k_ord_emb j
  have hk_ord_mono : StrictMono k_ord := k_ord_emb.strictMono
  have hσ_ex : ∀ j : Fin s, ∃ a : Fin s, k_deg a = k_ord j := fun j => by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem k_img hk_card j) with ⟨a, _, ha⟩; exact ⟨a, ha⟩
  let σ_fun : Fin s → Fin s := fun j => (hσ_ex j).choose
  have hσ_spec : ∀ j : Fin s, k_deg (σ_fun j) = k_ord j := fun j => (hσ_ex j).choose_spec
  have hσ_inj : Function.Injective σ_fun := fun j₁ j₂ h =>
    k_ord_emb.injective ((hσ_spec j₁).symm.trans (by rw [h]; exact hσ_spec j₂))
  let σ : Fin s ≃ Fin s := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hk_ord_pos : ∀ j, 0 < k_ord j := fun j => by rw [← hσ_spec j]; exact hk_pos _
  have hk_ord_le : ∀ j, k_ord j ≤ M := fun j => by rw [← hσ_spec j]; exact hk_le_M _
  let revFin : Fin s ≃ Fin s := Fin.revPerm
  let a_ord : Fin s ≃ Fin s := revFin.trans σ
  have ha_ord_anti : ∀ l₁ l₂ : Fin s, l₁ < l₂ → k_deg (a_ord l₂) < k_deg (a_ord l₁) := fun l₁ l₂ h12 => by
    dsimp [a_ord, revFin, σ]
    rw [hσ_spec, hσ_spec]
    exact hk_ord_mono (Fin.rev_lt_rev.mpr h12)
  let genSet : Set GermOneMinus := Set.range polyToGermOneMinus ∪ ⋃ a : Fin s, Set.range (sys a).eval
  let R_alg : Subring GermOneMinus := Subring.closure genSet
  have hgen_rat : ∀ g ∈ genSet, IsMultiLevelRat M s k_ord g := by
    rintro g (⟨Q, rfl⟩ | hg)
    · let j0 : Fin s := ⟨0, hs_pos⟩
      obtain ⟨SQ, hSQ⟩ := hasSectorGevreyAsymp_poly (hk_ord_pos j0) hM_pos Q
      refine ⟨fun _ => 1, fun _ => 1,
        fun j => ⟨hasSectorGevreyAsymp_one (hk_ord_pos j), one_ne_zero⟩,
        1, fun _ j => if j = j0 then polyToGermOneMinus Q else 1,
        fun _ j => if j = j0 then SQ else 1,
        fun _ j => by
          by_cases hj : j = j0
          · simp only [hj, ↓reduceIte]; exact hSQ
          · simp only [hj, ↓reduceIte]; exact hasSectorGevreyAsymp_one (hk_ord_pos j), ?_⟩
      simp only [Finset.prod_const_one, mul_one, Finset.univ_unique, Finset.sum_singleton]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      simp only [↓reduceIte]
      rw [Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1], mul_one]
    · rcases Set.mem_iUnion.mp hg with ⟨a, u, rfl⟩
      let j₀ : Fin s := σ.symm a
      have hk_j₀ : k_ord j₀ = M / ((ds a).val - 1) := by
        have h1 : σ j₀ = a := σ.apply_symm_apply a
        have h2 : k_deg (σ j₀) = k_ord j₀ := hσ_spec j₀
        rw [h1] at h2; exact h2.symm
      obtain ⟨x, y, Sx, Sy, _, hSy_ne, _, hx_gev, hy_gev, hmul, _⟩ :=
        (sys a).hGevrey M hM_pos (hd_dvd a) (h2d_dvd a) u
      rw [← hk_j₀] at hx_gev hy_gev
      refine ⟨fun j => if j = j₀ then y else 1, fun j => if j = j₀ then Sy else 1, fun j => by
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte]; exact ⟨hy_gev, hSy_ne⟩
        · simp only [hj, ↓reduceIte]; exact ⟨hasSectorGevreyAsymp_one (hk_ord_pos j), one_ne_zero⟩,
        1, fun _ j => if j = j₀ then x else 1, fun _ j => if j = j₀ then Sx else 1, fun _ j => by
          by_cases hj : j = j₀
          · simp only [hj, ↓reduceIte]; exact hx_gev
          · simp only [hj, ↓reduceIte]; exact hasSectorGevreyAsymp_one (hk_ord_pos j), ?_⟩
      have hpy : (∏ j : Fin s, if j = j₀ then y else 1) = y := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
        rw [Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1], mul_one]
      have hpx : (∏ j : Fin s, if j = j₀ then x else 1) = x := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
        rw [Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1], mul_one]
      simp only [Finset.univ_unique, Finset.sum_singleton, hpy, hpx]; exact hmul
  have hR_rat : ∀ x : R_alg, IsMultiLevelRat M s k_ord x.1 := fun x =>
    isMultiLevelRat_closure hs_pos hk_ord_pos hgen_rat x.1 x.2
  have hR_unit : ∀ x : R_alg, x ≠ 0 → IsUnit (x : GermOneMinus) := fun x hx =>
    (isMultiLevelRat_nonzero_sector_bounds hM_pos hk_ord_pos hk_ord_le hk_ord_mono
      (hR_rat x) (fun h0 => hx (Subtype.ext h0))).2
  let _ : IsDomain R_alg := subring_isDomain_of_units R_alg hR_unit
  obtain ⟨L, hField, evalL, ιR, heval_comp, hL_bounds⟩ :=
    build_amplitude_field_of_domain hM_pos hk_ord_pos hk_ord_le hk_ord_mono R_alg hR_rat
  let _ : Field L := hField
  let ιPoly : ℂ[X] →+* L :=
    ιR.comp (polyToGermOneMinus.codRestrict R_alg fun Q =>
      Subring.subset_closure (Or.inl ⟨Q, rfl⟩))
  let ιDeg : ∀ a : Fin s, (sys a).Ld →+* L := fun a =>
    ιR.comp ((sys a).eval.codRestrict R_alg fun u =>
      Subring.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨a, u, rfl⟩)))
  refine ⟨M, k_deg, a_ord, L, hField, evalL, ιPoly, ιDeg, hM_pos,
    fun a => ⟨hk_pos a, hk_le_M a, hk_mul a⟩, ha_ord_anti, ?_, ?_, hL_bounds⟩
  · dsimp only [ιPoly]
    rw [← RingHom.comp_assoc, heval_comp]
    exact RingHom.ext fun _ => rfl
  · intro a
    dsimp only [ιDeg]
    rw [← RingHom.comp_assoc, heval_comp]
    exact RingHom.ext fun _ => rfl


end ChowlaChowla
