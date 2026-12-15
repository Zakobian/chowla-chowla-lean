/-
  ChowlaSaddleKernels.lean — Lean 4.36.0 + Mathlib v4.36.0
  Complete Active/Inactive Saddle Borel Kernel Package (`exists_saddle_kernel`):
  holomorphic & polynomially-bounded kernels `b_{ν, L}` on `ball 0 ρ ∪ openCone α`, nonzero lead
  at `ν = 0`, and exact horizontal cut-jump limits + dominated bounds for strip-Cauchy.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaMorseCharts

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-! ### Shared private utilities -/

private lemma complex_re_add_im (z : ℂ) : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by
  apply Complex.ext <;> simp

private lemma real_sin_abs_of_lt_pi_k {θ : ℝ} (h : |θ| < Real.pi) : Real.sin |θ| = |Real.sin θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0]))]
  · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
    have h1 : 0 ≤ Real.sin (-θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith [abs_of_nonpos h0])
    rw [Real.sin_neg] at h1; linarith

private lemma eventually_nhdsLT_of_real {p : ℝ → Prop} {b : ℝ} (h : ∀ᶠ x in 𝓝[<] b, p x) :
    ∃ a < b, ∀ x, a < x → x < b → p x := by
  obtain ⟨δ, hδ, hprop⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨b - δ, sub_lt_self b hδ, fun x hax hxb =>
    hprop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)]; linarith, hxb⟩⟩

private lemma eventually_nhdsGT_of_real {p : ℝ → Prop} {a : ℝ} (h : ∀ᶠ x in 𝓝[>] a, p x) :
    ∃ b > a, ∀ x, a < x → x < b → p x := by
  obtain ⟨δ, hδ, hprop⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨a + δ, lt_add_of_pos_right a hδ, fun x hax hxb =>
    hprop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]; linarith, hax⟩⟩

private lemma diffAt_of_diffOn_closedBall {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall c r)) (hz : z ∈ Metric.ball c r) :
    DifferentiableAt ℂ f z :=
  (hf z (Metric.ball_subset_closedBall hz)).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)

private lemma contAt_of_contOn_closedBall {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.closedBall c r)) (hz : z ∈ Metric.ball c r) :
    ContinuousAt f z :=
  (hf z (Metric.ball_subset_closedBall hz)).continuousAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)

private lemma horizSheet_phasePoly_xy {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hy : Even d ∨ y ≤ 0) (hx : |y| ^ d ≤ x)
    (havoid : ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
      y = (saddleValue d 1 μ.val).im → x < (saddleValue d 1 μ.val).re) :
    phasePoly d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)) = (x : ℂ) + (y : ℂ) * Complex.I := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  exact horizSheet_phasePoly hd (w := (x : ℂ) + (y : ℂ) * Complex.I)
    (by rwa [him]) (by rwa [hre, him]) (by rwa [hre, him])

private lemma horizSheet_continuousOn_Icc {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (a b : ℝ)
    (hy : Even d ∨ y ≤ 0) (ha : |y| ^ d ≤ a) (hab : a ≤ b)
    (havoid : ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
      y = (saddleValue d 1 μ.val).im → b < (saddleValue d 1 μ.val).re) :
    ContinuousOn (fun t : ℝ => horizSheet d ((t : ℂ) + (y : ℂ) * Complex.I)) (Icc a b) := by
  have hR : 0 ≤ b - |y| ^ d := by linarith
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) 1
    ((-y : ℝ) : ℂ) (R := b - |y| ^ d) hR (phasePoly_neg_real hd hy)
    (horizRay_avoids_saddles hd (y := y) (R := b) havoid)
  have hαc : ContinuousOn α (Icc 0 (b - |y| ^ d)) := fun r hr => (hαd r hr).continuousWithinAt
  have heq : Set.EqOn (fun t : ℝ => horizSheet d ((t : ℂ) + (y : ℂ) * Complex.I))
      (fun t => α (t - |y| ^ d)) (Icc a b) := fun t ht =>
    horizSheet_eq_of_lift hd (y := y) (R := b) hy (by linarith) havoid hα0
      (fun r hr => by simpa using hαP r hr) hαc (x := t) ⟨by linarith [ht.1], ht.2⟩
  have hcomp : ContinuousOn (fun t : ℝ => α (t - |y| ^ d)) (Icc a b) :=
    hαc.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hcomp.congr heq

private lemma continuousAt_pow_mul_inv_phasePolyDeriv {d : ℕ} (hd : 3 ≤ d) (L : ℕ) {y : ℂ}
    (hP' : phasePolyDeriv d y ≠ 0) :
    ContinuousAt (fun z => z ^ L * (phasePolyDeriv d z)⁻¹) y :=
  Filter.Tendsto.mul ((continuous_pow L).continuousAt (x := y))
    (Filter.Tendsto.inv₀ (hasDerivAt_phasePolyDeriv (d := d) (by omega) y).continuousAt hP')

private lemma tendsto_add_im_plus_nhdsGT (a b : ℝ) :
    Tendsto (fun ε : ℝ => (a : ℂ) + ((b + ε : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) + (b : ℂ) * Complex.I)) := by
  have hc : Continuous (fun ε : ℝ => (a : ℂ) + ((b + ε : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_add_im_minus_nhdsGT (a b : ℝ) :
    Tendsto (fun ε : ℝ => (a : ℂ) + ((b - ε : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) + (b : ℂ) * Complex.I)) := by
  have hc : Continuous (fun ε : ℝ => (a : ℂ) + ((b - ε : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_add_im_sgn_nhdsGT (a b sgn : ℝ) :
    Tendsto (fun ε : ℝ => (a : ℂ) + ((b + sgn * ε : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) + (b : ℂ) * Complex.I)) := by
  have hc : Continuous (fun ε : ℝ => (a : ℂ) + ((b + sgn * ε : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_z_add_epsI_nhdsGT (z : ℂ) :
    Tendsto (fun ε : ℝ => z + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hc : Continuous (fun ε : ℝ => z + (ε : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_z_sub_epsI_nhdsGT (z : ℂ) :
    Tendsto (fun ε : ℝ => z - (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hc : Continuous (fun ε : ℝ => z - (ε : ℂ) * Complex.I) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_z_add_sgn_epsI_nhdsGT (z : ℂ) (sgn : ℝ) :
    Tendsto (fun ε : ℝ => z + ((sgn * ε : ℝ) : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hc : Continuous (fun ε : ℝ => z + ((sgn * ε : ℝ) : ℂ) * Complex.I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma tendsto_neg_real_upper (s : ℝ) :
    Tendsto (fun ε : ℝ => -(s : ℂ) + (ε : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ))) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_z_add_epsI_nhdsGT (-(s : ℂ)),
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => by simp [hε]⟩

private lemma tendsto_neg_real_lower (s : ℝ) :
    Tendsto (fun ε : ℝ => -(s : ℂ) - (ε : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ))) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_z_sub_epsI_nhdsGT (-(s : ℂ)),
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => by simp [hε]⟩

private lemma exists_height_sep {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
        IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
        (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) := by
  let c_ν := (saddleValue d 1 ν.val).im
  let S_oth : Finset (Fin (d - 1)) := Finset.univ.erase ν
  let d_oth : ℝ := if h : S_oth.Nonempty then
    S_oth.inf' h (fun μ => |(saddleValue d 1 μ.val).im - c_ν|) else 1
  have hd_oth : 0 < d_oth := by
    dsimp [d_oth]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; intro μ hμ
      exact abs_pos.mpr (sub_ne_zero.mpr fun hEq => Finset.ne_of_mem_erase hμ (saddleValue_im_inj hd hEq))
    · exact zero_lt_one
  let d_zero : ℝ := if Even d then 1 else -c_ν
  have hd_zero : 0 < d_zero := by
    dsimp [d_zero]; split_ifs with hev
    · exact zero_lt_one
    · have hodd : Odd d := Nat.not_even_iff_odd.mp hev
      have hne0 := saddleValue_im_ne_zero_of_odd hd hodd ν.val
      rcases hy_ok with h | hle
      · exact (hev h).elim
      · exact neg_pos.mpr (lt_of_le_of_ne hle hne0)
  refine ⟨min d_oth d_zero, lt_min hd_oth hd_zero, fun ε hε hlt => ?_⟩
  have hlt_oth : ε < d_oth := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt_zero : ε < d_zero := lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨fun μ _ hEq => ?_, fun μ _ hEq => ?_, ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν; linarith
    · have hmem_er : μ ∈ S_oth := Finset.mem_erase.mpr ⟨hμν, Finset.mem_univ _⟩
      have hle : d_oth ≤ |(saddleValue d 1 μ.val).im - c_ν| := by
        dsimp [d_oth]; split_ifs with h
        · exact Finset.inf'_le _ hmem_er
        · exact (h ⟨μ, hmem_er⟩).elim
      rw [← hEq] at hle
      rw [show c_ν - ε - c_ν = -ε by ring, abs_neg, abs_of_pos hε] at hle; linarith
  · by_cases hμν : μ = ν
    · subst hμν; linarith
    · have hmem_er : μ ∈ S_oth := Finset.mem_erase.mpr ⟨hμν, Finset.mem_univ _⟩
      have hle : d_oth ≤ |(saddleValue d 1 μ.val).im - c_ν| := by
        dsimp [d_oth]; split_ifs with h
        · exact Finset.inf'_le _ hmem_er
        · exact (h ⟨μ, hmem_er⟩).elim
      rw [← hEq] at hle
      rw [show c_ν + ε - c_ν = ε by ring, abs_of_pos hε] at hle; linarith
  · by_cases hev : Even d
    · exact Or.inl hev
    · dsimp [d_zero] at hlt_zero; split_ifs at hlt_zero
      exact Or.inr (by linarith)

/-! ### Case A (Active Saddle) modular helpers -/

private lemma active_morse_inv_deriv {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    {ρ_m r_ev : ℝ} {Ψ : ℂ → ℂ} (hr_ev_lt : r_ev < ρ_m)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) r_ev) (hζ0 : ζ ≠ 0) :
    (phasePolyDeriv d (Ψ ζ))⁻¹ = deriv Ψ ζ / (2 * ζ) := by
  have hζ_m : ζ ∈ Metric.ball (0 : ℂ) ρ_m := Metric.ball_subset_ball hr_ev_lt.le hζ
  have h1 : HasDerivAt (fun z => phasePoly d (Ψ z)) (phasePolyDeriv d (Ψ ζ) * deriv Ψ ζ) ζ :=
    (hasDerivAt_phasePoly (d := d) (by omega) (Ψ ζ)).comp ζ
      (diffAt_of_diffOn_closedBall hΨ_diff hζ_m).hasDerivAt
  have h2 : HasDerivAt (fun z => phasePoly d (Ψ z)) (2 * ζ) ζ := by
    have hpow : HasDerivAt (fun z : ℂ => saddleValue d 1 ν.val + z ^ 2) (2 * ζ) ζ :=
      ((hasDerivAt_pow 2 ζ).const_add (saddleValue d 1 ν.val)).congr_deriv (by simp)
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ_m] with z hz
    exact hΨ_P z (Metric.ball_subset_closedBall hz)
  have hchain : phasePolyDeriv d (Ψ ζ) * deriv Ψ ζ = 2 * ζ := h1.unique h2
  have hP'ne : phasePolyDeriv d (Ψ ζ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hchain; exact mul_ne_zero two_ne_zero hζ0 hchain.symm
  field_simp [hP'ne, hζ0]; linear_combination -hchain

private lemma active_left_sign {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {ρ_m r_U a_m δ_cut : ℝ} {Ψ : ℂ → ℂ}
    (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4)
    (hδ_lt_gap : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hδ_le_a : δ_cut ≤ ((saddleValue d 1 ν.val).re - a_m) / 2)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hΨ_inj : Set.InjOn Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_surj : ∀ y ∈ Metric.ball (saddlePoint d 1 ν.val) r_U, ∃ ζ ∈ Metric.ball (0 : ℂ) ρ_m, Ψ ζ = y)
    (ha_m_prop : ∀ x : ℝ, a_m < x → x < (saddleValue d 1 ν.val).re →
      dist (horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I)) (saddlePoint d 1 ν.val) < r_U) :
    ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      ∀ s ∈ Ioc (0 : ℝ) δ_cut,
        horizSheet d ((((saddleValue d 1 ν.val).re - s : ℝ) : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I) =
          Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ)) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  have hroot_mem : ∀ s ∈ Ioc (0 : ℝ) δ_cut,
      horizSheet d (((σ_re - s : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) = Ψ (Complex.I * ((Real.sqrt s : ℝ) : ℂ)) ∨
      horizSheet d (((σ_re - s : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) = Ψ (-Complex.I * ((Real.sqrt s : ℝ) : ℂ)) := by
    intro s hs
    have hx_gt : a_m < σ_re - s := by linarith [hs.2]
    have hx_lt : σ_re - s < σ_re := by linarith [hs.1]
    have hball : horizSheet d (((σ_re - s : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) ∈
        Metric.ball (saddlePoint d 1 ν.val) r_U := ha_m_prop (σ_re - s) hx_gt hx_lt
    obtain ⟨ζ, hζ_ball, hΨζ⟩ := hΨ_surj _ hball
    have hP_eq : phasePoly d (Ψ ζ) = σ - (s : ℂ) := by
      rw [hΨζ]
      have hx_ge : |c_ν| ^ d ≤ σ_re - s := by linarith [hs.2, hδ_lt_gap]
      have hav : ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
          c_ν = (saddleValue d 1 μ.val).im → σ_re - s < (saddleValue d 1 μ.val).re := fun μ _ him => by
        have hμ := (saddleValue_im_inj hd him).symm; subst hμ; exact hx_lt
      rw [horizSheet_phasePoly_xy hd hy_ok hx_ge hav, ← complex_re_add_im σ]
      dsimp [σ_re, c_ν]; push_cast; ring
    have hζ_sq : ζ ^ 2 = -(s : ℂ) := by
      have h1 := hΨ_P ζ (Metric.ball_subset_closedBall hζ_ball)
      rw [hP_eq] at h1; linear_combination -h1
    have hsq_rhs : (Complex.I * ((Real.sqrt s : ℝ) : ℂ)) ^ 2 = -(s : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.1.le]; ring
    have hfac : (ζ - Complex.I * ((Real.sqrt s : ℝ) : ℂ)) * (ζ + Complex.I * ((Real.sqrt s : ℝ) : ℂ)) = 0 := by
      linear_combination hζ_sq - hsq_rhs
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by rw [← hΨζ, sub_eq_zero.mp h1])
    · exact Or.inr (by rw [← hΨζ, show ζ = -Complex.I * ((Real.sqrt s : ℝ) : ℂ) by linear_combination h2])
  have hcont_l : ContinuousOn (fun s : ℝ => horizSheet d (((σ_re - s : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I))
      (Ioc 0 δ_cut) := by
    intro s hs
    have hx_ge : |c_ν| ^ d ≤ σ_re - δ_cut := by linarith [hδ_lt_gap]
    have hR_lt : σ_re - s / 2 < σ_re := by linarith [hs.1]
    have hhs_c := horizSheet_continuousOn_Icc hd (σ_re - δ_cut) (σ_re - s / 2) hy_ok hx_ge (by linarith [hs.1, hs.2])
      (fun μ _ him => by have hμ := (saddleValue_im_inj hd him).symm; subst hμ; exact hR_lt)
    have hc_sub : ContinuousOn (fun t : ℝ => horizSheet d (((σ_re - t : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I))
        (Icc (s / 2) δ_cut) :=
      hhs_c.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (hc_sub s ⟨by linarith [hs.1], hs.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hs.1))) self_mem_nhdsWithin)
      fun t ht => ⟨ht.1.le, ht.2.2⟩)
  have hsr_lt : ∀ s ∈ Ioc (0 : ℝ) δ_cut, Real.sqrt s < ρ_m := fun s hs => by
    have hs_lt : s < ρ_m ^ 2 := by nlinarith [hs.2, hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc Real.sqrt s < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt hs.1.le hs_lt
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hdisj_pm : ∀ s ∈ Ioc (0 : ℝ) δ_cut,
      Ψ (Complex.I * ((Real.sqrt s : ℝ) : ℂ)) ≠ Ψ (-Complex.I * ((Real.sqrt s : ℝ) : ℂ)) := fun s hs hEq => by
    have h1 : Complex.I * ((Real.sqrt s : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
      exact (hsr_lt s hs).le
    have h2 : -Complex.I * ((Real.sqrt s : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
      exact (hsr_lt s hs).le
    have heq_arg := hΨ_inj h1 h2 hEq
    have hne : (2 : ℂ) * Complex.I * ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs.1).ne')
    exact hne (by linear_combination heq_arg)
  have hcont_p : ContinuousOn (fun s : ℝ => Ψ (Complex.I * ((Real.sqrt s : ℝ) : ℂ))) (Ioc 0 δ_cut) :=
    hΨ_diff.continuousOn.comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn)
      fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
        exact (hsr_lt s hs).le
  have hcont_m : ContinuousOn (fun s : ℝ => Ψ (-Complex.I * ((Real.sqrt s : ℝ) : ℂ))) (Ioc 0 δ_cut) :=
    hΨ_diff.continuousOn.comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn)
      fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
        exact (hsr_lt s hs).le
  let E₁ : Set (Ioc (0 : ℝ) δ_cut) :=
    {s | horizSheet d (((σ_re - s.val : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) = Ψ (Complex.I * ((Real.sqrt s.val : ℝ) : ℂ))}
  let E₂ : Set (Ioc (0 : ℝ) δ_cut) :=
    {s | horizSheet d (((σ_re - s.val : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) = Ψ (-Complex.I * ((Real.sqrt s.val : ℝ) : ℂ))}
  have hE1_cl : IsClosed E₁ := isClosed_eq hcont_l.domRestrict hcont_p.domRestrict
  have hE2_cl : IsClosed E₂ := isClosed_eq hcont_l.domRestrict hcont_m.domRestrict
  have hE1_compl : E₁ᶜ = E₂ := by
    ext s; simp only [mem_compl_iff, E₁, E₂, Set.mem_ofPred_eq]
    exact ⟨fun hne => (hroot_mem s.val s.property).resolve_left hne,
      fun h2 h1 => hdisj_pm s.val s.property (h1.symm.trans h2)⟩
  have hE1_open : IsOpen E₁ := by rw [← isClosed_compl_iff, hE1_compl]; exact hE2_cl
  have : ConnectedSpace (Ioc (0 : ℝ) δ_cut) :=
    isConnected_iff_connectedSpace.mp ⟨⟨δ_cut, hδ_cut, le_rfl⟩, isPreconnected_Ioc⟩
  rcases hroot_mem δ_cut ⟨hδ_cut, le_rfl⟩ with hp | hm
  · have huniv := IsClopen.eq_univ ⟨hE1_cl, hE1_open⟩ ⟨⟨δ_cut, hδ_cut, le_rfl⟩, hp⟩
    refine ⟨1, Or.inl rfl, fun s hs => ?_⟩
    have hmem : (⟨s, hs⟩ : Ioc (0 : ℝ) δ_cut) ∈ E₁ := by rw [huniv]; trivial
    simpa [E₁] using hmem
  · have hE2_open : IsOpen E₂ := by rw [← hE1_compl]; exact hE1_cl.isOpen_compl
    have huniv := IsClopen.eq_univ ⟨hE2_cl, hE2_open⟩ ⟨⟨δ_cut, hδ_cut, le_rfl⟩, hm⟩
    refine ⟨-1, Or.inr rfl, fun s hs => ?_⟩
    have hmem : (⟨s, hs⟩ : Ioc (0 : ℝ) δ_cut) ∈ E₂ := by rw [huniv]; trivial
    simpa [E₂, neg_mul] using hmem

private lemma active_cone_star {d : ℕ} {ν : Fin (d - 1)} {α_d r_base : ℝ}
    (hα_d : 0 < α_d) (hα_d4 : α_d ≤ Real.pi / 4) (hr_base : 0 < r_base)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val) :
    ∀ t ∈ openCone (α_d / 2), ∀ r ∈ Icc (0 : ℝ) 1, ∀ μ : Fin (d - 1),
      (saddleValue d 1 ν.val + (r_base : ℂ)) + (r : ℂ) * ((saddleValue d 1 ν.val + t) - (saddleValue d 1 ν.val + (r_base : ℂ))) ≠
        saddleValue d 1 μ.val := by
  let σ := saddleValue d 1 ν.val
  let α := α_d / 2
  have hα : 0 < α := half_pos hα_d
  have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  intro t ht r hr μ
  have hrb_mem : (r_base : ℂ) ∈ openCone α :=
    ⟨Complex.ofReal_ne_zero.mpr hr_base.ne', by rw [Complex.arg_ofReal_of_nonneg hr_base.le, abs_zero]; exact hα⟩
  have hconv_mem : ((1 - r : ℝ) : ℂ) * (r_base : ℂ) + (r : ℂ) * t ∈ openCone α := by
    have hc := convex_openCone hα hα_lt hrb_mem ht (sub_nonneg.mpr hr.2) hr.1 (by ring)
    simpa [Complex.real_smul] using hc
  have hrew : (σ + (r_base : ℂ)) + (r : ℂ) * ((σ + t) - (σ + (r_base : ℂ))) =
      σ + (((1 - r : ℝ) : ℂ) * (r_base : ℂ) + (r : ℂ) * t) := by push_cast; ring
  rw [hrew]
  by_cases hμν : μ = ν
  · subst hμν; intro h0; exact hconv_mem.1 (by linear_combination h0)
  · exact hcone_avoid ν μ (Ne.symm hμν) _ hconv_mem.1 (le_of_lt (lt_trans hconv_mem.2 (half_lt_self hα_d)))

private lemma active_starLift_eq_morse {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    {α_d ρ_m δ_cut : ℝ} {Ψ : ℂ → ℂ} {η_s : ℂ}
    (hα_d : 0 < α_d) (hα_d4 : α_d ≤ Real.pi / 4) (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4) (hη_pm : η_s = 1 ∨ η_s = -1)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hcone_star : ∀ t ∈ openCone (α_d / 2), ∀ r ∈ Icc (0 : ℝ) 1, ∀ μ : Fin (d - 1),
      (saddleValue d 1 ν.val + ((δ_cut / 2 : ℝ) : ℂ)) +
        (r : ℂ) * ((saddleValue d 1 ν.val + t) - (saddleValue d 1 ν.val + ((δ_cut / 2 : ℝ) : ℂ))) ≠
        saddleValue d 1 μ.val) :
    ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut,
      starLift d (saddleValue d 1 ν.val + ((δ_cut / 2 : ℝ) : ℂ)) (Ψ (η_s * ((Real.sqrt (δ_cut / 2) : ℝ) : ℂ)))
        (saddleValue d 1 ν.val + t) = Ψ (η_s * csqrt t) := by
  let σ := saddleValue d 1 ν.val
  let α := α_d / 2
  let r_base := δ_cut / 2
  have hα : 0 < α := half_pos hα_d
  have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hr_base : 0 < r_base := half_pos hδ_cut
  have hη_sq : η_s ^ 2 = 1 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hη_norm : ‖η_s‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hy_base_P : phasePoly d (Ψ (η_s * ((Real.sqrt r_base : ℝ) : ℂ))) = σ + (r_base : ℂ) := by
    have hlt_sq : r_base < ρ_m ^ 2 := by dsimp [r_base]; nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    have hmem : η_s * ((Real.sqrt r_base : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hη_norm, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt r_base ≤ Real.sqrt (ρ_m ^ 2) := Real.sqrt_le_sqrt hlt_sq.le
        _ = ρ_m := Real.sqrt_sq hρ_m.le
    rw [hΨ_P _ hmem, mul_pow, hη_sq, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hr_base.le]
  intro t ⟨htc, htb⟩
  have hrb_mem : (r_base : ℂ) ∈ openCone α ∩ Metric.ball (0 : ℂ) δ_cut :=
    ⟨⟨Complex.ofReal_ne_zero.mpr hr_base.ne', by rw [Complex.arg_ofReal_of_nonneg hr_base.le, abs_zero]; exact hα⟩,
     by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_base.le]; exact half_lt_self hδ_cut⟩
  let seg : ℝ → ℂ := fun r => ((1 - r : ℝ) : ℂ) * (r_base : ℂ) + (r : ℂ) * t
  have hseg_in : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ openCone α ∩ Metric.ball (0 : ℂ) δ_cut := by
    intro r hr
    have h1 := convex_openCone hα hα_lt hrb_mem.1 htc (sub_nonneg.mpr hr.2) hr.1 (by ring)
    have h2 := convex_ball (0 : ℂ) δ_cut hrb_mem.2 htb (sub_nonneg.mpr hr.2) hr.1 (by ring)
    exact ⟨by simpa [seg, Complex.real_smul] using h1, by simpa [seg, Complex.real_smul] using h2⟩
  have hseg_slit : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ Complex.slitPlane := fun r hr =>
    Or.inl ((openCone_iff_re_im hα hα_lt (seg r)).mp (hseg_in r hr).1).1
  have hcs_mem : ∀ r ∈ Icc (0 : ℝ) 1, η_s * csqrt (seg r) ∈ Metric.closedBall (0 : ℂ) ρ_m := fun r hr => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hη_norm, one_mul, csqrt_norm (hseg_in r hr).1.1]
    have hlt : ‖seg r‖ < ρ_m ^ 2 := by
      have h1 : ‖seg r‖ < δ_cut := by simpa [Metric.mem_ball, dist_zero_right] using (hseg_in r hr).2
      nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc Real.sqrt ‖seg r‖ ≤ Real.sqrt (ρ_m ^ 2) := Real.sqrt_le_sqrt hlt.le
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hseg_cont : Continuous seg :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hβ_cont : ContinuousOn (fun r : ℝ => Ψ (η_s * csqrt (seg r))) (Icc 0 1) :=
    hΨ_diff.continuousOn.comp
      (continuousOn_const.mul fun r hr =>
        (ContinuousAt.comp (g := csqrt) (f := seg)
          (csqrt_hasDerivAt (hseg_slit r hr)).continuousAt (hseg_cont.continuousAt (x := r))).continuousWithinAt)
      hcs_mem
  have hβ0 : Ψ (η_s * csqrt (seg 0)) = Ψ (η_s * ((Real.sqrt r_base : ℝ) : ℂ)) := by
    dsimp [seg]; simp [csqrt_ofReal_pos hr_base]
  have hβP : ∀ r ∈ Icc (0 : ℝ) 1, phasePoly d (Ψ (η_s * csqrt (seg r))) =
      (σ + (r_base : ℂ)) + (r : ℂ) * ((σ + t) - (σ + (r_base : ℂ))) := fun r hr => by
    rw [hΨ_P _ (hcs_mem r hr), mul_pow, hη_sq, one_mul, csqrt_sq (hseg_in r hr).1.1]
    dsimp [seg]; push_cast; ring
  have heq := starLift_eq_of_lift hd hy_base_P (hcone_star t htc) hβ0 hβ_cont hβP
  have hseg1 : seg 1 = t := by dsimp [seg]; simp
  rw [hseg1] at heq; exact heq

private lemma active_kernel_holo_bound {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    {α_d ρ_m δ_cut : ℝ} {Ψ : ℂ → ℂ} {c₀ η : ℂ}
    (hα_d : 0 < α_d) (hα_d4 : α_d ≤ Real.pi / 4) (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4) (hη_pm : η = 1 ∨ η = -1)
    (hΨ0 : Ψ 0 = saddlePoint d 1 ν.val)
    (hΨ_sd : HasStrictDerivAt Ψ c₀⁻¹ 0)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val)
    (Y_p Y_m : ℂ → ℂ)
    (hYp_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_p t) = saddleValue d 1 ν.val + t)
    (hYm_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_m t) = saddleValue d 1 ν.val + t)
    (hYp_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_p (phasePolyDeriv d (Y_p t))⁻¹ t)
    (hYm_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_m (phasePolyDeriv d (Y_m t))⁻¹ t)
    (hYp_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_p t = Ψ (η * csqrt t))
    (hYm_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_m t = Ψ (-η * csqrt t)) :
    ∃ b : ℕ → ℂ → ℂ,
      DifferentiableOn ℂ (deriv Ψ) (Metric.closedBall 0 (Real.sqrt (δ_cut / 2))) ∧
      (∀ (L : ℕ) (t : ℂ), t ∈ openCone (α_d / 2) →
        b L t = csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹)) ∧
      (∀ L : ℕ, b L 0 = (saddlePoint d 1 ν.val) ^ L * (-(η * c₀⁻¹))) ∧
      (∀ L : ℕ, DifferentiableOn ℂ (b L) (Metric.ball 0 ((Real.sqrt (δ_cut / 2)) ^ 2 / 2) ∪ openCone (α_d / 2))) ∧
      (∀ L : ℕ, ∃ M_b : ℝ, 0 < M_b ∧
        ∀ t ∈ Metric.ball (0 : ℂ) ((Real.sqrt (δ_cut / 2)) ^ 2 / 2) ∪ openCone (α_d / 2),
          ‖b L t‖ ≤ M_b * (1 + ‖t‖) ^ (L + 2)) := by
  let σ := saddleValue d 1 ν.val
  let α := α_d / 2
  have hα : 0 < α := half_pos hα_d
  have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hη_ne : η ≠ 0 := by rcases hη_pm with rfl | rfl <;> norm_num
  let r_ev := Real.sqrt (δ_cut / 2)
  have hr_ev : 0 < r_ev := Real.sqrt_pos.mpr (half_pos hδ_cut)
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  let ρ := r_ev ^ 2
  have hρ : 0 < ρ := sq_pos_of_pos hr_ev
  have hρ_eq : ρ = δ_cut / 2 := Real.sq_sqrt (half_pos hδ_cut).le
  let g_ev : ℕ → ℂ → ℂ := fun L ζ =>
    -(η / 2) * ((Ψ (η * ζ)) ^ L * deriv Ψ (η * ζ) + (Ψ (-η * ζ)) ^ L * deriv Ψ (-η * ζ))
  let b : ℕ → ℂ → ℂ := fun L t =>
    if t ∈ Metric.ball (0 : ℂ) ρ then evenDescend (g_ev L) r_ev t
    else csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹)
  have hΨ'_diff : DifferentiableOn ℂ (deriv Ψ) (Metric.closedBall 0 r_ev) := by
    have ha : AnalyticOnNhd ℂ Ψ (Metric.ball 0 ρ_m) :=
      (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr (hΨ_diff.mono Metric.ball_subset_closedBall)
    intro ζ hζ
    have hmem : ζ ∈ Metric.ball (0 : ℂ) ρ_m :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hζ) hr_ev_lt)
    exact (ha ζ hmem).deriv.differentiableAt.differentiableWithinAt
  have hg_diff : ∀ L : ℕ, DifferentiableOn ℂ (g_ev L) (Metric.closedBall 0 r_ev) := fun L ζ hζ => by
    have hmap_p : MapsTo (fun z => η * z) (Metric.closedBall 0 r_ev) (Metric.closedBall 0 r_ev) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hη_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hmap_m : MapsTo (fun z => -η * z) (Metric.closedBall 0 r_ev) (Metric.closedBall 0 r_ev) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_neg, hη_norm, one_mul]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1 : DifferentiableWithinAt ℂ (fun z => (Ψ (η * z)) ^ L * deriv Ψ (η * z)) (Metric.closedBall 0 r_ev) ζ :=
      (((hΨ_diff.mono (Metric.closedBall_subset_closedBall hr_ev_lt.le) (η * ζ) (hmap_p hζ)).comp ζ
        (differentiableWithinAt_id.const_mul η) hmap_p).pow L).mul
        ((hΨ'_diff (η * ζ) (hmap_p hζ)).comp ζ (differentiableWithinAt_id.const_mul η) hmap_p)
    have h2 : DifferentiableWithinAt ℂ (fun z => (Ψ (-η * z)) ^ L * deriv Ψ (-η * z)) (Metric.closedBall 0 r_ev) ζ :=
      (((hΨ_diff.mono (Metric.closedBall_subset_closedBall hr_ev_lt.le) (-η * ζ) (hmap_m hζ)).comp ζ
        (differentiableWithinAt_id.const_mul (-η)) hmap_m).pow L).mul
        ((hΨ'_diff (-η * ζ) (hmap_m hζ)).comp ζ (differentiableWithinAt_id.const_mul (-η)) hmap_m)
    exact (h1.add h2).const_mul _
  have hev_g : ∀ (L : ℕ) (ζ : ℂ), g_ev L (-ζ) = g_ev L ζ := fun L ζ => by
    have h1 : η * (-ζ) = -η * ζ := by ring
    have h2 : -η * (-ζ) = η * ζ := by ring
    dsimp [g_ev]; rw [h1, h2, add_comm]
  have hb_overlap : ∀ (L : ℕ) (t : ℂ), t ∈ openCone α ∩ Metric.ball (0 : ℂ) ρ →
      evenDescend (g_ev L) r_ev t =
        csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹) := by
    intro L t ⟨htc, htb⟩
    have htb_d : t ∈ Metric.ball (0 : ℂ) δ_cut :=
      Metric.ball_subset_ball (by rw [hρ_eq]; exact half_le_self hδ_cut.le) htb
    have hcs_ball : csqrt t ∈ Metric.ball (0 : ℂ) r_ev := by
      rw [Metric.mem_ball, dist_zero_right, csqrt_norm htc.1]
      have ht_lt : ‖t‖ < r_ev ^ 2 := by simpa [Metric.mem_ball, dist_zero_right, ρ] using htb
      calc Real.sqrt ‖t‖ < Real.sqrt (r_ev ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg t) ht_lt
        _ = r_ev := Real.sqrt_sq hr_ev.le
    have hdesc := evenDescend_sq hr_ev (hg_diff L) (fun ζ _ => hev_g L ζ) hcs_ball
    rw [csqrt_sq htc.1, hev_g L (csqrt t), show (g_ev L (csqrt t) + g_ev L (csqrt t)) / 2 = g_ev L (csqrt t) by ring] at hdesc
    rw [hdesc, hYp_loc t ⟨htc, htb_d⟩, hYm_loc t ⟨htc, htb_d⟩]
    have hcs_p_ball : η * csqrt t ∈ Metric.ball (0 : ℂ) r_ev := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη_norm, one_mul]
      simpa [Metric.mem_ball, dist_zero_right] using hcs_ball
    have hcs_m_ball : -η * csqrt t ∈ Metric.ball (0 : ℂ) r_ev := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_neg, hη_norm, one_mul]
      simpa [Metric.mem_ball, dist_zero_right] using hcs_ball
    have hcs_ne : csqrt t ≠ 0 := Complex.exp_ne_zero _
    rw [active_morse_inv_deriv hd hr_ev_lt hΨ_diff hΨ_P hcs_p_ball (mul_ne_zero hη_ne hcs_ne),
      active_morse_inv_deriv hd hr_ev_lt hΨ_diff hΨ_P hcs_m_ball (mul_ne_zero (neg_ne_zero.mpr hη_ne) hcs_ne)]
    dsimp [g_ev]
    rcases hη_pm with rfl | rfl
    · field_simp [hcs_ne]; ring
    · field_simp [hcs_ne]; ring
  have hP'_cone_ne : ∀ (Y : ℂ → ℂ), (∀ t ∈ openCone α, phasePoly d (Y t) = σ + t) →
      ∀ t ∈ openCone α, phasePolyDeriv d (Y t) ≠ 0 := fun Y hYP t htc h0 => by
    obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
    have hP := hYP t htc
    rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val] at hP
    by_cases hμν : μ = ν
    · subst hμν; exact htc.1 (by linear_combination -hP)
    · exact hcone_avoid ν μ (Ne.symm hμν) t htc.1 (le_of_lt (lt_trans htc.2 (half_lt_self hα_d))) hP.symm
  refine ⟨b, hΨ'_diff, fun L t htc => ?_, ?_, ?_, ?_⟩
  · dsimp [b]; split_ifs with htb
    · exact hb_overlap L t ⟨htc, htb⟩
    · rfl
  · intro L
    dsimp [b]
    split_ifs with h0b
    · have h0 := evenDescend_sq hr_ev (hg_diff L) (fun ζ _ => hev_g L ζ) (Metric.mem_ball_self hr_ev)
      simp only [zero_pow two_ne_zero, neg_zero] at h0
      rw [h0]; dsimp [g_ev]
      simp only [mul_zero, hΨ0, hΨ_sd.hasDerivAt.deriv]; ring
    · exact (h0b (Metric.mem_ball_self hρ)).elim
  · intro L t ht
    rcases ht with htb | htc
    · have htb' : t ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball (half_le_self hρ.le) htb
      have hev : ∀ᶠ z in 𝓝 t, b L z = evenDescend (g_ev L) r_ev z :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds htb') fun z hz => by
          dsimp [b]; split_ifs; rfl
      exact (((evenDescend_differentiableOn hr_ev ((hg_diff L).continuousOn.mono Metric.sphere_subset_closedBall))
        t htb').differentiableAt (Metric.isOpen_ball.mem_nhds htb') |>.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : ∀ᶠ z in 𝓝 t, b L z =
          csqrt z * ((Y_m z) ^ L * (phasePolyDeriv d (Y_m z))⁻¹ - (Y_p z) ^ L * (phasePolyDeriv d (Y_p z))⁻¹) :=
        Filter.mem_of_superset ((isOpen_openCone hα (by linarith [Real.pi_pos])).mem_nhds htc) fun z hz => by
          dsimp [b]; split_ifs with hzb
          · exact hb_overlap L z ⟨hz, hzb⟩
          · rfl
      have hslit : t ∈ Complex.slitPlane := Or.inl ((openCone_iff_re_im hα hα_lt t).mp htc).1
      have hd_p : DifferentiableAt ℂ (fun z => (Y_p z) ^ L * (phasePolyDeriv d (Y_p z))⁻¹) t :=
        ((hYp_sd t htc).hasDerivAt.differentiableAt.pow L).mul
          (((hasDerivAt_phasePolyDeriv (d := d) (by omega) (Y_p t)).differentiableAt.comp t
            (hYp_sd t htc).hasDerivAt.differentiableAt).inv (hP'_cone_ne Y_p hYp_P_fn t htc))
      have hd_m : DifferentiableAt ℂ (fun z => (Y_m z) ^ L * (phasePolyDeriv d (Y_m z))⁻¹) t :=
        ((hYm_sd t htc).hasDerivAt.differentiableAt.pow L).mul
          (((hasDerivAt_phasePolyDeriv (d := d) (by omega) (Y_m t)).differentiableAt.comp t
            (hYm_sd t htc).hasDerivAt.differentiableAt).inv (hP'_cone_ne Y_m hYm_P_fn t htc))
      exact (((csqrt_hasDerivAt hslit).differentiableAt.mul (hd_m.sub hd_p)).congr_of_eventuallyEq hev).differentiableWithinAt
  · intro L
    have hcb_sub : Metric.closedBall (0 : ℂ) (ρ / 2) ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.closedBall_subset_ball (half_lt_self hρ)
    obtain ⟨M₁, hM₁_bd⟩ := (isCompact_closedBall (0 : ℂ) (ρ / 2)).exists_bound_of_continuousOn
      ((evenDescend_differentiableOn hr_ev ((hg_diff L).continuousOn.mono Metric.sphere_subset_closedBall)).continuousOn.mono hcb_sub)
    let K_cone : Set ℂ := {w : ℂ | ρ / 2 ≤ ‖w - σ‖ ∧ 0 ≤ (w - σ).re ∧ |(w - σ).im| ≤ (w - σ).re * Real.tan α}
    have hK_cl : IsClosed K_cone := by
      have hc1 : IsClosed {w : ℂ | ρ / 2 ≤ ‖w - σ‖} :=
        isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hc2 : IsClosed {w : ℂ | 0 ≤ (w - σ).re} :=
        isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.sub continuous_const))
      have hc3 : IsClosed {w : ℂ | |(w - σ).im| ≤ (w - σ).re * Real.tan α} :=
        isClosed_le (continuous_abs.comp (Complex.continuous_im.comp (continuous_id.sub continuous_const)))
          ((Complex.continuous_re.comp (continuous_id.sub continuous_const)).mul continuous_const)
      exact hc1.inter (hc2.inter hc3)
    have hK_avoid : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_cone := fun μ hmem => by
      have hne_z : saddleValue d 1 μ.val - σ ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (half_pos hρ) hmem.1)
      by_cases hμν : μ = ν
      · subst hμν; exact hne_z (sub_self _)
      · have hre_pos : 0 < (saddleValue d 1 μ.val - σ).re := by
          rcases eq_or_lt_of_le hmem.2.1 with h0 | hpos
          · exfalso
            have him0 : (saddleValue d 1 μ.val - σ).im = 0 := by
              have h1 := hmem.2.2; rw [← h0, zero_mul] at h1; exact abs_nonpos_iff.mp h1
            exact hne_z (Complex.ext h0.symm him0)
          · exact hpos
        have harg_le : |Complex.arg (saddleValue d 1 μ.val - σ)| ≤ α := by
          have habs_lt : |Complex.arg (saddleValue d 1 μ.val - σ)| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
          have hcos_pos : 0 < Real.cos |Complex.arg (saddleValue d 1 μ.val - σ)| :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (Complex.arg (saddleValue d 1 μ.val - σ)), Real.pi_pos], habs_lt⟩
          have htan_le : Real.tan |Complex.arg (saddleValue d 1 μ.val - σ)| ≤ Real.tan α := by
            have him := hmem.2.2
            have hre_eq : (saddleValue d 1 μ.val - σ).re =
                ‖saddleValue d 1 μ.val - σ‖ * Real.cos (Complex.arg (saddleValue d 1 μ.val - σ)) := by
              rw [Complex.cos_arg hne_z, mul_div_cancel₀ _ (norm_pos_iff.mpr hne_z).ne']
            have him_eq : (saddleValue d 1 μ.val - σ).im =
                ‖saddleValue d 1 μ.val - σ‖ * Real.sin (Complex.arg (saddleValue d 1 μ.val - σ)) := by
              rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr hne_z).ne']
            rw [him_eq, hre_eq, abs_mul, abs_of_nonneg (norm_nonneg _), mul_assoc] at him
            have h1 := le_of_mul_le_mul_left him (norm_pos_iff.mpr hne_z)
            rw [Real.tan_eq_sin_div_cos, real_sin_abs_of_lt_pi_k (by linarith [Real.pi_pos]), Real.cos_abs,
              div_le_iff₀ (by rwa [← Real.cos_abs])]
            rwa [mul_comm]
          by_contra hgt; push Not at hgt
          have hmono := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hα_lt⟩
            ⟨by linarith [abs_nonneg (Complex.arg (saddleValue d 1 μ.val - σ)), Real.pi_pos], habs_lt⟩ hgt
          linarith
        exact hcone_avoid ν μ (Ne.symm hμν) (saddleValue d 1 μ.val - σ) hne_z
          (harg_le.trans (half_le_self hα_d.le)) (by dsimp [σ]; ring)
    obtain ⟨c_K, hc_K, hc_K_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_cl hK_avoid
    let M_b : ℝ := max (max M₁ 1) (2 * (2 * (1 + ‖σ‖)) ^ L / c_K + 1)
    have hM_b_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one ((le_max_right M₁ 1).trans (le_max_left _ _))
    refine ⟨M_b, hM_b_pos, fun t ht => ?_⟩
    by_cases ht_small : ‖t‖ ≤ ρ / 2
    · have hmem_cb : t ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := by simpa [Metric.mem_closedBall, dist_zero_right] using ht_small
      have hmem_b : t ∈ Metric.ball (0 : ℂ) ρ := hcb_sub hmem_cb
      dsimp [b]; split_ifs
      calc ‖evenDescend (g_ev L) r_ev t‖ ≤ M₁ := hM₁_bd t hmem_cb
        _ ≤ M_b := (le_max_left M₁ 1).trans (le_max_left _ _)
        _ ≤ M_b * (1 + ‖t‖) ^ (L + 2) :=
            le_mul_of_one_le_right hM_b_pos.le (one_le_pow₀ (by linarith [norm_nonneg t]))
    · push Not at ht_small
      have htc : t ∈ openCone α := by
        rcases ht with htb | htc
        · exfalso
          have : ‖t‖ < ρ / 2 := by rw [Metric.mem_ball, dist_zero_right] at htb; exact htb
          linarith
        · exact htc
      have hb_eq : b L t =
          csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹) := by
        dsimp [b]; split_ifs with hzb
        · exact hb_overlap L t ⟨htc, hzb⟩
        · rfl
      rw [hb_eq, norm_mul, csqrt_norm htc.1]
      have ht_re_im := (openCone_iff_re_im hα hα_lt t).mp htc
      have hσt_K : σ + t ∈ K_cone := ⟨by simpa using ht_small.le, by simpa using ht_re_im.1.le, by simpa using ht_re_im.2.le⟩
      have hYp_P : phasePoly d (Y_p t) = σ + t := hYp_P_fn t htc
      have hYm_P : phasePoly d (Y_m t) = σ + t := hYm_P_fn t htc
      have hP'p_ge : c_K ≤ ‖phasePolyDeriv d (Y_p t)‖ := hc_K_bd (Y_p t) (hYp_P.symm ▸ hσt_K)
      have hP'm_ge : c_K ≤ ‖phasePolyDeriv d (Y_m t)‖ := hc_K_bd (Y_m t) (hYm_P.symm ▸ hσt_K)
      have hYp_le : ‖Y_p t‖ ≤ 2 * (1 + ‖σ‖) * (1 + ‖t‖) := by
        have h1 := phasePoly_root_norm_le_linear hd hYp_P
        have h2 : 1 + ‖σ + t‖ ≤ (1 + ‖σ‖) * (1 + ‖t‖) := by
          have := norm_add_le σ t; nlinarith [norm_nonneg σ, norm_nonneg t]
        linarith
      have hYm_le : ‖Y_m t‖ ≤ 2 * (1 + ‖σ‖) * (1 + ‖t‖) := by
        have h1 := phasePoly_root_norm_le_linear hd hYm_P
        have h2 : 1 + ‖σ + t‖ ≤ (1 + ‖σ‖) * (1 + ‖t‖) := by
          have := norm_add_le σ t; nlinarith [norm_nonneg σ, norm_nonneg t]
        linarith
      have hsqrt_le : Real.sqrt ‖t‖ ≤ 1 + ‖t‖ := by
        nlinarith [Real.sq_sqrt (norm_nonneg t), Real.sqrt_nonneg ‖t‖]
      have hdiff_le : ‖(Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹‖ ≤
          2 * (2 * (1 + ‖σ‖)) ^ L / c_K * (1 + ‖t‖) ^ L := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow, norm_inv, norm_mul, norm_pow, norm_inv]
        have hterm1 : ‖Y_m t‖ ^ L * ‖phasePolyDeriv d (Y_m t)‖⁻¹ ≤ (2 * (1 + ‖σ‖)) ^ L * (1 + ‖t‖) ^ L / c_K := by
          rw [div_eq_mul_inv]
          exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hYm_le L).trans_eq (mul_pow _ _ L))
            (inv_anti₀ hc_K hP'm_ge) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        have hterm2 : ‖Y_p t‖ ^ L * ‖phasePolyDeriv d (Y_p t)‖⁻¹ ≤ (2 * (1 + ‖σ‖)) ^ L * (1 + ‖t‖) ^ L / c_K := by
          rw [div_eq_mul_inv]
          exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hYp_le L).trans_eq (mul_pow _ _ L))
            (inv_anti₀ hc_K hP'p_ge) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        calc ‖Y_m t‖ ^ L * ‖phasePolyDeriv d (Y_m t)‖⁻¹ + ‖Y_p t‖ ^ L * ‖phasePolyDeriv d (Y_p t)‖⁻¹
            ≤ (2 * (1 + ‖σ‖)) ^ L * (1 + ‖t‖) ^ L / c_K + (2 * (1 + ‖σ‖)) ^ L * (1 + ‖t‖) ^ L / c_K :=
              add_le_add hterm1 hterm2
          _ = 2 * (2 * (1 + ‖σ‖)) ^ L / c_K * (1 + ‖t‖) ^ L := by ring
      have hM_ge : 2 * (2 * (1 + ‖σ‖)) ^ L / c_K ≤ M_b := by
        have : 2 * (2 * (1 + ‖σ‖)) ^ L / c_K + 1 ≤ M_b := le_max_right _ _
        linarith
      calc Real.sqrt ‖t‖ * ‖(Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹‖
          ≤ (1 + ‖t‖) * (2 * (2 * (1 + ‖σ‖)) ^ L / c_K * (1 + ‖t‖) ^ L) :=
            mul_le_mul hsqrt_le hdiff_le (norm_nonneg _) (by positivity)
        _ ≤ (1 + ‖t‖) * (M_b * (1 + ‖t‖) ^ L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_ge (by positivity)) (by positivity)
        _ = M_b * (1 + ‖t‖) ^ (L + 1) := by rw [pow_succ]; ring
        _ ≤ M_b * (1 + ‖t‖) ^ (L + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg t]) (by omega)) hM_b_pos.le

private lemma active_local_sheet_id {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {ρ_m r_U a_m δ_cut ε₁ : ℝ} {Ψ : ℂ → ℂ} {η : ℂ}
    (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut) (hε₁ : 0 < ε₁)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4)
    (hδ_lt_gap : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hδ_le_a : δ_cut ≤ ((saddleValue d 1 ν.val).re - a_m) / 2)
    (hη_pm : η = 1 ∨ η = -1)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hΨ_inj : Set.InjOn Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_surj : ∀ y ∈ Metric.ball (saddlePoint d 1 ν.val) r_U, ∃ ζ ∈ Metric.ball (0 : ℂ) ρ_m, Ψ ζ = y)
    (ha_m_prop : ∀ x : ℝ, a_m < x → x < (saddleValue d 1 ν.val).re →
      dist (horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I)) (saddlePoint d 1 ν.val) < r_U)
    (hη_left : ∀ s ∈ Ioc (0 : ℝ) δ_cut,
      horizSheet d ((((saddleValue d 1 ν.val).re - s : ℝ) : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I) =
        Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ))) :
    ∃ (ε₂ ε_cut : ℝ), 0 < ε₂ ∧ 0 < ε_cut ∧ ε_cut ≤ ε₁ ∧ ε_cut ≤ ε₂ ∧ ε_cut ≤ δ_cut / 8 ∧
      (∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_cut / 8) ∧
      (∀ (x ε : ℝ), (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_cut / 8 →
        0 < ε → ε < ε_cut →
        horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
          Ψ (η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) ∧
        horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
          Ψ (-η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) - (ε : ℂ) * Complex.I))) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  let δ_out := δ_cut / 8
  let r_ev := Real.sqrt (δ_cut / 2)
  have hδ_out : 0 < δ_out := div_pos hδ_cut (by norm_num)
  have hr_ev : 0 < r_ev := Real.sqrt_pos.mpr (half_pos hδ_cut)
  have hr_ev_sq : r_ev ^ 2 = δ_cut / 2 := Real.sq_sqrt (half_pos hδ_cut).le
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hδ_out_lt : δ_out < σ_re - |c_ν| ^ d := by dsimp [δ_out]; linarith [hδ_lt_gap]
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hη_ne : η ≠ 0 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hη_sq : η ^ 2 = 1 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hcont_pow : ContinuousAt (fun y : ℝ => |y| ^ d) c_ν := (continuous_abs.pow d).continuousAt
  obtain ⟨ε₂, hε₂, hε₂_pow⟩ := Metric.eventually_nhds_iff.mp
    (hcont_pow.eventually (Iio_mem_nhds (by linarith [hδ_out_lt] : |c_ν| ^ d < σ_re - δ_out)))
  have hw_star_hy : Even d ∨ c_ν < 0 := by
    rcases hy_ok with hev | hle
    · exact Or.inl hev
    · by_cases hev : Even d
      · exact Or.inl hev
      · exact Or.inr (lt_of_le_of_ne hle (saddleValue_im_ne_zero_of_odd hd (Nat.not_even_iff_odd.mp hev) ν.val))
  have hw_star_sd := horizSheet_hasStrictDerivAt hd (w := ((σ_re - δ_out : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)
    (by simpa using hw_star_hy) (by simp; linarith [hδ_out_lt]) (by
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      intro μ _ him; have hμ := (saddleValue_im_inj hd him).symm; subst hμ; linarith)
  have hw_star_val : horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) =
      Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) :=
    hη_left δ_out ⟨hδ_out, by dsimp [δ_out]; linarith⟩
  have hsr_lt : Real.sqrt δ_out < ρ_m := by
    have h1 : δ_out < ρ_m ^ 2 := by dsimp [δ_out]; nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc Real.sqrt δ_out < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt hδ_out.le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hpm_ne : Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) ≠
      Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) := fun hEq => by
    have h1 : η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, hη_norm, Complex.norm_I, one_mul, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsr_lt.le
    have h2 : -η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_mul, norm_neg, hη_norm, Complex.norm_I, one_mul, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsr_lt.le
    have heq_a := hΨ_inj h1 h2 hEq
    have hne0 : (2 : ℂ) * η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hη_ne) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ_out).ne')
    exact hne0 (by linear_combination heq_a)
  let d_pm : ℝ := ‖Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) -
    Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))‖ / 3
  have hd_pm : 0 < d_pm := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpm_ne)) (by norm_num)
  have htend_hs_p : Tendsto (fun ε : ℝ => horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))) := by
    rw [← hw_star_val]
    exact hw_star_sd.hasDerivAt.continuousAt.tendsto.comp (tendsto_add_im_plus_nhdsGT (σ_re - δ_out) c_ν)
  have htend_hs_m : Tendsto (fun ε : ℝ => horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))) := by
    rw [← hw_star_val]
    exact hw_star_sd.hasDerivAt.continuousAt.tendsto.comp (tendsto_add_im_minus_nhdsGT (σ_re - δ_out) c_ν)
  have hΨ_cont_m : ContinuousAt Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) :=
    (diffAt_of_diffOn_closedBall hΨ_diff (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, norm_neg, hη_norm, Complex.norm_I, one_mul, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsr_lt)).continuousAt
  have htend_Ψ_p_other : Tendsto (fun ε : ℝ => Ψ (-η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))) := by
    have hin := ((csqrt_neg_real_upper hδ_out).comp (tendsto_neg_real_upper δ_out)).const_mul (-η)
    rw [show -η * (Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) = -η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ) by ring] at hin
    exact hΨ_cont_m.tendsto.comp hin
  have htend_Ψ_m_other : Tendsto (fun ε : ℝ => Ψ (η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))) := by
    have hin := ((csqrt_neg_real_lower hδ_out).comp (tendsto_neg_real_lower δ_out)).const_mul η
    rw [show η * (-Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) = -η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ) by ring] at hin
    exact hΨ_cont_m.tendsto.comp hin
  have hball_U_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I) ∈ Metric.ball (saddlePoint d 1 ν.val) r_U ∧
      horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) ∈ Metric.ball (saddlePoint d 1 ν.val) r_U ∧
      dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
        (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) < d_pm ∧
      dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
        (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) < d_pm ∧
      dist (Ψ (-η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)))
        (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) < d_pm ∧
      dist (Ψ (η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I)))
        (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) < d_pm := by
    have hmem_U : Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)) ∈ Metric.ball (saddlePoint d 1 ν.val) r_U := by
      rw [← hw_star_val]
      exact ha_m_prop (σ_re - δ_out) (by dsimp [δ_out]; linarith [hδ_le_a]) (by linarith)
    exact Filter.Eventually.and (htend_hs_p.eventually (Metric.isOpen_ball.mem_nhds hmem_U))
      (Filter.Eventually.and (htend_hs_m.eventually (Metric.isOpen_ball.mem_nhds hmem_U))
        (Filter.Eventually.and (Metric.tendsto_nhds.mp htend_hs_p d_pm hd_pm)
          (Filter.Eventually.and (Metric.tendsto_nhds.mp htend_hs_m d_pm hd_pm)
            (Filter.Eventually.and (Metric.tendsto_nhds.mp htend_Ψ_p_other d_pm hd_pm)
              (Metric.tendsto_nhds.mp htend_Ψ_m_other d_pm hd_pm)))))
  obtain ⟨ε₃, hε₃, hε₃_prop⟩ := eventually_nhdsGT_of_real hball_U_ev
  let ε_cut : ℝ := min (min ε₁ ε₂) (min ε₃ δ_out)
  have hε_cut : 0 < ε_cut := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hδ_out)
  refine ⟨ε₂, ε_cut, hε₂, hε_cut, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_right _ _), fun y hy => hε₂_pow hy, ?_⟩
  intro x ε hx1 hx2 hε0 hεlt
  have hε_1 : ε < ε₁ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hε_3 : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_δ : ε < δ_out := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hnc_m, hnc_p, hy_p_ok⟩ := hε₁_prop ε hε0 hε_1
  have hy_m_ok : Even d ∨ c_ν - ε ≤ 0 := hy_ok.imp id (fun h => by linarith)
  have hpow_p : |c_ν + ε| ^ d < σ_re - δ_out :=
    hε₂_pow (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)
  have hpow_m : |c_ν - ε| ^ d < σ_re - δ_out :=
    hε₂_pow (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2)
  obtain ⟨hUp, hUm, hd1p, hd1m, hd2p, hd2m⟩ := hε₃_prop ε hε0 hε_3
  have hinit_p : horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I) =
      Ψ (η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)) := by
    obtain ⟨ζ, hζ_b, hΨζ⟩ := hΨ_surj _ hUp
    have hP_eq : phasePoly d (Ψ ζ) = σ + (-(δ_out : ℂ) + (ε : ℂ) * Complex.I) := by
      rw [hΨζ, horizSheet_phasePoly_xy hd hy_p_ok hpow_p.le (fun μ hre_μ him_μ => (hnc_p μ hre_μ him_μ).elim),
        ← complex_re_add_im σ]
      dsimp [σ_re, c_ν]; push_cast; ring
    have hζ_sq : ζ ^ 2 = -(δ_out : ℂ) + (ε : ℂ) * Complex.I := by
      have h1 := hΨ_P ζ (Metric.ball_subset_closedBall hζ_b); rw [hP_eq] at h1; linear_combination -h1
    have hcs_sq : (η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)) ^ 2 = -(δ_out : ℂ) + (ε : ℂ) * Complex.I := by
      rw [mul_pow, hη_sq, one_mul, csqrt_sq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)]
    have hfac : (ζ - η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)) *
        (ζ + η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I)) = 0 := by linear_combination hζ_sq - hcs_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [← hΨζ, sub_eq_zero.mp h1]
    · exfalso
      have hζ_eq : ζ = -η * csqrt (-(δ_out : ℂ) + (ε : ℂ) * Complex.I) := by linear_combination h2
      rw [hζ_eq] at hΨζ; rw [hΨζ] at hd2p
      have htri : 3 * d_pm ≤ dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
          (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) +
        dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
          (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) := by
        rw [dist_comm (horizSheet _ _)]
        calc 3 * d_pm = dist (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))
                (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) := by dsimp [d_pm]; rw [dist_eq_norm]; ring
          _ ≤ _ := dist_triangle _ _ _
      linarith
  have hinit_m : horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) =
      Ψ (-η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I)) := by
    obtain ⟨ζ, hζ_b, hΨζ⟩ := hΨ_surj _ hUm
    have hP_eq : phasePoly d (Ψ ζ) = σ + (-(δ_out : ℂ) - (ε : ℂ) * Complex.I) := by
      rw [hΨζ, horizSheet_phasePoly_xy hd hy_m_ok hpow_m.le (fun μ hre_μ him_μ => (hnc_m μ hre_μ him_μ).elim),
        ← complex_re_add_im σ]
      dsimp [σ_re, c_ν]; push_cast; ring
    have hζ_sq : ζ ^ 2 = -(δ_out : ℂ) - (ε : ℂ) * Complex.I := by
      have h1 := hΨ_P ζ (Metric.ball_subset_closedBall hζ_b); rw [hP_eq] at h1; linear_combination -h1
    have hcs_sq : (-η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I)) ^ 2 = -(δ_out : ℂ) - (ε : ℂ) * Complex.I := by
      rw [mul_pow, neg_sq, hη_sq, one_mul, csqrt_sq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)]
    have hfac : (ζ - (-η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I))) *
        (ζ + (-η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I))) = 0 := by linear_combination hζ_sq - hcs_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [← hΨζ, sub_eq_zero.mp h1]
    · exfalso
      have hζ_eq : ζ = η * csqrt (-(δ_out : ℂ) - (ε : ℂ) * Complex.I) := by linear_combination h2
      rw [hζ_eq] at hΨζ; rw [hΨζ] at hd2m
      have htri : 3 * d_pm ≤ dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
          (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) +
        dist (horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
          (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) := by
        rw [dist_comm (horizSheet _ _)]
        calc 3 * d_pm = dist (Ψ (η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ)))
                (Ψ (-η * Complex.I * ((Real.sqrt δ_out : ℝ) : ℂ))) := by dsimp [d_pm]; rw [dist_eq_norm]; ring
          _ ≤ _ := dist_triangle _ _ _
      linarith
  have hcs_in_m : ∀ (t : ℝ) (sgn : ℝ), t ∈ Icc (σ_re - δ_out) (σ_re + δ_out) → (sgn = 1 ∨ sgn = -1) →
      ‖(sgn : ℂ) * η * csqrt (((t - σ_re : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I)‖ ≤ r_ev := fun t sgn ht hsgn => by
    have hne_z : ((t - σ_re : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rcases hsgn with rfl | rfl <;> (have := congrArg Complex.im h0; simp at this; linarith)
    have habs : |t - σ_re| ≤ δ_out := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnorm_lt : ‖((t - σ_re : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖ < r_ev ^ 2 := by
      calc ‖((t - σ_re : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((t - σ_re : ℝ) : ℂ)‖ + ‖((sgn * ε : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |t - σ_re| + ε := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hε0]
        _ < δ_out + δ_out := by linarith
        _ < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out]; linarith
    rw [norm_mul, norm_mul, show ‖(sgn : ℂ)‖ = 1 by rcases hsgn with rfl | rfl <;> simp,
      hη_norm, one_mul, one_mul, csqrt_norm hne_z]
    calc Real.sqrt ‖((t - σ_re : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I‖
        ≤ Real.sqrt (r_ev ^ 2) := Real.sqrt_le_sqrt hnorm_lt.le
      _ = r_ev := Real.sqrt_sq hr_ev.le
  have hcrit_nc : ∀ (y : ℝ), (Even d ∨ y ≤ 0) → IsNonCritHeight d y → |y| ^ d < σ_re - δ_out →
      ∀ t ∈ Icc (σ_re - δ_out) (σ_re + δ_out), phasePolyDeriv d (horizSheet d ((t : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
    intro y hy_y hnc_y hpow_y t ht h0
    obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
    have hP := horizSheet_phasePoly_xy hd hy_y (lt_of_lt_of_le hpow_y ht.1).le (fun μ' hre_μ him_μ => (hnc_y μ' hre_μ him_μ).elim)
    rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val] at hP
    have hre_μ : 0 < (saddleValue d 1 μ.val).re := by
      have h1 := congrArg Complex.re hP; simp at h1
      have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      have hnn : 0 ≤ (saddleValue d 1 μ.val).re := by linarith [ht.1, pow_nonneg (abs_nonneg y) d]
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    exact hnc_y μ hre_μ (by have h1 := congrArg Complex.im hP; simpa using h1.symm)
  constructor
  · have hcont_Ψ : ContinuousOn (fun t : ℝ => Ψ (η * csqrt (((t - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)))
        (Icc (σ_re - δ_out) (σ_re + δ_out)) :=
      (hΨ_diff.mono (Metric.closedBall_subset_closedBall hr_ev_lt.le)).continuousOn.comp
        (continuousOn_const.mul fun t _ =>
          (ContinuousAt.comp (g := csqrt) (f := fun t : ℝ => ((t - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
            (csqrt_hasDerivAt (Or.inr (by simp; exact hε0.ne'))).continuousAt
            (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add continuous_const).continuousAt (x := t))).continuousWithinAt)
        fun t ht => by
          have h1 := hcs_in_m t 1 ht (Or.inl rfl)
          simpa [Metric.mem_closedBall, dist_zero_right] using h1
    exact phasePoly_lift_unique_on_Icc hd (by linarith : σ_re - δ_out ≤ σ_re + δ_out)
      (horizSheet_continuousOn_Icc hd (σ_re - δ_out) (σ_re + δ_out) hy_p_ok hpow_p.le (by linarith) (fun μ hre_μ him_μ => (hnc_p μ hre_μ him_μ).elim))
      hcont_Ψ
      (by simpa [sub_sub_cancel_left] using hinit_p)
      (fun t ht => horizSheet_phasePoly_xy hd hy_p_ok (lt_of_lt_of_le hpow_p ht.1).le
        (fun μ hre_μ him_μ => (hnc_p μ hre_μ him_μ).elim))
      (fun t ht => by
        have hmem : η * csqrt (((t - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
          have h1 := hcs_in_m t 1 ht (Or.inl rfl)
          rw [Metric.mem_closedBall, dist_zero_right]; simpa using le_trans h1 hr_ev_lt.le
        rw [hΨ_P _ hmem, mul_pow, hη_sq, one_mul,
          csqrt_sq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)]
        conv_lhs => rw [← complex_re_add_im (saddleValue d 1 ν.val)]
        dsimp [σ_re, c_ν, σ]; push_cast; ring)
      (hcrit_nc (c_ν + ε) hy_p_ok hnc_p hpow_p) x ⟨hx1, hx2⟩
  · have hcont_Ψ : ContinuousOn (fun t : ℝ => Ψ (-η * csqrt (((t - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I)))
        (Icc (σ_re - δ_out) (σ_re + δ_out)) :=
      (hΨ_diff.mono (Metric.closedBall_subset_closedBall hr_ev_lt.le)).continuousOn.comp
        (continuousOn_const.mul fun t _ =>
          (ContinuousAt.comp (g := csqrt) (f := fun t : ℝ => ((t - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I)
            (csqrt_hasDerivAt (Or.inr (by simp; exact hε0.ne'))).continuousAt
            (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).sub continuous_const).continuousAt (x := t))).continuousWithinAt)
        fun t ht => by
          have h1 := hcs_in_m t (-1) ht (Or.inr rfl)
          simpa [Metric.mem_closedBall, dist_zero_right, sub_eq_add_neg] using h1
    exact phasePoly_lift_unique_on_Icc hd (by linarith : σ_re - δ_out ≤ σ_re + δ_out)
      (horizSheet_continuousOn_Icc hd (σ_re - δ_out) (σ_re + δ_out) hy_m_ok hpow_m.le (by linarith) (fun μ hre_μ him_μ => (hnc_m μ hre_μ him_μ).elim))
      hcont_Ψ
      (by simpa [sub_sub_cancel_left] using hinit_m)
      (fun t ht => horizSheet_phasePoly_xy hd hy_m_ok (lt_of_lt_of_le hpow_m ht.1).le
        (fun μ hre_μ him_μ => (hnc_m μ hre_μ him_μ).elim))
      (fun t ht => by
        have hmem : -η * csqrt (((t - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
          have h1 := hcs_in_m t (-1) ht (Or.inr rfl)
          rw [Metric.mem_closedBall, dist_zero_right]; simpa [sub_eq_add_neg] using le_trans h1 hr_ev_lt.le
        rw [hΨ_P _ hmem, mul_pow, neg_sq, hη_sq, one_mul,
          csqrt_sq (fun h0 => by have := congrArg Complex.im h0; simp at this; linarith)]
        conv_lhs => rw [← complex_re_add_im (saddleValue d 1 ν.val)]
        dsimp [σ_re, c_ν, σ]; push_cast; ring)
      (hcrit_nc (c_ν - ε) hy_m_ok hnc_m hpow_m) x ⟨hx1, hx2⟩

private lemma active_right_seg_lim {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {α_d δ_out ε₁ ε₂ ε_cut r sgn : ℝ} {Y_br : ℂ → ℂ}
    (hα_d : 0 < α_d) (hδ_out : 0 < δ_out) (hε_cut : 0 < ε_cut) (hδ_lt_r : δ_out < r)
    (hε_le1 : ε_cut ≤ ε₁) (hε_le2 : ε_cut ≤ ε₂) (hsgn : sgn = 1 ∨ sgn = -1)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hε₂_pow : ∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_out)
    (hY_P : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_br t) = saddleValue d 1 ν.val + t)
    (hY_c : ∀ t ∈ openCone (α_d / 2), ContinuousAt Y_br t)
    (htend_d : Tendsto (fun ε : ℝ =>
        horizSheet d ((((saddleValue d 1 ν.val).re + δ_out : ℝ) : ℂ) +
          (((saddleValue d 1 ν.val).im + sgn * ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y_br (δ_out : ℂ)))) :
    Tendsto (fun ε : ℝ =>
        horizSheet d ((((saddleValue d 1 ν.val).re + r : ℝ) : ℂ) +
          (((saddleValue d 1 ν.val).im + sgn * ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y_br (r : ℂ))) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  let α := α_d / 2
  have hα : 0 < α := half_pos hα_d
  have hδ_cone : (δ_out : ℂ) ∈ openCone α :=
    ⟨Complex.ofReal_ne_zero.mpr hδ_out.ne', by rw [Complex.arg_ofReal_of_nonneg hδ_out.le, abs_zero]; exact hα⟩
  have hav_seg : ∀ s ∈ Icc (0 : ℝ) (r - δ_out), ∀ μ : Fin (d - 1),
      (σ + (δ_out : ℂ)) + (s : ℂ) * 1 ≠ saddleValue d 1 μ.val := fun s hs μ => by
    have hpos_s : 0 < δ_out + s := by linarith [hs.1]
    have hcone_s : ((δ_out + s : ℝ) : ℂ) ∈ openCone α :=
      ⟨Complex.ofReal_ne_zero.mpr hpos_s.ne', by rw [Complex.arg_ofReal_of_nonneg hpos_s.le, abs_zero]; exact hα⟩
    rw [show (σ + (δ_out : ℂ)) + (s : ℂ) * 1 = σ + ((δ_out + s : ℝ) : ℂ) by push_cast; ring]
    by_cases hμν : μ = ν
    · subst hμν; intro h0; exact hcone_s.1 (by linear_combination h0)
    · exact hcone_avoid ν μ (Ne.symm hμν) _ hcone_s.1 (le_of_lt (lt_trans hcone_s.2 (half_lt_self hα_d)))
  let α_seg : ℝ → ℂ := fun s => Y_br ((δ_out + s : ℝ) : ℂ)
  have hα_0 : α_seg 0 = Y_br (δ_out : ℂ) := by simp [α_seg]
  have hα_P : ∀ s ∈ Icc (0 : ℝ) (r - δ_out), phasePoly d (α_seg s) = (σ + (δ_out : ℂ)) + (s : ℂ) * 1 := fun s hs => by
    have hpos_s : 0 < δ_out + s := by linarith [hs.1]
    have hmem : ((δ_out + s : ℝ) : ℂ) ∈ openCone α :=
      ⟨Complex.ofReal_ne_zero.mpr hpos_s.ne', by rw [Complex.arg_ofReal_of_nonneg hpos_s.le, abs_zero]; exact hα⟩
    rw [hY_P _ hmem]; push_cast; ring
  have hα_c : ContinuousOn α_seg (Icc 0 (r - δ_out)) := fun s hs => by
    have hpos_s : 0 < δ_out + s := by linarith [hs.1]
    have hmem : ((δ_out + s : ℝ) : ℂ) ∈ openCone α :=
      ⟨Complex.ofReal_ne_zero.mpr hpos_s.ne', by rw [Complex.arg_ofReal_of_nonneg hpos_s.le, abs_zero]; exact hα⟩
    exact (ContinuousAt.comp (g := Y_br) (f := fun u : ℝ => ((δ_out + u : ℝ) : ℂ))
      (hY_c _ hmem) ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt (x := s))).continuousWithinAt
  obtain ⟨δ₁, _, ψ_s, hδ₁, _, hψ_sd, _, hψ_match⟩ :=
    rayLift_holomorphic_end hd (σ + (δ_out : ℂ)) 1 (Y_br (δ_out : ℂ)) (sub_nonneg.mpr hδ_lt_r.le)
      (hY_P _ hδ_cone) hav_seg hα_0 hα_P hα_c
  have hr_eq : (σ + (δ_out : ℂ)) + ((r - δ_out : ℝ) : ℂ) * 1 = σ + (r : ℂ) := by push_cast; ring
  have hψ_val : ψ_s (σ + (r : ℂ)) = Y_br (r : ℂ) := by
    have h1 := hψ_match (σ + (δ_out : ℂ)) 1 (Y_br (δ_out : ℂ)) α_seg
      (by simpa using hδ₁) (by simpa using hδ₁) (by simpa using hδ₁) hα_0 hα_c hα_P
    rw [hr_eq] at h1
    have ha_end : α_seg (r - δ_out) = Y_br (r : ℂ) := by dsimp [α_seg]; rw [add_sub_cancel]
    exact h1.symm.trans ha_end
  have hψ_lim : Tendsto (fun ε : ℝ => ψ_s (σ + (r : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Y_br (r : ℂ))) := by
    rw [← hψ_val]
    have hsd_r : ContinuousAt ψ_s (σ + (r : ℂ)) := by rw [← hr_eq]; exact hψ_sd.hasDerivAt.continuousAt
    exact hsd_r.tendsto.comp (tendsto_z_add_sgn_epsI_nhdsGT (σ + (r : ℂ)) sgn)
  refine hψ_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε_cut hδ₁), Metric.tendsto_nhds.mp htend_d δ₁ hδ₁] with ε hε hclose_d
  have hε_1 : ε < ε₁ := lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _)) hε_le1
  have hε_2 : ε < ε₂ := lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _)) hε_le2
  have hnc_y : IsNonCritHeight d (c_ν + sgn * ε) := by
    rcases hsgn with rfl | rfl
    · simpa using (hε₁_prop ε hε.1 hε_1).2.1
    · simpa [sub_eq_add_neg] using (hε₁_prop ε hε.1 hε_1).1
  have hy_y_ok : Even d ∨ c_ν + sgn * ε ≤ 0 := by
    rcases hsgn with rfl | rfl
    · simpa using (hε₁_prop ε hε.1 hε_1).2.2
    · exact hy_ok.imp id (fun h => by linarith [hε.1])
  have hpow_y : |c_ν + sgn * ε| ^ d < σ_re - δ_out := hε₂_pow (c_ν + sgn * ε) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
      show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hε.1]; exact hε_2)
  let β : ℝ → ℂ := fun s => horizSheet d (((σ_re + δ_out + s : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I)
  have hβ_c : ContinuousOn β (Icc 0 (r - δ_out)) :=
    (horizSheet_continuousOn_Icc hd (σ_re + δ_out) (σ_re + r) hy_y_ok
      (by linarith : |c_ν + sgn * ε| ^ d ≤ σ_re + δ_out) (by linarith)
      (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)).comp
      (continuous_const.add continuous_id).continuousOn fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hβ_P : ∀ s ∈ Icc (0 : ℝ) (r - δ_out),
      phasePoly d (β s) = (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) + (s : ℂ) * 1 := fun s hs => by
    dsimp [β]
    rw [horizSheet_phasePoly_xy hd hy_y_ok (by linarith [hs.1, hpow_y])
      (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim), ← complex_re_add_im σ]
    dsimp [σ_re, c_ν]; push_cast; ring
  have hw0_dist : ‖(σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) - (σ + (δ_out : ℂ))‖ < δ₁ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hε.1]
    exact lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hmatch := hψ_match (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) 1 (β 0) β
    hw0_dist (by simpa using hδ₁) (by simpa [β, dist_eq_norm] using hclose_d) rfl hβ_c hβ_P
  have hlhs_eq : β (r - δ_out) = horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I) := by
    dsimp [β]; rw [show σ_re + δ_out + (r - δ_out) = σ_re + r by ring]
  have hrhs_eq : (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) + ((r - δ_out : ℝ) : ℂ) * 1 =
      σ + (r : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I := by push_cast; ring
  exact (hlhs_eq.symm.trans (hmatch.trans (congrArg ψ_s hrhs_eq))).symm

private lemma active_morse_local_term_bd {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    {ρ_m δ_cut M_Ψ M_Ψ' : ℝ} {Ψ : ℂ → ℂ} {η : ℂ}
    (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut) (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4)
    (hη_pm : η = 1 ∨ η = -1)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hM_Ψ : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖Ψ ζ‖ ≤ M_Ψ)
    (hM_Ψ' : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖deriv Ψ ζ‖ ≤ M_Ψ')
    (L : ℕ) (z : ℂ) (sgn s : ℝ) (hs : 0 < s) (hsgn : sgn = 1 ∨ sgn = -1)
    (hz_ge : s ≤ ‖z‖) (hz_lt : ‖z‖ < (Real.sqrt (δ_cut / 2)) ^ 2) :
    ‖(Ψ ((sgn : ℂ) * η * csqrt z)) ^ L * (phasePolyDeriv d (Ψ ((sgn : ℂ) * η * csqrt z)))⁻¹‖ ≤
      (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * s ^ (-(1 / 2 : ℝ)) := by
  let r_ev := Real.sqrt (δ_cut / 2)
  have hr_ev : 0 < r_ev := Real.sqrt_pos.mpr (half_pos hδ_cut)
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hMΨ'_pos : 0 < max M_Ψ' 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hs hz_ge)
  set ζ : ℂ := (sgn : ℂ) * η * csqrt z
  have hζ_norm : ‖ζ‖ = Real.sqrt ‖z‖ := by
    dsimp [ζ]; rw [norm_mul, norm_mul, show ‖(sgn : ℂ)‖ = 1 by rcases hsgn with rfl | rfl <;> simp,
      hη_norm, one_mul, one_mul, csqrt_norm hz_ne]
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) r_ev := by
    rw [Metric.mem_ball, dist_zero_right, hζ_norm]
    calc Real.sqrt ‖z‖ < Real.sqrt (r_ev ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg z) hz_lt
      _ = r_ev := Real.sqrt_sq hr_ev.le
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact Real.sqrt_pos.mpr (norm_pos_iff.mpr hz_ne))
  rw [active_morse_inv_deriv hd hr_ev_lt hΨ_diff hΨ_P hζ_ball hζ_ne,
    norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_ofNat, hζ_norm]
  have hΨ_le : ‖Ψ ζ‖ ≤ max M_Ψ 1 := (hM_Ψ ζ (Metric.ball_subset_closedBall hζ_ball)).trans (le_max_left _ _)
  have hΨ'_le : ‖deriv Ψ ζ‖ ≤ max M_Ψ' 1 := (hM_Ψ' ζ (Metric.ball_subset_closedBall hζ_ball)).trans (le_max_left _ _)
  have hsr_eq : (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le]
  have h1 : ‖Ψ ζ‖ ^ L ≤ (max M_Ψ 1) ^ L := pow_le_pow_left₀ (norm_nonneg _) hΨ_le L
  have h2 : ‖deriv Ψ ζ‖ / (2 * Real.sqrt ‖z‖) ≤ max M_Ψ' 1 / (2 * Real.sqrt s) :=
    div_le_div₀ hMΨ'_pos.le hΨ'_le (by positivity) (by linarith [Real.sqrt_le_sqrt hz_ge])
  calc ‖Ψ ζ‖ ^ L * (‖deriv Ψ ζ‖ / (2 * Real.sqrt ‖z‖))
      ≤ (max M_Ψ 1) ^ L * (max M_Ψ' 1 / (2 * Real.sqrt s)) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * (Real.sqrt s)⁻¹ := by ring
    _ = (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * s ^ (-(1 / 2 : ℝ)) := by rw [hsr_eq]

private lemma active_cut_left_parts {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    {ρ_m δ_cut ε_cut M_Ψ M_Ψ' C_cut : ℝ} {Ψ : ℂ → ℂ} {η : ℂ}
    (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut) (hε_cut : 0 < ε_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4) (hε_le_δ : ε_cut ≤ δ_cut / 8)
    (hη_pm : η = 1 ∨ η = -1)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hM_Ψ : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖Ψ ζ‖ ≤ M_Ψ)
    (hM_Ψ' : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖deriv Ψ ζ‖ ≤ M_Ψ')
    (L : ℕ) (hC_ge : (max M_Ψ 1) ^ L * (max M_Ψ' 1) ≤ C_cut)
    (hsheet_pm_loc : ∀ (x ε : ℝ),
      (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_cut / 8 →
      0 < ε → ε < ε_cut →
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
        Ψ (η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) ∧
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
        Ψ (-η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) - (ε : ℂ) * Complex.I))) :
    (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x < (saddleValue d 1 ν.val).re →
      Tendsto (fun ε : ℝ =>
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x < (saddleValue d 1 ν.val).re →
      ∀ ε : ℝ, 0 < ε → ε < ε_cut / 2 →
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
          C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  let δ_out := δ_cut / 8
  let r_ev := Real.sqrt (δ_cut / 2)
  have hr_ev : 0 < r_ev := Real.sqrt_pos.mpr (half_pos hδ_cut)
  have hr_ev_sq : r_ev ^ 2 = δ_cut / 2 := Real.sq_sqrt (half_pos hδ_cut).le
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hη_sq : η ^ 2 = 1 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hε_out_lt : ε_cut / 2 < ε_cut := half_lt_self hε_cut
  constructor
  · intro x hx1 hx2
    let s : ℝ := σ_re - x
    have hs : 0 < s := sub_pos.mpr hx2
    have hs_le : s ≤ δ_out := by dsimp [s, δ_out]; linarith
    have hmem_s : η * Complex.I * ((Real.sqrt s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r_ev := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, hη_norm, Complex.norm_I, one_mul, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs_lt : s < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out] at hs_le; linarith
      calc Real.sqrt s < Real.sqrt (r_ev ^ 2) := Real.sqrt_lt_sqrt hs.le hs_lt
        _ = r_ev := Real.sqrt_sq hr_ev.le
    have hP'ne : phasePolyDeriv d (Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ))) ≠ 0 := fun h0 => by
      obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
      have hP := hΨ_P _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr_ev_lt.le hmem_s))
      have hsq : (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ)) ^ 2 = -(s : ℂ) := by
        rw [mul_pow, mul_pow, hη_sq, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]; ring
      rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val, hsq] at hP
      have him : (saddleValue d 1 μ.val).im = c_ν := by simpa [σ, c_ν] using congrArg Complex.im hP
      have hμν := saddleValue_im_inj hd him
      subst hμν
      have hre_eq := congrArg Complex.re hP; simp at hre_eq; linarith
    have hΨ_c : ContinuousAt Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ)) :=
      (diffAt_of_diffOn_closedBall hΨ_diff (Metric.ball_subset_ball hr_ev_lt.le hmem_s)).continuousAt
    have h_lim_p : Tendsto (fun ε : ℝ => horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ)))) := by
      have hin := ((csqrt_neg_real_upper hs).comp (tendsto_neg_real_upper s)).const_mul η
      rw [show η * (Complex.I * ((Real.sqrt s : ℝ) : ℂ)) = η * Complex.I * ((Real.sqrt s : ℝ) : ℂ) by ring] at hin
      refine (hΨ_c.tendsto.comp hin).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
      dsimp only [Function.comp_apply]
      rw [(hsheet_pm_loc x ε hx1 (by linarith) hε.1 hε.2).1,
        show ((x - σ_re : ℝ) : ℂ) = -(s : ℂ) by dsimp [s]; push_cast; ring]
    have h_lim_m : Tendsto (fun ε : ℝ => horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (Ψ (η * Complex.I * ((Real.sqrt s : ℝ) : ℂ)))) := by
      have hin := ((csqrt_neg_real_lower hs).comp (tendsto_neg_real_lower s)).const_mul (-η)
      rw [show -η * (-Complex.I * ((Real.sqrt s : ℝ) : ℂ)) = η * Complex.I * ((Real.sqrt s : ℝ) : ℂ) by ring] at hin
      refine (hΨ_c.tendsto.comp hin).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
      dsimp only [Function.comp_apply]
      rw [(hsheet_pm_loc x ε hx1 (by linarith) hε.1 hε.2).2,
        show ((x - σ_re : ℝ) : ℂ) = -(s : ℂ) by dsimp [s]; push_cast; ring]
    have hP'_cont := continuousAt_pow_mul_inv_phasePolyDeriv hd L hP'ne
    have hsub := (hP'_cont.tendsto.comp h_lim_m).sub (hP'_cont.tendsto.comp h_lim_p)
    rwa [sub_self] at hsub
  · intro x hx1 hx2 ε hε0 hεlt
    have hloc := hsheet_pm_loc x ε hx1 (by linarith) hε0 (lt_trans hεlt hε_out_lt)
    rw [hloc.1, hloc.2]
    let s : ℝ := σ_re - x
    have hs : 0 < s := sub_pos.mpr hx2
    have hε_δ : ε < δ_out := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le_δ
    have habs : |x - σ_re| ≤ δ_out := abs_le.mpr ⟨by dsimp [δ_out]; linarith, by dsimp [δ_out]; linarith⟩
    have hz_p_ge : s ≤ ‖((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm (((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
      have hre_z : (((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I).re = -s := by simp [s]
      rw [hre_z, abs_neg, abs_of_pos hs] at h1; exact h1
    have hz_m_ge : s ≤ ‖((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm (((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I)
      have hre_z : (((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I).re = -s := by simp [s]
      rw [hre_z, abs_neg, abs_of_pos hs] at h1; exact h1
    have hz_p_lt : ‖((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ < r_ev ^ 2 := by
      calc ‖((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖
          ≤ ‖((x - σ_re : ℝ) : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x - σ_re| + ε := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hε0.le]
        _ < δ_out + δ_out := by linarith
        _ < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out]; linarith
    have hz_m_lt : ‖((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ < r_ev ^ 2 := by
      calc ‖((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖
          ≤ ‖((x - σ_re : ℝ) : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = |x - σ_re| + ε := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hε0.le]
        _ < δ_out + δ_out := by linarith
        _ < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out]; linarith
    have h1 := active_morse_local_term_bd hd hρ_m hδ_cut hδ_le_ρ hη_pm hΨ_diff hΨ_P hM_Ψ hM_Ψ'
      L (((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I) (-1) s hs (Or.inr rfl) hz_m_ge hz_m_lt
    have h2 := active_morse_local_term_bd hd hρ_m hδ_cut hδ_le_ρ hη_pm hΨ_diff hΨ_P hM_Ψ hM_Ψ'
      L (((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I) 1 s hs (Or.inl rfl) hz_p_ge hz_p_lt
    rw [show ((-1 : ℝ) : ℂ) * η = -η by simp] at h1
    rw [show ((1 : ℝ) : ℂ) * η = η by simp] at h2
    refine (add_le_add h1 h2).trans ?_
    calc (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * s ^ (-(1 / 2 : ℝ)) +
          (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * s ^ (-(1 / 2 : ℝ))
        = ((max M_Ψ 1) ^ L * (max M_Ψ' 1)) * s ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ C_cut * s ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hs.le _)

private lemma active_cut_right_parts {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {α_d ρ_m δ_cut ε₁ ε₂ ε_cut M_Ψ M_Ψ' c_st C_cut : ℝ} {Ψ Y_p Y_m : ℂ → ℂ} {b : ℕ → ℂ → ℂ} {η : ℂ}
    (hα_d : 0 < α_d) (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut) (hε_cut : 0 < ε_cut) (hc_st : 0 < c_st) (hC_pos : 0 < C_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4)
    (hε_le1 : ε_cut ≤ ε₁) (hε_le2 : ε_cut ≤ ε₂) (hε_le_δ : ε_cut ≤ δ_cut / 8)
    (hη_pm : η = 1 ∨ η = -1)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hε₂_pow : ∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_cut / 8)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hM_Ψ : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖Ψ ζ‖ ≤ M_Ψ)
    (hM_Ψ' : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (Real.sqrt (δ_cut / 2)), ‖deriv Ψ ζ‖ ≤ M_Ψ')
    (hc_st_bd : ∀ y : ℂ, phasePoly d y ∈ {w : ℂ | (saddleValue d 1 ν.val).re + δ_cut / 8 ≤ w.re ∧
      |w.im - (saddleValue d 1 ν.val).im| ≤ ε_cut / 2} → c_st ≤ ‖phasePolyDeriv d y‖)
    (hYp_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_p t) = saddleValue d 1 ν.val + t)
    (hYm_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_m t) = saddleValue d 1 ν.val + t)
    (hYp_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_p (phasePolyDeriv d (Y_p t))⁻¹ t)
    (hYm_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_m (phasePolyDeriv d (Y_m t))⁻¹ t)
    (hYp_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_p t = Ψ (η * csqrt t))
    (hYm_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_m t = Ψ (-η * csqrt t))
    (hb_cone : ∀ (L : ℕ) (t : ℂ), t ∈ openCone (α_d / 2) →
      b L t = csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹))
    (hsheet_pm_loc : ∀ (x ε : ℝ),
      (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_cut / 8 →
      0 < ε → ε < ε_cut →
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
        Ψ (η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) ∧
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
        Ψ (-η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) - (ε : ℂ) * Complex.I)))
    (L : ℕ)
    (hC_loc_ge : (max M_Ψ 1) ^ L * (max M_Ψ' 1) ≤ C_cut)
    (hC_st_ge : 2 * (2 * (1 + ‖saddleValue d 1 ν.val‖ + ε_cut / 2)) ^ L / c_st ≤ C_cut) :
    (∀ r : ℝ, 0 < r →
      Tendsto (fun ε : ℝ =>
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
    (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut / 2 →
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
        C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2)) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  let α := α_d / 2
  let δ_out := δ_cut / 8
  let ε_out := ε_cut / 2
  let r_ev := Real.sqrt (δ_cut / 2)
  have hα : 0 < α := half_pos hα_d
  have hδ_out : 0 < δ_out := div_pos hδ_cut (by norm_num)
  have hε_out : 0 < ε_out := half_pos hε_cut
  have hr_ev : 0 < r_ev := Real.sqrt_pos.mpr (half_pos hδ_cut)
  have hr_ev_sq : r_ev ^ 2 = δ_cut / 2 := Real.sq_sqrt (half_pos hδ_cut).le
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hε_out_lt : ε_out < ε_cut := half_lt_self hε_cut
  constructor
  · intro r hr
    have hr_cone : (r : ℂ) ∈ openCone α :=
      ⟨Complex.ofReal_ne_zero.mpr hr.ne', by rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]; exact hα⟩
    have hb_r : ((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ) =
        (Y_m (r : ℂ)) ^ L * (phasePolyDeriv d (Y_m (r : ℂ)))⁻¹ -
        (Y_p (r : ℂ)) ^ L * (phasePolyDeriv d (Y_p (r : ℂ)))⁻¹ := by
      rw [hb_cone L (r : ℂ) hr_cone, ← mul_assoc, csqrt_ofReal_pos hr, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hr,
        neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
    rw [hb_r]
    have hlim_le : ∀ r' : ℝ, 0 < r' → r' ≤ δ_out →
        Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r' : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (Y_p (r' : ℂ))) ∧
        Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r' : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (Y_m (r' : ℂ))) := fun r' hr' hr'_le => by
      have hr'_cone : (r' : ℂ) ∈ openCone α :=
        ⟨Complex.ofReal_ne_zero.mpr hr'.ne', by rw [Complex.arg_ofReal_of_nonneg hr'.le, abs_zero]; exact hα⟩
      have hr'_b : (r' : ℂ) ∈ openCone α ∩ Metric.ball (0 : ℂ) δ_cut :=
        ⟨hr'_cone, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr'.le]; dsimp [δ_out] at hr'_le; linarith⟩
      have hsr_lt : Real.sqrt r' < ρ_m := by
        have hlt : r' < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out] at hr'_le; linarith
        calc Real.sqrt r' < Real.sqrt (r_ev ^ 2) := Real.sqrt_lt_sqrt hr'.le hlt
          _ = r_ev := Real.sqrt_sq hr_ev.le
          _ < ρ_m := hr_ev_lt
      have hΨ_p_c : ContinuousAt Ψ (η * csqrt (r' : ℂ)) :=
        (diffAt_of_diffOn_closedBall hΨ_diff (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, hη_norm, one_mul, csqrt_ofReal_pos hr',
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsr_lt)).continuousAt
      have hΨ_m_c : ContinuousAt Ψ (-η * csqrt (r' : ℂ)) :=
        (diffAt_of_diffOn_closedBall hΨ_diff (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_neg, hη_norm, one_mul, csqrt_ofReal_pos hr',
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsr_lt)).continuousAt
      have hcs_c : ContinuousAt csqrt (r' : ℂ) := (csqrt_hasDerivAt (Or.inl (by simpa using hr'))).continuousAt
      constructor
      · rw [hYp_loc _ hr'_b]
        refine (hΨ_p_c.tendsto.comp ((hcs_c.tendsto.comp (tendsto_z_add_epsI_nhdsGT (r' : ℂ))).const_mul η)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
        dsimp only [Function.comp_apply]
        have hsub : σ_re + r' - (saddleValue d 1 ν.val).re = r' := by dsimp [σ_re, σ]; ring
        rw [(hsheet_pm_loc (σ_re + r') ε (by dsimp [σ_re, σ, δ_out]; linarith)
          (by dsimp [σ_re, σ, δ_out] at hr'_le ⊢; linarith) hε.1 hε.2).1, hsub]
      · rw [hYm_loc _ hr'_b]
        refine (hΨ_m_c.tendsto.comp ((hcs_c.tendsto.comp (tendsto_z_sub_epsI_nhdsGT (r' : ℂ))).const_mul (-η))).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
        dsimp only [Function.comp_apply]
        have hsub : σ_re + r' - (saddleValue d 1 ν.val).re = r' := by dsimp [σ_re, σ]; ring
        rw [(hsheet_pm_loc (σ_re + r') ε (by dsimp [σ_re, σ, δ_out]; linarith)
          (by dsimp [σ_re, σ, δ_out] at hr'_le ⊢; linarith) hε.1 hε.2).2, hsub]
    have hlim_pm : Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (Y_p (r : ℂ))) ∧
        Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (Y_m (r : ℂ))) := by
      by_cases hr_le : r ≤ δ_out
      · exact hlim_le r hr hr_le
      · push Not at hr_le
        obtain ⟨hdp, hdm⟩ := hlim_le δ_out hδ_out le_rfl
        constructor
        · have h1 := active_right_seg_lim hd hy_ok (sgn := 1) hα_d hδ_out hε_cut hr_le hε_le1 hε_le2 (Or.inl rfl)
            hcone_avoid hε₁_prop hε₂_pow hYp_P_fn (fun t ht => (hYp_sd t ht).hasDerivAt.continuousAt)
            (by simpa [one_mul] using hdp)
          simpa [one_mul] using h1
        · have h1 := active_right_seg_lim hd hy_ok (sgn := -1) hα_d hδ_out hε_cut hr_le hε_le1 hε_le2 (Or.inr rfl)
            hcone_avoid hε₁_prop hε₂_pow hYm_P_fn (fun t ht => (hYm_sd t ht).hasDerivAt.continuousAt)
            (by simpa [sub_eq_add_neg] using hdm)
          simpa [sub_eq_add_neg] using h1
    have hP'_cone_ne : ∀ (Y : ℂ → ℂ), (∀ t ∈ openCone α, phasePoly d (Y t) = σ + t) →
        phasePolyDeriv d (Y (r : ℂ)) ≠ 0 := fun Y hYP h0 => by
      obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
      have hP := hYP (r : ℂ) hr_cone
      rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val] at hP
      by_cases hμν : μ = ν
      · subst hμν; exact hr_cone.1 (by linear_combination -hP)
      · exact hcone_avoid ν μ (Ne.symm hμν) (r : ℂ) hr_cone.1 (le_of_lt (lt_trans hr_cone.2 (half_lt_self hα_d))) hP.symm
    have hc_p := continuousAt_pow_mul_inv_phasePolyDeriv hd L (hP'_cone_ne Y_p hYp_P_fn)
    have hc_m := continuousAt_pow_mul_inv_phasePolyDeriv hd L (hP'_cone_ne Y_m hYm_P_fn)
    exact (hc_m.tendsto.comp hlim_pm.2).sub (hc_p.tendsto.comp hlim_pm.1)
  · intro r hr ε hε0 hεlt
    by_cases hr_le : r ≤ δ_out
    · have hloc := hsheet_pm_loc (σ_re + r) ε (by dsimp [σ_re, σ, δ_out]; linarith)
        (by dsimp [σ_re, σ, δ_out] at hr_le ⊢; linarith) hε0 (lt_trans hεlt hε_out_lt)
      have hsub : σ_re + r - (saddleValue d 1 ν.val).re = r := by dsimp [σ_re, σ]; ring
      rw [hloc.1, hloc.2, hsub]
      have hε_δ : ε < δ_out := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le_δ
      have hz_p_ge : r ≤ ‖(r : ℂ) + (ε : ℂ) * Complex.I‖ := by
        have h1 := Complex.abs_re_le_norm ((r : ℂ) + (ε : ℂ) * Complex.I)
        have hre_z : ((r : ℂ) + (ε : ℂ) * Complex.I).re = r := by simp
        rw [hre_z, abs_of_pos hr] at h1; exact h1
      have hz_m_ge : r ≤ ‖(r : ℂ) - (ε : ℂ) * Complex.I‖ := by
        have h1 := Complex.abs_re_le_norm ((r : ℂ) - (ε : ℂ) * Complex.I)
        have hre_z : ((r : ℂ) - (ε : ℂ) * Complex.I).re = r := by simp
        rw [hre_z, abs_of_pos hr] at h1; exact h1
      have hz_p_lt : ‖(r : ℂ) + (ε : ℂ) * Complex.I‖ < r_ev ^ 2 := by
        calc ‖(r : ℂ) + (ε : ℂ) * Complex.I‖
            ≤ ‖(r : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = r + ε := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hε0.le]
          _ < δ_out + δ_out := by linarith
          _ < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out]; linarith
      have hz_m_lt : ‖(r : ℂ) - (ε : ℂ) * Complex.I‖ < r_ev ^ 2 := by
        calc ‖(r : ℂ) - (ε : ℂ) * Complex.I‖
            ≤ ‖(r : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ = r + ε := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hε0.le]
          _ < δ_out + δ_out := by linarith
          _ < r_ev ^ 2 := by rw [hr_ev_sq]; dsimp [δ_out]; linarith
      have h1 := active_morse_local_term_bd hd hρ_m hδ_cut hδ_le_ρ hη_pm hΨ_diff hΨ_P hM_Ψ hM_Ψ'
        L ((r : ℂ) - (ε : ℂ) * Complex.I) (-1) r hr (Or.inr rfl) hz_m_ge hz_m_lt
      have h2 := active_morse_local_term_bd hd hρ_m hδ_cut hδ_le_ρ hη_pm hΨ_diff hΨ_P hM_Ψ hM_Ψ'
        L ((r : ℂ) + (ε : ℂ) * Complex.I) 1 r hr (Or.inl rfl) hz_p_ge hz_p_lt
      rw [show ((-1 : ℝ) : ℂ) * η = -η by simp] at h1
      rw [show ((1 : ℝ) : ℂ) * η = η by simp] at h2
      have h1r : (1 : ℝ) ≤ (1 + r) ^ (L + 2) := one_le_pow₀ (by linarith)
      refine (add_le_add h1 h2).trans ?_
      calc (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * r ^ (-(1 / 2 : ℝ)) +
            (max M_Ψ 1) ^ L * (max M_Ψ' 1) / 2 * r ^ (-(1 / 2 : ℝ))
          = ((max M_Ψ 1) ^ L * (max M_Ψ' 1)) * r ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_loc_ge (Real.rpow_nonneg hr.le _)
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) :=
            le_mul_of_one_le_right (mul_nonneg hC_pos.le (Real.rpow_nonneg hr.le _)) h1r
    · push Not at hr_le
      have hε_1 : ε < ε₁ := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le1
      have hε_2 : ε < ε₂ := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le2
      obtain ⟨hnc_m, hnc_p, hy_p_ok⟩ := hε₁_prop ε hε0 hε_1
      have hy_m_ok : Even d ∨ c_ν - ε ≤ 0 := hy_ok.imp id (fun h => by dsimp [c_ν, σ]; linarith)
      have hpow_p : |c_ν + ε| ^ d < σ_re - δ_out :=
        hε₂_pow (c_ν + ε) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)
      have hpow_m : |c_ν - ε| ^ d < σ_re - δ_out :=
        hε₂_pow (c_ν - ε) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2)
      have hstrip_bd : ∀ (y : ℝ), (Even d ∨ y ≤ 0) → IsNonCritHeight d y → |y| ^ d < σ_re - δ_out →
          |y - c_ν| ≤ ε_out →
          ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))⁻¹‖ ≤
            (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := fun y hy_y hnc_y hpow_y hy_dist => by
        have hP := horizSheet_phasePoly_xy hd (x := σ_re + r) hy_y (by linarith)
          (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)
        have hmem_K : ((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            {w : ℂ | σ_re + δ_out ≤ w.re ∧ |w.im - c_ν| ≤ ε_out} := ⟨by simp; linarith, by simpa using hy_dist⟩
        have hP'_ge : c_st ≤ ‖phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
          hc_st_bd _ (hP.symm ▸ hmem_K)
        have hw_le : ‖((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖σ‖ + ε_out + r := by
          have hrew : ((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I =
              σ + (r : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I := by
            rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
          rw [hrew]
          calc ‖σ + (r : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I‖
              ≤ ‖σ + (r : ℂ)‖ + ‖((y - c_ν : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ ≤ ‖σ‖ + ‖(r : ℂ)‖ + |y - c_ν| := by
                have h1 := norm_add_le σ (r : ℂ)
                rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; linarith
            _ ≤ ‖σ‖ + ε_out + r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
        have hY_le : ‖horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            2 * (1 + ‖σ‖ + ε_out) * (1 + r) := by
          have h1 := phasePoly_root_norm_le_linear hd hP; nlinarith [norm_nonneg σ, hε_out, hr]
        rw [norm_mul, norm_pow, norm_inv]
        calc ‖horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ L *
              ‖phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖⁻¹
            ≤ ((2 * (1 + ‖σ‖ + ε_out)) ^ L * (1 + r) ^ L) * c_st⁻¹ :=
              mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hY_le L).trans_eq (mul_pow _ _ L))
                (inv_anti₀ hc_st hP'_ge) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := by ring
      have hb_m := hstrip_bd (c_ν - ε) hy_m_ok hnc_m hpow_m (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hεlt.le)
      have hb_p := hstrip_bd (c_ν + ε) hy_p_ok hnc_p hpow_p (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact hεlt.le)
      have h1_le_rsqrt : (1 : ℝ) ≤ r ^ (-(1 / 2 : ℝ)) * (1 + r) := by
        have hsr : Real.sqrt r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
        rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hr)]
        exact hsr
      refine (add_le_add hb_m hb_p).trans ?_
      calc (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L +
            (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L
          = 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := by ring
        _ ≤ C_cut * (1 + r) ^ L := mul_le_mul_of_nonneg_right hC_st_ge (by positivity)
        _ ≤ C_cut * (1 + r) ^ L * (r ^ (-(1 / 2 : ℝ)) * (1 + r)) :=
            le_mul_of_one_le_right (by positivity) h1_le_rsqrt
        _ = C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 1) := by rw [pow_succ]; ring
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
              (mul_nonneg hC_pos.le (Real.rpow_nonneg hr.le _))

private lemma active_cut_jump_bounds {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {α_d ρ_m δ_cut ε₁ ε₂ ε_cut : ℝ} {Ψ Y_p Y_m : ℂ → ℂ} {b : ℕ → ℂ → ℂ} {η : ℂ}
    (hα_d : 0 < α_d) (hρ_m : 0 < ρ_m) (hδ_cut : 0 < δ_cut) (hε_cut : 0 < ε_cut)
    (hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4)
    (hδ_lt_gap : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hε_le1 : ε_cut ≤ ε₁) (hε_le2 : ε_cut ≤ ε₂) (hε_le_δ : ε_cut ≤ δ_cut / 8)
    (hη_pm : η = 1 ∨ η = -1)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hε₂_pow : ∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_cut / 8)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ_m))
    (hΨ'_diff : DifferentiableOn ℂ (deriv Ψ) (Metric.closedBall 0 (Real.sqrt (δ_cut / 2))))
    (hΨ_P : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ_m, phasePoly d (Ψ ζ) = saddleValue d 1 ν.val + ζ ^ 2)
    (hYp_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_p t) = saddleValue d 1 ν.val + t)
    (hYm_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_m t) = saddleValue d 1 ν.val + t)
    (hYp_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_p (phasePolyDeriv d (Y_p t))⁻¹ t)
    (hYm_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_m (phasePolyDeriv d (Y_m t))⁻¹ t)
    (hYp_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_p t = Ψ (η * csqrt t))
    (hYm_loc : ∀ t ∈ openCone (α_d / 2) ∩ Metric.ball (0 : ℂ) δ_cut, Y_m t = Ψ (-η * csqrt t))
    (hb_cone : ∀ (L : ℕ) (t : ℂ), t ∈ openCone (α_d / 2) →
      b L t = csqrt t * ((Y_m t) ^ L * (phasePolyDeriv d (Y_m t))⁻¹ - (Y_p t) ^ L * (phasePolyDeriv d (Y_p t))⁻¹))
    (hsheet_pm_loc : ∀ (x ε : ℝ),
      (saddleValue d 1 ν.val).re - δ_cut / 8 ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_cut / 8 →
      0 < ε → ε < ε_cut →
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
        Ψ (η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) ∧
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
        Ψ (-η * csqrt (((x - (saddleValue d 1 ν.val).re : ℝ) : ℂ) - (ε : ℂ) * Complex.I)))
    (L : ℕ) :
    ∃ (δ_out ε_out C_cut : ℝ),
      0 < δ_out ∧ δ_out < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d ∧
      0 < ε_out ∧ 0 < C_cut ∧
      (∀ ε : ℝ, 0 < ε → ε < ε_out →
        IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
        IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
        (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
        |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_out ∧
        |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_out) ∧
      (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_out ≤ x → x < (saddleValue d 1 ν.val).re →
        Tendsto (fun ε : ℝ =>
          (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
          (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_out ≤ x → x < (saddleValue d 1 ν.val).re →
        ∀ ε : ℝ, 0 < ε → ε < ε_out →
          ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
          ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
            C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun ε : ℝ =>
          (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
          (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
      (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_out →
        ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
        ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
          C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2)) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  let δ_out := δ_cut / 8
  let r_ev := Real.sqrt (δ_cut / 2)
  have hδ_out : 0 < δ_out := div_pos hδ_cut (by norm_num)
  have hδ_out_lt : δ_out < σ_re - |c_ν| ^ d := by dsimp [δ_out]; linarith [hδ_lt_gap]
  have hr_ev_lt : r_ev < ρ_m := by
    have h1 : δ_cut / 2 < ρ_m ^ 2 := by nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    calc r_ev < Real.sqrt (ρ_m ^ 2) := Real.sqrt_lt_sqrt (half_pos hδ_cut).le h1
      _ = ρ_m := Real.sqrt_sq hρ_m.le
  obtain ⟨M_Ψ, hM_Ψ⟩ := (isCompact_closedBall (0 : ℂ) r_ev).exists_bound_of_continuousOn
    ((hΨ_diff.mono (Metric.closedBall_subset_closedBall hr_ev_lt.le)).continuousOn)
  obtain ⟨M_Ψ', hM_Ψ'⟩ := (isCompact_closedBall (0 : ℂ) r_ev).exists_bound_of_continuousOn hΨ'_diff.continuousOn
  let ε_out : ℝ := ε_cut / 2
  have hε_out : 0 < ε_out := half_pos hε_cut
  have hε_out_lt : ε_out < ε_cut := half_lt_self hε_cut
  let K_strip2 : Set ℂ := {w : ℂ | σ_re + δ_out ≤ w.re ∧ |w.im - c_ν| ≤ ε_out}
  have hK_strip2_cl : IsClosed K_strip2 := by
    have hc1 : IsClosed {w : ℂ | σ_re + δ_out ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
    have hc2 : IsClosed {w : ℂ | |w.im - c_ν| ≤ ε_out} :=
      isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    exact hc1.inter hc2
  have hK_strip2_avoid : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_strip2 := fun μ hmem => by
    by_cases hμν : μ = ν
    · subst hμν; linarith [hmem.1]
    · have hne : (saddleValue d 1 μ.val).im ≠ c_ν := fun h => hμν (saddleValue_im_inj hd h)
      have hlt1 : |(saddleValue d 1 μ.val).im - c_ν| < ε₁ := lt_of_le_of_lt hmem.2 (lt_of_lt_of_le hε_out_lt hε_le1)
      have hre_μ : 0 < (saddleValue d 1 μ.val).re := by linarith [hmem.1, hre]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (hε₁_prop _ (sub_pos.mpr h1) (by rwa [abs_of_neg (sub_neg.mpr h1), neg_sub] at hlt1)).1 μ hre_μ (by dsimp [c_ν, σ]; ring)
      · exact (hε₁_prop _ (sub_pos.mpr h2) (by rwa [abs_of_pos (sub_pos.mpr h2)] at hlt1)).2.1 μ hre_μ (by dsimp [c_ν, σ]; ring)
  obtain ⟨c_st, hc_st, hc_st_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_strip2_cl hK_strip2_avoid
  let C_loc : ℝ := (max M_Ψ 1) ^ L * (max M_Ψ' 1) + 1
  let C_st : ℝ := 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st + 1
  let C_cut : ℝ := max C_loc C_st
  have hC_pos : 0 < C_cut := lt_of_lt_of_le (by dsimp [C_loc]; positivity) (le_max_left _ _)
  have hC_loc_ge : (max M_Ψ 1) ^ L * (max M_Ψ' 1) ≤ C_cut := le_trans (by dsimp [C_loc]; linarith) (le_max_left _ _)
  have hC_st_ge : 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st ≤ C_cut := le_trans (by dsimp [C_st]; linarith) (le_max_right _ _)
  obtain ⟨hl_lim, hl_bd⟩ := active_cut_left_parts hd hρ_m hδ_cut hε_cut hδ_le_ρ hε_le_δ hη_pm
    hΨ_diff hΨ_P hM_Ψ hM_Ψ' L hC_loc_ge hsheet_pm_loc
  obtain ⟨hr_lim, hr_bd⟩ := active_cut_right_parts hd hy_ok hα_d hρ_m hδ_cut hε_cut hc_st hC_pos
    hδ_le_ρ hε_le1 hε_le2 hε_le_δ hη_pm hcone_avoid hε₁_prop hε₂_pow hΨ_diff hΨ_P hM_Ψ hM_Ψ'
    hc_st_bd hYp_P_fn hYm_P_fn hYp_sd hYm_sd hYp_loc hYm_loc hb_cone hsheet_pm_loc L hC_loc_ge hC_st_ge
  refine ⟨δ_out, ε_out, C_cut, hδ_out, hδ_out_lt, hε_out, hC_pos, ?_, hl_lim, hl_bd, hr_lim, hr_bd⟩
  intro ε hε0 hεlt
  have hε_1 : ε < ε₁ := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le1
  have hε_2 : ε < ε₂ := lt_of_lt_of_le (lt_trans hεlt hε_out_lt) hε_le2
  obtain ⟨h1, h2, h3⟩ := hε₁_prop ε hε0 hε_1
  exact ⟨h1, h2, h3,
    hε₂_pow (c_ν - ε) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2),
    hε₂_pow (c_ν + ε) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)⟩

private theorem exists_saddle_kernel_active {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {α_d ε₁ : ℝ} (hα_d : 0 < α_d) (hα_d4 : α_d ≤ Real.pi / 4) (hε₁ : 0 < ε₁)
    (hcone_avoid : ∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α_d →
      saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hy_star_tend : Tendsto (fun x : ℝ => horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I))
      (𝓝[<] (saddleValue d 1 ν.val).re) (𝓝 (saddlePoint d 1 ν.val))) :
    ∃ (ρ α : ℝ) (lead : ℂ) (b : ℕ → ℂ → ℂ),
      0 < ρ ∧ 0 < α ∧ α ≤ Real.pi / 4 ∧
      (ν.val = 0 → lead ≠ 0) ∧
      (∀ L : ℕ, b L 0 = (saddlePoint d 1 ν.val) ^ L * lead) ∧
      (∀ L : ℕ, DifferentiableOn ℂ (b L) (Metric.ball 0 ρ ∪ openCone α)) ∧
      (∀ L : ℕ, ∃ M_b : ℝ, 0 < M_b ∧
        ∀ t ∈ Metric.ball (0 : ℂ) ρ ∪ openCone α, ‖b L t‖ ≤ M_b * (1 + ‖t‖) ^ (L + 2)) ∧
      (∀ L : ℕ, ∃ (δ_cut ε_cut C_cut : ℝ),
        0 < δ_cut ∧ δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d ∧
        0 < ε_cut ∧ 0 < C_cut ∧
        (∀ ε : ℝ, 0 < ε → ε < ε_cut →
          IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
          IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
          (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
          |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
          |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut) ∧
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          Tendsto (fun ε : ℝ =>
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          ∀ ε : ℝ, 0 < ε → ε < ε_cut →
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
              C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) ∧
        (∀ r : ℝ, 0 < r →
          Tendsto (fun ε : ℝ =>
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
        (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
            C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2))) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  have hx0_lt : |c_ν| ^ d < σ_re := by
    have h1 := real_curve_left_of_pos_re_saddles hd hre
    dsimp [c_ν, σ_re, σ]; linarith
  obtain ⟨ρ_m, r_U, Ψ, c₀, hρ_m, hr_U, hc₀_ne, hΨ0, hΨ_sd, hΨ_diff, hΨ_P, hΨ_inj, hΨ_surj⟩ :=
    exists_morse_chart hd ν.val
  obtain ⟨a_m, ha_m_lt, ha_m_prop⟩ :=
    eventually_nhdsLT_of_real (Metric.tendsto_nhds.mp hy_star_tend r_U hr_U)
  let δ_cut : ℝ := min (ρ_m ^ 2 / 4) (min ((σ_re - |c_ν| ^ d) / 2) ((σ_re - a_m) / 2))
  have hδ_cut : 0 < δ_cut := lt_min (by positivity) (lt_min (half_pos (sub_pos.mpr hx0_lt)) (half_pos (sub_pos.mpr ha_m_lt)))
  have hδ_le_ρ : δ_cut ≤ ρ_m ^ 2 / 4 := min_le_left _ _
  have hδ_lt_gap : δ_cut < σ_re - |c_ν| ^ d :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self (sub_pos.mpr hx0_lt))
  have hδ_le_a : δ_cut ≤ (σ_re - a_m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη_pm, hη_left⟩ := active_left_sign hd hy_ok hρ_m hδ_cut hδ_le_ρ hδ_lt_gap hδ_le_a
    hΨ_diff hΨ_P hΨ_inj hΨ_surj ha_m_prop
  have hη_ne : η ≠ 0 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hη_sq : η ^ 2 = 1 := by rcases hη_pm with rfl | rfl <;> norm_num
  have hη_norm : ‖η‖ = 1 := by rcases hη_pm with rfl | rfl <;> simp
  have hnegη_pm : -η = 1 ∨ -η = -1 := by
    rcases hη_pm with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  let r_base : ℝ := δ_cut / 2
  have hr_base : 0 < r_base := half_pos hδ_cut
  let y_base_p : ℂ := Ψ (η * ((Real.sqrt r_base : ℝ) : ℂ))
  let y_base_m : ℂ := Ψ (-η * ((Real.sqrt r_base : ℝ) : ℂ))
  have hy_bp_P : phasePoly d y_base_p = σ + (r_base : ℂ) := by
    have hlt_sq : r_base < ρ_m ^ 2 := by dsimp [r_base]; nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    have hmem : η * ((Real.sqrt r_base : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hη_norm, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt r_base ≤ Real.sqrt (ρ_m ^ 2) := Real.sqrt_le_sqrt hlt_sq.le
        _ = ρ_m := Real.sqrt_sq hρ_m.le
    rw [hΨ_P _ hmem, mul_pow, hη_sq, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hr_base.le]
  have hy_bm_P : phasePoly d y_base_m = σ + (r_base : ℂ) := by
    have hlt_sq : r_base < ρ_m ^ 2 := by dsimp [r_base]; nlinarith [hδ_le_ρ, sq_pos_of_pos hρ_m]
    have hmem : -η * ((Real.sqrt r_base : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ_m := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_neg, hη_norm, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt r_base ≤ Real.sqrt (ρ_m ^ 2) := Real.sqrt_le_sqrt hlt_sq.le
        _ = ρ_m := Real.sqrt_sq hρ_m.le
    rw [hΨ_P _ hmem, mul_pow, neg_sq, hη_sq, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hr_base.le]
  let Y_p : ℂ → ℂ := fun t => starLift d (σ + (r_base : ℂ)) y_base_p (σ + t)
  let Y_m : ℂ → ℂ := fun t => starLift d (σ + (r_base : ℂ)) y_base_m (σ + t)
  have hcone_star := active_cone_star (d := d) (ν := ν) hα_d hα_d4 hr_base hcone_avoid
  have hU_open : IsOpen ((fun z => σ + z) '' openCone (α_d / 2)) :=
    (Homeomorph.addLeft σ).isOpenMap (openCone (α_d / 2)) (isOpen_openCone (half_pos hα_d) (by linarith [Real.pi_pos]))
  have hYp_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_p t) = σ + t := fun t ht =>
    starLift_phasePoly hd hy_bp_P (hcone_star t ht)
  have hYm_P_fn : ∀ t ∈ openCone (α_d / 2), phasePoly d (Y_m t) = σ + t := fun t ht =>
    starLift_phasePoly hd hy_bm_P (hcone_star t ht)
  have hYp_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_p (phasePolyDeriv d (Y_p t))⁻¹ t := fun t ht => by
    have h1 := starLift_hasStrictDerivAt hd hU_open hy_bp_P
      (fun w hw => by rcases hw with ⟨u, hu, rfl⟩; exact hcone_star u hu) ⟨t, ht, rfl⟩
    simpa [Y_p, Function.comp_def] using h1.comp t ((hasStrictDerivAt_id t).const_add σ)
  have hYm_sd : ∀ t ∈ openCone (α_d / 2), HasStrictDerivAt Y_m (phasePolyDeriv d (Y_m t))⁻¹ t := fun t ht => by
    have h1 := starLift_hasStrictDerivAt hd hU_open hy_bm_P
      (fun w hw => by rcases hw with ⟨u, hu, rfl⟩; exact hcone_star u hu) ⟨t, ht, rfl⟩
    simpa [Y_m, Function.comp_def] using h1.comp t ((hasStrictDerivAt_id t).const_add σ)
  have hYp_loc := active_starLift_eq_morse hd hα_d hα_d4 hρ_m hδ_cut hδ_le_ρ hη_pm hΨ_diff hΨ_P hcone_star
  have hYm_loc := active_starLift_eq_morse hd hα_d hα_d4 hρ_m hδ_cut hδ_le_ρ hnegη_pm hΨ_diff hΨ_P hcone_star
  obtain ⟨b, hΨ'_diff, hb_cone, hb0, hb_diff, hb_bd⟩ := active_kernel_holo_bound hd hα_d hα_d4 hρ_m hδ_cut hδ_le_ρ
    hη_pm hΨ0 hΨ_sd hΨ_diff hΨ_P hcone_avoid Y_p Y_m hYp_P_fn hYm_P_fn hYp_sd hYm_sd hYp_loc hYm_loc
  obtain ⟨ε₂, ε_cut, _, hε_cut, hε_le1, hε_le2, hε_le_δ, hε₂_pow, hsheet_pm_loc⟩ :=
    active_local_sheet_id hd hy_ok hρ_m hδ_cut hε₁ hδ_le_ρ hδ_lt_gap hδ_le_a hη_pm hε₁_prop
      hΨ_diff hΨ_P hΨ_inj hΨ_surj ha_m_prop hη_left
  have hρ : 0 < (Real.sqrt (δ_cut / 2)) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr (half_pos hδ_cut))
  refine ⟨(Real.sqrt (δ_cut / 2)) ^ 2 / 2, α_d / 2, -(η * c₀⁻¹), b, half_pos hρ, half_pos hα_d, by linarith,
    fun _ => neg_ne_zero.mpr (mul_ne_zero hη_ne (inv_ne_zero hc₀_ne)), hb0, hb_diff, hb_bd, ?_⟩
  intro L
  exact active_cut_jump_bounds hd hre hy_ok hα_d hρ_m hδ_cut hε_cut hδ_le_ρ hδ_lt_gap
    hε_le1 hε_le2 hε_le_δ hη_pm hcone_avoid hε₁_prop hε₂_pow hΨ_diff hΨ'_diff hΨ_P
    hYp_P_fn hYm_P_fn hYp_sd hYm_sd hYp_loc hYm_loc hb_cone hsheet_pm_loc L

/-! ### Case B (Inactive Saddle) modular helpers -/

private lemma inactive_local_sheet_eq_phi {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {y_star : ℂ} {φ : ℂ → ℂ} {r_U r_φ a_m δ_out ε₁ : ℝ}
    (hr_φ : 0 < r_φ) (hδ_out : 0 < δ_out) (hε₁ : 0 < ε₁)
    (hδ_le_rφ : δ_out ≤ r_φ / 4)
    (hδ_out_lt : δ_out < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hδ_le_a : δ_out ≤ ((saddleValue d 1 ν.val).re - a_m) / 2)
    (hr_U_prop : ∀ y : ℂ, dist y y_star < r_U → φ (phasePoly d y) = y ∧ phasePolyDeriv d y ≠ 0)
    (hr_φ_prop : ∀ w : ℂ, dist w (saddleValue d 1 ν.val) < r_φ → φ w ∈ Metric.ball y_star r_U ∧ phasePoly d (φ w) = w)
    (ha_m_prop : ∀ x : ℝ, a_m < x → x < (saddleValue d 1 ν.val).re →
      dist (horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I)) y_star < r_U)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0)) :
    ContinuousOn φ (Metric.closedBall (saddleValue d 1 ν.val) (r_φ / 2)) ∧
    ∃ (ε₂ ε_out : ℝ), 0 < ε₂ ∧ 0 < ε_out ∧ ε_out ≤ ε₁ / 2 ∧ ε_out ≤ ε₂ / 2 ∧ ε_out ≤ δ_out ∧
      (∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_out) ∧
      (∀ (x ε : ℝ), (saddleValue d 1 ν.val).re - δ_out ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_out →
        0 < ε → ε < ε_out →
        horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
          φ ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) ∧
        horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
          φ ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  have hφ_cont_ball : ContinuousOn φ (Metric.closedBall σ (r_φ / 2)) := fun w hw => by
    have hw_b : dist w σ < r_φ := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hr_φ)
    obtain ⟨hφw_U, hPφw⟩ := hr_φ_prop w hw_b
    have hsd_u := hasStrictDerivAt_phasePoly (d := d) (by omega : 1 ≤ d) (φ w)
    have hne_u := (hr_U_prop (φ w) (Metric.mem_ball.mp hφw_U)).2
    have hleft_u : ∀ᶠ u in 𝓝 (φ w), φ (phasePoly d u) = u :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hφw_U) fun u hu => (hr_U_prop u (Metric.mem_ball.mp hu)).1
    have hsd_φ := hsd_u.to_local_left_inverse hne_u hleft_u
    rw [hPφw] at hsd_φ
    exact hsd_φ.hasDerivAt.continuousAt.continuousWithinAt
  have hcont_pow : ContinuousAt (fun y : ℝ => |y| ^ d) c_ν := (continuous_abs.pow d).continuousAt
  obtain ⟨ε₂, hε₂, hε₂_pow⟩ := Metric.eventually_nhds_iff.mp
    (hcont_pow.eventually (Iio_mem_nhds (by linarith [hδ_out_lt] : |c_ν| ^ d < σ_re - δ_out)))
  have hw_star_hy : Even d ∨ c_ν < 0 := by
    rcases hy_ok with hev | hle
    · exact Or.inl hev
    · by_cases hev : Even d
      · exact Or.inl hev
      · exact Or.inr (lt_of_le_of_ne hle (saddleValue_im_ne_zero_of_odd hd (Nat.not_even_iff_odd.mp hev) ν.val))
  have hw_star_sd := horizSheet_hasStrictDerivAt hd (w := ((σ_re - δ_out : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)
    (by simpa using hw_star_hy) (by simp; linarith [hδ_out_lt]) (by
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      intro μ _ him; have hμ := (saddleValue_im_inj hd him).symm; subst hμ; linarith)
  have hmem_U0 : horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) ∈ Metric.ball y_star r_U :=
    ha_m_prop (σ_re - δ_out) (by linarith [hδ_le_a]) (by linarith)
  have hev_U_pm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I) ∈ Metric.ball y_star r_U ∧
      horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) ∈ Metric.ball y_star r_U := by
    have h1 := hw_star_sd.hasDerivAt.continuousAt.tendsto.comp (tendsto_add_im_plus_nhdsGT (σ_re - δ_out) c_ν)
    have h2 := hw_star_sd.hasDerivAt.continuousAt.tendsto.comp (tendsto_add_im_minus_nhdsGT (σ_re - δ_out) c_ν)
    exact Filter.Eventually.and (h1.eventually (Metric.isOpen_ball.mem_nhds hmem_U0))
      (h2.eventually (Metric.isOpen_ball.mem_nhds hmem_U0))
  obtain ⟨ε₃, hε₃, hε₃_prop⟩ := eventually_nhdsGT_of_real hev_U_pm
  let ε_out : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (ε₃ / 2) δ_out)
  have hε_out : 0 < ε_out := lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) (lt_min (half_pos hε₃) hδ_out)
  refine ⟨hφ_cont_ball, ε₂, ε_out, hε₂, hε_out, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_right _ _), fun y hy => hε₂_pow hy, ?_⟩
  intro x ε hx1 hx2 hε0 hεlt
  have hε_1 : ε < ε₁ := lt_of_lt_of_le hεlt (le_trans ((min_le_left _ _).trans (min_le_left _ _)) (half_le_self hε₁.le))
  have hε_2 : ε < ε₂ := lt_of_lt_of_le hεlt (le_trans ((min_le_left _ _).trans (min_le_right _ _)) (half_le_self hε₂.le))
  have hε_3 : ε < ε₃ := lt_of_lt_of_le hεlt (le_trans ((min_le_right _ _).trans (min_le_left _ _)) (half_le_self hε₃.le))
  have hε_δ : ε < δ_out := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hnc_m, hnc_p, hy_p_ok⟩ := hε₁_prop ε hε0 hε_1
  have hy_m_ok : Even d ∨ c_ν - ε ≤ 0 := hy_ok.imp id (fun h => by linarith)
  have hpow_p : |c_ν + ε| ^ d < σ_re - δ_out :=
    hε₂_pow (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)
  have hpow_m : |c_ν - ε| ^ d < σ_re - δ_out :=
    hε₂_pow (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2)
  obtain ⟨hUp, hUm⟩ := hε₃_prop ε hε0 hε_3
  have hmatch_one : ∀ (y : ℝ), (Even d ∨ y ≤ 0) → IsNonCritHeight d y → |y| ^ d < σ_re - δ_out →
      |y - c_ν| < δ_out →
      horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.ball y_star r_U →
      horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I) = φ ((x : ℂ) + (y : ℂ) * Complex.I) := fun y hy_y hnc_y hpow_y hy_d hU_y => by
    have hhs_c := horizSheet_continuousOn_Icc hd (σ_re - δ_out) (σ_re + δ_out) hy_y hpow_y.le (by linarith)
      (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)
    have hseg_cb : ∀ t ∈ Icc (σ_re - δ_out) (σ_re + δ_out),
        ((t : ℂ) + (y : ℂ) * Complex.I) ∈ Metric.closedBall σ (r_φ / 2) := fun t ht => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hrew : (t : ℂ) + (y : ℂ) * Complex.I - σ = ((t - σ_re : ℝ) : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I := by
        rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
      rw [hrew]
      have h1 : |t - σ_re| ≤ δ_out := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ‖((t - σ_re : ℝ) : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((t - σ_re : ℝ) : ℂ)‖ + ‖((y - c_ν : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |t - σ_re| + |y - c_ν| := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ δ_out + δ_out := by linarith
        _ ≤ r_φ / 2 := by linarith [hδ_le_rφ]
    have hinit : horizSheet d (((σ_re - δ_out : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        φ (((σ_re - δ_out : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      have hP := horizSheet_phasePoly_xy hd hy_y hpow_y.le (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)
      have h1 := (hr_U_prop _ (Metric.mem_ball.mp hU_y)).1
      rw [hP] at h1
      exact h1.symm
    exact phasePoly_lift_unique_on_Icc hd (by linarith : σ_re - δ_out ≤ σ_re + δ_out) hhs_c
      (hφ_cont_ball.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hseg_cb) hinit
      (fun t ht => horizSheet_phasePoly_xy hd hy_y (lt_of_lt_of_le hpow_y ht.1).le
        (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim))
      (fun t ht => (hr_φ_prop _ (lt_of_le_of_lt (Metric.mem_closedBall.mp (hseg_cb t ht)) (half_lt_self hr_φ))).2)
      (fun t ht h0 => by
        obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
        have hP := horizSheet_phasePoly_xy hd hy_y (lt_of_lt_of_le hpow_y ht.1).le
          (fun μ' hre_μ him_μ => (hnc_y μ' hre_μ him_μ).elim)
        rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val] at hP
        have hre_μ : 0 < (saddleValue d 1 μ.val).re := by
          have h1 := congrArg Complex.re hP; simp at h1
          have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
          exact lt_of_le_of_ne (by linarith [ht.1, pow_nonneg (abs_nonneg y) d]) (Ne.symm hne)
        exact hnc_y μ hre_μ (by have h1 := congrArg Complex.im hP; simpa using h1.symm))
      x ⟨hx1, hx2⟩
  exact ⟨hmatch_one (c_ν + ε) hy_p_ok hnc_p hpow_p (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact hε_δ) hUp,
    hmatch_one (c_ν - ε) hy_m_ok hnc_m hpow_m (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_δ) hUm⟩

private lemma inactive_right_lim_gt {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {φ : ℂ → ℂ} {r_U r_φ δ_out ε₁ ε₂ ε_out r : ℝ} {y_star : ℂ}
    (hr_φ : 0 < r_φ) (hδ_out : 0 < δ_out) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε_out : 0 < ε_out)
    (hδ_le_rφ : δ_out ≤ r_φ / 4) (hδ_lt_r : δ_out < r)
    (hε_le1 : ε_out ≤ ε₁ / 2) (hε_le2 : ε_out ≤ ε₂ / 2)
    (hr_φ_prop : ∀ w : ℂ, dist w (saddleValue d 1 ν.val) < r_φ → φ w ∈ Metric.ball y_star r_U ∧ phasePoly d (φ w) = w)
    (hφ_cont_ball : ContinuousOn φ (Metric.closedBall (saddleValue d 1 ν.val) (r_φ / 2)))
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hε₂_pow : ∀ y : ℝ, dist y (saddleValue d 1 ν.val).im < ε₂ → |y| ^ d < (saddleValue d 1 ν.val).re - δ_out)
    (hsheet_eq_φ : ∀ (x ε : ℝ),
      (saddleValue d 1 ν.val).re - δ_out ≤ x → x ≤ (saddleValue d 1 ν.val).re + δ_out →
      0 < ε → ε < ε_out →
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) =
        φ ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I) ∧
      horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I) =
        φ ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I))
    (L : ℕ) :
    Tendsto (fun ε : ℝ =>
      (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
      (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  have hδ_b : σ + (δ_out : ℂ) ∈ Metric.ball σ (r_φ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_out.le]
    linarith [hδ_le_rφ]
  have hP_φδ : phasePoly d (φ (σ + (δ_out : ℂ))) = σ + (δ_out : ℂ) :=
    (hr_φ_prop (σ + (δ_out : ℂ)) (lt_trans (Metric.mem_ball.mp hδ_b) (half_lt_self hr_φ))).2
  have hav_seg : ∀ s ∈ Icc (0 : ℝ) (r - δ_out), ∀ μ : Fin (d - 1),
      (σ + (δ_out : ℂ)) + (s : ℂ) * 1 ≠ saddleValue d 1 μ.val := fun s hs μ heq => by
    by_cases hμν : μ = ν
    · subst hμν; have hre_eq := congrArg Complex.re heq; simp [σ] at hre_eq; linarith [hs.1]
    · exact hμν (saddleValue_im_inj hd (by simpa [σ] using (congrArg Complex.im heq).symm))
  obtain ⟨α_r, hα0, hαP, hαd⟩ := rayLift_exists hd (σ + (δ_out : ℂ)) 1 (φ (σ + (δ_out : ℂ)))
    (R := r - δ_out) (sub_nonneg.mpr hδ_lt_r.le) hP_φδ hav_seg
  have hαc : ContinuousOn α_r (Icc 0 (r - δ_out)) := fun s hs => (hαd s hs).continuousWithinAt
  obtain ⟨δ₁, _, ψ_s, hδ₁, _, hψ_sd, _, hψ_match⟩ :=
    rayLift_holomorphic_end hd (σ + (δ_out : ℂ)) 1 (φ (σ + (δ_out : ℂ))) (sub_nonneg.mpr hδ_lt_r.le)
      hP_φδ hav_seg hα0 hαP hαc
  have hr_eq : (σ + (δ_out : ℂ)) + ((r - δ_out : ℝ) : ℂ) * 1 = σ + (r : ℂ) := by push_cast; ring
  have hψ_val : ψ_s (σ + (r : ℂ)) = α_r (r - δ_out) := by
    have h1 := hψ_match (σ + (δ_out : ℂ)) 1 (φ (σ + (δ_out : ℂ))) α_r
      (by simpa using hδ₁) (by simpa using hδ₁) (by simpa using hδ₁) hα0 hαc hαP
    rw [hr_eq] at h1; exact h1.symm
  have hP'_end : phasePolyDeriv d (α_r (r - δ_out)) ≠ 0 := fun h0 => by
    obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
    have hP := hαP (r - δ_out) (right_mem_Icc.mpr (sub_nonneg.mpr hδ_lt_r.le))
    rw [hμ, phasePoly_saddlePoint (d := d) (by omega) μ.val] at hP
    exact hav_seg (r - δ_out) (right_mem_Icc.mpr (sub_nonneg.mpr hδ_lt_r.le)) μ hP.symm
  have hlim_side : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (α_r (r - δ_out))) := fun sgn hsgn => by
    have hφ_lim : Tendsto (fun ε : ℝ => horizSheet d (((σ_re + δ_out : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (φ (σ + (δ_out : ℂ)))) := by
      have hcf := contAt_of_contOn_closedBall hφ_cont_ball hδ_b
      have hrew : ((σ_re + δ_out : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I = σ + (δ_out : ℂ) := by
        rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
      have harg : Tendsto (fun ε : ℝ => ((σ_re + δ_out : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I)
          (𝓝[>] (0 : ℝ)) (𝓝 (σ + (δ_out : ℂ))) := by
        rw [← hrew]; exact tendsto_add_im_sgn_nhdsGT (σ_re + δ_out) c_ν sgn
      have h1 := hcf.tendsto.comp harg
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_out] with ε hε
      dsimp only [Function.comp_apply]
      rcases hsgn with rfl | rfl
      · rw [one_mul]
        exact (hsheet_eq_φ (σ_re + δ_out) ε (by dsimp [σ_re, σ]; linarith) le_rfl hε.1 hε.2).1.symm
      · rw [show c_ν + (-1) * ε = c_ν - ε by ring]
        exact (hsheet_eq_φ (σ_re + δ_out) ε (by dsimp [σ_re, σ]; linarith) le_rfl hε.1 hε.2).2.symm
    have hψ_lim : Tendsto (fun ε : ℝ => ψ_s (σ + (r : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (α_r (r - δ_out))) := by
      rw [← hψ_val]
      have hsd_r : ContinuousAt ψ_s (σ + (r : ℂ)) := by rw [← hr_eq]; exact hψ_sd.hasDerivAt.continuousAt
      exact hsd_r.tendsto.comp (tendsto_z_add_sgn_epsI_nhdsGT (σ + (r : ℂ)) sgn)
    refine hψ_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε_out hδ₁), Metric.tendsto_nhds.mp hφ_lim δ₁ hδ₁] with ε hε hclose
    have hε_1 : ε < ε₁ := lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _)) (le_trans hε_le1 (half_le_self hε₁.le))
    have hε_2 : ε < ε₂ := lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_left _ _)) (le_trans hε_le2 (half_le_self hε₂.le))
    have hnc_y : IsNonCritHeight d (c_ν + sgn * ε) := by
      rcases hsgn with rfl | rfl
      · simpa using (hε₁_prop ε hε.1 hε_1).2.1
      · simpa [sub_eq_add_neg] using (hε₁_prop ε hε.1 hε_1).1
    have hy_y_ok : Even d ∨ c_ν + sgn * ε ≤ 0 := by
      rcases hsgn with rfl | rfl
      · simpa using (hε₁_prop ε hε.1 hε_1).2.2
      · exact hy_ok.imp id (fun h => by linarith [hε.1])
    have hpow_y : |c_ν + sgn * ε| ^ d < σ_re - δ_out := hε₂_pow (c_ν + sgn * ε) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
        show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hε.1]; exact hε_2)
    let β : ℝ → ℂ := fun s => horizSheet d (((σ_re + δ_out + s : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I)
    have hβ_c : ContinuousOn β (Icc 0 (r - δ_out)) :=
      (horizSheet_continuousOn_Icc hd (σ_re + δ_out) (σ_re + r) hy_y_ok
        (by linarith : |c_ν + sgn * ε| ^ d ≤ σ_re + δ_out) (by linarith)
        (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)).comp
        (continuous_const.add continuous_id).continuousOn fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hβ_P : ∀ s ∈ Icc (0 : ℝ) (r - δ_out),
        phasePoly d (β s) = (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) + (s : ℂ) * 1 := fun s hs => by
      dsimp [β]
      rw [horizSheet_phasePoly_xy hd hy_y_ok (by linarith [hs.1, hpow_y])
        (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim), ← complex_re_add_im σ]
      dsimp [σ_re, c_ν]; push_cast; ring
    have hw0_dist : ‖(σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) - (σ + (δ_out : ℂ))‖ < δ₁ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hε.1]
      exact lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hmatch := hψ_match (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) 1 (β 0) β
      hw0_dist (by simpa using hδ₁) (by simpa [β, dist_eq_norm] using hclose) rfl hβ_c hβ_P
    have hlhs_eq : β (r - δ_out) = horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + sgn * ε : ℝ) : ℂ) * Complex.I) := by
      dsimp [β]; rw [show σ_re + δ_out + (r - δ_out) = σ_re + r by ring]
    have hrhs_eq : (σ + (δ_out : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) + ((r - δ_out : ℝ) : ℂ) * 1 =
        σ + (r : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I := by push_cast; ring
    exact (hlhs_eq.symm.trans (hmatch.trans (congrArg ψ_s hrhs_eq))).symm
  have hcf := continuousAt_pow_mul_inv_phasePolyDeriv hd L hP'_end
  have hlim_p : Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (α_r (r - δ_out))) := by
    simpa [one_mul] using hlim_side 1 (Or.inl rfl)
  have hlim_m : Tendsto (fun ε : ℝ => horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (α_r (r - δ_out))) := by
    simpa [sub_eq_add_neg] using hlim_side (-1) (Or.inr rfl)
  have hsub := (hcf.tendsto.comp hlim_m).sub (hcf.tendsto.comp hlim_p)
  rwa [sub_self] at hsub

private theorem exists_saddle_kernel_inactive {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {α_d ε₁ : ℝ} {y_star : ℂ} (hα_d : 0 < α_d) (hα_d4 : α_d ≤ Real.pi / 4) (hε₁ : 0 < ε₁)
    (hε₁_prop : ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0))
    (hy_star_P : phasePoly d y_star = saddleValue d 1 ν.val)
    (hy_star_tend : Tendsto (fun x : ℝ => horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I))
      (𝓝[<] (saddleValue d 1 ν.val).re) (𝓝 y_star))
    (hact : y_star ≠ saddlePoint d 1 ν.val) :
    ∃ (ρ α : ℝ) (lead : ℂ) (b : ℕ → ℂ → ℂ),
      0 < ρ ∧ 0 < α ∧ α ≤ Real.pi / 4 ∧
      (ν.val = 0 → lead ≠ 0) ∧
      (∀ L : ℕ, b L 0 = (saddlePoint d 1 ν.val) ^ L * lead) ∧
      (∀ L : ℕ, DifferentiableOn ℂ (b L) (Metric.ball 0 ρ ∪ openCone α)) ∧
      (∀ L : ℕ, ∃ M_b : ℝ, 0 < M_b ∧
        ∀ t ∈ Metric.ball (0 : ℂ) ρ ∪ openCone α, ‖b L t‖ ≤ M_b * (1 + ‖t‖) ^ (L + 2)) ∧
      (∀ L : ℕ, ∃ (δ_cut ε_cut C_cut : ℝ),
        0 < δ_cut ∧ δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d ∧
        0 < ε_cut ∧ 0 < C_cut ∧
        (∀ ε : ℝ, 0 < ε → ε < ε_cut →
          IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
          IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
          (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
          |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
          |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut) ∧
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          Tendsto (fun ε : ℝ =>
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          ∀ ε : ℝ, 0 < ε → ε < ε_cut →
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
              C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) ∧
        (∀ r : ℝ, 0 < r →
          Tendsto (fun ε : ℝ =>
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
        (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
            C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2))) := by
  let σ := saddleValue d 1 ν.val
  let σ_re := σ.re
  let c_ν := σ.im
  have hx0_lt : |c_ν| ^ d < σ_re := by
    have h1 := real_curve_left_of_pos_re_saddles hd hre; dsimp [c_ν, σ_re, σ]; linarith
  have hν_ne0 : ν.val ≠ 0 := fun h0 => by
    apply hact
    rw [h0] at hy_star_tend ⊢
    exact tendsto_nhds_unique hy_star_tend (horizSheet_zero_tendsto_saddlePoint hd)
  have hP'_ys : phasePolyDeriv d y_star ≠ 0 := fun h0 => by
    obtain ⟨μ, hμ⟩ := (phasePolyDeriv_eq_zero_iff hd y_star).mp h0
    have hP : saddleValue d 1 μ.val = σ := by
      rw [← phasePoly_saddlePoint (d := d) (by omega) μ.val, ← hμ]; exact hy_star_P
    have hμν : μ = ν := saddleValue_im_inj hd (congrArg Complex.im hP)
    subst hμν; exact hact hμ
  have hsd_ys := hasStrictDerivAt_phasePoly (d := d) (by omega : 1 ≤ d) y_star
  let φ := hsd_ys.localInverse (phasePoly d) (phasePolyDeriv d y_star) y_star hP'_ys
  have hφ_sd : HasStrictDerivAt φ (phasePolyDeriv d y_star)⁻¹ σ := by
    dsimp [σ]; rw [← hy_star_P]; exact hsd_ys.to_localInverse hP'_ys
  have hP'_ev : ∀ᶠ y in 𝓝 y_star, phasePolyDeriv d y ≠ 0 :=
    (hasDerivAt_phasePolyDeriv (d := d) (by omega) y_star).continuousAt.eventually_ne hP'_ys
  obtain ⟨r_U, hr_U, hr_U_prop⟩ := Metric.eventually_nhds_iff.mp ((hsd_ys.eventually_left_inverse hP'_ys).and hP'_ev)
  have hφ_val : φ σ = y_star := by
    have h0 := (hr_U_prop (y := y_star) (by simpa using hr_U)).1
    rwa [hy_star_P] at h0
  have hφ_right := hsd_ys.eventually_right_inverse hP'_ys
  rw [hy_star_P] at hφ_right
  have hφ_in : ∀ᶠ w in 𝓝 σ, φ w ∈ Metric.ball y_star r_U := by
    have hbm : Metric.ball y_star r_U ∈ 𝓝 (φ σ) := by rw [hφ_val]; exact Metric.ball_mem_nhds y_star hr_U
    exact hφ_sd.hasDerivAt.continuousAt.eventually hbm
  obtain ⟨r_φ, hr_φ, hr_φ_prop⟩ := Metric.eventually_nhds_iff.mp (hφ_in.and hφ_right)
  obtain ⟨a_m, ha_m_lt, ha_m_prop⟩ := eventually_nhdsLT_of_real (Metric.tendsto_nhds.mp hy_star_tend r_U hr_U)
  let δ_out : ℝ := min (r_φ / 4) (min ((σ_re - |c_ν| ^ d) / 2) ((σ_re - a_m) / 2))
  have hδ_out : 0 < δ_out := lt_min (by positivity) (lt_min (half_pos (sub_pos.mpr hx0_lt)) (half_pos (sub_pos.mpr ha_m_lt)))
  have hδ_le_rφ : δ_out ≤ r_φ / 4 := min_le_left _ _
  have hδ_out_lt : δ_out < σ_re - |c_ν| ^ d :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self (sub_pos.mpr hx0_lt))
  have hδ_le_a : δ_out ≤ (σ_re - a_m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hφ_cont_ball, ε₂, ε_out, hε₂, hε_out, hε_le1, hε_le2, hε_le_δ, hε₂_pow, hsheet_eq_φ⟩ :=
    inactive_local_sheet_eq_phi hd hy_ok hr_φ hδ_out hε₁ hδ_le_rφ hδ_out_lt hδ_le_a
      (fun y hy => hr_U_prop hy) (fun w hw => hr_φ_prop hw) ha_m_prop hε₁_prop
  let K_st_r : Set ℂ := {w : ℂ | σ_re + δ_out ≤ w.re ∧ |w.im - c_ν| ≤ ε_out}
  have hK_st_cl : IsClosed K_st_r := by
    have hc1 : IsClosed {w : ℂ | σ_re + δ_out ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
    have hc2 : IsClosed {w : ℂ | |w.im - c_ν| ≤ ε_out} :=
      isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    exact hc1.inter hc2
  have hK_st_avoid : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_st_r := fun μ hmem => by
    by_cases hμν : μ = ν
    · subst hμν; linarith [hmem.1]
    · have hne : (saddleValue d 1 μ.val).im ≠ c_ν := fun h => hμν (saddleValue_im_inj hd h)
      have hlt1 : |(saddleValue d 1 μ.val).im - c_ν| < ε₁ := lt_of_le_of_lt hmem.2 (lt_of_le_of_lt hε_le1 (half_lt_self hε₁))
      have hre_μ : 0 < (saddleValue d 1 μ.val).re := by linarith [hmem.1, hre]
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (hε₁_prop _ (sub_pos.mpr h1) (by rwa [abs_of_neg (sub_neg.mpr h1), neg_sub] at hlt1)).1 μ hre_μ (by dsimp [c_ν, σ]; ring)
      · exact (hε₁_prop _ (sub_pos.mpr h2) (by rwa [abs_of_pos (sub_pos.mpr h2)] at hlt1)).2.1 μ hre_μ (by dsimp [c_ν, σ]; ring)
  obtain ⟨c_st, hc_st, hc_st_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_st_cl hK_st_avoid
  have hφ_P'_ne : ∀ w ∈ Metric.closedBall σ (r_φ / 2), phasePolyDeriv d (φ w) ≠ 0 := fun w hw =>
    (hr_U_prop (Metric.mem_ball.mp (hr_φ_prop (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hr_φ))).1)).2
  refine ⟨1, α_d / 2, 0, fun _ _ => 0, zero_lt_one, half_pos hα_d, by linarith,
    fun h0 => (hν_ne0 h0).elim, fun _ => by simp, fun _ => differentiableOn_const 0,
    fun _ => ⟨1, zero_lt_one, fun _ _ => by simp only [norm_zero, one_mul]; positivity⟩, fun L => ?_⟩
  have hcont_fφ : ContinuousOn (fun w => (φ w) ^ L * (phasePolyDeriv d (φ w))⁻¹) (Metric.closedBall σ (r_φ / 2)) :=
    fun w hw => (continuousAt_pow_mul_inv_phasePolyDeriv hd L (hφ_P'_ne w hw)).comp_continuousWithinAt (hφ_cont_ball w hw)
  obtain ⟨M_loc, hM_loc⟩ := (isCompact_closedBall σ (r_φ / 2)).exists_bound_of_continuousOn hcont_fφ
  have hMloc_pos : 0 < max M_loc 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_loc : ℝ := 2 * (max M_loc 1) * (1 + Real.sqrt δ_out) + 1
  let C_st : ℝ := 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st + 1
  let C_cut : ℝ := max C_loc C_st
  have hC_pos : 0 < C_cut := lt_of_lt_of_le (by dsimp [C_loc]; positivity) (le_max_left _ _)
  refine ⟨δ_out, ε_out, C_cut, hδ_out, hδ_out_lt, hε_out, hC_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- Height conditions
    intro ε hε0 hεlt
    have hε_1 : ε < ε₁ := lt_of_lt_of_le hεlt (le_trans hε_le1 (half_le_self hε₁.le))
    have hε_2 : ε < ε₂ := lt_of_lt_of_le hεlt (le_trans hε_le2 (half_le_self hε₂.le))
    obtain ⟨h1, h2, h3⟩ := hε₁_prop ε hε0 hε_1
    exact ⟨h1, h2, h3,
      hε₂_pow (c_ν - ε) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2),
      hε₂_pow (c_ν + ε) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)⟩
  · -- Left-side cancellation (`σ_re - δ_out ≤ x < σ_re`)
    intro x hx1 hx2
    have hmem_cb : (x : ℂ) + (c_ν : ℂ) * Complex.I ∈ Metric.ball σ (r_φ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : (x : ℂ) + (c_ν : ℂ) * Complex.I - σ = ((x - σ_re : ℝ) : ℂ) := by
        rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
      rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx2)]
      linarith [hδ_le_rφ]
    have hcf := contAt_of_contOn_closedBall hcont_fφ hmem_cb
    have hp : Tendsto (fun ε : ℝ => (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((φ ((x : ℂ) + (c_ν : ℂ) * Complex.I)) ^ L * (phasePolyDeriv d (φ ((x : ℂ) + (c_ν : ℂ) * Complex.I)))⁻¹)) := by
      refine (hcf.tendsto.comp (tendsto_add_im_plus_nhdsGT x c_ν)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_out] with ε hε
      dsimp only [Function.comp_apply]
      rw [(hsheet_eq_φ x ε hx1 (by linarith) hε.1 hε.2).1]
    have hm : Tendsto (fun ε : ℝ => (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((φ ((x : ℂ) + (c_ν : ℂ) * Complex.I)) ^ L * (phasePolyDeriv d (φ ((x : ℂ) + (c_ν : ℂ) * Complex.I)))⁻¹)) := by
      refine (hcf.tendsto.comp (tendsto_add_im_minus_nhdsGT x c_ν)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_out] with ε hε
      dsimp only [Function.comp_apply]
      rw [(hsheet_eq_φ x ε hx1 (by linarith) hε.1 hε.2).2]
    have hsub := hm.sub hp
    rwa [sub_self] at hsub
  · -- Left-side dominated bound
    intro x hx1 hx2 ε hε0 hεlt
    have hloc := hsheet_eq_φ x ε hx1 (by linarith) hε0 hεlt
    rw [hloc.1, hloc.2]
    have hε_δ : ε < δ_out := lt_of_lt_of_le hεlt hε_le_δ
    have hcb_p : (x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I ∈ Metric.closedBall σ (r_φ / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hrew : (x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I - σ = ((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
        rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
      rw [hrew]
      calc ‖((x - σ_re : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ ≤ |x - σ_re| + ε := by
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hε0.le]
        _ ≤ δ_out + δ_out := by rw [abs_of_neg (sub_neg.mpr hx2)]; linarith
        _ ≤ r_φ / 2 := by linarith [hδ_le_rφ]
    have hcb_m : (x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I ∈ Metric.closedBall σ (r_φ / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hrew : (x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I - σ = ((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I := by
        rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
      rw [hrew]
      calc ‖((x - σ_re : ℝ) : ℂ) - (ε : ℂ) * Complex.I‖ ≤ |x - σ_re| + ε := by
            refine (norm_sub_le _ _).trans ?_
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg hε0.le]
        _ ≤ δ_out + δ_out := by rw [abs_of_neg (sub_neg.mpr hx2)]; linarith
        _ ≤ r_φ / 2 := by linarith [hδ_le_rφ]
    have hs_pos : 0 < σ_re - x := sub_pos.mpr hx2
    have hsr_ge : (1 : ℝ) ≤ Real.sqrt δ_out * (σ_re - x) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hs_pos)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hC_ge : 2 * max M_loc 1 * Real.sqrt δ_out ≤ C_cut :=
      le_trans (by dsimp [C_loc]; nlinarith [le_max_right M_loc 1]) (le_max_left _ _)
    refine (add_le_add (hM_loc _ hcb_m) (hM_loc _ hcb_p)).trans ?_
    calc M_loc + M_loc
        ≤ 2 * max M_loc 1 := by linarith [le_max_left M_loc 1]
      _ ≤ 2 * max M_loc 1 * (Real.sqrt δ_out * (σ_re - x) ^ (-(1 / 2 : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hsr_ge
      _ = (2 * max M_loc 1 * Real.sqrt δ_out) * (σ_re - x) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hs_pos.le _)
  · -- Right-side jump limit (`r > 0`)
    intro r hr
    simp only [mul_zero]
    by_cases hr_le : r ≤ δ_out
    · have hmem_cb : ((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I ∈ Metric.ball σ (r_φ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hrew : ((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I - σ = (r : ℂ) := by
          rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith [hδ_le_rφ]
      have hcf := contAt_of_contOn_closedBall hcont_fφ hmem_cb
      have hp : Tendsto (fun ε : ℝ => (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 ((φ (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (φ (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)))⁻¹)) := by
        refine (hcf.tendsto.comp (tendsto_add_im_plus_nhdsGT (σ_re + r) c_ν)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε_out] with ε hε
        dsimp only [Function.comp_apply]
        rw [(hsheet_eq_φ (σ_re + r) ε (by linarith) (by linarith) hε.1 hε.2).1]
      have hm : Tendsto (fun ε : ℝ => (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 ((φ (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (φ (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)))⁻¹)) := by
        refine (hcf.tendsto.comp (tendsto_add_im_minus_nhdsGT (σ_re + r) c_ν)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hε_out] with ε hε
        dsimp only [Function.comp_apply]
        rw [(hsheet_eq_φ (σ_re + r) ε (by linarith) (by linarith) hε.1 hε.2).2]
      have hsub := hm.sub hp
      rwa [sub_self] at hsub
    · push Not at hr_le
      exact inactive_right_lim_gt hd hy_ok hr_φ hδ_out hε₁ hε₂ hε_out hδ_le_rφ hr_le hε_le1 hε_le2
        (fun w hw => hr_φ_prop hw) hφ_cont_ball hε₁_prop hε₂_pow hsheet_eq_φ L
  · -- Right-side dominated bound (`r > 0`)
    intro r hr ε hε0 hεlt
    by_cases hr_le : r ≤ δ_out
    · have hloc := hsheet_eq_φ (σ_re + r) ε (by linarith) (by linarith) hε0 hεlt
      rw [hloc.1, hloc.2]
      have hε_δ : ε < δ_out := lt_of_lt_of_le hεlt hε_le_δ
      have hcb_p : ((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I ∈ Metric.closedBall σ (r_φ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hrew : ((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I - σ = (r : ℂ) + (ε : ℂ) * Complex.I := by
          rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
        rw [hrew]
        calc ‖(r : ℂ) + (ε : ℂ) * Complex.I‖ ≤ r + ε := by
              refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hε0.le]
          _ ≤ r_φ / 2 := by linarith [hδ_le_rφ]
      have hcb_m : ((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I ∈ Metric.closedBall σ (r_φ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hrew : ((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I - σ = (r : ℂ) - (ε : ℂ) * Complex.I := by
          rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
        rw [hrew]
        calc ‖(r : ℂ) - (ε : ℂ) * Complex.I‖ ≤ r + ε := by
              refine (norm_sub_le _ _).trans ?_
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hε0.le]
          _ ≤ r_φ / 2 := by linarith [hδ_le_rφ]
      have hsr_ge : (1 : ℝ) ≤ Real.sqrt δ_out * r ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hr)]
        exact Real.sqrt_le_sqrt hr_le
      have hC_ge : 2 * max M_loc 1 * Real.sqrt δ_out ≤ C_cut :=
        le_trans (by dsimp [C_loc]; nlinarith [le_max_right M_loc 1]) (le_max_left _ _)
      have h1r : (1 : ℝ) ≤ (1 + r) ^ (L + 2) := one_le_pow₀ (by linarith)
      refine (add_le_add (hM_loc _ hcb_m) (hM_loc _ hcb_p)).trans ?_
      calc M_loc + M_loc
          ≤ 2 * max M_loc 1 := by linarith [le_max_left M_loc 1]
        _ ≤ 2 * max M_loc 1 * (Real.sqrt δ_out * r ^ (-(1 / 2 : ℝ))) := le_mul_of_one_le_right (by positivity) hsr_ge
        _ = (2 * max M_loc 1 * Real.sqrt δ_out) * r ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hr.le _)
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) :=
            le_mul_of_one_le_right (mul_nonneg hC_pos.le (Real.rpow_nonneg hr.le _)) h1r
    · push Not at hr_le
      have hε_1 : ε < ε₁ := lt_of_lt_of_le hεlt (le_trans hε_le1 (half_le_self hε₁.le))
      have hε_2 : ε < ε₂ := lt_of_lt_of_le hεlt (le_trans hε_le2 (half_le_self hε₂.le))
      obtain ⟨hnc_m, hnc_p, hy_p_ok⟩ := hε₁_prop ε hε0 hε_1
      have hy_m_ok : Even d ∨ c_ν - ε ≤ 0 := hy_ok.imp id (fun h => by linarith)
      have hpow_p : |c_ν + ε| ^ d < σ_re - δ_out :=
        hε₂_pow (c_ν + ε) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]; exact hε_2)
      have hpow_m : |c_ν - ε| ^ d < σ_re - δ_out :=
        hε₂_pow (c_ν - ε) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hε_2)
      have hstrip_bd : ∀ (y : ℝ), (Even d ∨ y ≤ 0) → IsNonCritHeight d y → |y| ^ d < σ_re - δ_out →
          |y - c_ν| ≤ ε_out →
          ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))⁻¹‖ ≤
            (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := fun y hy_y hnc_y hpow_y hy_dist => by
        have hP := horizSheet_phasePoly_xy hd (x := σ_re + r) hy_y (by linarith)
          (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)
        have hmem_K : ((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ K_st_r := ⟨by simp; linarith, by simpa using hy_dist⟩
        have hP'_ge : c_st ≤ ‖phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ :=
          hc_st_bd _ (hP.symm ▸ hmem_K)
        have hw_le : ‖((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖σ‖ + ε_out + r := by
          have hrew : ((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I =
              σ + (r : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I := by
            rw [← complex_re_add_im σ]; dsimp [σ_re, c_ν]; push_cast; ring
          rw [hrew]
          calc ‖σ + (r : ℂ) + ((y - c_ν : ℝ) : ℂ) * Complex.I‖
              ≤ ‖σ + (r : ℂ)‖ + ‖((y - c_ν : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ ≤ ‖σ‖ + ‖(r : ℂ)‖ + |y - c_ν| := by
                have := norm_add_le σ (r : ℂ)
                rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; linarith
            _ ≤ ‖σ‖ + ε_out + r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
        have hY_le : ‖horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            2 * (1 + ‖σ‖ + ε_out) * (1 + r) := by
          have := phasePoly_root_norm_le_linear hd hP; nlinarith [norm_nonneg σ]
        rw [norm_mul, norm_pow, norm_inv]
        calc ‖horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ L *
              ‖phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖⁻¹
            ≤ ((2 * (1 + ‖σ‖ + ε_out)) ^ L * (1 + r) ^ L) * c_st⁻¹ :=
              mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hY_le L).trans_eq (mul_pow _ _ L))
                (inv_anti₀ hc_st hP'_ge) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := by ring
      have hb_m := hstrip_bd (c_ν - ε) hy_m_ok hnc_m hpow_m (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε0]; exact hεlt.le)
      have hb_p := hstrip_bd (c_ν + ε) hy_p_ok hnc_p hpow_p (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact hεlt.le)
      have h1_le_rsqrt : (1 : ℝ) ≤ r ^ (-(1 / 2 : ℝ)) * (1 + r) := by
        have hsr : Real.sqrt r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
        rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hr)]
        exact hsr
      have hC_ge : 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st ≤ C_cut :=
        le_trans (by dsimp [C_st]; linarith) (le_max_right _ _)
      refine (add_le_add hb_m hb_p).trans ?_
      calc (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L +
            (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L
          = 2 * (2 * (1 + ‖σ‖ + ε_out)) ^ L / c_st * (1 + r) ^ L := by ring
        _ ≤ C_cut * (1 + r) ^ L := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ ≤ C_cut * (1 + r) ^ L * (r ^ (-(1 / 2 : ℝ)) * (1 + r)) := le_mul_of_one_le_right (by positivity) h1_le_rsqrt
        _ = C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 1) := by rw [pow_succ]; ring
        _ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
              (mul_nonneg hC_pos.le (Real.rpow_nonneg hr.le _))

/-! ### Public Saddle Borel Kernel Package (`exists_saddle_kernel`) -/

/-- **Complete Saddle Borel Kernel Package (`exists_saddle_kernel`):**
For EVERY `d ≥ 3` and EVERY right-half-plane saddle `ν ∈ Fin (d - 1)` (`Re σ_ν > 0`, and `Even d ∨ Im σ_ν ≤ 0`),
constructs universal `ρ_ν > 0`, `α_ν ∈ (0, π/4]`, `lead_ν : ℂ` (with `lead_0 ≠ 0` when `ν.val = 0`),
and for EVERY `L : ℕ`, a Borel kernel `b_{ν, L}` holomorphic and polynomially bounded on
`ball 0 ρ_ν ∪ openCone α_ν`, matching the exact horizontal-cut jump of `horizSheet d` along
`σ_ν + [0, ∞)` (and identically `0` if `ν` is an inactive cut)! -/
theorem exists_saddle_kernel {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) :
    ∃ (ρ α : ℝ) (lead : ℂ) (b : ℕ → ℂ → ℂ),
      0 < ρ ∧ 0 < α ∧ α ≤ Real.pi / 4 ∧
      (ν.val = 0 → lead ≠ 0) ∧
      (∀ L : ℕ, b L 0 = (saddlePoint d 1 ν.val) ^ L * lead) ∧
      (∀ L : ℕ, DifferentiableOn ℂ (b L) (Metric.ball 0 ρ ∪ openCone α)) ∧
      (∀ L : ℕ, ∃ M_b : ℝ, 0 < M_b ∧
        ∀ t ∈ Metric.ball (0 : ℂ) ρ ∪ openCone α, ‖b L t‖ ≤ M_b * (1 + ‖t‖) ^ (L + 2)) ∧
      (∀ L : ℕ, ∃ (δ_cut ε_cut C_cut : ℝ),
        0 < δ_cut ∧ δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d ∧
        0 < ε_cut ∧ 0 < C_cut ∧
        -- For `|y - Im σ_ν| < ε_cut` (`y ≠ Im σ_ν`), `y` is non-critical and satisfies `hy_ok`:
        (∀ ε : ℝ, 0 < ε → ε < ε_cut →
          IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
          IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
          (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
          |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
          |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut) ∧
        -- Left-side cancellation on `x ∈ [|c_ν|^d, Re σ_ν - δ_cut]` (uniform continuity across the cut!):
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          Tendsto (fun ε : ℝ =>
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
          ∀ ε : ℝ, 0 < ε → ε < ε_cut →
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
            ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
              C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) ∧
        -- Right-side jump on `r > 0` (`x = Re σ_ν + r`):
        (∀ r : ℝ, 0 < r →
          Tendsto (fun ε : ℝ =>
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
            (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
              (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
            (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
        (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
          ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
            C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2))) := by
  obtain ⟨α_d, hα_d, hα_d4, hcone_avoid, _⟩ := exists_saddleSepAngle hd
  obtain ⟨y_star, hy_star_P, hy_star_tend⟩ := horizSheet_tendsto_root_at_crit hd hre hy_ok
  obtain ⟨ε₁, hε₁, hε₁_prop⟩ := exists_height_sep hd hy_ok
  by_cases hact : y_star = saddlePoint d 1 ν.val
  · subst hact
    exact exists_saddle_kernel_active hd hre hy_ok hα_d hα_d4 hε₁ hcone_avoid hε₁_prop hy_star_tend
  · exact exists_saddle_kernel_inactive hd hre hy_ok hα_d hα_d4 hε₁ hε₁_prop hy_star_P hy_star_tend hact

end ChowlaChowla
