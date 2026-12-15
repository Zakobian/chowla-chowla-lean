/-
  ChowlaAnalyticUniqueness.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Discharge of Stage-2 Obligation A (`AnalyticRateExpansionUniqueness`,
  paper Section 3.5): Generic Tilt Angle, Finite-Step Lexicographic Minimization,
  Exact Multi-Scale Tail Domination, and `analyticRateExpansionUniqueness_proved`.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaAmplitudeField

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Topology
open MeasureTheory

noncomputable section

namespace ChowlaChowla

/-!
## Section 5: Generic Tilt Angle, Multi-Scale Lexicographic Tail Domination, & Main Theorem
-/

/-- Existence of a generic tilt angle `θ ∈ (-θ₀, θ₀)` separating all distinct rates in countable
families `U a` simultaneously across all degrees `a : Fin s` (paper Section 3.5). -/
theorem exists_generic_angle {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    (val : ∀ a : Fin s, Γ a →+ ℂ) (hval_inj : ∀ a, Function.Injective (val a))
    (k_deg : Fin s → ℕ) (hk_pos : ∀ a, 0 < k_deg a)
    (U : ∀ a : Fin s, Set (Γ a)) (hU_cnt : ∀ a, (U a).Countable)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : ∀ a, (k_deg a : ℝ) * θ₀ ≤ Real.pi / 2) :
    ∃ θ : ℝ, |θ| < θ₀ ∧ ∀ (a : Fin s), ∀ μ₁ ∈ U a, ∀ μ₂ ∈ U a, μ₁ ≠ μ₂ →
      (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ₁).re ≠
        (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ₂).re := by
  let S_pair : ∀ (a : Fin s), Γ a → Γ a → Set ℝ := fun a μ₁ μ₂ =>
    {θ ∈ Set.Ioo (-θ₀) θ₀ |
      (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ₁).re =
        (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ₂).re}
  have hsub : ∀ (a : Fin s) (μ₁ μ₂ : Γ a), μ₁ ≠ μ₂ → (S_pair a μ₁ μ₂).Subsingleton := fun a μ₁ μ₂ hne θ₁ h₁ θ₂ h₂ => by
    have hk_p : (0 : ℝ) < (k_deg a : ℝ) := by exact_mod_cast hk_pos a
    let z : ℂ := val a μ₁ - val a μ₂
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr fun h => hne (hval_inj a h)
    have hre_eq : ∀ θ : ℝ,
        (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * z).re =
          Real.cos ((k_deg a : ℝ) * θ) * z.re + Real.sin ((k_deg a : ℝ) * θ) * z.im := fun θ => by
      have hrew : -((k_deg a : ℝ) * θ : ℂ) * Complex.I = (((-(k_deg a : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im]
      simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
      rw [show -(k_deg a : ℝ) * θ = -((k_deg a : ℝ) * θ) by ring, Real.cos_neg, Real.sin_neg]; ring
    have heq1 : Real.cos ((k_deg a : ℝ) * θ₁) * z.re + Real.sin ((k_deg a : ℝ) * θ₁) * z.im = 0 := by
      have hsub0 : (Complex.exp (-((k_deg a : ℝ) * θ₁ : ℂ) * Complex.I) * z).re = 0 := by
        dsimp only [z]; rw [mul_sub, Complex.sub_re, h₁.2, sub_self]
      rwa [hre_eq] at hsub0
    have heq2 : Real.cos ((k_deg a : ℝ) * θ₂) * z.re + Real.sin ((k_deg a : ℝ) * θ₂) * z.im = 0 := by
      have hsub0 : (Complex.exp (-((k_deg a : ℝ) * θ₂ : ℂ) * Complex.I) * z).re = 0 := by
        dsimp only [z]; rw [mul_sub, Complex.sub_re, h₂.2, sub_self]
      rwa [hre_eq] at hsub0
    have hmem1 : (k_deg a : ℝ) * θ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [h₁.1.1, hθ₀_le a], by nlinarith [h₁.1.2, hθ₀_le a]⟩
    have hmem2 : (k_deg a : ℝ) * θ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [h₂.1.1, hθ₀_le a], by nlinarith [h₂.1.2, hθ₀_le a]⟩
    have hcos1 : 0 < Real.cos ((k_deg a : ℝ) * θ₁) := Real.cos_pos_of_mem_Ioo hmem1
    have hcos2 : 0 < Real.cos ((k_deg a : ℝ) * θ₂) := Real.cos_pos_of_mem_Ioo hmem2
    by_cases hzim : z.im = 0
    · rw [hzim, mul_zero, add_zero] at heq1
      exact absurd (Complex.ext ((mul_eq_zero.mp heq1).resolve_left hcos1.ne') hzim) hz_ne
    · have htan1 : Real.tan ((k_deg a : ℝ) * θ₁) = -z.re / z.im := by
        rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos1.ne' hzim]; linarith
      have htan2 : Real.tan ((k_deg a : ℝ) * θ₂) = -z.re / z.im := by
        rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos2.ne' hzim]; linarith
      exact mul_left_cancel₀ hk_p.ne' (Real.strictMonoOn_tan.injOn hmem1 hmem2 (htan1.trans htan2.symm))
  let S_bad : Set ℝ := ⋃ a : Fin s, ⋃ p ∈ (U a ×ˢ U a) ∩ {p : Γ a × Γ a | p.1 ≠ p.2}, S_pair a p.1 p.2
  have hbad_cnt : S_bad.Countable :=
    Set.countable_iUnion fun a =>
      (((hU_cnt a).prod (hU_cnt a)).mono Set.inter_subset_left).biUnion fun p hp => (hsub a p.1 p.2 hp.2).countable
  have hvol_ioo : volume (Set.Ioo (-θ₀) θ₀) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hne : (Set.Ioo (-θ₀) θ₀ \ S_bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hvol_ioo (measure_mono_null hemp (hbad_cnt.measure_zero volume))
  rcases hne with ⟨θ, hθ_ioo, hθ_nbad⟩
  refine ⟨θ, abs_lt.mpr hθ_ioo, fun a μ₁ hμ₁ μ₂ hμ₂ hne_μ heq => hθ_nbad ?_⟩
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_biUnion (⟨⟨hμ₁, hμ₂⟩, hne_μ⟩ : (μ₁, μ₂) ∈ (U a ×ˢ U a) ∩ {p | p.1 ≠ p.2})
    ⟨hθ_ioo, heq⟩⟩

/-- Finite-step lexicographic minimum & strict gaps on a nonempty subset of a product of
finite-below rate sets (paper Section 3.5). -/
private lemma exists_lex_min_and_gaps {s : ℕ} {Γ : Fin s → Type*}
    (a_ord : Fin s ≃ Fin s) (U : ∀ a : Fin s, Set (Γ a))
    (proj : ∀ a : Fin s, Γ a → ℝ)
    (hfin : ∀ a B, Set.Finite {μ : Γ a | μ ∈ U a ∧ proj a μ ≤ B})
    (hinj : ∀ a, ∀ μ₁ ∈ U a, ∀ μ₂ ∈ U a, proj a μ₁ = proj a μ₂ → μ₁ = μ₂)
    {S : Set (∀ a : Fin s, Γ a)} (hS_ne : S.Nonempty) (hS_sub : ∀ γ ∈ S, ∀ a, γ a ∈ U a) :
    ∃ (γ₀ : ∀ a : Fin s, Γ a) (δ_gap : Fin s → ℝ),
      γ₀ ∈ S ∧ (∀ l : Fin s, 0 < δ_gap l) ∧
      ∀ γ ∈ S, γ ≠ γ₀ → ∃ l₀ : Fin s,
        (∀ l : Fin s, l < l₀ → γ (a_ord l) = γ₀ (a_ord l)) ∧
        proj (a_ord l₀) (γ₀ (a_ord l₀)) + δ_gap l₀ ≤ proj (a_ord l₀) (γ (a_ord l₀)) := by
  have hrec' : ∀ n : ℕ, n ≤ s →
      ∃ (μ_n : ∀ l : Fin s, l.val < n → Γ (a_ord l)),
        {γ ∈ S | ∀ (l : Fin s) (hl : l.val < n), γ (a_ord l) = μ_n l hl}.Nonempty ∧
        (∀ γ ∈ S, ∀ (l : Fin s) (hl : l.val < n),
          (∀ (r : Fin s) (hr : r.val < l.val), γ (a_ord r) = μ_n r (lt_trans hr hl)) →
            proj (a_ord l) (μ_n l hl) ≤ proj (a_ord l) (γ (a_ord l))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ hl => absurd hl (Nat.not_lt_zero _), ?_, fun _ _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
      rcases hS_ne with ⟨γ, hγ⟩; exact ⟨γ, hγ, fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn_le
      obtain ⟨μ_n, hSn_ne, hSn_min⟩ := ih (Nat.le_of_succ_le hn_le)
      let l_cur : Fin s := ⟨n, hn_le⟩
      let S_n : Set (∀ a : Fin s, Γ a) := {γ ∈ S | ∀ (l : Fin s) (hl : l.val < n), γ (a_ord l) = μ_n l hl}
      rcases hSn_ne with ⟨γ_w, hγw⟩
      let B_w : ℝ := proj (a_ord l_cur) (γ_w (a_ord l_cur))
      let T_set : Set (Γ (a_ord l_cur)) :=
        {μ | ∃ γ ∈ S_n, γ (a_ord l_cur) = μ ∧ proj (a_ord l_cur) μ ≤ B_w}
      have hT_fin : T_set.Finite :=
        (hfin (a_ord l_cur) B_w).subset fun μ hμ => by
          rcases hμ with ⟨γ, hγ, rfl, hle⟩; exact ⟨hS_sub γ hγ.1 (a_ord l_cur), hle⟩
      have hT_ne : hT_fin.toFinset.Nonempty :=
        ⟨γ_w (a_ord l_cur), hT_fin.mem_toFinset.mpr ⟨γ_w, hγw, rfl, le_rfl⟩⟩
      obtain ⟨μ_cur, hμ_mem, hμ_min⟩ := Finset.exists_min_image hT_fin.toFinset (proj (a_ord l_cur)) hT_ne
      rcases hT_fin.mem_toFinset.mp hμ_mem with ⟨γ_cur, hγ_cur, hγ_cur_eq, _⟩
      let μ_next : ∀ l : Fin s, l.val < n + 1 → Γ (a_ord l) := fun l hl =>
        if hlt : l.val < n then μ_n l hlt
        else (show l = l_cur by ext; exact Nat.eq_of_lt_succ_of_not_lt hl hlt) ▸ μ_cur
      refine ⟨μ_next, ⟨γ_cur, hγ_cur.1, fun l hl => ?_⟩, fun γ hγ l hl hprev => ?_⟩
      · by_cases hlt : l.val < n
        · simp only [μ_next, hlt, ↓reduceDIte]; exact hγ_cur.2 l hlt
        · have hl_eq : l = l_cur := by ext; exact Nat.eq_of_lt_succ_of_not_lt hl hlt
          subst hl_eq; simp only [μ_next, hlt, ↓reduceDIte]; exact hγ_cur_eq
      · by_cases hlt : l.val < n
        · simp only [μ_next, hlt, ↓reduceDIte]
          refine hSn_min γ hγ l hlt fun r hr => ?_
          have hp := hprev r hr; simp only [μ_next, lt_trans hr hlt, ↓reduceDIte] at hp; exact hp
        · have hl_eq : l = l_cur := by ext; exact Nat.eq_of_lt_succ_of_not_lt hl hlt
          subst hl_eq; simp only [μ_next, hlt, ↓reduceDIte]
          have hγ_in_Sn : γ ∈ S_n := ⟨hγ, fun r hr => by
            have hp := hprev r hr; simp only [μ_next, hr, ↓reduceDIte] at hp; exact hp⟩
          by_cases hleB : proj (a_ord l_cur) (γ (a_ord l_cur)) ≤ B_w
          · exact hμ_min (γ (a_ord l_cur)) (hT_fin.mem_toFinset.mpr ⟨γ, hγ_in_Sn, rfl, hleB⟩)
          · exact le_trans (hμ_min (γ_w (a_ord l_cur)) (hT_fin.mem_toFinset.mpr ⟨γ_w, hγw, rfl, le_rfl⟩))
              (le_of_not_ge hleB)
  obtain ⟨μ_s, ⟨γ₀, hγ₀_mem, hγ₀_eq⟩, hμ_min⟩ := hrec' s le_rfl
  let G_set : ∀ l : Fin s, Set (Γ (a_ord l)) := fun l =>
    {μ ∈ U (a_ord l) | proj (a_ord l) (γ₀ (a_ord l)) < proj (a_ord l) μ ∧
      proj (a_ord l) μ ≤ proj (a_ord l) (γ₀ (a_ord l)) + 1}
  have hG_fin : ∀ l : Fin s, (G_set l).Finite := fun l =>
    (hfin (a_ord l) (proj (a_ord l) (γ₀ (a_ord l)) + 1)).subset fun μ hμ => ⟨hμ.1, hμ.2.2⟩
  let δ_gap : Fin s → ℝ := fun l =>
    if hne : (hG_fin l).toFinset.Nonempty then
      (hG_fin l).toFinset.inf' hne fun μ => proj (a_ord l) μ - proj (a_ord l) (γ₀ (a_ord l))
    else 1
  have hδ_pos : ∀ l : Fin s, 0 < δ_gap l := fun l => by
    dsimp [δ_gap]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro μ hμ; have := ((hG_fin l).mem_toFinset.mp hμ).2.1; linarith
    · exact zero_lt_one
  refine ⟨γ₀, δ_gap, hγ₀_mem, hδ_pos, fun γ hγ hne => ?_⟩
  have hex_diff : ∃ l_nat : ℕ, ∃ hl : l_nat < s, γ (a_ord ⟨l_nat, hl⟩) ≠ γ₀ (a_ord ⟨l_nat, hl⟩) := by
    by_contra hall; apply hne; ext a; let l : Fin s := a_ord.symm a
    have hnot : ¬ γ (a_ord l) ≠ γ₀ (a_ord l) := fun h => hall ⟨l.val, l.isLt, h⟩
    have heq : γ (a_ord l) = γ₀ (a_ord l) := of_not_not hnot
    dsimp only [l] at heq
    rwa [a_ord.apply_symm_apply a] at heq
  let n₀ : ℕ := Nat.find hex_diff
  obtain ⟨hn₀_lt, hn₀_ne⟩ := Nat.find_spec hex_diff
  let l₀ : Fin s := ⟨n₀, hn₀_lt⟩
  have hprev : ∀ l : Fin s, l < l₀ → γ (a_ord l) = γ₀ (a_ord l) := fun l hl => by
    by_contra hdiff; exact Nat.find_min hex_diff hl ⟨l.isLt, hdiff⟩
  have hle_p : proj (a_ord l₀) (γ₀ (a_ord l₀)) ≤ proj (a_ord l₀) (γ (a_ord l₀)) := by
    rw [hγ₀_eq l₀ l₀.isLt]
    exact hμ_min γ hγ l₀ l₀.isLt fun r hr => by rw [← hγ₀_eq r (lt_trans hr l₀.isLt)]; exact hprev r hr
  have hlt_p : proj (a_ord l₀) (γ₀ (a_ord l₀)) < proj (a_ord l₀) (γ (a_ord l₀)) :=
    lt_of_le_of_ne hle_p fun heq =>
      hn₀_ne (hinj (a_ord l₀) _ (hS_sub γ hγ _) _ (hS_sub γ₀ hγ₀_mem _) heq.symm)
  refine ⟨l₀, hprev, ?_⟩
  by_cases hbig : proj (a_ord l₀) (γ₀ (a_ord l₀)) + 1 < proj (a_ord l₀) (γ (a_ord l₀))
  · have hδ_le1 : δ_gap l₀ ≤ 1 := by
      dsimp [δ_gap]; split_ifs with hne_g
      · rcases hne_g with ⟨μ_g, hμ_g⟩
        have hmem := (hG_fin l₀).mem_toFinset.mp hμ_g
        have hinf := Finset.inf'_le (fun μ => proj (a_ord l₀) μ - proj (a_ord l₀) (γ₀ (a_ord l₀))) hμ_g
        linarith [hmem.2.2]
      · exact le_rfl
    linarith
  · have hmem : γ (a_ord l₀) ∈ (hG_fin l₀).toFinset :=
      (hG_fin l₀).mem_toFinset.mpr ⟨hS_sub γ hγ _, hlt_p, le_of_not_gt hbig⟩
    have hne_g : (hG_fin l₀).toFinset.Nonempty := ⟨_, hmem⟩
    have hinf : δ_gap l₀ ≤ proj (a_ord l₀) (γ (a_ord l₀)) - proj (a_ord l₀) (γ₀ (a_ord l₀)) := by
      dsimp [δ_gap]; rw [dite_eq_left hne_g]
      exact Finset.inf'_le (fun μ => proj (a_ord l₀) μ - proj (a_ord l₀) (γ₀ (a_ord l₀))) hmem
    linarith

private def rateSumSet {Γ : Type*} [AddCommMonoid Γ] (M : Set Γ) : ℕ → Set Γ
  | 0 => {0}
  | n + 1 => {γ | ∃ μ₁ ∈ rateSumSet M n, ∃ μ₂ ∈ insert (0 : Γ) M, γ = μ₁ + μ₂}

private lemma rateSumSet_props {Γ : Type*} [AddCommGroup Γ] (val : Γ →+ ℂ) (M : Set Γ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hM_cone : ∀ μ ∈ M, c₀ * ‖val μ‖ ≤ (val μ).re)
    (hM_fin : ∀ B : ℝ, Set.Finite {μ ∈ M | (val μ).re ≤ B}) (n : ℕ) :
    (∀ μ ∈ rateSumSet M n, c₀ * ‖val μ‖ ≤ (val μ).re) ∧
    (∀ B : ℝ, Set.Finite {μ ∈ rateSumSet M n | (val μ).re ≤ B}) ∧
    (rateSumSet M n).Countable := by
  have h0M_cone : ∀ μ ∈ insert (0 : Γ) M, c₀ * ‖val μ‖ ≤ (val μ).re := by
    intro μ hμ
    rcases hμ with rfl | hμ
    · simp
    · exact hM_cone μ hμ
  have h0M_fin : ∀ B : ℝ, Set.Finite {μ ∈ insert (0 : Γ) M | (val μ).re ≤ B} := fun B =>
    ((hM_fin B).insert 0).subset fun μ hμ => by
      rcases hμ.1 with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ⟨hm, hμ.2⟩
  have h0M_cnt : (insert (0 : Γ) M).Countable := by
    have hM_sub : M ⊆ ⋃ N : ℕ, {μ ∈ M | (val μ).re ≤ (N : ℝ)} := fun μ hμ =>
      Set.mem_iUnion.mpr ⟨Nat.ceil (val μ).re, hμ, Nat.le_ceil _⟩
    have hM_cnt : M.Countable := (Set.countable_iUnion fun N : ℕ => (hM_fin N).countable).mono hM_sub
    exact hM_cnt.insert 0
  induction n with
  | zero =>
    refine ⟨fun μ hμ => by rcases hμ with rfl; simp,
      fun B => (Set.finite_singleton 0).subset fun μ hμ => hμ.1, Set.countable_singleton 0⟩
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro γ ⟨μ₁, h1, μ₂, h2, rfl⟩
      rw [map_add, Complex.add_re]
      nlinarith [ih.1 μ₁ h1, h0M_cone μ₂ h2, mul_le_mul_of_nonneg_left (norm_add_le (val μ₁) (val μ₂)) hc₀.le]
    · intro B
      have hsub : {γ ∈ rateSumSet M (n + 1) | (val γ).re ≤ B} ⊆
          (fun p : Γ × Γ => p.1 + p.2) ''
            ({μ ∈ rateSumSet M n | (val μ).re ≤ B} ×ˢ {μ ∈ insert (0 : Γ) M | (val μ).re ≤ B}) := by
        rintro γ ⟨⟨μ₁, h1, μ₂, h2, rfl⟩, hle⟩
        have h1_nn : 0 ≤ (val μ₁).re := le_trans (mul_nonneg hc₀.le (norm_nonneg _)) (ih.1 μ₁ h1)
        have h2_nn : 0 ≤ (val μ₂).re := le_trans (mul_nonneg hc₀.le (norm_nonneg _)) (h0M_cone μ₂ h2)
        rw [map_add, Complex.add_re] at hle
        exact ⟨(μ₁, μ₂), ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, rfl⟩
      exact (((ih.2.1 B).prod (h0M_fin B)).image _).subset hsub
    · have hsub : rateSumSet M (n + 1) ⊆
          (fun p : Γ × Γ => p.1 + p.2) '' (rateSumSet M n ×ˢ insert (0 : Γ) M) :=
        fun γ ⟨μ₁, h1, μ₂, h2, heq⟩ => ⟨(μ₁, μ₂), ⟨h1, h2⟩, heq.symm⟩
      exact ((ih.2.2.prod h0M_cnt).image (fun p : Γ × Γ => p.1 + p.2)).mono hsub

private lemma sum_mem_rateSumSet {Γ : Type*} [AddCommMonoid Γ] {M : Set Γ} {ι : Type*}
    (T : Finset ι) (τ : ι → Γ) (hτ : ∀ i ∈ T, τ i ∈ insert (0 : Γ) M) {D : ℕ} (hcard : T.card ≤ D) :
    ∑ i ∈ T, τ i ∈ rateSumSet M D := by
  have hzero_mem : ∀ k : ℕ, (0 : Γ) ∈ rateSumSet M k := fun k => by
    induction k with
    | zero => exact rfl
    | succ k ih => exact ⟨0, ih, 0, Or.inl rfl, (add_zero 0).symm⟩
  have hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → rateSumSet M k₁ ⊆ rateSumSet M k₂ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact Set.Subset.trans ih fun γ hγ => ⟨γ, hγ, 0, Or.inl rfl, (add_zero γ).symm⟩
  have hT_mem : ∑ i ∈ T, τ i ∈ rateSumSet M T.card := by
    clear hcard
    induction T using Finset.induction with
    | empty => simpa using hzero_mem 0
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      exact ⟨∑ i ∈ T, τ i, ih (fun i hi => hτ i (Finset.mem_insert_of_mem hi)),
        τ a, hτ a (Finset.mem_insert_self a T), add_comm _ _⟩
  exact hmono hcard hT_mem

/-- Finite product of absolutely summable `tsum`s equals the `tsum` over the finite product type. -/
private lemma finset_prod_tsum_of_summable_norm {ι : Type*} (S : Finset ι)
    {α : ι → Type*} (f : ∀ i : ι, α i → ℂ)
    (hsum : ∀ i ∈ S, Summable fun x : α i => ‖f i x‖) :
    Summable (fun τ : (∀ i : S, α i.1) => ‖∏ i : S, f i.1 (τ i)‖) ∧
      ∏ i ∈ S, (∑' x : α i, f i x) = ∑' τ : (∀ i : S, α i.1), ∏ i : S, f i.1 (τ i) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨summable_of_ne_finset_zero (s := {fun i : (∅ : Finset ι) => False.elim (Finset.notMem_empty i.1 i.2)})
      fun τ hτ => False.elim (hτ (Finset.mem_singleton.mpr
        (funext fun i => False.elim (Finset.notMem_empty i.1 i.2)))), ?_⟩
    simp [tsum_fintype]
  | insert a S ha ih =>
    obtain ⟨hS_norm, hS_eq⟩ := ih fun i hi => hsum i (Finset.mem_insert_of_mem hi)
    have ha_norm := hsum a (Finset.mem_insert_self a S)
    let e : (∀ i : (insert a S : Finset ι), α i.1) ≃ α a × (∀ i : S, α i.1) :=
      { toFun := fun τ => (τ ⟨a, Finset.mem_insert_self a S⟩, fun i => τ ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if hi : i.1 = a then cast (congrArg α hi.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
        left_inv := fun τ => by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp only [↓reduceDIte, cast_eq]
          · simp only [hia, ↓reduceDIte]
        right_inv := fun ⟨xa, xS⟩ => by
          apply Prod.ext
          · simp only [↓reduceDIte, cast_eq]
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp only [hne, ↓reduceDIte] }
    have hprod_eq : ∀ τ : (∀ i : (insert a S : Finset ι), α i.1),
        ∏ i : (insert a S : Finset ι), f i.1 (τ i) = f a (e τ).1 * ∏ i : S, f i.1 ((e τ).2 i) := fun τ => by
      have h1 : ∏ i : (insert a S : Finset ι), f i.1 (τ i) = ∏ i ∈ (insert a S).attach, f i.1 (τ i) := rfl
      let a_mem : ↥(insert a S) := ⟨a, Finset.mem_insert_self a S⟩
      rw [h1, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_attach (insert a S) a_mem)]
      congr 1
      refine Finset.prod_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr (Subtype.ext h : x = a_mem)))⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → ι) h))
        (fun y _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_attach _ _,
            Finset.notMem_singleton.mpr fun h => ha (by have hval : y.1 = a := congrArg Subtype.val h; exact hval ▸ y.2)⟩,
          Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hprod_norm_eq : (fun τ : (∀ i : (insert a S : Finset ι), α i.1) => ‖∏ i : (insert a S : Finset ι), f i.1 (τ i)‖) =
        (fun p : α a × (∀ i : S, α i.1) => ‖f a p.1‖ * ‖∏ i : S, f i.1 (p.2 i)‖) ∘ e := by
      ext τ; simp only [Function.comp_apply, hprod_eq τ, norm_mul]
    have hnorm_pair : Summable (fun p : α a × (∀ i : S, α i.1) => ‖f a p.1‖ * ‖∏ i : S, f i.1 (p.2 i)‖) :=
      ha_norm.mul_of_nonneg hS_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ⟨by rw [hprod_norm_eq]; exact (e.summable_iff).mpr hnorm_pair, ?_⟩
    rw [Finset.prod_insert ha, hS_eq, tsum_mul_tsum_of_summable_norm ha_norm hS_norm]
    rw [← e.tsum_eq (fun p : α a × (∀ i : S, α i.1) => f a p.1 * ∏ i : S, f i.1 (p.2 i))]
    exact tsum_congr fun τ => (hprod_eq τ).symm

/-- Exact finite-product coefficient formula in `HahnSeries (Π a, Γ a) L` for coordinate lifts. -/
private lemma finset_prod_liftCoordSeries_coeff {s : ℕ} {Γ : Fin s → Type*}
    [∀ a, AddCommGroup (Γ a)] [∀ a, LinearOrder (Γ a)] [∀ a, IsOrderedAddMonoid (Γ a)]
    {L : Type*} [CommRing L] {ι : Type*} (S : Finset ι)
    (coord : ι → Fin s) (H : ∀ i : ι, HahnSeries (Γ (coord i)) L)
    (val : ∀ a : Fin s, Γ a →+ ℂ)
    (hH_nn : ∀ i ∈ S, ∀ μ ∈ (H i).support, 0 ≤ (val (coord i) μ).re)
    (hH_fin : ∀ i ∈ S, ∀ B : ℝ, Set.Finite {μ ∈ (H i).support | (val (coord i) μ).re ≤ B})
    (γ : ∀ a : Fin s, Γ a) :
    let Fset : Set (∀ i : S, Γ (coord i.1)) :=
      {τ | (∀ i : S, τ i ∈ (H i.1).support) ∧
        ∀ a : Fin s, (∑ i : S, if h : coord i.1 = a then h ▸ τ i else 0) = γ a}
    Fset.Finite ∧
      ∀ hF : Fset.Finite,
        (∏ i ∈ S, liftCoordSeries (Γ := Γ) (coord i) (H i)).coeff γ =
          ∑ τ ∈ hF.toFinset, ∏ i : S, (H i.1).coeff (τ i) := by
  have hfin_aux : ∀ (T : Finset ι) (γ' : ∀ a : Fin s, Γ a),
      (∀ i ∈ T, ∀ μ ∈ (H i).support, 0 ≤ (val (coord i) μ).re) →
      (∀ i ∈ T, ∀ B : ℝ, Set.Finite {μ ∈ (H i).support | (val (coord i) μ).re ≤ B}) →
      {τ : (∀ i : T, Γ (coord i.1)) | (∀ i : T, τ i ∈ (H i.1).support) ∧
        ∀ a : Fin s, (∑ i : T, if h : coord i.1 = a then h ▸ τ i else 0) = γ' a}.Finite := fun T γ' hnn hf => by
    have hbox : {τ : (∀ i : T, Γ (coord i.1)) | (∀ i : T, τ i ∈ (H i.1).support) ∧
        ∀ a : Fin s, (∑ i : T, if h : coord i.1 = a then h ▸ τ i else 0) = γ' a} ⊆
        Set.pi Set.univ fun i : T => {μ ∈ (H i.1).support | (val (coord i.1) μ).re ≤ (val (coord i.1) (γ' (coord i.1))).re} := by
      intro τ ⟨hsup, hsum⟩ i _
      refine ⟨hsup i, ?_⟩
      have hEq := congrArg (fun x => (val (coord i.1) x).re) (hsum (coord i.1))
      rw [map_sum, Complex.re_sum] at hEq
      have hterm_nn : ∀ j : T, 0 ≤ (val (coord i.1) (if h : coord j.1 = coord i.1 then h ▸ τ j else 0)).re := fun j => by
        by_cases h : coord j.1 = coord i.1
        · simp only [h, ↓reduceDIte]
          have hgen : ∀ (b : Fin s) (hb : coord j.1 = b), 0 ≤ (val b (hb ▸ τ j)).re := by
            rintro _ rfl; exact hnn j.1 j.2 (τ j) (hsup j)
          exact hgen (coord i.1) h
        · simp [h]
      have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm_nn j) (Finset.mem_univ i)
      simp only [↓reduceDIte] at hle; linarith
    exact (Set.Finite.pi fun i : T => hf i.1 i.2 _).subset hbox
  refine ⟨hfin_aux S γ hH_nn hH_fin, fun hF => ?_⟩
  revert γ hF
  induction S using Finset.induction with
  | empty =>
    intro γ hF
    rw [Finset.prod_empty, HahnSeries.coeff_one]
    by_cases hγ : γ = 0
    · subst hγ; simp only [↓reduceIte]
      have hsing : hF.toFinset = {fun i => False.elim (Finset.notMem_empty i.1 i.2)} := by
        ext τ; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => False.elim (Finset.notMem_empty i.1 i.2),
          fun h => by subst h; exact ⟨fun i => False.elim (Finset.notMem_empty i.1 i.2), fun a => by simp⟩⟩
      rw [hsing, Finset.sum_singleton]; simp
    · simp only [hγ, ↓reduceIte]
      have hemp : hF.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ; exact hγ (funext fun a => by simpa using ((hF.mem_toFinset.mp hτ).2 a).symm)
      rw [hemp, Finset.sum_empty]
  | insert a S ha ih =>
    intro γ hF
    have hS_nn : ∀ i ∈ S, ∀ μ ∈ (H i).support, 0 ≤ (val (coord i) μ).re :=
      fun i hi => hH_nn i (Finset.mem_insert_of_mem hi)
    have hS_fin : ∀ i ∈ S, ∀ B : ℝ, Set.Finite {μ ∈ (H i).support | (val (coord i) μ).re ≤ B} :=
      fun i hi => hH_fin i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, HahnSeries.coeff_mul]
    let a_mem : ↥(insert a S) := ⟨a, Finset.mem_insert_self a S⟩
    let vals_a : Finset (Γ (coord a)) := hF.toFinset.image fun τ => τ a_mem
    have hpart_all : ∑ τ ∈ hF.toFinset, ∏ i : (insert a S : Finset ι), (H i.1).coeff (τ i) =
        ∑ μ ∈ vals_a, ∑ τ ∈ hF.toFinset.filter (fun τ => τ a_mem = μ),
          ∏ i : (insert a S : Finset ι), (H i.1).coeff (τ i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ => τ a_mem)
        (fun τ hτ => Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)]
    have hμ_sum : ∀ μ ∈ vals_a,
        ∑ τ ∈ hF.toFinset.filter (fun τ => τ a_mem = μ),
          ∏ i : (insert a S : Finset ι), (H i.1).coeff (τ i) =
        (H a).coeff μ * (∏ i ∈ S, liftCoordSeries (Γ := Γ) (coord i) (H i)).coeff (γ - Pi.single (coord a) μ) := fun μ hμ => by
      rcases Finset.mem_image.mp hμ with ⟨τ₀, hτ₀, rfl⟩
      have hμ_sup : τ₀ a_mem ∈ (H a).support := (hF.mem_toFinset.mp hτ₀).1 a_mem
      have hFS := hfin_aux S (γ - Pi.single (coord a) (τ₀ a_mem)) hS_nn hS_fin
      rw [ih hS_nn hS_fin _ hFS, Finset.mul_sum]; symm
      refine Finset.sum_bij (fun τS _ => fun i : (insert a S : Finset ι) =>
          if hi : i.1 = a then cast (congrArg (fun u => Γ (coord u)) hi.symm) (τ₀ a_mem)
          else τS ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩) ?_ ?_ ?_ ?_
      · intro τS hτS
        have hτS_m := hFS.mem_toFinset.mp hτS
        refine Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr ⟨?_, fun b => ?_⟩, by simp only [a_mem, ↓reduceDIte, cast_eq]⟩
        · rintro ⟨i, hi_mem⟩
          by_cases hi : i = a
          · subst hi; simp only [↓reduceDIte, cast_eq]; exact hμ_sup
          · simp only [hi, ↓reduceDIte]; exact hτS_m.1 ⟨i, (Finset.mem_insert.mp hi_mem).resolve_left hi⟩
        · rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a_mem)]
          have hrest : ∑ i ∈ Finset.univ \ {a_mem},
              (if h : coord i.1 = b then h ▸ (if hi : i.1 = a then
                cast (congrArg (fun u => Γ (coord u)) hi.symm) (τ₀ a_mem)
                else τS ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩) else 0) =
              (γ - Pi.single (coord a) (τ₀ a_mem)) b := by
            rw [← hτS_m.2 b]
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left
                (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem)))⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → ι) h))
              (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  Finset.notMem_singleton.mpr fun h => ha (by have hval : j.1 = a := congrArg Subtype.val h; exact hval ▸ j.2)⟩,
                Subtype.ext rfl⟩)
              (fun i hi => by
                have hne : i.1 ≠ a := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem))
                simp [hne])
          rw [hrest, Pi.sub_apply]
          have hhead : (if h : coord a = b then h ▸ τ₀ a_mem else 0) =
              Pi.single (coord a) (τ₀ a_mem) b := by
            by_cases hcb : coord a = b
            · cases hcb; simp
            · simp [hcb]
          simp only [a_mem, ↓reduceDIte, cast_eq, hhead, add_sub_cancel]
      · intro τ₁ _ τ₂ _ hEq; funext j; have hne : j.1 ≠ a := fun h => ha (h ▸ j.2)
        simpa [hne] using congrFun hEq ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      · intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτF, hτa⟩
        have hτF_m := hF.mem_toFinset.mp hτF
        refine ⟨fun j => τ ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
          hFS.mem_toFinset.mpr ⟨fun j => hτF_m.1 ⟨j.1, Finset.mem_insert_of_mem j.2⟩, fun b => ?_⟩, ?_⟩
        · have htot := hτF_m.2 b
          rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a_mem)] at htot
          have hhead : (if h : coord a = b then h ▸ τ a_mem else 0) =
              Pi.single (coord a) (τ₀ a_mem) b := by
            rw [hτa]; by_cases hcb : coord a = b
            · cases hcb; simp
            · simp [hcb]
          have hrest : ∑ i ∈ Finset.univ \ {a_mem},
              (if h : coord i.1 = b then h ▸ τ i else 0) =
              ∑ j : S, if h : coord j.1 = b then h ▸ τ ⟨j.1, Finset.mem_insert_of_mem j.2⟩ else 0 := by
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left
                (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem)))⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → ι) h))
              (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  Finset.notMem_singleton.mpr fun h => ha (by have hval : j.1 = a := congrArg Subtype.val h; exact hval ▸ j.2)⟩,
                Subtype.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hhead, hrest] at htot; rw [Pi.sub_apply, eq_sub_iff_add_eq']; exact htot
        · funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp only [↓reduceDIte, cast_eq]; exact hτa.symm
          · simp only [hia, ↓reduceDIte]
      · intro τS _
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a_mem)]
        simp only [a_mem, ↓reduceDIte, cast_eq]; congr 1; symm
        refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left
            (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem)))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → ι) h))
          (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              Finset.notMem_singleton.mpr fun h => ha (by have hval : j.1 = a := congrArg Subtype.val h; exact hval ▸ j.2)⟩,
            Subtype.ext rfl⟩)
          (fun i hi => by
            have hne : i.1 ≠ a := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem))
            simp [hne])
    rw [hpart_all, Finset.sum_congr rfl hμ_sum]
    refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 (coord a)) ?_ ?_ ?_ ?_
    · intro x hx hne
      have hmem := Finset.mem_antidiagonal.mp hx
      have hx1_eq : x.1 = Pi.single (coord a) (x.1 (coord a)) := by
        by_contra hne1
        exact hmem.1 (HahnSeries.embDomain_of_notMem_range fun ⟨μ, hμ⟩ => hne1 (by
          have hμ_eq : μ = x.1 (coord a) := by simpa [piSingleAddHom] using congrFun hμ (coord a)
          rw [← hμ_eq]; exact hμ.symm))
      have hcoeff_a : (liftCoordSeries (Γ := Γ) (coord a) (H a)).coeff x.1 = (H a).coeff (x.1 (coord a)) := by
        conv_lhs => rw [hx1_eq]; exact HahnSeries.embDomain_coeff (a := x.1 (coord a))
      have hFS := hfin_aux S x.2 hS_nn hS_fin
      have hne_S : (∏ i ∈ S, liftCoordSeries (Γ := Γ) (coord i) (H i)).coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
      rw [ih hS_nn hS_fin x.2 hFS] at hne_S
      have hFS_ne : hFS.toFinset.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hne_S; exact hne_S rfl
      rcases hFS_ne with ⟨τS, hτS⟩
      have hτS_m := hFS.mem_toFinset.mp hτS
      let τ : ∀ i : (insert a S : Finset ι), Γ (coord i.1) := fun i =>
        if hi : i.1 = a then cast (congrArg (fun u => Γ (coord u)) hi.symm) (x.1 (coord a))
        else τS ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
      refine Finset.mem_image.mpr ⟨τ, hF.mem_toFinset.mpr ⟨?_, fun b => ?_⟩, by simp only [τ, a_mem, ↓reduceDIte, cast_eq]⟩
      · rintro ⟨i, hi_mem⟩
        by_cases hi : i = a
        · subst hi; simp only [τ, ↓reduceDIte, cast_eq]; intro h0; exact hmem.1 (by rw [hcoeff_a, h0])
        · simp only [τ, hi, ↓reduceDIte]; exact hτS_m.1 ⟨i, (Finset.mem_insert.mp hi_mem).resolve_left hi⟩
      · rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a_mem)]
        have hrest : ∑ i ∈ Finset.univ \ {a_mem},
            (if h : coord i.1 = b then h ▸ τ i else 0) = x.2 b := by
          rw [← hτS_m.2 b]
          refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left
              (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem)))⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → ι) h))
            (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                Finset.notMem_singleton.mpr fun h => ha (by have hval : j.1 = a := congrArg Subtype.val h; exact hval ▸ j.2)⟩,
              Subtype.ext rfl⟩)
            (fun i hi => by
              have hne : i.1 ≠ a := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Subtype.ext h : i = a_mem))
              simp [τ, hne])
        rw [hrest, ← hmem.2.2]
        have hhead : (if h : coord a = b then h ▸ τ a_mem else 0) = x.1 b := by
          simp only [τ, a_mem, ↓reduceDIte, cast_eq]; by_cases hcb : coord a = b
          · cases hcb; simp
          · simp only [hcb, ↓reduceDIte]; rw [hx1_eq, Pi.single_eq_of_ne (Ne.symm hcb)]
        rw [hhead]; rfl
    · intro x₁ hx₁ _ x₂ hx₂ _ hEq
      have hm1 := Finset.mem_antidiagonal.mp hx₁; have hm2 := Finset.mem_antidiagonal.mp hx₂
      have hx1_eq : x₁.1 = Pi.single (coord a) (x₁.1 (coord a)) := by
        by_contra hne1
        exact hm1.1 (HahnSeries.embDomain_of_notMem_range fun ⟨μ, hμ⟩ => hne1 (by
          have hμ_eq : μ = x₁.1 (coord a) := by simpa [piSingleAddHom] using congrFun hμ (coord a)
          rw [← hμ_eq]; exact hμ.symm))
      have hx2_eq : x₂.1 = Pi.single (coord a) (x₂.1 (coord a)) := by
        by_contra hne2
        exact hm2.1 (HahnSeries.embDomain_of_notMem_range fun ⟨μ, hμ⟩ => hne2 (by
          have hμ_eq : μ = x₂.1 (coord a) := by simpa [piSingleAddHom] using congrFun hμ (coord a)
          rw [← hμ_eq]; exact hμ.symm))
      have hf1 : x₁.1 = x₂.1 := by rw [hx1_eq, hx2_eq, hEq]
      apply Prod.ext
      · exact hf1
      · have hs := hm1.2.2.trans hm2.2.2.symm
        rw [hf1] at hs
        exact add_left_cancel hs
    · intro μ _ hne
      have ha_ne : (H a).coeff μ ≠ 0 := left_ne_zero_of_mul hne
      have hS_ne : (∏ i ∈ S, liftCoordSeries (Γ := Γ) (coord i) (H i)).coeff (γ - Pi.single (coord a) μ) ≠ 0 :=
        right_ne_zero_of_mul hne
      refine ⟨(Pi.single (coord a) μ, γ - Pi.single (coord a) μ),
        Finset.mem_antidiagonal.mpr ⟨?_, hS_ne, add_sub_cancel _ _⟩, ?_, by simp⟩
      · show (liftCoordSeries (Γ := Γ) (coord a) (H a)).coeff (Pi.single (coord a) μ) ≠ 0
        rw [show (liftCoordSeries (Γ := Γ) (coord a) (H a)).coeff (Pi.single (coord a) μ) = (H a).coeff μ from
          HahnSeries.embDomain_coeff (a := μ)]
        exact ha_ne
      · rw [show (liftCoordSeries (Γ := Γ) (coord a) (H a)).coeff (Pi.single (coord a) μ) = (H a).coeff μ from
          HahnSeries.embDomain_coeff (a := μ)]
        exact hne
    · intro x hx _
      have hmem := Finset.mem_antidiagonal.mp hx
      have hx1_eq : x.1 = Pi.single (coord a) (x.1 (coord a)) := by
        by_contra hne1
        exact hmem.1 (HahnSeries.embDomain_of_notMem_range fun ⟨μ, hμ⟩ => hne1 (by
          have hμ_eq : μ = x.1 (coord a) := by simpa [piSingleAddHom] using congrFun hμ (coord a)
          rw [← hμ_eq]; exact hμ.symm))
      have hcoeff_a : (liftCoordSeries (Γ := Γ) (coord a) (H a)).coeff x.1 = (H a).coeff (x.1 (coord a)) := by
        conv_lhs => rw [hx1_eq]; exact HahnSeries.embDomain_coeff (a := x.1 (coord a))
      have hx2_eq : x.2 = γ - Pi.single (coord a) (x.1 (coord a)) := by
        rw [← hx1_eq, eq_sub_iff_add_eq']; exact hmem.2.2
      rw [hcoeff_a, hx2_eq]

/-- Final small-`ρ` contradiction from the multi-scale tail bound (paper Section 3.5). -/
private lemma multi_scale_final_rho_contradiction {s : ℕ} (hs_pos : 0 < s)
    (k_deg : Fin s → ℕ) (hk_pos : ∀ a, 0 < k_deg a)
    (a_ord : Fin s ≃ Fin s) (ha_ord_anti : ∀ l₁ l₂ : Fin s, l₁ < l₂ → k_deg (a_ord l₂) < k_deg (a_ord l₁))
    {r_all r_lead c_lead C_tail_base : ℝ} {N_lead : ℤ} {N_pow : ℕ}
    (hr_all_pos : 0 < r_all) (hr_all_le1 : r_all ≤ 1 / 2)
    (hr_lead : 0 < r_lead) (hc_lead : 0 < c_lead) (hC_tail_pos : 0 < C_tail_base)
    (δ_gap : Fin s → ℝ) (hδ_gap_pos : ∀ l : Fin s, 0 < δ_gap l)
    (p0 : Fin s → ℝ)
    (htail_bound : ∀ {ρ : ℝ}, 0 < ρ → ρ < min (r_all / 2) r_lead →
      c_lead * ρ ^ N_lead ≤
        C_tail_base * ρ ^ (-(N_pow : ℤ)) *
          ∑ l₀ : Fin s, Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
              p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ)))) :
    False := by
  let δ_min_gap : ℝ := Finset.univ.inf' ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩ δ_gap
  have hδ_min_pos : 0 < δ_min_gap := (Finset.lt_inf'_iff _).mpr fun l _ => hδ_gap_pos l
  let P_tot : ℝ := 1 + ∑ l : Fin s, |p0 l|
  have hP_tot_pos : 0 < P_tot := by
    dsimp [P_tot]; linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => abs_nonneg (p0 l)]
  let N_tot : ℕ := N_pow + Int.toNat (max N_lead 0) + 1
  let K_exp : ℝ := ((N_tot + 1 : ℕ) : ℝ) ^ (N_tot + 1) / (δ_min_gap / 4) ^ (N_tot + 1)
  have hK_exp_pos : 0 < K_exp := by dsimp [K_exp]; positivity
  let ρ : ℝ := min (min (r_all / 4) (r_lead / 2))
    (min (δ_min_gap / (4 * P_tot)) (c_lead / (2 * (s : ℝ) * C_tail_base * K_exp + 1)))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (div_pos hδ_min_pos (by positivity)) (div_pos hc_lead (by positivity)))
  have hρ_r4 : ρ ≤ r_all / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_rl2 : ρ ≤ r_lead / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_lt_min : ρ < min (r_all / 2) r_lead := lt_min (by linarith) (by linarith)
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_r4 (by linarith)
  have hρ_le1 : ρ ≤ 1 := hρ_lt1.le
  have hbound := htail_bound hρ_pos hρ_lt_min
  have hterm_small : ∀ l₀ : Fin s,
      C_tail_base * ρ ^ (-(N_pow : ℤ)) *
        Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
            p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ))) ≤
        (c_lead / (2 * (s : ℝ))) * ρ ^ N_lead := fun l₀ => by
    have hδ_le : δ_min_gap ≤ δ_gap l₀ := Finset.inf'_le δ_gap (Finset.mem_univ l₀)
    have htail_exp : ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
        p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ)) ≤
        (1 / 4) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) := by
      have hterm_l : ∀ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
          p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ)) ≤
            |p0 l| * (ρ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))) := fun l hl => by
        have hlt : k_deg (a_ord l) < k_deg (a_ord l₀) := ha_ord_anti l₀ l (Finset.mem_filter.mp hl).2
        have hpow_le : ρ ^ (-(k_deg (a_ord l) : ℤ)) ≤ ρ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) := by
          rw [show ρ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) = ρ ^ ((1 : ℤ) + -(k_deg (a_ord l₀) : ℤ)) by
            rw [zpow_add₀ hρ_pos.ne', zpow_one]]
          rw [zpow_le_zpow_iff_right_of_lt_one₀ hρ_pos hρ_lt1]
          omega
        exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_nonneg hρ_pos.le _))
          (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
      have hsum_le := Finset.sum_le_sum hterm_l
      rw [← Finset.sum_mul] at hsum_le
      have hP_le : ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l), |p0 l| ≤ P_tot := by
        have h1 : ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l), |p0 l| ≤ ∑ l : Fin s, |p0 l| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => abs_nonneg (p0 l)
        dsimp [P_tot]; linarith
      have hρ_P : P_tot * ρ ≤ δ_min_gap / 4 := by
        have h1 : ρ ≤ δ_min_gap / (4 * P_tot) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hP_tot_pos.le
        have hmul_eq : P_tot * (δ_min_gap / (4 * P_tot)) = δ_min_gap / 4 := by
          rw [div_eq_mul_inv δ_min_gap, div_eq_mul_inv δ_min_gap, mul_inv]
          calc P_tot * (δ_min_gap * (4⁻¹ * P_tot⁻¹)) = (δ_min_gap * 4⁻¹) * (P_tot * P_tot⁻¹) := by ring
            _ = δ_min_gap * 4⁻¹ := by rw [mul_inv_cancel₀ hP_tot_pos.ne', mul_one]
        rwa [hmul_eq] at h2
      have h3 := mul_le_mul_of_nonneg_right hP_le
        (mul_nonneg hρ_pos.le (zpow_nonneg hρ_pos.le (-(k_deg (a_ord l₀) : ℤ))))
      have h4 : P_tot * (ρ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))) ≤ (1 / 4) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hρ_pos.le _)
      exact le_trans hsum_le (le_trans h3 h4)
    have hexp_ge_inv : ρ⁻¹ ≤ ρ ^ (-(k_deg (a_ord l₀) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hρ_pos _) (by simpa [pow_one] using pow_le_pow_of_le_one hρ_pos.le hρ_le1 (hk_pos (a_ord l₀)))
    have hexp_le : Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
          p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ))) ≤
        Real.exp (-((δ_min_gap / 4) * ρ⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (δ_min_gap / 4) * ρ⁻¹ ≤ (1 / 4) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) :=
        mul_le_mul (by linarith) hexp_ge_inv (inv_pos.mpr hρ_pos).le (mul_nonneg (by norm_num) (hδ_gap_pos l₀).le)
      linarith [show -(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) =
        -2 * ((1 / 4) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))) by ring]
    have hexp_poly : Real.exp (-((δ_min_gap / 4) * ρ⁻¹)) ≤ K_exp * ρ ^ (N_tot + 1) := by
      let y : ℝ := (δ_min_gap / 4) * ρ⁻¹
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hN1_pos : (0 : ℝ) < ((N_tot + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N_tot)
      have h1 : (y / ((N_tot + 1 : ℕ) : ℝ)) ^ (N_tot + 1) ≤ Real.exp y := by
        have hstep : y / ((N_tot + 1 : ℕ) : ℝ) ≤ Real.exp (y / ((N_tot + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (y / ((N_tot + 1 : ℕ) : ℝ))]
        have hpow := pow_le_pow_left₀ (div_nonneg hy_pos.le hN1_pos.le) hstep (N_tot + 1)
        rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hN1_pos.ne'] at hpow
      have h2 : Real.exp (-y) ≤ ((N_tot + 1 : ℕ) : ℝ) ^ (N_tot + 1) / y ^ (N_tot + 1) := by
        rw [Real.exp_neg, ← inv_div, ← div_pow]
        exact inv_anti₀ (pow_pos (div_pos hy_pos hN1_pos) _) h1
      have hrew : ((N_tot + 1 : ℕ) : ℝ) ^ (N_tot + 1) / y ^ (N_tot + 1) = K_exp * ρ ^ (N_tot + 1) := by
        dsimp [K_exp, y]; rw [mul_pow, inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
      linarith
    have hpow_comb : ρ ^ (-(N_pow : ℤ)) * ρ ^ (N_tot + 1) ≤ ρ * ρ ^ N_lead := by
      rw [← zpow_natCast ρ (N_tot + 1), ← zpow_add₀ hρ_pos.ne',
        show ρ * ρ ^ N_lead = ρ ^ ((1 : ℤ) + N_lead) by rw [zpow_add₀ hρ_pos.ne', zpow_one]]
      rw [zpow_le_zpow_iff_right_of_lt_one₀ hρ_pos hρ_lt1]
      have hN : N_lead ≤ (Int.toNat (max N_lead 0) : ℤ) := by omega
      dsimp [N_tot]; omega
    have hρ_small : C_tail_base * K_exp * ρ ≤ c_lead / (2 * (s : ℝ)) := by
      have h1 : ρ ≤ c_lead / (2 * (s : ℝ) * C_tail_base * K_exp + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hs_p : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have h2 : C_tail_base * K_exp * ρ ≤ C_tail_base * K_exp * (c_lead / (2 * (s : ℝ) * C_tail_base * K_exp + 1)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hC_tail_pos.le hK_exp_pos.le)
      have h3 : C_tail_base * K_exp * (c_lead / (2 * (s : ℝ) * C_tail_base * K_exp + 1)) ≤ c_lead / (2 * (s : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (mul_pos two_pos hs_p)]
        linarith [hc_lead, show c_lead * (2 * (s : ℝ) * C_tail_base * K_exp + 1) -
          C_tail_base * K_exp * c_lead * (2 * (s : ℝ)) = c_lead by ring]
      exact le_trans h2 h3
    calc C_tail_base * ρ ^ (-(N_pow : ℤ)) *
          Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
              p0 l * ρ ^ (-(k_deg (a_ord l) : ℤ)))
        ≤ C_tail_base * ρ ^ (-(N_pow : ℤ)) * (K_exp * ρ ^ (N_tot + 1)) :=
          mul_le_mul_of_nonneg_left (le_trans hexp_le hexp_poly) (mul_nonneg hC_tail_pos.le (zpow_nonneg hρ_pos.le _))
      _ = (C_tail_base * K_exp) * (ρ ^ (-(N_pow : ℤ)) * ρ ^ (N_tot + 1)) := by ring
      _ ≤ (C_tail_base * K_exp) * (ρ * ρ ^ N_lead) :=
          mul_le_mul_of_nonneg_left hpow_comb (mul_nonneg hC_tail_pos.le hK_exp_pos.le)
      _ = (C_tail_base * K_exp * ρ) * ρ ^ N_lead := by ring
      _ ≤ (c_lead / (2 * (s : ℝ))) * ρ ^ N_lead := mul_le_mul_of_nonneg_right hρ_small (zpow_nonneg hρ_pos.le _)
  have hsum_small := Finset.sum_le_sum fun l₀ (_ : l₀ ∈ Finset.univ) => hterm_small l₀
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_small
  have hs_p : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hhalf : (s : ℝ) * ((c_lead / (2 * (s : ℝ))) * ρ ^ N_lead) = (c_lead / 2) * ρ ^ N_lead := by
    rw [div_eq_mul_inv c_lead, div_eq_mul_inv c_lead, mul_inv]
    calc (s : ℝ) * (c_lead * (2⁻¹ * (s : ℝ)⁻¹) * ρ ^ N_lead)
        = (c_lead * 2⁻¹) * ((s : ℝ) * (s : ℝ)⁻¹) * ρ ^ N_lead := by ring
      _ = c_lead * 2⁻¹ * ρ ^ N_lead := by rw [mul_inv_cancel₀ hs_p.ne', mul_one]
  rw [hhalf] at hsum_small
  have hcontra : c_lead * ρ ^ N_lead ≤ (c_lead / 2) * ρ ^ N_lead := le_trans hbound hsum_small
  linarith [mul_pos hc_lead (zpow_pos hρ_pos N_lead)]

/-- Projected real part along any tilt angle `|φ| ≤ min (π/6) (c_all/4)` satisfies `(c_all/2) * ‖z‖ ≤ Re(e^{-iφ} z)`. -/
private lemma multi_scale_proj_cone_bound {c_all φ : ℝ} {z : ℂ} (hc_all_pos : 0 < c_all)
    (hφ : |φ| ≤ min (Real.pi / 6) (c_all / 4)) (hz : c_all * ‖z‖ ≤ z.re) :
    (c_all / 2) * ‖z‖ ≤ (Complex.exp (-(φ : ℂ) * Complex.I) * z).re := by
  have hrew : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im]
  simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add, Real.cos_neg, Real.sin_neg]
  have hcos_ge : 3 / 4 ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    have h1 : Real.cos (Real.pi / 6) ≤ Real.cos |φ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg φ, by linarith [le_trans hφ (min_le_left _ _), Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (le_trans hφ (min_le_left _ _))
    have h2 : (3 / 4 : ℝ) ≤ Real.cos (Real.pi / 6) := by
      rw [Real.cos_pi_div_six]
      have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hrt : (3 / 2 : ℝ) ≤ Real.sqrt 3 := le_of_sq_le_sq hsq (Real.sqrt_nonneg 3)
      linarith
    linarith
  have hsin_le : |Real.sin φ * z.im| ≤ (c_all / 4) * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul (le_trans Real.abs_sin_le_abs (le_trans hφ (min_le_right _ _)))
      (Complex.abs_im_le_norm z) (abs_nonneg _) (by positivity)
  have hsin_ge : -(c_all / 4) * ‖z‖ ≤ Real.sin φ * z.im := by linarith [(abs_le.mp hsin_le).1]
  have hre_nn : 0 ≤ z.re := le_trans (mul_nonneg hc_all_pos.le (norm_nonneg z)) hz
  nlinarith [mul_le_mul_of_nonneg_right hcos_ge hre_nn, mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3 / 4)]

/-- Pointwise sector domination bound on `‖exp(-v * z) * rep‖`. -/
private lemma multi_scale_term_dom_aux {C_v C_all A_v A_all c_all R_dom : ℝ} {v z rep : ℂ}
    (hC_v : 0 < C_v) (hC_all : 1 ≤ C_all) (hC_le : C_v ≤ C_all) (hA_all : 1 ≤ A_all) (hA_le : A_v ≤ A_all)
    (hc_all_pos : 0 < c_all) (hR_dom_ge1 : 1 ≤ R_dom)
    (hR_dom_ge : 4 * (2 * C_all + A_all + 1) / c_all ≤ R_dom)
    (hz_gt : R_dom < ‖z‖) (hz_arg : |Complex.arg z| < min (Real.pi / 6) (c_all / 4))
    (hcone : c_all * ‖v‖ ≤ v.re)
    (hrep_bd : ‖rep‖ ≤ C_v * (1 + ‖z‖ + ‖v‖) ^ C_v * Real.exp (C_v * ‖v‖)) :
    ‖Complex.exp (-v * z) * rep‖ ≤ C_all * (2 * ‖z‖) ^ C_all * Real.exp (-A_v * ‖v‖) := by
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one hC_all
  have hz_ge1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_le_of_lt hR_dom_ge1 hz_gt)
  have hrep_bd2 : ‖rep‖ ≤ C_all * (2 * ‖z‖) ^ C_all * Real.exp (2 * C_all * ‖v‖) := by
    have h1 : 1 + ‖z‖ + ‖v‖ ≤ 2 * ‖z‖ * (1 + ‖v‖) := by nlinarith [norm_nonneg v]
    have h2 : (1 + ‖z‖ + ‖v‖) ^ C_v ≤ (2 * ‖z‖ * (1 + ‖v‖)) ^ C_all :=
      le_trans (Real.rpow_le_rpow (by positivity) h1 hC_v.le)
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg v]) hC_le)
    have h3 : (1 + ‖v‖) ^ C_all ≤ Real.exp (C_all * ‖v‖) := by
      calc (1 + ‖v‖) ^ C_all ≤ (Real.exp ‖v‖) ^ C_all :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp ‖v‖]) (by linarith)
        _ = Real.exp (C_all * ‖v‖) := by rw [← Real.exp_mul, mul_comm]
    have h4 : (2 * ‖z‖ * (1 + ‖v‖)) ^ C_all ≤ (2 * ‖z‖) ^ C_all * Real.exp (C_all * ‖v‖) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : Real.exp (C_v * ‖v‖) ≤ Real.exp (C_all * ‖v‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
    calc ‖rep‖ ≤ C_v * (1 + ‖z‖ + ‖v‖) ^ C_v * Real.exp (C_v * ‖v‖) := hrep_bd
      _ ≤ C_all * ((2 * ‖z‖) ^ C_all * Real.exp (C_all * ‖v‖)) * Real.exp (C_all * ‖v‖) :=
          mul_le_mul (mul_le_mul hC_le (le_trans h2 h4) (by positivity) (by linarith)) h5 (Real.exp_pos _).le (by positivity)
      _ = C_all * (2 * ‖z‖) ^ C_all * Real.exp (2 * C_all * ‖v‖) := by
          rw [← mul_assoc C_all, mul_assoc (C_all * (2 * ‖z‖) ^ C_all), ← Real.exp_add]; congr 2; ring
  have hre_ge : (c_all / 2) * ‖z‖ * ‖v‖ ≤ (v * z).re := by
    have hz_polar : z = (‖z‖ : ℂ) * Complex.exp (-((-Complex.arg z : ℝ) : ℂ) * Complex.I) := by
      simp only [Complex.ofReal_neg, neg_neg, Complex.exp_mul_I]
      exact (Complex.norm_mul_cos_add_sin_mul_I z).symm
    have hrew : v * z = (‖z‖ : ℂ) * (Complex.exp (-((-Complex.arg z : ℝ) : ℂ) * Complex.I) * v) := by
      conv_lhs => rw [hz_polar]
      ring
    rw [hrew, Complex.re_ofReal_mul]
    have hφ_le : |-Complex.arg z| ≤ min (Real.pi / 6) (c_all / 4) := by rw [abs_neg]; exact hz_arg.le
    have h1 := multi_scale_proj_cone_bound hc_all_pos hφ_le hcone
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg z)]
  have hdom_exp : (2 * C_all + A_v) * ‖v‖ ≤ (c_all / 2) * ‖z‖ * ‖v‖ := by
    have h1 : 4 * (2 * C_all + A_all + 1) / c_all ≤ ‖z‖ := le_of_lt (lt_of_le_of_lt hR_dom_ge hz_gt)
    have h2 : 2 * (2 * C_all + A_all + 1) ≤ (c_all / 2) * ‖z‖ := by
      have hmul := (div_le_iff₀ hc_all_pos).mp h1
      have hring : (c_all / 2) * ‖z‖ = (1 / 2) * (‖z‖ * c_all) := by ring
      linarith
    have h3 : 2 * C_all + A_v ≤ (c_all / 2) * ‖z‖ := by linarith
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re]
  have hexp_re : Real.exp (-(v * z).re) ≤ Real.exp (-((c_all / 2) * ‖z‖ * ‖v‖)) :=
    Real.exp_le_exp.mpr (by linarith [hre_ge])
  have h1 := mul_le_mul hexp_re hrep_bd2 (norm_nonneg _) (Real.exp_pos _).le
  have h2 : Real.exp (-((c_all / 2) * ‖z‖ * ‖v‖)) * (C_all * (2 * ‖z‖) ^ C_all * Real.exp (2 * C_all * ‖v‖)) ≤
      (C_all * (2 * ‖z‖) ^ C_all) * Real.exp (-A_v * ‖v‖) := by
    rw [mul_left_comm, ← Real.exp_add]
    rw [add_mul] at hdom_exp
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  exact le_trans h1 h2

/-- Grouping a finite product of absolutely summable multi-scale rate series by joint rate `γ`. -/
private lemma multi_scale_monomial_tsum {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    {I : Type*} [Fintype I] (coord : I → Fin s)
    (val : ∀ a : Fin s, Γ a →+ ℂ) (k_deg : Fin s → ℕ) (w : ℂ)
    (supp : ∀ r : I, Set (Γ (coord r))) (g_r : I → ℂ) (rep_r : ∀ r : I, Γ (coord r) → ℂ)
    (hzero : ∀ r μ, μ ∉ supp r → rep_r r μ = 0)
    (hsum_norm : ∀ r, Summable fun μ : Γ (coord r) =>
      ‖Complex.exp (-(val (coord r) μ) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r μ‖)
    (hg_eq : ∀ r, g_r r = ∑' μ : Γ (coord r),
      Complex.exp (-(val (coord r) μ) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r μ)
    (hFfin : ∀ γ : ∀ a : Fin s, Γ a,
      {τ : (∀ r : I, Γ (coord r)) | (∀ r : I, τ r ∈ supp r) ∧
        (fun a : Fin s => ∑ r : I, if h : coord r = a then h ▸ τ r else 0) = γ}.Finite) :
    let expW : (∀ a : Fin s, Γ a) → ℂ := fun γ => Complex.exp (-∑ a : Fin s, val a (γ a) * w ^ (-(k_deg a : ℤ)))
    Summable (fun γ : ∀ a : Fin s, Γ a => ‖expW γ * ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, rep_r r (τ r)‖) ∧
      (∏ r : I, g_r r) = ∑' γ : ∀ a : Fin s, Γ a, expW γ * ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, rep_r r (τ r) := by
  intro expW
  let sumR : (∀ r : I, Γ (coord r)) → (∀ a : Fin s, Γ a) :=
    fun τ a => ∑ r : I, if h : coord r = a then h ▸ τ r else 0
  obtain ⟨hprod_norm, hprod_tsum⟩ := finset_prod_tsum_of_summable_norm (Finset.univ : Finset I)
    (fun r μ => Complex.exp (-(val (coord r) μ) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r μ)
    (fun r _ => hsum_norm r)
  let e_u : (∀ r : I, Γ (coord r)) ≃ (∀ i : (Finset.univ : Finset I), Γ (coord i.1)) :=
    { toFun := fun τ i => τ i.1, invFun := fun τ r => τ ⟨r, Finset.mem_univ r⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have heq_τ : ∀ τ : (∀ r : I, Γ (coord r)),
      expW (sumR τ) * ∏ r : I, rep_r r (τ r) =
      ∏ r : I, Complex.exp (-(val (coord r) (τ r)) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r (τ r) := fun τ => by
    rw [Finset.prod_mul_distrib]; congr 1
    dsimp [expW]; rw [← Complex.exp_sum]; congr 1
    have hgrp : ∑ a : Fin s, val a (sumR τ a) * w ^ (-(k_deg a : ℤ)) =
        ∑ r : I, val (coord r) (τ r) * w ^ (-(k_deg (coord r) : ℤ)) := by
      have h1 : ∀ a : Fin s, val a (sumR τ a) * w ^ (-(k_deg a : ℤ)) =
          ∑ r : I, if h : coord r = a then val a (h ▸ τ r) * w ^ (-(k_deg a : ℤ)) else 0 := fun a => by
        dsimp [sumR]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by by_cases h : coord r = a <;> simp [h]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (coord r) (fun b _ hba => by simp [Ne.symm hba]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    rw [hgrp, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
  have hτ_norm : Summable (fun τ : (∀ r : I, Γ (coord r)) => ‖expW (sumR τ) * ∏ r : I, rep_r r (τ r)‖) := by
    refine ((e_u.summable_iff).mpr hprod_norm).congr fun τ => ?_
    change ‖∏ i : (Finset.univ : Finset I),
      Complex.exp (-(val (coord i.1) (τ i.1)) * w ^ (-(k_deg (coord i.1) : ℤ))) * rep_r i.1 (τ i.1)‖ = _
    rw [Finset.prod_coe_sort Finset.univ (fun r : I =>
      Complex.exp (-(val (coord r) (τ r)) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r (τ r)), ← heq_τ τ]
  let ef := Equiv.sigmaFiberEquiv sumR
  have hsig_norm : Summable (fun q : Σ γ, {τ // sumR τ = γ} => ‖expW q.1 * ∏ r : I, rep_r r (q.2.1 r)‖) :=
    ((ef.summable_iff).mpr hτ_norm).congr fun ⟨γ, ⟨τ, hτ⟩⟩ => by
      change ‖expW (sumR τ) * ∏ r : I, rep_r r (τ r)‖ = _; rw [hτ]
  have hfib_eq : ∀ γ : ∀ a : Fin s, Γ a,
      ∑' q : {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ}, expW γ * ∏ r : I, rep_r r (q.1 r) =
      expW γ * ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, rep_r r (τ r) := fun γ => by
    let f_emb : ↥(hFfin γ).toFinset → {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} :=
      fun x => ⟨x.1, ((hFfin γ).mem_toFinset.mp x.2).2⟩
    have hf_inj : Function.Injective f_emb := fun _ _ h =>
      Subtype.ext (congrArg (fun p : {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} => p.1) h)
    let S_sub : Finset {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} :=
      (hFfin γ).toFinset.attach.map ⟨f_emb, hf_inj⟩
    rw [tsum_eq_sum (s := S_sub)]
    · rw [Finset.sum_map, ← Finset.mul_sum]; congr 1
      exact Finset.sum_attach (hFfin γ).toFinset (fun τ => ∏ r : I, rep_r r (τ r))
    · intro ⟨τ, hτ⟩ hnot
      have hnot_sup : ¬ (∀ r : I, τ r ∈ supp r) := fun hall =>
        hnot (Finset.mem_map.mpr ⟨⟨τ, (hFfin γ).mem_toFinset.mpr ⟨hall, hτ⟩⟩, Finset.mem_attach _ _, rfl⟩)
      have hex_out : ∃ r : I, τ r ∉ supp r := by
        by_contra hall; exact hnot_sup fun r => by by_contra hnr; exact hall ⟨r, hnr⟩
      rcases hex_out with ⟨r₀, hr₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hzero r₀ (τ r₀) hr₀), mul_zero]
  have hfib_norm_le : ∀ γ : ∀ a : Fin s, Γ a,
      ‖expW γ * ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, rep_r r (τ r)‖ ≤
      ∑' q : {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ}, ‖expW γ * ∏ r : I, rep_r r (q.1 r)‖ := fun γ => by
    rw [← hfib_eq γ]
    exact norm_tsum_le_tsum_norm (hsig_norm.sigma_factor γ)
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfib_norm_le hsig_norm.sigma, ?_⟩
  have hgv_eq : (∏ r : I, g_r r) = ∏ r : I, ∑' μ : Γ (coord r),
      Complex.exp (-(val (coord r) μ) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r μ :=
    Finset.prod_congr rfl fun r _ => hg_eq r
  rw [hgv_eq, hprod_tsum, ← e_u.tsum_eq]
  have hrew_prod : (fun τ : (∀ r : I, Γ (coord r)) =>
      ∏ i : (Finset.univ : Finset I), Complex.exp (-(val (coord i.1) (e_u τ i)) * w ^ (-(k_deg (coord i.1) : ℤ))) *
        rep_r i.1 (e_u τ i)) = (fun τ => expW (sumR τ) * ∏ r : I, rep_r r (τ r)) := by
    ext τ
    change (∏ i : (Finset.univ : Finset I),
      Complex.exp (-(val (coord i.1) (τ i.1)) * w ^ (-(k_deg (coord i.1) : ℤ))) * rep_r i.1 (τ i.1)) = _
    rw [Finset.prod_coe_sort Finset.univ (fun r : I =>
      Complex.exp (-(val (coord r) (τ r)) * w ^ (-(k_deg (coord r) : ℤ))) * rep_r r (τ r)), ← heq_τ τ]
  rw [hrew_prod, ← ef.tsum_eq]
  have hsig_eq : (fun q : Σ γ, {τ // sumR τ = γ} => expW (sumR (ef q)) * ∏ r : I, rep_r r (ef q r)) =
      (fun q : Σ γ, {τ // sumR τ = γ} => expW q.1 * ∏ r : I, rep_r r (q.2.1 r)) := by
    ext ⟨γ, ⟨τ, hτ⟩⟩; change expW (sumR τ) * ∏ r : I, rep_r r (τ r) = _; rw [hτ]
  rw [hsig_eq, hsig_norm.of_norm.tsum_sigma]
  exact tsum_congr hfib_eq

/-- Single-factor representative bound using fixed reference scale `Y_a = (1/2) * r_all^(-k_a)`. -/
private lemma multi_scale_rep_factor_bound {M k_a : ℕ}
    {C_v C_all A_v A_all c_all R_dom r_all ρ proj_v z_norm v_norm rep_norm : ℝ}
    (hC_v : 0 < C_v) (hC_all : 1 ≤ C_all) (hC_le : C_v ≤ C_all) (hA_le : A_v ≤ A_all)
    (hc_all_pos : 0 < c_all) (hR_dom_ge1 : 1 ≤ R_dom) (hR_dom : 4 * (2 * C_all + A_all + 1) / c_all ≤ R_dom)
    (hr_all_pos : 0 < r_all) (hr_all_le1 : r_all ≤ 1 / 2) (hr_all_leR : r_all ≤ (R_dom + 1)⁻¹)
    (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1) (hka_pos : 0 < k_a) (hka_leM : k_a ≤ M)
    (hz_norm : z_norm = ρ ^ (-(k_a : ℤ))) (hz_ge1 : 1 ≤ z_norm) (hv_nn : 0 ≤ v_norm)
    (hcone_p : (c_all / 2) * v_norm ≤ proj_v)
    (hrb : rep_norm ≤ C_v * (1 + z_norm + v_norm) ^ C_v * Real.exp (C_v * v_norm)) :
    rep_norm ≤ (C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) *
      Real.exp (proj_v * ((1 / 2) * r_all ^ (-(k_a : ℤ)))) * Real.exp (-A_v * v_norm) := by
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one hC_all
  have hrb2 : rep_norm ≤ C_all * (2 * z_norm) ^ C_all * Real.exp (2 * C_all * v_norm) := by
    have h1 : 1 + z_norm + v_norm ≤ 2 * z_norm * (1 + v_norm) := by nlinarith
    have h2 : (1 + z_norm + v_norm) ^ C_v ≤ (2 * z_norm * (1 + v_norm)) ^ C_all :=
      le_trans (Real.rpow_le_rpow (by positivity) h1 hC_v.le)
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hC_le)
    have h3 : (1 + v_norm) ^ C_all ≤ Real.exp (C_all * v_norm) := by
      calc (1 + v_norm) ^ C_all ≤ (Real.exp v_norm) ^ C_all :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp v_norm]) (by linarith)
        _ = Real.exp (C_all * v_norm) := by rw [← Real.exp_mul, mul_comm]
    have h4 : (2 * z_norm * (1 + v_norm)) ^ C_all ≤ (2 * z_norm) ^ C_all * Real.exp (C_all * v_norm) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : Real.exp (C_v * v_norm) ≤ Real.exp (C_all * v_norm) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC_le hv_nn)
    calc rep_norm ≤ C_v * (1 + z_norm + v_norm) ^ C_v * Real.exp (C_v * v_norm) := hrb
      _ ≤ C_all * ((2 * z_norm) ^ C_all * Real.exp (C_all * v_norm)) * Real.exp (C_all * v_norm) :=
          mul_le_mul (mul_le_mul hC_le (le_trans h2 h4) (by positivity) (by linarith)) h5 (Real.exp_pos _).le (by positivity)
      _ = C_all * (2 * z_norm) ^ C_all * Real.exp (2 * C_all * v_norm) := by
          rw [← mul_assoc C_all, mul_assoc (C_all * (2 * z_norm) ^ C_all), ← Real.exp_add]; congr 2; ring
  have hz_pow : (2 * z_norm) ^ C_all ≤ 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ))) := by
    rw [Real.mul_rpow (by norm_num) (by linarith), hz_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_intCast ρ, ← Real.rpow_mul hρ0.le]
    refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ_lt1.le ?_
    push_cast
    have hka_leR : (k_a : ℝ) ≤ (M : ℝ) := by exact_mod_cast hka_leM
    nlinarith
  have hY_pos : 0 < (1 / 2) * r_all ^ (-(k_a : ℤ)) := by positivity
  have hY_ge : 2 * (2 * C_all + A_all + 1) / c_all ≤ (1 / 2) * r_all ^ (-(k_a : ℤ)) := by
    have hr_inv : R_dom + 1 ≤ r_all ^ (-(k_a : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have hpow_le : r_all ^ k_a ≤ r_all := by
        simpa [pow_one] using pow_le_pow_of_le_one hr_all_pos.le (by linarith) hka_pos
      have hle_inv : r_all ^ k_a ≤ (R_dom + 1)⁻¹ := le_trans hpow_le hr_all_leR
      have hRd_pos : 0 < R_dom + 1 := by linarith
      exact (le_inv_comm₀ hRd_pos (pow_pos hr_all_pos _)).mpr hle_inv
    have hhalf_eq : 2 * (2 * C_all + A_all + 1) / c_all = (1 / 2) * (4 * (2 * C_all + A_all + 1) / c_all) := by ring
    linarith
  have h1 : 2 * C_all + A_v ≤ (c_all / 2) * ((1 / 2) * r_all ^ (-(k_a : ℤ))) := by
    have hmul := mul_le_mul_of_nonneg_left hY_ge (by positivity : (0 : ℝ) ≤ c_all / 2)
    have hmul_eq : (c_all / 2) * (2 * (2 * C_all + A_all + 1) / c_all) = 2 * C_all + A_all + 1 := by
      rw [div_eq_mul_inv c_all, div_eq_mul_inv (2 * _)]
      calc c_all * 2⁻¹ * (2 * (2 * C_all + A_all + 1) * c_all⁻¹)
          = (c_all * c_all⁻¹) * (2⁻¹ * 2) * (2 * C_all + A_all + 1) := by ring
        _ = 2 * C_all + A_all + 1 := by rw [mul_inv_cancel₀ hc_all_pos.ne', inv_mul_cancel₀ two_ne_zero, one_mul, one_mul]
    rw [hmul_eq] at hmul
    linarith
  have hY_dom : (2 * C_all + A_v) * v_norm ≤ proj_v * ((1 / 2) * r_all ^ (-(k_a : ℤ))) :=
    calc (2 * C_all + A_v) * v_norm
        ≤ ((c_all / 2) * ((1 / 2) * r_all ^ (-(k_a : ℤ)))) * v_norm := mul_le_mul_of_nonneg_right h1 hv_nn
      _ = ((c_all / 2) * v_norm) * ((1 / 2) * r_all ^ (-(k_a : ℤ))) := by ring
      _ ≤ proj_v * ((1 / 2) * r_all ^ (-(k_a : ℤ))) := mul_le_mul_of_nonneg_right hcone_p hY_pos.le
  have hexp_split : Real.exp (2 * C_all * v_norm) ≤
      Real.exp (proj_v * ((1 / 2) * r_all ^ (-(k_a : ℤ)))) * Real.exp (-A_v * v_norm) := by
    rw [← Real.exp_add]
    rw [add_mul] at hY_dom
    exact Real.exp_le_exp.mpr (by linarith)
  have hstep1 : C_all * (2 * z_norm) ^ C_all ≤ C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left hz_pow (by linarith : (0 : ℝ) ≤ C_all)
    rwa [← mul_assoc] at h
  have hstep2 := mul_le_mul hstep1 hexp_split (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hρ0.le _))
  rw [← mul_assoc] at hstep2
  exact le_trans hrb2 hstep2

/-- Exact algebraic exponential-ratio bound `-A(X - Y) + BX = -(A - B)(X - Y) + BY`. -/
private lemma multi_scale_exp_ratio_bound {s : ℕ} {Γ : Fin s → Type*}
    (a_ord : Fin s ≃ Fin s) (k_deg : Fin s → ℕ)
    (proj : ∀ a : Fin s, Γ a → ℝ) (Y_fix : Fin s → ℝ)
    (δ_gap : Fin s → ℝ) (γ γ₀ : ∀ a : Fin s, Γ a) {l₀ : Fin s} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hδ_pos : 0 < δ_gap l₀) (hY_pos : ∀ a, 0 < Y_fix a)
    (hY_le_half : ∀ a : Fin s, Y_fix a ≤ (1 / 2) * ρ ^ (-(k_deg a : ℤ)))
    (hprev : ∀ l : Fin s, l < l₀ → γ (a_ord l) = γ₀ (a_ord l))
    (hgap : proj (a_ord l₀) (γ₀ (a_ord l₀)) + δ_gap l₀ ≤ proj (a_ord l₀) (γ (a_ord l₀)))
    (hγ_nn : ∀ a, 0 ≤ proj a (γ a)) (hγ₀_nn : ∀ a, 0 ≤ proj a (γ₀ a)) :
    Real.exp (-∑ a : Fin s, proj a (γ a) * ρ ^ (-(k_deg a : ℤ))) /
        Real.exp (-∑ a : Fin s, proj a (γ₀ a) * ρ ^ (-(k_deg a : ℤ))) *
        Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a) ≤
      Real.exp (∑ a : Fin s, proj a (γ₀ a) * Y_fix a) *
        Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
            proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ))) := by
  rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hreidx : ∀ g : Fin s → ℝ, ∑ a : Fin s, g a = ∑ l : Fin s, g (a_ord l) := fun g =>
    (Equiv.sum_comp a_ord g).symm
  have hlhs_eq : -∑ a : Fin s, proj a (γ a) * ρ ^ (-(k_deg a : ℤ)) -
      (-∑ a : Fin s, proj a (γ₀ a) * ρ ^ (-(k_deg a : ℤ))) + ∑ a : Fin s, proj a (γ a) * Y_fix a =
      ∑ l : Fin s, (-proj (a_ord l) (γ (a_ord l)) * (ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l)) +
        proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ))) := by
    rw [hreidx (fun a => proj a (γ a) * ρ ^ (-(k_deg a : ℤ))),
      hreidx (fun a => proj a (γ₀ a) * ρ ^ (-(k_deg a : ℤ))),
      hreidx (fun a => proj a (γ a) * Y_fix a), sub_neg_eq_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hlhs_eq, hreidx (fun a => proj a (γ₀ a) * Y_fix a)]
  have hcoord : ∀ l : Fin s,
      -proj (a_ord l) (γ (a_ord l)) * (ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l)) +
        proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) ≤
      proj (a_ord l) (γ₀ (a_ord l)) * Y_fix (a_ord l) +
        (if l = l₀ then -(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))
         else if l₀ < l then proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) else 0) := fun l => by
    have hXY_ge : (1 / 2) * ρ ^ (-(k_deg (a_ord l) : ℤ)) ≤ ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l) := by
      linarith [hY_le_half (a_ord l)]
    have hXY_nn : 0 ≤ ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l) := le_trans (by positivity) hXY_ge
    rcases lt_trichotomy l l₀ with hlt | rfl | hgt
    · have hne : l ≠ l₀ := ne_of_lt hlt
      have hnotgt : ¬ l₀ < l := not_lt_of_gt hlt
      simp only [hne, ↓reduceIte, hnotgt, add_zero]
      rw [hprev l hlt]
      exact le_of_eq (by ring)
    · simp only [↓reduceIte]
      have hid : -proj (a_ord l) (γ (a_ord l)) * (ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l)) +
          proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) =
          -(proj (a_ord l) (γ (a_ord l)) - proj (a_ord l) (γ₀ (a_ord l))) *
            (ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l)) +
          proj (a_ord l) (γ₀ (a_ord l)) * Y_fix (a_ord l) := by ring
      rw [hid, neg_mul]
      have h1 : δ_gap l * ((1 / 2) * ρ ^ (-(k_deg (a_ord l) : ℤ))) ≤
          (proj (a_ord l) (γ (a_ord l)) - proj (a_ord l) (γ₀ (a_ord l))) *
            (ρ ^ (-(k_deg (a_ord l) : ℤ)) - Y_fix (a_ord l)) :=
        mul_le_mul (by linarith) hXY_ge (by positivity) (by linarith)
      have h1_ring : -(1 / 2) * δ_gap l * ρ ^ (-(k_deg (a_ord l) : ℤ)) =
          -(δ_gap l * ((1 / 2) * ρ ^ (-(k_deg (a_ord l) : ℤ)))) := by ring
      linarith
    · have hne : l ≠ l₀ := ne_of_gt hgt
      simp only [hne, ↓reduceIte, hgt]
      rw [neg_mul]
      linarith [mul_nonneg (hγ_nn (a_ord l)) hXY_nn, mul_nonneg (hγ₀_nn (a_ord l)) (hY_pos (a_ord l)).le]
  have hsum_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hcoord l
  have hsecond : ∑ l : Fin s, (if l = l₀ then -(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))
      else if l₀ < l then proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) else 0) =
      -(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
          proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l₀)]
    simp only [↓reduceIte]; congr 1
    have hstep1 : ∑ l ∈ Finset.univ \ {l₀},
        (if l = l₀ then -(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ))
         else if l₀ < l then proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) else 0) =
        ∑ l ∈ Finset.univ \ {l₀},
          if l₀ < l then proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)) else 0 :=
      Finset.sum_congr rfl fun l hl => by
        have hne : l ≠ l₀ := fun h => (Finset.mem_sdiff.mp hl).2 (Finset.mem_singleton.mpr h)
        simp only [hne, ↓reduceIte]
    rw [hstep1, ← Finset.sum_filter]
    congr 1
    ext l; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
  conv_rhs at hsum_le => rw [Finset.sum_add_distrib, hsecond]
  exact hsum_le

/-- Real fiber-sum identity `∑' γ, ∑ τ ∈ fiber(γ), ∏ a_r (τ r) = ∑' τ, ∏ a_r (τ r)`. -/
private lemma multi_scale_fiber_sum_real {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    {I : Type*} [Fintype I] (coord : I → Fin s)
    (supp : ∀ r : I, Set (Γ (coord r))) (a_r : ∀ r : I, Γ (coord r) → ℝ)
    (hzero : ∀ r μ, μ ∉ supp r → a_r r μ = 0)
    (hprod : Summable (fun τ : (∀ r : I, Γ (coord r)) => ∏ r : I, a_r r (τ r)))
    (hFfin : ∀ γ : ∀ a : Fin s, Γ a,
      {τ : (∀ r : I, Γ (coord r)) | (∀ r : I, τ r ∈ supp r) ∧
        (fun a : Fin s => ∑ r : I, if h : coord r = a then h ▸ τ r else 0) = γ}.Finite) :
    Summable (fun γ : ∀ a : Fin s, Γ a => ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, a_r r (τ r)) ∧
      (∑' γ : ∀ a : Fin s, Γ a, ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, a_r r (τ r)) =
        ∑' τ : (∀ r : I, Γ (coord r)), ∏ r : I, a_r r (τ r) := by
  let sumR : (∀ r : I, Γ (coord r)) → (∀ a : Fin s, Γ a) :=
    fun τ a => ∑ r : I, if h : coord r = a then h ▸ τ r else 0
  let ef := Equiv.sigmaFiberEquiv sumR
  have hsig : Summable (fun q : Σ γ, {τ // sumR τ = γ} => ∏ r : I, a_r r (q.2.1 r)) :=
    (ef.summable_iff).mpr hprod
  have hfib_eq : ∀ γ, ∑' q : {τ // sumR τ = γ}, (∏ r : I, a_r r (q.1 r)) =
      ∑ τ ∈ (hFfin γ).toFinset, ∏ r : I, a_r r (τ r) := fun γ => by
    let f_emb : ↥(hFfin γ).toFinset → {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} :=
      fun x => ⟨x.1, ((hFfin γ).mem_toFinset.mp x.2).2⟩
    have hf_inj : Function.Injective f_emb := fun _ _ h =>
      Subtype.ext (congrArg (fun p : {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} => p.1) h)
    let S_sub : Finset {τ : (∀ r : I, Γ (coord r)) // sumR τ = γ} :=
      (hFfin γ).toFinset.attach.map ⟨f_emb, hf_inj⟩
    rw [tsum_eq_sum (s := S_sub)]
    · rw [Finset.sum_map]
      exact Finset.sum_attach (hFfin γ).toFinset (fun τ => ∏ r : I, a_r r (τ r))
    · intro ⟨τ, hτ⟩ hnot
      have hex_out : ∃ r : I, τ r ∉ supp r := by
        by_contra hall
        exact hnot (Finset.mem_map.mpr ⟨⟨τ, (hFfin γ).mem_toFinset.mpr
          ⟨fun r => by by_contra hnr; exact hall ⟨r, hnr⟩, hτ⟩⟩, Finset.mem_attach _ _, rfl⟩)
      rcases hex_out with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (hzero r₀ (τ r₀) hr₀)
  refine ⟨hsig.sigma.congr hfib_eq, ?_⟩
  have hsig_eq : (fun c : Σ γ, {τ // sumR τ = γ} => ∏ r : I, a_r r (ef c r)) =
      (fun c : Σ γ, {τ // sumR τ = γ} => ∏ r : I, a_r r (c.2.1 r)) := funext fun ⟨_, ⟨_, _⟩⟩ => rfl
  rw [← ef.tsum_eq, hsig_eq, hsig.tsum_sigma]
  exact tsum_congr fun γ => (hfib_eq γ).symm

/-- Covering a nonnegative tail `tsum` over `S \ {a₀}` by `s` lexicographic gap classes. -/
private lemma multi_scale_sum_over_classes {s : ℕ} {ι : Type*}
    (S : Set ι) (a₀ : ι) (classOf : ι → Fin s → Prop) (g : ι → ℝ) (B : Fin s → ℝ)
    (hg_nn : ∀ i, 0 ≤ g i) (hg_sum : Summable g)
    (hlex : ∀ i ∈ S, i ≠ a₀ → ∃ l₀ : Fin s, classOf i l₀)
    (hcls_bd : ∀ l₀ : Fin s, (∑' i, if classOf i l₀ then g i else 0) ≤ B l₀) :
    (∑' i, if i ∈ S ∧ i ≠ a₀ then g i else 0) ≤ ∑ l₀ : Fin s, B l₀ := by
  have hite_nn : ∀ (P : Prop) [Decidable P] (i : ι), 0 ≤ if P then g i else 0 := fun P _ i => by
    split_ifs
    · exact hg_nn i
    · exact le_rfl
  have hcover : ∀ i, (if i ∈ S ∧ i ≠ a₀ then g i else 0) ≤ ∑ l₀ : Fin s, if classOf i l₀ then g i else 0 := fun i => by
    split_ifs with h
    · obtain ⟨l₀, hcls⟩ := hlex i h.1 h.2
      have hle := Finset.single_le_sum (f := fun l : Fin s => if classOf i l then g i else 0)
        (fun l _ => hite_nn _ i) (Finset.mem_univ l₀)
      simpa [hcls] using hle
    · exact Finset.sum_nonneg fun l _ => hite_nn _ i
  have hsum_cls : ∀ l₀ : Fin s, Summable (fun i => if classOf i l₀ then g i else 0) := fun l₀ =>
    Summable.of_nonneg_of_le (fun i => hite_nn _ i)
      (fun i => by
        split_ifs
        · exact le_rfl
        · exact hg_nn i)
      hg_sum
  have hsum_lhs : Summable (fun i => if i ∈ S ∧ i ≠ a₀ then g i else 0) :=
    Summable.of_nonneg_of_le (fun i => hite_nn _ i) hcover (summable_sum fun l₀ _ => hsum_cls l₀)
  have htsum := Summable.tsum_le_tsum hcover hsum_lhs (summable_sum fun l₀ _ => hsum_cls l₀)
  rw [Summable.tsum_finsetSum fun l₀ _ => hsum_cls l₀] at htsum
  exact le_trans htsum (Finset.sum_le_sum fun l₀ (_ : l₀ ∈ Finset.univ) => hcls_bd l₀)

private lemma germ_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) :
    (∑ i ∈ S, (↑(f i) : GermOneMinus)) = (↑(fun t => ∑ i ∈ S, f i t) : GermOneMinus) := by
  induction S using Finset.induction with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]; rfl

private lemma germ_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) :
    (∏ i ∈ S, (↑(f i) : GermOneMinus)) = (↑(fun t => ∏ i ∈ S, f i t) : GermOneMinus) := by
  induction S using Finset.induction with
  | empty => rfl
  | insert a S ha ih => rw [Finset.prod_insert ha, ih]; simp_rw [Finset.prod_insert ha]; rfl

private lemma differentiableWithinAt_finset_prod {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) {U : Set ℂ} {w : ℂ}
    (hf : ∀ i ∈ S, DifferentiableWithinAt ℂ (f i) U w) :
    DifferentiableWithinAt ℂ (fun z => ∏ i ∈ S, f i z) U w := by
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const 1
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Splitting the leading term `a₀` out of a zero-sum absolutely convergent `tsum` and dividing by `‖expW a₀‖`. -/
private lemma multi_scale_split_leading_term {ι : Type*} (S : Set ι) (a₀ : ι)
    (expW rep : ι → ℂ)
    (hsum_norm : Summable fun i => ‖expW i * rep i‖)
    (hzero_sum : ∑' i, expW i * rep i = 0)
    (hoff : ∀ i, i ∉ S → rep i = 0)
    (hexp0_pos : 0 < ‖expW a₀‖) :
    ‖rep a₀‖ ≤ ∑' i, if i ∈ S ∧ i ≠ a₀ then ‖expW i * rep i‖ / ‖expW a₀‖ else 0 := by
  have hsplit : expW a₀ * rep a₀ + ∑' i, (if i = a₀ then 0 else expW i * rep i) = 0 := by
    have h1 : (fun i => expW i * rep i) =
        (fun i => (if i = a₀ then expW i * rep i else 0) + (if i = a₀ then 0 else expW i * rep i)) := by
      ext i; by_cases h : i = a₀ <;> simp [h]
    have hs1 : Summable (fun i => if i = a₀ then expW i * rep i else 0) :=
      summable_of_ne_finset_zero (s := {a₀}) fun i hi => by simp [Finset.notMem_singleton.mp hi]
    have hs2 : Summable (fun i => if i = a₀ then 0 else expW i * rep i) :=
      Summable.of_norm_bounded hsum_norm fun i => by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
    conv_rhs => rw [← hzero_sum, h1, Summable.tsum_add hs1 hs2]
    congr 1
    rw [tsum_eq_single a₀]
    · simp
    · intro i hi; simp [hi]
  have hlead_le : ‖expW a₀‖ * ‖rep a₀‖ ≤ ∑' i, (if i = a₀ then 0 else ‖expW i * rep i‖) := by
    have hneg : expW a₀ * rep a₀ = -(∑' i, if i = a₀ then 0 else expW i * rep i) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [← norm_mul, hneg, norm_neg]
    have hs2 : Summable (fun i => ‖if i = a₀ then (0 : ℂ) else expW i * rep i‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun i => by
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl)
        hsum_norm
    exact le_trans (norm_tsum_le_tsum_norm hs2) (le_of_eq (tsum_congr fun i => by by_cases h : i = a₀ <;> simp [h]))
  have h1 := (le_div_iff₀' hexp0_pos).mpr hlead_le
  rw [div_eq_inv_mul, ← tsum_mul_left] at h1
  refine le_trans h1 (le_of_eq (tsum_congr fun i => ?_))
  by_cases hne : i = a₀
  · simp [hne]
  · by_cases hsup : i ∈ S
    · simp [hsup, hne, div_eq_inv_mul]
    · simp [hsup, hne, hoff i hsup]

/-- Multiplying single-factor representative bounds across `I` and collecting `exp(∑ proj * Y_fix)` and `ρ^(-N_pow)`. -/
private lemma multi_scale_prod_rep_bound {s M D_max N_pow : ℕ}
    {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    {I : Type*} [Fintype I] (coord : I → Fin s)
    (proj : ∀ a : Fin s, Γ a → ℝ) (Y_fix : Fin s → ℝ)
    (hproj_sum : ∀ a (S : Finset I) (g : I → Γ a), proj a (∑ r ∈ S, g r) = ∑ r ∈ S, proj a (g r))
    (hproj_zero : ∀ a, proj a 0 = 0)
    {C_all ρ : ℝ} (hC_all : 1 ≤ C_all) (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hcard : Fintype.card I ≤ D_max)
    (hNpow : (D_max : ℝ) * C_all * (M : ℝ) ≤ (N_pow : ℝ))
    (γ : ∀ a : Fin s, Γ a) (τ : ∀ r : I, Γ (coord r))
    (hγ_eq : ∀ a : Fin s, γ a = ∑ r : I, if h : coord r = a then h ▸ τ r else 0)
    (rep_r : I → ℂ) (expA_r : I → ℝ)
    (hexpA_pos : ∀ r, 0 < expA_r r)
    (hrep_factor : ∀ r : I, ‖rep_r r‖ ≤
      (C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) * Real.exp (proj (coord r) (τ r) * Y_fix (coord r)) * expA_r r) :
    ‖∏ r : I, rep_r r‖ ≤
      ((C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))) *
        Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a) * ∏ r : I, expA_r r := by
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one hC_all
  rw [norm_prod]
  have hpm : ∏ r : I, ‖rep_r r‖ ≤
      ∏ r : I, ((C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) *
        Real.exp (proj (coord r) (τ r) * Y_fix (coord r)) * expA_r r) := by
    have hind : ∀ S : Finset I,
        ∏ r ∈ S, ‖rep_r r‖ ≤
          ∏ r ∈ S, ((C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) *
            Real.exp (proj (coord r) (τ r) * Y_fix (coord r)) * expA_r r) := by
      intro S; induction S using Finset.induction with
      | empty => simp
      | insert r S hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr]
        exact mul_le_mul (hrep_factor r) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (le_trans (norm_nonneg _) (hrep_factor r))
    exact hind Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum] at hpm
  have hsum_Y : ∑ r : I, proj (coord r) (τ r) * Y_fix (coord r) = ∑ a : Fin s, proj a (γ a) * Y_fix a := by
    have h1 : ∀ a : Fin s, proj a (γ a) * Y_fix a =
        ∑ r : I, if h : coord r = a then proj a (h ▸ τ r) * Y_fix a else 0 := fun a => by
      rw [hγ_eq a, hproj_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by
        by_cases h : coord r = a
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, hproj_zero, zero_mul]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (coord r) (fun b _ hba => by simp [Ne.symm hba]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [hsum_Y] at hpm
  have hC_pow : (C_all * 2 ^ C_all) ^ Fintype.card I ≤ (C_all * 2 ^ C_all) ^ D_max :=
    pow_le_pow_right₀ (by have : (1 : ℝ) ≤ (2 : ℝ) ^ C_all := Real.one_le_rpow one_le_two (by linarith); nlinarith) hcard
  have hρ_pow : (ρ ^ (-(C_all * (M : ℝ)))) ^ Fintype.card I ≤ ρ ^ (-(N_pow : ℤ)) := by
    rw [← Real.rpow_natCast (ρ ^ (-(C_all * (M : ℝ)))), ← Real.rpow_mul hρ0.le, ← Real.rpow_intCast ρ]
    refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ_lt1.le ?_
    push_cast
    have hc : (Fintype.card I : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hcard
    have hmul_le : (C_all * (M : ℝ)) * (Fintype.card I : ℝ) ≤ (D_max : ℝ) * C_all * (M : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ C_all * (M : ℝ) by positivity)
      linarith [show (C_all * (M : ℝ)) * (D_max : ℝ) = (D_max : ℝ) * C_all * (M : ℝ) by ring]
    linarith [hNpow, hmul_le,
      show -(C_all * (M : ℝ)) * (Fintype.card I : ℝ) = -((C_all * (M : ℝ)) * (Fintype.card I : ℝ)) by ring]
  have hmul_const : (C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) ^ Fintype.card I ≤
      (C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ)) := by
    rw [mul_pow]; exact mul_le_mul hC_pow hρ_pow (by positivity) (by positivity)
  exact le_trans hpm (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_const (Real.exp_pos _).le)
    (Finset.prod_nonneg fun r _ => (hexpA_pos r).le))

private lemma mul_div_mul_le_div {k M B C : ℝ} (hkM : k ≤ M) (hM : 0 < M)
    (hB : 0 ≤ B) (hC : 0 < C) : k * (B / (C * M)) ≤ B / C := by
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hC hM) hC]
  have h1 := mul_le_mul_of_nonneg_right hkM (mul_nonneg hB hC.le)
  linarith [show k * B * C = k * (B * C) by ring, show B * (C * M) = M * (B * C) by ring]

private lemma finset_prod_pow_eq_sigma_prod {ι M : Type*} [CommMonoid M]
    (m : ι →₀ ℕ) (g : ι → M) :
    ∏ p ∈ m.support, g p ^ m p = ∏ r : (Σ p : m.support, Fin (m p.1)), g r.1.1 := by
  rw [Fintype.prod_sigma]
  have h1 : ∀ p : m.support, ∏ _ : Fin (m p.1), g p.1 = g p.1 ^ m p.1 := fun p => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  exact (Finset.prod_coe_sort m.support fun p => g p ^ m p).symm

private lemma multi_scale_hw_pow_in {M k_a : ℕ} {R_dom r_all η_all c_all θ_all : ℝ} {w : ℂ}
    (hM_pos : 0 < M) (hka_pos : 0 < k_a) (hka_leM : k_a ≤ M)
    (hR_dom_ge1 : 1 ≤ R_dom) (hr_all_le1 : r_all ≤ 1 / 2) (hr_all_leR : r_all ≤ (R_dom + 1)⁻¹)
    (hη_all_pos : 0 < η_all) (hc_all_pos : 0 < c_all)
    (hθ_pi : θ_all ≤ Real.pi / (6 * (M : ℝ)))
    (hθ_η : θ_all ≤ η_all / (2 * (M : ℝ)))
    (hθ_c : θ_all ≤ c_all / (4 * (M : ℝ)))
    (hw : w ∈ openSector 0 r_all θ_all) :
    R_dom < ‖w ^ (-(k_a : ℤ))‖ ∧ |Complex.arg (w ^ (-(k_a : ℤ)))| < min η_all (min (Real.pi / 6) (c_all / 4)) := by
  have hw_pos : 0 < ‖w‖ := hw.1
  have hw_lt1 : ‖w‖ < 1 := lt_of_lt_of_le hw.2.1 (le_trans hr_all_le1 (by norm_num))
  have hw_ltR : ‖w‖ < (R_dom + 1)⁻¹ := lt_of_lt_of_le hw.2.1 hr_all_leR
  have hka_posR : (0 : ℝ) < (k_a : ℝ) := Nat.cast_pos.mpr hka_pos
  have hka_leMR : (k_a : ℝ) ≤ (M : ℝ) := by exact_mod_cast hka_leM
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  constructor
  · rw [norm_zpow, zpow_neg, zpow_natCast]
    have hpow_le : ‖w‖ ^ k_a ≤ ‖w‖ := by
      simpa [pow_one] using pow_le_pow_of_le_one hw_pos.le hw_lt1.le hka_pos
    have hlt : ‖w‖ ^ k_a < (R_dom + 1)⁻¹ := lt_of_le_of_lt hpow_le hw_ltR
    have hinv2 : R_dom + 1 < (‖w‖ ^ k_a)⁻¹ := by
      rw [lt_inv_comm₀ (by linarith : (0 : ℝ) < R_dom + 1) (pow_pos hw_pos _)]; exact hlt
    linarith
  · rw [← Complex.exp_log (norm_pos_iff.mp hw_pos), ← Complex.exp_int_mul, Complex.arg_exp]
    have him : (((-(k_a : ℤ) : ℤ) : ℂ) * Complex.log w).im = -(k_a : ℝ) * Complex.arg w := by
      simp [Complex.log_im]
    rw [him]
    have hbound_k : ∀ {B : ℝ}, 0 < B → |Complex.arg w| < B / (M : ℝ) → (k_a : ℝ) * |Complex.arg w| < B := fun {B} hB hlt => by
      have h1 := mul_lt_mul_of_pos_left hlt hka_posR
      have h2 : (k_a : ℝ) * (B / (M : ℝ)) ≤ B := by
        rw [mul_div_assoc', div_le_iff₀ hM_posR]
        have hmul := mul_le_mul_of_nonneg_right hka_leMR hB.le
        linarith [show B * (M : ℝ) = (M : ℝ) * B by ring]
      linarith
    have hlt_pi6 : |-(k_a : ℝ) * Complex.arg w| < Real.pi / 6 := by
      rw [abs_mul, abs_neg, abs_of_pos hka_posR]
      exact hbound_k (by positivity) (by
        have := lt_of_lt_of_le hw.2.2 hθ_pi
        rwa [show Real.pi / (6 * (M : ℝ)) = (Real.pi / 6) / (M : ℝ) by ring] at this)
    rw [(toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
      ⟨by linarith [(abs_lt.mp hlt_pi6).1, Real.pi_pos], by linarith [(abs_lt.mp hlt_pi6).2, Real.pi_pos]⟩]
    refine lt_min ?_ (lt_min hlt_pi6 ?_)
    · rw [abs_mul, abs_neg, abs_of_pos hka_posR]
      have hlt_η : (k_a : ℝ) * |Complex.arg w| < η_all / 2 := hbound_k (by positivity) (by
        have := lt_of_lt_of_le hw.2.2 hθ_η
        rwa [show η_all / (2 * (M : ℝ)) = (η_all / 2) / (M : ℝ) by ring] at this)
      linarith
    · rw [abs_mul, abs_neg, abs_of_pos hka_posR]
      exact hbound_k (by positivity) (by
        have := lt_of_lt_of_le hw.2.2 hθ_c
        rwa [show c_all / (4 * (M : ℝ)) = (c_all / 4) / (M : ℝ) by ring] at this)

private lemma multi_scale_pow_t_match {M d k_a : ℕ} (hM_pos : 0 < M) (hd : 3 ≤ d)
    (hkm_nat : k_a * (d - 1) = M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_a : ℤ))) =
      ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ) := by
  have hl : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht0 ht1)
  have hM_p : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hd_p : (0 : ℝ) < (d : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hkm : (k_a : ℝ) * ((d : ℝ) - 1) = (M : ℝ) := by
    have hcast : ((k_a * (d - 1) : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hkm_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast; exact hcast
  rw [← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_mul hl.le]
  congr 1; congr 1; push_cast
  rw [show ((1 : ℝ) / (M : ℝ)) * -(k_a : ℝ) = -((k_a : ℝ) / (M : ℝ)) by ring,
    show -(1 : ℝ) / ((d : ℝ) - 1) = -((1 : ℝ) / ((d : ℝ) - 1)) by ring]
  congr 1
  rw [div_eq_div_iff hM_p.ne' hd_p.ne', one_mul]
  exact hkm

private lemma multi_scale_exp_t_match {M : ℕ} (hM_pos : 0 < M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M)) = (t : ℂ) := by
  have hl : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht0 ht1)
  have hM_p : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hl.le,
    one_div_mul_cancel hM_p.ne', Real.rpow_one, ← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log ht0]

private lemma multi_scale_poly_eval_bound {α : Type*} {M : ℕ}
    (P_supp : Finset α) (Q : α → Polynomial ℂ) {m : α} (hm : m ∈ P_supp) {w : ℂ} (hw1 : ‖w‖ ≤ 1) :
    ‖(Q m).eval (Complex.exp (-(w ^ M)))‖ ≤
      1 + ∑ m' ∈ P_supp, ∑ j ∈ (Q m').support, ‖(Q m').coeff j‖ * (Real.exp 1) ^ j := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hnorm_e : ‖Complex.exp (-(w ^ M))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (-(w ^ M)).re ≤ ‖-(w ^ M)‖ := Complex.re_le_norm _
      _ = ‖w‖ ^ M := by rw [norm_neg, norm_pow]
      _ ≤ 1 := by simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg w) hw1 M
  have h1 : ‖∑ j ∈ (Q m).support, (Q m).coeff j * (Complex.exp (-(w ^ M))) ^ j‖ ≤
      ∑ j ∈ (Q m).support, ‖(Q m).coeff j‖ * (Real.exp 1) ^ j := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_e j) (norm_nonneg _)
  have h2 := Finset.single_le_sum (f := fun m' => ∑ j ∈ (Q m').support, ‖(Q m').coeff j‖ * (Real.exp 1) ^ j)
    (fun m' _ => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos 1).le j)) hm
  linarith

/-- Fixed-`ρ` tail bound combining leading-term splitting, fiberwise product bounds, and `s`-class cover. -/
private lemma multi_scale_rho_tail_bound {s M D_max N_pow : ℕ}
    {α : Type*} (P_supp : Finset α)
    {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    (I_m : α → Type*) [∀ m, Fintype (I_m m)]
    (coord : ∀ m, I_m m → Fin s)
    (supp_r : ∀ m (r : I_m m), Set (Γ (coord m r)))
    (hFfin : ∀ (m : α) (γ : ∀ a : Fin s, Γ a),
      {τ : (∀ r : I_m m, Γ (coord m r)) | (∀ r : I_m m, τ r ∈ supp_r m r) ∧
        (fun a : Fin s => ∑ r : I_m m, if h : coord m r = a then h ▸ τ r else 0) = γ}.Finite)
    (a_ord : Fin s ≃ Fin s) (k_deg : Fin s → ℕ)
    (proj : ∀ a : Fin s, Γ a → ℝ) (Y_fix δ_gap : Fin s → ℝ)
    (hproj_sum : ∀ m a (S : Finset (I_m m)) (g : I_m m → Γ a), proj a (∑ r ∈ S, g r) = ∑ r ∈ S, proj a (g r))
    (hproj_zero : ∀ a, proj a 0 = 0)
    (SP_supp : Set (∀ a : Fin s, Γ a)) (γ₀ : ∀ a : Fin s, Γ a)
    (expW rep_P : (∀ a : Fin s, Γ a) → ℂ)
    (poly_m : α → ℂ) (rep_r : ∀ m (r : I_m m), Γ (coord m r) → ℂ)
    (expA_r : ∀ m (r : I_m m), Γ (coord m r) → ℝ)
    {C_all C_poly C_Y0 C_sum C_tail_base ρ : ℝ}
    (hC_all : 1 ≤ C_all) (hC_poly_pos : 0 < C_poly) (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hY_pos : ∀ a, 0 < Y_fix a) (hY_le_half : ∀ a, Y_fix a ≤ (1 / 2) * ρ ^ (-(k_deg a : ℤ)))
    (hδ_gap_pos : ∀ l : Fin s, 0 < δ_gap l)
    (hCY0_eq : C_Y0 = Real.exp (∑ a : Fin s, proj a (γ₀ a) * Y_fix a))
    (hCtail_eq : C_tail_base = C_poly * (C_all * 2 ^ C_all) ^ D_max * C_Y0 * C_sum)
    (hNpow : (D_max : ℝ) * C_all * (M : ℝ) ≤ (N_pow : ℝ))
    (hI_card : ∀ m ∈ P_supp, Fintype.card (I_m m) ≤ D_max)
    (hexpA_pos : ∀ m r μ, 0 < expA_r m r μ)
    (hpoly_bd : ∀ m ∈ P_supp, ‖poly_m m‖ ≤ C_poly)
    (hprod_expA : ∀ m ∈ P_supp, Summable (fun τ : (∀ r : I_m m, Γ (coord m r)) =>
      ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0))
    (hsum_le_C : (∑ m ∈ P_supp, ∑' τ : (∀ r : I_m m, Γ (coord m r)),
      ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0) ≤ C_sum)
    (hrep_P_eq : ∀ γ, rep_P γ = ∑ m ∈ P_supp, poly_m m * ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_r m r (τ r))
    (hexpW_norm : ∀ γ, ‖expW γ‖ = Real.exp (-∑ a : Fin s, proj a (γ a) * ρ ^ (-(k_deg a : ℤ))))
    (hproj_nn_supp : ∀ γ ∈ SP_supp, ∀ a : Fin s, 0 ≤ proj a (γ a))
    (hγ₀_sup : γ₀ ∈ SP_supp)
    (hlex : ∀ γ ∈ SP_supp, γ ≠ γ₀ → ∃ l₀ : Fin s,
      (∀ l : Fin s, l < l₀ → γ (a_ord l) = γ₀ (a_ord l)) ∧
      proj (a_ord l₀) (γ₀ (a_ord l₀)) + δ_gap l₀ ≤ proj (a_ord l₀) (γ (a_ord l₀)))
    (hsum_norm_γ : Summable (fun γ => ‖expW γ * rep_P γ‖))
    (hzero_sum : ∑' γ, expW γ * rep_P γ = 0)
    (hrepP_off : ∀ γ, γ ∉ SP_supp → rep_P γ = 0)
    (hrep_factor : ∀ m ∈ P_supp, ∀ r : I_m m, ∀ μ ∈ supp_r m r,
      ‖rep_r m r μ‖ ≤ (C_all * 2 ^ C_all * ρ ^ (-(C_all * (M : ℝ)))) *
        Real.exp (proj (coord m r) μ * Y_fix (coord m r)) * expA_r m r μ) :
    ‖rep_P γ₀‖ ≤ C_tail_base * ρ ^ (-(N_pow : ℤ)) *
      ∑ l₀ : Fin s, Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
          proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ))) := by
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one hC_all
  have hCY0_pos : 0 < C_Y0 := by rw [hCY0_eq]; exact Real.exp_pos _
  have hexp0_pos : 0 < ‖expW γ₀‖ := by rw [hexpW_norm γ₀]; exact Real.exp_pos _
  have hite_exp_nn : ∀ m r μ, 0 ≤ if μ ∈ supp_r m r then expA_r m r μ else 0 := fun m r μ => by
    split_ifs
    · exact (hexpA_pos m r μ).le
    · exact le_rfl
  have hdiv_le := multi_scale_split_leading_term SP_supp γ₀ expW rep_P hsum_norm_γ hzero_sum hrepP_off hexp0_pos
  let classOf : (∀ a : Fin s, Γ a) → Fin s → Prop := fun γ l₀ =>
    γ ∈ SP_supp ∧ (∀ l : Fin s, l < l₀ → γ (a_ord l) = γ₀ (a_ord l)) ∧
    proj (a_ord l₀) (γ₀ (a_ord l₀)) + δ_gap l₀ ≤ proj (a_ord l₀) (γ (a_ord l₀))
  let E_l : Fin s → ℝ := fun l₀ =>
    Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l),
        proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ)))
  have hτ_class_bd : ∀ (l₀ : Fin s) (m : α), m ∈ P_supp →
      ∀ (γ : ∀ a : Fin s, Γ a), classOf γ l₀ →
      ∀ τ ∈ (hFfin m γ).toFinset,
        ‖expW γ‖ / ‖expW γ₀‖ * ‖∏ r : I_m m, rep_r m r (τ r)‖ ≤
          ((C_all * 2 ^ C_all) ^ D_max * C_Y0 * ρ ^ (-(N_pow : ℤ)) * E_l l₀) *
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := fun l₀ m hm γ hcls τ hτ => by
    have hτm := (hFfin m γ).mem_toFinset.mp hτ
    have hprod_rep : ‖∏ r : I_m m, rep_r m r (τ r)‖ ≤
        ((C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))) *
          Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a) *
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := by
      have hprod_ite : ∏ r : I_m m, expA_r m r (τ r) =
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 :=
        Finset.prod_congr rfl fun r _ => by simp only [hτm.1 r, ↓reduceIte]
      rw [← hprod_ite]
      exact multi_scale_prod_rep_bound (Γ := Γ) (I := I_m m) (coord m) proj Y_fix
        (hproj_sum m) hproj_zero hC_all hρ0 hρ_lt1 (hI_card m hm) hNpow
        γ τ (fun a => (congrFun hτm.2 a).symm)
        (fun r => rep_r m r (τ r)) (fun r => expA_r m r (τ r))
        (fun r => hexpA_pos m r (τ r)) (fun r => hrep_factor m hm r (τ r) (hτm.1 r))
    have hexp_ratio : ‖expW γ‖ / ‖expW γ₀‖ * Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a) ≤ C_Y0 * E_l l₀ := by
      rw [hexpW_norm γ, hexpW_norm γ₀, hCY0_eq]
      exact multi_scale_exp_ratio_bound a_ord k_deg proj Y_fix δ_gap γ γ₀ hρ0 (hδ_gap_pos l₀) hY_pos hY_le_half
        hcls.2.1 hcls.2.2 (hproj_nn_supp γ hcls.1) (hproj_nn_supp γ₀ hγ₀_sup)
    have hmul := mul_le_mul_of_nonneg_left hprod_rep (div_nonneg (norm_nonneg (expW γ)) hexp0_pos.le)
    have hrearr := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_ratio (by positivity : 0 ≤ (C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))))
      (Finset.prod_nonneg (s := (Finset.univ : Finset (I_m m))) fun r _ => hite_exp_nn m r (τ r))
    calc ‖expW γ‖ / ‖expW γ₀‖ * ‖∏ r : I_m m, rep_r m r (τ r)‖
        ≤ ‖expW γ‖ / ‖expW γ₀‖ * (((C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))) *
            Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a) *
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0) := hmul
      _ = ((C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))) *
            (‖expW γ‖ / ‖expW γ₀‖ * Real.exp (∑ a : Fin s, proj a (γ a) * Y_fix a)) *
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := by ring
      _ ≤ ((C_all * 2 ^ C_all) ^ D_max * ρ ^ (-(N_pow : ℤ))) * (C_Y0 * E_l l₀) *
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := hrearr
      _ = ((C_all * 2 ^ C_all) ^ D_max * C_Y0 * ρ ^ (-(N_pow : ℤ)) * E_l l₀) *
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := by ring
  have hcls_term_nn : ∀ (P_prop : Prop) [Decidable P_prop] (γ : ∀ a : Fin s, Γ a),
      0 ≤ if P_prop then ‖expW γ * rep_P γ‖ / ‖expW γ₀‖ else 0 := fun P_prop _ γ => by
    split_ifs
    · exact div_nonneg (norm_nonneg _) hexp0_pos.le
    · exact le_rfl
  have hclass_sum : ∀ l₀ : Fin s,
      (∑' γ : ∀ a : Fin s, Γ a, if classOf γ l₀ then ‖expW γ * rep_P γ‖ / ‖expW γ₀‖ else 0) ≤
        C_tail_base * ρ ^ (-(N_pow : ℤ)) * E_l l₀ := fun l₀ => by
    have hγ_le : ∀ γ : ∀ a : Fin s, Γ a,
        (if classOf γ l₀ then ‖expW γ * rep_P γ‖ / ‖expW γ₀‖ else 0) ≤
        (C_poly * (C_all * 2 ^ C_all) ^ D_max * C_Y0 * ρ ^ (-(N_pow : ℤ)) * E_l l₀) *
          ∑ m ∈ P_supp, ∑ τ ∈ (hFfin m γ).toFinset,
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := fun γ => by
      split_ifs with hcls
      · rw [norm_mul, mul_div_right_comm, hrep_P_eq γ]
        have htri : ‖∑ m ∈ P_supp, poly_m m * ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_r m r (τ r)‖ ≤
            ∑ m ∈ P_supp, C_poly * ∑ τ ∈ (hFfin m γ).toFinset, ‖∏ r : I_m m, rep_r m r (τ r)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          rw [norm_mul]
          exact mul_le_mul (hpoly_bd m hm) (norm_sum_le _ _) (norm_nonneg _) hC_poly_pos.le
        have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg (norm_nonneg (expW γ)) hexp0_pos.le)
        rw [Finset.mul_sum] at hmul
        refine le_trans hmul ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← mul_assoc, mul_comm (‖expW γ‖ / ‖expW γ₀‖) C_poly, mul_assoc, Finset.mul_sum]
        have hstep := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ => hτ_class_bd l₀ m hm γ hcls τ hτ) hC_poly_pos.le
        conv_rhs at hstep => rw [← Finset.mul_sum]
        exact le_trans hstep (le_of_eq (by ring))
      · exact mul_nonneg (by dsimp [E_l]; positivity) (Finset.sum_nonneg fun m _ =>
          Finset.sum_nonneg fun τ _ => Finset.prod_nonneg fun r _ => hite_exp_nn m r (τ r))
    have hfib_sum : ∀ m ∈ P_supp,
        Summable (fun γ : ∀ a : Fin s, Γ a => ∑ τ ∈ (hFfin m γ).toFinset,
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0) ∧
        (∑' γ : ∀ a : Fin s, Γ a, ∑ τ ∈ (hFfin m γ).toFinset,
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0) =
        ∑' τ : (∀ r : I_m m, Γ (coord m r)),
          ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0 := fun m hm =>
      multi_scale_fiber_sum_real (Γ := Γ) (I := I_m m) (coord m) (supp_r m)
        (fun r μ => if μ ∈ supp_r m r then expA_r m r μ else 0)
        (fun r μ hμ => by simp only [hμ, ↓reduceIte])
        (hprod_expA m hm) (hFfin m)
    have hrhs_sum : Summable (fun γ : ∀ a : Fin s, Γ a =>
        (C_poly * (C_all * 2 ^ C_all) ^ D_max * C_Y0 * ρ ^ (-(N_pow : ℤ)) * E_l l₀) *
          ∑ m ∈ P_supp, ∑ τ ∈ (hFfin m γ).toFinset,
            ∏ r : I_m m, if τ r ∈ supp_r m r then expA_r m r (τ r) else 0) :=
      (summable_sum fun m hm => (hfib_sum m hm).1).mul_left _
    have hlhs_sum : Summable (fun γ : ∀ a : Fin s, Γ a =>
        if classOf γ l₀ then ‖expW γ * rep_P γ‖ / ‖expW γ₀‖ else 0) :=
      Summable.of_nonneg_of_le (fun γ => hcls_term_nn _ γ) hγ_le hrhs_sum
    have hle_tsum := Summable.tsum_le_tsum hγ_le hlhs_sum hrhs_sum
    rw [tsum_mul_left, Summable.tsum_finsetSum fun m hm => (hfib_sum m hm).1,
      Finset.sum_congr rfl fun m hm => (hfib_sum m hm).2] at hle_tsum
    have hfin := mul_le_mul_of_nonneg_left hsum_le_C (by dsimp [E_l]; positivity :
      0 ≤ C_poly * (C_all * 2 ^ C_all) ^ D_max * C_Y0 * ρ ^ (-(N_pow : ℤ)) * E_l l₀)
    exact le_trans hle_tsum (le_trans hfin (le_of_eq (by rw [hCtail_eq]; ring)))
  have hcov_le := multi_scale_sum_over_classes SP_supp γ₀ classOf
    (fun γ => ‖expW γ * rep_P γ‖ / ‖expW γ₀‖)
    (fun l₀ => C_tail_base * ρ ^ (-(N_pow : ℤ)) * E_l l₀)
    (fun γ => div_nonneg (norm_nonneg (expW γ * rep_P γ)) hexp0_pos.le)
    (hsum_norm_γ.div_const ‖expW γ₀‖)
    (fun γ hγ hne => by obtain ⟨l₀, hl_prev, hl_gap⟩ := hlex γ hγ hne; exact ⟨l₀, hγ, hl_prev, hl_gap⟩)
    (fun l₀ => le_of_eq_of_le (tsum_congr fun γ => by split_ifs <;> rfl) (hclass_sum l₀))
  rw [← Finset.mul_sum] at hcov_le
  exact le_trans hdiv_le hcov_le

/-- Step 4 helper: analytic vanishing `G_P = 0` and joint rate expansion `∑' γ, expW γ w * rep_P γ w = 0`. -/
private lemma multi_scale_GP_zero_and_tsum {s M : ℕ} (hM_pos : 0 < M)
    (ds : Fin s → {d : ℕ // 3 ≤ d}) (sys : ∀ a : Fin s, RateExpansionSystem (ds a).val)
    (k_deg : Fin s → ℕ) (hk_spec : ∀ a, 0 < k_deg a ∧ k_deg a ≤ M ∧ k_deg a * ((ds a).val - 1) = M)
    (f : Fin s → ℕ → GermOneMinus) (F : ∀ a : Fin s, ℕ → HahnSeries (sys a).Γ (sys a).Ld)
    (P : MvPolynomial (Fin s × ℕ) ℂ[X])
    (hP_eval0 : MvPolynomial.eval₂ polyToGermOneMinus (fun p : Fin s × ℕ => f p.1 p.2) P = 0)
    (R_v η_v A_v : Fin s × ℕ → ℝ) (g_v : Fin s × ℕ → ℂ → ℂ)
    (rep_v : ∀ p : Fin s × ℕ, (sys p.1).Γ → ℂ → ℂ)
    (hsum_v : ∀ p : Fin s × ℕ, Summable (fun γ : (sys p.1).Γ =>
      if γ ∈ (F p.1 p.2).support then Real.exp (-A_v p * ‖(sys p.1).val γ‖) else 0))
    (hzero_v : ∀ (p : Fin s × ℕ) (γ : (sys p.1).Γ), γ ∉ (F p.1 p.2).support → ∀ z : ℂ, rep_v p γ z = 0)
    (hdg_v : ∀ (p : Fin s × ℕ) (z : ℂ), R_v p < ‖z‖ → |Complex.arg z| < η_v p → DifferentiableAt ℂ (g_v p) z)
    (hfg_v : ∀ p : Fin s × ℕ, f p.1 p.2 = (↑(fun t : ℝ => g_v p ((((-Real.log t) ^ (-(1 : ℝ) / (((ds p.1).val : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus))
    (hgsum_v : ∀ (p : Fin s × ℕ) (z : ℂ), R_v p < ‖z‖ → |Complex.arg z| < η_v p →
      Summable (fun γ : (sys p.1).Γ => Complex.exp (-((sys p.1).val γ) * z) * rep_v p γ z) ∧
      g_v p z = ∑' γ : (sys p.1).Γ, Complex.exp (-((sys p.1).val γ) * z) * rep_v p γ z)
    {R_all C_all η_all R_dom r_all θ_all : ℝ}
    (hR_dom_R : R_all ≤ R_dom) (hr_all_pos : 0 < r_all) (hθ_all_pos : 0 < θ_all) (hθ_all_lt_pi : θ_all < Real.pi)
    (hR_le : ∀ p ∈ P.vars, R_v p ≤ R_all) (hη_le : ∀ p ∈ P.vars, η_all ≤ η_v p)
    (hw_pow_in : ∀ a {w : ℂ}, w ∈ openSector 0 r_all θ_all → R_dom < ‖w ^ (-(k_deg a : ℤ))‖ ∧ |Complex.arg (w ^ (-(k_deg a : ℤ)))| < η_all)
    (hterm_dom : ∀ p ∈ P.vars, ∀ {w : ℂ}, w ∈ openSector 0 r_all θ_all → ∀ μ : (sys p.1).Γ,
      ‖Complex.exp (-((sys p.1).val μ) * w ^ (-(k_deg p.1 : ℤ))) * rep_v p μ (w ^ (-(k_deg p.1 : ℤ)))‖ ≤
        (C_all * (2 * ‖w ^ (-(k_deg p.1 : ℤ))‖) ^ C_all) *
          (if μ ∈ (F p.1 p.2).support then Real.exp (-A_v p * ‖(sys p.1).val μ‖) else 0))
    (hFfin : ∀ (m : (Fin s × ℕ) →₀ ℕ) (γ : ∀ a : Fin s, (sys a).Γ),
      {τ : (∀ r : (Σ p : m.support, Fin (m p.1)), (sys r.1.1.1).Γ) |
        (∀ r, τ r ∈ (F r.1.1.1 r.1.1.2).support) ∧
        (fun a : Fin s => ∑ r, if h : r.1.1.1 = a then h ▸ τ r else 0) = γ}.Finite) :
    ∀ w ∈ openSector 0 r_all θ_all,
      let expW : (∀ a : Fin s, (sys a).Γ) → ℂ := fun γ => Complex.exp (-∑ a : Fin s, (sys a).val (γ a) * w ^ (-(k_deg a : ℤ)))
      let rep_P : (∀ a : Fin s, (sys a).Γ) → ℂ := fun γ =>
        ∑ m ∈ P.support, (P.coeff m).eval (Complex.exp (-(w ^ M))) *
          ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : (Σ p : m.support, Fin (m p.1)), rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ)))
      Summable (fun γ : ∀ a : Fin s, (sys a).Γ => ‖expW γ * rep_P γ‖) ∧
        ∑' γ : ∀ a : Fin s, (sys a).Γ, expW γ * rep_P γ = 0 := by
  let I_m : ((Fin s × ℕ) →₀ ℕ) → Type := fun m => Σ p : m.support, Fin (m p)
  have hvar_in_V : ∀ m ∈ P.support, ∀ r : I_m m, r.1.1 ∈ P.vars := fun m hm r =>
    (MvPolynomial.mem_vars_iff_mem_support r.1.1).mpr ⟨m, hm, r.1.2⟩
  let G_P : ℂ → ℂ := fun w =>
    ∑ m ∈ P.support, (P.coeff m).eval (Complex.exp (-(w ^ M))) *
      ∏ r : I_m m, g_v r.1.1 (w ^ (-(k_deg r.1.1.1 : ℤ)))
  have hGP_zero : ∀ w ∈ openSector 0 r_all θ_all, G_P w = 0 := by
    have hGP_diff : DifferentiableOn ℂ G_P (openSector 0 r_all θ_all) := fun w hw => by
      refine DifferentiableWithinAt.fun_sum fun m hm => ?_
      have hpoly : DifferentiableAt ℂ (fun z : ℂ => (P.coeff m).eval (Complex.exp (-(z ^ M)))) w :=
        ((P.coeff m).differentiable).differentiableAt.comp w ((differentiableAt_pow M).neg.cexp)
      refine hpoly.differentiableWithinAt.mul (differentiableWithinAt_finset_prod Finset.univ
        (fun (r : I_m m) (z : ℂ) => g_v r.1.1 (z ^ (-(k_deg r.1.1.1 : ℤ)))) fun r _ => ?_)
      have hwin := hw_pow_in r.1.1.1 hw
      have hrV := hvar_in_V m hm r
      have hg_at := hdg_v r.1.1 (w ^ (-(k_deg r.1.1.1 : ℤ)))
        (lt_of_le_of_lt (le_trans (hR_le _ hrV) hR_dom_R) hwin.1) (lt_of_lt_of_le hwin.2 (hη_le _ hrV))
      exact (hg_at.comp w (differentiableAt_zpow.mpr (Or.inl (norm_pos_iff.mp hw.1)))).differentiableWithinAt
    have hGP_germ : (↑(fun t : ℝ => G_P ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) = 0 := by
      rw [← hP_eval0, MvPolynomial.as_sum P, MvPolynomial.eval₂_sum]
      have hterm : ∀ m ∈ P.support,
          (↑(fun t : ℝ => (P.coeff m).eval (Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M))) *
            ∏ r : I_m m, g_v r.1.1 (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) =
          MvPolynomial.eval₂ polyToGermOneMinus (fun p : Fin s × ℕ => f p.1 p.2) (MvPolynomial.monomial m (P.coeff m)) :=
          fun m _ => by
        rw [MvPolynomial.eval₂_monomial]
        have hp_eq : (↑(fun t : ℝ => (P.coeff m).eval (Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M)))) : GermOneMinus) =
            polyToGermOneMinus (P.coeff m) :=
          Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => by
            dsimp only; rw [multi_scale_exp_t_match hM_pos ht.1 ht.2])
        have hprod_eq : (↑(fun t : ℝ => ∏ r : I_m m,
              g_v r.1.1 (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) =
            m.prod fun p k => (f p.1 p.2) ^ k := by
          rw [Finsupp.prod, finset_prod_pow_eq_sigma_prod m fun p : Fin s × ℕ => f p.1 p.2]
          have hr_eq : ∀ r : I_m m,
              (↑(fun t : ℝ => g_v r.1.1 (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) =
              f r.1.1.1 r.1.1.2 := fun r => by
            rw [hfg_v r.1.1]
            exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => by
              dsimp only; rw [multi_scale_pow_t_match hM_pos (ds r.1.1.1).2 (hk_spec r.1.1.1).2.2 ht.1 ht.2])
          simp_rw [← hr_eq]
          exact (germ_finset_prod Finset.univ _).symm
        rw [← hp_eq, ← hprod_eq]; rfl
      rw [← Finset.sum_congr rfl hterm]; dsimp only [G_P]
      exact (germ_finset_sum P.support _).symm
    have hGP_germ0 : (↑(fun t : ℝ => G_P ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) =
        (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus) :=
      hGP_germ.trans (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl))
    obtain ⟨ε, hε, hzero⟩ := (germ_eq_iff_small_w hM_pos (g₁ := G_P) (g₂ := fun _ => (0 : ℂ))).mp hGP_germ0
    exact eqOn_zero_openSector_of_Ioo hr_all_pos hθ_all_pos hθ_all_lt_pi.le hε hGP_diff hzero
  intro w hw expW rep_P
  have hmon : ∀ m ∈ P.support,
      Summable (fun γ : ∀ a : Fin s, (sys a).Γ =>
        ‖expW γ * ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ)))‖) ∧
      ∏ r : I_m m, g_v r.1.1 (w ^ (-(k_deg r.1.1.1 : ℤ))) =
        ∑' γ : ∀ a : Fin s, (sys a).Γ, expW γ *
          ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ))) := fun m hm =>
    multi_scale_monomial_tsum (Γ := fun a => (sys a).Γ) (I := I_m m) (fun r => r.1.1.1)
      (fun a => (sys a).val) k_deg w (fun r => (F r.1.1.1 r.1.1.2).support)
      (fun r => g_v r.1.1 (w ^ (-(k_deg r.1.1.1 : ℤ))))
      (fun r μ => rep_v r.1.1 μ (w ^ (-(k_deg r.1.1.1 : ℤ))))
      (fun r μ hμ => hzero_v r.1.1 μ hμ _)
      (fun r => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (hterm_dom r.1.1 (hvar_in_V m hm r) hw) ((hsum_v r.1.1).mul_left _))
      (fun r => by
        have hwin := hw_pow_in r.1.1.1 hw; have hrV := hvar_in_V m hm r
        exact (hgsum_v r.1.1 _ (lt_of_le_of_lt (le_trans (hR_le _ hrV) hR_dom_R) hwin.1)
          (lt_of_lt_of_le hwin.2 (hη_le _ hrV))).2)
      (hFfin m)
  have hsum_norm : Summable (fun γ : ∀ a : Fin s, (sys a).Γ => ‖expW γ * rep_P γ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => ?_)
      (summable_sum fun m hm => (hmon m hm).1.mul_left ‖(P.coeff m).eval (Complex.exp (-(w ^ M)))‖)
    dsimp [rep_P]; rw [Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
    rw [mul_left_comm, norm_mul]
  refine ⟨hsum_norm, ?_⟩
  rw [← hGP_zero w hw]; symm; dsimp [G_P]
  have hrew_sum : ∑ m ∈ P.support, (P.coeff m).eval (Complex.exp (-(w ^ M))) *
      ∏ r : I_m m, g_v r.1.1 (w ^ (-(k_deg r.1.1.1 : ℤ))) =
      ∑ m ∈ P.support, ∑' γ : ∀ a : Fin s, (sys a).Γ,
        (P.coeff m).eval (Complex.exp (-(w ^ M))) *
          (expW γ * ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ)))) :=
    Finset.sum_congr rfl fun m hm => by rw [(hmon m hm).2, ← tsum_mul_left]
  have hterm_sum : ∀ m ∈ P.support, Summable (fun γ : ∀ a : Fin s, (sys a).Γ =>
      (P.coeff m).eval (Complex.exp (-(w ^ M))) *
        (expW γ * ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : I_m m, rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ))))) :=
    fun m hm => Summable.of_norm
      (((hmon m hm).1.mul_left ‖(P.coeff m).eval (Complex.exp (-(w ^ M)))‖).congr fun γ => (norm_mul _ _).symm)
  rw [hrew_sum, ← Summable.tsum_finsetSum hterm_sum]
  exact tsum_congr fun γ => by dsimp [rep_P]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma multi_scale_summable_prod_expA {s : ℕ} {Γ : Fin s → Type*} {I : Type*} [Fintype I]
    (coord : I → Fin s) (supp : ∀ r : I, Set (Γ (coord r))) (a_r : ∀ r : I, Γ (coord r) → ℝ)
    (ha_nn : ∀ r μ, 0 ≤ a_r r μ) (hsum : ∀ r, Summable fun μ => if μ ∈ supp r then a_r r μ else 0) :
    Summable (fun τ : (∀ r : I, Γ (coord r)) => ∏ r : I, if τ r ∈ supp r then a_r r (τ r) else 0) := by
  have hnn : ∀ r μ, 0 ≤ if μ ∈ supp r then a_r r μ else 0 := fun r μ => by
    split_ifs
    · exact ha_nn r μ
    · exact le_rfl
  have h := (finset_prod_tsum_of_summable_norm (Finset.univ : Finset I)
    (fun r μ => ((if μ ∈ supp r then a_r r μ else 0 : ℝ) : ℂ))
    (fun r _ => (hsum r).congr fun μ => by rw [Complex.norm_real, Real.norm_of_nonneg (hnn r μ)])).1
  let e_u : (∀ r : I, Γ (coord r)) ≃ (∀ i : (Finset.univ : Finset I), Γ (coord i.1)) :=
    { toFun := fun τ i => τ i.1, invFun := fun τ r => τ ⟨r, Finset.mem_univ r⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ((e_u.summable_iff).mpr h).congr fun τ => ?_
  change ‖∏ i : (Finset.univ : Finset I), ((if τ i.1 ∈ supp i.1 then a_r i.1 (τ i.1) else 0 : ℝ) : ℂ)‖ = _
  rw [Finset.prod_coe_sort Finset.univ (fun r : I => ((if τ r ∈ supp r then a_r r (τ r) else 0 : ℝ) : ℂ)),
    ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun r _ => hnn r (τ r))]

private lemma mem_rateSumSet_of_pos {Γ : Type*} [AddCommMonoid Γ] {M : Set Γ} {μ : Γ} {D : ℕ}
    (hμ : μ ∈ M) (hD : 0 < D) : μ ∈ rateSumSet M D := by
  simpa [Finset.sum_singleton] using sum_mem_rateSumSet ({()} : Finset Unit) (fun _ => μ)
    (fun _ _ => Or.inr hμ) (by rw [Finset.card_singleton]; exact hD)

private lemma multi_scale_tilt_and_proj {s M : ℕ} (hM_pos : 0 < M)
    {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    (val : ∀ a : Fin s, Γ a →+ ℂ) (hval_inj : ∀ a, Function.Injective (val a))
    (k_deg : Fin s → ℕ) (hk_pos : ∀ a, 0 < k_deg a) (hk_le : ∀ a, k_deg a ≤ M)
    {c_all θ_all : ℝ} (hc_all_pos : 0 < c_all) (hθ_all_pos : 0 < θ_all)
    (hθ_pi : θ_all ≤ Real.pi / (6 * (M : ℝ))) (hθ_c : θ_all ≤ c_all / (4 * (M : ℝ)))
    (U : ∀ a : Fin s, Set (Γ a))
    (hU_props : ∀ a : Fin s, (∀ μ ∈ U a, c_all * ‖val a μ‖ ≤ (val a μ).re) ∧
      (∀ B : ℝ, Set.Finite {μ ∈ U a | (val a μ).re ≤ B}) ∧ (U a).Countable) :
    ∃ (θ : ℝ) (proj : ∀ a : Fin s, Γ a → ℝ), |θ| < θ_all ∧
      (∀ a μ, proj a μ = (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ).re) ∧
      (∀ a, ∀ μ₁ ∈ U a, ∀ μ₂ ∈ U a, μ₁ ≠ μ₂ → proj a μ₁ ≠ proj a μ₂) ∧
      (∀ a, ∀ μ ∈ U a, (c_all / 2) * ‖val a μ‖ ≤ proj a μ) ∧
      (∀ a B, Set.Finite {μ : Γ a | μ ∈ U a ∧ proj a μ ≤ B}) := by
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  obtain ⟨θ, hθ_abs, hθ_gen⟩ := exists_generic_angle val hval_inj k_deg hk_pos U
    (fun a => (hU_props a).2.2) hθ_all_pos fun a => by
      have hka_le : (k_deg a : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hk_le a)
      have h2 := mul_le_mul_of_nonneg_left hθ_pi (Nat.cast_nonneg (k_deg a))
      have h3 := mul_div_mul_le_div hka_le hM_pos_R Real.pi_pos.le (by norm_num : (0 : ℝ) < 6)
      exact le_trans (le_trans h2 h3) (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num))
  let proj : ∀ a : Fin s, Γ a → ℝ := fun a μ =>
    (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ).re
  have hcone : ∀ a, ∀ μ ∈ U a, (c_all / 2) * ‖val a μ‖ ≤ proj a μ := fun a μ hμ => by
    have hka_pos : (0 : ℝ) < (k_deg a : ℝ) := Nat.cast_pos.mpr (hk_pos a)
    have hka_le : (k_deg a : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hk_le a)
    have hφ_le : |(k_deg a : ℝ) * θ| ≤ min (Real.pi / 6) (c_all / 4) := by
      rw [abs_mul, abs_of_pos hka_pos]
      exact le_min
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hθ_abs.le hθ_pi) hka_pos.le)
          (mul_div_mul_le_div hka_le hM_pos_R Real.pi_pos.le (by norm_num : (0 : ℝ) < 6)))
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hθ_abs.le hθ_c) hka_pos.le)
          (mul_div_mul_le_div hka_le hM_pos_R hc_all_pos.le (by norm_num : (0 : ℝ) < 4)))
    have h1 := multi_scale_proj_cone_bound hc_all_pos hφ_le ((hU_props a).1 μ hμ)
    have hcast : (((k_deg a : ℝ) * θ : ℝ) : ℂ) = ((k_deg a : ℝ) * θ : ℂ) := Complex.ofReal_mul _ _
    dsimp only [proj]; rwa [← hcast]
  refine ⟨θ, proj, hθ_abs, fun _ _ => rfl, hθ_gen, hcone,
    fun a B => ((hU_props a).2.1 (2 * max B 0 / c_all)).subset fun μ ⟨hμ, hle⟩ => ⟨hμ, ?_⟩⟩
  have h3 : (c_all / 2) * ‖val a μ‖ ≤ max B 0 := le_trans (hcone a μ hμ) (le_trans hle (le_max_left B 0))
  have h4 : ‖val a μ‖ ≤ 2 * max B 0 / c_all := by
    rw [le_div_iff₀ hc_all_pos]
    calc ‖val a μ‖ * c_all = 2 * ((c_all / 2) * ‖val a μ‖) := by ring
      _ ≤ 2 * max B 0 := mul_le_mul_of_nonneg_left h3 (by norm_num)
  exact le_trans (Complex.re_le_norm (val a μ)) h4

private lemma multi_scale_wRay_norm_arg_exp {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    (val : ∀ a : Fin s, Γ a →+ ℂ) (k_deg : Fin s → ℕ) (proj : ∀ a : Fin s, Γ a → ℝ) {θ : ℝ}
    (hproj_eq : ∀ a μ, proj a μ = (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a μ).re)
    (hpi : |θ| < Real.pi) :
    ∃ wRay : ℝ → ℂ, (∀ {ρ : ℝ}, 0 < ρ → ‖wRay ρ‖ = ρ) ∧ (∀ {ρ : ℝ}, 0 < ρ → Complex.arg (wRay ρ) = θ) ∧
      (∀ (γ : ∀ a : Fin s, Γ a) {ρ : ℝ}, 0 < ρ →
        ‖Complex.exp (-∑ a : Fin s, val a (γ a) * (wRay ρ) ^ (-(k_deg a : ℤ)))‖ =
          Real.exp (-∑ a : Fin s, proj a (γ a) * ρ ^ (-(k_deg a : ℤ)))) := by
  let wRay : ℝ → ℂ := fun ρ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hpow : ∀ (a : Fin s) (ρ : ℝ),
      (wRay ρ) ^ (-(k_deg a : ℤ)) = ((ρ ^ (-(k_deg a : ℤ)) : ℝ) : ℂ) * Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) := fun a ρ => by
    dsimp [wRay]; rw [mul_zpow, ← Complex.ofReal_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring
  refine ⟨wRay, fun {ρ} hρ => by
      dsimp [wRay]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one],
    fun {ρ} hρ => by
      dsimp [wRay]; rw [Complex.arg_real_mul _ hρ, Complex.arg_exp]
      have him : ((θ : ℂ) * Complex.I).im = θ := by simp
      rw [him, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨(abs_lt.mp hpi).1, by linarith [(abs_lt.mp hpi).2]⟩],
    fun γ {ρ} _ => by
      rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum]
      congr 1; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      have hmul : val a (γ a) * (wRay ρ) ^ (-(k_deg a : ℤ)) =
          ((ρ ^ (-(k_deg a : ℤ)) : ℝ) : ℂ) * (Complex.exp (-((k_deg a : ℝ) * θ : ℂ) * Complex.I) * val a (γ a)) := by
        rw [hpow a ρ]; ring
      rw [hmul, Complex.re_ofReal_mul, mul_comm, hproj_eq]⟩

/-- Steps 5–8 helper: generic tilt angle, lex-min `γ⁰`, tilted-ray lower bound, and small-`ρ` contradiction. -/
private lemma multi_scale_tilted_ray_contradiction {s M : ℕ} (hs_pos : 0 < s) (hM_pos : 0 < M)
    (ds : Fin s → {d : ℕ // 3 ≤ d}) (sys : ∀ a : Fin s, RateExpansionSystem (ds a).val)
    (k_deg : Fin s → ℕ) (hk_spec : ∀ a, 0 < k_deg a ∧ k_deg a ≤ M ∧ k_deg a * ((ds a).val - 1) = M)
    (a_ord : Fin s ≃ Fin s) (ha_ord_anti : ∀ l₁ l₂ : Fin s, l₁ < l₂ → k_deg (a_ord l₂) < k_deg (a_ord l₁))
    {L : Type} [Field L] (evalL : L →+* GermOneMinus)
    (hL_lower : ∀ x : L, x ≠ 0 →
      ∃ (r_x δ_x c_x : ℝ) (N_x : ℤ) (h_x : ℂ → ℂ),
        0 < r_x ∧ Real.pi / (2 * (M : ℝ)) < δ_x ∧ 0 < c_x ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → DifferentiableAt ℂ h_x z) ∧
        evalL x = (↑(fun t : ℝ => h_x ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
        ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → c_x * ‖z‖ ^ N_x ≤ ‖h_x z‖)
    (F : ∀ a : Fin s, ℕ → HahnSeries (sys a).Γ (sys a).Ld) (P : MvPolynomial (Fin s × ℕ) ℂ[X])
    (S_P : HahnSeries (∀ a : Fin s, (sys a).Γ) L) (hSP_ne : S_P ≠ 0)
    (R_v η_v C_v A_v : Fin s × ℕ → ℝ) (rep_v : ∀ p : Fin s × ℕ, (sys p.1).Γ → ℂ → ℂ)
    (hC_v : ∀ p : Fin s × ℕ, 0 < C_v p)
    (hsum_v : ∀ p : Fin s × ℕ, Summable (fun γ : (sys p.1).Γ =>
      if γ ∈ (F p.1 p.2).support then Real.exp (-A_v p * ‖(sys p.1).val γ‖) else 0))
    (hbd_v : ∀ (p : Fin s × ℕ), ∀ γ : (sys p.1).Γ, γ ∈ (F p.1 p.2).support → ∀ z : ℂ, R_v p < ‖z‖ → |Complex.arg z| < η_v p →
      DifferentiableAt ℂ (rep_v p γ) z ∧
      ‖rep_v p γ z‖ ≤ C_v p * (1 + ‖z‖ + ‖(sys p.1).val γ‖) ^ C_v p * Real.exp (C_v p * ‖(sys p.1).val γ‖))
    {R_all C_all A_all c_all η_all R_dom r_all θ_all : ℝ}
    (hC_all : 1 ≤ C_all) (hc_all_pos : 0 < c_all)
    (hR_dom_ge1 : 1 ≤ R_dom) (hR_dom_R : R_all ≤ R_dom) (hR_dom_ge : 4 * (2 * C_all + A_all + 1) / c_all ≤ R_dom)
    (hr_all_pos : 0 < r_all) (hr_all_le1 : r_all ≤ 1 / 2) (hr_all_leR : r_all ≤ (R_dom + 1)⁻¹)
    (hθ_all_pos : 0 < θ_all) (hθ_all_lt_pi2M : θ_all < Real.pi / (2 * (M : ℝ))) (hθ_all_lt_pi : θ_all < Real.pi)
    (hθ_pi : θ_all ≤ Real.pi / (6 * (M : ℝ))) (hθ_c : θ_all ≤ c_all / (4 * (M : ℝ)))
    (hR_le : ∀ p ∈ P.vars, R_v p ≤ R_all) (hC_le : ∀ p ∈ P.vars, C_v p ≤ C_all)
    (hA_le : ∀ p ∈ P.vars, A_v p ≤ A_all) (hη_le : ∀ p ∈ P.vars, η_all ≤ η_v p)
    (hw_pow_in : ∀ a {w : ℂ}, w ∈ openSector 0 r_all θ_all →
      R_dom < ‖w ^ (-(k_deg a : ℤ))‖ ∧ |Complex.arg (w ^ (-(k_deg a : ℤ)))| < min η_all (min (Real.pi / 6) (c_all / 4)))
    (M_a : ∀ a : Fin s, Set (sys a).Γ) (hMa_mem : ∀ (a : Fin s) (j : ℕ), (a, j) ∈ P.vars → ∀ μ : (sys a).Γ, μ ∈ (F a j).support → μ ∈ M_a a)
    (U : ∀ a : Fin s, Set (sys a).Γ) (hU_eq : ∀ a, U a = rateSumSet (M_a a) P.totalDegree)
    (hU_props : ∀ a : Fin s, (∀ μ ∈ U a, c_all * ‖(sys a).val μ‖ ≤ ((sys a).val μ).re) ∧
      (∀ B : ℝ, Set.Finite {μ ∈ U a | ((sys a).val μ).re ≤ B}) ∧ (U a).Countable)
    (hSP_supp_U : ∀ γ ∈ S_P.support, ∀ a : Fin s, γ a ∈ U a)
    (hFfin : ∀ (m : (Fin s × ℕ) →₀ ℕ) (γ : ∀ a : Fin s, (sys a).Γ),
      {τ : (∀ r : (Σ p : m.support, Fin (m p.1)), (sys r.1.1.1).Γ) |
        (∀ r, τ r ∈ (F r.1.1.1 r.1.1.2).support) ∧
        (fun a : Fin s => ∑ r, if h : r.1.1.1 = a then h ▸ τ r else 0) = γ}.Finite)
    (hI_card : ∀ m ∈ P.support, Fintype.card (Σ p : m.support, Fin (m p.1)) ≤ P.totalDegree)
    (hvar_in_V : ∀ m ∈ P.support, ∀ r : (Σ p : m.support, Fin (m p.1)), r.1.1 ∈ P.vars)
    (rep_P : (∀ a : Fin s, (sys a).Γ) → ℂ → ℂ)
    (hrepP_eq : ∀ γ w, rep_P γ w = ∑ m ∈ P.support, (P.coeff m).eval (Complex.exp (-(w ^ M))) *
      ∑ τ ∈ (hFfin m γ).toFinset, ∏ r : (Σ p : m.support, Fin (m p.1)), rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ))))
    (hrepP_diff : ∀ γ, DifferentiableOn ℂ (rep_P γ) (openSector 0 r_all θ_all))
    (hrepP_germ : ∀ γ, evalL (S_P.coeff γ) =
      (↑(fun t : ℝ => rep_P γ ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus))
    (hrepP_zero_off : ∀ γ, γ ∉ S_P.support → ∀ w ∈ openSector 0 r_all θ_all, rep_P γ w = 0)
    (hGP_zero_tsum : ∀ w ∈ openSector 0 r_all θ_all,
      Summable (fun γ : ∀ a : Fin s, (sys a).Γ =>
        ‖Complex.exp (-∑ a : Fin s, (sys a).val (γ a) * w ^ (-(k_deg a : ℤ))) * rep_P γ w‖) ∧
      ∑' γ : ∀ a : Fin s, (sys a).Γ,
        Complex.exp (-∑ a : Fin s, (sys a).val (γ a) * w ^ (-(k_deg a : ℤ))) * rep_P γ w = 0) :
    False := by
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le zero_lt_one hC_all
  let I_m : ((Fin s × ℕ) →₀ ℕ) → Type := fun m => Σ p : m.support, Fin (m p.1)
  obtain ⟨θ, proj, hθ_abs, hproj_eq, hθ_gen, hproj_cone_U, hproj_fin⟩ :=
    multi_scale_tilt_and_proj hM_pos (fun a => (sys a).val) (fun a => (sys a).hval_inj)
      k_deg (fun a => (hk_spec a).1) (fun a => (hk_spec a).2.1) hc_all_pos hθ_all_pos hθ_pi hθ_c U hU_props
  have hSP_supp_ne : S_P.support.Nonempty := by
    by_contra hemp; apply hSP_ne; ext γ; by_contra hne; exact hemp ⟨γ, hne⟩
  obtain ⟨γ₀, δ_gap, hγ₀_sup, hδ_gap_pos, hlex⟩ := exists_lex_min_and_gaps a_ord U proj hproj_fin
    (fun a μ₁ h₁ μ₂ h₂ heq => by by_contra hne; exact hθ_gen a μ₁ h₁ μ₂ h₂ hne heq) hSP_supp_ne hSP_supp_U
  obtain ⟨r_lead, δ_lead, c_lead, N_lead, h_lead, hr_lead, hδ_lead, hc_lead, hd_lead, hgerm_lead, hlb_lead⟩ :=
    hL_lower (S_P.coeff γ₀) hγ₀_sup
  have hrepP_eq_lead : ∀ w ∈ openSector 0 (min r_all r_lead) θ_all, rep_P γ₀ w = h_lead w := by
    have hsub_sec : openSector 0 (min r_all r_lead) θ_all ⊆ openSector 0 r_all θ_all :=
      fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2.1 (min_le_left _ _), hz.2.2⟩
    have hdiff : DifferentiableOn ℂ (fun w => rep_P γ₀ w - h_lead w) (openSector 0 (min r_all r_lead) θ_all) :=
      ((hrepP_diff γ₀).mono hsub_sec).sub fun w hw =>
        (hd_lead w hw.1 (lt_of_lt_of_le hw.2.1 (min_le_right _ _)) (lt_trans hw.2.2 (lt_trans hθ_all_lt_pi2M hδ_lead))).differentiableWithinAt
    obtain ⟨ε, hε, hEq_w⟩ := (germ_eq_iff_small_w hM_pos (g₁ := rep_P γ₀) (g₂ := h_lead)).mp
      ((hrepP_germ γ₀).symm.trans hgerm_lead)
    have hzero := eqOn_zero_openSector_of_Ioo (lt_min hr_all_pos hr_lead) hθ_all_pos hθ_all_lt_pi.le
      hε hdiff fun x hx0 hxε => sub_eq_zero.mpr (hEq_w x hx0 hxε)
    exact fun w hw => sub_eq_zero.mp (hzero hw)
  obtain ⟨wRay, hwRay_norm, hwRay_arg, hexpW_norm⟩ :=
    multi_scale_wRay_norm_arg_exp (fun a => (sys a).val) k_deg proj hproj_eq (lt_trans hθ_abs hθ_all_lt_pi)
  obtain ⟨C_poly, hC_poly_eq⟩ : ∃ x : ℝ, x = 1 + ∑ m ∈ P.support, ∑ j ∈ (P.coeff m).support, ‖(P.coeff m).coeff j‖ * (Real.exp 1) ^ j := ⟨_, rfl⟩
  have hC_poly_pos : 0 < C_poly := by
    rw [hC_poly_eq]; exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos 1).le j))
  have hite_exp_nn : ∀ (p : Fin s × ℕ) (μ : (sys p.1).Γ),
      0 ≤ if μ ∈ (F p.1 p.2).support then Real.exp (-A_v p * ‖(sys p.1).val μ‖) else 0 := fun p μ => by
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hprod_expA : ∀ m ∈ P.support,
      Summable (fun τ : (∀ r : I_m m, (sys r.1.1.1).Γ) =>
        ∏ r : I_m m, if τ r ∈ (F r.1.1.1 r.1.1.2).support then Real.exp (-A_v r.1.1 * ‖(sys r.1.1.1).val (τ r)‖) else 0) :=
      fun m _ => multi_scale_summable_prod_expA (Γ := fun a => (sys a).Γ) (I := I_m m) (fun r => r.1.1.1)
        (fun r => (F r.1.1.1 r.1.1.2).support) (fun r μ => Real.exp (-A_v r.1.1 * ‖(sys r.1.1.1).val μ‖))
        (fun _ _ => (Real.exp_pos _).le) (fun r => hsum_v r.1.1)
  obtain ⟨C_sum, hC_sum_eq⟩ : ∃ x : ℝ, x = 1 + ∑ m ∈ P.support, ∑' τ : (∀ r : I_m m, (sys r.1.1.1).Γ),
      ∏ r : I_m m, if τ r ∈ (F r.1.1.1 r.1.1.2).support then Real.exp (-A_v r.1.1 * ‖(sys r.1.1.1).val (τ r)‖) else 0 := ⟨_, rfl⟩
  have hC_sum_pos : 0 < C_sum := by
    rw [hC_sum_eq]; exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ =>
      tsum_nonneg fun τ => Finset.prod_nonneg fun r _ => hite_exp_nn r.1.1 (τ r))
  let Y_fix : Fin s → ℝ := fun a => (1 / 2) * r_all ^ (-(k_deg a : ℤ))
  have hY_pos : ∀ a, 0 < Y_fix a := fun a => mul_pos one_half_pos (zpow_pos hr_all_pos _)
  obtain ⟨C_Y0, hC_Y0_eq⟩ : ∃ x : ℝ, x = Real.exp (∑ a : Fin s, proj a (γ₀ a) * Y_fix a) := ⟨_, rfl⟩
  obtain ⟨N_pow, hN_pow_eq⟩ : ∃ n : ℕ, n = Nat.ceil ((P.totalDegree : ℝ) * C_all * (M : ℝ)) + 1 := ⟨_, rfl⟩
  obtain ⟨C_tail_base, hC_tail_eq⟩ : ∃ x : ℝ, x = C_poly * (C_all * 2 ^ C_all) ^ P.totalDegree * C_Y0 * C_sum := ⟨_, rfl⟩
  have hC_tail_pos : 0 < C_tail_base := by
    rw [hC_tail_eq, hC_Y0_eq]
    exact mul_pos (mul_pos (mul_pos hC_poly_pos (pow_pos (mul_pos hC_all_pos (Real.rpow_pos_of_pos zero_lt_two _)) _)) (Real.exp_pos _)) hC_sum_pos
  have htail_bound : ∀ {ρ : ℝ}, 0 < ρ → ρ < min (r_all / 2) r_lead →
      c_lead * ρ ^ N_lead ≤ C_tail_base * ρ ^ (-(N_pow : ℤ)) *
        ∑ l₀ : Fin s, Real.exp (-(1 / 2) * δ_gap l₀ * ρ ^ (-(k_deg (a_ord l₀) : ℤ)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin s => l₀ < l), proj (a_ord l) (γ₀ (a_ord l)) * ρ ^ (-(k_deg (a_ord l) : ℤ))) := fun {ρ} hρ0 hρ_lt => by
    have hρ_r2 : ρ < r_all / 2 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_rl : ρ < r_lead := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hρ_rall : ρ < r_all := lt_trans hρ_r2 (half_lt_self hr_all_pos)
    have hρ_lt1 : ρ < 1 := lt_trans (lt_of_lt_of_le hρ_rall hr_all_le1) one_half_lt_one
    have hw_mem : wRay ρ ∈ openSector 0 r_all θ_all :=
      ⟨by rw [hwRay_norm hρ0]; exact hρ0, by rw [hwRay_norm hρ0]; exact hρ_rall, by rw [hwRay_arg hρ0]; exact hθ_abs⟩
    have hw_mem_lead : wRay ρ ∈ openSector 0 (min r_all r_lead) θ_all :=
      ⟨hw_mem.1, lt_min (by rw [hwRay_norm hρ0]; exact hρ_rall) (by rw [hwRay_norm hρ0]; exact hρ_rl), hw_mem.2.2⟩
    have hlb : c_lead * ρ ^ N_lead ≤ ‖rep_P γ₀ (wRay ρ)‖ := by
      rw [hrepP_eq_lead _ hw_mem_lead]
      have h1 := hlb_lead (wRay ρ) hw_mem.1 (by rw [hwRay_norm hρ0]; exact hρ_rl)
        (lt_trans hw_mem.2.2 (lt_trans hθ_all_lt_pi2M hδ_lead))
      rwa [hwRay_norm hρ0] at h1
    obtain ⟨hsum_norm_γ, hzero_sum⟩ := hGP_zero_tsum (wRay ρ) hw_mem
    have hY_le_half : ∀ a : Fin s, Y_fix a ≤ (1 / 2) * ρ ^ (-(k_deg a : ℤ)) := fun a => by
      have hinv : r_all ^ (-(k_deg a : ℤ)) ≤ ρ ^ (-(k_deg a : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hρ0 _) (pow_le_pow_left₀ hρ0.le hρ_rall.le _)
      exact mul_le_mul_of_nonneg_left hinv one_half_pos.le
    exact le_trans hlb (multi_scale_rho_tail_bound (M := M) (D_max := P.totalDegree) (N_pow := N_pow)
      (C_all := C_all) (C_poly := C_poly) (C_Y0 := C_Y0) (C_sum := C_sum) (C_tail_base := C_tail_base) (ρ := ρ)
      P.support (Γ := fun a => (sys a).Γ) I_m (fun _ r => r.1.1.1)
      (fun _ r => (F r.1.1.1 r.1.1.2).support) hFfin a_ord k_deg proj Y_fix δ_gap
      (fun _ a S g => by simp_rw [hproj_eq]; rw [map_sum, Finset.mul_sum, Complex.re_sum])
      (fun a => by rw [hproj_eq, map_zero, mul_zero, Complex.zero_re])
      S_P.support γ₀
      (fun γ => Complex.exp (-∑ a : Fin s, (sys a).val (γ a) * (wRay ρ) ^ (-(k_deg a : ℤ))))
      (fun γ => rep_P γ (wRay ρ))
      (fun m => (P.coeff m).eval (Complex.exp (-((wRay ρ) ^ M))))
      (fun _ r μ => rep_v r.1.1 μ ((wRay ρ) ^ (-(k_deg r.1.1.1 : ℤ))))
      (fun _ r μ => Real.exp (-A_v r.1.1 * ‖(sys r.1.1.1).val μ‖))
      hC_all hC_poly_pos hρ0 hρ_lt1 hY_pos hY_le_half hδ_gap_pos hC_Y0_eq hC_tail_eq
      (by rw [hN_pow_eq]; exact le_trans (Nat.le_ceil _) ((Nat.cast_le (α := ℝ)).mpr (Nat.le_succ _)))
      hI_card (fun _ _ _ => Real.exp_pos _)
      (fun m hm => by rw [hC_poly_eq]; exact multi_scale_poly_eval_bound (M := M) P.support P.coeff hm (by rw [hwRay_norm hρ0]; exact hρ_lt1.le))
      hprod_expA (by rw [hC_sum_eq]; exact le_add_of_nonneg_left zero_le_one)
      (fun γ => hrepP_eq γ (wRay ρ)) (fun γ => hexpW_norm γ hρ0)
      (fun γ hγ a => le_trans (mul_nonneg (half_pos hc_all_pos).le (norm_nonneg _)) (hproj_cone_U a (γ a) (hSP_supp_U γ hγ a)))
      hγ₀_sup hlex hsum_norm_γ hzero_sum (fun γ hγ => hrepP_zero_off γ hγ (wRay ρ) hw_mem)
      (fun m hm r μ hμ => by
        have hrV := hvar_in_V m hm r; have hwin := hw_pow_in r.1.1.1 hw_mem
        have hμ_in_U : μ ∈ U r.1.1.1 := by
          rw [hU_eq r.1.1.1]; exact mem_rateSumSet_of_pos (hMa_mem r.1.1.1 r.1.1.2 hrV μ hμ)
            (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨r⟩) (hI_card m hm))
        exact multi_scale_rep_factor_bound (M := M) (k_a := k_deg r.1.1.1)
          (z_norm := ‖(wRay ρ) ^ (-(k_deg r.1.1.1 : ℤ))‖) (v_norm := ‖(sys r.1.1.1).val μ‖)
          (hC_v r.1.1) hC_all (hC_le _ hrV) (hA_le _ hrV) hc_all_pos
          hR_dom_ge1 hR_dom_ge hr_all_pos hr_all_le1 hr_all_leR hρ0 hρ_lt1 (hk_spec r.1.1.1).1 (hk_spec r.1.1.1).2.1
          (by rw [norm_zpow, hwRay_norm hρ0]) (le_of_lt (lt_of_le_of_lt hR_dom_ge1 hwin.1)) (norm_nonneg _)
          (hproj_cone_U r.1.1.1 μ hμ_in_U)
          (hbd_v r.1.1 μ hμ _ (lt_of_le_of_lt (le_trans (hR_le _ hrV) hR_dom_R) hwin.1)
            (lt_of_lt_of_le (lt_of_lt_of_le hwin.2 (min_le_left _ _)) (hη_le _ hrV))).2))
  exact multi_scale_final_rho_contradiction hs_pos k_deg (fun a => (hk_spec a).1) a_ord ha_ord_anti
    hr_all_pos hr_all_le1 hr_lead hc_lead hC_tail_pos δ_gap hδ_gap_pos
    (fun l => proj (a_ord l) (γ₀ (a_ord l))) htail_bound

/-- Multi-scale exact tail domination contradiction (paper Section 3.5). -/
private theorem multi_scale_tail_contradiction {s : ℕ} (hs_pos : 0 < s)
    (ds : Fin s → {d : ℕ // 3 ≤ d}) (sys : ∀ a : Fin s, RateExpansionSystem (ds a).val)
    {M : ℕ} (hM_pos : 0 < M) (k_deg : Fin s → ℕ)
    (hk_spec : ∀ a, 0 < k_deg a ∧ k_deg a ≤ M ∧ k_deg a * ((ds a).val - 1) = M)
    (a_ord : Fin s ≃ Fin s) (ha_ord_anti : ∀ l₁ l₂ : Fin s, l₁ < l₂ → k_deg (a_ord l₂) < k_deg (a_ord l₁))
    {L : Type} [Field L] (evalL : L →+* GermOneMinus)
    (ιPoly : ℂ[X] →+* L) (ιDeg : ∀ a : Fin s, (sys a).Ld →+* L)
    (heval_poly : evalL.comp ιPoly = polyToGermOneMinus)
    (heval_deg : ∀ a : Fin s, evalL.comp (ιDeg a) = (sys a).eval)
    (hL_lower : ∀ x : L, x ≠ 0 →
      ∃ (r_x δ_x c_x : ℝ) (N_x : ℤ) (h_x : ℂ → ℂ),
        0 < r_x ∧ Real.pi / (2 * (M : ℝ)) < δ_x ∧ 0 < c_x ∧
        (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → DifferentiableAt ℂ h_x z) ∧
        evalL x = (↑(fun t : ℝ => h_x ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
        ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r_x → |Complex.arg z| < δ_x → c_x * ‖z‖ ^ N_x ≤ ‖h_x z‖)
    (f : Fin s → ℕ → GermOneMinus) (F : ∀ a : Fin s, ℕ → HahnSeries (sys a).Γ (sys a).Ld)
    (hExp : ∀ a j, HasExactRateExpansion (ds a).val (sys a).val (sys a).eval (f a j) (F a j))
    (P : MvPolynomial (Fin s × ℕ) ℂ[X])
    (hP_eval0 : MvPolynomial.eval₂ polyToGermOneMinus (fun p : Fin s × ℕ => f p.1 p.2) P = 0) :
    MvPolynomial.aeval
      (fun p : Fin s × ℕ => liftCoordSeries (Γ := fun a => (sys a).Γ) p.1 (hahnMapRingHom (ιDeg p.1) (F p.1 p.2)))
      (MvPolynomial.map ιPoly P) = 0 := by
  let S_P : HahnSeries (∀ a : Fin s, (sys a).Γ) L :=
    MvPolynomial.aeval
      (fun p : Fin s × ℕ => liftCoordSeries (Γ := fun a => (sys a).Γ) p.1 (hahnMapRingHom (ιDeg p.1) (F p.1 p.2)))
      (MvPolynomial.map ιPoly P)
  by_contra hSP_ne
  -- Step 1: Extract rate-expansion data per variable `p = (a, j)`.
  have hex_var : ∀ p : Fin s × ℕ, ∃ (R₀ η C c₀ A₀ : ℝ) (g : ℂ → ℂ) (rep : (sys p.1).Γ → ℂ → ℂ),
      0 < R₀ ∧ 0 < η ∧ 0 < C ∧ 0 < c₀ ∧ 0 < A₀ ∧
      (∀ γ ∈ (F p.1 p.2).support, 0 ≤ γ ∧ (γ ≠ 0 → 0 < ((sys p.1).val γ).re) ∧
        c₀ * ‖(sys p.1).val γ‖ ≤ ((sys p.1).val γ).re) ∧
      (∀ B : ℝ, Set.Finite {γ : (sys p.1).Γ | γ ∈ (F p.1 p.2).support ∧ ((sys p.1).val γ).re ≤ B}) ∧
      Summable (fun γ : (sys p.1).Γ => if γ ∈ (F p.1 p.2).support then Real.exp (-A₀ * ‖(sys p.1).val γ‖) else 0) ∧
      (∀ γ : (sys p.1).Γ, γ ∉ (F p.1 p.2).support → ∀ z : ℂ, rep γ z = 0) ∧
      (∀ z : ℂ, R₀ < ‖z‖ → |Complex.arg z| < η → DifferentiableAt ℂ g z) ∧
      f p.1 p.2 = (↑(fun t : ℝ => g ((((-Real.log t) ^ (-(1 : ℝ) / (((ds p.1).val : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus) ∧
      (∀ γ : (sys p.1).Γ, (sys p.1).eval ((F p.1 p.2).coeff γ) =
        (↑(fun t : ℝ => rep γ ((((-Real.log t) ^ (-(1 : ℝ) / (((ds p.1).val : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus)) ∧
      (∀ γ ∈ (F p.1 p.2).support, ∀ z : ℂ, R₀ < ‖z‖ → |Complex.arg z| < η →
        DifferentiableAt ℂ (rep γ) z ∧
        ‖rep γ z‖ ≤ C * (1 + ‖z‖ + ‖(sys p.1).val γ‖) ^ C * Real.exp (C * ‖(sys p.1).val γ‖)) ∧
      (∀ z : ℂ, R₀ < ‖z‖ → |Complex.arg z| < η →
        Summable (fun γ : (sys p.1).Γ => Complex.exp (-((sys p.1).val γ) * z) * rep γ z) ∧
        g z = ∑' γ : (sys p.1).Γ, Complex.exp (-((sys p.1).val γ) * z) * rep γ z) := fun p => by
    rcases hExp p.1 p.2 with ⟨hpos, R₀, η, C, c₀, A₀, g, rep, hR₀, hη, hC, hc₀, hA₀, hcone, hfin, hsum, hzero, hdg, hfg, hrep, hbd, hgsum⟩
    exact ⟨R₀, η, C, c₀, A₀, g, rep, hR₀, hη, hC, hc₀, hA₀, fun γ hγ => ⟨(hpos γ hγ).1, (hpos γ hγ).2, hcone γ hγ⟩,
      hfin, hsum, hzero, hdg, hfg, hrep, hbd, hgsum⟩
  choose R_v η_v C_v c_v A_v g_v rep_v hR_v hη_v hC_v hc_v hA_v hcone_v hfin_v hsum_v hzero_v hdg_v hfg_v hrep_v hbd_v hgsum_v using hex_var
  let V : Finset (Fin s × ℕ) := P.vars
  let R_all : ℝ := 1 + ∑ p ∈ V, R_v p
  let C_all : ℝ := 1 + ∑ p ∈ V, C_v p
  let A_all : ℝ := 1 + ∑ p ∈ V, A_v p
  let c_all : ℝ := (1 + ∑ p ∈ V, (c_v p)⁻¹)⁻¹
  let η_all : ℝ := (1 + ∑ p ∈ V, (η_v p)⁻¹)⁻¹
  have hR_all : 1 ≤ R_all := by dsimp [R_all]; linarith [Finset.sum_nonneg fun p (_ : p ∈ V) => (hR_v p).le]
  have hC_all : 1 ≤ C_all := by dsimp [C_all]; linarith [Finset.sum_nonneg fun p (_ : p ∈ V) => (hC_v p).le]
  have hA_all : 1 ≤ A_all := by dsimp [A_all]; linarith [Finset.sum_nonneg fun p (_ : p ∈ V) => (hA_v p).le]
  have hc_all_pos : 0 < c_all := inv_pos.mpr (by linarith [Finset.sum_nonneg fun p (_ : p ∈ V) => (inv_pos.mpr (hc_v p)).le])
  have hη_all_pos : 0 < η_all := inv_pos.mpr (by linarith [Finset.sum_nonneg fun p (_ : p ∈ V) => (inv_pos.mpr (hη_v p)).le])
  have hR_le : ∀ p ∈ V, R_v p ≤ R_all := fun p hp => by
    have := Finset.single_le_sum (f := R_v) (fun q _ => (hR_v q).le) hp; dsimp [R_all]; linarith
  have hC_le : ∀ p ∈ V, C_v p ≤ C_all := fun p hp => by
    have := Finset.single_le_sum (f := C_v) (fun q _ => (hC_v q).le) hp; dsimp [C_all]; linarith
  have hA_le : ∀ p ∈ V, A_v p ≤ A_all := fun p hp => by
    have := Finset.single_le_sum (f := A_v) (fun q _ => (hA_v q).le) hp; dsimp [A_all]; linarith
  have hc_le : ∀ p ∈ V, c_all ≤ c_v p := fun p hp => by
    have h1 : (c_v p)⁻¹ ≤ 1 + ∑ q ∈ V, (c_v q)⁻¹ := by
      have := Finset.single_le_sum (f := fun q => (c_v q)⁻¹) (fun q _ => (inv_pos.mpr (hc_v q)).le) hp; linarith
    simpa [c_all] using inv_anti₀ (inv_pos.mpr (hc_v p)) h1
  have hη_le : ∀ p ∈ V, η_all ≤ η_v p := fun p hp => by
    have h1 : (η_v p)⁻¹ ≤ 1 + ∑ q ∈ V, (η_v q)⁻¹ := by
      have := Finset.single_le_sum (f := fun q => (η_v q)⁻¹) (fun q _ => (inv_pos.mpr (hη_v q)).le) hp; linarith
    simpa [η_all] using inv_anti₀ (inv_pos.mpr (hη_v p)) h1
  -- Active rate sets `M_a a` and `U a = rateSumSet (M_a a) D_max`:
  let D_max : ℕ := P.totalDegree
  let M_a : ∀ a : Fin s, Set (sys a).Γ := fun a => {μ | ∃ j : ℕ, (a, j) ∈ V ∧ μ ∈ (F a j).support}
  have hMa_cone : ∀ a : Fin s, ∀ μ ∈ M_a a, c_all * ‖(sys a).val μ‖ ≤ ((sys a).val μ).re := by
    rintro a μ ⟨j, hj, hsup⟩
    exact le_trans (mul_le_mul_of_nonneg_right (hc_le (a, j) hj) (norm_nonneg _)) (hcone_v (a, j) μ hsup).2.2
  have hMa_fin : ∀ a : Fin s, ∀ B : ℝ, Set.Finite {μ ∈ M_a a | ((sys a).val μ).re ≤ B} := fun a B => by
    let J_a : Finset ℕ := (V.filter fun p => p.1 = a).image Prod.snd
    have hsub : {μ ∈ M_a a | ((sys a).val μ).re ≤ B} ⊆ ⋃ j ∈ J_a, {μ ∈ (F a j).support | ((sys a).val μ).re ≤ B} := by
      rintro μ ⟨⟨j, hj, hsup⟩, hle⟩
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨(a, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩) ⟨hsup, hle⟩
    exact (J_a.finite_toSet.biUnion fun j _ => hfin_v (a, j) B).subset hsub
  let U : ∀ a : Fin s, Set (sys a).Γ := fun a => rateSumSet (M_a a) D_max
  have hU_props : ∀ a : Fin s, (∀ μ ∈ U a, c_all * ‖(sys a).val μ‖ ≤ ((sys a).val μ).re) ∧
      (∀ B : ℝ, Set.Finite {μ ∈ U a | ((sys a).val μ).re ≤ B}) ∧ (U a).Countable :=
    fun a => rateSumSet_props (sys a).val (M_a a) hc_all_pos (hMa_cone a) (hMa_fin a) D_max
  -- Step 2: Uniform domination radius `r_all` and sector half-angle `θ_all`.
  let R_dom : ℝ := max R_all (4 * (2 * C_all + A_all + 1) / c_all)
  have hR_dom_ge1 : 1 ≤ R_dom := le_trans hR_all (le_max_left _ _)
  let r_all : ℝ := min (1 / 2) ((R_dom + 1)⁻¹)
  have hr_all_pos : 0 < r_all := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hr_all_le1 : r_all ≤ 1 / 2 := min_le_left _ _
  let θ_all : ℝ := min (min (Real.pi / (6 * (M : ℝ))) (η_all / (2 * (M : ℝ)))) (c_all / (4 * (M : ℝ)))
  have hθ_all_pos : 0 < θ_all := lt_min (lt_min (div_pos Real.pi_pos (by positivity))
    (div_pos hη_all_pos (by positivity))) (div_pos hc_all_pos (by positivity))
  have hθ_all_lt_pi2M : θ_all < Real.pi / (2 * (M : ℝ)) := by
    have h1 : θ_all ≤ Real.pi / (6 * (M : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h2 : Real.pi / (6 * (M : ℝ)) < Real.pi / (2 * (M : ℝ)) :=
      div_lt_div_of_pos_left Real.pi_pos (mul_pos two_pos hMp) (by linarith)
    linarith
  have hθ_all_lt_pi : θ_all < Real.pi := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hpi2 : Real.pi / (2 * (M : ℝ)) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    linarith [hθ_all_lt_pi2M]
  have hw_pow_in : ∀ (a : Fin s) {w : ℂ}, w ∈ openSector 0 r_all θ_all →
      R_dom < ‖w ^ (-(k_deg a : ℤ))‖ ∧ |Complex.arg (w ^ (-(k_deg a : ℤ)))| < min η_all (min (Real.pi / 6) (c_all / 4)) :=
      fun a _ hw =>
    multi_scale_hw_pow_in hM_pos (hk_spec a).1 (hk_spec a).2.1 hR_dom_ge1 hr_all_le1 (min_le_right _ _)
      hη_all_pos hc_all_pos (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _) hw
  -- Uniform domination bound on `‖exp(-val μ * z) * rep_v p μ z‖` for any `p ∈ V` and `w ∈ openSector 0 r_all θ_all`:
  have hterm_dom : ∀ p ∈ V, ∀ {w : ℂ}, w ∈ openSector 0 r_all θ_all → ∀ μ : (sys p.1).Γ,
      ‖Complex.exp (-((sys p.1).val μ) * w ^ (-(k_deg p.1 : ℤ))) * rep_v p μ (w ^ (-(k_deg p.1 : ℤ)))‖ ≤
        (C_all * (2 * ‖w ^ (-(k_deg p.1 : ℤ))‖) ^ C_all) *
          (if μ ∈ (F p.1 p.2).support then Real.exp (-A_v p * ‖(sys p.1).val μ‖) else 0) := fun p hp w hw μ => by
    by_cases hμ : μ ∈ (F p.1 p.2).support
    · simp only [hμ, ↓reduceIte]
      have hwin := hw_pow_in p.1 hw
      exact multi_scale_term_dom_aux (hC_v p) hC_all (hC_le p hp) hA_all (hA_le p hp) hc_all_pos hR_dom_ge1 (le_max_right _ _)
        hwin.1 (lt_of_lt_of_le hwin.2 (min_le_right _ _))
        (le_trans (mul_le_mul_of_nonneg_right (hc_le p hp) (norm_nonneg _)) (hcone_v p μ hμ).2.2)
        (hbd_v p μ hμ _ (lt_of_le_of_lt (le_trans (hR_le p hp) (le_max_left _ _)) hwin.1)
          (lt_of_lt_of_le (lt_of_lt_of_le hwin.2 (min_le_left _ _)) (hη_le p hp))).2
    · simp only [hμ, ↓reduceIte, mul_zero, hzero_v p μ hμ, norm_zero, le_rfl]
  -- Step 3: Explicit monomial product structure `I_m m`, `Fset m γ`, `rep_P γ w`, and exact matching.
  let I_m : ((Fin s × ℕ) →₀ ℕ) → Type := fun m => Σ p : m.support, Fin (m p)
  have hI_card : ∀ m ∈ P.support, Fintype.card (I_m m) ≤ D_max := fun m hm => by
    dsimp [I_m, D_max]; rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    have hsum_eq : ∑ p : m.support, m p.1 = m.sum fun _ k => k := by rw [Finsupp.sum, ← Finset.sum_coe_sort m.support]
    rw [hsum_eq]; exact MvPolynomial.le_totalDegree hm
  have hvar_in_V : ∀ m ∈ P.support, ∀ r : I_m m, r.1.1 ∈ V := fun m hm r =>
    (MvPolynomial.mem_vars_iff_mem_support r.1.1).mpr ⟨m, hm, r.1.2⟩
  let sumRate : ∀ m : (Fin s × ℕ) →₀ ℕ, (∀ r : I_m m, (sys r.1.1.1).Γ) → (∀ a : Fin s, (sys a).Γ) :=
    fun m τ a => ∑ r : I_m m, if h : r.1.1.1 = a then h ▸ τ r else 0
  have hmap_supp : ∀ (a : Fin s) (j : ℕ), (hahnMapRingHom (ιDeg a) (F a j)).support = (F a j).support := fun a j => by
    ext μ; simp only [HahnSeries.mem_support, hahnMapRingHom_coeff]
    exact map_ne_zero_iff (ιDeg a) (RingHom.injective (ιDeg a))
  have hF_fin_and_coeff : ∀ (m : (Fin s × ℕ) →₀ ℕ) (γ : ∀ a : Fin s, (sys a).Γ),
      let Fset : Set (∀ r : I_m m, (sys r.1.1.1).Γ) :=
        {τ | (∀ r : I_m m, τ r ∈ (F r.1.1.1 r.1.1.2).support) ∧ sumRate m τ = γ}
      Fset.Finite ∧ ∀ hF : Fset.Finite,
        (∏ r : I_m m, liftCoordSeries (Γ := fun a => (sys a).Γ) r.1.1.1
          (hahnMapRingHom (ιDeg r.1.1.1) (F r.1.1.1 r.1.1.2))).coeff γ =
        ∑ τ ∈ hF.toFinset, ∏ r : I_m m, ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r)) := fun m γ => by
    have h := finset_prod_liftCoordSeries_coeff (Γ := fun a => (sys a).Γ)
      (S := (Finset.univ : Finset (I_m m))) (coord := fun r => r.1.1.1)
      (H := fun r => hahnMapRingHom (ιDeg r.1.1.1) (F r.1.1.1 r.1.1.2))
      (val := fun a => (sys a).val)
      (fun r _ μ hμ => by
        rw [hmap_supp] at hμ
        exact le_trans (mul_nonneg (hc_v r.1.1).le (norm_nonneg _)) (hcone_v r.1.1 μ hμ).2.2)
      (fun r _ B => by simpa [hmap_supp] using hfin_v r.1.1 B) γ
    -- Transport between `(∀ i : Finset.univ, ...)` and `(∀ r : I_m m, ...)`:
    let e_u : (∀ r : I_m m, (sys r.1.1.1).Γ) ≃ (∀ i : (Finset.univ : Finset (I_m m)), (sys i.1.1.1.1).Γ) :=
      { toFun := fun τ i => τ i.1
        invFun := fun τ r => τ ⟨r, Finset.mem_univ r⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hset_eq : {τ : (∀ r : I_m m, (sys r.1.1.1).Γ) | (∀ r : I_m m, τ r ∈ (F r.1.1.1 r.1.1.2).support) ∧ sumRate m τ = γ} =
        e_u.symm '' {τ : (∀ i : (Finset.univ : Finset (I_m m)), (sys i.1.1.1.1).Γ) |
          (∀ i, τ i ∈ (hahnMapRingHom (ιDeg i.1.1.1.1) (F i.1.1.1.1 i.1.1.1.2)).support) ∧
          ∀ a : Fin s, (∑ i : (Finset.univ : Finset (I_m m)), if h : i.1.1.1.1 = a then h ▸ τ i else 0) = γ a} := by
      ext τ; constructor
      · rintro ⟨hsup, hsum⟩
        refine ⟨e_u τ, ⟨fun i => by rw [hmap_supp]; exact hsup i.1, fun a => ?_⟩, rfl⟩
        have hpt := congrFun hsum a; dsimp only [sumRate, e_u] at hpt ⊢; rw [← hpt]
        exact Finset.sum_coe_sort Finset.univ (fun r : I_m m => if h : r.1.1.1 = a then h ▸ τ r else 0)
      · rintro ⟨τ', ⟨hsup, hsum⟩, rfl⟩
        refine ⟨fun r => by have := hsup ⟨r, Finset.mem_univ r⟩; rwa [hmap_supp] at this, funext fun a => ?_⟩
        dsimp only [sumRate, e_u]; rw [← hsum a]
        exact (Finset.sum_coe_sort Finset.univ (fun r : I_m m => if h : r.1.1.1 = a then h ▸ τ' ⟨r, Finset.mem_univ r⟩ else 0)).symm
    refine ⟨by rw [hset_eq]; exact h.1.image _, fun hF => ?_⟩
    rw [h.2 h.1]
    refine Finset.sum_bij (fun τ' _ => e_u.symm τ') ?_ (fun _ _ _ _ hEq => e_u.symm.injective hEq) ?_ ?_
    · intro τ' hτ'; rw [Set.Finite.mem_toFinset, hset_eq]; exact ⟨τ', h.1.mem_toFinset.mp hτ', rfl⟩
    · intro τ hτ; rw [Set.Finite.mem_toFinset, hset_eq] at hτ
      rcases hτ with ⟨τ', hτ', rfl⟩; exact ⟨τ', h.1.mem_toFinset.mpr hτ', rfl⟩
    · intro τ' _; simp only [hahnMapRingHom_coeff]; dsimp only [e_u]
      exact Finset.prod_coe_sort Finset.univ (fun r : I_m m => ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ' ⟨r, Finset.mem_univ r⟩)))
  have hSP_coeff : ∀ γ : ∀ a : Fin s, (sys a).Γ,
      S_P.coeff γ = ∑ m ∈ P.support, ιPoly (P.coeff m) *
        ∑ τ ∈ (hF_fin_and_coeff m γ).1.toFinset, ∏ r : I_m m, ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r)) := fun γ => by
    dsimp [S_P]
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
    change (HahnSeries.C (ιPoly (P.coeff m)) * ∏ p ∈ m.support,
      (liftCoordSeries (Γ := fun a => (sys a).Γ) p.1 (hahnMapRingHom (ιDeg p.1) (F p.1 p.2))) ^ (m p)).coeff γ = _
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    congr 1
    have hprod_rew : ∏ p ∈ m.support,
        (liftCoordSeries (Γ := fun a => (sys a).Γ) p.1 (hahnMapRingHom (ιDeg p.1) (F p.1 p.2))) ^ (m p) =
        ∏ r : I_m m, liftCoordSeries (Γ := fun a => (sys a).Γ) r.1.1.1
          (hahnMapRingHom (ιDeg r.1.1.1) (F r.1.1.1 r.1.1.2)) :=
      finset_prod_pow_eq_sigma_prod m fun p : Fin s × ℕ =>
        liftCoordSeries (Γ := fun a => (sys a).Γ) p.1 (hahnMapRingHom (ιDeg p.1) (F p.1 p.2))
    rw [hprod_rew]
    exact (hF_fin_and_coeff m γ).2 (hF_fin_and_coeff m γ).1
  have hSP_supp_U : ∀ γ ∈ S_P.support, ∀ a : Fin s, γ a ∈ U a := fun γ hγ a => by
    have hne : S_P.coeff γ ≠ 0 := hγ
    rw [hSP_coeff γ] at hne
    obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsum_ne : ∑ τ ∈ (hF_fin_and_coeff m γ).1.toFinset,
        ∏ r : I_m m, ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r)) ≠ 0 := right_ne_zero_of_mul hm_ne
    have hF_ne : (hF_fin_and_coeff m γ).1.toFinset.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hsum_ne; exact hsum_ne rfl
    rcases hF_ne with ⟨τ, hτ⟩
    have hτm := (hF_fin_and_coeff m γ).1.mem_toFinset.mp hτ
    have hγa : γ a = ∑ r : I_m m, if h : r.1.1.1 = a then h ▸ τ r else 0 := (congrFun hτm.2 a).symm
    rw [hγa]
    refine sum_mem_rateSumSet Finset.univ (fun r : I_m m => if h : r.1.1.1 = a then h ▸ τ r else 0) (fun r _ => ?_) (hI_card m hm)
    by_cases hr : r.1.1.1 = a
    · simp only [hr, ↓reduceDIte]; right
      refine ⟨r.1.1.2, ?_, ?_⟩
      · have hv := hvar_in_V m hm r; cases hr; exact hv
      · have hs := hτm.1 r; cases hr; exact hs
    · simp [hr]
  -- Define holomorphic `rep_P γ w` on `openSector 0 r_all θ_all`:
  let rep_P : (∀ a : Fin s, (sys a).Γ) → ℂ → ℂ := fun γ w =>
    ∑ m ∈ P.support, (P.coeff m).eval (Complex.exp (-(w ^ M))) *
      ∑ τ ∈ (hF_fin_and_coeff m γ).1.toFinset, ∏ r : I_m m, rep_v r.1.1 (τ r) (w ^ (-(k_deg r.1.1.1 : ℤ)))
  have hrepP_diff : ∀ γ, DifferentiableOn ℂ (rep_P γ) (openSector 0 r_all θ_all) := fun γ w hw => by
    refine DifferentiableWithinAt.fun_sum fun m hm => ?_
    have hpoly : DifferentiableAt ℂ (fun z : ℂ => (P.coeff m).eval (Complex.exp (-(z ^ M)))) w :=
      ((P.coeff m).differentiable).differentiableAt.comp w ((differentiableAt_pow M).neg.cexp)
    refine hpoly.differentiableWithinAt.mul (DifferentiableWithinAt.fun_sum fun τ hτ => ?_)
    have hτm := (hF_fin_and_coeff m γ).1.mem_toFinset.mp hτ
    refine differentiableWithinAt_finset_prod Finset.univ
      (fun (r : I_m m) (z : ℂ) => rep_v r.1.1 (τ r) (z ^ (-(k_deg r.1.1.1 : ℤ)))) fun r _ => ?_
    have hwin := hw_pow_in r.1.1.1 hw
    have hrV := hvar_in_V m hm r
    have hrep_at := (hbd_v r.1.1 (τ r) (hτm.1 r) (w ^ (-(k_deg r.1.1.1 : ℤ)))
      (lt_of_le_of_lt (le_trans (hR_le _ hrV) (le_max_left _ _)) hwin.1)
      (lt_of_lt_of_le (lt_of_lt_of_le hwin.2 (min_le_left _ _)) (hη_le _ hrV))).1
    exact (hrep_at.comp w (differentiableAt_zpow.mpr (Or.inl (norm_pos_iff.mp hw.1)))).differentiableWithinAt
  have hpow_t_match : ∀ (a : Fin s) {t : ℝ}, 0 < t → t < 1 →
      (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg a : ℤ))) =
        ((((-Real.log t) ^ (-(1 : ℝ) / (((ds a).val : ℝ) - 1))) : ℝ) : ℂ) := fun a _ ht0 ht1 =>
    multi_scale_pow_t_match hM_pos (ds a).2 (hk_spec a).2.2 ht0 ht1
  have hexp_t_match : ∀ {t : ℝ}, 0 < t → t < 1 →
      Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M)) = (t : ℂ) := fun ht0 ht1 =>
    multi_scale_exp_t_match hM_pos ht0 ht1
  have hrepP_germ : ∀ γ, evalL (S_P.coeff γ) =
      (↑(fun t : ℝ => rep_P γ ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) := fun γ => by
    rw [hSP_coeff γ, map_sum]
    have hterm : ∀ m ∈ P.support,
        evalL (ιPoly (P.coeff m) * ∑ τ ∈ (hF_fin_and_coeff m γ).1.toFinset,
          ∏ r : I_m m, ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r))) =
        (↑(fun t : ℝ => (P.coeff m).eval (Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M))) *
          ∑ τ ∈ (hF_fin_and_coeff m γ).1.toFinset, ∏ r : I_m m,
            rep_v r.1.1 (τ r) (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) :=
        fun m _ => by
      rw [map_mul, map_sum]
      have hp_eq : evalL (ιPoly (P.coeff m)) =
          (↑(fun t : ℝ => (P.coeff m).eval (Complex.exp (-(((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ M)))) : GermOneMinus) := by
        have h1 : evalL (ιPoly (P.coeff m)) = polyToGermOneMinus (P.coeff m) := by
          simpa using RingHom.congr_fun heval_poly (P.coeff m)
        rw [h1]
        exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => by
          dsimp only; rw [hexp_t_match ht.1 ht.2])
      have hfac_eq : ∀ τ ∈ (hF_fin_and_coeff m γ).1.toFinset,
          evalL (∏ r : I_m m, ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r))) =
          (↑(fun t : ℝ => ∏ r : I_m m,
            rep_v r.1.1 (τ r) (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) :=
          fun τ _ => by
        rw [map_prod]
        have hr_eq : ∀ r : I_m m, evalL (ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r))) =
            (↑(fun t : ℝ => rep_v r.1.1 (τ r) (((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ) ^ (-(k_deg r.1.1.1 : ℤ)))) : GermOneMinus) :=
            fun r => by
          have h1 : evalL (ιDeg r.1.1.1 ((F r.1.1.1 r.1.1.2).coeff (τ r))) = (sys r.1.1.1).eval ((F r.1.1.1 r.1.1.2).coeff (τ r)) := by
            simpa using RingHom.congr_fun (heval_deg r.1.1.1) _
          rw [h1, hrep_v r.1.1 (τ r)]
          exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => by
            dsimp only; rw [hpow_t_match r.1.1.1 ht.1 ht.2])
        simp_rw [hr_eq]
        exact germ_finset_prod Finset.univ _
      rw [hp_eq, Finset.sum_congr rfl hfac_eq, germ_finset_sum]; rfl
    rw [Finset.sum_congr rfl hterm, germ_finset_sum]
  -- Vanishing of `rep_P γ` on the ENTIRE sector `openSector 0 r_all θ_all` whenever `γ ∉ S_P.support`!
  have hrepP_zero_off : ∀ γ, γ ∉ S_P.support → ∀ w ∈ openSector 0 r_all θ_all, rep_P γ w = 0 := fun γ hγ => by
    have hcoeff0 : S_P.coeff γ = 0 := by by_contra hne; exact hγ hne
    have hgerm0 : (↑(fun t : ℝ => rep_P γ ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) =
        (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus) := by rw [← hrepP_germ γ, hcoeff0, map_zero]; rfl
    obtain ⟨ε, hε, hzero⟩ := (germ_eq_iff_small_w hM_pos (g₁ := rep_P γ) (g₂ := fun _ => (0 : ℂ))).mp hgerm0
    exact eqOn_zero_openSector_of_Ioo hr_all_pos hθ_all_pos hθ_all_lt_pi.le hε (hrepP_diff γ) hzero
  -- Step 4: Exact analytic vanishing `∑' γ, exp(-∑ a, val(γ a) w^{-k_a}) * rep_P γ w = 0` on `openSector 0 r_all θ_all`.
  have hGP_zero_tsum := multi_scale_GP_zero_and_tsum
    (R_all := R_all) (C_all := C_all) (η_all := η_all) (R_dom := R_dom) (r_all := r_all) (θ_all := θ_all)
    hM_pos ds sys k_deg hk_spec f F P hP_eval0
    R_v η_v A_v g_v rep_v hsum_v hzero_v hdg_v hfg_v hgsum_v (le_max_left _ _) hr_all_pos hθ_all_pos hθ_all_lt_pi
    hR_le hη_le (fun a _ hw => ⟨(hw_pow_in a hw).1, lt_of_lt_of_le (hw_pow_in a hw).2 (min_le_left _ _)⟩)
    hterm_dom (fun m γ => (hF_fin_and_coeff m γ).1)
  -- Steps 5–8: Generic tilt angle, lex-min `γ⁰`, tilted-ray lower bound, and small-`ρ` contradiction.
  exact multi_scale_tilted_ray_contradiction
    (R_all := R_all) (C_all := C_all) (A_all := A_all) (c_all := c_all) (η_all := η_all)
    (R_dom := R_dom) (r_all := r_all) (θ_all := θ_all)
    hs_pos hM_pos ds sys k_deg hk_spec a_ord ha_ord_anti
    evalL hL_lower F P S_P hSP_ne R_v η_v C_v A_v rep_v hC_v hsum_v hbd_v
    hC_all hc_all_pos hR_dom_ge1 (le_max_left _ _) (le_max_right _ _)
    hr_all_pos hr_all_le1 (min_le_right _ _) hθ_all_pos hθ_all_lt_pi2M hθ_all_lt_pi
    (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
    hR_le hC_le hA_le hη_le hw_pow_in M_a (fun a j hj μ hμ => ⟨j, hj, hμ⟩)
    U (fun _ => rfl) hU_props hSP_supp_U (fun m γ => (hF_fin_and_coeff m γ).1)
    hI_card hvar_in_V rep_P (fun _ _ => rfl) hrepP_diff hrepP_germ hrepP_zero_off hGP_zero_tsum

/-- **Main Theorem (Stage-2 Obligation A Discharged Unconditionally — paper Section 3.5):**
For ANY finite list of distinct scales `ds : Fin s → {d : ℕ // 3 ≤ d}`, ANY `RateExpansionSystem`
per scale, and ANY germs with exact sectorial exponential-rate expansions, analytic vanishing of a
polynomial `P ∈ (ℂ[X])[Y_{a, j}]` in `GermOneMinus` implies formal vanishing in the joint
multi-scale rate ring `HahnSeries (Π a, (sys a).Γ) L`. -/
theorem analyticRateExpansionUniqueness_proved : AnalyticRateExpansionUniqueness := by
  intro s ds hds_inj sys f F hExp
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨RatFunc ℂ, inferInstance, ratFuncToGermOneMinus, algebraMap ℂ[X] (RatFunc ℂ),
      fun a => Fin.elim0 a, RingHom.ext fun Q => ratFuncToGermOneMinus_algebraMap Q,
      fun a => Fin.elim0 a, fun P hP0 => ?_⟩
    have hP_const : P = MvPolynomial.C (P.coeff 0) := by
      ext m; have hm0 : m = 0 := by ext p; exact Fin.elim0 p.1
      subst hm0; simp
    rw [hP_const, MvPolynomial.eval₂_C] at hP0
    have hc0 : P.coeff 0 = 0 := polyToGermOneMinus_injective (by simpa using hP0)
    rw [hP_const, hc0, map_zero, map_zero, map_zero]
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
  obtain ⟨M, k_deg, a_ord, L, instFieldL, evalL, ιPoly, ιDeg, hM_pos, hk_spec, ha_ord_anti,
    heval_poly, heval_deg, hL_lower⟩ := build_amplitude_field hs_pos ds hds_inj sys
  exact ⟨L, instFieldL, evalL, ιPoly, ιDeg, heval_poly, heval_deg, fun P hP_eval0 =>
    multi_scale_tail_contradiction hs_pos ds sys hM_pos k_deg hk_spec a_ord ha_ord_anti
      evalL ιPoly ιDeg heval_poly heval_deg hL_lower f F hExp P hP_eval0⟩

/-!
## Section 6: Non-Vacuity Inhabitation Witnesses
-/

/-- Concrete non-vacuous `RateExpansionSystem d` for every `d ≥ 3`,
with `Γ = ℤ`, `val n = (n : ℂ)`, `Ld = ℂ`, constant germs `eval`, and constant Laurent series
`asymp = HahnSeries.C`, satisfying the `asymp`-to-`hGevrey` coupling. -/
abbrev trivialRateExpansionSystem (d : ℕ) (hd : 3 ≤ d) : RateExpansionSystem d where
  Γ := ℤ
  instAddCommGroup := inferInstance
  instLinearOrder := inferInstance
  instOrdered := inferInstance
  val := { toFun := fun n : ℤ => (n : ℂ), map_zero' := Int.cast_zero, map_add' := Int.cast_add }
  hval_inj := Int.cast_injective
  Ld := ℂ
  instField := inferInstance
  instCharZero := inferInstance
  eval := polyToGermOneMinus.comp Polynomial.C
  asymp := HahnSeries.C
  hasymp := fun a b h => by
    simpa [HahnSeries.C_apply] using congrArg (fun S : HahnSeries ℤ ℂ => S.coeff 0) h
  hGevrey := fun M hM hdM h2d c => by
    have hd1_pos : 0 < d - 1 := by omega
    have h2d_le : 2 * (d - 1) ≤ M := Nat.le_of_dvd hM h2d
    have hk_pos : 0 < M / (d - 1) := Nat.div_pos (by omega) hd1_pos
    have hlcm_dvd : Nat.lcm d (2 * (d - 1)) ∣ M := Nat.lcm_dvd hdM h2d
    have hlcm_pos : 0 < Nat.lcm d (2 * (d - 1)) := Nat.pos_of_ne_zero fun h0 =>
      hM.ne' (by rw [h0, zero_dvd_iff] at hlcm_dvd; exact hlcm_dvd)
    have hq_pos : 0 < M / Nat.lcm d (2 * (d - 1)) :=
      Nat.div_pos (Nat.le_of_dvd hM hlcm_dvd) hlcm_pos
    let qZ : ℤ := ((M / Nat.lcm d (2 * (d - 1)) : ℕ) : ℤ)
    have hqZ : (0 : ℤ) < qZ := Nat.cast_pos.mpr hq_pos
    let k_emb : ℤ ↪o ℤ :=
      OrderEmbedding.ofStrictMono (fun n : ℤ => qZ * n) fun _ _ hlt =>
        mul_lt_mul_of_pos_left hlt hqZ
    have h1g : (↑(fun _ : ℝ => (1 : ℂ)) : GermOneMinus) = (1 : GermOneMinus) :=
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
    have h1s : (HahnSeries.C (1 : ℂ) : HahnSeries ℤ ℂ) = 1 := map_one HahnSeries.C
    refine ⟨(↑(fun _ : ℝ => c) : GermOneMinus), (1 : GermOneMinus),
      HahnSeries.C c, (1 : HahnSeries ℤ ℂ), k_emb, one_ne_zero, fun _ => rfl,
      hasSectorGevreyAsymp_const (M := M) hk_pos c,
      by rw [← h1g, ← h1s]; exact hasSectorGevreyAsymp_const (M := M) hk_pos 1, ?_, ?_⟩
    · rw [mul_one]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => Polynomial.eval_C)
    · rw [mul_one]
      ext m
      by_cases hm : m = 0
      · subst hm
        have hk0 : k_emb 0 = 0 := by
          change qZ * 0 = 0; ring
        calc (HahnSeries.embDomain k_emb (HahnSeries.C c)).coeff 0
            = (HahnSeries.embDomain k_emb (HahnSeries.C c)).coeff (k_emb 0) := by rw [hk0]
          _ = (HahnSeries.C c).coeff 0 := HahnSeries.embDomain_coeff
      · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm]
        by_cases hr : m ∈ Set.range k_emb
        · rcases hr with ⟨n, rfl⟩
          rw [HahnSeries.embDomain_coeff]
          have hn : n ≠ 0 := fun h0 => hm (by
            rw [h0]; change qZ * 0 = 0; ring)
          exact HahnSeries.coeff_single_of_ne hn
        · exact HahnSeries.embDomain_of_notMem_range hr

/-- Non-vacuity witness 1: the constant germ `f = 1` with `F = 1` satisfies
`HasExactRateExpansion` in `trivialRateExpansionSystem d hd`. -/
theorem hasExactRateExpansion_one (d : ℕ) (hd : 3 ≤ d) :
    HasExactRateExpansion d (trivialRateExpansionSystem d hd).val
      (trivialRateExpansionSystem d hd).eval 1 1 := by
  have hsupp : ∀ γ : ℤ, γ ∈ (1 : HahnSeries ℤ ℂ).support ↔ γ = 0 := fun γ => by
    rw [HahnSeries.mem_support, HahnSeries.coeff_one]
    by_cases h : γ = 0
    · simp [h]
    · simp [h]
  refine ⟨fun γ hγ => by
      have h0 := (hsupp γ).mp hγ; subst h0; exact ⟨le_rfl, fun h => absurd rfl h⟩,
    1, 1, 1, 1, 1, fun _ => (1 : ℂ), fun γ _ => if γ = 0 then (1 : ℂ) else 0,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, ?_, fun _ _ _ => differentiableAt_const (1 : ℂ),
    Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl), ?_, ?_, ?_⟩
  · intro γ hγ
    have h0 := (hsupp γ).mp hγ; subst h0
    change 1 * ‖((0 : ℤ) : ℂ)‖ ≤ (((0 : ℤ) : ℂ)).re
    simp
  · intro _
    exact (Set.finite_singleton (0 : ℤ)).subset fun γ hγ => (hsupp γ).mp hγ.1
  · exact summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun γ hγ => by
      have hne : γ ≠ 0 := Finset.notMem_singleton.mp hγ
      have hns : γ ∉ (1 : HahnSeries ℤ ℂ).support := (hsupp γ).not.mpr hne
      simp only [hns, ↓reduceIte]
  · intro γ hγ _
    have hne : γ ≠ 0 := fun h => hγ ((hsupp γ).mpr h)
    simp only [hne, ↓reduceIte]
  · intro γ
    rw [HahnSeries.coeff_one]
    by_cases h : γ = 0
    · simp only [h, ↓reduceIte]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => Polynomial.eval_C)
    · simp only [h, ↓reduceIte]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => Polynomial.eval_C)
  · intro γ hγ p _ _
    have h0 := (hsupp γ).mp hγ; subst h0
    simp only [↓reduceIte]
    refine ⟨differentiableAt_const (1 : ℂ), ?_⟩
    change ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖p‖ + ‖((0 : ℤ) : ℂ)‖) ^ (1 : ℝ) * Real.exp (1 * ‖((0 : ℤ) : ℂ)‖)
    simp only [Int.cast_zero, norm_zero, add_zero, Real.rpow_one, mul_zero, Real.exp_zero, mul_one,
      one_mul, norm_one]
    linarith [norm_nonneg p]
  · intro p _ _
    refine ⟨summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun γ hγ => by
        have hne : γ ≠ 0 := Finset.notMem_singleton.mp hγ
        simp only [hne, ↓reduceIte, mul_zero], ?_⟩
    dsimp only
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro γ hγ; simp only [hγ, ↓reduceIte, mul_zero]

/-- Non-vacuity witness 2: every nontrivial exponential germ `f = exp(-m * p)`
(`m > 0`) with `F = HahnSeries.single (m : ℤ) 1` satisfies `HasExactRateExpansion`. -/
theorem hasExactRateExpansion_exp_neg (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (hm : 0 < m) :
    HasExactRateExpansion d (trivialRateExpansionSystem d hd).val
      (trivialRateExpansionSystem d hd).eval
      (↑(fun t : ℝ => Complex.exp (-((m : ℤ) : ℂ) *
        ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ))) : GermOneMinus)
      (HahnSeries.single (m : ℤ) (1 : ℂ)) := by
  have hsupp : ∀ γ : ℤ, γ ∈ (HahnSeries.single (m : ℤ) (1 : ℂ)).support ↔ γ = (m : ℤ) := fun γ => by
    rw [HahnSeries.mem_support]
    by_cases h : γ = (m : ℤ)
    · subst h; rw [HahnSeries.coeff_single_same]; simp
    · rw [HahnSeries.coeff_single_of_ne h]; simp [h]
  refine ⟨fun γ hγ => by
      have h0 := (hsupp γ).mp hγ; subst h0
      refine ⟨Int.natCast_nonneg m, fun _ => ?_⟩
      change 0 < (((m : ℤ) : ℂ)).re
      rw [Complex.intCast_re, Int.cast_natCast]; exact_mod_cast hm,
    1, 1, 1, 1, 1, fun p : ℂ => Complex.exp (-((m : ℤ) : ℂ) * p),
    fun γ _ => if γ = (m : ℤ) then (1 : ℂ) else 0,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, ?_, fun p _ _ => (differentiableAt_id.const_mul (-((m : ℤ) : ℂ))).cexp,
    rfl, ?_, ?_, ?_⟩
  · intro γ hγ
    have h0 := (hsupp γ).mp hγ; subst h0
    change 1 * ‖((m : ℤ) : ℂ)‖ ≤ (((m : ℤ) : ℂ)).re
    rw [one_mul, Complex.intCast_re, Int.cast_natCast, Int.cast_natCast, Complex.norm_natCast]
  · intro _
    exact (Set.finite_singleton (m : ℤ)).subset fun γ hγ => (hsupp γ).mp hγ.1
  · exact summable_of_ne_finset_zero (s := {(m : ℤ)}) fun γ hγ => by
      have hne : γ ≠ (m : ℤ) := Finset.notMem_singleton.mp hγ
      have hns : γ ∉ (HahnSeries.single (m : ℤ) (1 : ℂ)).support := (hsupp γ).not.mpr hne
      simp only [hns, ↓reduceIte]
  · intro γ hγ _
    have hne : γ ≠ (m : ℤ) := fun h => hγ ((hsupp γ).mpr h)
    simp only [hne, ↓reduceIte]
  · intro γ
    by_cases h : γ = (m : ℤ)
    · subst h; rw [HahnSeries.coeff_single_same]; simp only [↓reduceIte]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => Polynomial.eval_C)
    · rw [HahnSeries.coeff_single_of_ne h]; simp only [h, ↓reduceIte]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => Polynomial.eval_C)
  · intro γ hγ p _ _
    have h0 := (hsupp γ).mp hγ; subst h0
    simp only [↓reduceIte]
    refine ⟨differentiableAt_const (1 : ℂ), ?_⟩
    change ‖(1 : ℂ)‖ ≤ 1 * (1 + ‖p‖ + ‖((m : ℤ) : ℂ)‖) ^ (1 : ℝ) * Real.exp (1 * ‖((m : ℤ) : ℂ)‖)
    rw [norm_one, one_mul, one_mul, Real.rpow_one]
    have h1 : (1 : ℝ) ≤ 1 + ‖p‖ + ‖((m : ℤ) : ℂ)‖ := by linarith [norm_nonneg p, norm_nonneg (((m : ℤ) : ℂ))]
    have h2 : (1 : ℝ) ≤ Real.exp ‖((m : ℤ) : ℂ)‖ := Real.one_le_exp (norm_nonneg _)
    nlinarith
  · intro p _ _
    refine ⟨summable_of_ne_finset_zero (s := {(m : ℤ)}) fun γ hγ => by
        have hne : γ ≠ (m : ℤ) := Finset.notMem_singleton.mp hγ
        simp only [hne, ↓reduceIte, mul_zero], ?_⟩
    dsimp only
    rw [tsum_eq_single (m : ℤ)]
    · simp
    · intro γ hγ; simp only [hγ, ↓reduceIte, mul_zero]

/-- End-to-end non-vacuity sanity theorem: for any finite injective family of
degrees `d ≥ 3`, the full hypothesis package of `AnalyticRateExpansionUniqueness` is simultaneously
satisfied by concrete germs containing both `1` (`j = 0`) and nontrivial exponentials `exp(-j * p)`
(`j ≥ 1`), and `analyticRateExpansionUniqueness_proved` yields the uniqueness conclusion. -/
theorem analyticRateExpansionUniqueness_nonvacuous {s : ℕ}
    (ds : Fin s → {d : ℕ // 3 ≤ d}) (hds_inj : Function.Injective ds) :
    let sys := fun a : Fin s => trivialRateExpansionSystem (ds a).val (ds a).property
    let f : Fin s → ℕ → GermOneMinus := fun a j =>
      if j = 0 then (1 : GermOneMinus)
      else (↑(fun t : ℝ => Complex.exp (-((j : ℤ) : ℂ) *
        ((((-Real.log t) ^ (-(1 : ℝ) / (((ds a).val : ℝ) - 1))) : ℝ) : ℂ))) : GermOneMinus)
    let F : ∀ a : Fin s, ℕ → HahnSeries (sys a).Γ (sys a).Ld := fun _ j =>
      if j = 0 then (1 : HahnSeries ℤ ℂ) else HahnSeries.single (j : ℤ) (1 : ℂ)
    (∀ (a : Fin s) (j : ℕ),
      HasExactRateExpansion (ds a).val (sys a).val (sys a).eval (f a j) (F a j)) ∧
    ∃ (L : Type) (_ : Field L)
      (evalL : L →+* GermOneMinus)
      (ιPoly : ℂ[X] →+* L)
      (ιDeg : ∀ a : Fin s, (sys a).Ld →+* L),
      evalL.comp ιPoly = polyToGermOneMinus ∧
      (∀ a : Fin s, evalL.comp (ιDeg a) = (sys a).eval) ∧
      ∀ (P : MvPolynomial (Fin s × ℕ) ℂ[X]),
        MvPolynomial.eval₂ polyToGermOneMinus (fun p : Fin s × ℕ => f p.1 p.2) P = 0 →
        MvPolynomial.aeval
          (fun p : Fin s × ℕ =>
            liftCoordSeries (Γ := fun a => (sys a).Γ) p.1
              (hahnMapRingHom (ιDeg p.1) (F p.1 p.2)))
          (MvPolynomial.map ιPoly P) = 0 := by
  intro sys f F
  have hExp : ∀ (a : Fin s) (j : ℕ),
      HasExactRateExpansion (ds a).val (sys a).val (sys a).eval (f a j) (F a j) := fun a j => by
    by_cases hj : j = 0
    · simp only [f, F, hj, ↓reduceIte]
      exact hasExactRateExpansion_one (ds a).val (ds a).property
    · simp only [f, F, hj, ↓reduceIte]
      exact hasExactRateExpansion_exp_neg (ds a).val (ds a).property j (Nat.pos_of_ne_zero hj)
  exact ⟨hExp, analyticRateExpansionUniqueness_proved ds hds_inj sys f F hExp⟩

end ChowlaChowla
