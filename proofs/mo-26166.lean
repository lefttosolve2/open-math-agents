import OMAStatements.S_mo_26166
import Mathlib

namespace OMA.S_mo_26166

lemma exists_perm_lt {n : ℕ} {i j : Fin n} (h : i ≠ j) : ∃ r : Ranking n, r i < r j := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨1, by simpa using h1⟩
  · exact ⟨Equiv.swap i j, by simpa using h1⟩

lemma prob_eq_sum {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j = ∑ r : Ranking n, if r i < r j then w r else 0 := by
  unfold prob
  rw [if_neg h, Finset.sum_filter]

lemma prob_pos {n : ℕ} {w : Weight n} (hw : ∀ r, 0 < w r) (i j : Fin n) :
    0 < prob n w i j := by
  by_cases h : i = j
  · unfold prob
    rw [if_pos h]
    norm_num
  · unfold prob
    rw [if_neg h]
    obtain ⟨r, hr⟩ := exists_perm_lt h
    apply Finset.sum_pos
    · intro r _
      exact hw r
    · exact ⟨r, by simp [hr]⟩

lemma prob_add {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j + prob n w j i = ∑ r : Ranking n, w r := by
  rw [prob_eq_sum w h, prob_eq_sum w (Ne.symm h), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hne : r i ≠ r j := fun e => h (r.injective e)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [if_pos h1, if_neg (not_lt.mpr (le_of_lt h1))]
    ring
  · rw [if_neg (not_lt.mpr (le_of_lt h1)), if_pos h1]
    ring

lemma weight_le_one {n : ℕ} {v : Weight n} (hv : admissible n v) (r : Ranking n) :
    v r ≤ 1 := by
  rw [← hv.2]
  exact Finset.single_le_sum (fun r _ => (hv.1 r).le) (Finset.mem_univ r)

lemma prob_lt_one {n : ℕ} {v : Weight n} (hv : admissible n v) (i j : Fin n) :
    prob n v i j < 1 := by
  by_cases h : i = j
  · unfold prob
    rw [if_pos h]
    norm_num
  · have h1 := prob_add v h
    rw [hv.2] at h1
    have h2 := prob_pos hv.1 j i
    linarith

lemma triangle {n : ℕ} (w : Weight n) (hw : ∀ r, 0 < w r) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∑ r : Ranking n, w r ≤ prob n w i j + prob n w j k + prob n w k i ∧
    prob n w i j + prob n w j k + prob n w k i ≤ 2 * ∑ r : Ranking n, w r := by
  rw [prob_eq_sum w hij, prob_eq_sum w hjk, prob_eq_sum w hki, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro r _
    have hpos := hw r
    have h1 : r i ≠ r j := fun e => hij (r.injective e)
    by_cases a : r i < r j <;> by_cases b : r j < r k <;> by_cases c : r k < r i <;>
      simp only [a, b, c, if_true, if_false] <;>
      first
        | linarith
        | exact absurd (le_antisymm (le_trans (not_lt.mp c) (not_lt.mp b)) (not_lt.mp a)) h1
  · apply Finset.sum_le_sum
    intro r _
    have hpos := hw r
    by_cases a : r i < r j <;> by_cases b : r j < r k <;> by_cases c : r k < r i <;>
      simp only [a, b, c, if_true, if_false] <;>
      first
        | linarith
        | exact absurd (lt_trans (lt_trans a b) c) (lt_irrefl _)

lemma log_mid_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have h : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 := Real.log_le_log (mul_pos ha hb) h
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

lemma log_mid_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Real.log a + Real.log b) / 2 < Real.log ((a + b) / 2) := by
  have h : a * b < ((a + b) / 2) ^ 2 := by
    have h0 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h1 : 0 < (a - b) ^ 2 := by positivity
    nlinarith
  have h2 := Real.log_lt_log (mul_pos ha hb) h
  rw [Real.log_mul ha.ne' hb.ne', Real.log_pow] at h2
  push_cast at h2
  linarith

noncomputable def partA (n : ℕ) (W : Fin n → Fin n → ℕ) (w : Weight n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i = j then 0 else (W i j : ℝ) * Real.log (prob n w i j)

noncomputable def partB (n : ℕ) (w : Weight n) : ℝ := ∑ r : Ranking n, Real.log (w r)

lemma loss_eq (n : ℕ) (W : Fin n → Fin n → ℕ) (lam : ℝ) (w : Weight n) :
    loss n W lam w = -(partA n W w) - lam * partB n w := rfl

lemma loss_lower {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam)
    {v : Weight n} (hv : admissible n v) (r0 : Ranking n) :
    -(lam * Real.log (v r0)) ≤ loss n W lam v := by
  rw [loss_eq]
  have hA : partA n W v ≤ 0 := by
    unfold partA
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    split_ifs with h
    · exact le_refl _
    · apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      exact Real.log_nonpos (prob_pos hv.1 i j).le (prob_lt_one hv i j).le
  have hB : partB n v ≤ Real.log (v r0) := by
    unfold partB
    have h1 : (∑ r : Ranking n, Real.log (v r)) ≤
        ∑ r : Ranking n, if r = r0 then Real.log (v r0) else 0 := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs with h
      · rw [h]
      · exact Real.log_nonpos (hv.1 r).le (weight_le_one hv r)
    simpa using h1
  have h3 := mul_le_mul_of_nonneg_left hB hlam.le
  linarith

lemma prob_mid {n : ℕ} (v w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n (fun r => (v r + w r) / 2) i j = (prob n v i j + prob n w i j) / 2 := by
  rw [prob_eq_sum _ h, prob_eq_sum _ h, prob_eq_sum _ h, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> ring

lemma partA_mid {n : ℕ} (W : Fin n → Fin n → ℕ) {v w : Weight n}
    (hv : ∀ r, 0 < v r) (hw : ∀ r, 0 < w r) :
    (partA n W v + partA n W w) / 2 ≤ partA n W (fun r => (v r + w r) / 2) := by
  unfold partA
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp only [if_neg h]
    rw [prob_mid v w h]
    have h1 := log_mid_le (prob_pos hv i j) (prob_pos hw i j)
    have hW : (0 : ℝ) ≤ (W i j : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 hW
    linarith

lemma partB_mid {n : ℕ} {v w : Weight n} (hv : ∀ r, 0 < v r) (hw : ∀ r, 0 < w r)
    (hne : v ≠ w) :
    (partB n v + partB n w) / 2 < partB n (fun r => (v r + w r) / 2) := by
  unfold partB
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hne
  apply Finset.sum_lt_sum
  · intro r _
    exact log_mid_le (hv r) (hw r)
  · exact ⟨r0, Finset.mem_univ _, log_mid_lt (hv r0) (hw r0) hr0⟩

lemma loss_mid {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam)
    {v w : Weight n} (hv : ∀ r, 0 < v r) (hw : ∀ r, 0 < w r) (hne : v ≠ w) :
    loss n W lam (fun r => (v r + w r) / 2) < (loss n W lam v + loss n W lam w) / 2 := by
  rw [loss_eq, loss_eq, loss_eq]
  have h1 := partA_mid W hv hw
  have h2 := partB_mid hv hw hne
  have h3 := mul_lt_mul_of_pos_left h2 hlam
  linarith

lemma admissible_mid {n : ℕ} {v w : Weight n} (hv : admissible n v) (hw : admissible n w) :
    admissible n (fun r => (v r + w r) / 2) := by
  refine ⟨fun r => ?_, ?_⟩
  · have h1 := hv.1 r
    have h2 := hw.1 r
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hv.2, hw.2]
    norm_num

lemma continuousOn_loss (n : ℕ) (W : Fin n → Fin n → ℕ) (lam : ℝ) :
    ContinuousOn (fun w : Weight n => loss n W lam w) {w : Weight n | ∀ r, 0 < w r} := by
  have hA : ContinuousOn (fun w : Weight n => partA n W w)
      {w : Weight n | ∀ r, 0 < w r} := by
    unfold partA
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    by_cases h : i = j
    · simp only [if_pos h]
      exact continuousOn_const
    · simp only [if_neg h]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · have he : (fun w : Weight n => prob n w i j) =
            fun w => ∑ r : Ranking n, if r i < r j then w r else 0 := by
          funext w
          exact prob_eq_sum w h
        rw [he]
        apply Continuous.continuousOn
        apply continuous_finset_sum
        intro r _
        split_ifs
        · exact continuous_apply r
        · exact continuous_const
      · intro w hw
        exact (prob_pos hw i j).ne'
  have hB : ContinuousOn (fun w : Weight n => partB n w)
      {w : Weight n | ∀ r, 0 < w r} := by
    unfold partB
    apply continuousOn_finset_sum
    intro r _
    apply ContinuousOn.log
    · exact (continuous_apply r).continuousOn
    · intro w hw
      exact (hw r).ne'
  have he : (fun w : Weight n => loss n W lam w) =
      fun w => -(partA n W w) - lam * partB n w := by
    funext w
    rfl
  rw [he]
  exact (hA.neg).sub (continuousOn_const.mul hB)

lemma exists_min (n : ℕ) (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : Weight n, admissible n w ∧
      ∀ v : Weight n, admissible n v → loss n W lam w ≤ loss n W lam v := by
  have hNpos : 0 < (Fintype.card (Ranking n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  obtain ⟨w0, hw0adm⟩ : ∃ w0 : Weight n, admissible n w0 := by
    refine ⟨fun _ => 1 / (Fintype.card (Ranking n) : ℝ), fun r => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = loss n W lam w0 := ⟨_, rfl⟩
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ r, δ ≤ w0 r) ∧
      δ ≤ Real.exp (-L0 / lam) := by
    obtain ⟨m, hm, hm2⟩ : ∃ m : ℝ, 0 < m ∧ ∀ r, m ≤ w0 r := by
      obtain ⟨r1, -, hr1⟩ := Finset.exists_min_image Finset.univ w0
        ⟨1, Finset.mem_univ _⟩
      exact ⟨w0 r1, hw0adm.1 r1, fun r => hr1 r (Finset.mem_univ r)⟩
    refine ⟨min m (Real.exp (-L0 / lam)), lt_min hm (Real.exp_pos _), ?_, min_le_right _ _⟩
    intro r
    exact le_trans (min_le_left _ _) (hm2 r)
  have hKc : IsCompact ((Set.univ.pi fun _ : Ranking n => Set.Icc δ 1) ∩
      {w : Weight n | ∑ r, w r = 1}) := by
    apply IsCompact.inter_right
    · exact isCompact_univ_pi (fun _ => isCompact_Icc)
    · exact isClosed_eq (continuous_finset_sum _ (fun r _ => continuous_apply r))
        continuous_const
  have hKpos : ((Set.univ.pi fun _ : Ranking n => Set.Icc δ 1) ∩
      {w : Weight n | ∑ r, w r = 1}) ⊆ {w : Weight n | ∀ r, 0 < w r} := by
    intro w hw r
    have h1 := (hw.1 r (Set.mem_univ r)).1
    linarith
  have hw0K : w0 ∈ ((Set.univ.pi fun _ : Ranking n => Set.Icc δ 1) ∩
      {w : Weight n | ∑ r, w r = 1}) :=
    ⟨fun r _ => ⟨hδ1 r, weight_le_one hw0adm r⟩, hw0adm.2⟩
  obtain ⟨w, hwK, hwmin⟩ := hKc.exists_isMinOn ⟨w0, hw0K⟩
    ((continuousOn_loss n W lam).mono hKpos)
  have hwmin' := isMinOn_iff.mp hwmin
  have hwadm : admissible n w := ⟨hKpos hwK, hwK.2⟩
  refine ⟨w, hwadm, ?_⟩
  intro v hv
  by_cases hvK : ∀ r, δ ≤ v r
  · exact hwmin' v ⟨fun r _ => ⟨hvK r, weight_le_one hv r⟩, hv.2⟩
  · push_neg at hvK
    obtain ⟨r, hr⟩ := hvK
    have h1 := loss_lower W hlam hv r
    have h2 : Real.log (v r) < Real.log δ := Real.log_lt_log (hv.1 r) hr
    have h3 : Real.log δ ≤ -L0 / lam := by
      have h := Real.log_le_log hδpos hδ2
      rwa [Real.log_exp] at h
    have h4 : lam * Real.log δ ≤ -L0 := by
      have h := mul_le_mul_of_nonneg_left h3 hlam.le
      have he : lam * (-L0 / lam) = -L0 := by
        field_simp
      rwa [he] at h
    have h5 : loss n W lam w ≤ L0 := by
      rw [hL0]
      exact hwmin' w0 hw0K
    have h6 := mul_lt_mul_of_pos_left h2 hlam
    linarith

end OMA.S_mo_26166

open OMA.S_mo_26166 in
theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lam hlam
  obtain ⟨w, hw, hmin⟩ := exists_min n W hlam
  refine ⟨w, hw, hmin, ?_, ?_, ?_⟩
  · intro v hv hEq
    by_contra hne
    have h1 := loss_mid W hlam hv.1 hw.1 hne
    have h2 := hmin _ (admissible_mid hv hw)
    linarith
  · intro i j
    refine ⟨prob_pos hw.1 i j, prob_lt_one hw i j, ?_⟩
    by_cases h : i = j
    · unfold prob
      rw [if_pos h, if_pos h.symm]
      norm_num
    · rw [prob_add w h, hw.2]
  · intro i j k hij hjk hki
    have h := triangle w hw.1 hij hjk hki
    rw [hw.2] at h
    constructor
    · exact h.1
    · linarith [h.2]
