import OMAStatements.S_mo_26166
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

-- Problem: Probability estimates for pairwise majority votes
-- Upstream: formal-conjectures statements/mo-26166.lean:0 (declaration OMA.S_mo_26166.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)

namespace MO26166

open OMA.S_mo_26166

lemma weight_le_one {n : ℕ} {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    w r ≤ 1 := by
  have hle : w r ≤ Finset.univ.sum w :=
    Finset.single_le_sum (fun s _ => le_of_lt (hw.1 s)) (Finset.mem_univ r)
  linarith [hw.2]

lemma exists_perm_lt {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ r : Ranking n, r i < r j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨Equiv.swap i j, by simp [h]⟩

lemma prob_add_swap {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    prob n w i j + prob n w j i = 1 := by
  by_cases hij : i = j
  · subst hij
    unfold prob
    simp
    norm_num
  · have hji : j ≠ i := Ne.symm hij
    unfold prob
    simp only [hij, hji, ↓reduceIte]
    have hfilt :
        Finset.univ.filter (fun r : Ranking n => r j < r i) =
          Finset.univ.filter (fun r : Ranking n => ¬ r i < r j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : r i ≠ r j := r.injective.ne hij
      constructor
      · intro h
        exact not_lt.mpr (le_of_lt h)
      · intro h
        exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    rw [hfilt, Finset.sum_filter_add_sum_filter_not, hw.2]

lemma prob_pos {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    0 < prob n w i j := by
  by_cases hij : i = j
  · subst hij
    unfold prob
    simp
  · unfold prob
    simp only [hij, ↓reduceIte]
    obtain ⟨r₀, hr₀⟩ := exists_perm_lt hij
    have hmem : r₀ ∈ Finset.univ.filter (fun r : Ranking n => r i < r j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩
    have hle : w r₀ ≤ (Finset.univ.filter (fun r : Ranking n => r i < r j)).sum w :=
      Finset.single_le_sum (fun r _ => le_of_lt (hw.1 r)) hmem
    linarith [hw.1 r₀]

lemma prob_lt_one {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    prob n w i j < 1 := by
  have h1 := prob_add_swap hw i j
  have h2 := prob_pos hw j i
  linarith

lemma prob_triangle {n : ℕ} {w : Weight n} (hw : admissible n w)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  unfold prob
  simp only [hij, hjk, hki, ↓reduceIte, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  constructor
  · calc
      (1 : ℝ) = Finset.univ.sum w := hw.2.symm
      _ ≤ Finset.univ.sum (fun r : Ranking n =>
            (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
              (if r k < r i then w r else 0)) := by
        apply Finset.sum_le_sum
        intro r _
        have hwr : 0 ≤ w r := le_of_lt (hw.1 r)
        have h1 : r i ≠ r j := r.injective.ne hij
        have h2 : r j ≠ r k := r.injective.ne hjk
        have h3 : r k ≠ r i := r.injective.ne hki
        by_cases a : r i < r j <;> by_cases b : r j < r k <;> by_cases c : r k < r i
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]
        · simp [a, b, c]; linarith
        · simp [a, b, c]
        · simp [a, b, c]
        · exfalso
          have a' : r j < r i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm h1)
          have b' : r k < r j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm h2)
          have c' : r i < r k := lt_of_le_of_ne (not_lt.mp c) (Ne.symm h3)
          exact lt_irrefl (r i) (lt_trans c' (lt_trans b' a'))
  · calc
      Finset.univ.sum (fun r : Ranking n =>
            (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
              (if r k < r i then w r else 0))
        ≤ Finset.univ.sum (fun r : Ranking n => 2 * w r) := by
        apply Finset.sum_le_sum
        intro r _
        have hwr : 0 ≤ w r := le_of_lt (hw.1 r)
        by_cases a : r i < r j <;> by_cases b : r j < r k <;> by_cases c : r k < r i
        · exfalso
          exact lt_irrefl (r i) (lt_trans a (lt_trans b c))
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
        · simp [a, b, c]; linarith
      _ = 2 * Finset.univ.sum w := by rw [← Finset.mul_sum]
      _ = 2 := by rw [hw.2]; ring

noncomputable def unif (n : ℕ) : Weight n :=
  fun _ => (Fintype.card (Ranking n) : ℝ)⁻¹

lemma admissible_unif (n : ℕ) : admissible n (unif n) := by
  have hcard_pos : 0 < (Fintype.card (Ranking n) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  refine ⟨fun _ => inv_pos.mpr hcard_pos, ?_⟩
  unfold unif
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]

lemma lower_bound_of_loss_le {n : ℕ} {W : Fin n → Fin n → ℕ} {lam L₀ : ℝ}
    (hlam : 0 < lam) {v : Weight n} (hv : admissible n v)
    (hloss : loss n W lam v ≤ L₀) (r₀ : Ranking n) :
    Real.exp (-L₀ / lam) ≤ v r₀ := by
  have hlog_prob :
      Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n v i j))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    split_ifs with hij
    · exact le_rfl
    · apply mul_nonpos_of_nonneg_of_nonpos
      · exact Nat.cast_nonneg _
      · exact Real.log_nonpos (le_of_lt (prob_pos hv i j)) (le_of_lt (prob_lt_one hv i j))
  have hlog_v_le : ∀ r : Ranking n, Real.log (v r) ≤ 0 := fun r =>
    Real.log_nonpos (le_of_lt (hv.1 r)) (weight_le_one hv r)
  have hsum_log : Finset.univ.sum (fun r : Ranking n => Real.log (v r)) ≤ Real.log (v r₀) := by
    have h1 : -Real.log (v r₀) ≤ Finset.univ.sum (fun r : Ranking n => -Real.log (v r)) :=
      Finset.single_le_sum (fun r _ => neg_nonneg.mpr (hlog_v_le r)) (Finset.mem_univ r₀)
    rw [Finset.sum_neg_distrib] at h1
    linarith
  have hneg_lam : -lam * Real.log (v r₀) ≤ loss n W lam v := by
    unfold loss
    nlinarith
  have hle : -lam * Real.log (v r₀) ≤ L₀ := le_trans hneg_lam hloss
  have hdiv : -L₀ / lam ≤ Real.log (v r₀) := by
    rw [div_le_iff₀ hlam]
    linarith
  calc
    Real.exp (-L₀ / lam) ≤ Real.exp (Real.log (v r₀)) := Real.exp_le_exp.mpr hdiv
    _ = v r₀ := Real.exp_log (hv.1 r₀)

def compactSimplex (n : ℕ) (δ : ℝ) : Set (Weight n) :=
  {v : Weight n | (∀ r, δ ≤ v r) ∧ Finset.univ.sum v = 1}

lemma isCompact_compactSimplex (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    IsCompact (compactSimplex n δ) := by
  have hsub : compactSimplex n δ ⊆ Set.pi Set.univ (fun _ : Ranking n => Set.Icc δ 1) := by
    intro v hv r _
    refine ⟨hv.1 r, ?_⟩
    have hadm : admissible n v := ⟨fun s => lt_of_lt_of_le hδ (hv.1 s), hv.2⟩
    exact weight_le_one hadm r
  have hclosed : IsClosed (compactSimplex n δ) := by
    have h1 : IsClosed {v : Weight n | ∀ r, δ ≤ v r} := by
      have : {v : Weight n | ∀ r, δ ≤ v r} = ⋂ r : Ranking n, {v : Weight n | δ ≤ v r} := by
        ext v; simp
      rw [this]
      exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
    have h2 : IsClosed {v : Weight n | Finset.univ.sum v = 1} :=
      isClosed_eq (continuous_finsetSum _ fun r _ => continuous_apply r) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma continuous_prob (n : ℕ) (i j : Fin n) : Continuous (fun v : Weight n => prob n v i j) := by
  unfold prob
  split_ifs
  · exact continuous_const
  · exact continuous_finsetSum _ fun r _ => continuous_apply r

lemma continuousOn_loss (n : ℕ) (W : Fin n → Fin n → ℕ) (lam δ : ℝ) (hδ : 0 < δ) :
    ContinuousOn (loss n W lam) (compactSimplex n δ) := by
  have hadm : ∀ v ∈ compactSimplex n δ, admissible n v := fun v hv =>
    ⟨fun r => lt_of_lt_of_le hδ (hv.1 r), hv.2⟩
  unfold loss
  apply ContinuousOn.sub
  · apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    split_ifs
    · exact continuousOn_const
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (continuous_prob n i j).continuousOn
      intro v hv
      exact ne_of_gt (prob_pos (hadm v hv) i j)
  · apply ContinuousOn.mul continuousOn_const
    apply continuousOn_finsetSum
    intro r _
    apply ContinuousOn.log (continuous_apply r).continuousOn
    intro v hv
    exact ne_of_gt ((hadm v hv).1 r)

lemma prob_midpoint {n : ℕ} (w v : Weight n) (i j : Fin n) :
    prob n (fun r => (w r + v r) / 2) i j = (prob n w i j + prob n v i j) / 2 := by
  unfold prob
  split_ifs
  · ring
  · rw [← Finset.sum_div, Finset.sum_add_distrib]

lemma log_midpoint_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x + Real.log y) / 2 ≤ Real.log ((x + y) / 2) := by
  have hsq : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hlog : Real.log (x * y) ≤ Real.log (((x + y) / 2) ^ 2) :=
    Real.log_le_log (mul_pos hx hy) hsq
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log_midpoint_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    (Real.log x + Real.log y) / 2 < Real.log ((x + y) / 2) := by
  have hsq : x * y < ((x + y) / 2) ^ 2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hlog : Real.log (x * y) < Real.log (((x + y) / 2) ^ 2) :=
    Real.log_lt_log (mul_pos hx hy) hsq
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma loss_midpoint_lt {n : ℕ} {W : Fin n → Fin n → ℕ} {lam : ℝ} (hlam : 0 < lam)
    {w v : Weight n} (hw : admissible n w) (hv : admissible n v) (hne : v ≠ w) :
    loss n W lam (fun r => (w r + v r) / 2) < (loss n W lam w + loss n W lam v) / 2 := by
  let m : Weight n := fun r => (w r + v r) / 2
  have hterm1 :
      Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else
          (W i j : ℝ) * ((Real.log (prob n w i j) + Real.log (prob n v i j)) / 2))) ≤
      Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n m i j))) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · rw [prob_midpoint]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact log_midpoint_le (prob_pos hw i j) (prob_pos hv i j)
  have hterm1_eq :
      Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else
          (W i j : ℝ) * ((Real.log (prob n w i j) + Real.log (prob n v i j)) / 2))) =
      (Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n w i j))) +
       Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
        if i = j then (0 : ℝ) else (W i j : ℝ) * Real.log (prob n v i j)))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hne_r : ∃ r₀ : Ranking n, w r₀ ≠ v r₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun r => (h r).symm)
  obtain ⟨r₀, hr₀⟩ := hne_r
  have hterm2 :
      Finset.univ.sum (fun r : Ranking n => (Real.log (w r) + Real.log (v r)) / 2) <
      Finset.univ.sum (fun r : Ranking n => Real.log (m r)) := by
    apply Finset.sum_lt_sum
    · intro r _
      exact log_midpoint_le (hw.1 r) (hv.1 r)
    · exact ⟨r₀, Finset.mem_univ r₀, log_midpoint_lt (hw.1 r₀) (hv.1 r₀) hr₀⟩
  have hterm2_eq :
      Finset.univ.sum (fun r : Ranking n => (Real.log (w r) + Real.log (v r)) / 2) =
      (Finset.univ.sum (fun r : Ranking n => Real.log (w r)) +
       Finset.univ.sum (fun r : Ranking n => Real.log (v r))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  unfold loss
  linarith [mul_lt_mul_of_pos_left (hterm2_eq ▸ hterm2) hlam, hterm1_eq ▸ hterm1]

end MO26166

theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lam hlam
  let u := MO26166.unif n
  have hu : OMA.S_mo_26166.admissible n u := MO26166.admissible_unif n
  let L₀ := OMA.S_mo_26166.loss n W lam u
  let δ := min ((Fintype.card (OMA.S_mo_26166.Ranking n) : ℝ)⁻¹) (Real.exp (-L₀ / lam))
  have hcard_pos : 0 < (Fintype.card (OMA.S_mo_26166.Ranking n) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hδ : 0 < δ := lt_min (inv_pos.mpr hcard_pos) (Real.exp_pos _)
  have hu_mem : u ∈ MO26166.compactSimplex n δ :=
    ⟨fun _ => min_le_left _ _, hu.2⟩
  have hcomp : IsCompact (MO26166.compactSimplex n δ) :=
    MO26166.isCompact_compactSimplex n δ hδ
  have hcont : ContinuousOn (OMA.S_mo_26166.loss n W lam) (MO26166.compactSimplex n δ) :=
    MO26166.continuousOn_loss n W lam δ hδ
  obtain ⟨w, hw_mem, hw_min⟩ := hcomp.exists_isMinOn ⟨u, hu_mem⟩ hcont
  have hw_adm : OMA.S_mo_26166.admissible n w :=
    ⟨fun r => lt_of_lt_of_le hδ (hw_mem.1 r), hw_mem.2⟩
  have hw_global : ∀ v : OMA.S_mo_26166.Weight n, OMA.S_mo_26166.admissible n v →
      OMA.S_mo_26166.loss n W lam w ≤ OMA.S_mo_26166.loss n W lam v := by
    intro v hv
    by_cases hle : OMA.S_mo_26166.loss n W lam v ≤ L₀
    · have hv_mem : v ∈ MO26166.compactSimplex n δ :=
        ⟨fun r => le_trans (min_le_right _ _)
          (MO26166.lower_bound_of_loss_le hlam hv hle r), hv.2⟩
      exact hw_min hv_mem
    · have hwu : OMA.S_mo_26166.loss n W lam w ≤ L₀ := hw_min hu_mem
      linarith
  refine ⟨w, hw_adm, hw_global, ?_, ?_, ?_⟩
  · intro v hv hveq
    by_contra hne
    let m : OMA.S_mo_26166.Weight n := fun r => (w r + v r) / 2
    have hm_adm : OMA.S_mo_26166.admissible n m := by
      refine ⟨fun r => ?_, ?_⟩
      · dsimp [m]; linarith [hw_adm.1 r, hv.1 r]
      · change Finset.univ.sum (fun r => (w r + v r) / 2) = 1
        rw [← Finset.sum_div, Finset.sum_add_distrib, hw_adm.2, hv.2]
        norm_num
    have hlt := MO26166.loss_midpoint_lt (W := W) hlam hw_adm hv hne
    have hle := hw_global m hm_adm
    linarith
  · intro i j
    exact ⟨MO26166.prob_pos hw_adm i j, MO26166.prob_lt_one hw_adm i j,
      MO26166.prob_add_swap hw_adm i j⟩
  · intro i j k hij hjk hki
    exact MO26166.prob_triangle hw_adm i j k hij hjk hki
