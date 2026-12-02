import OMAStatements.S_mo_98876
import Mathlib

open OMA.S_mo_98876

namespace Mo98876Proof

def hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ((Finset.univ.filter fun i : Fin t => x i = r).card : ℚ)

lemma card_active_eq {t : ℕ} (x : Fin t → ℕ) :
    ((active x).card : ℚ) = (t : ℚ) - hist x 0 := by
  unfold active hist
  have hcompl : (Finset.univ.filter fun i : Fin t => 0 < x i).card +
      (Finset.univ.filter fun i : Fin t => x i = 0).card = t := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin t => 0 < x i)
        (Finset.univ.filter fun i : Fin t => x i = 0) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    have hunion : (Finset.univ.filter fun i : Fin t => 0 < x i) ∪
        (Finset.univ.filter fun i : Fin t => x i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hq : ((Finset.univ.filter fun i : Fin t => 0 < x i).card : ℚ) +
      ((Finset.univ.filter fun i : Fin t => x i = 0).card : ℚ) = (t : ℚ) := by
    exact_mod_cast hcompl
  linarith

lemma hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (hi : 0 < x i) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  ext j
  unfold hist move
  set r := x i
  have hne_r : r - 1 ≠ r := by omega
  by_cases hj1 : r - 1 = j
  · subst hj1
    have hnot : ¬ (r = r - 1) := Ne.symm hne_r
    rw [if_pos rfl, if_neg hnot, sub_zero]
    have hset : (Finset.univ.filter fun l : Fin t => Function.update x i (r - 1) l = r - 1) =
        insert i (Finset.univ.filter fun l : Fin t => x l = r - 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hli : l = i
      · subst hli; simp [r]
      · simp [Function.update_of_ne hli, hli]
    have hnotmem : i ∉ (Finset.univ.filter fun l : Fin t => x l = r - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Ne.symm hne_r
    rw [hset, Finset.card_insert_of_notMem hnotmem]
    push_cast
    ring
  · by_cases hj2 : r = j
    · subst hj2
      rw [if_neg hj1, if_pos rfl, add_zero]
      have hset : (Finset.univ.filter fun l : Fin t => Function.update x i (r - 1) l = r) =
          (Finset.univ.filter fun l : Fin t => x l = r).erase i := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hli : l = i
        · subst hli; simp [hne_r]
        · simp [Function.update_of_ne hli, hli]
      have hmem : i ∈ (Finset.univ.filter fun l : Fin t => x l = r) := by
        simp [r]
      rw [hset, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ (Finset.univ.filter fun l : Fin t => x l = r).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      rw [Nat.cast_sub hpos, Nat.cast_one]
    · rw [if_neg hj1, if_neg hj2, add_zero, sub_zero]
      have hset : (Finset.univ.filter fun l : Fin t => Function.update x i (r - 1) l = j) =
          (Finset.univ.filter fun l : Fin t => x l = j) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hli : l = i
        · subst hli; simp [hj1]; exact hj2
        · simp [Function.update_of_ne hli]
      rw [hset]

lemma labeled_eq_bySize {t s : ℕ} (payoff : ℚ → ℚ) :
    ∀ (k : ℕ) (x : Fin t → ℕ), (∀ i, x i ≤ s) → k < ∑ i, x i →
      labeled payoff k x = bySize t s payoff k (hist x) := by
  intro k
  induction k with
  | zero =>
    intro x _ _
    simp only [labeled, bySize, card_active_eq]
  | succ k ih =>
    intro x hle hsum
    simp only [labeled, bySize, card_active_eq]
    congr 1
    have hmaps : ∀ i ∈ active x, x i ∈ Finset.Icc 1 s := by
      intro i hi
      have hpos : 0 < x i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Icc.mpr ⟨hpos, hle i⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hfilter_eq : (active x).filter (fun i => x i = r) =
        Finset.univ.filter (fun i => x i = r) := by
      ext i
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    have hconst : ∀ i ∈ (active x).filter (fun i => x i = r),
        labeled payoff k (Function.update x i (x i - 1)) =
          bySize t s payoff k (move (hist x) r) := by
      intro i hi
      have hxi : x i = r := (Finset.mem_filter.mp hi).2
      have hpos : 0 < x i := by omega
      have hle' : ∀ j, Function.update x i (x i - 1) j ≤ s := by
        intro j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; have := hle j; omega
        · rw [Function.update_of_ne hji]; exact hle j
      have hsum' : k < ∑ j, Function.update x i (x i - 1) j := by
        have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        have hadd' := Finset.add_sum_erase Finset.univ (Function.update x i (x i - 1)) (Finset.mem_univ i)
        have herase : ∑ j ∈ Finset.univ.erase i, Function.update x i (x i - 1) j =
            ∑ j ∈ Finset.univ.erase i, x j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
        rw [Function.update_self, herase] at hadd'
        omega
      rw [ih (Function.update x i (x i - 1)) hle' hsum', hist_update x i hpos, hxi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilter_eq, nsmul_eq_mul]
    rfl

end Mo98876Proof

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k hk payoff
  have hsum : ∑ _ : Fin t, s = s * t := by
    simp [mul_comm]
  have hhist : Mo98876Proof.hist (fun _ : Fin t => s) = fun r => if s = r then (t : ℚ) else 0 := by
    ext r
    unfold Mo98876Proof.hist
    by_cases hsr : s = r
    · subst hsr
      simp
    · rw [if_neg hsr]
      have hemp : (Finset.univ.filter fun _ : Fin t => s = r) = ∅ := by
        ext i; simp [hsr]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  rw [← hhist]
  exact Mo98876Proof.labeled_eq_bySize payoff k (fun _ : Fin t => s) (fun _ => le_rfl)
    (by rw [hsum]; exact hk)
