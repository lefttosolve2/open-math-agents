import OMAStatements.S_arxiv_1809_08330

open scoped Classical

namespace OMA.S_arxiv_1809_08330

private lemma threshold_mono {n : ℕ} {α : ℝ} (hα : 0 < α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    threshold n α k₁ ≤ threshold n α k₂ := by
  unfold threshold
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hα.le

private lemma threshold_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (k : ℕ) :
    0 ≤ threshold n α k := by
  unfold threshold
  exact div_nonneg (mul_nonneg hα.le (Nat.cast_nonneg k)) (Nat.cast_nonneg n)

end OMA.S_arxiv_1809_08330

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p hp α hα i
  dsimp only
  set p' : Fin n → ℝ := Function.update p i 0
  set r : ℕ := OMA.S_arxiv_1809_08330.rejectionCount p α
  set rZero : ℕ := OMA.S_arxiv_1809_08330.rejectionCount p' α
  have hbelow_sub : ∀ t : ℝ,
      OMA.S_arxiv_1809_08330.below p t ⊆ OMA.S_arxiv_1809_08330.below p' t := by
    intro t j hj
    simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp only [p', Function.update_self]
      exact (hp j).1.trans hj
    · simpa [p', Function.update_of_ne hji] using hj
  have helig_sub : OMA.S_arxiv_1809_08330.eligible p α ⊆ OMA.S_arxiv_1809_08330.eligible p' α := by
    intro k hk
    simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans (Finset.card_le_card (hbelow_sub _))⟩
  have hr_mem : r ∈ OMA.S_arxiv_1809_08330.eligible p α := Finset.max'_mem _ _
  have hrZ_mem : rZero ∈ OMA.S_arxiv_1809_08330.eligible p' α := Finset.max'_mem _ _
  have hr_le : r ≤ rZero := Finset.le_max' _ r (helig_sub hr_mem)
  have hbelow_eq_of_le : ∀ t : ℝ, p i ≤ t →
      OMA.S_arxiv_1809_08330.below p' t = OMA.S_arxiv_1809_08330.below p t := by
    intro t ht
    ext j
    simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji
      simp only [p', Function.update_self]
      exact ⟨fun _ => ht, fun _ => (hp j).1.trans ht⟩
    · simp [p', Function.update_of_ne hji]
  have hiff2 : p i ≤ OMA.S_arxiv_1809_08330.threshold n α rZero ↔ rZero = r := by
    constructor
    · intro hle
      have hcard : (OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero)).card =
          (OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α rZero)).card := by
        rw [hbelow_eq_of_le _ hle]
      have hrZ_in : rZero ∈ OMA.S_arxiv_1809_08330.eligible p α := by
        simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter] at hrZ_mem ⊢
        exact ⟨hrZ_mem.1, by rw [← hcard]; exact hrZ_mem.2⟩
      have hle' : rZero ≤ r := Finset.le_max' _ rZero hrZ_in
      exact le_antisymm hle' hr_le
    · intro heq
      by_contra hlt
      push_neg at hlt
      have hrZ_range : rZero < n + 1 := by
        simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter, Finset.mem_range] at hrZ_mem
        exact hrZ_mem.1
      have hrZ_in_p : rZero ∈ OMA.S_arxiv_1809_08330.eligible p α := heq ▸ hr_mem
      have hcard_p : rZero ≤ (OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α rZero)).card := by
        simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter] at hrZ_in_p
        exact hrZ_in_p.2
      have hi_not : i ∉ OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α rZero) := by
        simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hlt
      have hi_in : i ∈ OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero) := by
        simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and,
          p', Function.update_self]
        exact OMA.S_arxiv_1809_08330.threshold_nonneg hα.1 rZero
      have hssub : OMA.S_arxiv_1809_08330.below p (OMA.S_arxiv_1809_08330.threshold n α rZero) ⊂
          OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hbelow_sub _, fun hEq => hi_not (hEq ▸ hi_in)⟩
      have hcard_p' : rZero + 1 ≤
          (OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero)).card :=
        Nat.succ_le_of_lt (lt_of_le_of_lt hcard_p (Finset.card_lt_card hssub))
      have hcard_le_n :
          (OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero)).card ≤ n := by
        simpa using Finset.card_le_univ (OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero))
      have hsucc_lt : rZero + 1 < n + 1 := by omega
      have hmono_below :
          OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α rZero) ⊆
          OMA.S_arxiv_1809_08330.below p' (OMA.S_arxiv_1809_08330.threshold n α (rZero + 1)) := by
        intro j hj
        simp only [OMA.S_arxiv_1809_08330.below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans (OMA.S_arxiv_1809_08330.threshold_mono hα.1 (Nat.le_succ rZero))
      have hsucc_mem : rZero + 1 ∈ OMA.S_arxiv_1809_08330.eligible p' α := by
        simp only [OMA.S_arxiv_1809_08330.eligible, Finset.mem_filter, Finset.mem_range]
        exact ⟨hsucc_lt, hcard_p'.trans (Finset.card_le_card hmono_below)⟩
      have hle_max : rZero + 1 ≤ rZero := Finset.le_max' _ (rZero + 1) hsucc_mem
      omega
  refine ⟨?_, hiff2⟩
  constructor
  · intro hle
    exact hle.trans (OMA.S_arxiv_1809_08330.threshold_mono hα.1 hr_le)
  · intro hle
    have heq := hiff2.mp hle
    rwa [← heq]
