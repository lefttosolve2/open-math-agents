import OMAStatements.S_arxiv_2504_04489

open scoped BigOperators
namespace D8Dom

lemma prefix_bound (a : ℕ → ℤ) (m k : ℕ) (hk : k ≤ m) (q : ℤ) :
    (k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum a k ≤ OMA.S_arxiv_2504_04489.shiftedPositive a m q := by
  calc
    (k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum a k = ∑ i ∈ Finset.range k,(q+a i) := by
      simp [OMA.S_arxiv_2504_04489.partialSum,Finset.sum_add_distrib,mul_comm]
    _ ≤ ∑ i ∈ Finset.range k,max 0 (q+a i) := by
      exact Finset.sum_le_sum fun i hi => le_max_right _ _
    _ ≤ OMA.S_arxiv_2504_04489.shiftedPositive a m q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      intro i hi hni
      exact le_max_left _ _

lemma prefix_exact (a : ℕ → ℤ) (m k : ℕ) (hk : k ≤ m) (q : ℤ)
    (hbefore : ∀ i < k,0 ≤ q+a i)
    (hafter : ∀ i,k ≤ i → i < m → q+a i ≤ 0) :
    OMA.S_arxiv_2504_04489.shiftedPositive a m q=(k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum a k := by
  calc
    OMA.S_arxiv_2504_04489.shiftedPositive a m q = ∑ i ∈ Finset.range k,max 0 (q+a i) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i him hik
      apply max_eq_left
      exact hafter i (by simpa only [Finset.mem_range,not_lt] using hik)
        (Finset.mem_range.mp him)
    _ = ∑ i ∈ Finset.range k,(q+a i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact max_eq_right (hbefore i (Finset.mem_range.mp hi))
    _ = (k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum a k := by
      simp [OMA.S_arxiv_2504_04489.partialSum,Finset.sum_add_distrib,mul_comm]

lemma optimal_prefix (a : ℕ → ℤ) (m : ℕ) (ha : OMA.S_arxiv_2504_04489.decreasingOn a m) (q : ℤ) :
    ∃ k ≤ m,OMA.S_arxiv_2504_04489.shiftedPositive a m q=(k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum a k := by
  classical
  let S := (Finset.range m).filter (fun i => 0 < q+a i)
  by_cases hs : S.Nonempty
  · let j := S.max' hs
    have hj : j ∈ S := Finset.max'_mem S hs
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hjp : 0 < q+a j := (Finset.mem_filter.mp hj).2
    refine ⟨j+1,by omega,prefix_exact a m (j+1) (by omega) q ?_ ?_⟩
    · intro i hi
      have hle : a j ≤ a i := ha i j (by omega) hjm
      linarith
    · intro i hik him
      by_contra hn
      have hip : 0 < q+a i := lt_of_not_ge hn
      have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him,hip⟩
      have hij : i ≤ j := Finset.le_max' S i his
      omega
  · refine ⟨0,Nat.zero_le _,prefix_exact a m 0 (Nat.zero_le _) q ?_ ?_⟩
    · intro i hi
      omega
    · intro i hik him
      by_contra hn
      exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him,lt_of_not_ge hn⟩⟩

lemma weak_majorization (m : ℕ) (mu nu : ℕ → ℤ)
    (hmu : OMA.S_arxiv_2504_04489.decreasingOn mu m) (hnu : OMA.S_arxiv_2504_04489.decreasingOn nu m) :
    (∀ k ≤ m,OMA.S_arxiv_2504_04489.partialSum mu k ≤ OMA.S_arxiv_2504_04489.partialSum nu k) ↔
      ∀ q : ℤ,OMA.S_arxiv_2504_04489.shiftedPositive mu m q ≤ OMA.S_arxiv_2504_04489.shiftedPositive nu m q := by
  constructor
  · intro h q
    obtain ⟨k,hk,he⟩ := optimal_prefix mu m hmu q
    rw [he]
    have hd := h k hk
    have hb := prefix_bound nu m k hk q
    linarith
  · intro h k hk
    by_cases hz : k=0
    · simp [hz,OMA.S_arxiv_2504_04489.partialSum]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hz
    let q : ℤ := -nu (k-1)
    have hex : OMA.S_arxiv_2504_04489.shiftedPositive nu m q=(k : ℤ)*q+OMA.S_arxiv_2504_04489.partialSum nu k := by
      apply prefix_exact nu m k hk q
      · intro i hi
        have hle : nu (k-1) ≤ nu i := hnu i (k-1) (by omega) (by omega)
        dsimp [q]
        linarith
      · intro i hki him
        have hle : nu i ≤ nu (k-1) := hnu (k-1) i (by omega) him
        dsimp [q]
        linarith
    have hineq := (prefix_bound mu m k hk q).trans (h q)
    rw [hex] at hineq
    linarith

lemma whole : ∀ (n : ℕ) (mu nu : ℕ → ℤ),
    OMA.S_arxiv_2504_04489.decreasingOn mu (n+1) → OMA.S_arxiv_2504_04489.decreasingOn nu (n+1) →
    OMA.S_arxiv_2504_04489.partialSum mu (n+1)=OMA.S_arxiv_2504_04489.partialSum nu (n+1) →
    ((∀ k ≤ n+1,OMA.S_arxiv_2504_04489.partialSum mu k ≤ OMA.S_arxiv_2504_04489.partialSum nu k) ↔
      ∀ q : ℤ,OMA.S_arxiv_2504_04489.shiftedPositive mu (n+1) q ≤ OMA.S_arxiv_2504_04489.shiftedPositive nu (n+1) q) := by
  intro n mu nu hmu hnu htotal
  exact weak_majorization (n+1) mu nu hmu hnu

end D8Dom

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := D8Dom.whole
