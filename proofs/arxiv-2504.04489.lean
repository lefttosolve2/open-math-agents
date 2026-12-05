import OMAStatements.S_arxiv_2504_04489

namespace OMA.X_arxiv_2504_04489

open OMA.S_arxiv_2504_04489 Finset

lemma prefix_bound (a : ℕ → ℤ) (N k : ℕ) (hk : k ≤ N) (q : ℤ) :
    (k:ℤ)*q + partialSum a k ≤ shiftedPositive a N q := by
  calc
    _ = ∑ i ∈ range k, (q+a i) := by simp [partialSum, sum_add_distrib]
    _ ≤ ∑ i ∈ range k, max 0 (q+a i) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => le_max_left _ _

lemma cut (a : ℕ → ℤ) {N k : ℕ} (hk : k ≤ N) (q : ℤ)
    (hpos : ∀ i < k, 0 ≤ q+a i) (hneg : ∀ i, k ≤ i → i < N → q+a i ≤ 0) :
    shiftedPositive a N q = (k:ℤ)*q + partialSum a k := by
  unfold shiftedPositive partialSum
  rw [← sum_subset (range_mono hk) (fun i hi hni => max_eq_left (hneg i (by simpa using hni) (mem_range.mp hi)))]
  calc
    _ = ∑ i ∈ range k, (q+a i) := sum_congr rfl fun i hi => max_eq_right (hpos i (mem_range.mp hi))
    _ = _ := by simp [sum_add_distrib]

lemma attained (a : ℕ → ℤ) (N : ℕ) (ha : decreasingOn a N) (q : ℤ) :
    ∃ k ≤ N, shiftedPositive a N q = (k:ℤ)*q + partialSum a k := by
  induction N with
  | zero => exact ⟨0,by omega,by simp [shiftedPositive,partialSum]⟩
  | succ n ih =>
    by_cases h : 0 ≤ q+a n
    · exact ⟨n+1,le_rfl,cut a le_rfl q (fun i hi => by
        have := ha i n (by omega) (by omega)
        omega) (by omega)⟩
    · obtain ⟨k,hk,he⟩ := ih (fun i j hij hj => ha i j hij (by omega))
      refine ⟨k,by omega,?_⟩
      simpa [shiftedPositive,sum_range_succ,max_eq_left (le_of_not_ge h)] using he

end OMA.X_arxiv_2504_04489

open OMA.S_arxiv_2504_04489 OMA.X_arxiv_2504_04489

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ ν hμ hν hsum
  constructor
  · intro h q
    obtain ⟨k,hk,he⟩ := attained μ (n+1) hμ q
    rw [he]
    linarith [h k hk, prefix_bound ν (n+1) k hk q]
  · intro h k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hsum.le
    · let q := -ν k
      have he := cut ν hk q (fun i hi => by
        have := hν i k (by omega) hlt
        dsimp [q]; omega) (fun i hi hN => by
        have := hν k i hi hN
        dsimp [q]; omega)
      have hb := (prefix_bound μ _ _ hk q).trans (h q)
      rw [he] at hb
      linarith
