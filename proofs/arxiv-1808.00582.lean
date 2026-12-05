import OMAStatements.S_arxiv_1808_00582

open OMA.S_arxiv_1808_00582 MvPolynomial

namespace OMA.P_arxiv_1808_00582

lemma length_aux (l : List ℕ) (k : ℕ) :
    ((l.zipIdx k).flatMap fun p => (List.range p.1).map fun a =>
      (X 0 ^ a * X 1 ^ p.2 : MvPolynomial (Fin 2) ℚ)).length = l.sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, ih]

lemma card_cellWeights {n : ℕ} (μ : Nat.Partition n) : Multiset.card (cellWeights μ) = n := by
  rw [cellWeights, Multiset.coe_card, length_aux]
  have h := congrArg Multiset.sum (Multiset.sort_eq μ.parts (· ≥ ·))
  rw [Multiset.sum_coe] at h
  rw [rows, h, μ.parts_sum]

lemma vieta (s : Multiset (MvPolynomial (Fin 2) ℚ)) (n : ℕ) (hs : Multiset.card s = n) (t : MvPolynomial (Fin 2) ℚ) :
    ∑ j ∈ Finset.range (n + 1), (-t) ^ j * s.esymm (n - j) = (s.map fun b => b - t).prod := by
  have h := congrArg (Polynomial.eval (-t)) (Multiset.prod_X_add_C_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, hs] at h
  have h2 : (s.map fun b => b - t) = s.map fun b => -t + b := by
    congr 1; funext b; ring
  rw [h2, h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j ≤ n := by simp at hj; omega
  rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self this, mul_comm]

lemma indiscrete_case (n : ℕ) (hn : 1 ≤ n) :
    ((cellWeights (Nat.Partition.indiscrete n)).map fun b => b - X 1).prod =
      ∏ i ∈ Finset.range n, (X 0 ^ i - X 1 : MvPolynomial (Fin 2) ℚ) := by
  rw [cellWeights, rows, Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton]
  simp [Finset.prod_eq_multiset_prod, Multiset.range, Function.comp_def]

end OMA.P_arxiv_1808_00582

open OMA.P_arxiv_1808_00582

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := by
  intro n hn μ
  rw [vieta _ n (card_cellWeights μ)]
  split_ifs with h
  · subst h; exact indiscrete_case n hn
  · apply Multiset.prod_eq_zero
    refine Multiset.mem_map.2 ⟨X 1, ?_, sub_self _⟩
    have hcard : 2 ≤ Multiset.card μ.parts := by
      by_contra hlt
      rw [not_le] at hlt
      interval_cases hc : Multiset.card μ.parts
      · rw [Multiset.card_eq_zero] at hc
        have := μ.parts_sum
        rw [hc, Multiset.sum_zero] at this
        omega
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
        have hs := μ.parts_sum
        rw [ha, Multiset.sum_singleton] at hs
        apply h
        apply Nat.Partition.ext
        rw [Nat.Partition.indiscrete_parts (by omega), ha, hs]
    have hlen : 2 ≤ (rows μ).length := by rw [rows, Multiset.length_sort]; exact hcard
    obtain ⟨a, b, rest, hr⟩ : ∃ a b rest, rows μ = a :: b :: rest := by
      match hm : rows μ with
      | [] => rw [hm] at hlen; simp at hlen
      | [_] => rw [hm] at hlen; simp at hlen
      | a :: b :: rest => exact ⟨a, b, rest, rfl⟩
    have hb : b ∈ μ.parts := by
      rw [← Multiset.mem_sort (r := (· ≥ ·)), ← rows, hr]; simp
    have hbpos := μ.parts_pos hb
    rw [cellWeights, hr, Multiset.mem_coe, List.mem_flatMap]
    refine ⟨(b, 1), by simp [List.zipIdx_cons], ?_⟩
    rw [List.mem_map]
    exact ⟨0, List.mem_range.2 hbpos, by simp⟩
