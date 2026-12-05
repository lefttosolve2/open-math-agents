import OMAStatements.S_arxiv_1808_00582
import Mathlib

/-!
By Vieta's formula (the expansion of the product of the X + r over a multiset, evaluated at
X = -t), the left side is the product of the w - t over the n cell weights w. If the partition
has at least two rows, the first cell of the second row has weight q^0 t^1 = t, so the product
vanishes. If the partition has a single row (n), the weights are q^a for a < n and the product
is the product of the q^i - t.
-/

private lemma arxiv_1808_00582_vieta {R : Type*} [CommRing R] (S : Multiset R) (t : R) :
    ∑ s ∈ Finset.range (Multiset.card S + 1), (-t) ^ s * S.esymm (Multiset.card S - s)
      = (S.map (fun r => r - t)).prod := by
  have h := congrArg (Polynomial.eval (-t)) (Multiset.prod_X_add_C_eq_sum_esymm S)
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_finsetSum] at h
  have h1 : S.map (Polynomial.eval (-t) ∘ fun r => Polynomial.X + Polynomial.C r)
      = S.map (fun r => r - t) := by
    apply Multiset.map_congr rfl
    intro r _
    show Polynomial.eval (-t) (Polynomial.X + Polynomial.C r) = r - t
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have h2 : ∑ j ∈ Finset.range (Multiset.card S + 1),
        Polynomial.eval (-t) (Polynomial.C (S.esymm j) * Polynomial.X ^ (Multiset.card S - j))
      = ∑ j ∈ Finset.range (Multiset.card S + 1), S.esymm j * (-t) ^ (Multiset.card S - j) :=
    Finset.sum_congr rfl (fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X])
  rw [h1, h2] at h
  rw [h, ← Finset.sum_flip]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]

open OMA.S_arxiv_1808_00582 in
private lemma arxiv_1808_00582_rows {n : ℕ} (μ : Nat.Partition n) :
    ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := by
  unfold rows
  exact Multiset.sort_eq _ _

open OMA.S_arxiv_1808_00582 in
private lemma arxiv_1808_00582_card {n : ℕ} (μ : Nat.Partition n) :
    Multiset.card (cellWeights μ) = n := by
  unfold cellWeights
  rw [Multiset.coe_card, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  show (List.map Prod.fst ((rows μ).zipIdx)).sum = n
  rw [List.zipIdx_map_fst]
  have h4 := congrArg Multiset.sum (arxiv_1808_00582_rows μ)
  rw [Multiset.sum_coe, μ.parts_sum] at h4
  exact h4

open OMA.S_arxiv_1808_00582 in
private lemma arxiv_1808_00582_mem {n : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n)
    (hμ : μ ≠ Nat.Partition.indiscrete n) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ cellWeights μ := by
  have hrows := arxiv_1808_00582_rows μ
  unfold cellWeights
  rw [Multiset.mem_coe, List.mem_flatMap]
  rcases hL : rows μ with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exfalso
    rw [hL] at hrows
    have h0 : μ.parts.sum = 0 := by
      rw [← hrows]
      simp
    rw [μ.parts_sum] at h0
    omega
  · exfalso
    rw [hL] at hrows
    have h1 : μ.parts.sum = a := by
      rw [← hrows]
      simp
    rw [μ.parts_sum] at h1
    apply hμ
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts (by omega), ← hrows, h1]
    rfl
  · rw [hL] at hrows
    have hb : 0 < b := μ.parts_pos (by rw [← hrows]; simp)
    refine ⟨(b, 1), ?_, ?_⟩
    · rw [List.zipIdx_cons, List.zipIdx_cons]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_map]
      refine ⟨0, List.mem_range.mpr hb, ?_⟩
      show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 0 * MvPolynomial.X 1 ^ 1
        = MvPolynomial.X 1
      rw [pow_zero, one_mul, pow_one]

open OMA.S_arxiv_1808_00582 in
private lemma arxiv_1808_00582_one {n : ℕ} (hn : 1 ≤ n) :
    cellWeights (Nat.Partition.indiscrete n) =
      (((List.range n).map (fun a =>
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 0 : MvPolynomial (Fin 2) ℚ)) :
        List (MvPolynomial (Fin 2) ℚ)) : Multiset (MvPolynomial (Fin 2) ℚ)) := by
  have hf : ∀ (F : ℕ × ℕ → List (MvPolynomial (Fin 2) ℚ)) (p : ℕ × ℕ),
      [p].flatMap F = F p := fun F p => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hz : ([n] : List ℕ).zipIdx = [(n, 0)] := rfl
  unfold cellWeights rows
  rw [Nat.Partition.indiscrete_parts (by omega), Multiset.sort_singleton, hz]
  exact congrArg (fun l : List (MvPolynomial (Fin 2) ℚ) =>
    (l : Multiset (MvPolynomial (Fin 2) ℚ))) (hf _ (n, 0))

open OMA.S_arxiv_1808_00582 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := by
  intro n hn μ
  have hcard := arxiv_1808_00582_card μ
  have hv := arxiv_1808_00582_vieta (cellWeights μ) (MvPolynomial.X 1)
  rw [hcard] at hv
  rw [hv]
  by_cases hμ : μ = Nat.Partition.indiscrete n
  · rw [if_pos hμ]
    subst hμ
    have hR : ∏ i ∈ Finset.range n,
        (MvPolynomial.X 0 ^ i - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
        = ((List.range n).map (fun i =>
          (MvPolynomial.X 0 ^ i - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ))).prod := rfl
    rw [arxiv_1808_00582_one hn, Multiset.map_coe, Multiset.prod_coe, List.map_map, hR]
    congr 1
    apply List.map_congr_left
    intro a _
    show (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 0 - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 ^ a - MvPolynomial.X 1
    rw [pow_zero, mul_one]
  · rw [if_neg hμ]
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨MvPolynomial.X 1, arxiv_1808_00582_mem hn μ hμ, sub_self _⟩
