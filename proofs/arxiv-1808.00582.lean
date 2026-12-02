import OMAStatements.S_arxiv_1808_00582
import Mathlib

namespace OMA.S_arxiv_1808_00582

open MvPolynomial

private lemma esymm_zero_m {R : Type*} [CommRing R] (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

private lemma esymm_of_card_lt {R : Type*} [CommRing R] {s : Multiset R} {k : ℕ}
    (hk : s.card < k) : s.esymm k = 0 := by
  unfold Multiset.esymm
  have h0 : s.powersetCard k = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun t ht => ?_
    rcases Multiset.mem_powersetCard.mp ht with ⟨hle, hcard⟩
    have := Multiset.card_le_card hle
    omega
  rw [h0]
  simp

private lemma esymm_cons {R : Type*} [CommRing R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = a * s.esymm k + s.esymm (k + 1) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map, add_comm]
  congr 1
  have h : (Multiset.map (Multiset.prod ∘ (a ::ₘ ·)) (s.powersetCard k)) =
      (s.powersetCard k).map (fun t => a * t.prod) := by
    refine Multiset.map_congr rfl fun t _ => ?_
    simp
  rw [h, ← Multiset.sum_map_mul_left]

private lemma prod_sub_eq_sum_esymm {R : Type*} [CommRing R] (s : Multiset R) (z : R) :
    (s.map (fun w => w - z)).prod =
      ∑ k ∈ Finset.range (s.card + 1), (-z) ^ (s.card - k) * s.esymm k := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Multiset.esymm]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons]
    have hsplit : ∑ k ∈ Finset.range (s.card + 1 + 1), (-z) ^ (s.card + 1 - k) * (a ::ₘ s).esymm k =
        (-z) ^ (s.card + 1) * 1 +
          ∑ k ∈ Finset.range (s.card + 1),
            (-z) ^ (s.card - k) * (a * s.esymm k + s.esymm (k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, esymm_zero_m, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_succ, esymm_cons]
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range (s.card + 1),
        (-z) ^ (s.card - k) * (a * s.esymm k + s.esymm (k + 1)) =
        a * (∑ k ∈ Finset.range (s.card + 1), (-z) ^ (s.card - k) * s.esymm k) +
          ∑ k ∈ Finset.range (s.card + 1), (-z) ^ (s.card - k) * s.esymm (k + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : (-z) ^ (s.card + 1) * 1 +
        ∑ k ∈ Finset.range (s.card + 1), (-z) ^ (s.card - k) * s.esymm (k + 1) =
        (-z) * ∑ k ∈ Finset.range (s.card + 1), (-z) ^ (s.card - k) * s.esymm k := by
      rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_range_succ]
      rw [esymm_of_card_lt (Nat.lt_succ_self s.card), mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.sub_zero, esymm_zero_m, pow_succ, mul_one]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hks : k < s.card := Finset.mem_range.mp hk
        have hexp : s.card - k = (s.card - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
    rw [h1]
    linear_combination -h2

private lemma card_cellWeights {n : ℕ} (μ : Nat.Partition n) : (cellWeights μ).card = n := by
  unfold cellWeights
  rw [Multiset.coe_card, List.length_flatMap]
  have h1 : ((rows μ).zipIdx.map fun p => ((List.range p.1).map fun a => (X 0 : MvPolynomial (Fin 2) ℚ) ^ a * X 1 ^ p.2).length).sum =
      (rows μ).sum := by
    have hmap : ∀ (l : List ℕ) (i : ℕ),
        ((l.zipIdx i).map fun p => ((List.range p.1).map fun a => (X 0 : MvPolynomial (Fin 2) ℚ) ^ a * X 1 ^ p.2).length).sum = l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro i
        simp [List.zipIdx_cons]
    exact hmap (rows μ) 0
  rw [h1]
  unfold rows
  have hcoe : ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  calc (μ.parts.sort (· ≥ ·)).sum = ((μ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).sum := rfl
    _ = μ.parts.sum := by rw [hcoe]
    _ = n := μ.parts_sum

private theorem w_main : ∀ (n : ℕ), 1 ≤ n → ∀ μ : Nat.Partition n,
    ∑ s ∈ Finset.range (n + 1), (-X 1 : MvPolynomial (Fin 2) ℚ) ^ s * (cellWeights μ).esymm (n - s) =
      if μ = Nat.Partition.indiscrete n then ∏ i ∈ Finset.range n, (X 0 ^ i - X 1 : MvPolynomial (Fin 2) ℚ)
      else 0 := by
  intro n hn μ
  have hcard : (cellWeights μ).card = n := card_cellWeights μ
  have hlhs : ∑ s ∈ Finset.range (n + 1), (-X 1 : MvPolynomial (Fin 2) ℚ) ^ s * (cellWeights μ).esymm (n - s) =
      ((cellWeights μ).map (fun w => w - X 1)).prod := by
    rw [prod_sub_eq_sum_esymm, hcard, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have e1 : n + 1 - 1 - s = n - s := by omega
    have e2 : n - (n - s) = s := by omega
    rw [e1, e2]
  rw [hlhs]
  split_ifs with hμ
  · subst hμ
    have hparts : (Nat.Partition.indiscrete n).parts = {n} := by
      simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, show n ≠ 0 by omega]
    have hrows : rows (Nat.Partition.indiscrete n) = [n] := by
      unfold rows
      rw [hparts]
      simp
    unfold cellWeights
    rw [hrows]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pow_zero, mul_one]
    rw [Multiset.map_coe, List.map_map, Multiset.prod_coe]
    have hrange : (Finset.range n).val = (List.range n : Multiset ℕ) := rfl
    rw [Finset.prod_eq_multiset_prod, hrange, Multiset.map_coe, Multiset.prod_coe]
    rfl
  · have hrows_coe : ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
    have hlen : 2 ≤ (rows μ).length := by
      by_contra hlt
      push Not at hlt
      have hne0 : (rows μ).length ≠ 0 := by
        intro h0
        have hnil : rows μ = [] := List.eq_nil_of_length_eq_zero h0
        have hparts0 : μ.parts = 0 := by
          rw [← hrows_coe, hnil]; rfl
        have := μ.parts_sum
        rw [hparts0] at this
        simp at this
        omega
      have hlen1 : (rows μ).length = 1 := by omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have hparts1 : μ.parts = {a} := by
        rw [← hrows_coe, ha]; rfl
      have han : a = n := by
        have := μ.parts_sum
        rw [hparts1] at this
        simpa using this
      apply hμ
      ext1
      rw [hparts1, han]
      simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.filter_singleton, show n ≠ 0 by omega]
    rcases rows_eq : rows μ with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
    · rw [rows_eq] at hlen; simp at hlen
    · rw [rows_eq] at hlen; simp at hlen
    · have hr1_pos : 0 < r1 := by
        have hmem : r1 ∈ μ.parts := by
          rw [← hrows_coe, rows_eq]
          simp
        exact μ.parts_pos hmem
      have hX1_mem : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ cellWeights μ := by
        unfold cellWeights
        rw [rows_eq]
        simp only [List.zipIdx_cons, List.flatMap_cons, Multiset.mem_coe, List.mem_append,
          List.mem_map, List.mem_range]
        right; left
        refine ⟨0, hr1_pos, ?_⟩
        simp
      have h0_mem : (0 : MvPolynomial (Fin 2) ℚ) ∈ (cellWeights μ).map (fun w => w - X 1) := by
        refine Multiset.mem_map.mpr ⟨X 1, hX1_mem, sub_self _⟩
      exact Multiset.prod_eq_zero h0_mem

end OMA.S_arxiv_1808_00582

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := OMA.S_arxiv_1808_00582.w_main
