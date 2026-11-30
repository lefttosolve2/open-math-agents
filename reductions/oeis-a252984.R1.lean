import OMAStatements.S_oeis_a252984

-- Reduction oeis-a252984.R1 of A252984: sum divides product permutation starting with 4
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A252984: injectivity proved, surjectivity from three small values and a recurrence property

Write `S k` and `P k` for the sum and the product of the first `k + 1` terms `a 0, …, a k`.

* `H1` (a finite computation): the values `1`, `2`, `3` occur among `a 0, …, a 21`.
* `H2` (the open rest): for every `m ≥ 5` and every bound `K` there is `k ≥ K` such that `m`
  occurs among `a 0, …, a k` or `S k + m` divides `P k * m`.

The reduction proves the rest:
* the next term always exists: if `L` is a list of positive integers containing `4`, with sum
  `S` and product `P = Q + 1`, then `m = S * Q` is larger than every member of `L` and
  `S + m = S * P` divides `P * m`; so the infimum defining the next term is attained;
* hence every term is at least `1` and differs from all earlier terms, which gives injectivity
  with no hypothesis;
* surjectivity by strong induction on `m`: `1, 2, 3` by `H1`, `4 = a 0`, and for `m ≥ 5` choose
  `K` beyond the first occurrences of all smaller positive values and `k ≥ K` from `H2`; if `m`
  has not occurred up to index `k`, it is a candidate for `a (k + 1)`, so `a (k + 1) ≤ m`, while
  `a (k + 1)` is positive and differs from all earlier terms, which include every positive value
  below `m`; so `a (k + 1) = m`.
-/

namespace OMA.R_oeis_a252984_R1

open OMA.S_oeis_a252984

/-- The values `1`, `2`, `3` occur among the first `22` terms. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∃ k : ℕ, k ≤ 21 ∧ a k = m

/-- Every `m ≥ 5` is, beyond any bound, already used or admissible as the next term. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    ((∃ j : ℕ, j ≤ k ∧ a j = m) ∨ ((tab k).sum + m) ∣ (tab k).prod * m)

/-- The next term exists: the defining set is nonempty, so its infimum belongs to it. -/
lemma next_spec (L : List ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) (h4 : 4 ∈ L) :
    1 ≤ next L ∧ next L ∉ L ∧ (L.sum + next L) ∣ L.prod * next L := by
  have hP0 : 0 < L.prod := List.prod_pos (fun x hx => hpos x hx)
  have hP4 : 4 ≤ L.prod := Nat.le_of_dvd hP0 (List.dvd_prod h4)
  have hS : ∀ x ∈ L, x ≤ L.sum := fun x hx => List.single_le_sum (fun y _ => Nat.zero_le y) x hx
  have hS4 : 4 ≤ L.sum := hS 4 h4
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, L.prod = Q + 1 := ⟨L.prod - 1, by omega⟩
  have hQ3 : 3 ≤ Q := by omega
  have hbig : L.sum < L.sum * Q := by nlinarith
  have hne : {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ (L.sum + m) ∣ L.prod * m}.Nonempty := by
    refine ⟨L.sum * Q, by omega, ?_, ?_⟩
    · intro hmem
      have := hS _ hmem
      omega
    · rw [hQ]
      exact Dvd.intro Q (by ring)
  exact Nat.sInf_mem hne

lemma tab_length (k : ℕ) : (tab k).length = k + 1 := by
  induction k with
  | zero => simp [tab]
  | succ k ih => simp [tab, ih]

lemma a_zero : a 0 = 4 := by
  simp [a, tab]

lemma a_succ (k : ℕ) : a (k + 1) = next (tab k) := by
  have h := tab_length k
  show (tab k ++ [next (tab k)]).getD (k + 1) 0 = next (tab k)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [h]

lemma tab_eq (k : ℕ) : tab k = (List.range (k + 1)).map a := by
  induction k with
  | zero => simp [tab, a_zero]
  | succ k ih =>
    rw [List.range_succ, List.map_append, ← ih, List.map_singleton, a_succ]
    rfl

lemma mem_tab (k x : ℕ) : x ∈ tab k ↔ ∃ j : ℕ, j ≤ k ∧ a j = x := by
  rw [tab_eq]
  simp [List.mem_map, List.mem_range, Nat.lt_succ_iff]

lemma tab_inv (k : ℕ) : (∀ x ∈ tab k, 1 ≤ x) ∧ 4 ∈ tab k := by
  induction k with
  | zero => simp [tab]
  | succ k ih =>
    obtain ⟨hpos, h4⟩ := ih
    have hs := next_spec (tab k) hpos h4
    constructor
    · intro x hx
      have hx' : x ∈ tab k ++ [next (tab k)] := hx
      rcases List.mem_append.mp hx' with h | h
      · exact hpos x h
      · rw [List.mem_singleton.mp h]
        exact hs.1
    · have : 4 ∈ tab k ++ [next (tab k)] := List.mem_append.mpr (Or.inl h4)
      exact this

/-- A term differs from every earlier term. -/
lemma key (i j : ℕ) (hij : i < j) : a i ≠ a j := by
  obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hpos, h4⟩ := tab_inv j'
  have hs := next_spec (tab j') hpos h4
  intro h
  apply hs.2.1
  rw [← a_succ, ← h]
  exact (mem_tab j' (a i)).mpr ⟨i, by omega, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252984.main := by
  intro h1 h2
  constructor
  · intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm3 : m ≤ 3
      · obtain ⟨k, _, hk⟩ := h1 m hm hm3
        exact ⟨k, hk⟩
      by_cases hm4 : m = 4
      · exact ⟨0, by rw [a_zero, hm4]⟩
      have hK : ∃ K : ℕ, ∀ m' : ℕ, 1 ≤ m' → m' < m → ∃ i : ℕ, i < K ∧ a i = m' := by
        choose! idx hidx using ih
        refine ⟨(Finset.range m).sup idx + 1, ?_⟩
        intro m' hm' hlt
        refine ⟨idx m', ?_, hidx m' hlt hm'⟩
        have := Finset.le_sup (f := idx) (Finset.mem_range.mpr hlt)
        omega
      obtain ⟨K, hK⟩ := hK
      obtain ⟨k, hKk, hcase⟩ := h2 m (by omega) K
      rcases hcase with ⟨j, _, hj⟩ | hdvd
      · exact ⟨j, hj⟩
      by_cases hused : m ∈ tab k
      · obtain ⟨j, _, hj⟩ := (mem_tab k m).mp hused
        exact ⟨j, hj⟩
      refine ⟨k + 1, ?_⟩
      obtain ⟨hpos, h4⟩ := tab_inv k
      obtain ⟨hs1, hs2, _⟩ := next_spec (tab k) hpos h4
      have hle : next (tab k) ≤ m := Nat.sInf_le ⟨hm, hused, hdvd⟩
      rw [a_succ]
      by_contra hne
      have hlt : next (tab k) < m := by omega
      obtain ⟨i, hiK, hi⟩ := hK (next (tab k)) hs1 hlt
      exact hs2 ((mem_tab k _).mpr ⟨i, by omega, hi⟩)

end OMA.R_oeis_a252984_R1
