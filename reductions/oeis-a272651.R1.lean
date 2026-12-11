import OMAStatements.S_oeis_a272651

/-!
A configuration avoiding collinear triples has at most two points in each row and column.
Equality forces every row and column to have degree two in the associated bipartite graph.
The two hypotheses isolate its decomposition into perfect matchings and the remaining
arithmetic problem about collinear triples in a pair of disjoint permutation graphs.
-/

namespace OMA.R_oeis_a272651_R1

open OMA.S_oeis_a272651

private theorem row_bound {n : ℕ} {S : Finset (Fin n × Fin n)} (h : NoThreeInLine S)
    (i : Fin n) : (S.filter (fun x => x.1 = i)).card ≤ 2 := by
  by_contra! hlarge
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hlarge
  rw [Finset.mem_filter] at hp hq hr
  apply h p hp.1 q hq.1 r hr.1 hpq hpr hqr
  simp [Collinear3, hp.2, hq.2, hr.2]

private theorem col_bound {n : ℕ} {S : Finset (Fin n × Fin n)} (h : NoThreeInLine S)
    (j : Fin n) : (S.filter (fun x => x.2 = j)).card ≤ 2 := by
  by_contra! hlarge
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hlarge
  rw [Finset.mem_filter] at hp hq hr
  apply h p hp.1 q hq.1 r hr.1 hpq hpr hqr
  simp [Collinear3, hp.2, hq.2, hr.2]

private theorem fiber_total {n : ℕ} (S : Finset (Fin n × Fin n))
    (f : Fin n × Fin n → Fin n) :
    S.card = ∑ i : Fin n, (S.filter (fun x => f x = i)).card :=
  Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

private theorem saturated {n : ℕ} {S : Finset (Fin n × Fin n)}
    (f : Fin n × Fin n → Fin n) (hS : S.card = 2 * n)
    (h : ∀ i, (S.filter (fun x => f x = i)).card ≤ 2) (i : Fin n) :
    (S.filter (fun x => f x = i)).card = 2 := by
  apply le_antisymm (h i)
  by_contra! hlt
  have hsum : (∑ j : Fin n, (S.filter (fun x => f x = j)).card) < ∑ _ : Fin n, (2 : ℕ) :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hlt⟩
  rw [← fiber_total S f, hS] at hsum
  simpa [Nat.mul_comm] using hsum

private theorem card_le_of_noThree {n : ℕ} {S : Finset (Fin n × Fin n)}
    (h : NoThreeInLine S) : S.card ≤ 2 * n := by
  calc
    S.card = ∑ i : Fin n, (S.filter (fun x => x.1 = i)).card := fiber_total S Prod.fst
    _ ≤ ∑ _ : Fin n, (2 : ℕ) := Finset.sum_le_sum (fun i _ => row_bound h i)
    _ = 2 * n := by simp [Nat.mul_comm]

/-- Every spanning 2-regular subgraph of the bipartite grid has two perfect matchings. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n × Fin n)),
    (∀ i : Fin n, (S.filter (fun x => x.1 = i)).card = 2) →
    (∀ j : Fin n, (S.filter (fun x => x.2 = j)).card = 2) →
    ∃ p q : Equiv.Perm (Fin n), ∀ i, p i ≠ q i ∧ (i, p i) ∈ S ∧ (i, q i) ∈ S

/-- Two disjoint permutation graphs on a sufficiently large grid contain a collinear triple. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p q : Equiv.Perm (Fin n), (∀ i, p i ≠ q i) →
    ∃ i j k a b c : Fin n,
      i < j ∧ j < k ∧ (a = p i ∨ a = q i) ∧ (b = p j ∨ b = q j) ∧ (c = p k ∨ c = q k) ∧
        Collinear3 ((i : ℤ), (a : ℤ)) ((j : ℤ), (b : ℤ)) ((k : ℤ), (c : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272651.main := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h2
  refine ⟨N, fun n hn => ?_⟩
  have hb : BddAbove {k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧ NoThreeInLine S} := by
    refine ⟨2 * n, ?_⟩
    rintro k ⟨S, rfl, hS⟩
    exact card_le_of_noThree hS
  have h0 : ({k : ℕ | ∃ S : Finset (Fin n × Fin n), S.card = k ∧ NoThreeInLine S} : Set ℕ).Nonempty :=
    ⟨0, ∅, rfl, by simp [NoThreeInLine]⟩
  obtain ⟨S, hcard, hS⟩ := Nat.sSup_mem h0 hb
  change S.card = a n at hcard
  rw [← hcard]
  apply lt_of_le_of_ne (card_le_of_noThree hS)
  intro heq
  obtain ⟨p, q, hpq⟩ := h1 n S (saturated Prod.fst heq (row_bound hS))
    (saturated Prod.snd heq (col_bound hS))
  obtain ⟨i, j, k, x, y, z, hij, hjk, hx, hy, hz, hc⟩ := hN n hn p q (fun i => (hpq i).1)
  have hmem (i r : Fin n) (hr : r = p i ∨ r = q i) : (i, r) ∈ S := by
    rcases hr with rfl | rfl
    · exact (hpq i).2.1
    · exact (hpq i).2.2
  have hpne {i j x y : Fin n} (hij : i < j) : (i, x) ≠ (j, y) :=
    fun he => hij.ne (congrArg Prod.fst he)
  exact hS _ (hmem i x hx) _ (hmem j y hy) _ (hmem k z hz)
    (hpne hij) (hpne (hij.trans hjk)) (hpne hjk) hc

end OMA.R_oeis_a272651_R1
