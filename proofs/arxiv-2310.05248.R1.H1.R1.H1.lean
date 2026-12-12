import OMAReductions.R_arxiv_2310_05248_R1_H1_R1

/-!
# The incidence bound for an obstructed path extension

Credit: @tyagishubham177

Under the contrary assumption on pairs of labels, the incidence degree
of a most frequent point plus the size of any label is at least m.
The three local obstructions give a contradiction according as zero,
one or more spare labels contain that point.
-/

open Finset

namespace BergeIncidence

private lemma space {m : ℕ} (A B : Finset (Fin m)) (z : Fin m)
    (hz : z ∉ A ∪ B) : (A ∪ B).card < m := by
  have h := card_le_univ (insert z (A ∪ B))
  rw [card_insert_of_notMem hz, Fintype.card_fin] at h
  omega

private lemma average {m n : ℕ} (B : Fin n → Finset (Fin m)) (D : ℕ)
    (hn : m ≤ n + 1) (size : ∀ y, 2 ≤ (B y).card)
    (degree : ∀ x, (univ.filter fun y => x ∈ B y).card ≤ D)
    (large : ∀ a b, a ≠ b → m < (B a).card + (B b).card) (y : Fin n) :
    m ≤ D + (B y).card := by
  have total : (∑ a, (B a).card) ≤ m * D := by
    calc
      (∑ a, (B a).card) =
          ∑ a, ∑ x : Fin m, if x ∈ B a then (1 : ℕ) else 0 := by
        refine sum_congr rfl ?_
        intro a _
        rw [← Finset.card_filter]
        apply congrArg Finset.card
        ext x
        simp
      _ = ∑ x : Fin m, ∑ a, if x ∈ B a then (1 : ℕ) else 0 := sum_comm
      _ = ∑ x : Fin m, (univ.filter fun a => x ∈ B a).card := by
        simp only [Finset.card_filter]
      _ ≤ ∑ _x : Fin m, D := sum_le_sum fun x _ => degree x
      _ = m * D := by simp
  by_contra bad
  let T := (univ : Finset (Fin n)).erase y
  have many : m ≤ T.card + 2 := by
    simp only [T, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
    omega
  have low : T.card * (D + 2) ≤ ∑ a ∈ T, (B a).card := by
    calc
      T.card * (D + 2) = ∑ _a ∈ T, (D + 2) := by simp
      _ ≤ ∑ a ∈ T, (B a).card := by
        refine sum_le_sum ?_
        intro a ha
        have h := large a y (mem_erase.mp ha).1
        omega
  have split : (∑ a ∈ T, (B a).card) + (B y).card = ∑ a, (B a).card :=
    sum_erase_add univ (fun a => (B a).card) (mem_univ y)
  have bound := Nat.mul_le_mul_right (D + 2) many
  have hy := size y
  have less : D + (B y).card < m := by omega
  nlinarith only [bound, low, split, total, hy, less]

end BergeIncidence

theorem OMA.solution : OMA.R_arxiv_2310_05248_R1_H1_R1.H1 := by
  intro m n B _ hn size v U I M cert
  obtain ⟨degree, spare, through, balance, outside, one, none, two⟩ := cert
  by_contra noPair
  have large : ∀ a b, a ≠ b → m < (B a).card + (B b).card := by
    intro a b hne
    exact lt_of_not_ge (fun h => noPair ⟨a, b, hne, h⟩)
  have bound := BergeIncidence.average B _ hn size degree large
  by_cases many : 1 < I.card
  · obtain ⟨y, hy, z, hz, hne⟩ := one_lt_card.mp many
    obtain ⟨R, hr, disj, x, hx⟩ := two y hy z hz hne
    have h := BergeIncidence.space R (B z) x hx
    rw [card_union_of_disjoint disj] at h
    have hlarge := large y z hne
    omega
  by_cases hit : I.Nonempty
  · obtain ⟨y, hy⟩ := hit
    obtain ⟨disj, x, hx⟩ := none y hy
    have h := BergeIncidence.space M (B y) x hx
    rw [card_union_of_disjoint disj] at h
    have need := bound y
    omega
  · obtain ⟨y, hy⟩ := spare
    have miss : v ∉ B y := fun h => hit ⟨y, (through y).mpr ⟨hy, h⟩⟩
    have empty : I.card = 0 := by
      by_contra h
      exact hit (card_pos.mp (by omega))
    have h := BergeIncidence.space M (B y) v
      (fun hv => (mem_union.mp hv).elim outside miss)
    have hsmall := one y hy miss
    have formula := card_union_add_card_inter M (B y)
    have need := bound y
    omega
