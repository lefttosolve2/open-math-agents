-- Adapted from lefttosolve2/open-math-agents#68093 (Apache-2.0); modified.
import OMAStatements.S_oeis_a138159
import Mathlib

open OMA.S_oeis_a138159

namespace P138159

theorem part1 {n : ℕ} (p : Equiv.Perm (Fin n)) : occ321 p = ∑ i, L p i * R p i := by
  unfold occ321
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.2.1)
    (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [L, R, ← Finset.card_product]
  apply Finset.card_nbij' (fun t => (t.1, t.2.2)) (fun q => (q.1, j, q.2))
  · rintro ⟨a, b, c⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod]
    obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := h
    exact ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩
  · rintro ⟨a, c⟩ h
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod] at h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨h.1.1, h.2.1, h.2.2, h.1.2⟩, rfl⟩
  · rintro ⟨a, b, c⟩ h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  · rintro ⟨a, c⟩ _
    rfl

theorem part2 {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    R p i + (i.val + 1) = ((p i).val + 1) + L p i := by
  -- positions left of i split by the value comparison
  have hleft : (Finset.univ.filter (fun j : Fin n => j < i)).card =
      (Finset.univ.filter (fun j : Fin n => j < i ∧ p j < p i)).card + L p i := by
    rw [L, ← Finset.filter_filter, ← Finset.filter_filter,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin n => j < i))
        (p := fun j => p j < p i)]
    congr 1
    apply congrArg
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
      intro h
      exact (ne_of_lt h1) (p.injective h).symm
    · rintro ⟨h1, h2⟩
      exact ⟨h1, le_of_lt h2⟩
  -- values below p i split by the position
  have hval : (Finset.univ.filter (fun j : Fin n => p j < p i)).card =
      (Finset.univ.filter (fun j : Fin n => j < i ∧ p j < p i)).card + R p i := by
    rw [R, ← Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun j : Fin n => p j < p i)) (p := fun j => j < i)]
    congr 1
    · apply congrArg
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · apply congrArg
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h1⟩
        rintro rfl
        exact lt_irrefl _ h1
      · rintro ⟨h1, h2⟩
        exact ⟨h2, le_of_lt h1⟩
  have hI : (Finset.univ.filter (fun j : Fin n => j < i)).card = i.val := by
    have : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by
      ext j
      simp
    rw [this, Fin.card_Iio]
  have hV : (Finset.univ.filter (fun j : Fin n => p j < p i)).card = (p i).val := by
    have : (Finset.univ.filter (fun j : Fin n => p j < p i)) =
        (Finset.univ.filter (fun x : Fin n => x < p i)).map p.symm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro h
        exact ⟨p j, h, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    have h2 : Finset.univ.filter (fun x : Fin n => x < p i) = Finset.Iio (p i) := by
      ext j
      simp
    rw [this, Finset.card_map, h2, Fin.card_Iio]
  omega

end P138159

theorem OMA.solution : type_of% @OMA.S_oeis_a138159.main := by
  intro n p
  exact ⟨P138159.part1 p, P138159.part2 p⟩
