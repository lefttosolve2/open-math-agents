import OMAStatements.S_mo_261348
import Mathlib

/-!
Another example: the edge set of `K_5` minus one edge (`{0, 1}`), on `5` points. Its
intersection graph is the line graph of `K_5 - e`. The colouring `{a, b} ↦ a + b mod 5` is
proper, so `χ ≤ 5`. A colour class consists of pairwise disjoint pairs of `5` points, so it has
at most `2` members; four colours cover at most `8` of the `9` members, so `χ > 4`. This family
is not a near-pencil (it has `9` members, a near-pencil `5`), not the edge set of `K_5`, and not
a projective plane (no member contains both `0` and `1`).
-/

namespace OMA.P261348

open OMA.S_mo_261348

/-- The edge set of `K_5` minus `{0, 1}`. -/
def L5 : Finset (Finset (Fin 5)) := ((Finset.univ : Finset (Fin 5)).powersetCard 2).erase {0, 1}

lemma lin : IsLinear L5 := by
  unfold IsLinear L5
  decide

/-- The colouring by the sum of the endpoints modulo `5`. -/
def col (e : L5) : Fin 5 := ⟨(∑ x ∈ (e : Finset (Fin 5)), (x : ℕ)) % 5, Nat.mod_lt _ (by norm_num)⟩

lemma col_ok : ∀ v w : L5, v ≠ w → ((v : Finset (Fin 5)) ∩ w).Nonempty → col v ≠ col w := by
  unfold col L5
  decide

lemma no_three : ∀ S : Finset L5, 2 < S.card →
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ ((v : Finset (Fin 5)) ∩ w).Nonempty := by
  unfold L5
  decide +kernel

lemma colorable5 : (interGraph L5).Colorable 5 :=
  ⟨SimpleGraph.Coloring.mk col fun {v w} h => by
    rw [interGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨hne, h | h⟩
    · exact col_ok v w hne h
    · exact (col_ok w v (Ne.symm hne) h).symm⟩

lemma not_colorable4 : ¬ (interGraph L5).Colorable 4 := by
  rintro ⟨c⟩
  have hcard : (Finset.univ : Finset (Fin 4)).card * 2 < (Finset.univ : Finset L5).card := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_coe]
    unfold L5
    decide
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun v => c v) (fun a _ => Finset.mem_univ _) hcard
  obtain ⟨v, hv, w, hw, hne, hint⟩ := no_three _ hy
  rw [Finset.mem_filter] at hv hw
  have hadj : (interGraph L5).Adj v w := by
    rw [interGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hint⟩
  exact c.valid hadj (hv.2.trans hw.2.symm)

lemma chi5 : (interGraph L5).chromaticNumber = (5 : ℕ) := by
  apply le_antisymm colorable5.chromaticNumber_le
  have h4 : ¬ (interGraph L5).chromaticNumber ≤ (4 : ℕ) := by
    rw [SimpleGraph.chromaticNumber_le_iff_colorable]
    exact not_colorable4
  rw [not_le] at h4
  exact Order.add_one_le_of_lt h4

lemma not_pencil : ¬ IsNearPencil L5 := by
  rintro ⟨j, hj⟩
  have h := congrArg Finset.card hj
  revert h
  unfold L5
  fin_cases j <;> decide

lemma not_complete : L5 ≠ (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
  unfold L5
  decide

lemma not_plane : ¬ IsProjectivePlane L5 := by
  rintro ⟨h, -, -⟩
  obtain ⟨e, ⟨he, h0, h1⟩, -⟩ := h 0 1 (by decide)
  have key : ∀ e ∈ L5, ¬ ((0 : Fin 5) ∈ e ∧ (1 : Fin 5) ∈ e) := by
    unfold L5
    decide
  exact key e he ⟨h0, h1⟩

end OMA.P261348

open OMA.P261348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261348.main) := by
  intro h
  rcases h 5 (by norm_num) L5 lin chi5 with h1 | h2 | h3
  · exact not_pencil h1
  · exact not_complete h2
  · exact not_plane h3
