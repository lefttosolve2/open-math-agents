import OMAStatements.S_mse_2494916

-- Credit: @dogaozden

namespace OMA.Aux2494916

abbrev Q := Equiv.Perm (Fin 5)

def pairs : List (Q × Q) := [
  (1, 1),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (2:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (2:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (2:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (2:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 2)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (2:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (2:Fin 5) 3 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 2), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (2:Fin 5) 4 * Equiv.swap (1:Fin 5) 4 * Equiv.swap (0:Fin 5) 1)),
  ((Equiv.swap (3:Fin 5) 4 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (3:Fin 5) 4 * Equiv.swap (0:Fin 5) 1))]

def comm (ab : Q × Q) : Q := ab.1 * ab.2 * ab.1⁻¹ * ab.2⁻¹

theorem pairs_sign : ∀ ab ∈ pairs, Equiv.Perm.sign ab.1 = 1 ∧ Equiv.Perm.sign ab.2 = 1 := by
  intro ab hab
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  subst h <;> simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

set_option maxRecDepth 200000 in
theorem card_image : (pairs.map comm).toFinset.card = 60 := by decide +kernel

theorem card_even : (Finset.univ.filter (fun g : Q => Equiv.Perm.sign g = 1)).card = 60 := by
  have h1 := two_mul_card_alternatingGroup (α := Fin 5)
  have h2 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm]; rfl
  have h3 : Fintype.card (alternatingGroup (Fin 5)) =
      (Finset.univ.filter (fun g : Q => Equiv.Perm.sign g = 1)).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun g => Equiv.Perm.mem_alternatingGroup))
  omega

theorem comm_sign (ab : Q × Q) : Equiv.Perm.sign (comm ab) = 1 := by
  simp only [comm, map_mul, map_inv]
  rw [mul_comm (Equiv.Perm.sign ab.1) (Equiv.Perm.sign ab.2)]
  group

theorem mem_image (g : Q) (hg : Equiv.Perm.sign g = 1) : g ∈ (pairs.map comm).toFinset := by
  have hsub : (pairs.map comm).toFinset ⊆ Finset.univ.filter (fun g : Q => Equiv.Perm.sign g = 1) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨ab, _, rfl⟩ := hx
    simp [comm_sign]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_image, card_even])
  rw [heq]
  simp [hg]

end OMA.Aux2494916

open OMA.Aux2494916 in
theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  have h := mem_image g hg
  simp only [List.mem_toFinset, List.mem_map] at h
  obtain ⟨ab, hab, he⟩ := h
  exact ⟨ab.1, ab.2, (pairs_sign ab hab).1, (pairs_sign ab hab).2, he⟩
