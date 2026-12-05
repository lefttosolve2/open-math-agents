import OMAStatements.S_mo_128231

namespace OMA.P_mo_128231

theorem solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hnonexp hshift hbound x y hsharp
  have h1 : dist (φ x) (φ y) ≤ dist x y := hnonexp x y
  have h2 : |I (φ x) - I (φ y)| ≤ dist (φ x) (φ y) := hbound (φ x) (φ y)
  have h3 : I (φ x) - I (φ y) = I x - I y := by rw [hshift x, hshift y]; ring
  rw [h3, hsharp] at h2
  exact le_antisymm h1 h2

end OMA.P_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main :=
  OMA.P_mo_128231.solution
