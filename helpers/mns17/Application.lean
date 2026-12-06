import MNS17

namespace MNS17
/-- The comparability step needed when splitting a canonical middle layer.
Constructing the canonical rank and proving the size bounds remain separate. -/
theorem middle_layer_comparable {n k : ℕ} {F : Finset (Finset (Fin n))}
    {r : Finset (Fin n) → Fin k} (hF : Saturated F k) (hc : Canonical F r)
    {H : Finset (Fin n)} (hH : Homogeneous F H) (hk : 1 ≤ k)
    (T : Finset (Fin n))
    (hT : T ∉ Layer F r ⟨(k - 1) / 2, by omega⟩) :
    ∃ B ∈ Layer F r ⟨(k - 1) / 2, by omega⟩, B ⊂ T ∨ T ⊂ B := by
  exact (lemma17 hF hc hH _).2 T hT
#print axioms middle_layer_comparable
end MNS17
