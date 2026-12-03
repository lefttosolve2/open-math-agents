import OMAStatements.S_mo_261406

namespace OMA.P_mo_261406

open OMA.S_mo_261406

theorem solution : Function.Injective root ∧
  (∀ k : ℤ, pair (root k) (root k) = 2) ∧
  (∀ (k : ℤ) (x y : V), pair (reflect k x) (reflect k y) = pair x y) ∧
  (∀ (k : ℤ) (x : V), reflect k (reflect k x) = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ h
    simpa [root] using congr_fun h 2
  · intro k
    simp [pair, root]
  · intro k x y
    simp [pair, reflect, root]
    ring
  · intro k x
    ext i
    fin_cases i <;> simp [pair, reflect, root] <;> ring

end OMA.P_mo_261406

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := OMA.P_mo_261406.solution
