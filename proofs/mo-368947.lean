import OMAStatements.S_mo_368947

/-!
# Proof for mo-368947

Let `f = fst ∘ d₂ : A × B → T`.

* `ker f = ker d₂`: if `(d₂ v).1 = 0` then `d₂ v = (0, s)` with `s = (d₂ v).2`, and
  `d₁ (0, s) = d₁ (d₂ v) = 0 = d₁ (0, 0)`; injectivity of `y ↦ d₁ (0, y)` gives `s = 0`.
* `ker d₂ = range d₃ ≅ Z` since `d₃` is injective, so `dim ker f = dim Z = part m n 2 1`.
* Rank-nullity on `A × B` gives `dim range f = dim A + dim B - dim Z = r`.
* `dim (T ⧸ range f) = dim T - dim range f = part m n 0 0 - r`.
-/

open LinearMap Module in
theorem OMA.solution : type_of% @OMA.S_mo_368947.main := by
  intro m n Z A B T S H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₃ d₂ d₁ h3 hex h12 hinj hZ hA hB hT f r
  have hker : ker f = ker d₂ := by
    ext v
    simp only [mem_ker]
    constructor
    · intro hv
      have hv' : (d₂ v).1 = 0 := hv
      have h0 : d₂ v = (0, (d₂ v).2) := Prod.ext hv' rfl
      have hc : d₁ (d₂ v) = 0 := LinearMap.congr_fun h12 v
      have hs : d₁ (0, (d₂ v).2) = d₁ (0, (0 : S)) := by
        rw [← h0, hc]
        exact (map_zero d₁).symm
      have hs2 : (d₂ v).2 = 0 := hinj hs
      exact Prod.ext hv' hs2
    · intro hv
      show (d₂ v).1 = 0
      rw [hv]
      rfl
  have hkZ : finrank ℂ (ker f) = finrank ℂ Z := by
    rw [hker, ← hex]
    exact (LinearEquiv.ofInjective d₃ h3).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hprod : finrank ℂ (A × B) = finrank ℂ A + finrank ℂ B := Module.finrank_prod
  have hq := Submodule.finrank_quotient_add_finrank (range f)
  refine ⟨by omega, ?_, ?_⟩
  · show finrank ℂ (range f) = OMA.S_mo_368947.part m n 2 0 + OMA.S_mo_368947.part m n 1 1 -
      OMA.S_mo_368947.part m n 2 1
    omega
  · show finrank ℂ (T ⧸ range f) = OMA.S_mo_368947.part m n 0 0 -
      (OMA.S_mo_368947.part m n 2 0 + OMA.S_mo_368947.part m n 1 1 - OMA.S_mo_368947.part m n 2 1)
    omega
