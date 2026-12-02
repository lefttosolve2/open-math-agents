import OMAStatements.S_mo_362193

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  have bounded (c p : ℕ) (hc : 27 ≤ c) (hp : p < 500) :
      (∃ x y : ℕ, p = x ^ 2 + c * y ^ 2) ↔
        ∃ x : Fin 23, ∃ y : Fin 5, p = x.val ^ 2 + c * y.val ^ 2 := by
    constructor
    · rintro ⟨x, y, h⟩
      have hx : x < 23 := by
        by_contra! hx
        have hx' : (23 : ℕ) ^ 2 ≤ x ^ 2 := by gcongr
        omega
      have hy : y < 5 := by
        by_contra! hy
        have hy' : 675 ≤ c * y ^ 2 := by
          calc
            675 = 27 * 5 ^ 2 := rfl
            _ ≤ c * y ^ 2 := by gcongr
        omega
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨x.val, y.val, h⟩
  have cubic : ∀ p : Fin 500, p.val.Prime → p.val % 3 = 1 →
      (2 ^ ((p.val - 1) / 3) % p.val = 1 ↔
        ∃ x : Fin 23, ∃ y : Fin 5, p.val = x.val ^ 2 + 27 * y.val ^ 2) := by decide +kernel
  have quartic : ∀ p : Fin 500, p.val.Prime → p.val % 4 = 1 →
      (2 ^ ((p.val - 1) / 4) % p.val = 1 ↔
        ∃ x : Fin 23, ∃ y : Fin 5, p.val = x.val ^ 2 + 64 * y.val ^ 2) := by decide +kernel
  constructor
  · intro p hp hPrime hMod
    rw [bounded 27 p (by decide) hp]
    exact cubic ⟨p, hp⟩ hPrime hMod
  · intro p hp hPrime hMod
    rw [bounded 64 p (by decide) hp]
    exact quartic ⟨p, hp⟩ hPrime hMod
