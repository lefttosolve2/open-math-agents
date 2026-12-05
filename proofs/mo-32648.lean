import OMAStatements.S_mo_32648

open OMA.S_mo_32648

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _ χ _ f F hComm hStable g
  let ψ := Abelianization.lift χ
  have hPowers : Powers G p ≤ ψ.ker := by
    rintro _ ⟨z, rfl⟩
    change ψ (z ^ p) = 1
    rw [map_pow]
    exact ZModModule.char_nsmul_eq_zero p (Multiplicative.toAdd (ψ z))
  let φ := QuotientGroup.lift (Powers G p) ψ hPowers
  have hχ (x : G) : φ (q G p x) = χ x := by
    rfl
  have hMem (x : G) : q G p x ∈ χ.ker.map (q G p) ↔ x ∈ χ.ker := by
    constructor
    · rintro ⟨y, hy, hEq⟩
      change χ x = 1
      rw [← hχ x, ← hEq, hχ y]
      exact hy
    · intro h
      exact ⟨x, h, rfl⟩
  rw [← hMem (f g), ← hMem g, hComm]
  constructor
  · intro h
    rw [← hStable] at h
    obtain ⟨y, hy, hyEq⟩ := h
    exact F.injective hyEq ▸ hy
  · intro h
    rw [← hStable]
    exact ⟨_, h, rfl⟩
