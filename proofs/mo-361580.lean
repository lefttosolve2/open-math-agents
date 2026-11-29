import OMAStatements.S_mo_361580

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro h
    have h₁ (x : X) : φ 1 x = 1 := by
      have hx := h 1 1 x
      simp only [one_mul, one_smul] at hx
      exact mul_left_cancel (by simpa only [mul_one] using hx : φ 1 x * 1 = φ 1 x * φ 1 x) |>.symm
    refine ⟨{
      toFun := fun g => ⟨fun x => φ g (g⁻¹ • x), g⟩
      map_one' := ?_
      map_mul' := ?_ }, fun _ => rfl, ?_⟩
    · apply SemidirectProduct.ext
      · funext x
        simpa using h₁ x
      · rfl
    · intro g k
      apply SemidirectProduct.ext
      · funext x
        change φ (g * k) ((g * k)⁻¹ • x) =
          φ g (g⁻¹ • x) * φ k (k⁻¹ • (g⁻¹ • x))
        simp [h, mul_smul]
      · rfl
    · intro g x
      simp
  · rintro ⟨s, hs, hφ⟩ g k x
    rw [← hφ, ← hφ, ← hφ, map_mul, SemidirectProduct.mul_left, hs]
    change (s g).left ((g * k) • x) *
      (s k).left (g⁻¹ • ((g * k) • x)) = _
    simp [mul_smul]
