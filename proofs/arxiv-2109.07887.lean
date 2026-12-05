import OMAStatements.S_arxiv_2109_07887


theorem testA {V : Type*} [AddCommGroup V] [Module ℝ V] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x a b c : V) :
    R (-x) a b c = - R x a b c := by
  letI i1 : AddCommGroup (V →ₗ[ℝ] ℝ) := inferInstance
  letI i2 : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := inferInstance
  letI i3 : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := inferInstance
  rw [LinearMap.map_neg]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi kähler₁ kähler₂
  have key : ∀ x y, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have hb := bianchi x (J x) y (J y)
    have h1 : R (J x) y x (J y) = - R x (J y) x (J y) := by
      have := kähler₁ (J x) y x (J y)
      have h' : R (J (J x)) (J y) x (J y) = - R x (J y) x (J y) := by
        rw [complex]; exact testA R x _ _ _
      linarith
    have h2 : R y x (J x) (J y) = - R x y x y := by
      rw [kähler₂, skew₁]
    linarith
  have zero : ∀ x (a : ℝ), R x (a • x) x (a • x) = 0 := by
    intro x a
    have : R x x = 0 := by
      ext z w
      have := skew₁ x x z w
      simp only [LinearMap.zero_apply]
      linarith
    simp [this]
  have dich : ∀ x y : V, (∃ a : ℝ, y = a • x) ∨ ¬ ∃ a : ℝ, y = a • x := fun _ _ => em _
  have both : ∀ x y : V, x ≠ 0 → y ≠ 0 → (∃ a : ℝ, y = a • x) → (∃ b : ℝ, J y = b • x) → False := by
    rintro x y hx hy ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hy
    rw [map_smul] at hb
    have hJ : J x = (b / a) • x := by
      rw [div_eq_inv_mul, mul_smul, ← hb, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have := complex x
    rw [hJ, map_smul, hJ, smul_smul] at this
    have h2 : ((b / a) * (b / a) + 1) • x = 0 := by
      rw [add_smul, this, one_smul]; simp
    rcases smul_eq_zero.mp h2 with h | h
    · nlinarith [mul_self_nonneg (b / a)]
    · exact hx h
  constructor
  · intro H x y hx hy
    rw [key]
    have t1 : R x y x y ≤ 0 := by
      rcases dich x y with ⟨a, rfl⟩ | h
      · rw [zero]
      · exact H x y hx h
    have t2 : R x (J y) x (J y) ≤ 0 := by
      rcases dich x (J y) with ⟨a, h⟩ | h
      · rw [h, zero]
      · exact H x _ hx h
    linarith
  · intro H x y hx hy
    rw [key]
    have t1 : R x y x y ≤ 0 := by
      rcases dich x y with ⟨a, rfl⟩ | h
      · rw [zero]
      · exact (H x y hx h).le
    have t2 : R x (J y) x (J y) ≤ 0 := by
      rcases dich x (J y) with ⟨a, h⟩ | h
      · rw [h, zero]
      · exact (H x _ hx h).le
    rcases dich x y with h1 | h1
    · rcases dich x (J y) with h2 | h2
      · exact (both x y hx hy h1 h2).elim
      · linarith [H x _ hx h2]
    · linarith [H x y hx h1]
