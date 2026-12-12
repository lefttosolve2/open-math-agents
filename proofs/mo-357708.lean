import OMAStatements.S_mo_357708

open OMA.S_mo_357708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  let bA : LinearMap.BilinForm ℝ ℝ :=
    LinearMap.mk₂ ℝ (fun x y : ℝ => x * y)
      (fun x y z => by simp [add_mul])
      (fun c x y => by simp [smul_eq_mul, mul_assoc])
      (fun x y z => by simp [mul_add])
      (fun c x y => by simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm])
  let b : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
    LinearMap.mk₂ ℝ (fun x y : ℝ × ℝ => x.1 * y.1 + 2 * x.2 * y.2)
      (fun x y z => by
        simp [add_mul, mul_add, smul_eq_mul] <;> ring)
      (fun c x y => by
        simp [add_mul, mul_add, smul_eq_mul] <;> ring)
      (fun x y z => by
        simp [add_mul, mul_add, smul_eq_mul] <;> ring)
      (fun c x y => by
        simp [add_mul, mul_add, smul_eq_mul] <;> ring)
  have hsimple : IsSimpleAlg ℝ := by
    constructor
    · infer_instance
    · intro I hI
      by_cases hbot : I = ⊥
      · exact Or.inl hbot
      · right
        rw [Submodule.eq_top_iff']
        intro y
        have hex : ∃ x : ℝ, x ∈ I ∧ x ≠ 0 := by
          by_contra hn
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro x hxI
          by_contra hx
          exact hn ⟨x, hxI, hx⟩
        obtain ⟨x, hxI, hx⟩ := hex
        have hy : (y / x) * x ∈ I := hI (y / x) x hxI
        simpa only [div_mul_cancel₀ y hx] using hy
  have hbA : IsAssocInner (fun x y : ℝ => x * y) bA := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [bA, LinearMap.mk₂_apply]
      ring
    · intro x hx
      simp only [bA, LinearMap.mk₂_apply]
      exact mul_self_pos.mpr hx
    · intro x y z
      simp only [bA, LinearMap.mk₂_apply]
      ring
  have hb : IsAssocInner (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) b := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [b, LinearMap.mk₂_apply]
      ring
    · intro x hx
      simp only [b, LinearMap.mk₂_apply]
      rcases eq_or_ne x.1 0 with h1 | h1
      · have h2 : x.2 ≠ 0 := by
          intro h2
          apply hx
          apply Prod.ext
          · exact h1
          · exact h2
        have hp := mul_self_pos.mpr h2
        have hn := mul_self_nonneg x.1
        nlinarith
      · have hp := mul_self_pos.mpr h1
        have hn := mul_self_nonneg x.2
        nlinarith
    · intro x y z
      simp only [b, LinearMap.mk₂_apply]
      ring
  obtain ⟨c, hc, heq⟩ := h ℝ ℝ bA bA hsimple hsimple hbA hbA b hb
  have h1 := heq (1, 0) (1, 0)
  have h2 := heq (0, 1) (0, 1)
  norm_num [b, bA] at h1 h2
  linarith
