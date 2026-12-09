import OMAStatements.S_mo_483286

open OMA.S_mo_483286

namespace MO483286

/-- In dimension at least three, any two vectors have a common nonzero orthogonal vector. -/
theorem exists_orth2 {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → ℝ) :
    ∃ r : Fin n → ℝ, r ≠ 0 ∧ r ⬝ᵥ p = 0 ∧ r ⬝ᵥ q = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun r => (r ⬝ᵥ p, r ⬝ᵥ q)
      map_add' := fun a b => by simp [add_dotProduct]
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rw [LinearMap.mem_ker] at hr
  exact ⟨r, hr0, congrArg Prod.fst hr, congrArg Prod.snd hr⟩

end MO483286

theorem OMA.solution : type_of% @OMA.S_mo_483286.main := by
  intro n hn h hcart
  obtain ⟨-, -, -, -, -, hpos⟩ := hcart
  set u := h (Units.mk0 Complex.I Complex.I_ne_zero)
  set g : Matrix (Fin n) (Fin n) ℝ := (u : Matrix (Fin n) (Fin n) ℝ) with hg
  set p : Fin n → ℝ := fun _ => 1 with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [hp] at this
  obtain ⟨r, hr, hrp, hrq⟩ := MO483286.exists_orth2 hn p (g.mulVec p)
  set X := Matrix.vecMulVec p r with hX
  have htr : Matrix.trace X = 0 := by
    rw [hX, Matrix.trace_vecMulVec, dotProduct_comm, hrp]
  have hX0 : X ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
    intro h0
    have := congrFun (congrFun h0 i) j
    simp only [hX, Matrix.vecMulVec_apply, Matrix.zero_apply] at this
    exact mul_ne_zero hi hj this
  have hXgX : X * g * X = 0 := by
    rw [hX, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, hrq,
      zero_smul]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have h1 := hpos X htr hX0
  have h2 : X * (g * X * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hXgX, zero_mul]
  simp only at h1
  rw [h2, Matrix.trace_zero, mul_zero, neg_zero] at h1
  exact lt_irrefl 0 h1
