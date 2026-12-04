import OMAStatements.S_mo_81123

namespace OMA.X_mo_81123

theorem X_main : ∀ (G : Type) [Group G] [Fintype G],
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)),
      (∀ i, 0 < d i) ∧ ∀ a : MonoidAlgebra ℂ G,
        (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det = 0 ↔
          ∃ i, (e a i).det = 0 := by
  intro G _ _
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have key : IsUnit (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a) ↔ ∀ i, IsUnit (e a i).det := by
    constructor
    · intro h
      obtain ⟨u, hu⟩ := h
      have h1 : (u : Module.End ℂ (MonoidAlgebra ℂ G))
          ((↑u⁻¹ : Module.End ℂ (MonoidAlgebra ℂ G)) 1) = 1 := by
        rw [← Module.End.mul_apply, u.mul_inv]; rfl
      rw [hu] at h1
      set c := (↑u⁻¹ : Module.End ℂ (MonoidAlgebra ℂ G)) 1
      have hc : a * c = 1 := by simpa using h1
      intro i
      have : e a i * e c i = 1 := by
        have := congrArg (fun x => e x i) hc
        simpa using this
      exact Matrix.isUnit_det_of_right_inverse this
    · intro h
      have hb : IsUnit (e a) :=
        Pi.isUnit_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det _).mpr (h i)
      have ha : IsUnit a := by
        have := hb.map e.symm
        simpa using this
      exact ha.map (Algebra.lmul ℂ (MonoidAlgebra ℂ G))
  rw [← not_iff_not, not_exists]
  simp only [← ne_eq, ← isUnit_iff_ne_zero]
  rw [← LinearMap.isUnit_iff_isUnit_det, key]

end OMA.X_mo_81123

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := OMA.X_mo_81123.X_main
