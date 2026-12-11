import OMAStatements.S_mo_472795

open OMA.S_mo_472795

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472795.main) := by
  intro h
  let P : Vec → Prop := fun V => Module.finrank ℝ V = 1
  have hP_iso : ∀ V W : Vec, P V → Nonempty (V ≃ₗ[ℝ] W) → P W := by
    rintro V W hV ⟨e⟩
    change Module.finrank ℝ W = 1
    rw [← e.finrank_eq]
    exact hV
  have hP_one : P (ModuleCat.of ℝ ℝ) := Module.finrank_self ℝ
  have hP_tensor : ∀ V W : Vec, P V → P W → P (ModuleCat.of ℝ (TensorProduct ℝ V W)) := by
    intro V W hV hW
    have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
    have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega)
    change Module.finrank ℝ (TensorProduct ℝ V W) = 1
    rw [Module.finrank_tensorProduct, hV, hW, mul_one]
  obtain ⟨T, hT⟩ := h P hP_iso hP_one hP_tensor
  let A : Cx P :=
    ⟨ChainComplex.of (fun _ => ModuleCat.of ℝ ℝ) (fun _ => 0) (fun _ => by simp),
     fun _ => Module.finrank_self ℝ⟩
  obtain ⟨e⟩ := hT A A 1
  have h1 : Module.finrank ℝ ((T A A).1.X 1) = 1 := (T A A).2 1
  have h2 : Module.finrank ℝ ((i : Fin (1 + 1)) → TensorProduct ℝ (A.1.X i.val) (A.1.X (1 - i.val))) = 2 := by
    have hfin : ∀ i : Fin (1 + 1), Module.finrank ℝ (TensorProduct ℝ (A.1.X i.val) (A.1.X (1 - i.val))) = 1 := by
      intro i
      exact hP_tensor (A.1.X i.val) (A.1.X (1 - i.val)) (A.2 i.val) (A.2 (1 - i.val))
    have hfinite : ∀ i : Fin (1 + 1), Module.Finite ℝ (TensorProduct ℝ (A.1.X i.val) (A.1.X (1 - i.val))) := by
      intro i
      exact Module.finite_of_finrank_pos (by rw [hfin i]; norm_num)
    rw [Module.finrank_pi_fintype ℝ]
    simp [hfin]
  rw [e.finrank_eq] at h1
  omega
