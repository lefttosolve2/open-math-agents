import OMAStatements.S_mo_484915
import Mathlib

lemma adj_adj (a : Matrix (Fin 2) (Fin 2) ℂ) : a.adjugate.adjugate = a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

lemma adj_equiv : ∃ s : Matrix (Fin 2) (Fin 2) ℂ ≃+* (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ,
    ∀ a, MulOpposite.unop (s a) = a.adjugate :=
  ⟨{ toFun := fun A => MulOpposite.op A.adjugate
     invFun := fun A => A.unop.adjugate
     left_inv := fun A => adj_adj A
     right_inv := fun A => by simp only [adj_adj, MulOpposite.op_unop]
     map_mul' := fun A B => by
       show MulOpposite.op (A * B).adjugate
         = MulOpposite.op A.adjugate * MulOpposite.op B.adjugate
       rw [← MulOpposite.op_mul, Matrix.adjugate_mul_distrib]
     map_add' := fun A B => by
       show MulOpposite.op (A + B).adjugate
         = MulOpposite.op A.adjugate + MulOpposite.op B.adjugate
       rw [← MulOpposite.op_add]
       congr 1
       ext i j
       fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring }, fun _ => rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484915.main) := by
  intro h
  obtain ⟨s, hs⟩ := adj_equiv
  have hz : Complex.I ∉ Set.range (algebraMap ℝ ℂ) := by
    rintro ⟨r, hr⟩
    have := congrArg Complex.im hr
    simp at this
  have hinv : Function.Involutive (fun a => MulOpposite.unop (s a)) :=
    fun a => by simp only [hs, adj_adj]
  have hscal : ∀ k : ℝ, MulOpposite.unop (s (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) k))
      = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) k := by
    intro k
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.algebraMap_matrix_apply]
  obtain ⟨t, e, -, -, he⟩ := @h ℝ ℂ inferInstance inferInstance inferInstance (RingEquiv.refl ℝ)
    (fun _ => rfl) ⟨Complex.I, fun d => mul_comm _ _, hz⟩ 2 (by norm_num) s hinv hscal
  obtain ⟨a, ha⟩ := e.surjective !![(1:ℂ), 0; 0, 0]
  have h1 : MulOpposite.unop (s a) = a := by
    apply e.injective
    ext i j
    rw [he, ha]
    fin_cases i <;> fin_cases j <;> simp
  have h1' : a.adjugate = a := (hs a).symm.trans h1
  have h2 : a * a = a := by
    apply e.injective
    simp only [map_mul, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : a = a.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := Matrix.adjugate_mul a
    rwa [h1', h2] at this
  obtain ⟨d, hd⟩ : ∃ d : ℂ, a = d • (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, h4⟩
  subst hd
  have h5 : d * d = d := by
    have := congrFun (congrFun h2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h6 : d = 0 ∨ d = 1 := by
    have h7 : d * (d - 1) = 0 := by linear_combination h5
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact Or.inl h8
    · exact Or.inr (by linear_combination h8)
  rcases h6 with rfl | rfl
  · rw [zero_smul, map_zero] at ha
    have := congrFun (congrFun ha 0) 0
    simp at this
  · rw [one_smul, map_one] at ha
    have := congrFun (congrFun ha 1) 1
    simp at this
