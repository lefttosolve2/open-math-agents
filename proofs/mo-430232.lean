import OMAStatements.S_mo_430232

open OMA.S_mo_430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  classical
  intro α G _ _ letter hs
  have happ (v w : List α) : evalWord letter (v++w) = evalWord letter v * evalWord letter w := by
    simp [evalWord]
  constructor
  · rintro ⟨σ,hσ,M,hM⟩
    choose w hw using hs
    refine Finite.of_injective (fun g => M.eval (w g)) ?_
    intro g h he
    have hh : evalWord letter (w g ++ w h⁻¹) = 1 := by
      have he' : M.eval (w g ++ w h⁻¹) = M.eval (w h ++ w h⁻¹) := by
        simp only [DFA.eval,DFA.evalFrom_of_append] at he ⊢
        rw [he]
      have hv : w h ++ w h⁻¹ ∈ M.accepts := by
        rw [hM]
        change evalWord letter (w h ++ w h⁻¹) = 1
        simp [happ,hw]
      have hv' := (M.mem_accepts).mpr (he'.symm ▸ (M.mem_accepts).mp hv)
      rwa [hM] at hv'
    rw [happ,hw,hw] at hh
    exact mul_inv_eq_one.mp hh
  · intro hf
    let M : DFA α G := ⟨fun x a => x*letter a,1,{1}⟩
    have h (v : List α) (x : G) : M.evalFrom x v = x*evalWord letter v := by
      induction v generalizing x with
      | nil => simp [evalWord]
      | cons a v ih =>
        rw [DFA.evalFrom_cons,ih]
        simp [M,evalWord,mul_assoc]
    apply Language.isRegular_iff.mpr
    refine ⟨G,Fintype.ofFinite G,M,?_⟩
    ext v
    change M.evalFrom 1 v ∈ ({1} : Set G) ↔ evalWord letter v = 1
    rw [h,one_mul]
    rfl
