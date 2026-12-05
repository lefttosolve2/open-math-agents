import OMAStatements.S_arxiv_2101_03538
import Mathlib

namespace OMA.S_arxiv_2101_03538

noncomputable def TM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

noncomputable def PM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

noncomputable def fM : Generator 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .loop _ => TM
  | .crossing (.braid _ _) => -1
  | .crossing (.singular _) => PM

theorem hTT : TM * TM = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TM, Matrix.mul_apply, Fin.sum_univ_two]

theorem hPP : PM * PM = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PM, Matrix.mul_apply, Fin.sum_univ_two]

theorem hrel : ∀ ⦃x y : Free 2⦄, Relations 1 2 x y →
    FreeAlgebra.lift ℂ fM x = FreeAlgebra.lift ℂ fM y := by
  intro x y h
  cases h with
  | tInv b => simp [t, fM, hTT]
  | gInv i b => simp [g, fM]
  | gFar i j h => simp [g, fM]
  | braid i j h => simp [g, fM]
  | pFar i j h => simp [p, fM]
  | gPFar i j h => simp [g, p, fM]
  | gPSame i => simp [g, p, fM]
  | mixed i j h => simp [g, p, fM]
  | tGFar i h => simp [g, t, fM]
  | tPFar i h =>
    exfalso
    have := i.isLt
    omega
  | tBraid i h => simp [g, t, fM]
  | tMixed i h =>
    simp only [g, t, p, map_mul, FreeAlgebra.lift_ι_apply, fM]
    have e1 : TM * -1 * TM * PM = -PM := by
      rw [mul_neg, mul_one, neg_mul, hTT, neg_mul, one_mul]
    have e2 : PM * TM * -1 * TM = -PM := by
      rw [mul_neg, mul_one, neg_mul, mul_assoc, hTT, mul_one]
    rw [e1, e2]
  | quadratic i => simp [g, fM]

noncomputable def phi : Hecke 1 2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fM, hrel⟩

theorem phi_gen (x : Generator 2) :
    phi (RingQuot.mkAlgHom ℂ (Relations 1 2) (FreeAlgebra.ι ℂ x)) = fM x := by
  unfold phi
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem phi_word_nil : phi (word 1 ([] : List (Generator 2))) = 1 := by
  simp [word]

theorem phi_word_cons (x : Generator 2) (w : List (Generator 2)) :
    phi (word 1 (x :: w)) = fM x * phi (word 1 w) := by
  simp [word, phi_gen]

theorem typeA_word (w : List (Crossing 2)) :
    ∃ c : ℂ, phi (word 1 (w.map Generator.crossing)) = c • PM ^ ((w.map crossingDegree).sum) := by
  induction w with
  | nil => exact ⟨1, by simp [phi_word_nil]⟩
  | cons x w ih =>
    obtain ⟨c, hc⟩ := ih
    cases x with
    | braid i b =>
      refine ⟨-c, ?_⟩
      rw [List.map_cons, phi_word_cons, hc]
      simp [fM, crossingDegree]
    | singular i =>
      refine ⟨c, ?_⟩
      rw [List.map_cons, phi_word_cons, hc]
      simp [fM, crossingDegree, pow_add]

theorem typeA_ker {a : Hecke 1 2} (ha : a ∈ typeA 1 2 2) : phi a = 0 := by
  have hle : typeA 1 2 2 ≤ LinearMap.ker phi.toLinearMap := by
    unfold typeA
    rw [Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := typeA_word w
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, hc, hw, pow_two, hPP,
      smul_zero]
  have := hle ha
  rwa [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at this

end OMA.S_arxiv_2101_03538

open OMA.S_arxiv_2101_03538 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  have h1 := h 1 2 2 (by norm_num) false
  have hmem : word 1 [Generator.crossing (Crossing.singular (⟨0, by norm_num⟩ : Fin (2 - 1))),
      Generator.loop false,
      Generator.crossing (Crossing.singular (⟨0, by norm_num⟩ : Fin (2 - 1)))] ∈
      component 1 2 2 :=
    Submodule.subset_span ⟨_, by simp [degree, crossingDegree], rfl⟩
  rw [← h1] at hmem
  have hker : Submodule.span ℂ (candidates 1 2 2 false) ≤ LinearMap.ker phi.toLinearMap := by
    rw [Submodule.span_le]
    rintro v ⟨ks, a, -, ha, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, typeA_ker ha,
      mul_zero]
  have h2 := hker hmem
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, phi_word_cons, phi_word_cons, phi_word_cons,
    phi_word_nil] at h2
  have h01 := congrFun (congrFun h2 0) 1
  simp [fM, PM, TM, Matrix.mul_apply, Fin.sum_univ_two] at h01
