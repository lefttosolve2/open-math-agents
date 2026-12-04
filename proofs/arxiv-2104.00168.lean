import OMAStatements.S_arxiv_2104_00168
import Mathlib

open OMA.S_arxiv_2104_00168

theorem OMA.memc (A X : Mat₂) : X ∈ centralizer A ↔ A * X = X * A := by
  simp [centralizer, sub_eq_zero]

theorem OMA.fin2 (v : Fin 2 → Mat₂) (h : LinearIndependent ℂ v) (S : Submodule ℂ Mat₂)
    (hS : S = Submodule.span ℂ (Set.range v)) : Module.finrank ℂ S = 2 := by
  subst hS
  rw [finrank_span_eq_card h]; simp

theorem OMA.diag (a b : ℂ) (hab : a ≠ b) :
    Module.finrank ℂ (centralizer !![a, 0; 0, b]) = 2 := by
  apply OMA.fin2 ![!![1,0;0,0], !![0,0;0,1]]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 1
    simp at h1 h2
    exact ⟨h1, h2⟩
  · ext X
    rw [OMA.memc, Submodule.mem_span_range_iff_exists_fun ℂ]
    have hs : a - b ≠ 0 := sub_ne_zero.mpr hab
    constructor
    · intro h
      refine ⟨![X 0 0, X 1 1], ?_⟩
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
      · have e : (a - b) * X 0 1 = 0 := by linear_combination h01
        exact ((mul_eq_zero.mp e).resolve_left hs).symm
      · have e : (a - b) * X 1 0 = 0 := by linear_combination -h10
        exact ((mul_eq_zero.mp e).resolve_left hs).symm
    · rintro ⟨c, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> ring

theorem OMA.jord (a : ℂ) :
    Module.finrank ℂ (centralizer !![a, 1; 0, a]) = 2 := by
  apply OMA.fin2 ![!![1,0;0,1], !![0,1;0,0]]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp at h1 h2
    exact ⟨h1, h2⟩
  · ext X
    rw [OMA.memc, Submodule.mem_span_range_iff_exists_fun ℂ]
    constructor
    · intro h
      refine ⟨![X 0 0, X 0 1], ?_⟩
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      have h11 := congrFun (congrFun h 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
      · linear_combination -h00
      · linear_combination -h01
    · rintro ⟨c, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> ring

theorem OMA.scal (a : ℂ) : Module.finrank ℂ (centralizer (a • (1 : Mat₂))) = 4 := by
  have : centralizer (a • (1 : Mat₂)) = ⊤ := by
    ext X; simp [OMA.memc, smul_mul_assoc, mul_smul_comm]
  rw [this, finrank_top, Module.finrank_matrix]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b _ _ hab
  exact ⟨OMA.diag a b hab, OMA.scal a, OMA.jord a⟩
