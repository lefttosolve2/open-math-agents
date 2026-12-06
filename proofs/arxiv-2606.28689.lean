import OMAStatements.S_arxiv_2606_28689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n hn T hsym hnull
  set e : Fin (n+1) → (Fin (n+1) → ℝ) := fun a => Pi.single a 1 with he
  have hm1 : ∀ (i : Fin n) (s : ℝ), OMA.S_arxiv_2606_28689.mink n (e 0 + s • e i.succ) (e 0 + s • e i.succ) = -1 + s^2 := by
    intro i s
    simp [he, OMA.S_arxiv_2606_28689.mink, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
    ring
  have hm2 : ∀ (i j : Fin n), i ≠ j → OMA.S_arxiv_2606_28689.mink n ((5:ℝ) • e 0 + (3:ℝ) • e i.succ + (4:ℝ) • e j.succ)
      ((5:ℝ) • e 0 + (3:ℝ) • e i.succ + (4:ℝ) • e j.succ) = 0 := by
    intro i j hij
    simp [he, OMA.S_arxiv_2606_28689.mink, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', hij, Ne.symm hij]
    norm_num
  have hA : ∀ i : Fin n, T (e 0) (e i.succ) = 0 ∧ T (e i.succ) (e i.succ) = - T (e 0) (e 0) := by
    intro i
    have h1 := hnull (e 0 + (1:ℝ) • e i.succ) (by simp [he, Pi.single_apply, Fin.succ_ne_zero]) (by rw [hm1]; norm_num)
    have h2 := hnull (e 0 + (-1:ℝ) • e i.succ) (by simp [he, Pi.single_apply, Fin.succ_ne_zero]) (by rw [hm1]; norm_num)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2
    have hs := hsym (e 0) (e i.succ)
    constructor <;> linarith
  have hB : ∀ i j : Fin n, i ≠ j → T (e i.succ) (e j.succ) = 0 := by
    intro i j hij
    have h3 := hnull ((5:ℝ) • e 0 + (3:ℝ) • e i.succ + (4:ℝ) • e j.succ)
      (by simp [he, Pi.single_apply, Fin.succ_ne_zero]) (hm2 i j hij)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    have hs1 := hsym (e 0) (e i.succ)
    have hs2 := hsym (e 0) (e j.succ)
    have hs3 := hsym (e i.succ) (e j.succ)
    have ai := hA i
    have aj := hA j
    linarith [ai.1, ai.2, aj.1, aj.2]
  set M : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ (Matrix.diagonal (fun i : Fin (n+1) => if i = 0 then (-1:ℝ) else 1)) with hM
  have hmM : ∀ x y, OMA.S_arxiv_2606_28689.mink n x y = M x y := by
    intro x y
    simp [hM, OMA.S_arxiv_2606_28689.mink, Matrix.toLinearMap₂'_apply', Fin.sum_univ_succ, Matrix.diagonal, dotProduct, Matrix.mulVec, Fin.succ_ne_zero]
  refine ⟨- T (e 0) (e 0), ?_⟩
  have hTM : T = (- T (e 0) (e 0)) • M := by
    refine LinearMap.ext_basis (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) ?_
    intro a b
    simp only [Pi.basisFun_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← hmM]
    change T (e a) (e b) = _ * OMA.S_arxiv_2606_28689.mink n (e a) (e b)
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp [he, OMA.S_arxiv_2606_28689.mink, Fin.succ_ne_zero]
      | succ j =>
        rw [(hA j).1]
        simp [he, OMA.S_arxiv_2606_28689.mink, Fin.succ_ne_zero, Pi.single_apply]
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        rw [hsym, (hA i).1]
        simp [he, OMA.S_arxiv_2606_28689.mink, Fin.succ_ne_zero, Pi.single_apply]
      | succ j =>
        by_cases hij : i = j
        · subst hij
          rw [(hA i).2]
          simp [he, OMA.S_arxiv_2606_28689.mink, Fin.succ_ne_zero, Pi.single_apply]
        · rw [hB i j hij]
          simp [he, OMA.S_arxiv_2606_28689.mink, Fin.succ_ne_zero, Pi.single_apply, Fin.succ_inj, hij, Ne.symm hij]
  intro x y
  rw [hmM]
  conv_lhs => rw [hTM]
  rfl
