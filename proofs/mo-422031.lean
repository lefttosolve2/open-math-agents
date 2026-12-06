import OMAStatements.S_mo_422031
import Mathlib

open OMA.S_mo_422031 in
theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro h
  obtain ⟨g, hgdef⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 0, 1] :=
    ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
  have hg : g ∈ ZGSk := by
    rw [h]
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have hall : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
    have ht1 : t = 1 := hall t
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht, ht1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag]
    rw [hs1]; simp
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ht0 : t ≠ 0 := by
    intro h0; apply ht; simp [h0]
  have ht1 : t ≠ 1 := by
    intro h0; apply ht; simp [h0]
  have h2 : (2 : K) = 0 := by
    have h2' : (2 : ZMod 2) = 0 := by decide
    have := congrArg (algebraMap (ZMod 2) K) h2'
    rw [map_ofNat, map_zero] at this
    exact this
  have key := congrFun (congrFun (hg (Units.mk0 t ht0)) 0) 1
  rw [hgdef] at key
  simp [diag, Matrix.mul_apply, Fin.sum_univ_two] at key
  have e1 : t * t = 1 := by
    have : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
    rw [key] at this
    exact this
  have e2 : (t - 1) ^ 2 = 0 := by
    linear_combination e1 + (1 - t) * h2
  have e3 : t - 1 = 0 := by simpa using e2
  exact ht1 (sub_eq_zero.mp e3)
