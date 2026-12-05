import OMAStatements.S_mo_422031
import Mathlib

namespace OMA.P_mo_422031

open OMA.S_mo_422031

theorem solution : type_of% @OMA.S_mo_422031.main := by
  intro heq
  let g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![(1 : ZMod 2), 1; 0, 1], by decide⟩
  have hg0_rhs : g0 ∈ {g | ∀ s ∈ Sk, g * s = s * g} := by
    intro s hs
    rcases hs with ⟨t, ht⟩
    have ht1 : t = 1 := by
      have hall : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
      exact hall t
    have hs1 : s = 1 := by
      ext i j
      rw [ht, ht1]
      fin_cases i <;> fin_cases j <;> decide
    rw [hs1, mul_one, one_mul]
  have hg0_lhs : g0 ∈ ZGSk := heq.symm ▸ hg0_rhs
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have hp : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hp; simp at hp), hp]
    decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  have hα_eq : α ^ 2 + α + 1 = 0 := by
    simpa [p, Polynomial.IsRoot] using hα
  have htwo : (2 : K) = 0 := by
    have h := map_natCast (algebraMap (ZMod 2) K) 2
    simpa [show (2 : ZMod 2) = 0 by decide] using h.symm
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα_eq
    simp at hα_eq
  let t : Kˣ := Units.mk0 α hα0
  have hcomm := hg0_lhs t
  have h01 := congrArg (fun M => M 0 1) hcomm
  have hlhs : ((g0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K) * diag t) 0 1 =
      ((t⁻¹ : Kˣ) : K) := by
    simp [g0, diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs : (diag t * (g0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).map (algebraMap (ZMod 2) K)) 0 1 =
      (t : K) := by
    simp [g0, diag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hlhs, hrhs] at h01
  have hsq : α ^ 2 = 1 := by
    have hmul := congrArg (fun x => (t : K) * x) h01
    simp only [Units.mul_inv] at hmul
    simpa [t, sq] using hmul.symm
  have h11 : (1 : K) + 1 = 0 := by simpa [one_add_one_eq_two] using htwo
  rw [hsq] at hα_eq
  have hα_zero : α = 0 := by
    have : 1 + α + 1 = (1 + 1) + α := by ring
    rw [this, h11, zero_add] at hα_eq
    exact hα_eq
  exact hα0 hα_zero

end OMA.P_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main :=
  OMA.P_mo_422031.solution
