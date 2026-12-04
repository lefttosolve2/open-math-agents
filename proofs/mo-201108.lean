import OMAStatements.S_mo_201108
import Mathlib

namespace OMA.X_mo_201108

open Complex
open scoped ComplexOrder

noncomputable def latticeBasis (i : Fin (2 * 1)) : Fin 1 → ℂ := fun _ => basisOneI i

lemma lattice_independent : LinearIndependent ℝ latticeBasis := by
  let e := LinearEquiv.funUnique (Fin 1) ℝ ℂ
  exact basisOneI.linearIndependent.map' e.symm.toLinearMap e.symm.ker

lemma integral_coordinates (z : Fin 1 → ℂ)
    (hz : z ∈ Submodule.span ℤ (Set.range latticeBasis)) :
    (∃ x : ℤ, (z 0).re = x) ∧ (∃ y : ℤ, (z 0).im = y) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    · exact ⟨⟨1, by simp [latticeBasis]⟩, ⟨0, by simp [latticeBasis]⟩⟩
    · exact ⟨⟨0, by simp [latticeBasis]⟩, ⟨1, by simp [latticeBasis]⟩⟩
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add z w _ _ hz hw =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hz
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := hw
    exact ⟨⟨x + x', by simp [hx, hx']⟩, ⟨y + y', by simp [hy, hy']⟩⟩
  | smul m z _ hz =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hz
    exact ⟨⟨m * x, by simp [hx, zsmul_eq_mul]⟩, ⟨m * y, by simp [hy, zsmul_eq_mul]⟩⟩

lemma polarized : ∃ M : Matrix (Fin 1) (Fin 1) ℂ, M.PosDef ∧
    ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeBasis), ∀ ℓ' ∈ Submodule.span ℤ (Set.range latticeBasis),
      ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m := by
  refine ⟨1, Matrix.PosDef.one, ?_⟩
  intro z hz w hw
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := integral_coordinates z hz
  obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := integral_coordinates w hw
  refine ⟨x * y' - y * x', ?_⟩
  simp [dotProduct, Fin.sum_univ_one, Complex.mul_im, hx, hy, hx', hy', sub_eq_add_neg] <;> ring

noncomputable def squareCurve (z : ℂ) : Fin 1 → ℂ := fun _ => z ^ 2

lemma square_surjective : Function.Surjective squareCurve := by
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) (n := 2) (by decide)
  refine ⟨z, funext fun i => ?_⟩
  simpa only [squareCurve, Subsingleton.elim i (0 : Fin 1)] using hz

end OMA.X_mo_201108

open OMA.X_mo_201108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  have hd : Differentiable ℂ squareCurve := by unfold squareCurve; fun_prop
  have hs (ℓ : Fin 1 → ℂ) (hℓ : ℓ ∈ Submodule.span ℤ (Set.range latticeBasis)) :
      (fun x => x + ℓ) '' Set.range squareCurve = Set.range squareCurve := by
    rw [square_surjective.range_eq, Set.image_univ]
    exact (show Function.Surjective fun x : Fin 1 → ℂ => x + ℓ from
      fun x => ⟨x - ℓ, sub_add_cancel x ℓ⟩).range_eq
  obtain ⟨a, b, he⟩ := h 1 le_rfl squareCurve hd latticeBasis lattice_independent polarized hs
  have eq (z : ℂ) : z ^ 2 = z * a 0 + b 0 := congrFun (he z) 0
  have hb : b 0 = 0 := by simpa using (eq 0).symm
  have ha : a 0 = 1 := by simpa [hb] using (eq 1).symm
  have h₂ := eq 2
  norm_num [ha, hb] at h₂
