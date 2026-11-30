import OMAStatements.S_mo_458671
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_458671.main := by
  intro X _ _; classical
  let B : Matrix X X ℝ := fun a b => -(dist a b ^ 2) / 2
  let Q : QuadraticForm ℝ (X → ℝ) := LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℝ B)
  have hQab (a b : X) : Q (Pi.single a 1 - Pi.single b 1) = dist a b ^ 2 := by
    have hQ (v : X → ℝ) : Q v = v ⬝ᵥ B *ᵥ v := by
      simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
    have e1 (c d : X) : Pi.single c (1 : ℝ) ⬝ᵥ B *ᵥ Pi.single d 1 = B c d := by
      rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
    rw [hQ, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e1, e1, e1]
    simp only [B, dist_self, dist_comm b a]; ring
  obtain ⟨w0, hw0, ⟨f⟩⟩ := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q
  let e : Fin (Fintype.card X) ≃ Fin (Module.finrank ℝ (X → ℝ)) := finCongr (Module.finrank_pi ℝ).symm
  let w (l : Fin (Fintype.card X)) : ℝ := w0 (e l)
  let s (l : Fin (Fintype.card X)) : ℝ := if w l = 0 then 1 else w l
  let y (a : X) (l : Fin (Fintype.card X)) : ℝ := if w l = 0 then 0 else f (Pi.single a 1) (e l)
  have hkey (a b : X) : ∑ l, s l * (y a l - y b l) ^ 2 = dist a b ^ 2 := by
    have hf := f.map_app (Pi.single a 1 - Pi.single b 1)
    rw [QuadraticMap.weightedSumSquares_apply, hQab, ← e.sum_comp] at hf
    rw [← hf]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : w l = 0
    · simp [s, y, w, h]
    · simp only [s, y, h, ↓reduceIte, map_sub, Pi.sub_apply, smul_eq_mul]; dsimp [w]; ring
  refine ⟨s, fun l => by rcases hw0 (e l) with h | h | h <;> simp [s, w, h], y, fun a b hab => ?_, hkey⟩
  have h0 : dist a b ^ 2 = 0 := by rw [← hkey a b, hab]; simp
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp h0)
