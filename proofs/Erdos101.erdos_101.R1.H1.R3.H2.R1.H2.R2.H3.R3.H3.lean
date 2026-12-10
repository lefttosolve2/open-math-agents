import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable extra geometry, combinatorics, and algebra lemmas for Wave-6B Erdos101 reductions
-/

namespace Scratch101W6B

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

theorem b_pderiv0_deg :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 0 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 0 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 0 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 0 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 0 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

theorem b_w10_line_card_eq :
    ∀ T : Finset (ℝ² × ℝ² × ℝ²),
      (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      (T.image (fun e => line[ℝ, e.1, e.2.1])).card = T.card :=
  fun _ hinj => Finset.card_image_of_injOn hinj

end Scratch101W6B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R3.H3 := Scratch101W6B.b_pderiv0_deg
