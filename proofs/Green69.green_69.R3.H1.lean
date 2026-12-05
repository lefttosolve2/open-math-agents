import OMAReductions.R_Green69_green_69_R3
import Mathlib

/-!
Any at most nine points of the plane lie on a cubic curve. The ten monomials of degree at
most three, evaluated at the points of S, are ten vectors in a space of dimension at most
nine, so they satisfy a nontrivial linear relation; its coefficients give a nonzero cubic
polynomial vanishing on S.
-/

namespace OMA.P_Green69_green_69_R3_H1

open MvPolynomial

def EA : Fin 10 → ℕ := ![0, 1, 0, 2, 1, 0, 3, 2, 1, 0]
def EB : Fin 10 → ℕ := ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3]

noncomputable def ex (i : Fin 10) : Fin 2 →₀ ℕ := Finsupp.single 0 (EA i) + Finsupp.single 1 (EB i)

lemma ex_inj : Function.Injective ex := by
  intro i j h
  have h0 : EA i = EA j := by simpa [ex] using congrArg (fun m => m 0) h
  have h1 : EB i = EB j := by simpa [ex] using congrArg (fun m => m 1) h
  clear h
  revert i j
  decide

lemma mono_eq (c : ℝ) (i : Fin 10) :
    C c * (X 0 ^ EA i * X 1 ^ EB i) = (monomial (ex i) c : MvPolynomial (Fin 2) ℝ) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial]
  simp [ex]

theorem nine (S : Finset (ℝ × ℝ)) (hS : S.card ≤ 9) : Green69.OnCubic S := by
  let t : Fin 10 → (S → ℝ) := fun i a => a.1.1 ^ EA i * a.1.2 ^ EB i
  have hlt : Module.finrank ℝ (S → ℝ) < Fintype.card (Fin 10) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    simp only [Fintype.card_fin]
    omega
  have hni : ¬ LinearIndependent ℝ t := fun h => absurd h.fintype_card_le_finrank (not_le.mpr hlt)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hni
  let F : MvPolynomial (Fin 2) ℝ := ∑ i, monomial (ex i) (g i)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    apply hi₀
    have := congrArg (coeff (ex i₀)) hF
    simp only [F, coeff_sum, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single i₀] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (ex_inj h)
    · simp
  · refine (totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_
    have : (ex i).sum (fun _ => id) = EA i + EB i := by
      simp only [ex]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    rw [this]
    clear this
    revert i; decide
  · intro a ha
    have h := congrFun hg ⟨a, ha⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [F, map_sum, ← mono_eq, map_mul, eval_C, map_pow, eval_X]
    simpa [mul_assoc] using h

end OMA.P_Green69_green_69_R3_H1

theorem OMA.solution : OMA.R_Green69_green_69_R3.H1 :=
  fun S hS => OMA.P_Green69_green_69_R3_H1.nine S hS
