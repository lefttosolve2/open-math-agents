import OMAStatements.S_mo_93591
import Mathlib

/-!
# A local obstruction even for an order-preserving transpose involution

The matrices are in the Gaussian basis e₁,(e₁+e₂)/(1+z). In the
original basis use diag(z,-z) and the map (x,y) ↦ (p y,x).
On p-torsion choose v with jv ≠ 0. The four vectors v, iv, jv, ijv
span by anisotropy of the norm on the quadratic field. Adjointness
forces jv into the radical of the alternating pairing.
-/

namespace OMA.P93591
open OMA.S_mo_93591 Matrix

theorem orders (R : Type) [CommRing R] (m z : R) (hz : z^2 = -1) :
    I z * I z = -1 ∧ J m z * J m z = (4*m+3) • (1 : Mat R) ∧
    J m z * I z = -(I z * J m z) ∧
    (1 + I z) * (1 + J m z) = W m z + W m z ∧
    (I (-z))ᵀ * H m z = -(H m z * I z) ∧
    (J m (-z))ᵀ * H m z = H m z * J m z ∧
    (H m z).det = 2*(4*m+3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (ext i j; fin_cases i <;> fin_cases j)
  all_goals simp [I,OMA.S_mo_93591.J,H,W,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.one_apply]
  all_goals grind
end OMA.P93591

namespace OMA.P93591

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

lemma pair (i : Module.End K V) (hi : ∀ x, i (i x) = -x)
    (h : ¬ IsSquare (-1 : K)) (w : V) (hw : w ≠ 0)
    (a b : K) (hab : a • w + b • i w = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp [hw] at hab
    exact ⟨hab, rfl⟩
  have hb' : b • i w = -(a • w) := eq_neg_of_add_eq_zero_right hab
  let c := b⁻¹ * (-a)
  have hc : i w = c • w := by
    unfold c
    rw [mul_smul, neg_smul, ← hb', inv_smul_smul₀ hb]
  have he : (-1 : K) • w = (c * c) • w := by
    rw [neg_one_smul, ← hi w, mul_smul]
    nth_rw 1 [hc]
    rw [map_smul, hc]
  exact (h ⟨c, smul_left_injective K hw he⟩).elim

lemma spans [Finite K] (h : ¬ IsSquare (-1 : K))
    (i j : Module.End K (Fin 4 → K)) (hi : ∀ x, i (i x) = -x)
    (hj : ∀ x, j (j x) = 0) (hij : ∀ x, j (i x) = -i (j x))
    (v : Fin 4 → K) (hv : j v ≠ 0) :
    Function.Surjective (fun a : Fin 4 → K =>
      a 0 • v + a 1 • i v + a 2 • j v + a 3 • i (j v)) := by
  apply Finite.surjective_of_injective
  intro a b he
  dsimp at he
  have he' : (a 0-b 0) • v + (a 1-b 1) • i v +
      (a 2-b 2) • j v + (a 3-b 3) • i (j v) = 0 := by
    simp only [sub_smul]
    rw [← sub_self (b 0 • v + b 1 • i v + b 2 • j v + b 3 • i (j v))]
    nth_rw 1 [← he]
    abel
  have hz := congrArg j he'
  simp only [map_add, map_smul, hij, hj, map_zero, smul_zero, add_zero,
    neg_zero, smul_neg, ← neg_smul] at hz
  obtain ⟨h₀,h₁⟩ := pair i hi h _ hv _ _ hz
  rw [neg_eq_zero] at h₁
  rw [h₀,h₁,zero_smul,zero_smul,zero_add,zero_add] at he'
  obtain ⟨h₂,h₃⟩ := pair i hi h _ hv _ _ he'
  funext r
  fin_cases r
  · exact sub_eq_zero.mp h₀
  · exact sub_eq_zero.mp h₁
  · exact sub_eq_zero.mp h₂
  · exact sub_eq_zero.mp h₃

end OMA.P93591

open OMA.P93591

theorem OMA.solution : type_of% @OMA.S_mo_93591.main := by
  refine ⟨orders, ?_⟩
  intro p hp hp4 i j hj0 hi hj hij hform
  obtain ⟨B, ha, hn, hiB, hjB⟩ := hform
  have ns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp4
  have two : (2 : ZMod p) ≠ 0 := by
    intro he
    apply ns
    refine ⟨1, ?_⟩
    rw [one_mul, neg_eq_iff_add_eq_zero]
    simpa only [one_add_one_eq_two] using he
  have ortho (x y : OMA.S_mo_93591.Torsion p) (h : B x y = B y x) :
      B x y = 0 := by
    have he : 2 * B x y = 0 := by
      rw [two_mul, add_eq_zero_iff_neg_eq, ha.neg_eq]
      exact h.symm
    exact (mul_eq_zero.mp he).resolve_left two
  obtain ⟨v, hv⟩ : ∃ v, j v ≠ 0 := by
    by_contra! he
    exact hj0 (LinearMap.ext he)
  have h₀ : B (j v) v = 0 := ortho _ _ (hjB v v)
  have h₁ : B (j v) (i v) = 0 := by
    apply ortho
    rw [hjB, hij, map_neg, hiB]
  have h₂ := ha.self_eq_zero (j v)
  have h₃ : B (j v) (i (j v)) = 0 := by
    rw [hjB, hij, hj, map_zero, neg_zero, map_zero]
  apply hv
  apply hn.1
  intro y
  obtain ⟨a, rfl⟩ := spans ns i j hi hj hij v hv y
  simp [h₀, h₁, h₂, h₃]
