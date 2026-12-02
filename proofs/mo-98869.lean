import OMAStatements.S_mo_98869
import Mathlib

open Finset OMA.S_mo_98869

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  let C : ℝ := Fintype.card G
  have hC : 0 < C := by
    change 0 < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hL (g : G) (f : G → ℝ) : ∑ x, f (g * x) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.mulLeft g) f
  have hR (g : G) (f : G → ℝ) : ∑ x, f (x * g) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.mulRight g) f
  let u (_ : G) : ℝ := 1 / C
  have hu : ∑ x, u x = 1 := by
    simp [u, sum_const, nsmul_eq_mul, C, hC.ne']
  refine ⟨?_, ?_, ?_⟩
  · let m : (G → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => (∑ x, f x) / C
        map_add' := fun f g => by simp [Pi.add_apply, sum_add_distrib, add_div]
        map_smul' := fun a f => by simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc] }
    refine ⟨m, fun _ => rfl, ?_, ?_, ?_⟩
    · change (∑ _x : G, (1 : ℝ)) / C = 1
      simpa [C, sum_const, nsmul_eq_mul] using div_self hC.ne'
    · intro f hf
      exact div_nonneg (sum_nonneg fun x _ => hf x) hC.le
    · intro g f
      change (∑ x, f (g * x)) / C = (∑ x, f x) / C
      rw [hL]
  · intro m hnorm hmul f
    have hfun : (∑ g : G, (fun x : G => f (g * x))) = (∑ x, f x) • (fun _ => (1 : ℝ)) := by
      funext x
      simp [Finset.sum_apply, Pi.smul_apply, hR]
    have he := congrArg m hfun
    simp only [map_sum, hmul, map_smul, hnorm, smul_eq_mul, mul_one, sum_const, card_univ,
      nsmul_eq_mul] at he
    exact (eq_div_iff hC.ne').mpr (by simpa [C, mul_comm] using he)
  · intro W μ ν _ hμ _ hν
    let ψ (g : G) : ℝ := if g ∈ W then 1 else 0
    have hleft (s : G → ℝ) (hs : ∑ x, s x = 1) : payoff W s u = (1 / C) * ∑ x, ψ x := by
      change (∑ x, ∑ y, s x * (1 / C) * ψ (x * y)) = _
      simp_rw [mul_assoc, ← mul_sum, hL]
      rw [← sum_mul, hs, one_mul]
    have hright (s : G → ℝ) (hs : ∑ x, s x = 1) : payoff W u s = (1 / C) * ∑ x, ψ x := by
      change (∑ x, ∑ y, (1 / C) * s y * ψ (x * y)) = _
      rw [sum_comm]
      simp_rw [← mul_sum, hR]
      simp_rw [mul_comm (1 / C) (s _), mul_assoc]
      rw [← sum_mul, hs, one_mul]
    change payoff W μ u ≤ payoff W u u ∧ payoff W u u ≤ payoff W u ν
    rw [hleft μ hμ, hleft u hu, hright ν hν]
    exact ⟨le_rfl, le_rfl⟩
