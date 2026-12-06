import OMAStatements.S_mo_315185
import Mathlib

/-!
Proof of MathOverflow 315185 as stated. The countable group `ℚ`, written multiplicatively, is
not residually finite: it is divisible, so every finite-index normal subgroup `H` contains
`1 = n • (1/n)` with `n = [ℚ : H]`. It embeds injectively with dense image into the compact
metrisable circle group via `q ↦ exp (i q)`. Injectivity uses the irrationality of `π`; density
follows because `ℚ` is dense in `ℝ` and `Circle.exp` is a continuous surjection.
-/

open OMA.S_mo_315185

namespace OMA.P315185

/-- `q ↦ exp (i q)` as a homomorphism from `Multiplicative ℚ` to the circle. -/
noncomputable def ι : Multiplicative ℚ →* Circle where
  toFun q := Circle.exp ((Multiplicative.toAdd q : ℚ) : ℝ)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Rat.cast_add]
    exact Circle.exp_add _ _

lemma ι_injective : Function.Injective ι := by
  intro a b h
  have h' : Circle.exp ((Multiplicative.toAdd a : ℚ) : ℝ) =
      Circle.exp ((Multiplicative.toAdd b : ℚ) : ℝ) := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h'
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero, Rat.cast_inj] at hm
    exact hm
  · exfalso
    apply irrational_pi
    refine ⟨(Multiplicative.toAdd a - Multiplicative.toAdd b) / (2 * m), ?_⟩
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    push_cast
    field_simp
    linarith

lemma ι_dense : DenseRange ι := by
  have h : DenseRange (fun q : ℚ => Circle.exp (q : ℝ)) :=
    DenseRange.comp Circle.exp_surjective.denseRange Rat.denseRange_cast
      Circle.exp.continuous
  intro z
  obtain hz := h z
  refine closure_mono ?_ hz
  rintro _ ⟨q, rfl⟩
  exact ⟨Multiplicative.ofAdd q, rfl⟩

lemma not_rf : ¬ Group.ResiduallyFinite (Multiplicative ℚ) := by
  intro hrf
  have hbot := hrf.iInf_eq_bot
  have hmem : Multiplicative.ofAdd (1 : ℚ) ∈
      ⨅ H : FiniteIndexNormalSubgroup (Multiplicative ℚ), H.toSubgroup := by
    rw [Subgroup.mem_iInf]
    intro H
    haveI := H.isNormal'
    haveI := H.isFiniteIndex'
    have hn : H.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have := H.toSubgroup.pow_index_mem (Multiplicative.ofAdd (1 / (H.toSubgroup.index : ℚ)))
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel (by exact_mod_cast hn)] at this
    exact this
  rw [hbot, Subgroup.mem_bot] at hmem
  exact one_ne_zero (congrArg Multiplicative.toAdd hmem)

end OMA.P315185

open OMA.P315185 in
theorem OMA.solution : type_of% @OMA.S_mo_315185.main := by
  refine ⟨Multiplicative ℚ, inferInstance, ?_, not_rf, Circle, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ι, ι_injective, ι_dense⟩
  exact (inferInstance : Countable ℚ)
