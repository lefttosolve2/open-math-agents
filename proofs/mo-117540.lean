import OMAStatements.S_mo_117540
import Mathlib

/-!
The statement is false. The cube map is a homeomorphism of the real line, and composing the
function `x ^ 3` with its inverse gives the identity. The identity is smooth with derivative `1`
everywhere, so the property holds for it, and by invariance it holds for `x ^ 3`. But `x ^ 3` is
smooth and its derivative vanishes at `0`, so the property must fail for it.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hP1, hP2⟩
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) := by
    apply Continuous.surjective (by fun_prop)
    · exact Filter.tendsto_pow_atTop (by norm_num)
    · refine Filter.tendsto_atBot_mono' Filter.atBot ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
      have h1 : (0 : ℝ) ≤ -x - 1 := by linarith
      have h2 : (0 : ℝ) ≤ -x := by linarith
      show x ^ 3 ≤ x
      nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h2]
  let c : ℝ ≃o ℝ :=
    (Odd.strictMono_pow (by decide : Odd 3)).orderIsoOfSurjective (fun x : ℝ => x ^ 3) hsurj
  let f : C(ℝ, ℝ) := ⟨fun x => x ^ 3, by fun_prop⟩
  have h1 := hP1 f c.toHomeomorph.symm
  have key : (⟨c.toHomeomorph.symm, c.toHomeomorph.symm.continuous⟩ : C(ℝ, ℝ)).comp f =
      ContinuousMap.id ℝ := by
    ext x
    show c.symm (x ^ 3) = x
    exact c.symm_apply_eq.mpr rfl
  have h2 : P (ContinuousMap.id ℝ) := by
    refine (hP2 _ contDiff_id).mpr fun x => ?_
    have hd : deriv (⇑(ContinuousMap.id ℝ)) x = 1 := by
      rw [ContinuousMap.coe_id]
      exact deriv_id x
    rw [hd]
    exact one_ne_zero
  have h3 : P f := h1.mp (by rw [key]; exact h2)
  have h4 := (hP2 f (contDiff_id.pow 3)).mp h3 0
  apply h4
  show deriv (fun x : ℝ => x ^ 3) 0 = 0
  simp
