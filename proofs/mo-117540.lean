import OMAStatements.S_mo_117540
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, hinv, hchar⟩
  let cube : C(ℝ, ℝ) := ⟨fun x => x^3, by fun_prop⟩
  have hs : Function.Surjective cube := by
    intro y
    let b := |y| + 1
    have hb : |y| ≤ b^3 := by
      dsimp [b]
      nlinarith [abs_nonneg y, sq_nonneg |y|, pow_nonneg (abs_nonneg y) 3]
    apply intermediate_value_univ (-b) b cube.continuous
    change (-b)^3 ≤ y ∧ y ≤ b^3
    constructor
    · nlinarith [neg_abs_le y]
    · nlinarith [le_abs_self y, hb]
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective cube ((by decide : Odd 3).strictMono_pow) hs).toHomeomorph
  let i := ContinuousMap.id ℝ
  have hi : P i := (hchar i contDiff_id).2 (by intro x; change deriv id x ≠ 0; simp)
  have hc : P cube := (hinv i e).2 hi
  have hsm : ContDiff ℝ ⊤ cube := (contDiff_id : ContDiff ℝ ⊤ (id : ℝ → ℝ)).pow 3
  have hn := (hchar cube hsm).1 hc 0
  apply hn
  change deriv (fun x : ℝ => x^3) 0 = 0
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).deriv
