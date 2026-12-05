import OMAStatements.S_mo_381048
import Mathlib

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hsur hpair
  have hincl : Function.Injective (inclusionInDoubleDual ℝ Y) :=
    (inclusionInDoubleDualLi ℝ (E := Y)).injective
  have hinj : Function.Injective S := by
    intro y z h
    apply hincl
    ext f
    obtain ⟨x, rfl⟩ := T.surjective f
    change (T x) y = (T x) z
    rw [hpair, hpair, h]
  have hsurj : Function.Surjective S := by
    intro φ
    let ψ : StrongDual ℝ (StrongDual ℝ Y) := φ.comp T.symm.toContinuousLinearMap
    obtain ⟨y, hy⟩ := hsur ψ
    refine ⟨y, ?_⟩
    ext x
    have he := congrArg (fun z => z (T x)) hy
    simpa [ψ, hpair] using he
  have hk : S.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hinj
  have hr : S.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact hsurj
  let U : Y ≃L[ℝ] StrongDual ℝ X := ContinuousLinearEquiv.ofBijective S hk hr
  refine ⟨U, ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  rfl
