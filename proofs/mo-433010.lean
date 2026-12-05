import OMAStatements.S_mo_433010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hchars : chars = {φ : A → ZMod 2 | φ 0 = 0 ∧ (∀ a b, φ (a + b) = φ a + φ b) ∧
      (∀ a b, φ (a * b) = φ a * φ b)} := by
    ext φ
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨map_zero f, map_add f, map_mul f⟩
    · rintro ⟨h0, hadd, hmul⟩
      exact ⟨{ toFun := φ, map_mul' := hmul, map_zero' := h0, map_add' := hadd }, rfl⟩
  have hclosed : IsClosed chars := by
    rw [hchars]
    have hset : {φ : A → ZMod 2 | φ 0 = 0 ∧ (∀ a b, φ (a + b) = φ a + φ b) ∧
        (∀ a b, φ (a * b) = φ a * φ b)} =
        {φ : A → ZMod 2 | φ 0 = 0} ∩ ((⋂ a, ⋂ b, {φ : A → ZMod 2 | φ (a + b) = φ a + φ b}) ∩
          (⋂ a, ⋂ b, {φ : A → ZMod 2 | φ (a * b) = φ a * φ b})) := by
      ext φ
      simp
    rw [hset]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hpair : Continuous (fun φ : A → ZMod 2 => (φ a, φ b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      have hop : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) :=
        continuous_of_discreteTopology
      have hsum : Continuous (fun φ : A → ZMod 2 => φ a + φ b) := hop.comp hpair
      exact isClosed_eq (continuous_apply (a + b)) hsum
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hpair : Continuous (fun φ : A → ZMod 2 => (φ a, φ b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      have hop : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 * p.2) :=
        continuous_of_discreteTopology
      have hprod : Continuous (fun φ : A → ZMod 2 => φ a * φ b) := hop.comp hpair
      exact isClosed_eq (continuous_apply (a * b)) hprod
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro f g h
  have key : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  apply DFunLike.ext
  intro a
  apply key
  have h2 := Set.ext_iff.mp h a
  simpa using h2
