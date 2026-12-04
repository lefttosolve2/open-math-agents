import OMAStatements.S_mo_230176
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to MathOverflow 230176

A binary operation `U : ℝ → ℝ → ℝ` is conjugate to ordinary addition via a bijection `f : ℝ ≃ ℝ`
if and only if `U` is the addition of a `ℚ`-vector space structure on `ℝ`:
- Forward (`→`): transport the standard `AddCommGroup ℝ` and `Module ℚ ℝ` structures along `f`.
- Backward (`←`): any `ℚ`-vector space on a carrier of cardinality `𝔠` has `Module.rank ℚ α = 𝔠`
  (since `#ℚ = ℵ₀ < 𝔠`), hence equals `Module.rank ℚ ℝ` and is therefore `ℚ`-linearly isomorphic
  to `(ℝ, +)` via `nonempty_linearEquiv_of_rank_eq`.
-/

namespace OMA.S_mo_230176

open scoped Cardinal

private structure Wrap (α : Type) where
  val : α

private def wrapEquiv (α : Type) : Wrap α ≃ α where
  toFun := Wrap.val
  invFun := Wrap.mk
  left_inv _ := rfl
  right_inv _ := rfl

private lemma exists_linearEquiv_real (α : Type) [AddCommGroup α] [Module ℚ α]
    (e : α ≃ ℝ) : Nonempty (ℝ ≃ₗ[ℚ] α) := by
  have hcard : #α = 𝔠 := by
    rw [Cardinal.mk_congr e, Cardinal.mk_real]
  have hlt_real : Cardinal.lift.{0} #ℚ < Cardinal.lift.{0} #ℝ := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable, Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  have hlt_α : Cardinal.lift.{0} #ℚ < Cardinal.lift.{0} #α := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable, hcard]
    exact Cardinal.aleph0_lt_continuum
  have hr_real : Module.rank ℚ ℝ = #ℝ := Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ hlt_real
  have hr_α : Module.rank ℚ α = #α := Module.Free.rank_eq_mk_of_infinite_lt ℚ α hlt_α
  refine nonempty_linearEquiv_of_rank_eq ?_
  rw [hr_real, hr_α, Cardinal.mk_real, hcard]

private theorem main_proved :
    ∀ U : ℝ → ℝ → ℝ,
      (∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y)) ↔
      (∃ G : AddCommGroup ℝ,
        (∀ x y, G.add x y = U x y) ∧
        Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid)) := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    let G : AddCommGroup ℝ := f.symm.addCommGroup
    have hG : ∀ x y : ℝ, G.add x y = U x y := by
      intro x y
      change f (f.symm x + f.symm y) = U x y
      rw [hf, f.apply_symm_apply, f.apply_symm_apply]
    let M : @Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid :=
      @Equiv.module ℚ ℝ ℝ (inferInstance : Semiring ℚ) f.symm inferInstance inferInstance
    exact ⟨G, hG, ⟨M⟩⟩
  · rintro ⟨G, hG, ⟨M⟩⟩
    let Gw : AddCommGroup (Wrap ℝ) :=
      @Equiv.addCommGroup (Wrap ℝ) ℝ (wrapEquiv ℝ) G
    let Mw : @Module ℚ (Wrap ℝ) (inferInstance : Semiring ℚ) Gw.toAddCommMonoid :=
      @Equiv.module ℚ (Wrap ℝ) ℝ (inferInstance : Semiring ℚ) (wrapEquiv ℝ) G.toAddCommMonoid M
    obtain ⟨L⟩ := @exists_linearEquiv_real (Wrap ℝ) Gw Mw (wrapEquiv ℝ)
    refine ⟨L.toEquiv.trans (wrapEquiv ℝ), fun x y => ?_⟩
    have hmap : (L (x + y)).val = G.add (L x).val (L y).val :=
      congrArg Wrap.val (L.map_add x y)
    exact hmap.trans (hG (L x).val (L y).val)

end OMA.S_mo_230176

/-- Direct proof of MathOverflow 230176 via transport and equal `ℚ`-dimension `𝔠`. -/
theorem OMA.solution : type_of% @OMA.S_mo_230176.main :=
  OMA.S_mo_230176.main_proved
