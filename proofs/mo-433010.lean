import OMAStatements.S_mo_433010
open OMA.S_mo_433010
namespace OMAAux_S_mo_433010

theorem main_aux :
    ∀ {A : Type*} [NonUnitalCommRing A],
      let chars : Set (A → ZMod 2) := Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))
      IsClosed chars ∧ IsCompact chars ∧
        Function.Injective (fun f : A →ₙ+* ZMod 2 => {a : A | f a = 0})  := by
  intro A _ chars
  have e : chars = {φ : A → ZMod 2 | φ 0 = 0 ∧ (∀ a b, φ (a + b) = φ a + φ b) ∧ ∀ a b, φ (a * b) = φ a * φ b} := by
    ext φ
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨map_zero f, map_add f, map_mul f⟩
    · rintro ⟨h0, ha, hm⟩
      exact ⟨{ toFun := φ, map_zero' := h0, map_add' := ha, map_mul' := hm }, rfl⟩
  have hc : IsClosed chars := by
    rw [e]
    have z : IsClosed {φ : A → ZMod 2 | φ 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have ad : IsClosed {φ : A → ZMod 2 | ∀ a b, φ (a + b) = φ a + φ b} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have pair : Continuous fun φ : A → ZMod 2 => (φ a, φ b) := (continuous_apply a).prodMk (continuous_apply b)
      have op2 : Continuous fun q : ZMod 2 × ZMod 2 => q.1 + q.2 := continuous_of_discreteTopology
      have h2 : Continuous fun φ : A → ZMod 2 => φ a + φ b := op2.comp pair
      exact isClosed_eq (continuous_apply (a + b)) h2
    have mu : IsClosed {φ : A → ZMod 2 | ∀ a b, φ (a * b) = φ a * φ b} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have pair : Continuous fun φ : A → ZMod 2 => (φ a, φ b) := (continuous_apply a).prodMk (continuous_apply b)
      have op2 : Continuous fun q : ZMod 2 × ZMod 2 => q.1 * q.2 := continuous_of_discreteTopology
      have h2 : Continuous fun φ : A → ZMod 2 => φ a * φ b := op2.comp pair
      exact isClosed_eq (continuous_apply (a * b)) h2
    exact z.inter (ad.inter mu)
  refine ⟨hc, hc.isCompact, ?_⟩
  intro f g h
  have two : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  apply DFunLike.ext
  intro a
  exact two _ _ (Set.ext_iff.mp h a)
end OMAAux_S_mo_433010

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by exact @OMAAux_S_mo_433010.main_aux
