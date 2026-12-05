import OMAStatements.S_mo_430232
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  classical
  intro α G _ _ letter hsurj
  let L : Language α := {w | OMA.S_mo_430232.evalWord letter w = 1}
  have hq : ∀ x : List α, L.leftQuotient x =
      L.leftQuotient (Classical.choose (hsurj (OMA.S_mo_430232.evalWord letter x))) := by
    intro x
    have hx := Classical.choose_spec (hsurj (OMA.S_mo_430232.evalWord letter x))
    ext z
    change OMA.S_mo_430232.evalWord letter (x ++ z) = 1 ↔
      OMA.S_mo_430232.evalWord letter (Classical.choose (hsurj (OMA.S_mo_430232.evalWord letter x)) ++ z) = 1
    simp only [OMA.S_mo_430232.evalWord, List.map_append, List.prod_append]
    have hx' : (List.map letter (Classical.choose (hsurj (OMA.S_mo_430232.evalWord letter x)))).prod =
        (List.map letter x).prod := hx
    have heq : (List.map letter x).prod * (List.map letter z).prod =
        (List.map letter (Classical.choose (hsurj (OMA.S_mo_430232.evalWord letter x)))).prod *
          (List.map letter z).prod := by rw [hx']
    constructor <;> intro H
    · rw [heq] at H
      exact H
    · rw [heq]
      exact H
  constructor
  · intro hreg
    have hfin : (Set.range L.leftQuotient).Finite :=
      (Language.isRegular_iff_finite_range_leftQuotient.mp hreg)
    let f : G → Set.range L.leftQuotient := fun g =>
      ⟨L.leftQuotient (Classical.choose (hsurj g)), ⟨Classical.choose (hsurj g), rfl⟩⟩
    have hf : Function.Injective f := by
      intro g h e
      have eqq : L.leftQuotient (Classical.choose (hsurj g)) =
          L.leftQuotient (Classical.choose (hsurj h)) := congrArg Subtype.val e
      obtain ⟨z, hz⟩ := hsurj g⁻¹
      have hm := Set.ext_iff.mp eqq z
      have hg := Classical.choose_spec (hsurj g)
      have hh := Classical.choose_spec (hsurj h)
      have hz' := Classical.choose_spec (hsurj g⁻¹)
      change OMA.S_mo_430232.evalWord letter
          (Classical.choose (hsurj g) ++ z) = 1 ↔
        OMA.S_mo_430232.evalWord letter
          (Classical.choose (hsurj h) ++ z) = 1 at hm
      have hone : OMA.S_mo_430232.evalWord letter
          (Classical.choose (hsurj g) ++ z) = 1 := by
        simp only [OMA.S_mo_430232.evalWord, List.map_append, List.prod_append]
        have hg' : (List.map letter (Classical.choose (hsurj g))).prod = g := hg
        have hz'' : (List.map letter z).prod = g⁻¹ := hz
        calc
          (List.map letter (Classical.choose (hsurj g))).prod * (List.map letter z).prod = g * g⁻¹ := by rw [hg', hz'']
          _ = 1 := mul_inv_cancel g
      have htwo := hm.mp hone
      have hrel : h * g⁻¹ = 1 := by
        simp only [OMA.S_mo_430232.evalWord, List.map_append, List.prod_append] at htwo
        have hh' : (List.map letter (Classical.choose (hsurj h))).prod = h := hh
        have hz'' : (List.map letter z).prod = g⁻¹ := hz
        calc
          h * g⁻¹ = (List.map letter (Classical.choose (hsurj h))).prod * (List.map letter z).prod := by rw [hh', hz'']
          _ = 1 := htwo
      have hrel' := congrArg (fun k : G => k * g) hrel
      have : h = g := by simpa using hrel'
      exact this.symm
    letI : Fintype (Set.range L.leftQuotient) := hfin.fintype
    exact Finite.of_injective f hf
  · intro hG
    apply Language.IsRegular.of_finite_range_leftQuotient
    let f : G → Language α := fun g =>
      L.leftQuotient (Classical.choose (hsurj g))
    have him : Set.range L.leftQuotient ⊆ Set.range f := by
      rintro _ ⟨x, rfl⟩
      refine ⟨OMA.S_mo_430232.evalWord letter x, ?_⟩
      exact (hq x).symm
    exact (Set.finite_range f).subset him
