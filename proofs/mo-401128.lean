import OMAStatements.S_mo_401128

/-!
Write the isotope's product as p * q = γ (α⁻¹ p · β⁻¹ q). With u = α⁻¹ e one gets
β = γ ∘ L_u, and in a left Bol loop L_u⁻¹ = L_{u'} where u' u = e. Hence the left translations
of the isotope satisfy L_p L_q L_p = γ L_a L_{u'} L_b L_{u'} L_a β⁻¹, which the left Bol
identity in G collapses to a single translation L_s of the isotope; evaluating at the identity
identifies s = p(qp). The right Bol case is the left case for the opposite loops.
-/

namespace OMA.P_mo_401128
open OMA.S_mo_401128

theorem left_case (G H : Type) (mulG : G → G → G) (eG : G) (mulH : H → H → H) (eH : H)
    (hG : IsLoop mulG eG) (hH : IsLoop mulH eH) (hiso : Isotopic mulG mulH)
    (hB : LeftBol mulG) : LeftBol mulH := by
  obtain ⟨α, β, γ, hαβ⟩ := hiso
  set u := α.symm eH with hu
  have hβ : ∀ y, β y = γ (mulG u y) := by
    intro y
    rw [← hαβ, hu, Equiv.apply_symm_apply, hH.one_mul]
  -- a left inverse map for `L_u`
  obtain ⟨u', hu', -⟩ := hG.right_div u eG
  have hinv : ∀ w, mulG u (mulG u' w) = w := by
    intro w
    obtain ⟨z, hz, -⟩ := hG.left_div u w
    rw [← hz, hB, hu', hG.mul_one]
  have hδ : ∀ w, β.symm (γ w) = mulG u' w := by
    intro w
    rw [Equiv.symm_apply_eq, hβ, hinv]
  have hmul : ∀ p q, mulH p q = γ (mulG (α.symm p) (β.symm q)) := by
    intro p q
    rw [← hαβ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key : ∀ p q, ∃ s, ∀ r, mulH p (mulH q (mulH p r)) = mulH s r := by
    intro p q
    set a := α.symm p
    set b := α.symm q
    set c := mulG u' (mulG b u')
    refine ⟨α (mulG a (mulG c a)), fun r => ?_⟩
    rw [hmul p r, hmul q, hδ, hmul p, hδ, hB u' b, hB a c, hmul (α _) r,
      Equiv.symm_apply_apply]
  intro p q r
  obtain ⟨s, hs⟩ := key p q
  have hs1 := hs eH
  rw [hH.mul_one, hH.mul_one] at hs1
  rw [hs, hs1]

theorem flip_case (G H : Type) (mulG : G → G → G) (eG : G) (mulH : H → H → H) (eH : H)
    (hG : IsLoop mulG eG) (hH : IsLoop mulH eH) (hiso : Isotopic mulG mulH)
    (hB : RightBol mulG) : RightBol mulH := by
  have hG' : IsLoop (fun x y => mulG y x) eG :=
    ⟨hG.mul_one, hG.one_mul, fun a b => hG.right_div a b, fun a b => hG.left_div a b⟩
  have hH' : IsLoop (fun x y => mulH y x) eH :=
    ⟨hH.mul_one, hH.one_mul, fun a b => hH.right_div a b, fun a b => hH.left_div a b⟩
  obtain ⟨α, β, γ, h⟩ := hiso
  have hiso' : Isotopic (fun x y => mulG y x) (fun x y => mulH y x) :=
    ⟨β, α, γ, fun x y => h y x⟩
  have hB' : LeftBol (fun x y => mulG y x) := fun x y z => hB x y z
  have := left_case G H _ eG _ eH hG' hH' hiso' hB'
  exact fun x y z => this x y z

end OMA.P_mo_401128

theorem OMA.solution : type_of% @OMA.S_mo_401128.main :=
  ⟨OMA.P_mo_401128.left_case, OMA.P_mo_401128.flip_case⟩
