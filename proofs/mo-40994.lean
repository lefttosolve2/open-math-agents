import OMAStatements.S_mo_40994
import Mathlib

/-!
Proof of mo-40994. On the finite set of comparable pairs `x ≤ y`, the map
`(x, y) ↦ (a y, a x)` is injective, hence surjective; so `a x ≤ a y` implies `y ≤ x`. Then
`(a '' I)ᶜ` is a lower set when `I` is: if `y ≤ x ∉ a '' I` and `y = a i` with `i ∈ I`, write
`x = a j`; `a i ≤ a j` gives `j ≤ i`, so `j ∈ I`, a contradiction. The map is injective because
`a` is, surjective with preimage `a⁻¹' Jᶜ` (a lower set since `a` is antitone and `Jᶜ` is an
upper set), and antitone since images are monotone.
-/

open OMA.S_mo_40994

theorem OMA.solution : type_of% @OMA.S_mo_40994.main := by
  intro P _ _ a ha hanti
  have hrev : ∀ x y, a x ≤ a y → y ≤ x := by
    let C := {p : P × P // p.1 ≤ p.2}
    let φ : C → C := fun p => ⟨(a p.1.2, a p.1.1), hanti p.2⟩
    have hφ : Function.Injective φ := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
      have e1 := ha.1 h1
      have e2 := ha.1 h2
      subst e1 e2
      rfl
    have hsurj := Finite.injective_iff_surjective.1 hφ
    intro x y hxy
    obtain ⟨⟨⟨q₁, q₂⟩, hq⟩, hq'⟩ := hsurj ⟨(a x, a y), hxy⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hq')
    have e1 := ha.1 h1
    have e2 := ha.1 h2
    subst e1 e2
    exact hq
  have hlow : ∀ I : LowerSet P, IsLowerSet (a '' (I : Set P))ᶜ := by
    intro I x y hyx hx hy
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, rfl⟩ := ha.2 x
    exact hx ⟨j, I.lower (hrev i j hyx) hi, rfl⟩
  let f : LowerSet P → LowerSet P := fun I => ⟨(a '' (I : Set P))ᶜ, hlow I⟩
  refine ⟨f, fun I => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro I J hIJ
    have h : ((a '' (I : Set P))ᶜ : Set P) = (a '' (J : Set P))ᶜ :=
      congrArg (fun K : LowerSet P => (K : Set P)) hIJ
    rw [compl_inj_iff] at h
    exact SetLike.coe_injective ((Set.image_injective.2 ha.1) h)
  · intro J
    have hpre : IsLowerSet (a ⁻¹' ((J : Set P)ᶜ)) := by
      intro x y hyx hx hy
      exact hx (J.lower (hanti hyx) hy)
    refine ⟨⟨a ⁻¹' ((J : Set P)ᶜ), hpre⟩, ?_⟩
    apply SetLike.coe_injective
    show (a '' (a ⁻¹' ((J : Set P)ᶜ)))ᶜ = (J : Set P)
    rw [Set.image_preimage_eq _ ha.2, compl_compl]
  · intro I J hIJ
    show ((a '' (J : Set P))ᶜ : Set P) ⊆ (a '' (I : Set P))ᶜ
    exact Set.compl_subset_compl.2 (Set.image_mono hIJ)
