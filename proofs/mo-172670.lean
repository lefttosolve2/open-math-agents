import OMAStatements.S_mo_172670

open OMA.S_mo_172670
open scoped BigOperators

open Order

private lemma principalCompl {B : Type*} [BooleanAlgebra B] (b : B) :
    IsCompl (Ideal.principal b) (Ideal.principal bᶜ) := by
  refine ⟨disjoint_iff_inf_le.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
  · intro x hx
    change x ≤ b ∧ x ≤ bᶜ at hx
    have h := le_inf hx.1 hx.2
    rw [inf_compl_eq_bot] at h
    exact Ideal.mem_principal.2 h
  · intro x _
    exact Ideal.mem_sup.2 ⟨b, Ideal.mem_principal_self, bᶜ, Ideal.mem_principal_self,
      by rw [sup_compl_eq_top]; exact le_top⟩

private lemma complementedPrincipal {B : Type*} [BooleanAlgebra B] (I J : Ideal B)
    (h : IsCompl I J) : ∃ b : B, Ideal.principal b = I := by
  have ht : (⊤ : B) ∈ I ⊔ J := by rw [h.sup_eq_top]; trivial
  obtain ⟨b, hb, c, hc, hbc⟩ := Ideal.mem_sup.1 ht
  refine ⟨b, le_antisymm (Ideal.principal_le_iff.2 hb) ?_⟩
  intro x hx
  apply Ideal.mem_principal.2
  have hxc : x ⊓ c ∈ I ⊓ J :=
    ⟨I.lower inf_le_left hx, J.lower inf_le_right hc⟩
  rw [h.inf_eq_bot] at hxc
  have hz : x ⊓ c = ⊥ := le_bot_iff.mp (Ideal.mem_principal.1 hxc)
  calc
    x ≤ x ⊓ (b ⊔ c) := le_inf le_rfl (le_top.trans hbc)
    _ = x ⊓ b ⊔ x ⊓ c := inf_sup_left _ _ _
    _ ≤ b := by simp [hz]

theorem OMA.solution : type_of% @OMA.S_mo_172670.main := by
  intro B _
  constructor
  · intro I S
    let R : Ideal B := ⨆ J ∈ S, I ⊓ J
    have hR (J : Ideal B) (hJ : J ∈ S) : I ⊓ J ≤ R :=
      le_iSup_of_le J (le_iSup_of_le hJ le_rfl)
    let K : Ideal B := {
      carrier := {x | ∀ y ∈ I, y ⊓ x ∈ R}
      lower' := fun x z hzx hx y hy => R.lower (inf_le_inf_left y hzx) (hx y hy)
      nonempty' := ⟨⊥, by simp⟩
      directed' := fun x hx z hz =>
        ⟨x ⊔ z, fun y hy => by rw [inf_sup_left]; exact Ideal.sup_mem (hx y hy) (hz y hy),
          le_sup_left, le_sup_right⟩ }
    have hSK : sSup S ≤ K := by
      apply sSup_le
      intro J hJ x hx y hy
      exact hR J hJ ⟨I.lower inf_le_left hy, J.lower inf_le_right hx⟩
    refine le_antisymm ?_ (iSup_le fun J => iSup_le fun hJ => inf_le_inf_left I (le_sSup hJ))
    intro x hx
    change x ∈ I ∧ x ∈ sSup S at hx
    have hxK : x ∈ K := hSK hx.2
    simpa only [inf_idem] using hxK x hx.1
  · let f : B → {I : Ideal B // ∃ J : Ideal B, IsCompl I J} :=
      fun b => ⟨Ideal.principal b, Ideal.principal bᶜ, principalCompl b⟩
    have hle (a b : B) : f a ≤ f b ↔ a ≤ b := by
      change Ideal.principal a ≤ Ideal.principal b ↔ _
      rw [Ideal.principal_le_iff, Ideal.mem_principal]
    have hinj : Function.Injective f := fun a b h =>
      le_antisymm ((hle _ _).1 h.le) ((hle _ _).1 h.ge)
    have hsurj : Function.Surjective f := by
      rintro ⟨I, J, hJ⟩
      obtain ⟨b, hb⟩ := complementedPrincipal I J hJ
      exact ⟨b, Subtype.ext hb⟩
    exact ⟨{ Equiv.ofBijective f ⟨hinj, hsurj⟩ with map_rel_iff' := hle _ _ }⟩
