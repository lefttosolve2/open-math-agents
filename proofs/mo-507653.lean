import OMAStatements.S_mo_507653
import Mathlib.SetTheory.Cardinal.Pigeonhole

namespace OMA.Mo507653Helper

open Cardinal Ordinal OMA.S_mo_507653

universe u

lemma compat_refl {P : Type*} [Preorder P] (p : P) : Compat p p :=
  ⟨p, le_rfl, le_rfl⟩

lemma icb {B : Type*} [BooleanAlgebra B] {x y : B} : x ⊓ yᶜ = ⊥ ↔ x ≤ y :=
  disjoint_iff.symm.trans disjoint_compl_right_iff

lemma cofinal_card_eq {κ : Cardinal.{u}} (hκ : κ.IsRegular) (s : Set κ.ord.ToType)
    (hs : ∀ γ : κ.ord.ToType, ∃ α ∈ s, γ ≤ α) : #s = κ := by
  refine le_antisymm ?_ ?_
  · simpa using mk_set_le s
  · have h1 : Order.cof κ.ord.ToType ≤ #s := Order.cof_le hs
    rwa [Ordinal.cof_toType, hκ.cof_ord] at h1

lemma card_Iio_lt {κ : Cardinal.{u}} (ξ : κ.ord.ToType) :
    #(Set.Iio ξ) < κ := by
  have := mk_Iio_lt ξ (by simp)
  simpa using this

lemma kn_sub {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α R : Type u} [Preorder R]
    (hR : IsKappaKnaster κ R) (X : Set α) (hX : #X = κ) (f : α → R) :
    ∃ Y ⊆ X, #Y = κ ∧ Y.Pairwise (fun x y => Compat (f x) (f y)) := by
  by_cases hlt : #(f '' X) < κ
  · let g : X → f '' X := fun x => ⟨f x, Set.mem_image_of_mem f x.2⟩
    obtain ⟨r, hr⟩ := Cardinal.infinite_pigeonhole_card g κ hX.ge hκ.aleph0_le
      (by rwa [hκ.cof_ord])
    refine ⟨X ∩ f ⁻¹' {r.1}, Set.inter_subset_left,
      le_antisymm ((mk_le_mk_of_subset Set.inter_subset_left).trans hX.le) (hr.trans ?_), ?_⟩
    · refine mk_le_of_injective (f := fun x : g ⁻¹' {r} =>
        (⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩ : ↥(X ∩ f ⁻¹' {r.1}))) ?_
      intro x y h
      have := congrArg (fun z : ↥(X ∩ f ⁻¹' {r.1}) => z.1) h
      exact Subtype.ext (Subtype.ext this)
    · intro x hx y hy _
      have h1 : f x = r.1 := hx.2
      have h2 : f y = r.1 := hy.2
      simp only [h1, h2]
      exact compat_refl _
  · have heq : #(f '' X) = κ :=
      le_antisymm (mk_image_le.trans hX.le) (le_of_not_gt hlt)
    obtain ⟨Z, hZ, hZc, hZp⟩ := hR (f '' X) heq
    refine ⟨X ∩ f ⁻¹' Z, Set.inter_subset_left,
      le_antisymm ((mk_le_mk_of_subset Set.inter_subset_left).trans hX.le) ?_, ?_⟩
    · rw [← hZc]
      refine le_trans (mk_le_mk_of_subset (t := f '' (X ∩ f ⁻¹' Z)) ?_) mk_image_le
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hZ hz
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · intro x hx y hy _
      by_cases h : f x = f y
      · simp only [h]; exact compat_refl _
      · exact hZp hx.2 hy.2 h

lemma unboundedVal_ne_bot {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {B : Type u} [CompleteBooleanAlgebra B]
    (hB : IsKappaKnaster κ (Pos B))
    (b : κ.ord.ToType → B) (hb : ∀ α, b α ≠ ⊥) :
    unboundedVal κ b ≠ ⊥ := by
  intro hbot
  let u : κ.ord.ToType → B := fun γ => ⨆ α : { α : κ.ord.ToType // γ ≤ α }, b α.1
  have hex : ∀ α : κ.ord.ToType, ∃ γ : κ.ord.ToType, b α ⊓ (u γ)ᶜ ≠ ⊥ := by
    intro α
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    apply hb α
    have : b α ≤ unboundedVal κ b := le_iInf fun γ => icb.1 (h γ)
    rw [hbot] at this
    exact le_bot_iff.1 this
  choose step hstep using hex
  have hlt : ∀ α, α < step α := by
    intro α
    by_contra h
    rw [not_lt] at h
    apply hstep α
    apply icb.2
    exact le_iSup (fun x : { x : κ.ord.ToType // step α ≤ x } => b x.1) ⟨α, h⟩
  let r : κ.ord.ToType → Pos B := fun α => ⟨b α ⊓ (u (step α))ᶜ, hstep α⟩
  have hkey : ∀ α β, α < β → Compat (r α) (r β) → β < step α := by
    intro α β _ hc
    by_contra h
    rw [not_lt] at h
    obtain ⟨z, h1, h2⟩ := hc
    have h1' : z.1 ≤ (u (step α))ᶜ := le_trans (show z.1 ≤ (r α).1 from h1) inf_le_right
    have h2' : z.1 ≤ u (step α) :=
      le_trans (show z.1 ≤ (r β).1 from h2) (inf_le_left.trans
        (le_iSup (fun x : { x : κ.ord.ToType // step α ≤ x } => b x.1) ⟨β, h⟩))
    apply z.2
    have := le_inf h2' h1'
    rw [inf_compl_eq_bot] at this
    exact le_bot_iff.1 this
  obtain ⟨Y, -, hY, hYp⟩ := kn_sub hκ hB Set.univ (by rw [mk_univ, mk_ord_toType]) r
  obtain ⟨α, hα⟩ : Y.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← mk_ne_zero_iff, hY]; exact hκ.pos.ne'
  have hsub : Y ⊆ Set.Iio (step α) := by
    intro β hβ
    rcases lt_trichotomy α β with h | h | h
    · exact hkey α β h (hYp hα hβ h.ne)
    · subst h; exact hlt α
    · exact h.trans (hlt α)
  have := (mk_le_mk_of_subset hsub).trans_lt (card_Iio_lt (step α))
  rw [hY] at this
  exact lt_irrefl _ this

lemma part1 {κ : Cardinal.{u}} (hκ : κ.IsRegular) (B : Type u) [CompleteBooleanAlgebra B]
    (Q : BValuedPreorder B) (hB : IsKappaKnaster κ (Pos B)) (hQ : ForcesKappaKnaster B κ Q) :
    IsKappaKnaster κ (TwoStepIter B Q) := by
  classical
  intro X hX
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ X) := Cardinal.eq.1 (by rw [mk_ord_toType, hX])
  let q : κ.ord.ToType → Q.Carrier := fun α => (e α).1.snd
  let b : κ.ord.ToType → B := fun α => (e α).1.fst.1
  obtain ⟨a, hab, hunb, hcomp⟩ := hQ q b
  have hne : unboundedVal κ a ≠ ⊥ := fun h =>
    unboundedVal_ne_bot hκ hB b (fun α => (e α).1.fst.2) (le_bot_iff.1 (h ▸ hunb))
  let S : Set κ.ord.ToType := {α | a α ≠ ⊥}
  have hS : #S = κ := by
    apply cofinal_card_eq hκ
    intro γ
    by_contra h
    apply hne
    refine le_bot_iff.1 ((iInf_le _ γ).trans ?_)
    refine iSup_le fun x => le_of_eq ?_
    by_contra hx
    exact h ⟨x.1, hx, x.2⟩
  let f : κ.ord.ToType → Pos B := fun α => if h : a α = ⊥ then (e α).1.fst else ⟨a α, h⟩
  obtain ⟨T, hTS, hT, hTp⟩ := kn_sub hκ hB S hS f
  have hinj : Function.Injective (fun α => (e α).1) :=
    Subtype.val_injective.comp e.injective
  refine ⟨(fun α => (e α).1) '' T, ?_, ?_, ?_⟩
  · rintro _ ⟨α, -, rfl⟩
    exact (e α).2
  · rw [mk_image_eq hinj, hT]
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne'
    have hαβ : α ≠ β := fun h => hne' (h ▸ rfl)
    obtain ⟨z, hz1, hz2⟩ := hTp hα hβ hαβ
    have hfa : (f α).1 = a α := by simp [f, show a α ≠ ⊥ from hTS hα]
    have hfb : (f β).1 = a β := by simp [f, show a β ≠ ⊥ from hTS hβ]
    have hz1' : z.1 ≤ a α := hfa ▸ (hz1 : z.1 ≤ (f α).1)
    have hz2' : z.1 ≤ a β := hfb ▸ (hz2 : z.1 ≤ (f β).1)
    have hzc : z.1 ≤ compatVal Q (q α) (q β) := (le_inf hz1' hz2').trans (hcomp α β)
    obtain ⟨w, hw⟩ : ∃ w, z.1 ⊓ (Q.leVal w (q α) ⊓ Q.leVal w (q β)) ≠ ⊥ := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      apply z.2
      have : z.1 = z.1 ⊓ compatVal Q (q α) (q β) := (inf_eq_left.2 hzc).symm
      rw [this, compatVal, inf_iSup_eq]
      simp [h]
    refine ⟨⟨⟨_, hw⟩, w⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact inf_le_left.trans (hz1'.trans (hab α))
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_left.trans (hz2'.trans (hab β))
    · exact inf_le_right.trans inf_le_right

lemma ro_down {P : Type u} [Preorder P] (U : RegOpen P) {p q : P} (hp : p ∈ U.1) (hq : q ≤ p) :
    q ∈ U.1 :=
  (U.2 q).2 fun s hs => (U.2 p).1 hp s (hs.trans hq)

lemma part2 {κ : Cardinal.{u}} (hκ : κ.IsRegular) (P : Type u) [Preorder P] :
    IsKappaKnaster κ P ↔ IsKappaKnaster κ { U : RegOpen P // U.1.Nonempty } := by
  constructor
  · intro hP X hX
    obtain ⟨Y, hYX, hY, hYp⟩ := kn_sub hκ hP X hX (fun U => U.2.some)
    refine ⟨Y, hYX, hY, hYp.mono' ?_⟩
    intro U V ⟨r, hr1, hr2⟩
    have hU : r ∈ U.1.1 := ro_down U.1 U.2.some_mem hr1
    have hV : r ∈ V.1.1 := ro_down V.1 V.2.some_mem hr2
    let W : RegOpen P := ⟨U.1.1 ∩ V.1.1, by
      intro p
      constructor
      · rintro ⟨h1, h2⟩ q hq
        exact ⟨q, le_rfl, ro_down U.1 h1 hq, ro_down V.1 h2 hq⟩
      · intro h
        refine ⟨(U.1.2 p).2 fun q hq => ?_, (V.1.2 p).2 fun q hq => ?_⟩
        · obtain ⟨s, hs, hs'⟩ := h q hq
          exact ⟨s, hs, hs'.1⟩
        · obtain ⟨s, hs, hs'⟩ := h q hq
          exact ⟨s, hs, hs'.2⟩⟩
    exact ⟨⟨W, r, hU, hV⟩, fun x hx => hx.1, fun x hx => hx.2⟩
  · intro hR X hX
    let f : P → { U : RegOpen P // U.1.Nonempty } := fun p =>
      ⟨⟨{s | ∀ q ≤ s, ∃ r ≤ q, r ≤ p}, by
        intro s
        constructor
        · intro hs q hq
          exact ⟨q, le_rfl, fun t ht => hs t (ht.trans hq)⟩
        · intro h q hq
          obtain ⟨r, hr, hr'⟩ := h q hq
          obtain ⟨t, ht, ht'⟩ := hr' r le_rfl
          exact ⟨t, ht.trans hr, ht'⟩⟩, ⟨p, fun q hq => ⟨q, le_rfl, hq⟩⟩⟩
    obtain ⟨Y, hYX, hY, hYp⟩ := kn_sub hκ hR X hX f
    refine ⟨Y, hYX, hY, hYp.mono' ?_⟩
    intro p q ⟨W, hW1, hW2⟩
    obtain ⟨s, hs⟩ := W.2
    have h1 : s ∈ (f p).1.1 := (hW1 : W.1.1 ⊆ (f p).1.1) hs
    have h2 : s ∈ (f q).1.1 := (hW2 : W.1.1 ⊆ (f q).1.1) hs
    obtain ⟨r, hr, hrp⟩ := h1 s le_rfl
    obtain ⟨t, ht, htq⟩ := h2 r hr
    exact ⟨t, ht.trans hrp, htq⟩

end OMA.Mo507653Helper

open OMA.Mo507653Helper in
theorem OMA.solution : type_of% @OMA.S_mo_507653.main := by
  intro κ hκ
  exact ⟨fun B _ Q hB hQ => part1 hκ B Q hB hQ, fun P _ => part2 hκ P⟩
