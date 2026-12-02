import OMAStatements.S_mo_77949

namespace OMA.S_mo_77949
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem tight (H : E → Finset V) (r : V ≃ E) (hr : ∀ v, v ∈ H (r v)) (S : Finset V) :
    closed H r S ↔ (inside H S).card=S.card := by
  classical
  have hs : inside H S ⊆ S.image r := by
    intro e he
    have hin : r.symm e ∈ H e := by simpa using hr (r.symm e)
    exact mem_image.mpr ⟨r.symm e,(mem_filter.mp he).2 hin,r.apply_symm_apply e⟩
  have hcard : (S.image r).card=S.card := card_image_of_injective _ r.injective
  constructor
  · intro h
    have heq : inside H S = S.image r := by
      apply Subset.antisymm hs
      intro e he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,h v hv⟩
    rw [heq,hcard]
  · intro h v hv
    have he := eq_of_subset_of_card_le hs (by omega)
    have hin : r v ∈ inside H S := he.symm ▸ mem_image_of_mem r hv
    exact (mem_filter.mp hin).2

theorem path_iff (H : E → Finset V) (r : V ≃ E) (hr : ∀ v, v ∈ H (r v)) (u v : V) :
    reaches H r u v ↔ ∀ S : Finset V, (inside H S).card=S.card → u∈S → v∈S := by
  classical
  constructor
  · intro h S he hu
    have hc := (tight H r hr S).mpr he
    induction h with
    | refl => exact hu
    | tail _ hx ih => exact hc _ ih hx
  · intro h
    let S := univ.filter fun z => reaches H r u z
    have hmem (z : V) : z∈S ↔ reaches H r u z := by simp [S]
    have hc : closed H r S := by
      intro x hx y hy; exact (hmem y).mpr ((hmem x).mp hx |>.tail hy)
    exact (hmem v).mp (h S ((tight H r hr S).mp hc) ((hmem u).mpr .refl))

theorem canonical (H : E → Finset V) (r s : V ≃ E)
    (hr : ∀ v, v ∈ H (r v)) (hs : ∀ v, v ∈ H (s v)) :
    reaches H r = reaches H s := by
  funext u v; exact propext ((path_iff H r hr u v).trans (path_iff H s hs u v).symm)

theorem allowed (H : E → Finset V) (cover : ∀ v, ∃ i, v ∈ H i) (e : E) (u : V) :
    (∃ a : V → E, realizes H a ∧ a u=e) ↔
      u ∈ H e ∧ ∀ T : Finset E, T.card ≤ (T.biUnion (pinned H e u)).card := by
  classical
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨a,⟨ha,hinc⟩,hu⟩
    refine ⟨hu ▸ hinc u,?_⟩
    choose f hf using ha
    let g (i : E) := if i=e then u else f i
    have hg (i : E) : a (g i)=i := by by_cases h:i=e <;> simp [g,h,hu,hf]
    refine ⟨g,fun i j hij => (hg i).symm.trans ((congrArg a hij).trans (hg j)),?_⟩
    intro i
    by_cases h:i=e
    · simp [g,h,pinned]
    · have hne : g i ≠ u := by intro eq; exact h ((hg i).symm.trans ((congrArg a eq).trans hu))
      have hi := hinc (g i)
      rw [hg i] at hi
      simpa only [pinned,if_neg h,mem_erase] using And.intro hne hi
  · rintro ⟨hu,g,hgi,hg⟩
    have hge : g e=u := by simpa [pinned] using hg e
    have hinc (i : E) : g i ∈ H i := by
      by_cases h : i=e
      · simpa [h,hge] using hu
      · have h' := hg i; simpa [pinned,h] using (show g i∈H i from
          (mem_erase.mp (by simpa only [pinned,if_neg h] using h')).2)
    let a (v : V) : E := if h : ∃ i, g i=v then Classical.choose h else Classical.choose (cover v)
    have ha (i : E) : a (g i)=i := by
      have h : ∃ j, g j=g i := ⟨i,rfl⟩
      simpa [a,h] using hgi (Classical.choose_spec h)
    refine ⟨a,⟨fun i => ⟨g i,ha i⟩,?_⟩,hge ▸ ha e⟩
    intro v
    by_cases h : ∃ i, g i=v
    · obtain ⟨i,rfl⟩ := h; simpa [ha] using hinc i
    · simpa [a,h] using Classical.choose_spec (cover v)

theorem erase_neighbors (H : E → Finset V) (e : E) (u : V) (T : Finset E) (h : e∉T) :
    T.biUnion (pinned H e u) = (T.biUnion H).erase u := by
  classical
  ext z
  constructor
  · intro hz; obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    have he : i ≠ e := by rintro rfl; exact h hi
    have hz' : z≠u ∧ z∈H i := by simpa [pinned,he] using hz
    exact mem_erase.mpr ⟨hz'.1,mem_biUnion.mpr ⟨i,hi,hz'.2⟩⟩
  · intro hz; obtain ⟨hne,hz⟩ := mem_erase.mp hz
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hz
    have he : i ≠ e := by rintro rfl; exact h hi
    exact mem_biUnion.mpr ⟨i,hi,by simp [pinned,he,hne,hm]⟩

theorem pinned_test (H : E → Finset V) (e : E) (u : V) :
    (∀ T : Finset E, T.card ≤ (T.biUnion (pinned H e u)).card) ↔
      ∀ T : Finset E, e∉T → T.card ≤ ((T.biUnion H).erase u).card := by
  classical
  constructor
  · intro h T he; simpa [erase_neighbors H e u T he] using h T
  · intro h T
    by_cases he : e∈T
    · let U := T.erase e
      have he' : e∉U := notMem_erase _ _
      have heq : T=insert e U := (insert_erase he).symm
      have H' := h U he'
      conv_lhs => rw [heq,card_insert_of_notMem he']
      conv_rhs => rw [heq,biUnion_insert,erase_neighbors H e u U he']
      simpa [pinned] using Nat.succ_le_succ H'
    · simpa only [erase_neighbors H e u T he] using h T he

theorem tight_obstruction (H : E → Finset V) (cover : ∀ v, ∃ i, v ∈ H i)
    (hall : ∀ T : Finset E, T.card ≤ (T.biUnion H).card) (e : E) (u : V) :
    (∃ a : V → E, realizes H a ∧ a u=e) ↔
      u ∈ H e ∧ ∀ T : Finset E, (T.biUnion H).card=T.card → u∈T.biUnion H → e∈T := by
  classical
  rw [allowed H cover e u,pinned_test]; apply and_congr_right; intro _
  constructor
  · intro h T ht hu
    by_contra he
    have he' := h T he
    have hp := card_pos.mpr ⟨u,hu⟩
    rw [card_erase_of_mem hu] at he'; omega
  · intro h T he
    have H' := hall T
    by_cases hu : u∈T.biUnion H
    · rw [card_erase_of_mem hu]
      have hne : (T.biUnion H).card≠T.card := fun eq => he (h T eq hu)
      omega
    · rwa [erase_eq_of_notMem hu]

theorem sink_iff (H : E → Finset V) (r : V ≃ E) (hr : ∀ v, v ∈ H (r v)) (S : Finset V) :
    minimalTight H S ↔ S.Nonempty ∧ closed H r S ∧ ∀ u∈S, ∀ v∈S, reaches H r u v := by
  classical
  constructor
  · rintro ⟨hne,ht,hm⟩
    refine ⟨hne,(tight H r hr S).mpr ht,?_⟩
    intro u hu v hv
    let T := univ.filter fun z => reaches H r u z
    have hmem (z : V) : z∈T ↔ reaches H r u z := by simp [T]
    have hc : closed H r T := by
      intro i hi j hij; exact (hmem j).mpr (((hmem i).mp hi).tail hij)
    have hs : T ⊆ S := fun z hz => (path_iff H r hr u z).mp ((hmem z).mp hz) S ht hu
    have heq := hm T hs ⟨u,(hmem u).mpr .refl⟩ ((tight H r hr T).mp hc)
    exact (hmem v).mp (heq.symm ▸ hv)
  · rintro ⟨hne,hc,hs⟩
    refine ⟨hne,(tight H r hr S).mp hc,?_⟩
    intro T hT hneT ht
    obtain ⟨u,hu⟩ := hneT
    apply Subset.antisymm hT
    intro v hv
    exact (path_iff H r hr u v).mp (hs u (hT hu) v hv) T ht hu
end OMA.S_mo_77949
open OMA.S_mo_77949 in
theorem OMA.solution : type_of% @OMA.S_mo_77949.main := by
  intro V E _ _ _ _ H
  exact ⟨path_iff H,canonical H,sink_iff H,fun e u h k => tight_obstruction H h k e u⟩
