import OMAReductions.R_opg_seymours_self_minor_conjecture_R7

/-! # Extending a proper self-minor of an induced module

Inside the module we keep the given branch sets and outside we use singletons.
Uniform adjacency preserves crossing edges, even if the original endpoint was
deleted by the model. Each of the three witnesses of properness survives.
-/

open OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R7

private theorem image_connected {V : Type} (G : SimpleGraph V) (S : Set V) (T : Set S)
    (h : ((G.induce S).induce T).Connected) :
    (G.induce (Subtype.val '' T)).Connected := by
  let f : ((G.induce S).induce T) →g (G.induce (Subtype.val '' T)) :=
    { toFun := fun a => ⟨a.val.val, a.val, a.property, rfl⟩
      map_rel' := fun hab => hab }
  apply h.map f
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R7.H1 := by
  classical
  intro V G S hs h
  obtain ⟨B, ⟨connected, disjoint, edges⟩, proper⟩ := h
  let C : V → Set V := fun x => if hx : x ∈ S then Subtype.val '' B ⟨x,hx⟩ else {x}
  have inside (x : S) : C x = Subtype.val '' B x := dif_pos x.property
  have outside (x : V) (hx : x ∉ S) : C x = {x} := dif_neg hx
  have subset (x : S) : C x ⊆ S := by
    rw [inside]
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have point (x : S) : ∃ a : S, a ∈ B x := by
    obtain ⟨a⟩ := (connected x).nonempty
    exact ⟨a.val, a.property⟩
  have cross (u : S) (v : V) (hv : v ∉ S) (hadj : G.Adj u v) :
      ∃ a ∈ C u, G.Adj a v := by
    obtain ⟨a, ha⟩ := point u
    refine ⟨a, ?_, (hs v hv u u.property a a.property hadj.symm).symm⟩
    exact (inside u).symm ▸ Set.mem_image_of_mem Subtype.val ha
  refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u
    by_cases hu : u ∈ S
    · rw [inside ⟨u,hu⟩]
      exact image_connected G S _ (connected ⟨u,hu⟩)
    · rw [outside u hu]
      exact SimpleGraph.Connected.of_subsingleton
  · intro u v hne
    apply Set.disjoint_left.mpr
    intro a ha hb
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [inside ⟨u,hu⟩] at ha
      rw [inside ⟨v,hv⟩] at hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, he⟩ := hb
      have neq : (⟨u,hu⟩ : S) ≠ ⟨v,hv⟩ := fun eq => hne (congrArg Subtype.val eq)
      exact Set.disjoint_left.mp (disjoint neq) hx ((Subtype.ext he : y = x) ▸ hy)
    · rw [outside v hv] at hb
      exact hv ((Set.mem_singleton_iff.mp hb) ▸ subset ⟨u,hu⟩ ha)
    · rw [outside u hu] at ha
      exact hu ((Set.mem_singleton_iff.mp ha) ▸ subset ⟨v,hv⟩ hb)
    · have hau : a = u := by simpa [outside u hu] using ha
      have hav : a = v := by simpa [outside v hv] using hb
      exact hne (hau.symm.trans hav)
  · intro u v hadj
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · obtain ⟨a, ha, b, hb, hab⟩ := edges ⟨u,hu⟩ ⟨v,hv⟩ hadj
      rw [inside ⟨u,hu⟩, inside ⟨v,hv⟩]
      exact ⟨a, ⟨a,ha,rfl⟩, b, ⟨b,hb,rfl⟩, hab⟩
    · obtain ⟨a, ha, hav⟩ := cross ⟨u,hu⟩ v hv hadj
      exact ⟨a,ha,v,by simp [outside v hv],hav⟩
    · obtain ⟨b, hb, hbu⟩ := cross ⟨v,hv⟩ u hu hadj.symm
      exact ⟨u,by simp [outside u hu],b,hb,hbu.symm⟩
    · exact ⟨u,by simp [outside u hu],v,by simp [outside v hv],hadj⟩
  · rcases proper with ⟨w,hw⟩ | ⟨v,a,ha,b,hb,hne⟩ | ⟨u,v,a,b,huv,hn,ha,hb,hab⟩
    · left
      refine ⟨w, ?_⟩
      intro v hmem
      by_cases hv : v ∈ S
      · rw [inside ⟨v,hv⟩] at hmem
        obtain ⟨y,hy,he⟩ := hmem
        exact hw ⟨v,hv⟩ ((Subtype.ext he : y = w) ▸ hy)
      · rw [outside v hv] at hmem
        exact hv ((Set.mem_singleton_iff.mp hmem) ▸ w.property)
    · right; left
      refine ⟨v, a, ?_, b, ?_, fun he => hne (Subtype.ext he)⟩ <;> rw [inside]
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
    · right; right
      refine ⟨u,v,a,b, fun he => huv (Subtype.ext he), hn, ?_, ?_, hab⟩ <;> rw [inside]
      · exact ⟨a,ha,rfl⟩
      · exact ⟨b,hb,rfl⟩
