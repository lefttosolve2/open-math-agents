import OMAStatements.S_mo_484068

theorem OMA.solution : type_of% @OMA.S_mo_484068.main := by
  constructor
  · intro f hf
    let k := fun p : Prop => ∀ q : Prop, ((f q → q) ∧ (p → q)) → q
    have unit (p : Prop) : p → k p := fun hp _ h => h.2 hp
    have mono : Monotone k := fun _ _ h hp q hq => hp q ⟨hq.1, hq.2 ∘ h⟩
    have closed (p : Prop) : f (k p) → k p := by
      intro h q hq
      exact hq.1 (hf (show k p → q from fun z => z q hq) h)
    let j : Nucleus Prop := {
      toFun := k
      le_apply' := unit
      idempotent' := fun p h => h (k p) ⟨closed p, id⟩
      map_inf' := by
        intro a b
        apply propext
        refine ⟨fun h => ⟨mono (show a ∧ b → a from And.left) h,
          mono (show a ∧ b → b from And.right) h⟩, ?_⟩
        rintro ⟨ha, hb⟩ q ⟨hfix, hab⟩
        have ht : b → q := ha (b → q)
          ⟨fun h t => hfix (hf (show (b → q) → q from fun z => z t) h),
           fun a' b' => hab ⟨a', b'⟩⟩
        exact hb q ⟨hfix, ht⟩ }
    refine ⟨j, fun _ => Iff.rfl, ?_, ?_⟩
    · intro p h q hq
      exact hq.1 (hf hq.2 h)
    · intro i hi p hp
      exact hp (i p) ⟨fun v => i.idempotent' p (hi (i p) v), i.le_apply⟩
  · intro L _ f hf hlocal
    let k := fun p : L => sInf {q | f q ≤ q ∧ p ≤ q}
    have elim {p q : L} (hfix : f q ≤ q) (h : p ≤ q) : k p ≤ q :=
      sInf_le ⟨hfix, h⟩
    have unit (p : L) : p ≤ k p := le_sInf fun _ h => h.2
    have closed (p : L) : f (k p) ≤ k p :=
      le_sInf fun q h => (hf (elim h.1 h.2)).trans h.1
    have mono : Monotone k := fun _ b h => elim (closed b) (h.trans (unit b))
    have arrow (a r : L) (hr : f r ≤ r) : f (a ⇨ r) ≤ a ⇨ r := by
      apply le_himp_iff.mpr
      rw [← hlocal]
      exact inf_le_of_left_le ((hf (le_himp_iff.mp (le_refl (a ⇨ r)))).trans hr)
    let j : Nucleus L := {
      toFun := k
      le_apply' := unit
      idempotent' := fun p => elim (closed p) le_rfl
      map_inf' := by
        intro a b
        apply le_antisymm (le_inf (mono inf_le_left) (mono inf_le_right))
        let r := k (a ⊓ b)
        have ha : k a ≤ b ⇨ r := elim (arrow b r (closed _)) (le_himp_iff.mpr (unit _))
        have hb : k b ≤ k a ⇨ r := elim (arrow (k a) r (closed _)) (le_himp_comm.mp ha)
        exact le_himp_iff'.mp hb }
    refine ⟨j, fun _ => rfl, fun p => (hf (unit p)).trans (closed p), ?_⟩
    intro i hi p
    exact elim ((hi (i p)).trans (i.idempotent' p)) i.le_apply
