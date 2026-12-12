import OMAStatements.S_mo_463555
/-- Local operations let one decode a code to the standard encoding (read all letters, re-encode) and back (fold put over the decoded list), and conversely standard decode/encode composed with an isomorphism gives local operations; isomorphisms to the standard numbering compose to isomorphisms on any subset. -/
theorem OMA.solution : type_of% @OMA.S_mo_463555.main := by
  open OMA.S_mo_463555 Encodable in
  have isoGen : ∀ {α : Type} [Primcodable α] (s : Set α) (a b : α → ℕ)
      (fa ga fb gb : ℕ → ℕ), Primrec fa → Primrec ga → Primrec fb → Primrec gb →
      (∀ x, fa (a x) = encode x ∧ ga (encode x) = a x) →
      (∀ x, fb (b x) = encode x ∧ gb (encode x) = b x) → IsoOn s a b := by
    intro α _ s a b fa ga fb gb hfa hga hfb hgb ha hb
    have hf : ∀ x, gb (fa (a x)) = b x := fun x => by rw [(ha x).1, (hb x).2]
    have hg : ∀ x, ga (fb (b x)) = a x := fun x => by rw [(hb x).1, (ha x).2]
    refine ⟨fun n => gb (fa n), fun n => ga (fb n), hgb.comp hfa, hga.comp hfb,
      fun x _ => ⟨hf x, hg x⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hf x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      simp only [hf] at h
      have h2 := congrArg fb h
      rw [(hb x).1, (hb y).1] at h2
      rw [encode_injective h2]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨a x, ⟨x, hx, rfl⟩, hf x⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [hf, hg]
    · rintro _ ⟨x, hx, rfl⟩
      simp only [hf, hg]
  have fromIso : ∀ {α : Type} [Primcodable α] (a : α → ℕ), IsoOn Set.univ a encode →
      ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ x, f (a x) = encode x ∧ g (encode x) = a x := by
    rintro α _ a ⟨f, g, hf, hg, h, -, -⟩
    exact ⟨f, g, hf, hg, fun x => h x trivial⟩
  have toIso : ∀ {α : Type} [Primcodable α] (a : α → ℕ),
      (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ x, f (a x) = encode x ∧ g (encode x) = a x) → IsoOn Set.univ a encode := by
    rintro α _ a ⟨f, g, hf, hg, h⟩
    exact isoGen Set.univ a encode f g id id hf hg Primrec.id Primrec.id h
      (fun x => ⟨rfl, rfl⟩)
  have wordData : ∀ a : Numbering, LocalOps id a.word →
      ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ w : Word, f (a.word w) = encode w ∧ g (encode w) = a.word w := by
    rintro a ⟨put, size, read, hput, hsize, hread, hp, hs, hr⟩
    refine ⟨fun c => encode ((List.range (size c)).map (read c)),
      fun n => ((decode (α := Word) n).getD []).foldr put (a.word []), ?_, ?_,
      fun w => ⟨?_, ?_⟩⟩
    · exact Primrec.encode.comp (Primrec.list_map (Primrec.list_range.comp hsize) hread)
    · exact Primrec.list_foldr
        (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
        (Primrec.const _)
        (hput.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    · beta_reduce
      congr 1
      apply List.ext_getElem
      · simp [hs]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        exact hr w i h2
    · simp only [encodek, Option.getD_some]
      induction w with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldr_cons, ih]
        exact hp x xs
  have seqData : ∀ a : Numbering,
      (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ w : Word, f (a.word w) = encode w ∧ g (encode w) = a.word w) →
      LocalOps a.word a.seq →
      ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ ws : List Word, f (a.seq ws) = encode ws ∧ g (encode ws) = a.seq ws := by
    rintro a ⟨fw, gw, hfw, hgw, hw⟩ ⟨put, size, read, hput, hsize, hread, hp, hs, hr⟩
    refine ⟨fun c => encode ((List.range (size c)).map
        (fun i => (decode (α := Word) (fw (read c i))).getD [])),
      fun n => ((decode (α := List Word) n).getD []).foldr
        (fun w s => put (gw (encode w)) s) (a.seq []), ?_, ?_, fun ws => ⟨?_, ?_⟩⟩
    · exact Primrec.encode.comp (Primrec.list_map (Primrec.list_range.comp hsize)
        (Primrec.option_getD.comp (Primrec.decode.comp (hfw.comp hread))
          (Primrec.const [])).to₂)
    · exact Primrec.list_foldr
        (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
        (Primrec.const _)
        (hput.comp (hgw.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)).to₂
    · beta_reduce
      congr 1
      apply List.ext_getElem
      · simp [hs]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [hr ws i h2, (hw _).1, encodek, Option.getD_some]
    · simp only [encodek, Option.getD_some]
      induction ws with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldr_cons, ih, (hw x).2]
        exact hp x xs
  have build : ∀ a : Numbering,
      (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ w : Word, f (a.word w) = encode w ∧ g (encode w) = a.word w) →
      (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
        ∀ ws : List Word, f (a.seq ws) = encode ws ∧ g (encode ws) = a.seq ws) →
      Reasonable a := by
    rintro a ⟨fw, gw, hfw, hgw, hw⟩ ⟨fs, gs, hfs, hgs, hsq⟩
    have D1 : Primrec (fun c => (decode (α := Word) (fw c)).getD []) :=
      Primrec.option_getD.comp (Primrec.decode.comp hfw) (Primrec.const [])
    have D2 : Primrec (fun c => (decode (α := List Word) (fs c)).getD []) :=
      Primrec.option_getD.comp (Primrec.decode.comp hfs) (Primrec.const [])
    refine ⟨⟨fun x c => gw (encode (x :: (decode (α := Word) (fw c)).getD [])),
      fun c => ((decode (α := Word) (fw c)).getD []).length,
      fun c i => ((decode (α := Word) (fw c)).getD []).getD i 0, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨fun l c => gs (encode (((decode (α := Word) (fw l)).getD []) ::
          (decode (α := List Word) (fs c)).getD [])),
      fun c => ((decode (α := List Word) (fs c)).getD []).length,
      fun c i => gw (encode (((decode (α := List Word) (fs c)).getD []).getD i [])),
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact (hgw.comp (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst (D1.comp Primrec.snd)))).to₂
    · exact Primrec.list_length.comp D1
    · exact ((Primrec.list_getD 0).comp (D1.comp Primrec.fst) Primrec.snd).to₂
    · intro x xs
      simp only [(hw xs).1, encodek, Option.getD_some, id]
      exact (hw (x :: xs)).2
    · intro xs
      simp [(hw xs).1, encodek]
    · intro xs i hi
      simp only [(hw xs).1, encodek, Option.getD_some, id]
      exact List.getD_eq_getElem _ _ hi
    · exact (hgs.comp (Primrec.encode.comp
        (Primrec.list_cons.comp (D1.comp Primrec.fst) (D2.comp Primrec.snd)))).to₂
    · exact Primrec.list_length.comp D2
    · exact (hgw.comp (Primrec.encode.comp
        ((Primrec.list_getD []).comp (D2.comp Primrec.fst) Primrec.snd))).to₂
    · intro x xs
      simp only [(hw x).1, (hsq xs).1, encodek, Option.getD_some]
      exact (hsq (x :: xs)).2
    · intro xs
      simp [(hsq xs).1, encodek]
    · intro xs i hi
      simp only [(hsq xs).1, encodek, Option.getD_some]
      rw [List.getD_eq_getElem _ _ hi, (hw _).2]
  have stdW : ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
      ∀ w : Word, f (standard.word w) = encode w ∧ g (encode w) = standard.word w :=
    ⟨id, id, Primrec.id, Primrec.id, fun _ => ⟨rfl, rfl⟩⟩
  have stdS : ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
      ∀ ws : List Word, f (standard.seq ws) = encode ws ∧ g (encode ws) = standard.seq ws :=
    ⟨id, id, Primrec.id, Primrec.id, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨build standard stdW stdS, fun a => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨i1, i2⟩ => ?_⟩, ?_⟩
  · have dw := wordData a h1
    exact ⟨toIso a.word dw, toIso a.seq (seqData a dw h2)⟩
  · exact build a (fromIso a.word i1) (fromIso a.seq i2)
  · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    obtain ⟨fw, gw, hfw, hgw, hw⟩ := wordData a ha1
    obtain ⟨fs, gs, hfs, hgs, hs⟩ := seqData a ⟨fw, gw, hfw, hgw, hw⟩ ha2
    obtain ⟨fw', gw', hfw', hgw', hw'⟩ := wordData b hb1
    obtain ⟨fs', gs', hfs', hgs', hs'⟩ := seqData b ⟨fw', gw', hfw', hgw', hw'⟩ hb2
    refine ⟨fun x y h => ?_, fun x y h => ?_, fun L => ⟨?_, ?_⟩⟩
    · have := congrArg fw h
      rw [(hw x).1, (hw y).1] at this
      exact encode_injective this
    · have := congrArg fs h
      rw [(hs x).1, (hs y).1] at this
      exact encode_injective this
    · exact isoGen L a.word b.word fw gw fw' gw' hfw hgw hfw' hgw' hw hw'
    · exact isoGen _ a.seq b.seq fs gs fs' gs' hfs hgs hfs' hgs' hs hs'
