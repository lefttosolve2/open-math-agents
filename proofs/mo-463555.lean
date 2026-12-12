import OMAStatements.S_mo_463555
import Mathlib

-- Problem: mo-463555
-- Upstream: https://mathoverflow.net/questions/463555
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_463555

open OMA.S_mo_463555

private def decodeOr {α : Type} [Encodable α] (fallback : α) (n : ℕ) : α :=
  (Encodable.decode n).getD fallback

private theorem primrec_decodeOr {α : Type} [Primcodable α] (fallback : α) :
    Primrec (decodeOr fallback) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const fallback)

private theorem standardOps (α : Type) [Primcodable α] [Inhabited α] :
    LocalOps (Encodable.encode : α → ℕ) (Encodable.encode : List α → ℕ) := by
  refine ⟨fun n m => Encodable.encode (decodeOr (default : α) n :: decodeOr [] m),
    fun n => (decodeOr ([] : List α) n).length,
    fun n i => Encodable.encode ((decodeOr ([] : List α) n).getD i default),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Primrec.encode.comp₂ (Primrec.list_cons.comp₂
      ((primrec_decodeOr (default : α)).comp₂ Primrec₂.left)
      ((primrec_decodeOr ([] : List α)).comp₂ Primrec₂.right))
  · exact Primrec.list_length.comp (primrec_decodeOr ([] : List α))
  · exact Primrec.encode.comp₂ ((Primrec.list_getD (default : α)).comp₂
      ((primrec_decodeOr ([] : List α)).comp₂ Primrec₂.left) Primrec₂.right)
  · intro x xs
    simp [decodeOr, Encodable.encodek]
  · intro xs
    simp [decodeOr, Encodable.encodek]
  · intro xs i hi
    simp only [decodeOr, Encodable.encodek, Option.getD_some,
      List.getD_eq_getElem xs default hi]

private theorem standardReasonable : Reasonable standard :=
  ⟨standardOps ℕ, standardOps Word⟩

private theorem translate {α : Type} {lettersA lettersB : α → ℕ}
    {codeA codeB : List α → ℕ} (a : LocalOps lettersA codeA) (b : LocalOps lettersB codeB)
    {f : ℕ → ℕ} (hf : Primrec f) (h : ∀ x, f (lettersA x) = lettersB x) :
    ∃ t : ℕ → ℕ, Primrec t ∧ ∀ xs, t (codeA xs) = codeB xs := by
  obtain ⟨_, size, read, _, hsize, hread, _, size_eq, read_eq⟩ := a
  obtain ⟨put, _, _, hput, _, _, put_eq, _, _⟩ := b
  let t (n : ℕ) :=
    (List.range (size n)).foldr (fun i acc => put (f (read n i)) acc) (codeB [])
  refine ⟨t, ?_, ?_⟩
  · exact Primrec.list_foldr (Primrec.list_range.comp hsize) (Primrec.const _)
      (Primrec.to₂ (hput.comp
        (hf.comp (hread.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)))
  · intro xs
    have read_all :
        (List.range (size (codeA xs))).map (fun i => f (read (codeA xs) i)) =
          xs.map lettersB := by
      rw [size_eq]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < xs.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        rw [read_eq xs i hi', h]
    have fold_codes (ys : List α) :
        (ys.map lettersB).foldr put (codeB []) = codeB ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, List.foldr_cons, ih, put_eq]
    calc
      t (codeA xs) = (xs.map lettersB).foldr put (codeB []) := by
        simpa only [List.foldr_map, t] using
          congrArg (fun ys => ys.foldr put (codeB [])) read_all
      _ = codeB xs := fold_codes xs

private theorem transport {α : Type} {lettersA lettersB : α → ℕ}
    {codeA codeB : List α → ℕ} (a : LocalOps lettersA codeA)
    {f g F G : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) (hF : Primrec F) (hG : Primrec G)
    (toLetters : ∀ x, f (lettersA x) = lettersB x)
    (fromLetters : ∀ x, g (lettersB x) = lettersA x)
    (toCodes : ∀ xs, F (codeA xs) = codeB xs)
    (fromCodes : ∀ xs, G (codeB xs) = codeA xs) :
    LocalOps lettersB codeB := by
  obtain ⟨put, size, read, hput, hsize, hread, put_eq, size_eq, read_eq⟩ := a
  refine ⟨fun x n => F (put (g x) (G n)), fun n => size (G n), fun n i => f (read (G n) i),
    hF.comp₂ (hput.comp₂ (hg.comp₂ Primrec₂.left) (hG.comp₂ Primrec₂.right)),
    hsize.comp hG, hf.comp₂ (hread.comp₂ (hG.comp₂ Primrec₂.left) Primrec₂.right),
    ?_, ?_, ?_⟩
  · intro x xs
    dsimp only
    rw [fromLetters, fromCodes, put_eq, toCodes]
  · intro xs
    dsimp only
    rw [fromCodes, size_eq]
  · intro xs i hi
    dsimp only
    rw [fromCodes, read_eq xs i hi, toLetters]

private theorem isoFromTranslations {α : Type} (s : Set α) {a b : α → ℕ}
    {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (toCode : ∀ x, f (a x) = b x) (fromCode : ∀ x, g (b x) = a x) :
    IsoOn s a b := by
  refine ⟨f, g, hf, hg, fun x _ => ⟨toCode x, fromCode x⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (toCode x).symm⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ eq
    simpa only [toCode, fromCode] using congrArg g eq
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x, hx, rfl⟩, toCode x⟩
  · rintro _ ⟨x, _, rfl⟩
    rw [toCode, fromCode]
  · rintro _ ⟨x, _, rfl⟩
    rw [fromCode, toCode]

private theorem compareNumberings {a b : Numbering} (ha : Reasonable a) (hb : Reasonable b) :
    (∀ L : Set Word, IsoOn L a.word b.word) ∧ (∀ S : Set (List Word), IsoOn S a.seq b.seq) := by
  obtain ⟨f, hf, hwf⟩ := translate ha.1 hb.1 Primrec.id (fun _ => rfl)
  obtain ⟨g, hg, hwg⟩ := translate hb.1 ha.1 Primrec.id (fun _ => rfl)
  obtain ⟨F, hF, hsf⟩ := translate ha.2 hb.2 hf hwf
  obtain ⟨G, hG, hsg⟩ := translate hb.2 ha.2 hg hwg
  exact ⟨fun L => isoFromTranslations L hf hg hwf hwg,
    fun S => isoFromTranslations S hF hG hsf hsg⟩

private theorem reasonableOfIso {a : Numbering}
    (hw : IsoOn Set.univ a.word standard.word) (hs : IsoOn Set.univ a.seq standard.seq) :
    Reasonable a := by
  obtain ⟨f, g, hf, hg, hw, _, _⟩ := hw
  obtain ⟨F, G, hF, hG, hs, _, _⟩ := hs
  have hwf x := (hw x (Set.mem_univ x)).1
  have hwg x := (hw x (Set.mem_univ x)).2
  have hsf xs := (hs xs (Set.mem_univ xs)).1
  have hsg xs := (hs xs (Set.mem_univ xs)).2
  exact ⟨transport standardReasonable.1 Primrec.id Primrec.id hg hf
      (fun _ => rfl) (fun _ => rfl) hwg hwf,
    transport standardReasonable.2 hg hf hG hF hwg hwf hsg hsf⟩

private theorem injectiveOfTranslation {α : Type} [Encodable α] {a : α → ℕ}
    (h : IsoOn Set.univ a Encodable.encode) : Function.Injective a := by
  obtain ⟨f, _, _, _, h, _, _⟩ := h
  intro x y eq
  apply Encodable.encode_injective
  simpa only [(h x (Set.mem_univ x)).1, (h y (Set.mem_univ y)).1] using congrArg f eq

end OMA.Aux_mo_463555

open OMA.S_mo_463555 OMA.Aux_mo_463555 in
theorem OMA.solution : type_of% @OMA.S_mo_463555.main := by
  refine ⟨standardReasonable, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨hw, hs⟩ := compareNumberings ha standardReasonable
      exact ⟨hw Set.univ, hs Set.univ⟩
    · rintro ⟨hw, hs⟩
      exact reasonableOfIso hw hs
  · intro a b ha hb
    obtain ⟨hwa, hsa⟩ := compareNumberings ha standardReasonable
    obtain ⟨hw, hs⟩ := compareNumberings ha hb
    exact ⟨injectiveOfTranslation (hwa Set.univ), injectiveOfTranslation (hsa Set.univ),
      fun L => ⟨hw L, hs _⟩⟩
