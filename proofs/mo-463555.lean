import OMAStatements.S_mo_463555

open OMA.S_mo_463555

namespace OMA.P_mo_463555

theorem standardOps {α : Type} [Primcodable α] [Inhabited α] :
    LocalOps (Encodable.encode : α → ℕ) (Encodable.encode : List α → ℕ) := by
  let unpack (n : ℕ) : List α := (Encodable.decode n).getD []
  have hu : Primrec unpack :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  refine ⟨fun n m => (Nat.pair n m).succ, fun n => (unpack n).length,
    fun n i => Encodable.encode (List.getD (unpack n) i default), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Primrec.succ.comp₂ Primrec₂.natPair
  · exact Primrec.list_length.comp hu
  · exact Primrec.encode.comp₂ ((Primrec.list_getD default).comp₂ (hu.comp₂ Primrec₂.left) Primrec₂.right)
  · intro x xs
    rfl
  · intro xs
    simp [unpack]
  · intro xs i hi
    simp [unpack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem translate {α : Type} {a b : α → ℕ} {A B : List α → ℕ}
    (ha : LocalOps a A) (hb : LocalOps b B)
    {f : ℕ → ℕ} (hf : Primrec f) (he : ∀ x, f (a x) = b x) :
    ∃ F : ℕ → ℕ, Primrec F ∧ ∀ xs, F (A xs) = B xs := by
  obtain ⟨_, size, read, _, hsize, hread, _, esize, eread⟩ := ha
  obtain ⟨put, _, _, hput, _, _, eput, _, _⟩ := hb
  let letters (n : ℕ) := (List.range (size n)).map fun i => f (read n i)
  have hl : Primrec letters :=
    Primrec.list_map (Primrec.list_range.comp hsize) (hf.comp₂ hread)
  refine ⟨fun n => (letters n).foldr put (B []),
    Primrec.list_foldr hl (Primrec.const _) ((Primrec₂.uncurry.mpr hput).comp Primrec.snd).to₂, ?_⟩
  have hletters (xs : List α) : letters (A xs) = xs.map b := by
    apply List.ext_getElem
    · simp [letters, esize]
    · intro i hi hj
      simp [letters, esize, eread xs i (by simpa using hj), he]
  intro xs
  dsimp only
  rw [hletters]
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons, List.foldr_cons, ih] using eput x xs

theorem mkIso {α : Type} {a b : α → ℕ} (s : Set α)
    {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    (ef : ∀ x, f (a x) = b x) (eg : ∀ x, g (b x) = a x) :
    IsoOn s a b := by
  have hl : Set.LeftInvOn g f (a '' s) := by
    rintro _ ⟨x, _, rfl⟩
    rw [ef, eg]
  have hr : Set.RightInvOn g f (b '' s) := by
    rintro _ ⟨x, _, rfl⟩
    rw [eg, ef]
  refine ⟨f, g, hf, hg, fun x _ => ⟨ef x, eg x⟩, ⟨?_, ?_, ?_⟩, ⟨hl, hr⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (ef x).symm⟩
  · intro m hm n hn h
    rw [← hl hm, ← hl hn, h]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x, hx, rfl⟩, ef x⟩

theorem both {a b : Numbering} (ha : Reasonable a) (hb : Reasonable b) :
    (∀ s, IsoOn s a.word b.word) ∧ (∀ s, IsoOn s a.seq b.seq) := by
  obtain ⟨f, hf, ef⟩ := translate ha.1 hb.1 Primrec.id (fun _ => rfl)
  obtain ⟨g, hg, eg⟩ := translate hb.1 ha.1 Primrec.id (fun _ => rfl)
  obtain ⟨F, hF, eF⟩ := translate ha.2 hb.2 hf ef
  obtain ⟨G, hG, eG⟩ := translate hb.2 ha.2 hg eg
  exact ⟨fun s => mkIso s hf hg ef eg, fun s => mkIso s hF hG eF eG⟩

theorem transfer {α : Type} {a b : α → ℕ} {A B : List α → ℕ}
    (hb : LocalOps b B) {f g F G : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hF : Primrec F) (hG : Primrec G)
    (ef : ∀ x, f (a x) = b x) (eg : ∀ x, g (b x) = a x)
    (eF : ∀ xs, F (A xs) = B xs) (eG : ∀ xs, G (B xs) = A xs) :
    LocalOps a A := by
  obtain ⟨put, size, read, hput, hsize, hread, eput, esize, eread⟩ := hb
  refine ⟨fun n m => G (put (f n) (F m)), fun n => size (F n),
    fun n i => g (read (F n) i), ?_, hsize.comp hF, ?_, ?_, ?_, ?_⟩
  · exact (hG.comp (hput.comp (hf.comp Primrec.fst) (hF.comp Primrec.snd))).to₂
  · exact (hg.comp (hread.comp (hF.comp Primrec.fst) Primrec.snd)).to₂
  · intro x xs
    dsimp only
    rw [ef, eF, eput, eG]
  · intro xs
    dsimp only
    rw [eF, esize]
  · intro xs i hi
    dsimp only
    rw [eF, eread xs i hi, eg]

theorem std : Reasonable standard := by
  exact ⟨standardOps, standardOps⟩

theorem injectiveOfIso {α : Type} {a b : α → ℕ} (h : IsoOn Set.univ a b)
    (hb : Function.Injective b) : Function.Injective a := by
  obtain ⟨f, _, _, _, e, _, _⟩ := h
  intro x y hxy
  apply hb
  rw [← (e x (Set.mem_univ x)).1, ← (e y (Set.mem_univ y)).1, hxy]

end OMA.P_mo_463555

open OMA.P_mo_463555

theorem OMA.solution : type_of% @OMA.S_mo_463555.main := by
  refine ⟨std, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      exact ⟨(both ha std).1 _, (both ha std).2 _⟩
    · rintro ⟨hw, hs⟩
      obtain ⟨f, g, hf, hg, e, _, _⟩ := hw
      obtain ⟨F, G, hF, hG, E, _, _⟩ := hs
      have ef x := (e x (Set.mem_univ x)).1
      have eg x := (e x (Set.mem_univ x)).2
      have eF x := (E x (Set.mem_univ x)).1
      have eG x := (E x (Set.mem_univ x)).2
      exact ⟨transfer std.1 Primrec.id Primrec.id hf hg (fun _ => rfl) (fun _ => rfl) ef eg,
        transfer std.2 hf hg hF hG ef eg eF eG⟩
  · intro a b ha hb
    exact ⟨injectiveOfIso ((both ha std).1 _) Encodable.encode_injective,
      injectiveOfIso ((both ha std).2 _) Encodable.encode_injective,
      fun L => ⟨(both ha hb).1 L, (both ha hb).2 _⟩⟩
