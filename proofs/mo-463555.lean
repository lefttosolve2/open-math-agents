-- Upstream: statements/mo-463555.lean (declaration OMA.S_mo_463555.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_463555
import Mathlib

open OMA.S_mo_463555 Encodable Denumerable

namespace SB463555

abbrev E1 : List ℕ → ℕ := encode
abbrev D1 : ℕ → List ℕ := ofNat (List ℕ)
abbrev E2 : List (List ℕ) → ℕ := encode
abbrev D2 : ℕ → List (List ℕ) := ofNat (List (List ℕ))

lemma pE1 : Primrec E1 := Primrec.encode
lemma pD1 : Primrec D1 := Primrec.ofNat _
lemma pE2 : Primrec E2 := Primrec.encode
lemma pD2 : Primrec D2 := Primrec.ofNat _
lemma D1E1 (x : List ℕ) : D1 (E1 x) = x := ofNat_encode x
lemma D2E2 (x : List (List ℕ)) : D2 (E2 x) = x := ofNat_encode x

lemma isoOn_of {α : Type} (s : Set α) (a b : α → ℕ) (f g : ℕ → ℕ) (hf : Primrec f)
    (hg : Primrec g) (h : ∀ x, f (a x) = b x ∧ g (b x) = a x) : IsoOn s a b := by
  have hl : Set.LeftInvOn g f (a '' s) := by
    rintro _ ⟨x, -, rfl⟩
    rw [(h x).1, (h x).2]
  have hr : Set.RightInvOn g f (b '' s) := by
    rintro _ ⟨x, -, rfl⟩
    rw [(h x).2, (h x).1]
  refine ⟨f, g, hf, hg, fun x _ => h x, ⟨?_, hl.injOn, ?_⟩, hl, hr⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h x).1.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x, hx, rfl⟩, (h x).1⟩

lemma word_iso (w : Word → ℕ) (h : LocalOps id w) :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ x, f (w x) = E1 x ∧ g (E1 x) = w x := by
  obtain ⟨put, size, read, hp, hs, hr, hput, hsize, hread⟩ := h
  refine ⟨fun c => E1 ((List.range (size c)).map (read c)), fun n => (D1 n).foldr put (w []),
    pE1.comp (Primrec.list_map (Primrec.list_range.comp hs) hr),
    Primrec.list_foldr pD1 (Primrec.const _)
      (hp.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂,
    fun xs => ⟨?_, ?_⟩⟩
  · show E1 _ = E1 xs
    congr 1
    apply List.ext_getElem
    · simp [hsize]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hread xs i (by simpa [hsize] using h1)
  · show (D1 (E1 xs)).foldr put (w []) = w xs
    rw [D1E1]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih]; exact hput x xs

lemma seq_iso (w : Word → ℕ) (sq : List Word → ℕ) (f1 g1 : ℕ → ℕ) (hf1 : Primrec f1)
    (hg1 : Primrec g1) (h1 : ∀ x, f1 (w x) = E1 x ∧ g1 (E1 x) = w x) (h : LocalOps w sq) :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ x, f (sq x) = E2 x ∧ g (E2 x) = sq x := by
  obtain ⟨put, size, read, hp, hs, hr, hput, hsize, hread⟩ := h
  refine ⟨fun c => E2 ((List.range (size c)).map (fun i => D1 (f1 (read c i)))),
    fun n => (D2 n).foldr (fun xs acc => put (g1 (E1 xs)) acc) (sq []),
    pE2.comp (Primrec.list_map (Primrec.list_range.comp hs) (pD1.comp (hf1.comp hr))),
    Primrec.list_foldr pD2 (Primrec.const _)
      (hp.comp (hg1.comp (pE1.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂,
    fun xs => ⟨?_, ?_⟩⟩
  · show E2 _ = E2 xs
    congr 1
    apply List.ext_getElem
    · simp [hsize]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [hread xs i (by simpa [hsize] using hi1), (h1 _).1, D1E1]
  · show (D2 (E2 xs)).foldr (fun xs acc => put (g1 (E1 xs)) acc) (sq []) = sq xs
    rw [D2E2]
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih, (h1 x).2]; exact hput x xs

lemma specs (a : Numbering) (h : Reasonable a) :
    (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ x, f (a.word x) = E1 x ∧ g (E1 x) = a.word x) ∧
    (∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ x, f (a.seq x) = E2 x ∧ g (E2 x) = a.seq x) := by
  obtain ⟨f1, g1, hf1, hg1, h1⟩ := word_iso a.word h.1
  exact ⟨⟨f1, g1, hf1, hg1, h1⟩, seq_iso a.word a.seq f1 g1 hf1 hg1 h1 h.2⟩

lemma std : Reasonable standard := by
  refine ⟨⟨fun x c => E1 (x :: D1 c), fun c => (D1 c).length, fun c i => (D1 c).getD i 0,
    pE1.comp (Primrec.list_cons.comp Primrec.fst (pD1.comp Primrec.snd)),
    Primrec.list_length.comp pD1,
    (Primrec.list_getD 0).comp (pD1.comp Primrec.fst) Primrec.snd, ?_, ?_, ?_⟩,
    ⟨fun v c => E2 (D1 v :: D2 c), fun c => (D2 c).length, fun c i => E1 ((D2 c).getD i []),
    pE2.comp (Primrec.list_cons.comp (pD1.comp Primrec.fst) (pD2.comp Primrec.snd)),
    Primrec.list_length.comp pD2,
    pE1.comp ((Primrec.list_getD []).comp (pD2.comp Primrec.fst) Primrec.snd), ?_, ?_, ?_⟩⟩
  · intro x xs
    show E1 (x :: D1 (E1 xs)) = E1 (x :: xs)
    rw [D1E1]
  · intro xs
    show (D1 (E1 xs)).length = xs.length
    rw [D1E1]
  · intro xs i hi
    show (D1 (E1 xs)).getD i 0 = xs[i]
    rw [D1E1]
    simp [hi]
  · intro x xs
    show E2 (D1 (E1 x) :: D2 (E2 xs)) = E2 (x :: xs)
    rw [D1E1, D2E2]
  · intro xs
    show (D2 (E2 xs)).length = xs.length
    rw [D2E2]
  · intro xs i hi
    show E1 ((D2 (E2 xs)).getD i []) = E1 xs[i]
    rw [D2E2]
    simp [hi]

lemma of_iso (a : Numbering) (hw : IsoOn Set.univ a.word standard.word)
    (hs : IsoOn Set.univ a.seq standard.seq) : Reasonable a := by
  obtain ⟨f1, g1, hf1, hg1, h1, -⟩ := hw
  obtain ⟨f2, g2, hf2, hg2, h2, -⟩ := hs
  have e1 : ∀ x, f1 (a.word x) = E1 x ∧ g1 (E1 x) = a.word x := fun x => h1 x trivial
  have e2 : ∀ x, f2 (a.seq x) = E2 x ∧ g2 (E2 x) = a.seq x := fun x => h2 x trivial
  refine ⟨⟨fun x c => g1 (E1 (x :: D1 (f1 c))), fun c => (D1 (f1 c)).length,
    fun c i => (D1 (f1 c)).getD i 0,
    hg1.comp (pE1.comp (Primrec.list_cons.comp Primrec.fst (pD1.comp (hf1.comp Primrec.snd)))),
    Primrec.list_length.comp (pD1.comp hf1),
    (Primrec.list_getD 0).comp (pD1.comp (hf1.comp Primrec.fst)) Primrec.snd, ?_, ?_, ?_⟩,
    ⟨fun v c => g2 (E2 (D1 (f1 v) :: D2 (f2 c))), fun c => (D2 (f2 c)).length,
    fun c i => g1 (E1 ((D2 (f2 c)).getD i [])),
    hg2.comp (pE2.comp (Primrec.list_cons.comp (pD1.comp (hf1.comp Primrec.fst))
      (pD2.comp (hf2.comp Primrec.snd)))),
    Primrec.list_length.comp (pD2.comp hf2),
    hg1.comp (pE1.comp ((Primrec.list_getD []).comp (pD2.comp (hf2.comp Primrec.fst))
      Primrec.snd)), ?_, ?_, ?_⟩⟩
  · intro x xs
    show g1 (E1 (x :: D1 (f1 (a.word xs)))) = a.word (x :: xs)
    rw [(e1 xs).1, D1E1, (e1 _).2]
  · intro xs
    show (D1 (f1 (a.word xs))).length = xs.length
    rw [(e1 xs).1, D1E1]
  · intro xs i hi
    show (D1 (f1 (a.word xs))).getD i 0 = xs[i]
    rw [(e1 xs).1, D1E1]
    simp [hi]
  · intro x xs
    show g2 (E2 (D1 (f1 (a.word x)) :: D2 (f2 (a.seq xs)))) = a.seq (x :: xs)
    rw [(e1 x).1, (e2 xs).1, D1E1, D2E2, (e2 _).2]
  · intro xs
    show (D2 (f2 (a.seq xs))).length = xs.length
    rw [(e2 xs).1, D2E2]
  · intro xs i hi
    show g1 (E1 ((D2 (f2 (a.seq xs))).getD i [])) = a.word xs[i]
    rw [(e2 xs).1, D2E2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (e1 _).2

end SB463555

open SB463555

theorem OMA.solution : type_of% @OMA.S_mo_463555.main := by
  refine ⟨std, fun a => ⟨fun h => ?_, fun h => of_iso a h.1 h.2⟩, fun a b ha hb => ?_⟩
  · obtain ⟨⟨f1, g1, hf1, hg1, h1⟩, ⟨f2, g2, hf2, hg2, h2⟩⟩ := specs a h
    exact ⟨isoOn_of _ _ _ f1 g1 hf1 hg1 h1, isoOn_of _ _ _ f2 g2 hf2 hg2 h2⟩
  · obtain ⟨⟨f1, g1, hf1, hg1, h1⟩, ⟨f2, g2, hf2, hg2, h2⟩⟩ := specs a ha
    obtain ⟨⟨k1, l1, hk1, hl1, j1⟩, ⟨k2, l2, hk2, hl2, j2⟩⟩ := specs b hb
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun L => ⟨?_, ?_⟩⟩
    · have := congrArg f1 hxy
      rw [(h1 x).1, (h1 y).1] at this
      exact encode_injective this
    · have := congrArg f2 hxy
      rw [(h2 x).1, (h2 y).1] at this
      exact encode_injective this
    · exact isoOn_of L a.word b.word (fun n => l1 (f1 n)) (fun n => g1 (k1 n))
        (hl1.comp hf1) (hg1.comp hk1)
        (fun x => ⟨by rw [(h1 x).1, (j1 x).2], by rw [(j1 x).1, (h1 x).2]⟩)
    · exact isoOn_of _ a.seq b.seq (fun n => l2 (f2 n)) (fun n => g2 (k2 n))
        (hl2.comp hf2) (hg2.comp hk2)
        (fun x => ⟨by rw [(h2 x).1, (j2 x).2], by rw [(j2 x).1, (h2 x).2]⟩)
