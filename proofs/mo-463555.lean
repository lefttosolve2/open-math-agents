import OMAStatements.S_mo_463555

open OMA.S_mo_463555

namespace Coding

variable {α : Type} [Primcodable α]

def Effective (a : α → ℕ) : Prop :=
  Primrec a ∧ ∃ d : ℕ → α, Primrec d ∧ Function.LeftInverse d a

lemma tokens : Effective (id : ℕ → ℕ) :=
  ⟨Primrec.id, id, Primrec.id, fun _ => rfl⟩

lemma reference [Inhabited α] : Effective (Encodable.encode : α → ℕ) := by
  refine ⟨Primrec.encode, fun n => (Encodable.decode (α := α) n).getD default,
    Primrec.option_getD.comp Primrec.decode (Primrec.const _), ?_⟩
  intro x
  simp [Encodable.encodek]

/-- Rebuild codes by folding prepend. Decode by reading exactly the valid indices. -/
lemma liftList {a : α → ℕ} {b : List α → ℕ} (ha : Effective a)
    (ops : LocalOps a b) : Effective b := by
  obtain ⟨pa, d, pd, hd⟩ := ha
  obtain ⟨put, size, read, pp, ps, pr, hp, hs, hr⟩ := ops
  constructor
  · have step : Primrec₂ (fun (_ : List α) (p : α × ℕ) => put (a p.1) p.2) :=
      Primrec.to₂ (pp.comp (pa.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
    refine (Primrec.list_foldr Primrec.id (Primrec.const (b [])) step).of_eq ?_
    intro xs
    change xs.foldr (fun x n => put (a x) n) (b []) = b xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih, hp]
  · have readOne : Primrec₂ (fun n i => d (read n i)) :=
      Primrec.to₂ (pd.comp (pr.comp Primrec.fst Primrec.snd))
    refine ⟨_, Primrec.list_map (Primrec.list_range.comp ps) readOne, ?_⟩
    intro xs
    change (List.range (size (b xs))).map (fun i => d (read (b xs) i)) = xs
    rw [hs]
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp only [List.getElem_map, List.getElem_range, hr xs i hi, hd (xs[i])]

lemma operations [Inhabited α] {a : α → ℕ} {b : List α → ℕ}
    (ha : Effective a) (hb : Effective b) : LocalOps a b := by
  obtain ⟨pa, d, pd, hd⟩ := ha
  obtain ⟨pb, e, pe, he⟩ := hb
  refine ⟨fun n m => b (d n :: e m), fun n => (e n).length,
    fun n i => a ((e n).getD i default),
    Primrec.to₂ (pb.comp (Primrec.list_cons.comp (pd.comp Primrec.fst)
      (pe.comp Primrec.snd))), Primrec.list_length.comp pe,
    Primrec.to₂ (pa.comp ((Primrec.list_getD default).comp (pe.comp Primrec.fst)
      Primrec.snd)), ?_, ?_, ?_⟩
  · intro x xs
    simp only [hd x, he xs]
  · intro xs
    simp only [he xs]
  · intro xs i hi
    simp only [he xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

lemma characterize (a : Numbering) :
    Reasonable a ↔ Effective a.word ∧ Effective a.seq := by
  constructor
  · rintro ⟨hw, hs⟩
    have h := liftList tokens hw
    exact ⟨h, liftList h hs⟩
  · rintro ⟨hw, hs⟩
    exact ⟨operations tokens hw, operations hw hs⟩

lemma transport {a b : α → ℕ} (h : IsoOn Set.univ a b) (hb : Effective b) :
    Effective a := by
  obtain ⟨f, g, pf, pg, ht, _, _⟩ := h
  obtain ⟨pb, d, pd, hd⟩ := hb
  refine ⟨(pg.comp pb).of_eq (fun x => (ht x trivial).2), _, pd.comp pf, ?_⟩
  intro x
  exact congrArg d (ht x trivial).1 |>.trans (hd x)

lemma compareCodes {a b : α → ℕ} (ha : Effective a) (hb : Effective b)
    (s : Set α) : IsoOn s a b := by
  obtain ⟨pa, d, pd, hd⟩ := ha
  obtain ⟨pb, e, pe, he⟩ := hb
  let f := fun n => b (d n)
  let g := fun n => a (e n)
  have hf (x : α) : f (a x) = b x := congrArg b (hd x)
  have hg (x : α) : g (b x) = a x := congrArg a (he x)
  have inv : Set.InvOn g f (a '' s) (b '' s) := by
    constructor
    · rintro _ ⟨x, _, rfl⟩
      rw [hf, hg]
    · rintro _ ⟨x, _, rfl⟩
      rw [hg, hf]
  refine ⟨f, g, pb.comp pd, pa.comp pe, fun x _ => ⟨hf x, hg x⟩,
    inv.bijOn ?_ ?_, inv⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hf x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hg x).symm⟩

lemma injective {a : α → ℕ} (ha : Effective a) : Function.Injective a := by
  obtain ⟨_, _, _, h⟩ := ha
  exact h.injective

end Coding

open Coding

theorem OMA.solution : type_of% @OMA.S_mo_463555.main := by
  have w : Effective standard.word := reference
  have s : Effective standard.seq := reference
  refine ⟨(characterize standard).mpr ⟨w, s⟩, ?_, ?_⟩
  · intro a
    rw [characterize]
    exact ⟨fun h => ⟨compareCodes h.1 w _, compareCodes h.2 s _⟩,
      fun h => ⟨transport h.1 w, transport h.2 s⟩⟩
  · intro a b ha hb
    obtain ⟨aw, asq⟩ := (characterize a).mp ha
    obtain ⟨bw, bsq⟩ := (characterize b).mp hb
    exact ⟨Coding.injective aw, Coding.injective asq,
      fun _ => ⟨compareCodes aw bw _, compareCodes asq bsq _⟩⟩
