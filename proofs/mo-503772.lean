import OMAStatements.S_mo_503772
import Mathlib

open OMA.S_mo_503772

namespace OMA.P_mo_503772

def frontTuple {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) : IncTuple O k where
  val i := t.val i.castSucc
  strictMono i j h := t.strictMono i.castSucc j.castSucc h

def append {K : Type} {O : StrictLinOrder K} {k : Nat}
    (a : K) (t : IncTuple O k) (h : TupleBelow a t) : IncTuple O (k+1) where
  val i := if hi : i.val < k then t.val ⟨i.val, hi⟩ else a
  strictMono i j hij := by
    have hi : i.val < k := by omega
    simp only [dif_pos hi]
    split
    next hj => exact t.strictMono _ _ hij
    next hj => exact h _

lemma belowLast {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) : TupleBelow (t.val (Fin.last k)) (frontTuple t) :=
  fun i => t.strictMono i.castSucc (Fin.last k) i.isLt

lemma append_frontTuple {K : Type} {O : StrictLinOrder K} {k : Nat}
    (t : IncTuple O (k+1)) :
    append (t.val (Fin.last k)) (frontTuple t) (belowLast t) = t := by
  cases t with
  | mk v hv =>
    simp only [append, frontTuple, IncTuple.mk.injEq]
    funext i
    dsimp
    split
    next hi => rfl
    next hi =>
      apply congrArg v
      apply Fin.ext
      change k = i.val
      omega

def fromColor {K : Type} {O : StrictLinOrder K} {k : Nat}
    (c : IncTuple O (k+1) -> Bool) : LocalList O k :=
  fun a t h => c (append a t h)

lemma getCoherence {K : Type} {O : StrictLinOrder K} {k : Nat}
    {J : (K -> Prop) -> Prop} {A : K -> Prop}
    (c : IncTuple O (k+1) -> Bool)
    (h : IdealPos (listIdeal O k J) A) :
    ∃ b, IdealPos J (coherenceSet A (fromColor c) b) := by
  classical
  by_contra hn
  apply h
  refine ⟨fromColor c, ?_⟩
  intro b
  by_contra hb
  exact hn ⟨b, hb⟩

lemma liftColor {K : Type} {O : StrictLinOrder K} {k : Nat}
    {A D : K -> Prop} {c : IncTuple O (k+1) -> Bool}
    {b : IncTuple O k -> Bool}
    (hs : Sub D (coherenceSet A (fromColor c) b))
    (t : IncTuple O (k+1)) (ht : TupleIn D t) :
    b (frontTuple t) = c t := by
  have hh := (hs _ (ht (Fin.last k))).2 (frontTuple t) (belowLast t)
  simpa [fromColor, append_frontTuple] using hh

lemma minBase {K : Type} (O : StrictLinOrder K) (I : Ideal K)
    (A : K -> Prop) (h : IdealPos (colMinIdeal O I.mem) A) :
    HasMinCoordProp O I.mem 1 A := by
  classical
  intro c
  by_contra hn
  apply h
  refine ⟨c, ?_⟩
  intro B hs hd
  by_contra hb
  exact hn ⟨B, hs, hb, hd⟩

lemma homBase {K : Type} (O : StrictLinOrder K) (I : Ideal K)
    (A : K -> Prop) (h : IdealPos (homIdeal O 2 I.mem) A) :
    HasHomProp O I.mem 1 A := by
  classical
  intro c
  by_contra hn
  apply h
  refine ⟨c, ?_⟩
  intro B i hs hd
  by_contra hb
  exact hn ⟨B, i, hs, hb, hd⟩

lemma minIter {K : Type} (O : StrictLinOrder K) (I : Ideal K)
    (m : Nat) (A : K -> Prop) (h : IdealPos (iterMinIdeal O I.mem (m+1)) A) :
    HasMinCoordProp O I.mem (m+1) A := by
  induction m generalizing A with
  | zero => exact minBase O I A h
  | succ m ih =>
    intro c
    obtain ⟨b, hb⟩ := getCoherence c h
    obtain ⟨D, hs, hp, g, hg⟩ := ih _ hb b
    refine ⟨D, fun x hx => (hs x hx).1, hp, g, ?_⟩
    intro t ht
    rw [← liftColor hs t ht]
    exact hg (frontTuple t) (fun i => ht i.castSucc)

lemma homIter {K : Type} (O : StrictLinOrder K) (I : Ideal K)
    (m : Nat) (A : K -> Prop) (h : IdealPos (iterHomIdeal O I.mem (m+1)) A) :
    HasHomProp O I.mem (m+1) A := by
  induction m generalizing A with
  | zero => exact homBase O I A h
  | succ m ih =>
    intro c
    obtain ⟨b, hb⟩ := getCoherence c h
    obtain ⟨D, i, hs, hp, hg⟩ := ih _ hb b
    refine ⟨D, i, fun x hx => (hs x hx).1, hp, ?_⟩
    intro t ht
    rw [← liftColor hs t ht]
    exact hg (frontTuple t) (fun j => ht j.castSucc)

lemma homToMin {K : Type} {O : StrictLinOrder K} {I : (K -> Prop) -> Prop}
    {n : Nat} {A : K -> Prop} (h : HasHomProp O I n A) : HasMinCoordProp O I n A := by
  intro c
  obtain ⟨D, i, hs, hp, hc⟩ := h c
  exact ⟨D, hs, hp, fun _ => i, hc⟩

def shiftTriple (a : Nat) : IncTuple natOrder 3 where
  val i := a + i.val
  strictMono i j h := by change a + i.val < a + j.val; omega

def scaledPair (a : Nat) (ha : 0 < a) : IncTuple natOrder 2 where
  val i := i.val * a
  strictMono i j h := by
    change i.val * a < j.val * a
    exact Nat.mul_lt_mul_of_pos_right h ha

end OMA.P_mo_503772

open OMA.P_mo_503772

theorem OMA.solution : type_of% @OMA.S_mo_503772.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K O I A h
    exact ⟨⟨fun _ => false, fun B hs _ => I.downward A B hs h⟩,
      fun k => ⟨fun _ => false, fun B _ hs _ => I.downward A B hs h⟩,
      fun k => ⟨fun _ _ _ => false, fun b => I.downward A _ (fun x hx => hx.1) h⟩⟩
  · intro K O I J h
    refine ⟨?_, ?_, ?_⟩
    · intro A ⟨f, hf⟩
      exact ⟨f, fun B hs hd => h _ (hf B hs hd)⟩
    · intro k A ⟨f, hf⟩
      exact ⟨f, fun B i hs hd => h _ (hf B i hs hd)⟩
    · intro k A ⟨L, hL⟩
      exact ⟨L, fun b => h _ (hL b)⟩
  · intro K O I A B hs
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨f, hf⟩
      exact ⟨f, fun C hc hd => hf C (fun x hx => hs x (hc x hx)) hd⟩
    · intro k ⟨f, hf⟩
      exact ⟨f, fun C i hc hd => hf C i (fun x hx => hs x (hc x hx)) hd⟩
    · intro k ⟨L, hL⟩
      exact ⟨L, fun b => I.downward _ _ (fun x hx => ⟨hs x hx.1, hx.2⟩) (hL b)⟩
  · intro K O I h
    have hh := homIter O I 1 (fun _ => True) h
    exact ⟨hh, homToMin hh⟩
  · intro K O I n A hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact minIter O I m A h
  · intro K O I n A hn h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := homIter O I m A h
    exact ⟨hh, homToMin hh⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨N, hN⟩ := h
      have he : evenSet (2 * (N+1)) := by unfold evenSet; omega
      have := hN _ he
      omega
    · intro i h
      have h0 := h (shiftTriple 0) (fun _ => trivial)
      have h1 := h (shiftTriple 1) (fun _ => trivial)
      change true = i at h0
      change false = i at h1
      rw [← h0] at h1
      contradiction
    · intro t ht
      exact decide_eq_true (ht ⟨0, by decide⟩)
    · intro ⟨g, hg⟩
      have h1 := hg (scaledPair 1 (by decide)) (fun _ => trivial)
      have h2 := hg (scaledPair 2 (by decide)) (fun _ => trivial)
      change false = g 0 at h1
      change true = g 0 at h2
      rw [← h1] at h2
      contradiction
    · intro t ht
      exact decide_eq_true (ht ⟨1, by decide⟩)
