import OMAStatements.S_mo_514521
import Mathlib

namespace MO514521L
open OMA.S_mo_514521

def tblA : ℕ := 3584230023724346459655695491878265813936666110703501098940112242917116415316435562306681559264549747441273193123208638962486439523335331090566769139030172955742607390349598597155415369972981350062459535799443660852521372841909624431382317961518153536145226554463122566219847652801586666091101131228225920429737126319239080637225341817568350103447329165344029170447421337257863034306019891936742107344385820265410829340372703068917334228615831033554563506479938569828157461971887353055910641884695183997875940154684905649807662250827268540066043313315361982783519129443119095755042029162543486038089382590547594567597410825292225251275518035625464109051753533535441992367316270808636882073129823827493430635658553979790256050694313252397214339170304
def tblB : ℕ := 389318955630601501841004651536437443638186863555887867976480546129856251593243917970193780988019952384355521842884336495915939603202728564273519264515960931609931487936977473247746970943204837615711732989378083393826159660793478186680951569167770367476851951420376207975261518685962117219486674606585269170447038202989513009103954648618430418909260410572495065319850721731674628344904587269298693538479279398659878613077857610312332856546213948913159557249458595338612716995881236735113010441197702726304768990601713249355152549671695604514377875892531758200445272731362476069677240543142853435995727971747690509762559

def b2n (b : Bool) : ℕ := if b then 1 else 0

def idx (p : Pos) : ℕ :=
  ((((p.mover.1.val * 5 + p.mover.2.val) * 5 + p.other.1.val) * 5 + p.other.2.val) * 2
    + b2n p.moverUsedSpecial) * 2 + b2n p.otherUsedSpecial

def inA (p : Pos) : Bool := Nat.testBit tblA (idx p)
def inB (p : Pos) : Bool := Nat.testBit tblB (idx p)

def five : List (ZMod 5) := [0, 1, 2, 3, 4]

lemma mem_five (x : ZMod 5) : x ∈ five := by
  revert x; decide

def attackList (p : Pos) : List Pos :=
  ([0, 1] : List (Fin 2)).flatMap fun i =>
    ([0, 1] : List (Fin 2)).filterMap fun j =>
      if hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 then
        some ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩
      else none

def specialList (p : Pos) : List Pos :=
  if p.moverUsedSpecial = false then
    five.flatMap fun c => five.filterMap fun d =>
      if c + d = p.mover.1 + p.mover.2 ∧
          ¬ ((c = p.mover.1 ∧ d = p.mover.2) ∨ (c = p.mover.2 ∧ d = p.mover.1)) then
        some ⟨p.other, (c, d), p.otherUsedSpecial, true⟩
      else none
  else []

def movesList (p : Pos) : List Pos := attackList p ++ specialList p

def overB (p : Pos) : Bool := decide (p.mover = (0, 0)) || decide (p.other = (0, 0))

lemma over_iff (p : Pos) : p.over ↔ overB p = true := by
  simp [Pos.over, overB]

lemma move_mem {p q : Pos} (h : Move p q) : q ∈ movesList p := by
  cases h with
  | attack i j _ h1 h2 =>
    rw [movesList, List.mem_append]
    left
    unfold attackList
    rw [List.mem_flatMap]
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> simp
    · rw [List.mem_filterMap]
      refine ⟨j, ?_, ?_⟩
      · fin_cases j <;> simp
      · rw [if_pos ⟨h1, h2⟩]
  | special c d _ hu hs hne =>
    rw [movesList, List.mem_append]
    right
    unfold specialList
    rw [if_pos hu, List.mem_flatMap]
    refine ⟨c, mem_five c, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨d, mem_five d, ?_⟩
    have : ¬ ((c = p.mover.1 ∧ d = p.mover.2) ∨ (c = p.mover.2 ∧ d = p.mover.1)) := by
      intro h
      apply hne
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact Set.pair_comm _ _
    rw [if_pos ⟨hs, this⟩]

lemma mem_move {p q : Pos} (hp : ¬ p.over) (h : q ∈ movesList p) : Move p q := by
  rw [movesList, List.mem_append] at h
  rcases h with h | h
  · unfold attackList at h
    rw [List.mem_flatMap] at h
    obtain ⟨i, _, h⟩ := h
    rw [List.mem_filterMap] at h
    obtain ⟨j, _, h⟩ := h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      exact Move.attack p i j hp hc.1 hc.2
  · unfold specialList at h
    split_ifs at h with hu
    · rw [List.mem_flatMap] at h
      obtain ⟨c, _, h⟩ := h
      rw [List.mem_filterMap] at h
      obtain ⟨d, _, h⟩ := h
      split_ifs at h with hc
      · simp only [Option.some.injEq] at h
        subst h
        refine Move.special p c d hp hu hc.1 ?_
        intro hset
        apply hc.2
        rcases Set.pair_eq_pair_iff.mp hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    · simp at h

def ok (p : Pos) : Bool :=
  (!(decide (p.other = (0, 0) ∧ p.mover ≠ (0, 0))) || inA p) &&
  (!(decide (p.mover = (0, 0))) || inB p) &&
  (overB p || (movesList p).all (fun q => !inB q || inA p)) &&
  (overB p || inB p || (movesList p).any (fun q => !inA q))

def mk (m1 m2 o1 o2 : ZMod 5) (mu ou : Bool) : Pos := ⟨(m1, m2), (o1, o2), mu, ou⟩

lemma ok_all0 : ∀ m2 o1 o2 : ZMod 5, ∀ mu ou : Bool, ok (mk 0 m2 o1 o2 mu ou) = true := by
  decide +kernel
lemma ok_all1 : ∀ m2 o1 o2 : ZMod 5, ∀ mu ou : Bool, ok (mk 1 m2 o1 o2 mu ou) = true := by
  decide +kernel
lemma ok_all2 : ∀ m2 o1 o2 : ZMod 5, ∀ mu ou : Bool, ok (mk 2 m2 o1 o2 mu ou) = true := by
  decide +kernel
lemma ok_all3 : ∀ m2 o1 o2 : ZMod 5, ∀ mu ou : Bool, ok (mk 3 m2 o1 o2 mu ou) = true := by
  decide +kernel
lemma ok_all4 : ∀ m2 o1 o2 : ZMod 5, ∀ mu ou : Bool, ok (mk 4 m2 o1 o2 mu ou) = true := by
  decide +kernel

lemma ok_every (p : Pos) : ok p = true := by
  obtain ⟨⟨m1, m2⟩, ⟨o1, o2⟩, mu, ou⟩ := p
  have h : ∀ m1 : ZMod 5, ok (mk m1 m2 o1 o2 mu ou) = true := by
    intro m1
    have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 := by revert m1; decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ok_all0 m2 o1 o2 mu ou
    · exact ok_all1 m2 o1 o2 mu ou
    · exact ok_all2 m2 o1 o2 mu ou
    · exact ok_all3 m2 o1 o2 mu ou
    · exact ok_all4 m2 o1 o2 mu ou
  exact h m1

lemma inv : ∀ (b : Bool) (p : Pos), Forced b p → (if b then inA p else inB p) = true := by
  intro b p h
  induction h with
  | otherLost p h1 h2 =>
    have := ok_every p
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨a1, _⟩, _⟩, _⟩ := this
    simpa [h1, h2] using a1
  | moverLost p h1 =>
    have := ok_every p
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨_, a2⟩, _⟩, _⟩ := this
    simpa [h1] using a2
  | move p q hm hf ih =>
    have := ok_every p
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨_, a3⟩, _⟩ := this
    have hq := ih
    simp only [Bool.false_eq_true, if_false] at hq
    have hover : ¬ p.over := by
      cases hm <;> assumption
    have hov : overB p = false := by
      by_contra hc
      exact hover ((over_iff p).2 (by simpa using hc))
    rcases a3 with a3 | a3
    · rw [hov] at a3; exact absurd a3 (by simp)
    · have := List.all_eq_true.1 a3 q (move_mem hm)
      simpa [hq] using this
  | allMoves p hno hall ih =>
    have := ok_every p
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨_, a4⟩ := this
    have hov : overB p = false := by
      by_contra hc
      exact hno ((over_iff p).2 (by simpa using hc))
    simp only [Bool.false_eq_true, if_false]
    rcases a4 with (a4 | a4) | a4
    · rw [hov] at a4; exact absurd a4 (by simp)
    · exact a4
    · obtain ⟨q, hq, hnq⟩ := List.any_eq_true.1 a4
      have := ih q (mem_move hno hq)
      simp only [if_true] at this
      simp [this] at hnq

end MO514521L

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  intro h
  have hs : ¬ (MO514521L.inA OMA.S_mo_514521.start = true) ∧
      ¬ (MO514521L.inB OMA.S_mo_514521.start = true) := by
    constructor <;> decide +kernel
  rcases h with h | h
  · exact hs.1 (by simpa using MO514521L.inv true _ h)
  · exact hs.2 (by simpa using MO514521L.inv false _ h)
