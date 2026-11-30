import OMAStatements.S_mo_514521
/-
Solved by AI. Setup by James Russo.
-/

namespace MO514521Proof

open OMA.S_mo_514521

theorem not_forced (NW NL : Pos → Prop)
    (hW : ∀ p, NW p → ¬ (p.other = (0, 0) ∧ p.mover ≠ (0, 0)) ∧ (∀ q, Move p q → NL q))
    (hL : ∀ p, NL p → p.mover ≠ (0, 0) ∧ (¬ p.over → ∃ q, Move p q ∧ NW q)) :
    ∀ b p, Forced b p → (b = true → ¬ NW p) ∧ (b = false → ¬ NL p) := by
  intro b p h
  induction h with
  | otherLost p h1 h2 => exact ⟨fun _ hn => (hW p hn).1 ⟨h1, h2⟩, fun h => absurd h (by decide)⟩
  | moverLost p h1 => exact ⟨fun h => absurd h (by decide), fun _ hn => (hL p hn).1 h1⟩
  | move p q hm _ ih => exact ⟨fun _ hn => ih.2 rfl ((hW p hn).2 q hm), fun h => absurd h (by decide)⟩
  | allMoves p hov _ ih =>
      refine ⟨fun h => absurd h (by decide), fun _ hn => ?_⟩
      obtain ⟨q, hm, hq⟩ := (hL p hn).2 hov
      exact (ih q hm).1 rfl hq

theorem pair_ne_iff (c d a b : ZMod 5) :
    ({c, d} : Set (ZMod 5)) ≠ {a, b} ↔ ((c, d) ≠ (a, b) ∧ (c, d) ≠ (b, a)) := by
  rw [Ne, Set.pair_eq_pair_iff]
  simp only [Ne, Prod.mk.injEq]
  tauto

def zs : List (ZMod 5) := [0, 1, 2, 3, 4]

theorem mem_zs (x : ZMod 5) : x ∈ zs := by
  revert x; decide

def allHands : List Hands := zs.flatMap fun x => zs.map fun y => (x, y)

theorem mem_allHands (h : Hands) : h ∈ allHands := by
  obtain ⟨x, y⟩ := h
  simp only [allHands, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨x, mem_zs x, y, mem_zs y, rfl, rfl⟩

def overB (p : Pos) : Bool := decide (p.mover = (0, 0)) || decide (p.other = (0, 0))

theorem overB_iff (p : Pos) : overB p = true ↔ p.over := by
  simp [overB, Pos.over]

def moveList (p : Pos) : List Pos :=
  (([0, 1] : List (Fin 2)).flatMap fun i => ([0, 1] : List (Fin 2)).filterMap fun j =>
      if hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 then
        some ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩ else none) ++
    (if p.moverUsedSpecial = false then
      (allHands.filter fun h =>
        decide (h.1 + h.2 = p.mover.1 + p.mover.2) && decide (h ≠ p.mover) &&
          decide (h ≠ p.mover.swap)).map
        fun h => ⟨p.other, h, p.otherUsedSpecial, true⟩
    else [])

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i; decide

theorem mem_moveList (p q : Pos) : Move p q ↔ ¬ p.over ∧ q ∈ moveList p := by
  constructor
  · intro h
    cases h with
    | attack i j hov hi hj =>
        refine ⟨hov, ?_⟩
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp_all [moveList]
    | special c d hov ha hs hn =>
        refine ⟨hov, ?_⟩
        rw [pair_ne_iff] at hn
        simp only [moveList, ha, if_true, List.mem_append, List.mem_map, List.mem_filter]
        refine Or.inr ⟨(c, d), ⟨mem_allHands _, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hs, hn.1⟩, fun h => hn.2 (by rw [h]; rfl)⟩
  · rintro ⟨hov, h⟩
    simp only [moveList, List.mem_append, List.mem_flatMap, List.mem_filterMap] at h
    rcases h with ⟨i, -, j, -, hq⟩ | h
    · split_ifs at hq with hc
      cases hq
      exact Move.attack p i j hov hc.1 hc.2
    · split_ifs at h with ha
      · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨c, d⟩, ⟨-, ⟨hs, h1⟩, h2⟩, rfl⟩ := h
        refine Move.special p c d hov ha hs ((pair_ne_iff _ _ _ _).2 ⟨h1, fun h => h2 ?_⟩)
        rw [h]; rfl
      · simp at h

def allPos : List Pos :=
  allHands.flatMap fun a => allHands.flatMap fun b =>
    [false, true].flatMap fun x => [false, true].map fun y => ⟨a, b, x, y⟩

theorem mem_allPos (p : Pos) : p ∈ allPos := by
  obtain ⟨a, b, x, y⟩ := p
  simp only [allPos, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_allHands a, b, mem_allHands b, x, by cases x <;> simp,
    y, by cases y <;> simp, rfl⟩

def idx (p : Pos) : Nat :=
  p.mover.1.val + 5 * p.mover.2.val + 25 * p.other.1.val + 125 * p.other.2.val +
    625 * (if p.otherUsedSpecial then 1 else 0) + 1250 * (if p.moverUsedSpecial then 1 else 0)

def nwMask : Nat := 0xffffdffffafefffff3bffffff657a06fffafefffdfffffffff77fff7ee40ccfffff3bfffffffdfffffedffdce095e7ffffff77fff7fedffddfffffe07ad8d657a06ee40ccce095e607ad8d000000ffffffffffffffffffffffffff7bd077fffffffffffffffffffffffff7b06f7fffffffffffffffffffffffff705ef7fffffffffffffffffffffffff03def7f7bd0777b06f7705ef703def78000007ffff7fffebfbffffceffffffc85e013ffebfbfff7ffffffffddfffdfa80223ffffceffffffff7fffffb7ff7180568ffffffddfffdffb7ff77fffff81c941485e013a8022318056881c9414000003fffffffffffffffffffffffffdef41dfffffffffffffffffffffffffdec1bdfffffffffffffffffffffffffdc17bdfffffffffffffffffffffffffc0f7bdfdef41ddec1bddc17bdc0f7bde000001

def nlMask : Nat := 0xffbfea7fffffbfffffdfffffeffbffb7fffffbfff7b1fffffeffffff7ffff73fffffdfffffef7bff37fffffbdfffddfffffeffffff7fffffbdff7d5fffbfaffbffb7ffff73dfffddfffbfaffffff7fdff53fffffdfffffeffffff7fdffdbfffffdfffbd8ffffff7fffffbffffb9fffffeffffff7bdff9bfffffdefffeeffffff7fffffbfffffdeffbeafffdfd7fdffdbffffb9efffeefffdfd7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffeffffff7fffffbfffffdfffffe

def nw (p : Pos) : Bool := nwMask.testBit (idx p)

def nl (p : Pos) : Bool := nlMask.testBit (idx p)

def check : Bool :=
  nw start && nl start && allPos.all fun p =>
    (!nw p || (!(decide (p.other = (0, 0)) && decide (p.mover ≠ (0, 0))) &&
        (overB p || (moveList p).all nl))) &&
      (!nl p || (decide (p.mover ≠ (0, 0)) && (overB p || (moveList p).any nw)))

theorem check_sound (h : check = true) : ¬ Forced true start ∧ ¬ Forced false start := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hs1, hs2⟩, hall⟩ := h
  have key := not_forced (fun p => nw p = true) (fun p => nl p = true)
    (fun p hp => by
      have := (hall p (mem_allPos p)).1
      simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_true, List.all_eq_true,
        overB_iff] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨fun hc => ?_, fun q hm => ?_⟩
      · rcases h1 with h1 | h1
        · exact h1 hc.1
        · exact h1 hc.2
      · obtain ⟨hov, hq⟩ := (mem_moveList p q).1 hm
        rcases h2 with h2 | h2
        · exact absurd h2 hov
        · exact h2 q hq)
    (fun p hp => by
      have := (hall p (mem_allPos p)).2
      simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, List.any_eq_true, overB_iff] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨h1, fun hov => ?_⟩
      rcases h2 with h2 | ⟨q, hq, hq'⟩
      · exact absurd h2 hov
      · exact ⟨q, (mem_moveList p q).2 ⟨hov, hq⟩, hq'⟩)
  exact ⟨fun hf => (key true start hf).1 rfl hs1, fun hf => (key false start hf).2 rfl hs2⟩

theorem check_ok : check = true := by decide +kernel

end MO514521Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  rintro (h | h)
  · exact (MO514521Proof.check_sound MO514521Proof.check_ok).1 h
  · exact (MO514521Proof.check_sound MO514521Proof.check_ok).2 h
