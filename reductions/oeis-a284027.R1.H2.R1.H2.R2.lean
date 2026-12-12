import OMAReductions.R_oeis_a284027_R1_H2_R1

/-
The boundary of the radius ten square
====================================

The only free sites are (10,5) and its images under the symmetries.
If an exterior value reaches (10,5), its only potential effects on
the prescribed pattern at the next step are at (10,4) and (10,6).
Reading their eastern neighbours one step earlier gives the two
forbidden triples below. In particular (11,5) may be on.

This uses the observation in note 695911 by @GoodBadBitcoin, the
symmetries and grid at time 22 in the reduction by @qu1r0ra, and
the parity argument in PR 136697. The triangular table for the
first seven transitions adapts the interval calculation in note
2491633. See also the square equivalence d9c239380c1bb3d2d680.
-/

namespace OMA.R_oeis_a284027_R1_H2_R1_H2_R2

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

/-- The lower triple never lights up simultaneously at an even time from 30. -/
def H1 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 → cell 782 t 11 5 = true →
    ¬ (cell 782 t 11 3 = true ∧ cell 782 t 12 4 = true)

/-- The corresponding condition for the upper triple. -/
def H2 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 → cell 782 t 11 5 = true →
    ¬ (cell 782 t 11 7 = true ∧ cell 782 t 12 6 = true)

section

/- The initial certificate covers a triangle in the octant. One row
is discarded on each transition, leaving the full square at time 29. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma initial_data :
    (∀ t : ℕ, 22 ≤ t → t ≤ 29 → cell 782 t 2 1 = true) ∧
    cell 782 29 11 5 = false ∧ cell 782 29 10 5 = false ∧
    ∀ i j : ℕ, i ≤ 10 → j ≤ 10 →
      cell 782 29 i j = (0x10050000150140460520a82aa003 : ℕ).testBit
        (11 * min i j + max i j) := by
  let evaluator (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

  have unfold_cell (t : ℕ) (i j : ℤ) :
      cell 782 (t+1) i j = evaluator (cell 782 t i j)
        (cell 782 t (i+1) j) (cell 782 t (i-1) j)
        (cell 782 t i (j+1)) (cell 782 t i (j-1)) := rfl
  let frame : ℕ → ℕ := fun
    | 0 => 0x10000106400010280007c440001084801394a0017ed1607f8003
    | 1 => 0x105000038c40004428000d646001448580391ea8043a9160d70001
    | 2 => 0x10400001050000299400044a80009343001eca780295abc049a9141960001
    | 3 => 0x4000018e000011500002b1400054a800093c9001b8b78021d294048ad141be0003
    | 4 => 0x600000cf000011500003a5400054a800082c8001329d0020d38004aad360eb0003
    | 5 => 0x2000006d000005000001a5400015e80002240000728d0008732001aad760610001
    | 6 => 0xa000002d000007000000e540001768000224400058ad00097220012ad540210001
    | 7 => 0xa00000050000030000004d400003280000a4600008a90001d2a0007ad540010003
    | _ => 0

  let bit (d i j : ℕ) : Bool :=
    (frame d).testBit (28 * min i j + max i j)

  let evolve (d i j : ℕ) : Bool :=
    evaluator (bit d i j) (bit d (i+1) j) (bit d (if i = 0 then 1 else i-1) j)
      (bit d i (j+1)) (bit d i (if j = 0 then 1 else j-1))

  have start : ∀ i : Fin 28, ∀ j : Fin (28 - i.val),
      cell 782 22 i.val j.val = bit 0 i.val j.val := by
    simp only [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast]
    unfold bit frame
    decide

  have transitions : ∀ d : Fin 7, ∀ i : Fin (27 - d.val),
      ∀ j : Fin (27 - d.val - i.val),
      evolve d.val i.val j.val = bit (d.val + 1) i.val j.val := by
    unfold evolve bit frame evaluator
    decide

  have valid (d : ℕ) (hd : d ≤ 7) (x y : ℤ)
      (h : x.natAbs + y.natAbs + d ≤ 27) :
      cell 782 (22 + d) x y = bit d x.natAbs y.natAbs := by
    induction d generalizing x y with
    | zero =>
      rw [cell_natAbs]
      have hy : y.natAbs < 28 - x.natAbs := by omega
      exact start ⟨x.natAbs, by omega⟩ ⟨y.natAbs, hy⟩
    | succ d ih =>
      rw [cell_natAbs]
      have hx : ((x.natAbs : ℤ) + 1).natAbs = x.natAbs + 1 := by omega
      have hy : ((y.natAbs : ℤ) + 1).natAbs = y.natAbs + 1 := by omega
      have prev := ih (by omega)
      rw [show 22 + d.succ = 22 + d + 1 from rfl, unfold_cell,
        prev x.natAbs y.natAbs (by omega),
        prev ((x.natAbs : ℤ) + 1) y.natAbs (by omega),
        prev ((x.natAbs : ℤ) - 1) y.natAbs (by omega),
        prev x.natAbs ((y.natAbs : ℤ) + 1) (by omega),
        prev x.natAbs ((y.natAbs : ℤ) - 1) (by omega)]
      simp only [Int.natAbs_natCast,hx,hy,natAbs_sub_one]
      have hi : x.natAbs < 27 - d := by omega
      have hj : y.natAbs < 27 - d - x.natAbs := by omega
      exact transitions ⟨d, by omega⟩ ⟨x.natAbs, hi⟩ ⟨y.natAbs, hj⟩
  constructor
  · intro t ht hu
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [valid d (by omega) 2 1 (by omega)]
    exact (show ∀ i : Fin 8, bit i.val 2 1 = true by unfold bit frame; decide) ⟨d,by omega⟩
  refine ⟨(valid 7 (by decide) 11 5 (by decide)).trans (by unfold bit frame; decide),
    (valid 7 (by decide) 10 5 (by decide)).trans (by unfold bit frame; decide),?_⟩
  intro i j hi hj
  have h := valid 7 (by decide) i j (by omega)
  simp only [Int.natAbs_natCast] at h
  refine h.trans ?_
  exact (show ∀ a b : Fin 11, bit 7 a.val b.val =
    (0x10050000150140460520a82aa003 : ℕ).testBit
      (11 * min a.val b.val + max a.val b.val)
    by unfold bit frame; decide) ⟨i,by omega⟩ ⟨j,by omega⟩

private lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  let evaluator (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

  have unfold_cell (t : ℕ) (i j : ℤ) :
      cell 782 (t+1) i j = evaluator (cell 782 t i j)
        (cell 782 t (i+1) j) (cell 782 t (i-1) j)
        (cell 782 t i (j+1)) (cell 782 t i (j-1)) := rfl
  have fixed (c e w a b : Bool) :
      evaluator (evaluator c e w a b) e w a b = evaluator c e w a b := by
    unfold evaluator
    cases c <;> cases e <;> cases w <;> cases a <;> cases b <;> decide
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x+y)%2 = 1) : cell 782 0 x y = false := by
      have hn : ¬ (x = 0 ∧ y = 0) := by omega
      simp [cell,hn]
    rw [unfold_cell,dead (i+1) j (by omega),dead (i-1) j (by omega),
      dead i (j+1) (by omega),dead i (j-1) (by omega)]
    unfold evaluator
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [unfold_cell (t+1),ih (i+1) j (by omega),ih (i-1) j (by omega),
      ih i (j+1) (by omega),ih i (j-1) (by omega),unfold_cell t i j,fixed]

/- At every time the induction records both the square at that time
and the condition under which it propagates to the next time. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma support (hl : H1) (hu : H2) (t : ℕ) (ht : 22 ≤ t) :
    cell 782 t 2 1 = true := by
  rcases le_total t 29 with h|h
  · exact initial_data.1 t ht h
  let evaluator (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

  have unfold_cell (t : ℕ) (i j : ℤ) :
      cell 782 (t+1) i j = evaluator (cell 782 t i j)
        (cell 782 t (i+1) j) (cell 782 t (i-1) j)
        (cell 782 t i (j+1)) (cell 782 t i (j-1)) := rfl
  let mask : ℕ → ℕ := fun
    | 0 => 0x10050000150140440520a82aa001
    | 1 => 0x10050000150140460520a82aa003
    | 2 => 0x10050000150140470520a82ab003
    | 3 => 0x10050000150140450520a82ab001
    | _ => 0

  let view (r : ℕ) (g : Bool) (i j : ℕ) : Bool :=
    if max i j = 10 ∧ min i j = 5 then g
    else (mask r).testBit (11 * min i j + max i j)

  let slot (t : ℕ) : Bool := cell 782 t 10 5

  let Pattern (t : ℕ) : Prop :=
    ∀ i j : ℕ, i ≤ 10 → j ≤ 10 → cell 782 t i j = view (t%4) (slot t) i j

  let Barrier (t : ℕ) : Prop :=
    slot t = true → cell 782 t 11 4 = false ∧ cell 782 t 11 6 = false

  let Safe (t : ℕ) : Prop :=
    cell 782 t 11 5 = true →
      ¬ (cell 782 t 11 3 = true ∧ cell 782 t 12 4 = true) ∧
      ¬ (cell 782 t 11 7 = true ∧ cell 782 t 12 6 = true)

  have view_comm (r : ℕ) (g : Bool) (x y : ℕ) : view r g x y = view r g y x := by
    simp only [view, min_comm x y, max_comm x y]

  let sweep (r : ℕ) (g u : Bool) (i j : ℕ) : Bool :=
    evaluator (view r g i j)
      (if i = 10 then u else view r g (i+1) j)
      (view r g (if i = 0 then 1 else i-1) j)
      (if j = 10 then u else view r g i (j+1))
      (view r g i (if j = 0 then 1 else j-1))

  have closed_table : ∀ r : Fin 4, ∀ i j : Fin 11, j.val ≤ i.val →
      ∀ g u : Bool, (g = true → j.val = 4 ∨ j.val = 6 → u = false) →
      sweep r.val g u i.val j.val =
        view ((r.val+1)%4) u i.val j.val := by
    unfold sweep view mask evaluator
    decide

  have slot_table : ∀ r : Fin 4, ∀ g u : Bool, sweep r.val g u 10 5 = u := by
    unfold sweep view mask evaluator
    decide

  /- On the octant only the east input can be outside the square,
  except at its corner where the two exterior inputs agree by symmetry. -/
  have step_at {t : ℕ} (h : Pattern t) (i j : ℕ) (hi : i ≤ 10) (hj : j ≤ i) :
      cell 782 (t+1) i j = sweep (t%4) (slot t) (cell 782 t 11 j) i j := by
    have ha (x y : ℤ) (hx : x.natAbs ≤ 10) (hy : y.natAbs ≤ 10) :
        cell 782 t x y = view (t%4) (slot t) x.natAbs y.natAbs := by
      rw [cell_natAbs];exact h _ _ hx hy
    have he : cell 782 t (↑i+1) j =
        (if i = 10 then cell 782 t 11 j else view (t%4) (slot t) (i+1) j) := by
      split_ifs with hi'
      · subst i; rfl
      rw [show (↑i : ℤ)+1 = ↑(i+1 : ℕ) by omega]
      exact h _ _ (by omega) (by omega)
    have hn : cell 782 t i (↑j+1) =
        (if j = 10 then cell 782 t 11 j else view (t%4) (slot t) i (j+1)) := by
      split_ifs with hj'
      · have hi' : i = 10 := by omega
        subst i; subst j
        exact cell_swap t 11 10
      rw [show (↑j : ℤ)+1 = ↑(j+1 : ℕ) by omega]
      exact h _ _ (by omega) (by omega)
    rw [unfold_cell,h i j hi (by omega),he,hn,
      ha (↑i-1) j (by omega) (by omega),ha i (↑j-1) (by omega) (by omega)]
    simp only [Int.natAbs_natCast,natAbs_sub_one]
    rfl

  have slot_next {t : ℕ} (h : Pattern t) :
      slot (t+1) = cell 782 t 11 5 := by
    exact (step_at h 10 5 (by decide) (by decide)).trans
      (slot_table ⟨t%4,by omega⟩ _ _)

  have maintain {t : ℕ} (h : Pattern t) (b : Barrier t) : Pattern (t+1) := by
    have oct (i j : ℕ) (hi : i ≤ 10) (hj : j ≤ i) :
        cell 782 (t+1) i j = view ((t+1)%4) (slot (t+1)) i j := by
      have ext (hs : slot t = true) (e : j = 4 ∨ j = 6) : cell 782 t 11 j = false := by
        rcases e with rfl|rfl
        · exact (b hs).1
        · exact (b hs).2
      have hh := closed_table ⟨t%4,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ hj _ _ ext
      rw [step_at h i j hi hj]
      refine hh.trans ?_
      change view ((t%4+1)%4) (cell 782 t 11 j) i j = _
      rw [show (t%4+1)%4 = (t+1)%4 by omega, slot_next h]
      unfold view
      rw [max_eq_left hj,min_eq_right hj]
      split_ifs with h'
      · rw [h'.2]; norm_num
      · rfl
    intro i j hi hj
    rcases le_total j i with hji|hji
    · exact oct i j hi hji
    rw [cell_swap,view_comm]
    exact oct j i hj hji

  have posts {t : ℕ} (h : Pattern t) :
      cell 782 t 10 4 = true ∧ cell 782 t 10 6 = true := by
    have a : ∀ r : Fin 4, ∀ g : Bool,
        view r.val g 10 4 = true ∧ view r.val g 10 6 = true := by
      unfold view mask
      decide
    have b := a ⟨t%4,by omega⟩ (slot t)
    exact ⟨(h 10 4 (by decide) (by decide)).trans b.1,
      (h 10 6 (by decide) (by decide)).trans b.2⟩
  have read_column {t : ℕ} (h : Pattern t) : Barrier (t+1) ↔ Safe t := by
    have l : ∀ c e s : Bool, evaluator c e true true s = false ↔
        ¬ (s = true ∧ e = true) := by unfold evaluator; decide
    have r : ∀ c e n : Bool, evaluator c e true n true = false ↔
        ¬ (n = true ∧ e = true) := by unfold evaluator; decide
    unfold Barrier Safe
    rw [slot_next h]
    apply forall_congr'
    intro hg
    rw [unfold_cell,unfold_cell]
    simp only [Int.reduceAdd,Int.reduceSub,(posts h).1,(posts h).2,hg,l,r]

  have repeated (t : ℕ) (h : t % 2 = 0) : Safe (t+1) ↔ Safe t := by
    unfold Safe
    rw [paired t 11 5 (by omega),paired t 11 3 (by omega),paired t 12 4 (by omega),
      paired t 11 7 (by omega),paired t 12 6 (by omega)]

  have all_safe (u : ℕ) (hr : 29 ≤ u) : Safe u := by
    have even (s : ℕ) (ha : 30 ≤ s) (he : s%2 = 0) : Safe s :=
      fun hg => ⟨hl s ha he hg,hu s ha he hg⟩
    by_cases heq : u = 29
    · subst u
      simp [Safe,initial_data.2.1]
    by_cases he : u%2 = 0
    · exact even u (by omega) he
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    exact (repeated s (by omega)).mpr (even s (by omega) (by omega))

  have inv (n : ℕ) (hn : 29 ≤ n) : Pattern n ∧ Barrier n := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hs : slot 29 = false := initial_data.2.2.1
      refine ⟨?_,by simp [Barrier,hs]⟩
      intro i j hi hj
      rw [hs,initial_data.2.2.2 i j hi hj]
      exact (show ∀ a b : Fin 11, (0x10050000150140460520a82aa003 : ℕ).testBit
        (11 * min a.val b.val + max a.val b.val) = view (29%4) false a.val b.val
        by unfold view mask; decide) ⟨i,by omega⟩ ⟨j,by omega⟩
    | succ n hn ih =>
      exact ⟨maintain ih.1 ih.2,(read_column ih.1).mpr (all_safe n hn)⟩
  have steady : ∀ r : Fin 4, ∀ g : Bool, view r.val g 2 1 = true := by
    unfold view mask
    decide
  exact ((inv t h).1 2 1 (by decide) (by decide)).trans (steady ⟨t%4,by omega⟩ _)

end

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R1.H2 := by
  intro hl hu t ht _
  exact support hl hu t ht

end OMA.R_oeis_a284027_R1_H2_R1_H2_R2

