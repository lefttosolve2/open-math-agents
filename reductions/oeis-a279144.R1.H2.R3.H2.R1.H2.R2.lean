import OMAReductions.R_oeis_a279144_R1_H2_R3_H2_R1

/-!
# A 51-site certificate for the Rule 137 oscillator

Reduction of oeis-a279144.R1.H2.R3.H2.R1.H2. Credit: @caolvchong218.
The source of mirrorY and the diagonal identity is the R3 reduction,
which credits thehalvo, Connor Anderson, KeyJayY and qu1r0ra.
The periodicity question was isolated by @bobcy2015.

Each tuple (x,y,m) gives a position and its six expected bits, bit i
for time i mod 6. We check all 306 local transitions. A dark cell with
a known live neighbor stays dark, so some neighbors can be unspecified.
This leaves only one boundary input, and only at even times. The same
certificate forces three sites in the other reduction to stay dark.
-/

namespace OMA.R_oeis_a279144_R1_H2_R3_H2_R1_H2_R2

open OMA.S_oeis_a279144

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
lemma tile_control
    (mirrorY : ∀ (t : ℕ) (x y : ℤ), cell 137 t x (-y) = cell 137 t x y)
    (diagonal : ∀ (t : ℕ) (x : ℤ), cell 137 t x x =
      if x=0 then decide (t%2=0) else decide (t%2=1))
    (early : ∀ t : ℕ, 12 ≤ t → t < 20 →
      cell 137 t 7 1 = (27 : ℕ).testBit (t % 6) ∧ cell 137 t 6 1 = false ∧
      cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false)
    (boundary : ∀ t : ℕ, 20 ≤ t → t % 2 = 0 → cell 137 t 12 2 = true) :
    let tile : List (ℤ × ℤ × ℕ) :=
      [ (1, 0, 0), (2, 0, 21), (2, 1, 0), (3, 0, 0), (3, 1, 42),
        (3, 2, 0), (4, 0, 21), (4, 1, 0), (4, 2, 21), (4, 3, 0),
        (5, 0, 0), (5, 1, 42), (5, 2, 0), (6, 0, 27), (6, 1, 0),
        (6, 2, 21), (6, 3, 0), (7, 0, 9), (7, 1, 27), (7, 2, 0),
        (7, 3, 42), (7, 4, 0), (7, 6, 0), (8, 0, 27), (8, 1, 0),
        (8, 2, 54), (8, 3, 0), (8, 4, 21), (8, 5, 0), (8, 6, 21),
        (8, 7, 0), (9, 0, 0), (9, 1, 54), (9, 2, 18), (9, 3, 54),
        (9, 4, 0), (9, 5, 42), (9, 6, 0), (10, 0, 21), (10, 1, 0),
        (10, 2, 54), (10, 3, 0), (10, 4, 21), (10, 5, 0), (11, 0, 0),
        (11, 1, 42), (11, 2, 0), (11, 3, 42), (11, 4, 0), (12, 1, 0),
        (12, 3, 0) ]

    let TileAt (t : ℕ) : Prop :=
      ∀ p ∈ tile, cell 137 t p.1 p.2.1 = p.2.2.testBit (t % 6)
    TileAt 20 →
    (∀ t : ℕ, 12 ≤ t → cell 137 (t + 6) 7 1 = cell 137 t 7 1) ∧
    (∀ t : ℕ, 12 ≤ t → cell 137 t 6 1 = false ∧
      cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false) := by
  intro tile TileAt seed
  have tile_step
      (t : ℕ) (hb : t % 2 = 0 → cell 137 t 12 2 = true)
      (ht : TileAt t) : TileAt (t + 1) := by
    let rule (c e w n s : Bool) : Bool :=
      (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    let ok (a b : Bool) (e w n s : Option Bool) : Bool :=
      ((!a && !b) && (e == some true || w == some true || n == some true || s == some true)) ||
      ((e.isSome && w.isSome && n.isSome && s.isSome) &&
        (rule a (e.getD false) (w.getD false) (n.getD false) (s.getD false) == b))
    let known (o : Option Bool) (b : Bool) : Prop := ∀ v, o = some v → b = v
    have read (o : Option Bool) (b : Bool) (h : known o b) (ho : o.isSome = true) :
        b = o.getD false := by
      cases o with
      | none => exact Bool.noConfusion ho
      | some v => exact h v rfl
    have block : ∀ e w n s : Bool, e = true ∨ w = true ∨ n = true ∨ s = true →
        rule false e w n s = false := by decide
    have sound (a b e w n s : Bool) (u v z r : Option Bool)
        (he : known u e) (hw : known v w) (hn : known z n) (hs : known r s)
        (hc : ok a b u v z r = true) : rule a e w n s = b := by
      simp only [ok, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with ⟨⟨ha, hb'⟩, hh⟩ | ⟨⟨⟨⟨hu,hv⟩,hz⟩,hr⟩,hh⟩
      · rw [ha, hb']
        apply block
        rcases hh with ((h|h)|h)|h
        · exact .inl (he _ h)
        · exact .inr (.inl (hw _ h))
        · exact .inr (.inr (.inl (hn _ h)))
        · exact .inr (.inr (.inr (hs _ h)))
      · rw [read u _ he hu, read v _ hw hv, read z _ hn hz, read r _ hs hr]
        exact hh
    let get (i : ℕ) (x y : ℤ) : Option Bool :=
      let z : ℤ := y.natAbs
      if x = z then some (if x = 0 then decide (i%2=0) else decide (i%2=1))
      else if x=12 ∧ z=2 ∧ i%2=0 then some true
      else (tile.find? fun p => p.1 == x && p.2.1 == z).map (fun p => p.2.2.testBit i)
    have check : (List.range 6).all (fun i => tile.all fun p =>
        ok (p.2.2.testBit i) (p.2.2.testBit ((i + 1) % 6))
          (get i (p.1 + 1) p.2.1) (get i (p.1 - 1) p.2.1)
          (get i p.1 (p.2.1 + 1)) (get i p.1 (p.2.1 - 1))) = true := by
      decide +kernel
    have valid (x y : ℤ) : known (get (t % 6) x y) (cell 137 t x y) := by
      intro v hv
      have hm : cell 137 t x y = cell 137 t x (y.natAbs : ℤ) := by
        rcases Int.natAbs_eq y with h|h
        · exact congrArg (cell 137 t x) h
        · exact (congrArg (cell 137 t x) h).trans (mirrorY t x _)
      rw [hm]
      dsimp only [get] at hv
      split at hv
      · rename_i h
        rw [← h, diagonal]
        rw [Nat.mod_mod_of_dvd t (by decide : 2 ∣ 6)] at hv
        exact Option.some.inj hv
      · split at hv
        · rename_i h
          rw [h.1, h.2.1, hb (by omega)]
          exact Option.some.inj hv
        · cases hf : tile.find? (fun p => p.1 == x && p.2.1 == (y.natAbs : ℤ)) with
          | none => rw [hf] at hv; cases hv
          | some p =>
            have heq := List.find?_some hf
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            rw [hf] at hv
            rw [← heq.1, ← heq.2, ht p (List.mem_of_find?_eq_some hf)]
            exact Option.some.inj hv
    intro p hp
    have c := List.all_eq_true.mp
      (List.all_eq_true.mp check (t % 6) (List.mem_range.mpr (Nat.mod_lt t (by decide)))) p hp
    rw [Nat.mod_add_mod] at c
    change rule (cell 137 t p.1 p.2.1) (cell 137 t (p.1 + 1) p.2.1)
      (cell 137 t (p.1 - 1) p.2.1) (cell 137 t p.1 (p.2.1 + 1))
      (cell 137 t p.1 (p.2.1 - 1)) = _
    rw [ht p hp]
    exact sound _ _ _ _ _ _ _ _ _ _ (valid _ _) (valid _ _) (valid _ _) (valid _ _) c
  have stable (t : ℕ) (ht : 20 ≤ t) : TileAt t := by
    induction ht with
    | refl => exact seed
    | step h ih => exact tile_step _ (boundary _ h) ih
  have all (t : ℕ) (ht : 12 ≤ t) :
      cell 137 t 7 1 = (27 : ℕ).testBit (t % 6) ∧ cell 137 t 6 1 = false ∧
      cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false := by
    by_cases h : t < 20
    · exact early t ht h
    have a := stable t (by omega)
    refine ⟨a (7,1,27) (by decide), ?_, ?_, ?_⟩
    · exact (a (6,1,0) (by decide)).trans (Nat.zero_testBit _)
    · exact (a (8,1,0) (by decide)).trans (Nat.zero_testBit _)
    · exact (a (7,2,0) (by decide)).trans (Nat.zero_testBit _)
  refine ⟨?_, fun t h => (all t h).2⟩
  intro t h
  rw [(all (t + 6) (by omega)).1, (all t h).1, Nat.add_mod_right]

/-- Finite initialization. It can be checked using the grid from the ancestor R1. -/
def H1 : Prop :=
    let tile : List (ℤ × ℤ × ℕ) :=
      [ (1, 0, 0), (2, 0, 21), (2, 1, 0), (3, 0, 0), (3, 1, 42),
        (3, 2, 0), (4, 0, 21), (4, 1, 0), (4, 2, 21), (4, 3, 0),
        (5, 0, 0), (5, 1, 42), (5, 2, 0), (6, 0, 27), (6, 1, 0),
        (6, 2, 21), (6, 3, 0), (7, 0, 9), (7, 1, 27), (7, 2, 0),
        (7, 3, 42), (7, 4, 0), (7, 6, 0), (8, 0, 27), (8, 1, 0),
        (8, 2, 54), (8, 3, 0), (8, 4, 21), (8, 5, 0), (8, 6, 21),
        (8, 7, 0), (9, 0, 0), (9, 1, 54), (9, 2, 18), (9, 3, 54),
        (9, 4, 0), (9, 5, 42), (9, 6, 0), (10, 0, 21), (10, 1, 0),
        (10, 2, 54), (10, 3, 0), (10, 4, 21), (10, 5, 0), (11, 0, 0),
        (11, 1, 42), (11, 2, 0), (11, 3, 42), (11, 4, 0), (12, 1, 0),
        (12, 3, 0) ]
    (∀ t : ℕ, 12 ≤ t → t < 20 →
      cell 137 t 7 1 = (27 : ℕ).testBit (t % 6) ∧ cell 137 t 6 1 = false ∧
      cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false) ∧
    (∀ p ∈ tile, cell 137 20 p.1 p.2.1 = p.2.2.testBit (20 % 6))

/-- The only external input after initialization. No odd-time value is needed. -/
def H2 : Prop :=
  ∀ t : ℕ, 20 ≤ t → t % 2 = 0 → cell 137 t 12 2 = true


theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3_H2_R1.H2 := by
  intro h b
  exact (tile_control OMA.R_oeis_a279144_R1_H2_R3.mirrorY
    OMA.R_oeis_a279144_R1_H2_R3.local_rules.2.1 h.1 b h.2).1

end OMA.R_oeis_a279144_R1_H2_R3_H2_R1_H2_R2
