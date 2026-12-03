import OMAStatements.S_mo_323164
namespace OMA.X_mo_323164

open OMA.S_mo_323164
open scoped symmDiff

private def band (p : Cell) : Prop :=
  -2 ≤ p.1 - max 0 (p.2 - 1) ∧ p.1 - max 0 (p.2 - 1) ≤ 1

private instance (p : Cell) : Decidable (band p) := inferInstanceAs (Decidable (_ ∧ _))

private def oneBlock : State Bool := ⟨blockAnt, ∅⟩
private def orbit (t : ℕ) : State Bool := run t oneBlock

private theorem state_ext {ι : Type} {a b : State ι}
    (ha : a.ants = b.ants) (hb : a.black = b.black) : a = b := by
  cases a; cases b; simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block_return_data :
    (orbit 44).black = ∅ ∧ ∀ b : Bool, (orbit 44).ants b = blockAnt b := by decide

private theorem block_return : orbit 44 = oneBlock :=
  state_ext (funext block_return_data.2) block_return_data.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block_band_data :
    ∀ t : Fin 44, (∀ b : Bool, band ((orbit t.val).ants b).cell) ∧
      ∀ p ∈ (orbit t.val).black, band p := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem block_nonreturn_data :
    ∀ t : Fin 44, 0 < t.val →
      (orbit t.val).black.Nonempty ∨ ∀ b : Bool, ((orbit t.val).ants b).heading ≠ 3 := by decide

private theorem orbit_mod (t : ℕ) : orbit t = orbit (t % 44) := by
  have h : Function.IsPeriodicPt step 44 oneBlock := block_return
  exact (h.iterate_mod_apply t).symm

private theorem orbit_band (t : ℕ) :
    (∀ b, band ((orbit t).ants b).cell) ∧ ∀ p ∈ (orbit t).black, band p := by
  rw [orbit_mod]
  exact block_band_data ⟨t % 44, Nat.mod_lt _ (by decide)⟩

private theorem translate_unique {i j : ℕ} {p q : Cell} (hp : band p) (hq : band q)
    (h : translate i p = translate j q) : i = j ∧ p = q := by
  have hy := congrArg (fun z : Cell => z.2) h
  change p.2 = q.2 at hy
  have hx := congrArg (fun z : Cell => z.1) h
  change p.1 + 4 * (i : ℤ) = q.1 + 4 * (j : ℤ) at hx
  unfold band at hp hq
  rw [hy] at hp
  have hi : i = j := by omega
  exact ⟨hi, Prod.ext (by omega) hy⟩

private def liftBlack (n : ℕ) (B : Finset Cell) : Finset Cell :=
  Finset.univ.biUnion fun i : Fin n => B.image (translate i.val)

private def tile (n : ℕ) (s : State Bool) : State (Fin n × Bool) :=
  ⟨fun i => translateAnt i.1.val (s.ants i.2), liftBlack n s.black⟩

private theorem mem_lift (n : ℕ) (B : Finset Cell) (p : Cell) :
    p ∈ liftBlack n B ↔ ∃ i : Fin n, ∃ q ∈ B, translate i.val q = p := by
  simp [liftBlack]

private theorem lift_reflect {n : ℕ} {B : Finset Cell} {p : Cell}
    (hB : ∀ q ∈ B, band q) (hp : band p) (i : Fin n) :
    translate i.val p ∈ liftBlack n B ↔ p ∈ B := by
  rw [mem_lift]
  refine ⟨?_, fun h => ⟨i, p, h, rfl⟩⟩
  rintro ⟨j, q, hq, he⟩
  rw [(translate_unique (hB q hq) hp he).2] at hq
  exact hq

private theorem lift_symmDiff (n : ℕ) (B C : Finset Cell)
    (hB : ∀ q ∈ B, band q) (hC : ∀ q ∈ C, band q) :
    liftBlack n (B ∆ C) = liftBlack n B ∆ liftBlack n C := by
  ext p
  classical
  have hBC : ∀ q ∈ B ∆ C, band q := by
    intro q h
    rcases Finset.mem_symmDiff.mp h with hh | hh
    · exact hB q hh.1
    · exact hC q hh.1
  by_cases h : ∃ i : Fin n, ∃ q, band q ∧ translate i.val q = p
  · obtain ⟨i, q, hq, rfl⟩ := h
    simp only [lift_reflect hBC hq i, Finset.mem_symmDiff,
      lift_reflect hB hq i, lift_reflect hC hq i]
  · have hm (D : Finset Cell) (hD : ∀ q ∈ D, band q) : p ∉ liftBlack n D := by
      intro hp
      obtain ⟨i, q, hq, he⟩ := (mem_lift _ _ _).mp hp
      exact h ⟨i, q, hD q hq, he⟩
    simp [Finset.mem_symmDiff, hm _ hBC, hm _ hB, hm _ hC]

private theorem tile_occupied (n : ℕ) (s : State Bool) :
    occupied (tile n s) = liftBlack n (occupied s) := by
  ext p
  simp only [occupied, mem_lift, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,b⟩, hb⟩
    exact ⟨i, (s.ants b).cell, ⟨b, rfl⟩, hb⟩
  · rintro ⟨i, q, ⟨b, rfl⟩, h⟩
    exact ⟨(i,b), h⟩

private theorem advance_translate (i : ℕ) (c : Bool) (a : Ant) :
    advance c (translateAnt i a) = translateAnt i (advance c a) := by
  cases a with
  | mk p h =>
    simp only [advance, translateAnt, OMA.S_mo_323164.translate]
    congr 1
    apply Prod.ext
    · simp only
      ring
    · rfl

private theorem step_tile (n : ℕ) (s : State Bool)
    (ha : ∀ b, band (s.ants b).cell) (hb : ∀ p ∈ s.black, band p) :
    step (tile n s) = tile n (step s) := by
  apply state_ext
  · funext i
    have hmem : translate i.1.val (s.ants i.2).cell ∈ liftBlack n s.black ↔
      (s.ants i.2).cell ∈ s.black := lift_reflect hb (ha i.2) i.1
    change advance (decide (translate i.1.val (s.ants i.2).cell ∈ liftBlack n s.black))
      (translateAnt i.1.val (s.ants i.2)) =
        translateAnt i.1.val (advance (decide ((s.ants i.2).cell ∈ s.black)) (s.ants i.2))
    rw [advance_translate, decide_eq_decide.mpr hmem]
  · change liftBlack n s.black ∆ occupied (tile n s) = liftBlack n (s.black ∆ occupied s)
    rw [tile_occupied, lift_symmDiff n s.black (occupied s) hb]
    intro p hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    exact ha b

private theorem tile_initial (n : ℕ) : tile n oneBlock = initial n := by
  apply state_ext
  · rfl
  · ext p; simp [tile, oneBlock, liftBlack, initial]

private theorem run_tile (n t : ℕ) : run t (initial n) = tile n (orbit t) := by
  induction t with
  | zero =>
    exact (tile_initial n).symm
  | succ t ih =>
    change (step^[t+1]) (initial n) = tile n ((step^[t+1]) oneBlock)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change step (run t (initial n)) = tile n (step (orbit t))
    rw [ih]
    exact step_tile n (orbit t) (orbit_band t).1 (orbit_band t).2

private theorem first_return (n : ℕ) (hn : 0 < n) :
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · rw [run_tile, block_return, tile_initial]
    exact ⟨rfl, rfl⟩
  intro t ht
  obtain ⟨ht0, hb, hants⟩ := ht
  by_contra! hlt
  let i : Fin n := ⟨0, hn⟩
  obtain h | h := block_nonreturn_data ⟨t, hlt⟩ ht0
  · obtain ⟨p, hp⟩ := h
    have hg : translate i.val p ∈ (run t (initial n)).black := by
      rw [run_tile]
      exact (mem_lift _ _ _).mpr ⟨i, p, hp, rfl⟩
    rw [hb] at hg
    exact Finset.notMem_empty _ hg
  · let a := (initial n).ants (i, false)
    have hmem : a ∈ Finset.univ.image (initial n).ants :=
      Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩
    rw [← hants] at hmem
    obtain ⟨⟨j,b⟩, _, he⟩ := Finset.mem_image.mp hmem
    rw [run_tile] at he
    exact h b (show ((orbit t).ants b).heading = 3 from congrArg Ant.heading he)

end OMA.X_mo_323164

open OMA.S_mo_323164 OMA.X_mo_323164

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := by
  intro n hn
  refine ⟨first_return n hn, ?_⟩
  intro i j hij a b t u he
  rw [run_tile, run_tile] at he
  have hi := (translate_unique ((orbit_band t).1 a) ((orbit_band u).1 b) he).1
  exact hij (Fin.ext hi)
