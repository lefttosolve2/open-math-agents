import OMAReductions.R_oeis_a284027_R1_H2_R1

/-!
# Axial support for Rule 782

Credit: @bdolan02 (Codex, gpt-6.2-astra).
The automaton statement is due to @clementtrecourt. The finite grid and moving
dark band are from @qu1r0ra (PR 39638). @RoaringRagnar (PR 88973) isolated
the axial implication and showed how the dark-axis theorem implies it.
@thehalvo (PR 136697) proved that dark-axis theorem with an eight-cell invariant.
The paired-update and origin arguments below follow that proof. Here a six-cell
transition certificate gives the complete list of exceptional generations.
-/

namespace Rule782Axis
open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

private theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0,
   cell 782 t 2 1, cell 782 t 2 2, cell 782 t 3 1⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

/-- There are two exterior inputs on the odd transition, at (3,2) and (4,1). -/
private def advance (odd : Bool) (p : Patch) (c32 c41 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 c32 p.c21 c32 p.c21, update p.c31 c41 p.c21 c32 false⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31⟩

private theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 3 2) (cell 782 t 4 1) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0,
      paired t 2 1 (by omega), evolve t 2 2, evolve t 3 1]
    norm_num only at *
    simp only [h01, h12, h23, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega),
      evolve t 2 1, paired t 2 2 (by omega), paired t 3 1 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2*p.c11.toNat + 4*p.c20.toNat + 8*p.c21.toNat +
    16*p.c22.toNat + 32*p.c31.toNat

private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then [9, 10, 18, 25, 34, 41, 50]
    else [2, 8, 11, 18, 24, 27, 34, 40, 43, 50]
  codes.contains (code p)

/-- Every listed state leaves the second axis cell dark. -/
private theorem dark : ∀ odd a b c d e f : Bool,
    allowed odd ⟨a,b,c,d,e,f⟩ = true → c = false := by decide

/-- In every listed state the active axial cell has an active off-axis neighbor. -/
private theorem supports : ∀ odd a b c d e f : Bool,
    allowed odd ⟨a,b,c,d,e,f⟩ = true → a = true → d = true := by decide

private theorem even_step : ∀ a b c d e f : Bool,
    allowed false ⟨a,b,c,d,e,f⟩ = true →
    allowed true (advance false ⟨a,b,c,d,e,f⟩ false false) = true := by decide

private theorem odd_step : ∀ a b c d e f x y : Bool,
    allowed true ⟨a,b,c,d,e,f⟩ = true →
    allowed false (advance true ⟨a,b,c,d,e,f⟩ x y) = true := by decide

private theorem stays_allowed (odd : Bool) (p : Patch)
    (h : allowed odd p = true) (x y : Bool) :
    allowed (!odd) (advance odd p x y) = true := by
  cases p
  cases odd
  · exact even_step _ _ _ _ _ _ h
  · exact odd_step _ _ _ _ _ _ x y h

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private theorem state_invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc : cell 782 t 2 0 = false := dark _ _ _ _ _ _ _ ih.1
    have flip : oddTime (t+1) = !(oddTime t) := by
      unfold oddTime
      by_cases h : t % 2 = 1 <;> simp [h, show (t+1)%2 = 1 ↔ ¬t%2=1 by omega]
    refine ⟨?_, middle_next t ht ih.2 hc⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact stays_allowed _ _ ih.1 _ _

/-- All generations violating axial support in the single-seed evolution. -/
theorem exceptional_generations (t : ℕ) :
    (cell 782 t 1 0 = true ∧ cell 782 t 2 1 = false) ↔
      t ∈ ([1, 2, 7, 8, 17, 18] : List ℕ) := by
  by_cases ht : t < 22
  · rw [cell_eq_gridVal t (by omega) 1 0, cell_eq_gridVal t (by omega) 2 1]
    interval_cases t <;> decide
  · have support : cell 782 t 1 0 = true → cell 782 t 2 1 = true :=
      supports _ _ _ _ _ _ _ (state_invariant t (by omega)).1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨on, off⟩
      rw [support on] at off
      contradiction
    · omega

end Rule782Axis

theorem OMA.solution : OMA.R_oeis_a284027_R1_H2_R1.H1 := by
  intro t ht on
  cases h : OMA.S_oeis_a284027.cell 782 t 2 1 with
  | true => rfl
  | false =>
    have he := (Rule782Axis.exceptional_generations t).mp ⟨on,h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
