import OMAStatements.S_mo_269408

-- Crux: for every fuel k : Nat, polarity p : Bool, and finite games x y,
-- check k p x y = true implies le (denote x) (denote y) if p = true,
-- and implies ¬ le (denote x) (denote y) if p = false.

open OMA.S_mo_269408

namespace Particle

inductive Moves where
  | empty
  | one
  | two
  | sum (a b : Moves)

abbrev Moves.T : Moves → Type
  | .empty => Empty
  | .one => Unit
  | .two => Fin 2
  | .sum a b => a.T ⊕ b.T

def Moves.all : (m : Moves) → (m.T → Bool) → Bool
  | .empty, _ => true
  | .one, p => p ()
  | .two, p => p 0 && p 1
  | .sum a b, p => a.all (fun i => p (.inl i)) && b.all (fun i => p (.inr i))

def Moves.any : (m : Moves) → (m.T → Bool) → Bool
  | .empty, _ => false
  | .one, p => p ()
  | .two, p => p 0 || p 1
  | .sum a b, p => a.any (fun i => p (.inl i)) || b.any (fun i => p (.inr i))

theorem Moves.all_true (m : Moves) (p : m.T → Bool) :
    m.all p = true ↔ ∀ i, p i = true := by
  induction m with
  | empty => simp [all, T]
  | one =>
    exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
  | two => simp only [all, Bool.and_eq_true, Fin.forall_fin_two]
  | sum a b ha hb =>
    simp only [all, Bool.and_eq_true, ha, hb]
    exact (Sum.forall (p := fun i : a.T ⊕ b.T => p i = true)).symm

theorem Moves.any_true (m : Moves) (p : m.T → Bool) :
    m.any p = true ↔ ∃ i, p i = true := by
  induction m with
  | empty => simp [any, T]
  | one =>
    refine ⟨fun h => ⟨(), h⟩, ?_⟩
    rintro ⟨⟨⟩, h⟩
    exact h
  | two => simp only [any, Bool.or_eq_true, Fin.exists_fin_two]
  | sum a b ha hb =>
    simp only [any, Bool.or_eq_true, ha, hb]
    exact (Sum.exists (p := fun i : a.T ⊕ b.T => p i = true)).symm

inductive Game where
  | mk (l r : Moves) (L : l.T → Game) (R : r.T → Game)

def denote : Game → PG
  | .mk l r L R => .mk l.T r.T (fun i => denote (L i)) (fun j => denote (R j))

def negative : Game → Game
  | .mk l r L R => .mk r l (fun j => negative (R j)) (fun i => negative (L i))

noncomputable def plus : Game → Game → Game := fun x =>
  Game.rec (motive := fun _ => Game → Game)
    (fun xl xr _ _ ihxl ihxr y =>
      Game.rec (motive := fun _ => Game)
        (fun yl yr yL yR ihyl ihyr =>
          .mk (.sum xl yl) (.sum xr yr)
            (Sum.elim (fun i => ihxl i (.mk yl yr yL yR)) ihyl)
            (Sum.elim (fun i => ihxr i (.mk yl yr yL yR)) ihyr)) y) x

theorem denote_negative (x : Game) : denote (negative x) = PG.neg (denote x) := by
  induction x with
  | mk l r L R ihL ihR =>
    simp only [negative, denote, PG.neg, ihL, ihR]

theorem denote_plus (x y : Game) : denote (plus x y) = PG.add (denote x) (denote y) := by
  induction x generalizing y with
  | mk xl xr xL xR ihxl ihxr =>
    induction y with
    | mk yl yr yL yR ihyl ihyr =>
      simp only [plus, denote, PG.add]
      congr 1
      · funext i
        cases i with
        | inl i => exact ihxl i _
        | inr i => exact ihyl i
      · funext i
        cases i with
        | inl i => exact ihxr i _
        | inr i => exact ihyr i

theorem le_options (x y : PG) :
    PG.le x y ↔ (∀ i, ¬ PG.le y (x.mL i)) ∧ (∀ j, ¬ PG.le (y.mR j) x) := by
  conv_lhs => rw [PG.le, Sym2.GameAdd.recursion_eq]
  rfl

theorem denote_le (xl xr yl yr : Moves) (xL : xl.T → Game) (xR : xr.T → Game)
    (yL : yl.T → Game) (yR : yr.T → Game) :
    PG.le (denote (.mk xl xr xL xR)) (denote (.mk yl yr yL yR)) ↔
      (∀ i, ¬ PG.le (denote (.mk yl yr yL yR)) (denote (xL i))) ∧
      (∀ j, ¬ PG.le (denote (yR j)) (denote (.mk xl xr xL xR))) :=
  le_options _ _

def check : Nat → Bool → Game → Game → Bool
  | 0, _, _, _ => false
  | k + 1, true, .mk xl xr xL xR, .mk yl yr yL yR =>
    xl.all (fun i => check k false (.mk yl yr yL yR) (xL i)) &&
      yr.all (fun j => check k false (yR j) (.mk xl xr xL xR))
  | k + 1, false, .mk xl xr xL xR, .mk yl yr yL yR =>
    xl.any (fun i => check k true (.mk yl yr yL yR) (xL i)) ||
      yr.any (fun j => check k true (yR j) (.mk xl xr xL xR))

theorem check_sound (k : Nat) (p : Bool) (x y : Game) (h : check k p x y = true) :
    if p then PG.le (denote x) (denote y) else ¬ PG.le (denote x) (denote y) := by
  induction k generalizing p x y with
  | zero => simp [check] at h
  | succ k ih =>
    cases x with
    | mk xl xr xL xR =>
      cases y with
      | mk yl yr yL yR =>
        cases p with
        | false =>
          simp only [check, Bool.or_eq_true, Moves.any_true] at h
          simp only [Bool.false_eq_true, if_false, denote_le]
          rintro ⟨noLeft, noRight⟩
          rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
          · exact noLeft i (ih true _ _ hi)
          · exact noRight j (ih true _ _ hj)
        | true =>
          simp only [check, Bool.and_eq_true, Moves.all_true] at h
          simp only [if_true, denote_le]
          exact ⟨fun i => ih false _ _ (h.1 i), fun j => ih false _ _ (h.2 j)⟩

def zero : Game := .mk .empty .empty nofun nofun

def star : Game := .mk .one .one (fun _ => zero) (fun _ => zero)

def up : Game := .mk .one .one (fun _ => zero) (fun _ => star)

def nat : Nat → Game
  | 0 => zero
  | k + 1 => .mk .one .empty (fun _ => nat k) nofun

theorem denote_zero : denote zero = PG.zero := by
  unfold zero PG.zero
  rw [denote]
  congr 1 <;> (funext i; cases i)

theorem denote_star : denote star = PG.star := by
  simp only [star, PG.star, denote, denote_zero]

theorem denote_nat (k : Nat) : denote (nat k) = PG.nat k := by
  induction k with
  | zero => exact denote_zero
  | succ k ih =>
    simp only [nat, PG.nat, denote, ih]
    congr 1
    funext i
    cases i

noncomputable def gameA : Game :=
  .mk .one .one (fun _ => plus (nat 4) star) (fun _ => negative (nat 4))

def gameB : Game :=
  .mk .one .one (fun _ => nat 4) (fun _ => negative (nat 4))

noncomputable def gameG : Game := plus gameA (negative gameB)

noncomputable def gameC : Game :=
  .mk .two .two
    ![.mk .one .one (fun _ => plus (nat 8) star) (fun _ => star),
      .mk .one .one (fun _ => plus (nat 8) star) (fun _ => zero)]
    ![.mk .one .one (fun _ => zero) (fun _ => negative (nat 8)),
      .mk .one .one (fun _ => star) (fun _ => negative (nat 8))]

theorem denote_G : denote gameG = PG.G := by
  simp only [gameG, denote_plus, denote_negative, gameA, gameB, denote, denote_nat,
    denote_star, PG.G, PG.A, PG.B, PG.four_star]

theorem denote_C : denote gameC = PG.C := by
  change PG.mk (Fin 2) (Fin 2) _ _ = PG.C
  unfold PG.C
  congr 1
  · apply funext
    rw [Fin.forall_fin_two]
    constructor <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, denote, denote_plus,
        denote_nat, denote_star, denote_zero, PG.eight_star]
  · apply funext
    rw [Fin.forall_fin_two]
    constructor <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, denote, denote_negative,
        denote_nat, denote_star, denote_zero]

theorem denote_double_up : denote (plus up up) = PG.add PG.up PG.up := by
  simp only [denote_plus, up, PG.up, denote, denote_zero, denote_star]

end Particle

open Particle in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_269408.main := by
  change PG.Equiv PG.G PG.C ∧ _
  rw [← denote_G, ← denote_C, ← denote_zero, ← denote_star, ← denote_double_up]
  exact ⟨⟨check_sound 23 true gameG gameC (by decide),
           check_sound 23 true gameC gameG (by decide)⟩,
         check_sound 23 false gameG zero (by decide),
         check_sound 23 false zero gameG (by decide),
         check_sound 23 false gameG star (by decide),
         check_sound 23 false star gameG (by decide),
         check_sound 23 true gameG (plus up up) (by decide),
         check_sound 23 false (plus up up) gameG (by decide)⟩
