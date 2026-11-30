import Mathlib

/-!
# The Lyndon bracketing need not belong to a Serre Hall set

The example in MathOverflow question 296456 and the distinction in answer 350945.
https://mathoverflow.net/questions/296456
We use the alphabet 1 < 2 and the longest proper Lyndon suffix for standard bracketing.
-/

namespace OMA.S_mo_296456

inductive Word
  | letter : Fin 2 → Word
  | bracket : Word → Word → Word

def Word.length : Word → ℕ
  | .letter _ => 1
  | .bracket a b => a.length + b.length

def SerreHall (order : LinearOrder Word) (H : Set Word) : Prop :=
  (∀ {a b : Word}, a ∈ H → b ∈ H → a.length < b.length → order.lt a b) ∧
  (∀ i, Word.letter i ∈ H) ∧
  (∀ i j, Word.bracket (.letter i) (.letter j) ∈ H ↔
    order.lt (.letter i) (.letter j)) ∧
  (∀ w : Word, 3 ≤ w.length → (w ∈ H ↔
    ∃ a b c : Word, w = .bracket a (.bracket b c) ∧
      a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ Word.bracket b c ∈ H ∧
      order.le b a ∧ order.lt a (.bracket b c) ∧ order.lt b c))

def Lyndon (w : List (Fin 2)) : Prop :=
  w ≠ [] ∧ (List.range' 1 (w.length - 1)).all
    (fun k => decide (List.Lex (· < ·) w (w.drop k))) = true

instance (w : List (Fin 2)) : Decidable (Lyndon w) := by
  unfold Lyndon
  infer_instance

inductive StandardBracket : List (Fin 2) → Word → Prop
  | letter (i : Fin 2) : StandardBracket [i] (.letter i)
  | split {w : List (Fin 2)} {k : ℕ} {a b : Word}
      (hword : Lyndon w) (hk : k ∈ Finset.Ioo 0 w.length)
      (hfirst : (List.range' 1 (k - 1)).all
        (fun j => decide (¬ Lyndon (w.drop j))) = true)
      (ha : StandardBracket (w.take k) a)
      (hb : StandardBracket (w.drop k) b) :
      StandardBracket w (.bracket a b)

def exampleWord : Word :=
  .bracket (.letter 0) (.bracket (.letter 0)
    (.bracket (.bracket (.letter 0) (.letter 1)) (.letter 1)))

theorem main :
    Lyndon [0, 0, 0, 1, 1] ∧ StandardBracket [0, 0, 0, 1, 1] exampleWord ∧
      ∀ (order : LinearOrder Word) (H : Set Word),
        SerreHall order H → exampleWord ∉ H := by
  sorry

end OMA.S_mo_296456
