import OMAStatements.S_mo_361217

/-!
Disproof for `mo-361217`.

We exhibit two explicit 8-bit balanced cyclic Gray codes `tA` and `tB`
(constructed by two Robinson–Cohn / Bhat–Savage 4-layer lifts from the 4-bit
balanced cyclic Gray code) and prove they are not equivalent under bit
permutations, circular shifts, and reversals by comparing the invariant
`d2(t) = #{i : Fin 256 | t i = t (i + 2)}`, which equals `86` for `tA`
and `87` for `tB`. All finite verifications reduce in the Lean kernel at
recursion depth 8 without `native_decide`.
-/

namespace OMA_mo_361217

open OMA.S_mo_361217

private structure W where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

private def zeroW : W := W.mk false false false false false false false false

private def getBit (w : W) (b : Fin 8) : Bool :=
  match b.val with
  | 0 => w.b0
  | 1 => w.b1
  | 2 => w.b2
  | 3 => w.b3
  | 4 => w.b4
  | 5 => w.b5
  | 6 => w.b6
  | _ => w.b7

private def flipBit (w : W) (b : Fin 8) : W :=
  match b.val with
  | 0 => { w with b0 := !w.b0 }
  | 1 => { w with b1 := !w.b1 }
  | 2 => { w with b2 := !w.b2 }
  | 3 => { w with b3 := !w.b3 }
  | 4 => { w with b4 := !w.b4 }
  | 5 => { w with b5 := !w.b5 }
  | 6 => { w with b6 := !w.b6 }
  | _ => { w with b7 := !w.b7 }

private lemma getBit_flipBit (w : W) (a b : Fin 8) :
    getBit (flipBit w a) b = xor (getBit w b) (decide (a = b)) := by
  rcases w with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  fin_cases a <;> fin_cases b <;> simp [flipBit, getBit]

private lemma W_eq_of_getBit {w₁ w₂ : W} (h : ∀ b : Fin 8, getBit w₁ b = getBit w₂ b) :
    w₁ = w₂ := by
  rcases w₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases w₂ with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [getBit] at h0 h1 h2 h3 h4 h5 h6 h7
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

private inductive T (α : Type) where
  | leaf : α → T α
  | node : T α → T α → T α

/-- Lookup in a complete binary tree of size `2^d` indexed by `n < 2^d` via structural recursion on `d`. -/
private def T.getNat {α : Type} : ℕ → T α → ℕ → α
  | _, T.leaf a, _ => a
  | 0, T.node l _, _ => T.getNat 0 l 0
  | d + 1, T.node l r, n =>
    let half := 2 ^ d
    if n < half then T.getNat d l n else T.getNat d r (n - half)

/-- Lookup in a complete binary tree of size `256` indexed by `w : W` (MSB `b7` at root). -/
private def T.step {α : Type} (b : Bool) : T α → T α
  | T.leaf a => T.leaf a
  | T.node l r => if b then r else l

private def T.val {α : Type} : T α → α
  | T.leaf a => a
  | T.node l _ => T.val l

private def T.getW {α : Type} (tr : T α) (w : W) : α :=
  T.val (T.step w.b0 (T.step w.b1 (T.step w.b2 (T.step w.b3
    (T.step w.b4 (T.step w.b5 (T.step w.b6 (T.step w.b7 tr))))))))

private def treeA_0 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (0))) (T.node (T.leaf (1)) (T.leaf (0)))) (T.node (T.node (T.leaf (2)) (T.leaf (0))) (T.node (T.leaf (3)) (T.leaf (2))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (3)) (T.leaf (1))) (T.node (T.leaf (2)) (T.leaf (1)))))
private def treeA_1 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (1))) (T.node (T.leaf (2)) (T.leaf (5)))) (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (4)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (3)) (T.leaf (4))) (T.node (T.leaf (3)) (T.leaf (0)))))
private def treeA_2 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (3)) (T.leaf (5))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (3)) (T.leaf (2))) (T.node (T.leaf (5)) (T.leaf (4))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (5)) (T.leaf (2)))) (T.node (T.node (T.leaf (5)) (T.leaf (4))) (T.node (T.leaf (3)) (T.leaf (4)))))
private def treeA_3 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (5)) (T.leaf (4)))) (T.node (T.node (T.leaf (2)) (T.leaf (4))) (T.node (T.leaf (5)) (T.leaf (0))))) (T.node (T.node (T.node (T.leaf (5)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (4)))) (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (5)) (T.leaf (4)))))
private def treeA_4 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (6)) (T.leaf (4))) (T.node (T.leaf (5)) (T.leaf (0)))) (T.node (T.node (T.leaf (5)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (4))))) (T.node (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (5)) (T.leaf (4)))) (T.node (T.node (T.leaf (2)) (T.leaf (7))) (T.node (T.leaf (2)) (T.leaf (4)))))
private def treeA_5 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (5)) (T.leaf (4)))) (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (5)) (T.leaf (0))))) (T.node (T.node (T.node (T.leaf (5)) (T.leaf (4))) (T.node (T.leaf (6)) (T.leaf (4)))) (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (5)) (T.leaf (4)))))
private def treeA_6 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (5)) (T.leaf (0)))) (T.node (T.node (T.leaf (5)) (T.leaf (4))) (T.node (T.leaf (2)) (T.leaf (4))))) (T.node (T.node (T.node (T.leaf (5)) (T.leaf (0))) (T.node (T.leaf (6)) (T.leaf (0)))) (T.node (T.node (T.leaf (5)) (T.leaf (7))) (T.node (T.leaf (5)) (T.leaf (0)))))
private def treeA_7 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (5)) (T.leaf (7))) (T.node (T.leaf (6)) (T.leaf (4)))) (T.node (T.node (T.leaf (3)) (T.leaf (6))) (T.node (T.leaf (3)) (T.leaf (7))))) (T.node (T.node (T.node (T.leaf (3)) (T.leaf (4))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (5)) (T.leaf (2))) (T.node (T.leaf (6)) (T.leaf (2)))))
private def treeA_8 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (2))) (T.node (T.leaf (5)) (T.leaf (7)))) (T.node (T.node (T.leaf (6)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (7))) (T.node (T.leaf (1)) (T.leaf (4)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (5)) (T.leaf (2)))))
private def treeA_9 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (3)) (T.leaf (0))) (T.node (T.leaf (3)) (T.leaf (6)))) (T.node (T.node (T.leaf (3)) (T.leaf (0))) (T.node (T.leaf (3)) (T.leaf (2))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (2))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (3)) (T.leaf (5))) (T.node (T.leaf (3)) (T.leaf (0)))))
private def treeA_10 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (3)) (T.leaf (7))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (3)) (T.leaf (6))) (T.node (T.leaf (3)) (T.leaf (0))))) (T.node (T.node (T.node (T.leaf (3)) (T.leaf (4))) (T.node (T.leaf (3)) (T.leaf (0)))) (T.node (T.node (T.leaf (6)) (T.leaf (0))) (T.node (T.leaf (3)) (T.leaf (7)))))
private def treeA_11 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (3)) (T.leaf (0))) (T.node (T.leaf (3)) (T.leaf (1)))) (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (7)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (6)) (T.leaf (1)))) (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (4)) (T.leaf (1)))))
private def treeA_12 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (2)) (T.leaf (6))) (T.node (T.leaf (2)) (T.leaf (1)))) (T.node (T.node (T.leaf (7)) (T.leaf (1))) (T.node (T.leaf (2)) (T.leaf (5))))) (T.node (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (7)) (T.leaf (1)))) (T.node (T.node (T.leaf (2)) (T.leaf (6))) (T.node (T.leaf (2)) (T.leaf (1)))))
private def treeA_13 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (1)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (2)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (1))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (3)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (0)))))
private def treeA_14 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (3)) (T.leaf (6)))) (T.node (T.node (T.leaf (7)) (T.leaf (2))) (T.node (T.leaf (7)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (2)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (3)) (T.leaf (6)))))
private def treeA_15 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (0))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (2)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (0))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (1)) (T.leaf (6)))) (T.node (T.node (T.leaf (7)) (T.leaf (0))) (T.node (T.leaf (7)) (T.leaf (6)))))
private def treeA : T (Fin 8) := T.node (T.node (T.node (T.node (treeA_0) (treeA_1)) (T.node (treeA_2) (treeA_3))) (T.node (T.node (treeA_4) (treeA_5)) (T.node (treeA_6) (treeA_7)))) (T.node (T.node (T.node (treeA_8) (treeA_9)) (T.node (treeA_10) (treeA_11))) (T.node (T.node (treeA_12) (treeA_13)) (T.node (treeA_14) (treeA_15))))

private def treeWA_0 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false false false false false false)) (T.leaf (W.mk false false false false false false false true))) (T.node (T.leaf (W.mk true false false false false false false true)) (T.leaf (W.mk true true false false false false false true)))) (T.node (T.node (T.leaf (W.mk false true false false false false false true)) (T.leaf (W.mk false true true false false false false true))) (T.node (T.leaf (W.mk true true true false false false false true)) (T.leaf (W.mk true true true true false false false true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false true false false false true)) (T.leaf (W.mk true false false true false false false true))) (T.node (T.leaf (W.mk true false true true false false false true)) (T.leaf (W.mk true false true false false false false true)))) (T.node (T.node (T.leaf (W.mk false false true false false false false true)) (T.leaf (W.mk false false true true false false false true))) (T.node (T.leaf (W.mk false true true true false false false true)) (T.leaf (W.mk false true false true false false false true)))))
private def treeWA_1 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false true false false false true)) (T.leaf (W.mk false false false true true false false true))) (T.node (T.leaf (W.mk false true false true true false false true)) (T.leaf (W.mk false true true true true false false true)))) (T.node (T.node (T.leaf (W.mk false true true true true true false true)) (T.leaf (W.mk false true false true true true false true))) (T.node (T.leaf (W.mk false false false true true true false true)) (T.leaf (W.mk false false false true false true false true))))) (T.node (T.node (T.node (T.leaf (W.mk false true false true false true false true)) (T.leaf (W.mk false true true true false true false true))) (T.node (T.leaf (W.mk false false true true false true false true)) (T.leaf (W.mk false false true false false true false true)))) (T.node (T.node (T.leaf (W.mk true false true false false true false true)) (T.leaf (W.mk true false true true false true false true))) (T.node (T.leaf (W.mk true false true true true true false true)) (T.leaf (W.mk true false true false true true false true)))))
private def treeWA_2 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false true false true true false true)) (T.leaf (W.mk false false true true true true false true))) (T.node (T.leaf (W.mk false false true true true false false true)) (T.leaf (W.mk false false true false true false false true)))) (T.node (T.node (T.leaf (W.mk true false true false true false false true)) (T.leaf (W.mk true false true true true false false true))) (T.node (T.leaf (W.mk true false false true true false false true)) (T.leaf (W.mk true false false true true true false true))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true false true false true)) (T.leaf (W.mk true true false true false true false true))) (T.node (T.leaf (W.mk true true false true true true false true)) (T.leaf (W.mk true true false true true false false true)))) (T.node (T.node (T.leaf (W.mk true true true true true false false true)) (T.leaf (W.mk true true true true true true false true))) (T.node (T.leaf (W.mk true true true true false true false true)) (T.leaf (W.mk true true true false false true false true)))))
private def treeWA_3 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true false true true false true)) (T.leaf (W.mk true true true false true false false true))) (T.node (T.leaf (W.mk false true true false true false false true)) (T.leaf (W.mk false true true false true true false true)))) (T.node (T.node (T.leaf (W.mk false true true false false true false true)) (T.leaf (W.mk false true false false false true false true))) (T.node (T.leaf (W.mk false true false false true true false true)) (T.leaf (W.mk false true false false true false false true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false false true false false true)) (T.leaf (W.mk true true false false true true false true))) (T.node (T.leaf (W.mk true true false false false true false true)) (T.leaf (W.mk true false false false false true false true)))) (T.node (T.node (T.leaf (W.mk true false false false true true false true)) (T.leaf (W.mk true false false false true false false true))) (T.node (T.leaf (W.mk false false false false true false false true)) (T.leaf (W.mk false false false false true true false true)))))
private def treeWA_4 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false false false true false true)) (T.leaf (W.mk false false false false false true true true))) (T.node (T.leaf (W.mk false false false false true true true true)) (T.leaf (W.mk false false false false true false true true)))) (T.node (T.node (T.leaf (W.mk true false false false true false true true)) (T.leaf (W.mk true false false false true true true true))) (T.node (T.leaf (W.mk true false false false false true true true)) (T.leaf (W.mk true true false false false true true true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false false true true true true)) (T.leaf (W.mk true true false false true false true true))) (T.node (T.leaf (W.mk false true false false true false true true)) (T.leaf (W.mk false true false false true true true true)))) (T.node (T.node (T.leaf (W.mk false true false false false true true true)) (T.leaf (W.mk false true true false false true true true))) (T.node (T.leaf (W.mk false true true false false true true false)) (T.leaf (W.mk false true false false false true true false)))))
private def treeWA_5 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false true false false true true true false)) (T.leaf (W.mk false true false false true false true false))) (T.node (T.leaf (W.mk true true false false true false true false)) (T.leaf (W.mk true true false false true true true false)))) (T.node (T.node (T.leaf (W.mk true true false false false true true false)) (T.leaf (W.mk true false false false false true true false))) (T.node (T.leaf (W.mk true false false false true true true false)) (T.leaf (W.mk true false false false true false true false))))) (T.node (T.node (T.node (T.leaf (W.mk false false false false true false true false)) (T.leaf (W.mk false false false false true true true false))) (T.node (T.leaf (W.mk false false false false false true true false)) (T.leaf (W.mk false false false false false true false false)))) (T.node (T.node (T.leaf (W.mk false false false false true true false false)) (T.leaf (W.mk false false false false true false false false))) (T.node (T.leaf (W.mk true false false false true false false false)) (T.leaf (W.mk true false false false true true false false)))))
private def treeWA_6 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false false false false true false false)) (T.leaf (W.mk true true false false false true false false))) (T.node (T.leaf (W.mk true true false false true true false false)) (T.leaf (W.mk true true false false true false false false)))) (T.node (T.node (T.leaf (W.mk false true false false true false false false)) (T.leaf (W.mk false true false false true true false false))) (T.node (T.leaf (W.mk false true false false false true false false)) (T.leaf (W.mk false true true false false true false false))))) (T.node (T.node (T.node (T.leaf (W.mk false true true false true true false false)) (T.leaf (W.mk false true true false true false false false))) (T.node (T.leaf (W.mk true true true false true false false false)) (T.leaf (W.mk true true true false true false true false)))) (T.node (T.node (T.leaf (W.mk false true true false true false true false)) (T.leaf (W.mk false true true false true true true false))) (T.node (T.leaf (W.mk false true true false true true true true)) (T.leaf (W.mk false true true false true false true true)))))
private def treeWA_7 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true false true false true true)) (T.leaf (W.mk true true true false true true true true))) (T.node (T.leaf (W.mk true true true false true true true false)) (T.leaf (W.mk true true true false true true false false)))) (T.node (T.node (T.leaf (W.mk true true true false false true false false)) (T.leaf (W.mk true true true true false true false false))) (T.node (T.leaf (W.mk true true true true false true true false)) (T.leaf (W.mk true true true false false true true false))))) (T.node (T.node (T.node (T.leaf (W.mk true true true false false true true true)) (T.leaf (W.mk true true true true false true true true))) (T.node (T.leaf (W.mk true true true true true true true true)) (T.leaf (W.mk true true true true true true true false)))) (T.node (T.node (T.leaf (W.mk true true true true true true false false)) (T.leaf (W.mk true true true true true false false false))) (T.node (T.leaf (W.mk true true false true true false false false)) (T.leaf (W.mk true true false true true false true false)))))
private def treeWA_8 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true true true false true false)) (T.leaf (W.mk true true true true true false true true))) (T.node (T.leaf (W.mk true true false true true false true true)) (T.leaf (W.mk true true false true true true true true)))) (T.node (T.node (T.leaf (W.mk true true false true true true true false)) (T.leaf (W.mk true true false true true true false false))) (T.node (T.leaf (W.mk true true false true false true false false)) (T.leaf (W.mk true false false true false true false false))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true false true true false)) (T.leaf (W.mk true true false true false true true false))) (T.node (T.leaf (W.mk true true false true false true true true)) (T.leaf (W.mk true false false true false true true true)))) (T.node (T.node (T.leaf (W.mk true false false true true true true true)) (T.leaf (W.mk true false false true true true true false))) (T.node (T.leaf (W.mk true false false true true true false false)) (T.leaf (W.mk true false false true true false false false)))))
private def treeWA_9 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false true true true false false false)) (T.leaf (W.mk true false true false true false false false))) (T.node (T.leaf (W.mk false false true false true false false false)) (T.leaf (W.mk false false true true true false false false)))) (T.node (T.node (T.leaf (W.mk false false true true true false true false)) (T.leaf (W.mk false false true false true false true false))) (T.node (T.leaf (W.mk true false true false true false true false)) (T.leaf (W.mk true false true true true false true false))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true true false true false)) (T.leaf (W.mk true false false true true false true true))) (T.node (T.leaf (W.mk true false true true true false true true)) (T.leaf (W.mk true false true false true false true true)))) (T.node (T.node (T.leaf (W.mk false false true false true false true true)) (T.leaf (W.mk false false true true true false true true))) (T.node (T.leaf (W.mk false false true true true true true true)) (T.leaf (W.mk false false true false true true true true)))))
private def treeWA_10 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false true false true true true true)) (T.leaf (W.mk true false true true true true true true))) (T.node (T.leaf (W.mk true false true true true true true false)) (T.leaf (W.mk true false true false true true true false)))) (T.node (T.node (T.leaf (W.mk false false true false true true true false)) (T.leaf (W.mk false false true true true true true false))) (T.node (T.leaf (W.mk false false true true true true false false)) (T.leaf (W.mk false false true false true true false false))))) (T.node (T.node (T.node (T.leaf (W.mk true false true false true true false false)) (T.leaf (W.mk true false true true true true false false))) (T.node (T.leaf (W.mk true false true true false true false false)) (T.leaf (W.mk true false true false false true false false)))) (T.node (T.node (T.leaf (W.mk false false true false false true false false)) (T.leaf (W.mk false false true false false true true false))) (T.node (T.leaf (W.mk true false true false false true true false)) (T.leaf (W.mk true false true true false true true false)))))
private def treeWA_11 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false true true false true true true)) (T.leaf (W.mk true false true false false true true true))) (T.node (T.leaf (W.mk false false true false false true true true)) (T.leaf (W.mk false false true true false true true true)))) (T.node (T.node (T.leaf (W.mk false true true true false true true true)) (T.leaf (W.mk false true false true false true true true))) (T.node (T.leaf (W.mk false false false true false true true true)) (T.leaf (W.mk false false false true false true true false))))) (T.node (T.node (T.node (T.leaf (W.mk false true false true false true true false)) (T.leaf (W.mk false true true true false true true false))) (T.node (T.leaf (W.mk false false true true false true true false)) (T.leaf (W.mk false false true true false true false false)))) (T.node (T.node (T.leaf (W.mk false true true true false true false false)) (T.leaf (W.mk false true false true false true false false))) (T.node (T.leaf (W.mk false false false true false true false false)) (T.leaf (W.mk false false false true true true false false)))))
private def treeWA_12 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false true false true true true false false)) (T.leaf (W.mk false true true true true true false false))) (T.node (T.leaf (W.mk false true true true true true true false)) (T.leaf (W.mk false true false true true true true false)))) (T.node (T.node (T.leaf (W.mk false false false true true true true false)) (T.leaf (W.mk false false false true true true true true))) (T.node (T.leaf (W.mk false true false true true true true true)) (T.leaf (W.mk false true true true true true true true))))) (T.node (T.node (T.node (T.leaf (W.mk false true true true true false true true)) (T.leaf (W.mk false true false true true false true true))) (T.node (T.leaf (W.mk false false false true true false true true)) (T.leaf (W.mk false false false true true false true false)))) (T.node (T.node (T.leaf (W.mk false true false true true false true false)) (T.leaf (W.mk false true true true true false true false))) (T.node (T.leaf (W.mk false true true true true false false false)) (T.leaf (W.mk false true false true true false false false)))))
private def treeWA_13 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false true true false false false)) (T.leaf (W.mk false false false true false false false false))) (T.node (T.leaf (W.mk false false false true false false true false)) (T.leaf (W.mk false false false true false false true true)))) (T.node (T.node (T.leaf (W.mk false true false true false false true true)) (T.leaf (W.mk false true false true false false true false))) (T.node (T.leaf (W.mk false true false true false false false false)) (T.leaf (W.mk false true true true false false false false))))) (T.node (T.node (T.node (T.leaf (W.mk false true true true false false true false)) (T.leaf (W.mk false true true true false false true true))) (T.node (T.leaf (W.mk false false true true false false true true)) (T.leaf (W.mk false false true true false false true false)))) (T.node (T.node (T.leaf (W.mk false false true true false false false false)) (T.leaf (W.mk false false true false false false false false))) (T.node (T.leaf (W.mk false false true false false false true false)) (T.leaf (W.mk false false true false false false true true)))))
private def treeWA_14 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false true false false false true true)) (T.leaf (W.mk true false true false false false true false))) (T.node (T.leaf (W.mk true false true false false false false false)) (T.leaf (W.mk true false true true false false false false)))) (T.node (T.node (T.leaf (W.mk true false true true false false true false)) (T.leaf (W.mk true false true true false false true true))) (T.node (T.leaf (W.mk true false false true false false true true)) (T.leaf (W.mk true false false true false false true false))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true false false false false)) (T.leaf (W.mk true true false true false false false false))) (T.node (T.leaf (W.mk true true false true false false true false)) (T.leaf (W.mk true true false true false false true true)))) (T.node (T.node (T.leaf (W.mk true true true true false false true true)) (T.leaf (W.mk true true true true false false true false))) (T.node (T.leaf (W.mk true true true true false false false false)) (T.leaf (W.mk true true true false false false false false)))))
private def treeWA_15 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true false false false true false)) (T.leaf (W.mk true true true false false false true true))) (T.node (T.leaf (W.mk false true true false false false true true)) (T.leaf (W.mk false true true false false false true false)))) (T.node (T.node (T.leaf (W.mk false true true false false false false false)) (T.leaf (W.mk false true false false false false false false))) (T.node (T.leaf (W.mk false true false false false false true false)) (T.leaf (W.mk false true false false false false true true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false false false false true true)) (T.leaf (W.mk true true false false false false true false))) (T.node (T.leaf (W.mk true true false false false false false false)) (T.leaf (W.mk true false false false false false false false)))) (T.node (T.node (T.leaf (W.mk true false false false false false true false)) (T.leaf (W.mk true false false false false false true true))) (T.node (T.leaf (W.mk false false false false false false true true)) (T.leaf (W.mk false false false false false false true false)))))
private def treeWA : T W := T.node (T.node (T.node (T.node (treeWA_0) (treeWA_1)) (T.node (treeWA_2) (treeWA_3))) (T.node (T.node (treeWA_4) (treeWA_5)) (T.node (treeWA_6) (treeWA_7)))) (T.node (T.node (T.node (treeWA_8) (treeWA_9)) (T.node (treeWA_10) (treeWA_11))) (T.node (T.node (treeWA_12) (treeWA_13)) (T.node (treeWA_14) (treeWA_15))))

private def treeInvA_0 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (251))) (T.node (T.leaf (245)) (T.leaf (250)))) (T.node (T.node (T.leaf (221)) (T.leaf (226))) (T.node (T.leaf (244)) (T.leaf (239))))) (T.node (T.node (T.node (T.leaf (209)) (T.leaf (232))) (T.node (T.leaf (214)) (T.leaf (233)))) (T.node (T.node (T.leaf (220)) (T.leaf (227))) (T.node (T.leaf (215)) (T.leaf (238)))))
private def treeInvA_1 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (93)) (T.leaf (94))) (T.node (T.leaf (100)) (T.leaf (99)))) (T.node (T.node (T.leaf (146)) (T.leaf (145))) (T.node (T.leaf (105)) (T.leaf (106))))) (T.node (T.node (T.node (T.leaf (208)) (T.leaf (143))) (T.node (T.leaf (207)) (T.leaf (126)))) (T.node (T.node (T.leaf (147)) (T.leaf (144))) (T.node (T.leaf (206)) (T.leaf (125)))))
private def treeInvA_2 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (91)) (T.leaf (96))) (T.node (T.leaf (102)) (T.leaf (97)))) (T.node (T.node (T.leaf (172)) (T.leaf (171))) (T.node (T.leaf (103)) (T.leaf (116))))) (T.node (T.node (T.node (T.leaf (190)) (T.leaf (135))) (T.node (T.leaf (189)) (T.leaf (134)))) (T.node (T.node (T.leaf (187)) (T.leaf (170))) (T.node (T.leaf (188)) (T.leaf (117)))))
private def treeInvA_3 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (92)) (T.leaf (95))) (T.node (T.leaf (101)) (T.leaf (98)))) (T.node (T.node (T.leaf (167)) (T.leaf (168))) (T.node (T.leaf (104)) (T.leaf (115))))) (T.node (T.node (T.node (T.leaf (191)) (T.leaf (142))) (T.node (T.leaf (192)) (T.leaf (133)))) (T.node (T.node (T.leaf (166)) (T.leaf (169))) (T.node (T.leaf (193)) (T.leaf (124)))))
private def treeInvA_4 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (255)) (T.leaf (252))) (T.node (T.leaf (246)) (T.leaf (249)))) (T.node (T.node (T.leaf (222)) (T.leaf (225))) (T.node (T.leaf (243)) (T.leaf (240))))) (T.node (T.node (T.node (T.leaf (210)) (T.leaf (231))) (T.node (T.leaf (213)) (T.leaf (234)))) (T.node (T.node (T.leaf (219)) (T.leaf (228))) (T.node (T.leaf (216)) (T.leaf (237)))))
private def treeInvA_5 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (88)) (T.leaf (87))) (T.node (T.leaf (81)) (T.leaf (82)))) (T.node (T.node (T.leaf (149)) (T.leaf (150))) (T.node (T.leaf (108)) (T.leaf (107))))) (T.node (T.node (T.node (T.leaf (203)) (T.leaf (152))) (T.node (T.leaf (204)) (T.leaf (127)))) (T.node (T.node (T.leaf (148)) (T.leaf (151))) (T.node (T.leaf (205)) (T.leaf (128)))))
private def treeInvA_6 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (90)) (T.leaf (85))) (T.node (T.leaf (79)) (T.leaf (84)))) (T.node (T.node (T.leaf (173)) (T.leaf (174))) (T.node (T.leaf (78)) (T.leaf (119))))) (T.node (T.node (T.node (T.leaf (183)) (T.leaf (136))) (T.node (T.leaf (184)) (T.leaf (137)))) (T.node (T.node (T.leaf (186)) (T.leaf (175))) (T.node (T.leaf (185)) (T.leaf (118)))))
private def treeInvA_7 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (89)) (T.leaf (86))) (T.node (T.leaf (80)) (T.leaf (83)))) (T.node (T.node (T.leaf (164)) (T.leaf (163))) (T.node (T.leaf (109)) (T.leaf (114))))) (T.node (T.node (T.node (T.leaf (196)) (T.leaf (141))) (T.node (T.leaf (195)) (T.leaf (132)))) (T.node (T.node (T.leaf (165)) (T.leaf (162))) (T.node (T.leaf (194)) (T.leaf (123)))))
private def treeInvA_8 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (4)) (T.leaf (3)))) (T.node (T.node (T.leaf (12)) (T.leaf (11))) (T.node (T.leaf (5)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (16)) (T.leaf (9))) (T.node (T.leaf (15)) (T.leaf (8)))) (T.node (T.node (T.leaf (13)) (T.leaf (10))) (T.node (T.leaf (14)) (T.leaf (7)))))
private def treeInvA_9 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (62)) (T.leaf (61))) (T.node (T.leaf (55)) (T.leaf (56)))) (T.node (T.node (T.leaf (35)) (T.leaf (36))) (T.node (T.leaf (50)) (T.leaf (49))))) (T.node (T.node (T.node (T.leaf (17)) (T.leaf (38))) (T.node (T.leaf (18)) (T.leaf (43)))) (T.node (T.node (T.leaf (34)) (T.leaf (37))) (T.node (T.leaf (19)) (T.leaf (44)))))
private def treeInvA_10 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (64)) (T.leaf (59))) (T.node (T.leaf (53)) (T.leaf (58)))) (T.node (T.node (T.leaf (27)) (T.leaf (28))) (T.node (T.leaf (52)) (T.leaf (47))))) (T.node (T.node (T.node (T.leaf (23)) (T.leaf (40))) (T.node (T.leaf (24)) (T.leaf (41)))) (T.node (T.node (T.leaf (26)) (T.leaf (29))) (T.node (T.leaf (25)) (T.leaf (46)))))
private def treeInvA_11 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (63)) (T.leaf (60))) (T.node (T.leaf (54)) (T.leaf (57)))) (T.node (T.node (T.leaf (32)) (T.leaf (31))) (T.node (T.leaf (51)) (T.leaf (48))))) (T.node (T.node (T.node (T.leaf (22)) (T.leaf (39))) (T.node (T.leaf (21)) (T.leaf (42)))) (T.node (T.node (T.leaf (33)) (T.leaf (30))) (T.node (T.leaf (20)) (T.leaf (45)))))
private def treeInvA_12 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (254)) (T.leaf (253))) (T.node (T.leaf (247)) (T.leaf (248)))) (T.node (T.node (T.leaf (223)) (T.leaf (224))) (T.node (T.leaf (242)) (T.leaf (241))))) (T.node (T.node (T.node (T.leaf (211)) (T.leaf (230))) (T.node (T.leaf (212)) (T.leaf (235)))) (T.node (T.node (T.leaf (218)) (T.leaf (229))) (T.node (T.leaf (217)) (T.leaf (236)))))
private def treeInvA_13 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (67)) (T.leaf (68))) (T.node (T.leaf (74)) (T.leaf (73)))) (T.node (T.node (T.leaf (156)) (T.leaf (155))) (T.node (T.leaf (111)) (T.leaf (112))))) (T.node (T.node (T.node (T.leaf (202)) (T.leaf (153))) (T.node (T.leaf (201)) (T.leaf (130)))) (T.node (T.node (T.leaf (157)) (T.leaf (154))) (T.node (T.leaf (200)) (T.leaf (129)))))
private def treeInvA_14 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (65)) (T.leaf (70))) (T.node (T.leaf (76)) (T.leaf (71)))) (T.node (T.node (T.leaf (178)) (T.leaf (177))) (T.node (T.leaf (77)) (T.leaf (120))))) (T.node (T.node (T.node (T.leaf (182)) (T.leaf (139))) (T.node (T.leaf (181)) (T.leaf (138)))) (T.node (T.node (T.leaf (179)) (T.leaf (176))) (T.node (T.leaf (180)) (T.leaf (121)))))
private def treeInvA_15 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (66)) (T.leaf (69))) (T.node (T.leaf (75)) (T.leaf (72)))) (T.node (T.node (T.leaf (159)) (T.leaf (160))) (T.node (T.leaf (110)) (T.leaf (113))))) (T.node (T.node (T.node (T.leaf (197)) (T.leaf (140))) (T.node (T.leaf (198)) (T.leaf (131)))) (T.node (T.node (T.leaf (158)) (T.leaf (161))) (T.node (T.leaf (199)) (T.leaf (122)))))
private def treeInvA : T (Fin 256) := T.node (T.node (T.node (T.node (treeInvA_0) (treeInvA_1)) (T.node (treeInvA_2) (treeInvA_3))) (T.node (T.node (treeInvA_4) (treeInvA_5)) (T.node (treeInvA_6) (treeInvA_7)))) (T.node (T.node (T.node (treeInvA_8) (treeInvA_9)) (T.node (treeInvA_10) (treeInvA_11))) (T.node (T.node (treeInvA_12) (treeInvA_13)) (T.node (treeInvA_14) (treeInvA_15))))

private def treeB_0 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (1))) (T.node (T.leaf (0)) (T.leaf (2)))) (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (2)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (2)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (3)))) (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (1)) (T.leaf (4)))))
private def treeB_1 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (5)) (T.leaf (2)))) (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (6)) (T.leaf (4))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (5)) (T.leaf (2)))) (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (2)))))
private def treeB_2 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (1)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (3)))) (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (2)) (T.leaf (3))))) (T.node (T.node (T.node (T.leaf (0)) (T.leaf (2))) (T.node (T.leaf (0)) (T.leaf (1)))) (T.node (T.node (T.leaf (0)) (T.leaf (7))) (T.node (T.leaf (0)) (T.leaf (1)))))
private def treeB_3 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (2))) (T.node (T.leaf (0)) (T.leaf (3)))) (T.node (T.node (T.leaf (2)) (T.leaf (1))) (T.node (T.leaf (2)) (T.leaf (3))))) (T.node (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (1)) (T.leaf (2)))) (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (2)))))
private def treeB_4 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (5)) (T.leaf (2))) (T.node (T.leaf (1)) (T.leaf (4)))) (T.node (T.node (T.leaf (1)) (T.leaf (7))) (T.node (T.leaf (6)) (T.leaf (2))))) (T.node (T.node (T.node (T.leaf (6)) (T.leaf (7))) (T.node (T.leaf (1)) (T.leaf (3)))) (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (4)) (T.leaf (3)))))
private def treeB_5 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (7))) (T.node (T.leaf (0)) (T.leaf (3)))) (T.node (T.node (T.leaf (4)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (3))))) (T.node (T.node (T.node (T.leaf (6)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (3)))) (T.node (T.node (T.leaf (4)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (3)))))
private def treeB_6 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (5)) (T.leaf (6))) (T.node (T.leaf (5)) (T.leaf (7)))) (T.node (T.node (T.leaf (5)) (T.leaf (3))) (T.node (T.leaf (7)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (0)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (3)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (2)) (T.leaf (5)))))
private def treeB_7 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (4)) (T.leaf (5)))) (T.node (T.node (T.leaf (7)) (T.leaf (5))) (T.node (T.leaf (4)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (4)) (T.leaf (5)))) (T.node (T.node (T.leaf (6)) (T.leaf (5))) (T.node (T.leaf (7)) (T.leaf (5)))))
private def treeB_8 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (2)) (T.leaf (5))) (T.node (T.leaf (7)) (T.leaf (5)))) (T.node (T.node (T.leaf (6)) (T.leaf (5))) (T.node (T.leaf (4)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (3))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (5)))))
private def treeB_9 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (0)) (T.leaf (6)))) (T.node (T.node (T.leaf (7)) (T.leaf (5))) (T.node (T.leaf (7)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (2)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (4)) (T.leaf (6)))))
private def treeB_10 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (7)) (T.leaf (5))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (0)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (5))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (4)) (T.leaf (6)))) (T.node (T.node (T.leaf (7)) (T.leaf (1))) (T.node (T.leaf (7)) (T.leaf (6)))))
private def treeB_11 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (5)))) (T.node (T.node (T.leaf (7)) (T.leaf (6))) (T.node (T.leaf (0)) (T.leaf (6))))) (T.node (T.node (T.node (T.leaf (7)) (T.leaf (5))) (T.node (T.leaf (7)) (T.leaf (6)))) (T.node (T.node (T.leaf (4)) (T.leaf (6))) (T.node (T.leaf (7)) (T.leaf (6)))))
private def treeB_12 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (5))) (T.node (T.leaf (0)) (T.leaf (5)))) (T.node (T.node (T.leaf (4)) (T.leaf (1))) (T.node (T.leaf (4)) (T.leaf (5))))) (T.node (T.node (T.node (T.leaf (0)) (T.leaf (5))) (T.node (T.leaf (4)) (T.leaf (2)))) (T.node (T.node (T.leaf (4)) (T.leaf (5))) (T.node (T.leaf (0)) (T.leaf (5)))))
private def treeB_13 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (4)) (T.leaf (3))) (T.node (T.leaf (4)) (T.leaf (5)))) (T.node (T.node (T.leaf (2)) (T.leaf (5))) (T.node (T.leaf (4)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (4)) (T.leaf (5))) (T.node (T.leaf (2)) (T.leaf (3)))) (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (5)) (T.leaf (3)))))
private def treeB_14 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (4)) (T.leaf (3)))) (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (1)) (T.leaf (2))))) (T.node (T.node (T.node (T.leaf (1)) (T.leaf (4))) (T.node (T.leaf (1)) (T.leaf (2)))) (T.node (T.node (T.leaf (5)) (T.leaf (2))) (T.node (T.leaf (1)) (T.leaf (4)))))
private def treeB_15 : T (Fin 8) := T.node (T.node (T.node (T.node (T.leaf (1)) (T.leaf (2))) (T.node (T.leaf (1)) (T.leaf (3)))) (T.node (T.node (T.leaf (0)) (T.leaf (3))) (T.node (T.leaf (2)) (T.leaf (1))))) (T.node (T.node (T.node (T.leaf (2)) (T.leaf (3))) (T.node (T.leaf (0)) (T.leaf (2)))) (T.node (T.node (T.leaf (0)) (T.leaf (1))) (T.node (T.leaf (0)) (T.leaf (7)))))
private def treeB : T (Fin 8) := T.node (T.node (T.node (T.node (treeB_0) (treeB_1)) (T.node (treeB_2) (treeB_3))) (T.node (T.node (treeB_4) (treeB_5)) (T.node (treeB_6) (treeB_7)))) (T.node (T.node (T.node (treeB_8) (treeB_9)) (T.node (treeB_10) (treeB_11))) (T.node (T.node (treeB_12) (treeB_13)) (T.node (treeB_14) (treeB_15))))

private def treeWB_0 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false false false false false false)) (T.leaf (W.mk true false false false false false false false))) (T.node (T.leaf (W.mk true true false false false false false false)) (T.leaf (W.mk false true false false false false false false)))) (T.node (T.node (T.leaf (W.mk false true true false false false false false)) (T.leaf (W.mk true true true false false false false false))) (T.node (T.leaf (W.mk true true true true false false false false)) (T.leaf (W.mk true true false true false false false false))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true false false false false)) (T.leaf (W.mk true false true true false false false false))) (T.node (T.leaf (W.mk true false true false false false false false)) (T.leaf (W.mk false false true false false false false false)))) (T.node (T.node (T.leaf (W.mk false false true true false false false false)) (T.leaf (W.mk false true true true false false false false))) (T.node (T.leaf (W.mk false true false true false false false false)) (T.leaf (W.mk false false false true false false false false)))))
private def treeWB_1 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false true true false false false)) (T.leaf (W.mk false true false true true false false false))) (T.node (T.leaf (W.mk false true true true true false false false)) (T.leaf (W.mk false true true true true true false false)))) (T.node (T.node (T.leaf (W.mk false true false true true true false false)) (T.leaf (W.mk false false false true true true false false))) (T.node (T.leaf (W.mk false false false true false true false false)) (T.leaf (W.mk false false false true false true true false))))) (T.node (T.node (T.node (T.leaf (W.mk false false false true true true true false)) (T.leaf (W.mk false true false true true true true false))) (T.node (T.leaf (W.mk false true true true true true true false)) (T.leaf (W.mk false true true true true false true false)))) (T.node (T.node (T.leaf (W.mk false true false true true false true false)) (T.leaf (W.mk false false false true true false true false))) (T.node (T.leaf (W.mk false false false true false false true false)) (T.leaf (W.mk false true false true false false true false)))))
private def treeWB_2 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false true true true false false true false)) (T.leaf (W.mk false false true true false false true false))) (T.node (T.leaf (W.mk false false true false false false true false)) (T.leaf (W.mk true false true false false false true false)))) (T.node (T.node (T.leaf (W.mk true false true true false false true false)) (T.leaf (W.mk true false false true false false true false))) (T.node (T.leaf (W.mk true true false true false false true false)) (T.leaf (W.mk true true true true false false true false))))) (T.node (T.node (T.node (T.leaf (W.mk true true true false false false true false)) (T.leaf (W.mk false true true false false false true false))) (T.node (T.leaf (W.mk false true false false false false true false)) (T.leaf (W.mk true true false false false false true false)))) (T.node (T.node (T.leaf (W.mk true false false false false false true false)) (T.leaf (W.mk false false false false false false true false))) (T.node (T.leaf (W.mk false false false false false false true true)) (T.leaf (W.mk true false false false false false true true)))))
private def treeWB_3 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true false false false false true true)) (T.leaf (W.mk false true false false false false true true))) (T.node (T.leaf (W.mk false true true false false false true true)) (T.leaf (W.mk true true true false false false true true)))) (T.node (T.node (T.leaf (W.mk true true true true false false true true)) (T.leaf (W.mk true true false true false false true true))) (T.node (T.leaf (W.mk true false false true false false true true)) (T.leaf (W.mk true false true true false false true true))))) (T.node (T.node (T.node (T.leaf (W.mk true false true false false false true true)) (T.leaf (W.mk false false true false false false true true))) (T.node (T.leaf (W.mk false false true true false false true true)) (T.leaf (W.mk false true true true false false true true)))) (T.node (T.node (T.leaf (W.mk false true false true false false true true)) (T.leaf (W.mk false false false true false false true true))) (T.node (T.leaf (W.mk false false false true true false true true)) (T.leaf (W.mk false true false true true false true true)))))
private def treeWB_4 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false true true true true false true true)) (T.leaf (W.mk false true true true true true true true))) (T.node (T.leaf (W.mk false true false true true true true true)) (T.leaf (W.mk false false false true true true true true)))) (T.node (T.node (T.leaf (W.mk false false false true false true true true)) (T.leaf (W.mk false true false true false true true true))) (T.node (T.leaf (W.mk false true false true false true true false)) (T.leaf (W.mk false true false true false true false false))))) (T.node (T.node (T.node (T.leaf (W.mk false true true true false true false false)) (T.leaf (W.mk false true true true false true true false))) (T.node (T.leaf (W.mk false true true true false true true true)) (T.leaf (W.mk false false true true false true true true)))) (T.node (T.node (T.leaf (W.mk false false true false false true true true)) (T.leaf (W.mk true false true false false true true true))) (T.node (T.leaf (W.mk true false true true false true true true)) (T.leaf (W.mk true false true true true true true true)))))
private def treeWB_5 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false true false true true true true)) (T.leaf (W.mk false false true false true true true true))) (T.node (T.leaf (W.mk false false true false true true true false)) (T.leaf (W.mk true false true false true true true false)))) (T.node (T.node (T.leaf (W.mk true false true true true true true false)) (T.leaf (W.mk true false true true false true true false))) (T.node (T.leaf (W.mk true false true false false true true false)) (T.leaf (W.mk false false true false false true true false))))) (T.node (T.node (T.node (T.leaf (W.mk false false true true false true true false)) (T.leaf (W.mk false false true true false true false false))) (T.node (T.leaf (W.mk false false true false false true false false)) (T.leaf (W.mk true false true false false true false false)))) (T.node (T.node (T.leaf (W.mk true false true true false true false false)) (T.leaf (W.mk true false true true true true false false))) (T.node (T.leaf (W.mk true false true false true true false false)) (T.leaf (W.mk false false true false true true false false)))))
private def treeWB_6 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false true true true true false false)) (T.leaf (W.mk false false true true true false false false))) (T.node (T.leaf (W.mk false false true true true false true false)) (T.leaf (W.mk false false true true true true true false)))) (T.node (T.node (T.leaf (W.mk false false true true true true true true)) (T.leaf (W.mk false false true true true false true true))) (T.node (T.leaf (W.mk false false true false true false true true)) (T.leaf (W.mk false false true false true false true false))))) (T.node (T.node (T.node (T.leaf (W.mk false false true false true false false false)) (T.leaf (W.mk true false true false true false false false))) (T.node (T.leaf (W.mk true false true false true false true false)) (T.leaf (W.mk true false true false true false true true)))) (T.node (T.node (T.leaf (W.mk true false true true true false true true)) (T.leaf (W.mk true false true true true false true false))) (T.node (T.leaf (W.mk true false true true true false false false)) (T.leaf (W.mk true false false true true false false false)))))
private def treeWB_7 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false false true true true false false)) (T.leaf (W.mk true false false true false true false false))) (T.node (T.leaf (W.mk true false false true false true true false)) (T.leaf (W.mk true false false true true true true false)))) (T.node (T.node (T.leaf (W.mk true false false true true false true false)) (T.leaf (W.mk true false false true true false true true))) (T.node (T.leaf (W.mk true false false true true true true true)) (T.leaf (W.mk true false false true false true true true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false true false true true true)) (T.leaf (W.mk true true false true false true true false))) (T.node (T.leaf (W.mk true true false true false true false false)) (T.leaf (W.mk true true false true true true false false)))) (T.node (T.node (T.leaf (W.mk true true false true true false false false)) (T.leaf (W.mk true true false true true false true false))) (T.node (T.leaf (W.mk true true false true true true true false)) (T.leaf (W.mk true true false true true true true true)))))
private def treeWB_8 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true false true true false true true)) (T.leaf (W.mk true true true true true false true true))) (T.node (T.leaf (W.mk true true true true true true true true)) (T.leaf (W.mk true true true true true true true false)))) (T.node (T.node (T.leaf (W.mk true true true true true false true false)) (T.leaf (W.mk true true true true true false false false))) (T.node (T.leaf (W.mk true true true true true true false false)) (T.leaf (W.mk true true true true false true false false))))) (T.node (T.node (T.node (T.leaf (W.mk true true true true false true true false)) (T.leaf (W.mk true true true true false true true true))) (T.node (T.leaf (W.mk true true true false false true true true)) (T.leaf (W.mk true true true false false true true false)))) (T.node (T.node (T.leaf (W.mk true true true false false true false false)) (T.leaf (W.mk true true true false true true false false))) (T.node (T.leaf (W.mk true true true false true true true false)) (T.leaf (W.mk true true true false true true true true)))))
private def treeWB_9 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true false true false true true)) (T.leaf (W.mk true true true false true false true false))) (T.node (T.leaf (W.mk true true true false true false false false)) (T.leaf (W.mk false true true false true false false false)))) (T.node (T.node (T.leaf (W.mk false true true false true false true false)) (T.leaf (W.mk false true true false true false true true))) (T.node (T.leaf (W.mk false true true false true true true true)) (T.leaf (W.mk false true true false true true true false))))) (T.node (T.node (T.node (T.leaf (W.mk false true true false true true false false)) (T.leaf (W.mk false true true false false true false false))) (T.node (T.leaf (W.mk false true true false false true true false)) (T.leaf (W.mk false true true false false true true true)))) (T.node (T.node (T.leaf (W.mk false true false false false true true true)) (T.leaf (W.mk false true false false false true true false))) (T.node (T.leaf (W.mk false true false false false true false false)) (T.leaf (W.mk false true false false true true false false)))))
private def treeWB_10 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false true false false true true true false)) (T.leaf (W.mk false true false false true true true true))) (T.node (T.leaf (W.mk false true false false true false true true)) (T.leaf (W.mk false true false false true false true false)))) (T.node (T.node (T.leaf (W.mk false true false false true false false false)) (T.leaf (W.mk true true false false true false false false))) (T.node (T.leaf (W.mk true true false false true false true false)) (T.leaf (W.mk true true false false true false true true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false false true true true true)) (T.leaf (W.mk true true false false true true true false))) (T.node (T.leaf (W.mk true true false false true true false false)) (T.leaf (W.mk true true false false false true false false)))) (T.node (T.node (T.leaf (W.mk true true false false false true true false)) (T.leaf (W.mk true true false false false true true true))) (T.node (T.leaf (W.mk true false false false false true true true)) (T.leaf (W.mk true false false false false true true false)))))
private def treeWB_11 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true false false false false true false false)) (T.leaf (W.mk true false false false true true false false))) (T.node (T.leaf (W.mk true false false false true true true false)) (T.leaf (W.mk true false false false true true true true)))) (T.node (T.node (T.leaf (W.mk true false false false true false true true)) (T.leaf (W.mk true false false false true false true false))) (T.node (T.leaf (W.mk true false false false true false false false)) (T.leaf (W.mk false false false false true false false false))))) (T.node (T.node (T.node (T.leaf (W.mk false false false false true false true false)) (T.leaf (W.mk false false false false true false true true))) (T.node (T.leaf (W.mk false false false false true true true true)) (T.leaf (W.mk false false false false true true true false)))) (T.node (T.node (T.leaf (W.mk false false false false true true false false)) (T.leaf (W.mk false false false false false true false false))) (T.node (T.leaf (W.mk false false false false false true true false)) (T.leaf (W.mk false false false false false true true true)))))
private def treeWB_12 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false false false true false true)) (T.leaf (W.mk false false false false true true false true))) (T.node (T.leaf (W.mk false false false false true false false true)) (T.leaf (W.mk true false false false true false false true)))) (T.node (T.node (T.leaf (W.mk true false false false true true false true)) (T.leaf (W.mk true false false false false true false true))) (T.node (T.leaf (W.mk true true false false false true false true)) (T.leaf (W.mk true true false false true true false true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false false true false false true)) (T.leaf (W.mk false true false false true false false true))) (T.node (T.leaf (W.mk false true false false true true false true)) (T.leaf (W.mk false true false false false true false true)))) (T.node (T.node (T.leaf (W.mk false true true false false true false true)) (T.leaf (W.mk false true true false true true false true))) (T.node (T.leaf (W.mk false true true false true false false true)) (T.leaf (W.mk true true true false true false false true)))))
private def treeWB_13 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk true true true false true true false true)) (T.leaf (W.mk true true true false false true false true))) (T.node (T.leaf (W.mk true true true true false true false true)) (T.leaf (W.mk true true true true true true false true)))) (T.node (T.node (T.leaf (W.mk true true true true true false false true)) (T.leaf (W.mk true true false true true false false true))) (T.node (T.leaf (W.mk true true false true true true false true)) (T.leaf (W.mk true true false true false true false true))))) (T.node (T.node (T.node (T.leaf (W.mk true false false true false true false true)) (T.leaf (W.mk true false false true true true false true))) (T.node (T.leaf (W.mk true false false true true false false true)) (T.leaf (W.mk true false true true true false false true)))) (T.node (T.node (T.leaf (W.mk true false true false true false false true)) (T.leaf (W.mk false false true false true false false true))) (T.node (T.leaf (W.mk false false true true true false false true)) (T.leaf (W.mk false false true true true true false true)))))
private def treeWB_14 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false true false true true false true)) (T.leaf (W.mk true false true false true true false true))) (T.node (T.leaf (W.mk true false true true true true false true)) (T.leaf (W.mk true false true true false true false true)))) (T.node (T.node (T.leaf (W.mk true false true false false true false true)) (T.leaf (W.mk false false true false false true false true))) (T.node (T.leaf (W.mk false false true true false true false true)) (T.leaf (W.mk false true true true false true false true))))) (T.node (T.node (T.node (T.leaf (W.mk false true false true false true false true)) (T.leaf (W.mk false false false true false true false true))) (T.node (T.leaf (W.mk false false false true true true false true)) (T.leaf (W.mk false true false true true true false true)))) (T.node (T.node (T.leaf (W.mk false true true true true true false true)) (T.leaf (W.mk false true true true true false false true))) (T.node (T.leaf (W.mk false true false true true false false true)) (T.leaf (W.mk false false false true true false false true)))))
private def treeWB_15 : T W := T.node (T.node (T.node (T.node (T.leaf (W.mk false false false true false false false true)) (T.leaf (W.mk false true false true false false false true))) (T.node (T.leaf (W.mk false true true true false false false true)) (T.leaf (W.mk false false true true false false false true)))) (T.node (T.node (T.leaf (W.mk false false true false false false false true)) (T.leaf (W.mk true false true false false false false true))) (T.node (T.leaf (W.mk true false true true false false false true)) (T.leaf (W.mk true false false true false false false true))))) (T.node (T.node (T.node (T.leaf (W.mk true true false true false false false true)) (T.leaf (W.mk true true true true false false false true))) (T.node (T.leaf (W.mk true true true false false false false true)) (T.leaf (W.mk false true true false false false false true)))) (T.node (T.node (T.leaf (W.mk false true false false false false false true)) (T.leaf (W.mk true true false false false false false true))) (T.node (T.leaf (W.mk true false false false false false false true)) (T.leaf (W.mk false false false false false false false true)))))
private def treeWB : T W := T.node (T.node (T.node (T.node (treeWB_0) (treeWB_1)) (T.node (treeWB_2) (treeWB_3))) (T.node (T.node (treeWB_4) (treeWB_5)) (T.node (treeWB_6) (treeWB_7)))) (T.node (T.node (T.node (treeWB_8) (treeWB_9)) (T.node (treeWB_10) (treeWB_11))) (T.node (T.node (treeWB_12) (treeWB_13)) (T.node (treeWB_14) (treeWB_15))))

private def treeInvB_0 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (0)) (T.leaf (1))) (T.node (T.leaf (3)) (T.leaf (2)))) (T.node (T.node (T.leaf (11)) (T.leaf (10))) (T.node (T.leaf (4)) (T.leaf (5))))) (T.node (T.node (T.node (T.leaf (15)) (T.leaf (8))) (T.node (T.leaf (14)) (T.leaf (7)))) (T.node (T.node (T.leaf (12)) (T.leaf (9))) (T.node (T.leaf (13)) (T.leaf (6)))))
private def treeInvB_1 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (183)) (T.leaf (182))) (T.node (T.leaf (164)) (T.leaf (165)))) (T.node (T.node (T.leaf (104)) (T.leaf (105))) (T.node (T.leaf (147)) (T.leaf (146))))) (T.node (T.node (T.node (T.leaf (16)) (T.leaf (111))) (T.node (T.leaf (17)) (T.leaf (124)))) (T.node (T.node (T.leaf (97)) (T.leaf (110))) (T.node (T.leaf (18)) (T.leaf (133)))))
private def treeInvB_2 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (189)) (T.leaf (176))) (T.node (T.leaf (158)) (T.leaf (171)))) (T.node (T.node (T.leaf (90)) (T.leaf (91))) (T.node (T.leaf (153)) (T.leaf (140))))) (T.node (T.node (T.node (T.leaf (22)) (T.leaf (113))) (T.node (T.leaf (71)) (T.leaf (122)))) (T.node (T.node (T.leaf (89)) (T.leaf (92))) (T.node (T.leaf (72)) (T.leaf (135)))))
private def treeInvB_3 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (188)) (T.leaf (177))) (T.node (T.leaf (159)) (T.leaf (170)))) (T.node (T.node (T.leaf (95)) (T.leaf (94))) (T.node (T.leaf (152)) (T.leaf (141))))) (T.node (T.node (T.node (T.leaf (21)) (T.leaf (112))) (T.node (T.leaf (20)) (T.leaf (123)))) (T.node (T.node (T.leaf (96)) (T.leaf (93))) (T.node (T.leaf (19)) (T.leaf (134)))))
private def treeInvB_4 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (45)) (T.leaf (44))) (T.node (T.leaf (42)) (T.leaf (43)))) (T.node (T.node (T.leaf (34)) (T.leaf (35))) (T.node (T.leaf (41)) (T.leaf (40))))) (T.node (T.node (T.node (T.leaf (30)) (T.leaf (37))) (T.node (T.leaf (31)) (T.leaf (38)))) (T.node (T.node (T.leaf (33)) (T.leaf (36))) (T.node (T.leaf (32)) (T.leaf (39)))))
private def treeInvB_5 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (184)) (T.leaf (181))) (T.node (T.leaf (163)) (T.leaf (166)))) (T.node (T.node (T.leaf (103)) (T.leaf (106))) (T.node (T.leaf (148)) (T.leaf (145))))) (T.node (T.node (T.node (T.leaf (29)) (T.leaf (116))) (T.node (T.leaf (28)) (T.leaf (125)))) (T.node (T.node (T.leaf (98)) (T.leaf (109))) (T.node (T.leaf (27)) (T.leaf (132)))))
private def treeInvB_6 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (190)) (T.leaf (175))) (T.node (T.leaf (157)) (T.leaf (172)))) (T.node (T.node (T.leaf (87)) (T.leaf (86))) (T.node (T.leaf (154)) (T.leaf (139))))) (T.node (T.node (T.node (T.leaf (23)) (T.leaf (114))) (T.node (T.leaf (70)) (T.leaf (121)))) (T.node (T.node (T.leaf (88)) (T.leaf (85))) (T.node (T.leaf (73)) (T.leaf (136)))))
private def treeInvB_7 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (187)) (T.leaf (178))) (T.node (T.leaf (160)) (T.leaf (169)))) (T.node (T.node (T.leaf (82)) (T.leaf (83))) (T.node (T.leaf (151)) (T.leaf (142))))) (T.node (T.node (T.node (T.leaf (24)) (T.leaf (115))) (T.node (T.leaf (25)) (T.leaf (126)))) (T.node (T.node (T.leaf (99)) (T.leaf (84))) (T.node (T.leaf (26)) (T.leaf (131)))))
private def treeInvB_8 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (255)) (T.leaf (254))) (T.node (T.leaf (252)) (T.leaf (253)))) (T.node (T.node (T.leaf (244)) (T.leaf (245))) (T.node (T.leaf (251)) (T.leaf (250))))) (T.node (T.node (T.node (T.leaf (240)) (T.leaf (247))) (T.node (T.leaf (241)) (T.leaf (248)))) (T.node (T.node (T.leaf (243)) (T.leaf (246))) (T.node (T.leaf (242)) (T.leaf (249)))))
private def treeInvB_9 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (194)) (T.leaf (195))) (T.node (T.leaf (201)) (T.leaf (200)))) (T.node (T.node (T.leaf (221)) (T.leaf (220))) (T.node (T.leaf (206)) (T.leaf (207))))) (T.node (T.node (T.node (T.leaf (239)) (T.leaf (218))) (T.node (T.leaf (238)) (T.leaf (213)))) (T.node (T.node (T.leaf (222)) (T.leaf (219))) (T.node (T.leaf (237)) (T.leaf (212)))))
private def treeInvB_10 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (192)) (T.leaf (197))) (T.node (T.leaf (203)) (T.leaf (198)))) (T.node (T.node (T.leaf (229)) (T.leaf (228))) (T.node (T.leaf (204)) (T.leaf (209))))) (T.node (T.node (T.node (T.leaf (233)) (T.leaf (216))) (T.node (T.leaf (232)) (T.leaf (215)))) (T.node (T.node (T.leaf (230)) (T.leaf (227))) (T.node (T.leaf (231)) (T.leaf (210)))))
private def treeInvB_11 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (193)) (T.leaf (196))) (T.node (T.leaf (202)) (T.leaf (199)))) (T.node (T.node (T.leaf (224)) (T.leaf (225))) (T.node (T.leaf (205)) (T.leaf (208))))) (T.node (T.node (T.node (T.leaf (234)) (T.leaf (217))) (T.node (T.leaf (235)) (T.leaf (214)))) (T.node (T.node (T.leaf (223)) (T.leaf (226))) (T.node (T.leaf (236)) (T.leaf (211)))))
private def treeInvB_12 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (46)) (T.leaf (47))) (T.node (T.leaf (49)) (T.leaf (48)))) (T.node (T.node (T.leaf (57)) (T.leaf (56))) (T.node (T.leaf (50)) (T.leaf (51))))) (T.node (T.node (T.node (T.leaf (61)) (T.leaf (54))) (T.node (T.leaf (60)) (T.leaf (53)))) (T.node (T.node (T.leaf (58)) (T.leaf (55))) (T.node (T.leaf (59)) (T.leaf (52)))))
private def treeInvB_13 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (185)) (T.leaf (180))) (T.node (T.leaf (162)) (T.leaf (167)))) (T.node (T.node (T.leaf (102)) (T.leaf (107))) (T.node (T.leaf (149)) (T.leaf (144))))) (T.node (T.node (T.node (T.leaf (62)) (T.leaf (117))) (T.node (T.leaf (63)) (T.leaf (128)))) (T.node (T.node (T.leaf (101)) (T.leaf (108))) (T.node (T.leaf (64)) (T.leaf (129)))))
private def treeInvB_14 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (191)) (T.leaf (174))) (T.node (T.leaf (156)) (T.leaf (173)))) (T.node (T.node (T.leaf (76)) (T.leaf (77))) (T.node (T.leaf (155)) (T.leaf (138))))) (T.node (T.node (T.node (T.leaf (68)) (T.leaf (119))) (T.node (T.leaf (69)) (T.leaf (120)))) (T.node (T.node (T.leaf (75)) (T.leaf (78))) (T.node (T.leaf (74)) (T.leaf (137)))))
private def treeInvB_15 : T (Fin 256) := T.node (T.node (T.node (T.node (T.leaf (186)) (T.leaf (179))) (T.node (T.leaf (161)) (T.leaf (168)))) (T.node (T.node (T.leaf (81)) (T.leaf (80))) (T.node (T.leaf (150)) (T.leaf (143))))) (T.node (T.node (T.node (T.leaf (67)) (T.leaf (118))) (T.node (T.leaf (66)) (T.leaf (127)))) (T.node (T.node (T.leaf (100)) (T.leaf (79))) (T.node (T.leaf (65)) (T.leaf (130)))))
private def treeInvB : T (Fin 256) := T.node (T.node (T.node (T.node (treeInvB_0) (treeInvB_1)) (T.node (treeInvB_2) (treeInvB_3))) (T.node (T.node (treeInvB_4) (treeInvB_5)) (T.node (treeInvB_6) (treeInvB_7)))) (T.node (T.node (T.node (treeInvB_8) (treeInvB_9)) (T.node (treeInvB_10) (treeInvB_11))) (T.node (T.node (treeInvB_12) (treeInvB_13)) (T.node (treeInvB_14) (treeInvB_15))))

private def tA (i : Fin 256) : Fin 8 := T.getNat 8 treeA i.val
private def wA (i : Fin 256) : W := T.getNat 8 treeWA i.val
private def invA (w : W) : Fin 256 := T.getW treeInvA w

private def tB (i : Fin 256) : Fin 8 := T.getNat 8 treeB i.val
private def wB (i : Fin 256) : W := T.getNat 8 treeWB i.val
private def invB (w : W) : Fin 256 := T.getW treeInvB w

/-- Balanced depth-`d` universal check over `[lo, lo + 2^d)`. -/
private def checkRange (f : Fin 256 → Bool) : ℕ → ℕ → Bool
  | 0, lo => if h : lo < 256 then f ⟨lo, h⟩ else true
  | d + 1, lo => checkRange f d lo && checkRange f d (lo + 2 ^ d)

private lemma checkRange_sound (f : Fin 256 → Bool) :
    ∀ d lo, checkRange f d lo = true →
      ∀ i : Fin 256, lo ≤ i.val → i.val < lo + 2 ^ d → f i = true
  | 0, lo, h, i, hlo, hhi => by
    simp only [checkRange] at h
    have hi : i.val = lo := by omega
    have hlt : lo < 256 := by omega
    rw [dif_pos hlt] at h
    have hfin : i = ⟨lo, hlt⟩ := Fin.ext hi
    rwa [hfin]
  | d + 1, lo, h, i, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hmid : i.val < lo + 2 ^ d
    · exact checkRange_sound f d lo h.1 i hlo hmid
    · exact checkRange_sound f d (lo + 2 ^ d) h.2 i (by omega) (by rw [pow_succ, mul_two] at hhi; omega)

private lemma forall_of_checkRange (f : Fin 256 → Bool) (h : checkRange f 8 0 = true) :
    ∀ i : Fin 256, f i = true := fun i =>
  checkRange_sound f 8 0 h i (Nat.zero_le _) (by simpa using i.isLt)

/-- Balanced depth-`d` sum over `[lo, lo + 2^d)`. -/
private def sumRange (f : Fin 256 → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if h : lo < 256 then f ⟨lo, h⟩ else 0
  | d + 1, lo => sumRange f d lo + sumRange f d (lo + 2 ^ d)

private lemma sumRange_eq (f : Fin 256 → ℕ) :
    ∀ d lo, sumRange f d lo =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 256 => lo ≤ i.val ∧ i.val < lo + 2 ^ d), f i
  | 0, lo => by
    simp only [sumRange, pow_zero]
    split_ifs with hlt
    · have hset : Finset.univ.filter (fun i : Fin 256 => lo ≤ i.val ∧ i.val < lo + 1) = {⟨lo, hlt⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]
    · have hset : Finset.univ.filter (fun i : Fin 256 => lo ≤ i.val ∧ i.val < lo + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hset, Finset.sum_empty]
  | d + 1, lo => by
    simp only [sumRange]
    rw [sumRange_eq f d lo, sumRange_eq f d (lo + 2 ^ d)]
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pow_succ, mul_two]
      omega
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega

private lemma card_filter_eq_sumRange (p : Fin 256 → Bool) :
    (Finset.univ.filter (fun i : Fin 256 => p i = true)).card =
      sumRange (fun i => if p i then 1 else 0) 8 0 := by
  rw [sumRange_eq]
  have huniv : Finset.univ.filter (fun i : Fin 256 => 0 ≤ i.val ∧ i.val < 0 + 2 ^ 8) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [huniv, Finset.sum_boole]
  congr 1

private lemma word_zero (t : Fin 256 → Fin 8) (b : Fin 8) : word t 0 b = false := by
  simp [word]

private lemma word_succ (t : Fin 256 → Fin 8) (k : ℕ) (hk : k < 256) (b : Fin 8) :
    word t (k + 1) b = xor (word t k b) (decide (t ⟨k, hk⟩ = b)) := by
  unfold word
  have hset :
      Finset.univ.filter (fun i : Fin 256 => i.val < k + 1 ∧ t i = b) =
        if t ⟨k, hk⟩ = b then
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b))
        else
          Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b) := by
    split_ifs with htb
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hi, hti⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr ⟨hlt, hti⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hlt, hti⟩)
        · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin]
          exact ⟨Nat.lt_succ_self k, congrArg Fin.val htb⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hti⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hti⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact ⟨hlt, hti⟩
        · exfalso
          have hfin : i = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin] at hti
          exact htb hti
      · rintro ⟨hlt, hti⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hti⟩
  rw [hset]
  split_ifs with htb
  · have hnot : (⟨k, hk⟩ : Fin 256) ∉
        Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b) := by simp
    rw [Finset.card_insert_of_notMem hnot, decide_eq_true htb]
    cases hodd : decide (Odd (Finset.univ.filter (fun i : Fin 256 => i.val < k ∧ t i = b)).card)
    · simp only [Bool.false_xor]
      rw [decide_eq_false_iff_not] at hodd
      rw [decide_eq_true_iff]
      exact (Nat.not_odd_iff_even.mp hodd).add_one
    · simp only [Bool.true_xor, Bool.not_true]
      rw [decide_eq_true_iff] at hodd
      rw [decide_eq_false_iff_not]
      exact Nat.not_odd_iff_even.mpr (hodd.add_one)
  · rw [decide_eq_false htb, Bool.xor_false]

private lemma word_eq_getBit (t : Fin 256 → Fin 8) (w : Fin 256 → W)
    (hw0 : w 0 = zeroW)
    (hstep : checkRange (fun k => if hk : k.val < 255 then decide (w ⟨k.val + 1, by omega⟩ = flipBit (w k) (t k)) else true) 8 0 = true) :
    ∀ k : Fin 256, ∀ b : Fin 8, word t k.val b = getBit (w k) b := by
  have hst := forall_of_checkRange _ hstep
  suffices h : ∀ n (hn : n < 256) (b : Fin 8), word t n b = getBit (w ⟨n, hn⟩) b from
    fun k b => h k.val k.isLt b
  intro n
  induction n with
  | zero =>
    intro hn b
    change word t 0 b = getBit (w 0) b
    rw [word_zero, hw0]
    fin_cases b <;> rfl
  | succ n ih =>
    intro hn b
    have hn' : n < 255 := by omega
    have hn256 : n < 256 := by omega
    have hnext := hst ⟨n, hn256⟩
    simp only [hn', ↓reduceDIte, decide_eq_true_eq] at hnext
    rw [word_succ t n hn256 b, ih hn256 b, hnext, getBit_flipBit]

private lemma injective_of_checks (t : Fin 256 → Fin 8) (w : Fin 256 → W) (inv : W → Fin 256)
    (hw0 : w 0 = zeroW)
    (hstep : checkRange (fun k => if hk : k.val < 255 then decide (w ⟨k.val + 1, by omega⟩ = flipBit (w k) (t k)) else true) 8 0 = true)
    (hinv : checkRange (fun k => decide (inv (w k) = k)) 8 0 = true) :
    Function.Injective (fun k : Fin 256 => word t k.val) := by
  have hword := word_eq_getBit t w hw0 hstep
  have hinv' := forall_of_checkRange _ hinv
  intro k₁ k₂ heq
  have hw_eq : w k₁ = w k₂ := W_eq_of_getBit fun b => by
    rw [← hword k₁ b, ← hword k₂ b]
    exact congrFun heq b
  have h1 : inv (w k₁) = k₁ := decide_eq_true_eq.mp (hinv' k₁)
  have h2 : inv (w k₂) = k₂ := decide_eq_true_eq.mp (hinv' k₂)
  rw [← h1, ← h2, hw_eq]

private lemma balanced_of_check (t : Fin 256 → Fin 8)
    (h : (List.finRange 8).all (fun b => decide (sumRange (fun i => if decide (t i = b) then 1 else 0) 8 0 = 32)) = true) :
    ∀ b : Fin 8, (Finset.univ.filter (fun i : Fin 256 => t i = b)).card = 32 := by
  intro b
  have hb := decide_eq_true_eq.mp (List.all_eq_true.mp h b (List.mem_finRange b))
  rw [← hb, ← card_filter_eq_sumRange (fun i => decide (t i = b))]
  congr 1; ext i; simp

private def d2 (t : Fin 256 → Fin 8) : ℕ :=
  (Finset.univ.filter (fun i : Fin 256 => t i = t (i + 2))).card

private lemma d2_eq_sumRange (t : Fin 256 → Fin 8) :
    d2 t = sumRange (fun i => if decide (t i = t (i + 2)) then 1 else 0) 8 0 := by
  rw [d2, ← card_filter_eq_sumRange]
  congr 1; ext i; simp

private lemma d2_eq_of_equivalent {t t' : Fin 256 → Fin 8} (h : Equivalent t t') :
    d2 t' = d2 t := by
  rcases h with ⟨σ, s, hfwd | hrev⟩
  · apply Finset.card_bij (fun i _ => s + i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 := hfwd i
      have h2 := hfwd (i + 2)
      rw [h1, h2] at hi
      have heq := σ.injective hi
      simpa [add_assoc] using heq
    · intro i₁ _ i₂ _ h
      exact add_left_cancel h
    · intro j hj
      refine ⟨j - s, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hfwd (j - s), hfwd (j - s + 2)]
      congr 1
      have h1 : s + (j - s) = j := by abel
      have h2 : s + (j - s + 2) = j + 2 := by abel
      rw [h1, h2]
      exact hj
  · apply Finset.card_bij (fun i _ => s - i - 2)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 := hrev i
      have h2 := hrev (i + 2)
      rw [h1, h2] at hi
      have heq := σ.injective hi
      have hs1 : s - (i + 2) = s - i - 2 := by abel
      have hs2 : s - i - 2 + 2 = s - i := by abel
      rw [hs2, ← hs1]
      exact heq.symm
    · intro i₁ _ i₂ _ h
      have h' : s - i₁ = s - i₂ := by
        have := congrArg (· + 2) h
        simpa [sub_add_cancel] using this
      exact sub_right_inj.mp h'
    · intro j hj
      refine ⟨s - j - 2, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hrev (s - j - 2), hrev (s - j - 2 + 2)]
      congr 1
      have h1 : s - (s - j - 2) = j + 2 := by abel
      have h2 : s - (s - j - 2 + 2) = j := by abel
      rw [h1, h2]
      exact hj.symm

private lemma wA_zero : wA 0 = zeroW := by decide
private lemma wB_zero : wB 0 = zeroW := by decide
private lemma tA_step :
    checkRange (fun k => if hk : k.val < 255 then decide (wA ⟨k.val + 1, by omega⟩ = flipBit (wA k) (tA k)) else true) 8 0 = true := by decide
private lemma tB_step :
    checkRange (fun k => if hk : k.val < 255 then decide (wB ⟨k.val + 1, by omega⟩ = flipBit (wB k) (tB k)) else true) 8 0 = true := by decide
private lemma tA_inv : checkRange (fun k => decide (invA (wA k) = k)) 8 0 = true := by decide
private lemma tB_inv : checkRange (fun k => decide (invB (wB k) = k)) 8 0 = true := by decide
private lemma tA_bal :
    (List.finRange 8).all (fun b => decide (sumRange (fun i => if decide (tA i = b) then 1 else 0) 8 0 = 32)) = true := by decide
private lemma tB_bal :
    (List.finRange 8).all (fun b => decide (sumRange (fun i => if decide (tB i = b) then 1 else 0) 8 0 = 32)) = true := by decide
private lemma tA_d2 : sumRange (fun i => if decide (tA i = tA (i + 2)) then 1 else 0) 8 0 = 86 := by decide
private lemma tB_d2 : sumRange (fun i => if decide (tB i = tB (i + 2)) then 1 else 0) 8 0 = 87 := by decide

end OMA_mo_361217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361217.main) := by
  intro hmain
  have hA : OMA.S_mo_361217.IsBalancedCyclicGray OMA_mo_361217.tA :=
    ⟨OMA_mo_361217.injective_of_checks _ _ _ OMA_mo_361217.wA_zero OMA_mo_361217.tA_step OMA_mo_361217.tA_inv,
     OMA_mo_361217.balanced_of_check _ OMA_mo_361217.tA_bal⟩
  have hB : OMA.S_mo_361217.IsBalancedCyclicGray OMA_mo_361217.tB :=
    ⟨OMA_mo_361217.injective_of_checks _ _ _ OMA_mo_361217.wB_zero OMA_mo_361217.tB_step OMA_mo_361217.tB_inv,
     OMA_mo_361217.balanced_of_check _ OMA_mo_361217.tB_bal⟩
  have heq := OMA_mo_361217.d2_eq_of_equivalent (hmain _ _ hA hB)
  rw [OMA_mo_361217.d2_eq_sumRange, OMA_mo_361217.d2_eq_sumRange,
      OMA_mo_361217.tA_d2, OMA_mo_361217.tB_d2] at heq
  omega
