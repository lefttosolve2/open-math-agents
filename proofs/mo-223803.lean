import OMAStatements.S_mo_223803

open Polynomial
open OMA.S_mo_223803

namespace Mo223803Cert

/-- Kernel-computable coefficient lists, in ascending degree order. -/
abbrev CP (p : ℕ) := List (ZMod p)

/-- Remove trailing zero coefficients. -/
def canon {p : ℕ} : CP p → CP p
  | [] => []
  | a :: l =>
      let t := canon l
      if a = 0 ∧ t = [] then [] else a :: t

/-- The polynomial denoted by a coefficient list. -/
noncomputable def den {p : ℕ} : CP p → (ZMod p)[X]
  | [] => 0
  | a :: l => C a + X * den l

theorem den_canon {p : ℕ} : ∀ l : CP p, den (canon l) = den l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [canon]
      by_cases h : a = 0 ∧ canon l = []
      · rcases h with ⟨ha, ht⟩
        have hl : den l = 0 := by
          rw [← ih, ht]
          rfl
        simp [ha, ht, hl, den]
      · simp [h, den, ih]

def cpAdd {p : ℕ} : CP p → CP p → CP p
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: cpAdd xs ys

theorem den_add {p : ℕ} : ∀ xs ys : CP p,
    den (cpAdd xs ys) = den xs + den ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys
      cases ys <;> simp [cpAdd, den]
  | cons x xs ih =>
      intro ys
      cases ys with
      | nil => simp [cpAdd, den]
      | cons y ys =>
          simp [cpAdd, den, ih]
          ring

def cpNeg {p : ℕ} : CP p → CP p
  | [] => []
  | x :: xs => -x :: cpNeg xs

theorem den_neg {p : ℕ} : ∀ xs : CP p, den (cpNeg xs) = -den xs := by
  intro xs
  induction xs with
  | nil => simp [cpNeg, den]
  | cons x xs ih =>
      simp [cpNeg, den, ih]
      ring

def cpSub {p : ℕ} (xs ys : CP p) : CP p :=
  cpAdd xs (cpNeg ys)

theorem den_sub {p : ℕ} (xs ys : CP p) :
    den (cpSub xs ys) = den xs - den ys := by
  rw [cpSub, den_add, den_neg]
  exact sub_eq_add_neg (den xs) (den ys)

def cpScale {p : ℕ} (c : ZMod p) : CP p → CP p
  | [] => []
  | x :: xs => c * x :: cpScale c xs

theorem den_scale {p : ℕ} (c : ZMod p) : ∀ xs : CP p,
    den (cpScale c xs) = C c * den xs := by
  intro xs
  induction xs with
  | nil => simp [cpScale, den]
  | cons x xs ih =>
      simp [cpScale, den, ih]
      ring

def cpShift {p : ℕ} (xs : CP p) : CP p :=
  0 :: xs

theorem den_shift {p : ℕ} (xs : CP p) : den (cpShift xs) = X * den xs := by
  simp [cpShift, den]

def cpMul {p : ℕ} : CP p → CP p → CP p
  | [], _ => []
  | x :: xs, ys => cpAdd (cpScale x ys) (cpShift (cpMul xs ys))

theorem den_mul {p : ℕ} : ∀ xs ys : CP p,
    den (cpMul xs ys) = den xs * den ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys
      simp [cpMul, den]
  | cons x xs ih =>
      intro ys
      rw [cpMul, den_add, den_scale, den_shift, ih]
      simp [den]
      ring

def cpPow {p : ℕ} : CP p → ℕ → CP p
  | _, 0 => [1]
  | xs, n + 1 => cpMul xs (cpPow xs n)

theorem den_pow {p : ℕ} (xs : CP p) : ∀ n : ℕ,
    den (cpPow xs n) = den xs ^ n := by
  intro n
  induction n with
  | zero => simp [cpPow, den]
  | succ n ih =>
      simp [cpPow, den_mul, ih]
      ring

/-- Expressions in the polynomial ring, used only to connect the kernel computation
with the original polynomial expression. -/
inductive ZXExpr (p : ℕ) where
  | zero : ZXExpr p
  | one : ZXExpr p
  | varX : ZXExpr p
  | const : ZMod p → ZXExpr p
  | add : ZXExpr p → ZXExpr p → ZXExpr p
  | neg : ZXExpr p → ZXExpr p
  | sub : ZXExpr p → ZXExpr p → ZXExpr p
  | mul : ZXExpr p → ZXExpr p → ZXExpr p
  | pow : ZXExpr p → ℕ → ZXExpr p

noncomputable def denote {p : ℕ} : ZXExpr p → (ZMod p)[X]
  | .zero => 0
  | .one => 1
  | .varX => X
  | .const c => C c
  | .add a b => denote a + denote b
  | .neg a => -denote a
  | .sub a b => denote a - denote b
  | .mul a b => denote a * denote b
  | .pow a n => denote a ^ n

def compile {p : ℕ} : ZXExpr p → CP p
  | .zero => []
  | .one => [1]
  | .varX => [0, 1]
  | .const c => [c]
  | .add a b => cpAdd (compile a) (compile b)
  | .neg a => cpNeg (compile a)
  | .sub a b => cpSub (compile a) (compile b)
  | .mul a b => cpMul (compile a) (compile b)
  | .pow a n => cpPow (compile a) n

theorem den_compile {p : ℕ} : ∀ e : ZXExpr p, den (compile e) = denote e := by
  intro e
  induction e with
  | zero => simp [compile, denote, den]
  | one => simp [compile, denote, den]
  | varX => simp [compile, denote, den]
  | const c => simp [compile, denote, den]
  | add a b iha ihb => simp [compile, denote, den_add, iha, ihb]
  | neg a iha => simp [compile, denote, den_neg, iha]
  | sub a b iha ihb => simp [compile, denote, den_sub, iha, ihb]
  | mul a b iha ihb => simp [compile, denote, den_mul, iha, ihb]
  | pow a n iha => simp [compile, denote, den_pow, iha]

theorem denote_eq_of_canon_compile_eq {p : ℕ} {a b : ZXExpr p}
    (h : canon (compile a) = canon (compile b)) : denote a = denote b := by
  calc
    denote a = den (compile a) := (den_compile a).symm
    _ = den (canon (compile a)) := (den_canon (compile a)).symm
    _ = den (canon (compile b)) := by rw [h]
    _ = den (compile b) := den_canon (compile b)
    _ = denote b := den_compile b

/-- A finite right-folded sum of polynomial expressions. -/
def foldExpr {p : ℕ} (term : ℕ → ZXExpr p) : List ℕ → ZXExpr p
  | [] => .zero
  | k :: ks => .add (term k) (foldExpr term ks)

theorem denote_foldExpr {p : ℕ} (term : ℕ → ZXExpr p) :
    ∀ l : List ℕ, denote (foldExpr term l) = (l.map fun k => denote (term k)).sum := by
  intro l
  induction l with
  | nil => simp [foldExpr, denote]
  | cons k ks ih => simp [foldExpr, denote, ih]

/-- The reflected form of the defining finite sum in `mir`. -/
def mirExpr (p i : ℕ) (y : ZXExpr p) : ZXExpr p :=
  foldExpr
    (fun k : ℕ => .mul (.const ((k : ZMod p) ^ (i - 1))) (.pow y k))
    (List.range' 1 ((p - 1) + 1 - 1))

theorem mir_eq_denote_mirExpr (p i : ℕ) (y : ZXExpr p) :
    mir p i (denote y) = denote (mirExpr p i y) := by
  calc
    mir p i (denote y)
        = ((List.range' 1 ((p - 1) + 1 - 1)).map
            fun k : ℕ => C ((k : ZMod p) ^ (i - 1)) * (denote y) ^ k).sum := rfl
    _ = denote (mirExpr p i y) := by
      rw [mirExpr]
      exact (denote_foldExpr
        (fun k : ℕ => .mul (.const ((k : ZMod p) ^ (i - 1))) (.pow y k))
        (List.range' 1 ((p - 1) + 1 - 1))).symm

def xExpr (p : ℕ) : ZXExpr p := .varX

def oneMinusXExpr (p : ℕ) : ZXExpr p := .sub .one .varX

def lhsExpr (p : ℕ) : ZXExpr p :=
  .pow (mirExpr p (p - 1) (xExpr p)) 2

def rhsExpr (p : ℕ) : ZXExpr p :=
  .sub
    (.mul (.mul (.neg (.const (2 : ZMod p))) (.pow (xExpr p) p))
      (mirExpr p (p - 2) (xExpr p)))
    (.mul (.mul (.const (2 : ZMod p)) (.sub .one (.pow (xExpr p) p)))
      (mirExpr p (p - 2) (oneMinusXExpr p)))

theorem mirRel_of_canon_eq (p : ℕ)
    (h : canon (compile (lhsExpr p)) = canon (compile (rhsExpr p))) : MirRel p := by
  have hmain : denote (lhsExpr p) = denote (rhsExpr p) :=
    denote_eq_of_canon_compile_eq h
  simp only [lhsExpr, rhsExpr, xExpr, oneMinusXExpr, denote] at hmain
  rw [← mir_eq_denote_mirExpr p (p - 1) ZXExpr.varX,
    ← mir_eq_denote_mirExpr p (p - 2) ZXExpr.varX,
    ← mir_eq_denote_mirExpr p (p - 2) (ZXExpr.sub ZXExpr.one ZXExpr.varX)] at hmain
  unfold MirRel
  rw [← Polynomial.C_ofNat (R := ZMod p) 2]
  exact hmain

set_option maxRecDepth 100000 in
theorem cert5 : canon (compile (lhsExpr 5)) = canon (compile (rhsExpr 5)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert7 : canon (compile (lhsExpr 7)) = canon (compile (rhsExpr 7)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert11 : canon (compile (lhsExpr 11)) = canon (compile (rhsExpr 11)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert13 : canon (compile (lhsExpr 13)) = canon (compile (rhsExpr 13)) := by
  decide +kernel

theorem mirRel5 : MirRel 5 := mirRel_of_canon_eq 5 cert5
theorem mirRel7 : MirRel 7 := mirRel_of_canon_eq 7 cert7
theorem mirRel11 : MirRel 11 := mirRel_of_canon_eq 11 cert11
theorem mirRel13 : MirRel 13 := mirRel_of_canon_eq 13 cert13

end Mo223803Cert

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Mo223803Cert.mirRel5
  · exact Mo223803Cert.mirRel7
  · exact Mo223803Cert.mirRel11
  · exact Mo223803Cert.mirRel13
