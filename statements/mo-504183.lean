import Mathlib

/-!
# Splitting a Green kernel with a common integration by parts kernel
Source: https://mathoverflow.net/questions/504183
Credit: @treybeathard-jpg

Use weak derivatives (the iterated derivatives of a fundamental solution
need not even be functions). V is the test space on the open domain and
K v u denotes the action of a kernel against v(x)u(y). D i is the i-th
coordinate partial on tests. Bounded means represented by a kernel in
L^∞_x L^{p'}_y, Smooth means smooth on the open product. The argument
works independently of dimension, integrability exponent and boundary.
Tests suffice by the defining density for W₀^{s,p}, as detailed in the proof.

For a two-sided Green inverse, L and A are the interior differential
expression on tests and its formal transpose. I is the identity kernel.
Apart v u means disjoint supports. We spell out the exact locality and
regularity properties used. In particular the only separation property
needed of smooth kernels is that a smooth function supported on the
diagonal vanishes. The result also applies to a linearization.
-/
namespace OMA.S_mo_504183

abbrev Kernel (V : Type) := V → V → ℝ

variable {V : Type} {n : ℕ}

noncomputable def dx (d : V → V) (K : Kernel V) : Kernel V :=
  fun v u => -K (d v) u

def right (d : V → V) (K : Kernel V) : Kernel V :=
  fun v u => K v (d u)

noncomputable def iter (F : Fin n → Kernel V → Kernel V) :
    List (Fin n) → Kernel V → Kernel V
  | [], K => K
  | i :: is, K => F i (iter F is K)

def onTest (D : Fin n → V → V) : List (Fin n) → V → V
  | [], u => u
  | i :: is, u => D i (onTest D is u)

def Transfer (D : Fin n → V → V) (P T : Kernel V) : Prop :=
  ∀ a : List (Fin n), iter (fun i => dx (D i)) a P =
    right (onTest D a) T

def Splits (D : Fin n → V → V) (Smooth Bounded : Kernel V → Prop)
    (G : Kernel V) : Prop :=
  ∃ P T, Smooth (G - P) ∧ Bounded T ∧ Transfer D P T

structure Green (D : Fin n → V → V) (L A : V → V)
    (Smooth : Kernel V → Prop) (Apart : V → V → Prop) (G I : Kernel V) : Prop where
  leftInv : ∀ v u, G (A v) u = I v u
  rightInv : ∀ v u, G v (L u) = I v u
  adj : ∀ v u, I (A v) u = I v (L u)
  parts : ∀ i v u, -I (D i v) u = I v (D i u)
  detects : ∀ a b, (∀ v, I v a = I v b) → a = b
  local₁ : ∀ i v u, Apart v u → I v (L (D i u)) = 0
  local₂ : ∀ i v u, Apart v u → I v (D i (L u)) = 0
  stable : ∀ S, Smooth S → ∀ i,
    Smooth (fun v u => -S (D i (A v)) (L u) - S (A v) (D i (L u)))
  diagonal : ∀ S, Smooth S → (∀ v u, Apart v u → S v u = 0) → ∀ v u, S v u = 0
theorem main :
    ∀ (V : Type) (n : ℕ) (D : Fin n → V → V) (Smooth Bounded : Kernel V → Prop)
      (G : Kernel V),
    (∀ P T, Transfer D P T ↔ P = T ∧ (∀ i, dx (D i) P = right (D i) P)) ∧
    (Splits D Smooth Bounded G ↔
      ∃ P, Smooth (G - P) ∧ Bounded P ∧ ∀ i, dx (D i) P = right (D i) P) ∧
    (∀ L A Apart I, Green D L A Smooth Apart G I →
      Splits D Smooth Bounded G → ∀ i u, L (D i u) = D i (L u)) := by
  sorry
end OMA.S_mo_504183
