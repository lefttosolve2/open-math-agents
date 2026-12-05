import Mathlib

/-!
A counterexample to the real-time rate-distortion conjecture in
https://mathoverflow.net/questions/288863.

The source consists of independent fair bits and the loss is squared error.
An immediate noiseless link is feasible at rate log 2 nats. A memoryless
16-symbol erasure channel with independent erasure probability 1/2 has
capacity at least log 4 nats. At every time, an erasure hides the current
source bit even given the entire previous transcript. Every zero-delay
feedback code therefore has mean squared error at least 1/8.
-/

open scoped BigOperators
open Filter

namespace OMA.S_mo_288863

/-- Finite words with the last symbol added on the right. -/
def Word (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Word A n × A

instance wordFintype {A : Type} [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (Word A n) := wordFintype (A := A) n
    inferInstanceAs (Fintype (Word A n × A))

noncomputable def uniformMass (A : Type) [Fintype A] : ℝ :=
  (Fintype.card A : ℝ)⁻¹

noncomputable def outputMass {A B : Type} [Fintype A]
    (p : A → ℝ) (k : A → B → ℝ) (y : B) : ℝ :=
  ∑ x, p x * k x y

/-- Shannon mutual information in nats for a finite input law and channel kernel. -/
noncomputable def mutualInfo {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (k : A → B → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * k x y * Real.log (k x y / outputMass p k y)

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- A real-time test channel on finite alphabets, with consistent causal block laws. -/
structure TestChannel (Y : Type) [Fintype Y] where
  kernel : (n : ℕ) → Word Bool n → Word Y n → ℝ
  nonnegative : ∀ n x y, 0 ≤ kernel n x y
  normalized : ∀ n x, ∑ y, kernel n x y = 1
  causal : ∀ (n : ℕ) (x : Word Bool n) (b : Bool) (y : Word Y n),
    ∑ a : Y, kernel (n + 1) (x, b) (y, a) = kernel n x y
  decode : (n : ℕ) → (Word Y n × Y) → ℝ

noncomputable def TestChannel.distortion {Y : Type} [Fintype Y]
    (c : TestChannel Y) (n : ℕ) : ℝ :=
  ∑ x : Word Bool (n + 1), ∑ y : Word Y (n + 1),
    uniformMass (Word Bool (n + 1)) * c.kernel (n + 1) x y *
      (bit x.2 - c.decode n y) ^ 2

noncomputable def TestChannel.normalizedInfo {Y : Type} [Fintype Y]
    (c : TestChannel Y) (n : ℕ) : ℝ :=
  mutualInfo (fun _ : Word Bool (n + 1) => uniformMass (Word Bool (n + 1)))
    (c.kernel (n + 1)) / (n + 1 : ℝ)

/-- The rate-distortion infimum over finite-alphabet causal test channels. -/
noncomputable def rateDistortion (D : ℝ) : EReal :=
  sInf {r : EReal | ∃ (Y : Type) (f : Fintype Y) (c : @TestChannel Y f) (R : ℝ),
    r = (R : EReal) ∧ (∀ n, c.distortion n ≤ D) ∧
      Tendsto c.normalizedInfo atTop (nhds R)}

abbrev Input := Fin 16
abbrev Output := Option Input

noncomputable def erasureKernel (x : Input) (y : Output) : ℝ :=
  if y = none ∨ y = some x then (1 / 2 : ℝ) else 0

/-- The Shannon capacity of the discrete memoryless erasure channel. -/
noncomputable def capacity : EReal :=
  sSup {r : EReal | ∃ p : Input → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    r = (mutualInfo p erasureKernel : EReal)}

abbrev Encoder := (n : ℕ) → Word Bool n → Word Output n → Bool → Input
abbrev Decoder := (n : ℕ) → (Word Output n × Output) → ℝ

def transmit (x : Input) (erased : Bool) : Output := if erased then none else some x

def run (e : Encoder) : (n : ℕ) → Word Bool n → Word Bool n → Word Output n
  | 0, _, _ => ()
  | n + 1, x, z =>
    let y := run e n x.1 z.1
    (y, transmit (e n x.1 y x.2) z.2)

/-- Expectation under an independent fair bit at each position of a word. -/
noncomputable def fairAverage : (n : ℕ) → (Word Bool n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f =>
    (fairAverage n (fun x => f (x, false)) +
      fairAverage n (fun x => f (x, true))) / 2

noncomputable def fourLosses (a b c : ℝ) : ℝ :=
  ((0 - a) ^ 2 + (1 - a) ^ 2 + (0 - b) ^ 2 + (1 - c) ^ 2) / 4

/-- The past source word and the past erasure word are independent. The four
current source and erasure pairs are equally likely given those past words. -/
noncomputable def feedbackDistortion (e : Encoder) (d : Decoder) (n : ℕ) : ℝ :=
  fairAverage n fun x =>
    fairAverage n fun z =>
      let y := run e n x z
      fourLosses (d n (y, none)) (d n (y, some (e n x y false)))
        (d n (y, some (e n x y true)))

/-- A strict capacity gap coexists with violation of the target distortion at
every time. The noiseless comparison channel also belongs to the unrestricted
optimization over real-time channels in the source question. -/
theorem main :
    rateDistortion (1 / 16) ≤ (Real.log 2 : EReal) ∧
    (Real.log 2 : EReal) < capacity ∧
    ∀ (e : Encoder) (d : Decoder) (n : ℕ), (1 / 8 : ℝ) ≤ feedbackDistortion e d n := by
  sorry

end OMA.S_mo_288863
