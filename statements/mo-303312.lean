import Mathlib

/-!
# The inverse Frobenius on a complete perfect Tate ring

Source: https://mathoverflow.net/questions/303312
Credit: Corvin Paul (MathOverflow question); Bhargav Bhatt,
https://websites.umich.edu/~bhattb/teaching/mat679w17/lectures.pdf,
Lemma 7.1.6.

Specify a Tate topology by the neighborhood basis t^n A₀, where A₀
is a ring of definition and t is a topologically nilpotent unit. The
continuity of the inverse Frobenius is an additive open-mapping result.
Baire category first gives a neighborhood inside the closure of the
image of A₀. Successive approximation along the t^n A₀ then gives
openness of the image itself. The same estimates give a single bounded
set containing all power-bounded elements.

The Banach-algebra formulation also states the norm estimate for the
inverse Frobenius and the resulting bound on power-bounded elements.
-/

namespace OMA.S_mo_303312

def tMultiple {A : Type} [CommRing A] (R : Subring A) (t : Aˣ) (n : ℕ) : Set A :=
  (fun a : A => (t : A) ^ n * a) '' (R : Set A)

def HasTateBasis {A : Type} [CommRing A] [TopologicalSpace A]
    (R : Subring A) (t : Aˣ) : Prop :=
  (t : A) ∈ R ∧ (∀ n, tMultiple R t n ∈ nhds (0 : A)) ∧
    ∀ U ∈ nhds (0 : A), ∃ n, tMultiple R t n ⊆ U

theorem main :
    (∀ (p : ℕ) (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [T2Space A] [CompleteSpace A] [CharP A p] [PerfectRing A p],
      Nat.Prime p → ∀ (R : Subring A) (t : Aˣ), HasTateBasis R t →
        (∃ root : A → A, Continuous root ∧ ∀ a, (root a) ^ p = a) ∧
        ∃ J : ℕ, ∀ a : A, (∃ N : ℕ, ∀ m : ℕ, (t : A) ^ N * a ^ m ∈ R) →
          (t : A) ^ J * a ∈ R) ∧
    (∀ (p : ℕ) (K A : Type) [NontriviallyNormedField K]
      [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] [CharP A p] [PerfectRing A p],
      Nat.Prime p →
      (∃ C : ℝ, 0 < C ∧ ∀ a : A, ‖a‖ ^ p ≤ C * ‖a ^ p‖) ∧
      ∃ B : ℝ, ∀ a : A, (∃ M : ℝ, ∀ m : ℕ, ‖a ^ m‖ ≤ M) → ‖a‖ ≤ B) := by
  sorry

end OMA.S_mo_303312
