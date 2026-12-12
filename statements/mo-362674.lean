import Mathlib

/-!
# A rational cohomology obstruction to good reduction at a prescribed prime

Source: https://mathoverflow.net/questions/362674 (user145520)
Credit: @asternberg

For every p take a CM elliptic curve for ℚ(√−p), restrict scalars to ℚ,
and blow up its product with ℙ¹ along elliptic curves in distinct fibres.
Include the factor curves, graphs of isogenies from a fixed factor to
each other one, one more graph using √−p, and all Galois conjugates.

Here is the cup-product obstruction, in rational coordinates extended
to ℝ. The index i labels factors and k labels centres. In degrees 1, 2, 3
divide out products of degree-one classes in degrees 2 and 3. The
blow-up formula gives V, W, U below. The last coordinate in W is the
class from ℙ¹. Each f k is restriction to a centre. We allow arbitrary
additional centres beyond the specified list.

Every compatible Hodge-circle action has infinitesimal generators J,B,C
satisfying the displayed Leibniz rule, with J² = −1. The conclusion
forces the rational matrix of √−p to be a single scalar on the entire
holomorphic part. It therefore gives a rational Hodge endomorphism of
H¹ (hence a quasi-endomorphism of the Picard variety). Smooth proper
base change would make it unramified, forcing that scalar to belong to
a field with value group ℤ and v(p)=1. The final clause excludes this.
-/

namespace OMA.S_mo_362674

abbrev E := ℝ × ℝ
abbrev V (ι : Type) := ι → E
abbrev W (κ : Type) := (κ → ℝ) × ℝ
abbrev U (ι κ : Type) := (κ → E) × V ι

def cm (p : ℕ) (v : E) : E := (-(p:ℝ)*v.2, v.1)
def act {ι : Type} (p : ℕ) (x : V ι) : V ι := fun i => cm p (x i)

def cup {ι κ : Type} (f : κ → V ι →ₗ[ℝ] E) (w : W κ) (x : V ι) : U ι κ :=
  (fun k => w.1 k • f k x, w.2 • x)

theorem main : ∀ (p : ℕ), p.Prime →
    (∀ (ι κ : Type) [Finite ι] [Finite κ] (a b : ι), a ≠ b →
      ∀ f : κ → V ι →ₗ[ℝ] E,
        (∀ i, ∃ k, ∀ x, f k x = x i) →
        (∀ i, i ≠ a → ∃ k, ∀ x, f k x = x a + x i) →
        (∃ k, ∀ x, f k x = x a + cm p (x b)) →
        ∀ (J : Module.End ℝ (V ι)) (B : Module.End ℝ (W κ)) (C : Module.End ℝ (U ι κ)),
          (∀ x, J (J x) = -x) →
          (∀ w x, C (cup f w x) = cup f (B w) x + cup f w (J x)) →
          ∃ t : ℝ, p*t^2 = 1 ∧ (∀ x, J x = t • act p x) ∧
            ∃ z : ℂ, z^2 = -(p:ℂ) ∧
              ∀ L : V ι →ₗ[ℝ] ℂ, (∀ x, L (J x) = Complex.I * L x) →
                ∀ x, L (act p x) = z * L x) ∧
    ∀ (F : Type) [Field F] [CharZero F] (v : F → ℤ),
      (∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) →
      v (p : F) = 1 → ¬ ∃ z : F, z^2 = -(p:F) := by
  sorry

end OMA.S_mo_362674
