import Mathlib

/-!
# One proper holomorphic family with unbounded h^(1,0)

Source: https://mathoverflow.net/questions/373547 (user164740)
Credit: @asternberg

Start with a complex elliptic curve E. Over the connected base ℂˣ,
take coordinates (z,w,u) in (ℂ²−0) × ℂˣ × E². At parameter s use the
commuting generators

    (z,w,u) ↦ (z,λw,Au),        (z,w,u) ↦ (2z,sw,u),

where A has rows (2,1),(1,1) and λ=(3+√5)/2. Quotient first by
the first generator, making a compact E²-bundle over ℂˣ/λ^ℤ in
(w,u). Quotient next by the second, giving a compact-fibre bundle
over the Hopf surface times ℂˣ. The dilation tests below give compact
annuli and local finiteness. Thus projection to s is proper.

The vertical forms are f(z,w)((λ−1)du₁+du₂) with duᵢ invariant.
Their descent equations below include the pullback on tangent vectors.
At every s=2^m there are m+1 independent such holomorphic forms.
This explicit unbounded sequence forces infinitely many Hodge diamonds.
-/

namespace OMA.S_mo_373547

noncomputable section

def lam : ℝ := (3+Real.sqrt 5)/2
abbrev P := (ℂ × ℂ) × ℂ
def domain : Set P := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}

def autom (u : ℂ × ℂ) : ℂ × ℂ := (2*u.1+u.2,u.1+u.2)
def weight (u : ℂ × ℂ) : ℂ := ((lam:ℂ)-1)*u.1+u.2

def descends (s : ℂ) (f : P → ℂ) : Prop :=
  DifferentiableOn ℂ f domain ∧
  ∀ q ∈ domain, ∀ u : ℂ × ℂ,
    f (q.1,(lam:ℂ)*q.2) * weight (autom u) = f q * weight u ∧
    f ((2:ℂ) • q.1,s*q.2) * weight u = f q * weight u

def form (m : ℕ) (i : Fin (m+1)) (q : P) : ℂ :=
  q.1.1^i.val * q.1.2^(m-i.val) / q.2

theorem main :
    (1 < lam ∧ lam^2 = 3*lam-1 ∧ Function.Bijective autom) ∧
    (∀ a : ℝ, 1 < a →
      (∀ x : ℝ, 0 < x → ∃ n : ℤ, 1 ≤ a^n*x ∧ a^n*x < a) ∧
      (∀ r R : ℝ, 0 < r → {n : ℤ | r ≤ a^n ∧ a^n ≤ R}.Finite)) ∧
    (∀ m, (2:ℂ)^m ≠ 0 ∧ ∀ i, descends ((2:ℂ)^m) (form m i)) ∧
    ∀ m, LinearIndependent ℂ (fun i : Fin (m+1) =>
      fun q : domain => fun u : ℂ × ℂ => form m i q.val * weight u) := by
  sorry

end
end OMA.S_mo_373547
