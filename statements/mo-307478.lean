import Mathlib

/-!
# The group of rational-function points on the quadratic twist

https://mathoverflow.net/questions/307478
The group-structure question for the stated equation is answered by adjoining
the projective point at infinity and transporting the Weierstrass group law.
The coefficients satisfy the nonsingularity condition for the elliptic case.
-/

namespace OMA.S_mo_307478

noncomputable section

abbrev K := RatFunc ℂ

def coefficient (A : Polynomial ℂ) : K := algebraMap (Polynomial ℂ) K A

def Solutions (A : Polynomial ℂ) (a b : ℂ) :=
  Option {p : K × K // coefficient A * p.2 ^ 2 =
    4 * p.1 ^ 3 + algebraMap ℂ K a * p.1 + algebraMap ℂ K b}

def model (A : Polynomial ℂ) (a b : ℂ) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, 4 * coefficient A ^ 2 * algebraMap ℂ K a,
    16 * coefficient A ^ 3 * algebraMap ℂ K b⟩

theorem main : ∀ (A : Polynomial ℂ) (a b : ℂ), A ≠ 0 → a ^ 3 + 27 * b ^ 2 ≠ 0 →
    letI : DecidableEq K := Classical.decEq K
    ∃ group : AddCommGroup (Solutions A a b), letI := group
      ∃ e : Solutions A a b ≃+ (model A a b).Point,
        e none = 0 ∧
        ∀ (p : K × K) (hp : coefficient A * p.2 ^ 2 =
            4 * p.1 ^ 3 + algebraMap ℂ K a * p.1 + algebraMap ℂ K b),
          ∃ h, e (some ⟨p, hp⟩) =
            .some (4 * coefficient A * p.1) (4 * coefficient A ^ 2 * p.2) h := by
  sorry

end

end OMA.S_mo_307478
