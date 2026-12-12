import Mathlib

/-!
# Proper subbundles containing the partial-normalization Hodge powers

Source: https://mathoverflow.net/questions/490539 (David Lehavi)
Credit: @asternberg

Over ℂ use the stable-curve stack and pull the boundary requirement
back to its normalization (each choice of a nonseparating node).
For every g≥2 the proposed nonexistence fails in sufficiently high
divisible degrees. The kernel of a surjection from Symᵈ of the Hodge
bundle to a line bundle will do.

Here is the fibre calculation with all stabilizers and all branches at
once. At a curve with r nonseparating nodes, P is the product of the
r residue linear forms. It is nonzero and homogeneous of degree r.
The finite automorphism group G acts on the polynomial ring. Choose
a nonzero point x, a nonzero linear form A vanishing there and a linear
form B nonvanishing on its finite orbit. Put h=N/|G|, with N a common
multiple of the stabilizer orders. The statement produces s+1 independent
invariant forms of degree (r+s)N divisible by P, explicitly as products
of orbit norms. Their factors lift locally, so they are in the evaluation
image of the sheaf of allowed sections. With n=3g−3 and s=2n−r their
number exceeds the dimension of the entire moduli space. Twisting
by an ample bundle from the coarse space and avoiding the incidence
locus gives the surjection. See the PR for this global step.
-/

namespace OMA.S_mo_490539

open MvPolynomial
noncomputable section

abbrev Poly (σ : Type) := MvPolynomial σ ℂ

def orbit {G σ : Type} [Group G] [Fintype G] (ρ : G →* (Poly σ ≃ₐ[ℂ] Poly σ))
    (f : Poly σ) (h : ℕ) : Poly σ := (∏ g : G, ρ g f)^h

theorem main :
    ∀ (G σ : Type) [Group G] [Fintype G] [Finite σ]
      (ρ : G →* (Poly σ ≃ₐ[ℂ] Poly σ)) (P A B : Poly σ) (x : σ → ℂ)
      (r s h : ℕ), 0 < h → P ≠ 0 → A ≠ 0 →
      (∀ g, IsHomogeneous (ρ g P) r ∧ IsHomogeneous (ρ g A) 1 ∧
        IsHomogeneous (ρ g B) 1) →
      aeval x A = 0 → (∀ g, aeval x (ρ g B) ≠ 0) →
      let F := fun i : Fin (s+1) =>
        orbit ρ P h * (orbit ρ A h ^ i.val * orbit ρ B h ^ (s-i.val))
      LinearIndependent ℂ F ∧ ∀ i,
        IsHomogeneous (F i) ((r+s)*(Fintype.card G*h)) ∧ P ∣ F i ∧
          ∀ g, ρ g (F i) = F i := by
  sorry

end
end OMA.S_mo_490539
