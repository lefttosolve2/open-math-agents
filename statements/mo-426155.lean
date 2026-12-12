import Mathlib

/-!
# Semisimple monodromy for a cyclic quotient fixing the branches
Source: https://mathoverflow.net/questions/426155 (Will Chen)
Credit: @asternberg

Collapse the vanishing circles. In a splitting write V for their
span and W for H₁ of the nodal fibre. Downstairs monodromy has block
form T(v,w)=(v+Cw,Gw), where G is the inverse deck action on W.
The formula below explicitly splits off the unipotent shear D and
conjugates the semisimple factor to 1 ⊕ G. No independence of the
individual vanishing circles is required.
-/
namespace OMA.S_mo_426155
theorem main : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (n : ℕ), 0 < n → ∀ (G : Module.End ℂ W) (C : W →ₗ[ℂ] V), G^n = 1 →
    ∃ D L : W →ₗ[ℂ] V, (∀ w, D (G w) = D w) ∧
      (∀ w, C w = D w + L (G w) - L w) ∧
      let T := fun x : V × W => (x.1 + C x.2, G x.2)
      let B := fun x : V × W => (x.1 + L x.2, x.2)
      Function.Bijective B ∧
        ∀ v w, T (B (v,w)) = B (v + D w, G w) := by
  sorry
end OMA.S_mo_426155
