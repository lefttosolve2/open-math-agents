import Mathlib
/-! # Obstruction against the existence of a splitting in a fibered category
https://mathoverflow.net/questions/24011

Nonabelian factor sets for the surjective group homomorphism case.
-/
namespace OMA.S_mo_24011
variable {G Q : Type*} [Group G] [Group Q]
def Normalized (p : G →* Q) (s : Q → G) : Prop := s 1 = 1 ∧ ∀ x, p (s x) = x

def twist (s : Q → G) (x : Q) (a : G) : G := s x * a * (s x)⁻¹

def defect (s : Q → G) (x y : Q) : G := s x * s y * (s (x*y))⁻¹

def changed (p : G →* Q) (s : Q → G) (b : Q → p.ker) (x : Q) : G := (b x : G) * s x

theorem main : ∀ (p : G →* Q), Function.Surjective p →
    (∃ s, Normalized p s) ∧ ∀ s, Normalized p s →
    (∀ x a, a ∈ p.ker → twist s x a ∈ p.ker) ∧
    (∀ x y, defect s x y ∈ p.ker) ∧
    (∀ x, defect s 1 x = 1 ∧ defect s x 1 = 1) ∧
    (∀ x y (a : p.ker), twist s x (twist s y a) =
      defect s x y * twist s (x*y) a * (defect s x y)⁻¹) ∧
    (∀ x y z, defect s x y * defect s (x*y) z = twist s x (defect s y z) * defect s x (y*z)) ∧
    (∀ t, Normalized p t → ∃ b : Q → p.ker, b 1 = 1 ∧ t = changed p s b) ∧
    (∀ (b : Q → p.ker) x y, defect (changed p s b) x y =
      (b x : G) * twist s x (b y) * defect s x y * (b (x*y) : G)⁻¹) ∧
    ((∃ f : Q →* G, ∀ x, p (f x) = x) ↔ ∃ b : Q → p.ker, b 1 = 1 ∧
      ∀ x y, (b x : G) * twist s x (b y) * defect s x y * (b (x*y) : G)⁻¹ = 1) := by sorry
end OMA.S_mo_24011
