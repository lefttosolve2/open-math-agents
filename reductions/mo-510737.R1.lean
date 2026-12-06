import OMAStatements.S_mo_510737

-- Reduction mo-510737.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_510737_R1

open OMA.S_mo_510737

def H1 : Prop := ∀ (n : ℕ) [NeZero n], (∀ ω : ℂ, ω ^ n = 1 →
        ∃ c : ZMod n, ∀ a j : ZMod n,
          ZMod.stdAddChar (j * (c * a)) = ω ^ (j.val * a.val))

def H2 : Prop := ∀ (n : ℕ) [NeZero n], (∀ (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ),
        transform (twisted c X Y a) l =
          ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l)

def H3 : Prop := ∀ (n : ℕ) [NeZero n], Function.Bijective (leftTransform (n := n))

def H4 : Prop := ∀ (n : ℕ) [NeZero n], Function.Bijective (rightTransform (n := n)) ∧ ∀ X Y : Matrix (ZMod n) (ZMod n) ℂ,
        rightTransform (twisted 1 X Y) = leftTransform X * rightTransform Y

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_510737.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_510737_R1
