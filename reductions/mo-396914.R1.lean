import OMAStatements.S_mo_396914

-- Reduction mo-396914.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_396914_R1

open OMA.S_mo_396914

def H1 : Prop := (∀ a : ℤ → ℝ, TN (plus a) ↔ ∃ r A B : ℝ, 1≤r ∧ 0≤A ∧ 0≤B ∧
      (∀ i : ℤ, a i=A*r^i+B*r^(-i)) ∧
      ∀ z : ℝ, |r*z|<1 → |r⁻¹*z|<1 →
        HasSum (fun n : ℕ => a (n:ℤ)*z^n) (A/(1-r*z)+B/(1-r⁻¹*z)))

def H2 : Prop := (∀ a : ℤ → ℝ, TN (minus a) ↔ (∀ i : ℤ, a (i+2)=a i) ∧
      ∀ z : ℝ, |z|<1 → HasSum (fun n : ℕ => a (n:ℤ)*z^n) ((a 0+a 1*z)/(1-z^2)))

def H3 : Prop := (∀ a : ℤ → ℝ, (∃ i, a i≠0) →
      (TN (HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a)) →
      ∀ z : ℝ, 0<z → ¬Summable (fun i : ℤ => |a i| * z^i))

def H4 : Prop := (∀ (c A B r : ℝ) (a : ℤ → ℝ), 0≤c → 0≤B → 1<r →
      (∀ i : ℤ, a i=c+A*r^i+B*r^(-i)) →
      ((TN (posKernel a) ∧ TN (negKernel a)) ↔ B≤A)) ∧ (TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
      ¬TN (plus exampleSeq) ∧ ¬TN (minus exampleSeq))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_396914.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_396914_R1
