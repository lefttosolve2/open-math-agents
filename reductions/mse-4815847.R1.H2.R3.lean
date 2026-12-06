import OMAReductions.R_mse_4815847_R1

/-!
# A prime-power obstruction for weighted cuts of Pascal's triangle

Ppleskov's reduction #10353 replaces an avoiding real line by an integer
threshold. The present reduction removes every positive integer cut for which
a prime-power test on a smaller Pascal triangle gives an incompatible residue.
The right wing may contain partially cut rows. Thejaytang's board note 777226
established the special case in which each surviving wing is a block of full
rows. The general digit test of bobjones523 (note 914195) applies Lucas's
congruence recursively. Here the residue of the original half-mass takes a
particularly simple form and yields a uniform prime-gap obstruction.

Original question: https://math.stackexchange.com/questions/4815847
Board: https://lefttosolve.com/api/desk/board?problem=mse-4815847
Credit: @thesky1231
-/
namespace OMA.R_mse_4815847_R1_H2_R3
open Finset OMA.S_mse_4815847

/-- Cuts excluded by a prime-power residue. -/
def H1 : Prop := ∀ n : ℕ, 250<n → ∀ a b z : ℤ, |a|≤2*(n:ℤ) → |b|≤2*(n:ℤ) →
  |z|≤4*(n:ℤ)^2+1 →
  (∃ u v d t D p e : ℕ, a=(u:ℤ) ∧ b=(v:ℤ) ∧ z=(d:ℤ) ∧ 0<u ∧ 0<v ∧
      p.Prime ∧ 0<e ∧ D≤n ∧ u*n+v*t≤d ∧ d<u*n+v*(t+1) ∧
      (u+v)*D≤d ∧ d<(u+v)*(D+1) ∧ t<p^e ∧ n-t<p^e ∧ p^e≤D+1 ∧ p^e≤n ∧
      (let c := d+1-(u+v)*p^e
       (∑ r ∈ range c, ∑ j ∈ range (r+1), if u*r+v*j<c then r.choose j else 0) % p ≠ D % p)) →
  (∑ x ∈ (entries n).filter (fun x => z < a*(x.1:ℤ)+b*x.2), x.1.choose x.2) ≠
    ∑ x ∈ (entries n).filter (fun x => a*(x.1:ℤ)+b*x.2≤z), x.1.choose x.2

/-- Remaining cuts have no prime-power obstruction in the stated interval. -/
def H2 : Prop := ∀ n : ℕ, 250<n → ∀ a b z : ℤ, |a|≤2*(n:ℤ) → |b|≤2*(n:ℤ) →
  |z|≤4*(n:ℤ)^2+1 →
  ¬ (∃ u v d t D p e : ℕ, a=(u:ℤ) ∧ b=(v:ℤ) ∧ z=(d:ℤ) ∧ 0<u ∧ 0<v ∧
      p.Prime ∧ 0<e ∧ D≤n ∧ u*n+v*t≤d ∧ d<u*n+v*(t+1) ∧
      (u+v)*D≤d ∧ d<(u+v)*(D+1) ∧ t<p^e ∧ n-t<p^e ∧ p^e≤D+1 ∧ p^e≤n ∧
      (let c := d+1-(u+v)*p^e
       (∑ r ∈ range c, ∑ j ∈ range (r+1), if u*r+v*j<c then r.choose j else 0) % p ≠ D % p)) →
  (∑ x ∈ (entries n).filter (fun x => z < a*(x.1:ℤ)+b*x.2), x.1.choose x.2) ≠
    ∑ x ∈ (entries n).filter (fun x => a*(x.1:ℤ)+b*x.2≤z), x.1.choose x.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R1.H2 := by
  intro h₁ h₂ n hn a b z ha hb hz hbal
  exact h₂ n hn a b z ha hb hz (fun cert => h₁ n hn a b z ha hb hz cert hbal) hbal

end OMA.R_mse_4815847_R1_H2_R3
