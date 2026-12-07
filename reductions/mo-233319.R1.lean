import OMAStatements.S_mo_233319

/-!
The least threshold exists by Sauer–Shelah and a union encoding. Its value can
be computed using families on a bounded ground set. Newton interpolation then
leaves a concrete numerical identity in the first floor(log₂(c−1))+1 values
and the value at k.
-/

namespace OMA.R_mo_233319_R1
open Finset OMA.S_mo_233319

/-- Existence and an explicit polynomial upper bound in k. -/
def H1 : Prop := ∀ c k : ℕ, 0 < c → ∃ s, IsLeast {s | Works c k s} s ∧
  s ≤ c + 1 + (∑ i ∈ range (Nat.log 2 (c-1)+1), k.choose i) * (c-1)^c

/-- Testing a proposed threshold requires only a bounded ground set. -/
def H2 : Prop := ∀ c k s : ℕ, 0 < c →
  (∀ F ∈ ((range (s*(k+s))).powerset).powerset,
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → s ≤ (F.filter fun A => k ≤ A.card).card →
    ∃ T ⊆ F, T.card = c ∧ ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ A ∈ T, S ⊆ A) →
  Works c k s

/-- Each finite extremum agrees with the Newton interpolation of the initial extrema. -/
def H3 : Prop := ∀ c : ℕ, 0 < c → ∀ a : ℕ → ℕ,
  (∀ k, IsLeast {s : ℕ | ∀ F ∈ ((range (s*(k+s))).powerset).powerset,
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → s ≤ (F.filter fun A => k ≤ A.card).card →
    ∃ T ⊆ F, T.card = c ∧ ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ A ∈ T, S ⊆ A} (a k) ∧
    a k ≤ c + 1 + (∑ i ∈ range (Nat.log 2 (c-1)+1), k.choose i) * (c-1)^c) →
  ∀ k, (a k : ℚ) = ∑ j ∈ range (Nat.log 2 (c-1)+1),
    (k.choose j : ℚ) * ((fwdDiff (1 : ℕ))^[j] (fun x => (a x : ℚ))) 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_233319.main := by
  classical
  intro existsBound finiteCheck interpolate c hc
  choose a ha using fun k => existsBound c k hc
  have values := interpolate c hc a (by
    intro k
    refine ⟨⟨?_,?_⟩,(ha k).2⟩
    · exact fun F _ => (ha k).1.1 F
    · exact fun s hs => (ha k).1.2 (finiteCheck c k s hc hs))
  let coeff (j : ℕ) := ((fwdDiff (1 : ℕ))^[j] (fun x => (a x : ℚ))) 0
  refine ⟨∑ j ∈ range (Nat.log 2 (c-1)+1),
    Polynomial.C (coeff j / (j.factorial : ℚ)) * descPochhammer ℚ j,?_⟩
  intro k
  refine ⟨a k,?_,(ha k).1⟩
  rw [values k,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro j _
  change (k.choose j : ℚ) * coeff j = _
  rw [Polynomial.eval_mul,Polynomial.eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

end OMA.R_mo_233319_R1
