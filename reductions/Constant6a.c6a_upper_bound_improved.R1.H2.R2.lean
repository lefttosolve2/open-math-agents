import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1

/-! A potential counterexample can be sought among commutative idempotent associative
operation tables. Only rows with a least strict successor require a cardinality test. -/
namespace OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2

/-- The indispensable principal ideals suffice to separate all pairs of rows. -/
def H1 : Prop := ∀ n : ℕ, ∀ j : Fin n → Fin n → Fin n,
  (∀ x y, j x y = j y x) → (∀ x y z, j (j x y) z = j x (j y z)) → (∀ x, j x x = x) →
  (∀ z, (∃ u, z ≠ u ∧ j z u = u ∧ ∀ v, z ≠ v → j z v = v → j u v = v) →
    n < 2*(Finset.univ.filter (fun t => j t z = z)).card) →
  ∀ x y, x ≠ y → ∃ z, n < 2*(Finset.univ.filter (fun t => j t z = z)).card ∧
    (j x z = z ↔ j y z ≠ z)

/-- A separating set of strict-majority principal ideals bounds the universal constant
by the largest integer strictly less than half the number of rows, divided by that number. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n → Fin n → Fin n,
  (∀ x y, j x y = j y x) → (∀ x y z, j (j x y) z = j x (j y z)) → (∀ x, j x x = x) →
  (∀ x y, x ≠ y → ∃ z, n < 2*(Finset.univ.filter (fun t => j t z = z)).card ∧
    (j x z = z ↔ j y z ≠ z)) → Constant6a.C6a ≤ (((n-1)/2 : ℕ) : ℝ)/n

/-- A finite join table with a strict majority below each row having a least strict successor. -/
def H3 : Prop := ∃ n : ℕ, 2 ≤ n ∧ ∃ j : Fin n → Fin n → Fin n,
  (∀ x y, j x y = j y x) ∧ (∀ x y z, j (j x y) z = j x (j y z)) ∧ (∀ x, j x x = x) ∧
  ∀ z, (∃ u, z ≠ u ∧ j z u = u ∧ ∀ v, z ≠ v → j z v = v → j u v = v) →
    n < 2*(Finset.univ.filter (fun t => j t z = z)).card

theorem main : H1 → H2 → H3 → OMA.R_Constant6a_c6a_upper_bound_improved_R1.H2 := by
  intro essential bound ⟨n,hn,j,hc,ha,hi,ht⟩
  apply ne_of_lt
  apply (bound n hn j hc ha hi (essential n j hc ha hi ht)).trans_lt
  apply (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n))).mpr
  have h : 2*((n-1)/2) < n := by omega
  have hr : (2 : ℝ)*(((n-1)/2 : ℕ) : ℝ) < n := by exact_mod_cast h
  linarith

end OMA.R_Constant6a_c6a_upper_bound_improved_R1_H2_R2
