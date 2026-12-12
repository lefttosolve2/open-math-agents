import Mathlib

/-!
# Dense symmetric spectral-radius estimation in the entry-query model

Source: https://mathoverflow.net/questions/309970
Credit: @treybeathard-jpg

For symmetric real matrices, the spectral radius is the supremum of
the absolute Rayleigh quotient on the unit sphere. Even with a fixed
radius window [2,4], and with every input entry strictly positive and
the matrix positive definite, a deterministic entry-query algorithm
guaranteeing additive error 1/4 must read at least one entry from every
off-diagonal symmetric pair on a single input. Reading one triangle
gives matching quadratic input-query complexity. Arithmetic costs and
precision dependence are separate.

The trace-moment bound supplies a deterministic spectral-radius
certificate from matrix powering. The accompanying proof explains
its precision dependence and comparison to randomized Krylov methods.
-/

namespace OMA.S_mo_309970

open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

def sqNorm {n : ℕ} (v : Vec n) : ℝ := ∑ i, v i ^ 2

def quad {n : ℕ} (A : Mat n) (v : Vec n) : ℝ := v ⬝ᵥ (A *ᵥ v)

def values {n : ℕ} (A : Mat n) : Set ℝ :=
  {r | ∃ v : Vec n, sqNorm v = 1 ∧ r = |quad A v|}

noncomputable def radius {n : ℕ} (A : Mat n) : ℝ := sSup (values A)

def Promised {n : ℕ} (A : Mat n) : Prop :=
  A.PosDef ∧ (∀ i j, 0 < A i j) ∧ 2 ≤ radius A ∧ radius A ≤ 4

noncomputable def δ (n : ℕ) : ℝ := (16 * n : ℝ)⁻¹

noncomputable def base (n : ℕ) : Mat n := (2 : ℝ) • (1 : Mat n) + Matrix.of (fun _ _ => δ n)

noncomputable def spike {n : ℕ} (i j : Fin n) : Mat n :=
  base n + Matrix.single i j 1 + Matrix.single j i 1

inductive Query (n : ℕ)
  | answer : ℝ → Query n
  | read : Fin n × Fin n → (ℝ → Query n) → Query n

def Query.run {n : ℕ} (A : Mat n) : Query n → ℝ
  | .answer q => q
  | .read ij next => (next (A ij.1 ij.2)).run A

def Query.reads {n : ℕ} (A : Mat n) : Query n → Finset (Fin n × Fin n)
  | .answer _ => ∅
  | .read ij next => insert ij ((next (A ij.1 ij.2)).reads A)

noncomputable def eigenRadius {n : ℕ} (A : Mat (n + 1)) (h : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |h.eigenvalues i|)

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ t : Query n,
      (∀ A : Mat n, Promised A → |t.run A - radius A| ≤ 1/4) →
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)).card ≤
        (t.reads (base n)).card) ∧
    (∀ (n : ℕ) (A : Mat (n + 1)) (h : A.IsHermitian) (k : ℕ),
      radius A = eigenRadius A h ∧
      eigenRadius A h ^ (2*k) ≤ (A ^ (2*k)).trace ∧
      (A ^ (2*k)).trace ≤ (n + 1 : ℝ) * eigenRadius A h ^ (2*k)) := by
  sorry

end OMA.S_mo_309970
