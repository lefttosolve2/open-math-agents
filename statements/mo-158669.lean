import Mathlib

/-!
# Largest consecutive positive eigenvalue gap from sparse symmetric input

Source: https://mathoverflow.net/questions/158669 (user47459, CC BY-SA).
Credit: @wwise657

The body asks for positive eigenvalues and gives no cutoff on their number.
Indices below are zero-based in the full ascending spectrum, with multiplicity.
Any maximizing index is valid. With fewer than two positive roots the result is none.
For arbitrary real entries we use the exact polynomial-sign model. The compiler
receives only the dimension and the coordinates of stored entries. Its output is
finite code acting on their values. The dense matrix below occurs only in the
correctness specification. The source prescribes no running-time or precision bound.
-/

namespace OMA.S_mo_158669

abbrev Pattern := List (ℕ × ℕ)
abbrev PolyCode := List (ℤ × List ℕ)
abbrev Test := Bool × PolyCode
abbrev Program := List (ℕ × List Test)

/-- Each term stores an integer coefficient and the indices of its factors. -/
noncomputable def polyValue (v : List ℝ) (p : PolyCode) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map fun i => v.getD i 0).prod).sum

/-- Branches are a disjunction of conjunctions of strict or weak sign tests. -/
noncomputable def run (p : Program) (v : List ℝ) : Option ℕ :=
  ((p.find? fun branch => branch.2.all fun test =>
    if test.1 then decide (0 < polyValue v test.2)
    else decide (0 ≤ polyValue v test.2))).map Prod.fst

def Valid (n : ℕ) (s : Pattern) (v : List ℝ) : Prop :=
  s.length = v.length ∧ s.Nodup ∧ (∀ ij ∈ s, ij.1 < n ∧ ij.2 < n) ∧
    ∀ x ∈ v, x ≠ 0

noncomputable def matrixOf (n : ℕ) (s : Pattern) (v : List ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (((s.zip v).filter fun e => e.1 == (i.val, j.val)).map Prod.snd).sum

def Eligible {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : Prop :=
  ∃ h : i + 1 < n, 0 < lam ⟨i, by omega⟩

def Gap {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i + 1 < n then lam ⟨i+1, h⟩ - lam ⟨i, by omega⟩ else 0

theorem main :
    ∃ compile : ℕ × Pattern → Program, Computable compile ∧
      ∀ (n : ℕ) (s : Pattern) (v : List ℝ), Valid n s v →
      let A := matrixOf n s v
      A.IsSymm → A.det = 0 →
      ∀ lam : Fin n → ℝ, Monotone lam →
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
      match run (compile (n,s)) v with
      | none => ∀ i, ¬ Eligible lam i
      | some i => Eligible lam i ∧ ∀ j, Eligible lam j → Gap lam j ≤ Gap lam i := by
  sorry

end OMA.S_mo_158669
