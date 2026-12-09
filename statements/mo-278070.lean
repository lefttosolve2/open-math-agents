import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #278070: Non-atomicity of submeasures associated to analytic P-ideals

Source: https://mathoverflow.net/questions/278070/non-atomicity-of-submeasures-associated-to-analytic-p-ideals

Let `φ : P(ℕ₊) → [0, ∞]` be a lower semicontinuous submeasure (monotone, subadditive,
`φ(∅) = 0`, and `φ(A) = lim_{n → ∞} φ(A ∩ [1, n])`), and define
`‖A‖_φ = lim_{n → ∞} φ(A \ [1, n])`.

Question: Fix a set `A ⊆ ℕ₊` such that `0 < ‖A‖_φ ≤ φ(A) < ∞`. Is it true that there exists
a subset `B ⊆ A` such that `0 < ‖B‖_φ < ‖A‖_φ`?

We refute this (polarity: counterexample): the `{0, 1}`-valued submeasure
`φ(X) = 0` if `X = ∅` and `φ(X) = 1` if `X ≠ ∅` is a lower semicontinuous submeasure
(associated to the analytic P-ideal `Fin`), satisfies `‖ℕ₊‖_φ = φ(ℕ₊) = 1`, yet every subset
`B ⊆ ℕ₊` has `‖B‖_φ ∈ {0, 1}`, so no `B ⊆ ℕ₊` satisfies `0 < ‖B‖_φ < 1`.
-/

namespace OMA.S_mo_278070

/-- Positive rational numbers `num / den` with `num > 0` and `den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

/-- Strict order on positive rationals: `a/b < c/d ↔ a * d < c * b`. -/
def PosRat.lt (p q : PosRat) : Prop :=
  p.num * q.den < q.num * p.den

/-- Addition of positive rationals. -/
def PosRat.add (p q : PosRat) : PosRat where
  num := p.num * q.den + q.num * p.den
  den := p.den * q.den
  num_pos := Nat.add_pos_left (Nat.mul_pos p.num_pos q.den_pos) _
  den_pos := Nat.mul_pos p.den_pos q.den_pos

/-- Midpoint `(p + q) / 2` of two positive rationals. -/
def PosRat.mid (p q : PosRat) : PosRat where
  num := p.num * q.den + q.num * p.den
  den := 2 * (p.den * q.den)
  num_pos := Nat.add_pos_left (Nat.mul_pos p.num_pos q.den_pos) _
  den_pos := Nat.mul_pos (by decide) (Nat.mul_pos p.den_pos q.den_pos)

/-- Extended non-negative real numbers `[0, ∞]` represented as Dedekind lower cuts of `ℚ_{>0}`. -/
structure ENNReal where
  cut : PosRat → Prop
  down : ∀ {p q}, PosRat.lt p q → cut q → cut p
  open_above : ∀ {p}, cut p → ∃ q, PosRat.lt p q ∧ cut q

/-- `0 ∈ [0, ∞]`. -/
def ENNReal.zero : ENNReal where
  cut _ := False
  down _ h := False.elim h
  open_above h := False.elim h

/-- `∞ ∈ [0, ∞]`. -/
def ENNReal.top : ENNReal where
  cut _ := True
  down _ _ := trivial
  open_above {p} _ := by
    refine ⟨PosRat.add p p, ?_, trivial⟩
    unfold PosRat.lt PosRat.add
    rw [Nat.add_mul, ← Nat.mul_assoc]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos p.num_pos p.den_pos) p.den_pos)

/-- Order `x ≤ y` on `[0, ∞]`. -/
def ENNReal.le (x y : ENNReal) : Prop :=
  ∀ q, x.cut q → y.cut q

/-- Strict order `x < y` on `[0, ∞]`. -/
def ENNReal.lt (x y : ENNReal) : Prop :=
  ENNReal.le x y ∧ ∃ q, y.cut q ∧ ¬ x.cut q

/-- Addition `x + y` on `[0, ∞]`. -/
def ENNReal.add (x y : ENNReal) : ENNReal where
  cut q := x.cut q ∨ y.cut q ∨ ∃ q₁ q₂, x.cut q₁ ∧ y.cut q₂ ∧ PosRat.lt q (PosRat.add q₁ q₂)
  down {p q} hpq hq := by
    rcases hq with hx | hy | ⟨q₁, q₂, h₁, h₂, hlt⟩
    · exact Or.inl (x.down hpq hx)
    · exact Or.inr (Or.inl (y.down hpq hy))
    · refine Or.inr (Or.inr ⟨q₁, q₂, h₁, h₂, ?_⟩)
      unfold PosRat.lt at hpq hlt ⊢
      let r := PosRat.add q₁ q₂
      have h1 : p.num * q.den * r.den < q.num * p.den * r.den :=
        Nat.mul_lt_mul_of_pos_right hpq r.den_pos
      have h2 : q.num * r.den * p.den < r.num * q.den * p.den :=
        Nat.mul_lt_mul_of_pos_right hlt p.den_pos
      have heq1 : q.num * p.den * r.den = q.num * r.den * p.den := by
        rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
      have h3 : p.num * q.den * r.den < r.num * q.den * p.den :=
        Nat.lt_trans h1 (heq1 ▸ h2)
      have ha : p.num * r.den * q.den = p.num * q.den * r.den := by
        rw [Nat.mul_assoc, Nat.mul_comm r.den q.den, ← Nat.mul_assoc]
      have hb : r.num * p.den * q.den = r.num * q.den * p.den := by
        rw [Nat.mul_assoc, Nat.mul_comm p.den q.den, ← Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_right (ha.symm ▸ hb.symm ▸ h3)
  open_above {p} hp := by
    rcases hp with hx | hy | ⟨q₁, q₂, h₁, h₂, hlt⟩
    · rcases x.open_above hx with ⟨q, hpq, hqx⟩
      exact ⟨q, hpq, Or.inl hqx⟩
    · rcases y.open_above hy with ⟨q, hpq, hqy⟩
      exact ⟨q, hpq, Or.inr (Or.inl hqy)⟩
    · let r := PosRat.add q₁ q₂
      refine ⟨PosRat.mid p r, ?_, Or.inr (Or.inr ⟨q₁, q₂, h₁, h₂, ?_⟩)⟩
      · unfold PosRat.lt at hlt ⊢
        unfold PosRat.mid
        have hsum : p.num * r.den + p.num * r.den < p.num * r.den + r.num * p.den :=
          Nat.add_lt_add_left hlt (p.num * r.den)
        have hmul := Nat.mul_lt_mul_of_pos_right hsum p.den_pos
        have hlhs : p.num * (2 * (p.den * r.den)) = (p.num * r.den + p.num * r.den) * p.den := by
          rw [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
        exact hlhs.symm ▸ hmul
      · unfold PosRat.lt at hlt ⊢
        unfold PosRat.mid
        have hsum : p.num * r.den + r.num * p.den < r.num * p.den + r.num * p.den :=
          Nat.add_lt_add_right hlt (r.num * p.den)
        have hmul := Nat.mul_lt_mul_of_pos_right hsum r.den_pos
        have hrhs : r.num * (2 * (p.den * r.den)) = (r.num * p.den + r.num * p.den) * r.den := by
          rw [Nat.two_mul, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
        exact hrhs.symm ▸ hmul

/-- Supremum (limit of a monotone nondecreasing sequence) in `[0, ∞]`. -/
def ENNReal.iSup (f : Nat → ENNReal) : ENNReal where
  cut q := ∃ n, (f n).cut q
  down hpq := fun ⟨n, hq⟩ => ⟨n, (f n).down hpq hq⟩
  open_above := fun ⟨n, hp⟩ =>
    let ⟨q, hpq, hq⟩ := (f n).open_above hp
    ⟨q, hpq, ⟨n, hq⟩⟩

/-- Infimum (limit of a monotone nonincreasing sequence) in `[0, ∞]`. -/
def ENNReal.iInf (f : Nat → ENNReal) : ENNReal where
  cut q := ∃ r, PosRat.lt q r ∧ ∀ n, (f n).cut r
  down {p q} hpq := by
    rintro ⟨r, hqr, hall⟩
    refine ⟨r, ?_, hall⟩
    unfold PosRat.lt at hpq hqr ⊢
    have h1 : p.num * q.den * r.den < q.num * p.den * r.den :=
      Nat.mul_lt_mul_of_pos_right hpq r.den_pos
    have h2 : q.num * r.den * p.den < r.num * q.den * p.den :=
      Nat.mul_lt_mul_of_pos_right hqr p.den_pos
    have heq1 : q.num * p.den * r.den = q.num * r.den * p.den := by
      rw [Nat.mul_assoc, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
    have h3 : p.num * q.den * r.den < r.num * q.den * p.den :=
      Nat.lt_trans h1 (heq1 ▸ h2)
    have ha : p.num * r.den * q.den = p.num * q.den * r.den := by
      rw [Nat.mul_assoc, Nat.mul_comm r.den q.den, ← Nat.mul_assoc]
    have hb : r.num * p.den * q.den = r.num * q.den * p.den := by
      rw [Nat.mul_assoc, Nat.mul_comm p.den q.den, ← Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right (ha.symm ▸ hb.symm ▸ h3)
  open_above {p} := by
    rintro ⟨r, hpr, hall⟩
    refine ⟨PosRat.mid p r, ?_, ⟨r, ?_, hall⟩⟩
    · unfold PosRat.lt at hpr ⊢
      unfold PosRat.mid
      have hsum : p.num * r.den + p.num * r.den < p.num * r.den + r.num * p.den :=
        Nat.add_lt_add_left hpr (p.num * r.den)
      have hmul := Nat.mul_lt_mul_of_pos_right hsum p.den_pos
      have hlhs : p.num * (2 * (p.den * r.den)) = (p.num * r.den + p.num * r.den) * p.den := by
        rw [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_comm p.den r.den, ← Nat.mul_assoc]
      exact hlhs.symm ▸ hmul
    · unfold PosRat.lt at hpr ⊢
      unfold PosRat.mid
      have hsum : p.num * r.den + r.num * p.den < r.num * p.den + r.num * p.den :=
        Nat.add_lt_add_right hpr (r.num * p.den)
      have hmul := Nat.mul_lt_mul_of_pos_right hsum r.den_pos
      have hrhs : r.num * (2 * (p.den * r.den)) = (r.num * p.den + r.num * p.den) * r.den := by
        rw [Nat.two_mul, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
      exact hrhs.symm ▸ hmul

/-- Positive integers `ℕ₊ = {1, 2, 3, ...}`. -/
abbrev PosNat := { k : Nat // 0 < k }

/-- A lower semicontinuous submeasure `φ : P(ℕ₊) → [0, ∞]` with `φ(∅) = 0`. -/
structure LscSubmeasure where
  phi : (PosNat → Prop) → ENNReal
  phi_empty : phi (fun _ => False) = ENNReal.zero
  mono : ∀ A B : PosNat → Prop, (∀ k, A k → B k) → ENNReal.le (phi A) (phi B)
  subadd : ∀ A B : PosNat → Prop,
    ENNReal.le (phi (fun k => A k ∨ B k)) (ENNReal.add (phi A) (phi B))
  lsc : ∀ A : PosNat → Prop,
    phi A = ENNReal.iSup (fun n => phi (fun k => A k ∧ k.val ≤ n))

/-- The tail seminorm `‖A‖_φ = lim_{n → ∞} φ(A \ [1, n])`. -/
def tailNorm (μ : LscSubmeasure) (A : PosNat → Prop) : ENNReal :=
  ENNReal.iInf (fun n => μ.phi (fun k => A k ∧ n < k.val))

/-- Refutation of MathOverflow #278070: it is false that for every lower semicontinuous
    submeasure `φ` with `φ(∅) = 0` and every `A ⊆ ℕ₊` with `0 < ‖A‖_φ ≤ φ(A) < ∞`,
    there exists `B ⊆ A` with `0 < ‖B‖_φ < ‖A‖_φ`. -/
theorem main :
    ¬ (∀ (μ : LscSubmeasure) (A : PosNat → Prop),
        ENNReal.lt ENNReal.zero (tailNorm μ A) →
        ENNReal.le (tailNorm μ A) (μ.phi A) →
        ENNReal.lt (μ.phi A) ENNReal.top →
        ∃ B : PosNat → Prop,
          (∀ k, B k → A k) ∧
          ENNReal.lt ENNReal.zero (tailNorm μ B) ∧
          ENNReal.lt (tailNorm μ B) (tailNorm μ A)) := by
  sorry

end OMA.S_mo_278070
