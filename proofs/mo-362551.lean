import OMAStatements.S_mo_362551
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_362551

open Polynomial

private abbrev P := Polynomial ℝ
private abbrev V := P × P × P

private noncomputable def q5 (b c e f : P) : P :=
  b * e + c * f + b * derivative f - c * derivative e +
    e * derivative c - f * derivative b

private noncomputable def product (x y : V) : V :=
  (x.1 * y.1 + q5 x.2.1 x.2.2 y.2.1 y.2.2,
    x.1 * y.2.1 + y.1 * x.2.1,
    x.1 * y.2.2 + y.1 * x.2.2)

private theorem q7 (x y : V) : product x y = product y x := by
  apply Prod.ext
  · simp only [product, q5]
    ring
  · apply Prod.ext <;> simp only [product] <;> ring

private theorem q6 (x y z : V) :
    product (x + y) z = product x z + product y z := by
  apply Prod.ext
  · simp only [product, q5, Prod.fst_add, Prod.snd_add, derivative_add]
    ring
  · apply Prod.ext <;> simp only [product, Prod.fst_add, Prod.snd_add] <;> ring

private theorem q4 (r : ℝ) (x y : V) :
    product (r • x) y = r • product x y := by
  apply Prod.ext
  · simp only [product, q5, Prod.smul_fst, Prod.smul_snd, smul_eq_C_mul,
      derivative_C_mul]
    ring
  · apply Prod.ext <;>
      simp only [product, Prod.smul_fst, Prod.smul_snd, smul_eq_C_mul] <;> ring

private noncomputable def bilinear : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ product q6 q4
    (fun x y z => by simpa only [q7 x] using q6 y z x)
    (fun r x y => by simpa only [q7 x] using q4 r y x)

private noncomputable def point (v : V) (a b : P) : V :=
  (a, b * v.2.1, b * v.2.2)

private noncomputable def qf (v : V) : Submodule ℝ V where
  carrier := {w | ∃ a b : P, w = point v a b}
  zero_mem' := ⟨0, 0, by
    change (0, 0, 0) = (0, 0 * v.2.1, 0 * v.2.2)
    simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by simp [point, add_mul]⟩
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    exact ⟨C r * a, C r * b, by simp [point, smul_eq_C_mul, mul_assoc]⟩

private noncomputable def qc (v : V) : P :=
  q5 v.2.1 v.2.2 v.2.1 v.2.2

private theorem q8 (v : V) (a b c d : P) :
    product (point v a b) (point v c d) =
      point v (a * c + b * d * qc v) (a * d + c * b) := by
  apply Prod.ext
  · simp only [product, point, qc, q5, derivative_mul]
    ring
  · apply Prod.ext <;> simp only [product, point] <;> ring

private theorem qa (v : V) :
    ∃ S : Submodule ℝ V, v ∈ S ∧
      (∀ a ∈ S, ∀ b ∈ S, product a b ∈ S) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, product (product a b) c = product a (product b c)) := by
  refine ⟨qf v, ⟨v.1, 1, by simp [point]⟩, ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, q8 v a b c d⟩
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [q8]
    congr 1 <;> ring

private theorem q2 {p q : P} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p * q).coeff (d + d) = p.coeff d * q.coeff d := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (d, d) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    by_cases hi : d < i
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : d < j := by
        by_contra! h
        apply hne
        exact Prod.ext (by simp; omega) (by simp; omega)
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
  · exact fun h => (h (Finset.mem_antidiagonal.mpr rfl)).elim

private theorem q1 {p q : P} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p * derivative q).coeff (d + d) = 0 := by
  have hderiv : (derivative q).natDegree ≤ d :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans hq)
  rw [q2 hp hderiv, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < d + 1 by omega),
    zero_mul, mul_zero]

private def qb (v : V) (d : ℕ) : Prop :=
  v.1.natDegree ≤ d ∧ v.2.1.natDegree ≤ d ∧ v.2.2.natDegree ≤ d

private theorem q3 {n d : ℕ} {x : Fin n → V}
    (h : (∑ i, product (x i) (x i)) = 0)
    (hd : ∀ i, qb (x i) d) (i : Fin n) :
    (x i).1.coeff d = 0 ∧ (x i).2.1.coeff d = 0 ∧ (x i).2.2.coeff d = 0 := by
  let L := (lcoeff ℝ (d + d)).comp (LinearMap.fst ℝ P (P × P))
  have hcoeff (j : Fin n) :
      L (product (x j) (x j)) =
        (x j).1.coeff d ^ 2 + (x j).2.1.coeff d ^ 2 + (x j).2.2.coeff d ^ 2 := by
    obtain ⟨ha, hb, hc⟩ := hd j
    change ((product (x j) (x j)).1).coeff (d + d) = _
    simp only [product, q5, coeff_add, coeff_sub, q2 ha ha,
      q2 hb hb, q2 hc hc,
      q1 hb hc, q1 hc hb,
      add_zero, sub_zero, pow_two]
    ring
  have hsum := congrArg (fun v : V => L v) h
  simp only [map_sum, map_zero, hcoeff] at hsum
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by positivity)).mp hsum i (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg ((x i).1.coeff d), sq_nonneg ((x i).2.1.coeff d),
      sq_nonneg ((x i).2.2.coeff d)]

private theorem q0 {p : P} {d : ℕ}
    (hd : p.natDegree = d) (h : p.coeff d = 0) : p = 0 :=
  leadingCoeff_eq_zero.mp (by simpa only [leadingCoeff, hd] using h)

private theorem qd (n : ℕ) (x : Fin n → V)
    (h : (∑ i, product (x i) (x i)) = 0) : ∀ i, x i = 0 := by
  have bounded (d : ℕ) (hd : ∀ i, qb (x i) d) : ∀ i, x i = 0 := by
    induction d with
    | zero =>
        intro i
        obtain ⟨ha, hb, hc⟩ := hd i
        obtain ⟨hza, hzb, hzc⟩ := q3 h hd i
        exact Prod.ext (q0 (Nat.eq_zero_of_le_zero ha) hza)
          (Prod.ext (q0 (Nat.eq_zero_of_le_zero hb) hzb)
            (q0 (Nat.eq_zero_of_le_zero hc) hzc))
    | succ d ih =>
        apply ih
        intro i
        obtain ⟨ha, hb, hc⟩ := hd i
        obtain ⟨hza, hzb, hzc⟩ := q3 h hd i
        have lower (p : P) (hle : p.natDegree ≤ d + 1) (hz : p.coeff (d + 1) = 0) :
            p.natDegree ≤ d := by
          by_contra! hlt
          have hzero := q0 (show p.natDegree = d + 1 by omega) hz
          simp [hzero] at hlt
        exact ⟨lower _ ha hza, lower _ hb hzb, lower _ hc hzc⟩
  let degree (i : Fin n) := max (x i).1.natDegree
    (max (x i).2.1.natDegree (x i).2.2.natDegree)
  apply bounded (Finset.univ.sup degree)
  intro i
  have hi : degree i ≤ Finset.univ.sup degree := Finset.le_sup (Finset.mem_univ i)
  exact ⟨(le_max_left _ _).trans hi, (le_max_of_le_right (le_max_left _ _)).trans hi,
    (le_max_of_le_right (le_max_right _ _)).trans hi⟩

private theorem q9 : ¬ Module.Finite ℝ V := by
  intro h
  have : Module.Finite ℝ V := h
  have hP : Module.Finite ℝ P :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ P (P × P)) LinearMap.inl_injective
  exact Module.not_finite_of_infinite_basis (basisMonomials ℝ) hP

private theorem qe :
    ∃ x y : V, product (product x x) (product x y) ≠ product x (product (product x x) y) := by
  refine ⟨(X, 1, 0), (0, 0, 1), ?_⟩
  intro h
  have hs := congrArg (fun v : V => v.2.1.coeff 0) h
  norm_num [product, q5, derivative_mul, derivative_add, derivative_sub] at hs

end OMA.S_mo_362551

open OMA.S_mo_362551 in
theorem OMA.solution : type_of% @OMA.S_mo_362551.main := by
  exact ⟨V, inferInstance, inferInstance, bilinear, q9, q7,
    qa, qd, qe⟩
