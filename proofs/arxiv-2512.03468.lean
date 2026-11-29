import OMAStatements.S_arxiv_2512_03468
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

section
namespace LucasFrobenius

open Polynomial

/-- Lucas sequence of the second kind, with characteristic polynomial X² − P X + Q. -/
def lucasV {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n+2 => P * lucasV P Q (n+1) - Q * lucasV P Q n

theorem map_lucasV {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P Q : R) (n : ℕ) :
    f (lucasV P Q n) = lucasV (f P) (f Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [lucasV, map_ofNat]
  | one => rfl
  | more n ih₀ ih₁ =>
    simp only [lucasV, map_sub, map_mul, ih₀, ih₁]

theorem lucasV_roots {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    lucasV (a+b) (a*b) n = a^n + b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasV, one_add_one_eq_two]
  | one => simp [lucasV]
  | more n ih₀ ih₁ =>
    rw [lucasV, ih₀, ih₁]
    simp only [pow_succ]
    ring

variable {R : Type*} [CommRing R]

private noncomputable def quadratic (P Q : R) : R[X] := X ^ 2 - C P * X + C Q

private abbrev SplitRing (P Q : R) := AdjoinRoot (quadratic P Q)

private noncomputable def intoSplit (P Q : R) : R →+* SplitRing P Q :=
  AdjoinRoot.of (quadratic P Q)

private noncomputable def first (P Q : R) : SplitRing P Q :=
  AdjoinRoot.root (quadratic P Q)

private noncomputable def second (P Q : R) : SplitRing P Q :=
  intoSplit P Q P - first P Q

private theorem root_add (P Q : R) : first P Q + second P Q = intoSplit P Q P := by
  unfold second
  ring

private theorem root_mul (P Q : R) : first P Q * second P Q = intoSplit P Q Q := by
  have h := AdjoinRoot.eval₂_root (quadratic P Q)
  change (quadratic P Q).eval₂ (intoSplit P Q) (first P Q) = 0 at h
  simp only [quadratic, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  unfold second
  linear_combination -h

private theorem intoSplit_injective [IsDomain R] (P Q : R) :
    Function.Injective (intoSplit P Q) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  have hc : (quadratic P Q).coeff 2 = 1 := by
    simp [quadratic, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have hd : (2 : WithBot ℕ) ≤ (quadratic P Q).degree :=
    le_degree_of_ne_zero (by rw [hc]; exact one_ne_zero)
  exact ne_of_gt ((by norm_num : (0 : WithBot ℕ) < 2).trans_le hd)

private theorem intoSplit_lucas (P Q : R) (n : ℕ) :
    intoSplit P Q (lucasV P Q n) = first P Q ^ n + second P Q ^ n := by
  rw [map_lucasV, ← root_add P Q, ← root_mul P Q, lucasV_roots]

theorem lucasV_mul_index [IsDomain R] (P Q : R) (n k : ℕ) :
    lucasV (lucasV P Q n) (Q^n) k = lucasV P Q (n*k) := by
  apply intoSplit_injective P Q
  rw [map_lucasV, intoSplit_lucas, map_pow, ← root_mul, mul_pow,
    lucasV_roots, intoSplit_lucas]
  simp only [pow_mul]

private theorem lucasV_prime_in_char [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p] (P Q : R) :
    lucasV P Q p = P^p := by
  letI : CharP (SplitRing P Q) p := ⟨fun k => by
      rw [← map_natCast (intoSplit P Q)]
      constructor
      · intro h
        exact (CharP.cast_eq_zero_iff R p k).1 ((intoSplit_injective P Q) (h.trans (map_zero _).symm))
      · intro h
        rw [(CharP.cast_eq_zero_iff R p k).2 h, map_zero]⟩
  apply intoSplit_injective P Q
  rw [intoSplit_lucas, map_pow, ← root_add, add_pow_char]

theorem prime_polynomial_decomposition (p : ℕ) [Fact p.Prime] :
    ∃ W : MvPolynomial (Fin 2) ℤ, ∀ P Q : ℤ,
      lucasV P Q p = P^p + (p : ℤ) * W.eval ![P,Q] := by
  let X₀ := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  let X₁ := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  have hh : MvPolynomial.C (p : ℤ) ∣ lucasV X₀ X₁ p - X₀^p := by
    apply (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z p) _).2
    change (MvPolynomial.map (Int.castRingHom (ZMod p))) (lucasV X₀ X₁ p - X₀^p) = 0
    rw [map_sub, map_lucasV, map_pow, lucasV_prime_in_char, sub_self]
  obtain ⟨W,hW⟩ := hh
  refine ⟨W,fun P Q => ?_⟩
  have h := congrArg (MvPolynomial.eval ![P,Q]) hW
  change (MvPolynomial.eval ![P,Q]) (lucasV X₀ X₁ p - X₀^p) =
    (MvPolynomial.eval ![P,Q]) (MvPolynomial.C (p : ℤ) * W) at h
  simp only [map_sub, map_lucasV, map_pow, map_mul, X₀, X₁, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact sub_eq_iff_eq_add'.1 h

end LucasFrobenius
end

section
namespace LucasFrobenius

open Finset

private theorem modEq_lift_prime_power (p d : ℕ) [Fact p.Prime] (hd : 0 < d)
    {x y : ℤ} (h : Int.ModEq ((p : ℤ)^d) x y) :
    Int.ModEq ((p : ℤ)^(d+1)) (x ^ p) (y ^ p) := by
  have hxy : (p : ℤ)^d ∣ y-x := Int.modEq_iff_dvd.mp h
  have hpdiv : (p : ℤ) ∣ (p : ℤ)^d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact ⟨(p:ℤ)^k, by rw [pow_succ']⟩
  have hred : (x : ZMod p) = (y : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).2 (dvd_trans hpdiv hxy)
  let W := ∑ i ∈ range p, y^i * x^(p-1-i)
  have hW : (p : ℤ) ∣ W := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd W p).1
    dsimp [W]
    push_cast
    rw [hred]
    calc
      _ = ∑ i ∈ range p, (y : ZMod p)^(p-1) := by
        apply sum_congr rfl
        intro i hi
        rw [← pow_add, show i + (p-1-i) = p-1 by have := mem_range.mp hi; omega]
      _ = 0 := by simp
  apply Int.modEq_iff_dvd.mpr
  have hmul := mul_dvd_mul hW hxy
  rw [show W * (y-x) = y^p-x^p by exact geom_sum₂_mul y x p] at hmul
  simpa only [pow_succ'] using hmul

private theorem int_pow_prime_modEq (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Int.ModEq (p : ℤ) (a^p) a := by
  apply (Int.modEq_iff_dvd).2
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1
  push_cast
  exact ZMod.pow_card (a : ZMod p)

private theorem modEq_int_power_iterates (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    Int.ModEq ((p : ℤ)^(k+1)) (a^(p^(k+1))) (a^(p^k)) := by
  induction k with
  | zero => simpa using int_pow_prime_modEq p a
  | succ k ih =>
    simpa only [Nat.succ_eq_add_one, pow_succ p (k+1), pow_succ p k, pow_mul] using
      modEq_lift_prime_power p (k+1) (by omega) ih

private theorem eval_modEq {m a b c d : ℤ}
    (h : Int.ModEq m a c) (h' : Int.ModEq m b d) (W : MvPolynomial (Fin 2) ℤ) :
    Int.ModEq m (W.eval ![a,b]) (W.eval ![c,d]) := by
  have hvec (i : Fin 2) : Int.ModEq m (![a,b] i) (![c,d] i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h'
  induction W using MvPolynomial.induction_on with
  | C x => simp
  | add W Z hw hz => simpa only [map_add] using hw.add hz
  | mul_X W i hw => simpa only [map_mul, MvPolynomial.eval_X] using hw.mul (hvec i)

/-- Adjacent prime-power dilations of the index of any integral Lucas V sequence
are congruent modulo the higher prime power. -/
theorem lucasV_prime_power_index_congr (P Q : ℤ) (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    Int.ModEq ((p : ℤ)^(k+1)) (lucasV P Q (p^(k+1)*n)) (lucasV P Q (p^k*n)) := by
  obtain ⟨W,hW⟩ := prime_polynomial_decomposition p
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul]
    rw [mul_comm p n, ← lucasV_mul_index P Q n p, hW]
    refine Int.ModEq.trans ?_ (int_pow_prime_modEq p (lucasV P Q n))
    exact Int.modEq_iff_dvd.2 ⟨-W.eval ![lucasV P Q n, Q^n], by ring⟩
  | succ k ih =>
    let j := p^(k+1)*n
    let i := p^k*n
    have hhigh : p^(k+1+1)*n = j*p := by
      dsimp [j]
      rw [pow_succ p (k+1)]
      ring
    have hlow : p^(k+1)*n = i*p := by
      dsimp [i]
      rw [pow_succ p k]
      ring
    have hQ : Int.ModEq ((p:ℤ)^(k+1)) (Q^j) (Q^i) := by
      dsimp [i,j]
      rw [mul_comm (p^(k+1)) n, mul_comm (p^k) n, pow_mul, pow_mul]
      exact modEq_int_power_iterates p (Q^n) k
    have hPow := modEq_lift_prime_power p (k+1) (by omega) ih
    have hEval := eval_modEq ih hQ W
    have hLift : Int.ModEq ((p:ℤ)^(k+1+1))
        ((p:ℤ)*W.eval ![lucasV P Q j,Q^j]) ((p:ℤ)*W.eval ![lucasV P Q i,Q^i]) := by
      rw [pow_succ']
      exact hEval.mul_left'
    change Int.ModEq ((p : ℤ)^(k+1+1)) (lucasV P Q (p^(k+1+1)*n)) (lucasV P Q (p^(k+1)*n))
    rw [hhigh, hlow, ← lucasV_mul_index P Q j p, ← lucasV_mul_index P Q i p, hW, hW]
    exact hPow.add hLift

end LucasFrobenius
end

namespace LucasFrobenius

private theorem statement_V_eq (P Q : ℤ) (n : ℕ) :
    OMA.S_arxiv_2512_03468.V P Q n = lucasV P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ => simp only [OMA.S_arxiv_2512_03468.V, lucasV, ih₀, ih₁]

end LucasFrobenius

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_03468.main := by
  intro P Q p k n hp _
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [LucasFrobenius.statement_V_eq] using
    LucasFrobenius.lucasV_prime_power_index_congr P Q p k n
