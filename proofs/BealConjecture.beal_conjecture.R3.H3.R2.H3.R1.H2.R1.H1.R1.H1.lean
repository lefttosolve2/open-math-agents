import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1

-- Step BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H2.R1.H1.R1
-- Credit: @para1lel

/-!
Write y = v², x = 2b − 9y. The Pell equation x² − 45y² = 4 places (y, |x|)
on the Lucas sequences (Uₙ, Vₙ) with parameters P = 7 and Q = 1.
The residue of x mod 12 excludes every even index. At odd indices n > 1,
write n − 1 = 2tu with t a power of two and u odd. Translating by 2t
negates U modulo Vₜ, so that v² ≡ −1 mod Vₜ, whereas Vₜ ≡ 3 mod 4.
This uses only the Pell equation and two of the original congruences.
-/
namespace PellFortyFive

private def U : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 7 * U (n+1) - U n

private theorem recurrence (n : ℕ) : U (n+2) = 7 * U (n+1) - U n := rfl

private def V (n : ℕ) := 2 * U (n+1) - 7 * U n

private theorem companion (n : ℕ) : V (n+2) = 7 * V (n+1) - V n := by
  unfold V
  rw [recurrence (n+1), recurrence n]
  ring

-- Descend the positive branch of z² − 7zy + y² = 1 by (y,z) ↦ (7y−z,y).
private theorem descend (y z : ℤ) (hy : 0 ≤ y) (hz : y < z)
    (hn : z^2 - 7*z*y + y^2 = 1) : ∃ n : ℕ, y = U n ∧ z = U (n+1) := by
  by_cases h : y = 0
  · refine ⟨0,h,?_⟩
    change z = 1
    nlinarith
  have h₁ : 0 ≤ 7*y-z := by
    by_contra! hneg
    have hy' : 1 ≤ y := by omega
    nlinarith [mul_pos (by omega : 0 < z) (by omega : 0 < z - 7*y)]
  have h₂ : 7*y-z < y := by
    by_contra! hbad
    nlinarith [mul_nonneg (by omega : 0 ≤ z-y) (by omega : 0 ≤ 6*y-z)]
  obtain ⟨n,hu,hv⟩ := descend (7*y-z) y h₁ h₂ (by nlinarith)
  refine ⟨n+1,hv,?_⟩
  rw [recurrence n]
  omega
termination_by y.toNat
decreasing_by exact (Int.toNat_lt_toNat (by omega)).mpr h₂

private theorem parametrize (b y : ℤ) (hy : 0 < y) (he : (2*b - 9*y)^2 - 45*y^2 = 4) :
    ∃ n : ℕ, y = U n ∧ |2*b - 9*y| = V n := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, |2*b - 9*y| = 2*z - 7*y := by
    rcases le_total 0 (2*b - 9*y) with h | h
    · rw [abs_of_nonneg h]; exact ⟨b-y,by ring⟩
    · rw [abs_of_nonpos h]; exact ⟨8*y-b,by ring⟩
  have hpos := abs_nonneg (2*b - 9*y)
  have hs := sq_abs (2*b - 9*y)
  rw [hz] at hpos hs
  obtain ⟨n,h₁,h₂⟩ := descend y z hy.le (by omega) (by nlinarith)
  exact ⟨n,h₁, by rw [hz,h₁,h₂,V]⟩

private theorem shift (F : ℕ → ℤ) (hr : ∀ i, F (i+2) = 7*F (i+1) - F i)
    (t m : ℕ) : F (m+2*t) + F m = V t * F (m+t) := by
  induction t using Nat.twoStepInduction generalizing m with
  | zero => rw [show V 0 = 2 by decide]; simp; ring
  | one => rw [show V 1 = 7 by decide]; norm_num; rw [hr]; ring
  | more t h₀ h₁ =>
    have ha := h₁ (m+1)
    have hb := h₀ (m+2)
    rw [show m+1+2*(t+1) = m+2*t+2+1 by omega,
        show m+1+(t+1) = m+(t+2) by omega] at ha
    rw [show m+2+2*t = m+2*t+2 by omega, show m+2+t = m+(t+2) by omega] at hb
    rw [show m+2*(t+2) = m+2*t+2+2 by omega, hr (m+2*t+2), companion]
    linear_combination 7*ha - hb + hr m

private theorem double (n : ℕ) : V (2*n) = V n ^ 2 - 2 := by
  have h := shift V companion n 0
  rw [zero_add, zero_add, show V 0 = 2 by decide] at h
  rw [pow_two]; omega

private theorem modulus (k : ℕ) : 3 ≤ V (2^k) ∧ V (2^k) % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ', double]
    constructor
    · nlinarith [ih.1]
    · rw [pow_two, Int.sub_emod, Int.mul_emod, ih.2]; decide

private theorem translate (t u : ℕ) : U (1 + 2*t*u) ≡ (-1)^u [ZMOD V t] := by
  induction u with
  | zero => simp [U, Int.ModEq]
  | succ u ih =>
    rw [show 1 + 2*t*(u+1) = 1 + 2*t*u + 2*t by ring, pow_succ, mul_neg_one]
    apply Int.ModEq.trans _ ih.neg
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-U (1 + 2*t*u+t), ?_⟩
    linear_combination -shift U recurrence t (1 + 2*t*u)

-- Jacobi obstruction adapted from OMA.A221471.neg_sq_not_sq (@PythonProgrammer77 via @deetilya).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a221471.R1.H2.lean#L89-L98 (via LTS Wiki)
private theorem odd_square {n : ℕ} {v : ℤ} (hn : Odd n) (hv : v^2 = U n) : n = 1 := by
  obtain ⟨j,rfl⟩ := hn
  by_cases hj : j = 0
  · omega
  obtain ⟨k,u,hu,hj⟩ := Nat.exists_eq_two_pow_mul_odd hj
  have h := translate (2^k) u
  rw [hu.neg_one_pow, show 1 + 2*2^k*u = 2*j+1 by rw [hj]; ring, ← hv] at h
  let M := (V (2^k)).toNat
  have he : (M : ℤ) = V (2^k) := Int.toNat_of_nonneg (by have := (modulus k).1; omega)
  have hm : M % 4 = 3 := by have := (modulus k).2; omega
  have ho : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)
  rw [← he] at h
  have heq : jacobiSym (v^2) M = jacobiSym (-1) M := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hm] at heq
  nlinarith [sq_nonneg (jacobiSym v M)]

private theorem even_residue (n : ℕ) : V (2*n) % 12 = 2 ∨ V (2*n) % 12 = 11 := by
  have aux (n : ℕ) : V n % 3 = 2 ∧ V (n+1) % 3 = 1 ∨ V n % 3 = 1 ∧ V (n+1) % 3 = 2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [companion]; omega
  have h := aux n
  rw [double, pow_two, Int.sub_emod, Int.mul_emod]
  have r : V n % 12 < 12 := Int.emod_lt_of_pos _ (by decide)
  have s : 0 ≤ V n % 12 := Int.emod_nonneg _ (by decide)
  have hne : V n % 12 ≠ 0 ∧ V n % 12 ≠ 3 ∧ V n % 12 ≠ 6 ∧ V n % 12 ≠ 9 := by omega
  interval_cases V n % 12 <;> first | decide | omega

private theorem witness (b v : ℤ) (hb : b % 72 = 1) (ho : v%2 = 1)
    (he : (2*b - 9*v^2)^2 - 5*(3*v^2)^2 = 4) : b ≤ 8 := by
  have hv : 0 < v^2 := sq_pos_of_ne_zero (by omega)
  obtain ⟨n,hn,ht⟩ := parametrize b (v^2) hv (by nlinarith)
  have odd : Odd n := by
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨j,rfl⟩ := heven
      have hmod := even_residue j
      rw [two_mul, ← ht] at hmod
      have h4 : v^2 % 4 = 1 := by
        rw [pow_two, Int.mul_emod]
        rcases (show v%4 = 1 ∨ v%4 = 3 by omega) with h|h <;> rw [h] <;> decide
      rcases le_total 0 (2*b-9*v^2) with h|h
      · rw [abs_of_nonneg h] at hmod; omega
      · rw [abs_of_nonpos h] at hmod; omega
    · exact hodd
  rw [odd_square odd hn, show V 1 = 7 by decide] at ht
  rw [odd_square odd hn, show U 1 = 1 by decide] at hn
  rw [hn] at ht
  have := le_abs_self (2*b-9*1)
  omega

end PellFortyFive

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro a b t u v _ _ _ _ hb hmod _ _ _ _ _ _ _ _ _ _ ho he
  have := PellFortyFive.witness b v (by omega) ho he
  omega

