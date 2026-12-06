import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1
import Mathlib

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1.H1 := by
  rintro x ⟨q, rfl⟩ ⟨m, hm⟩
  have hmpos : 0 < m := by
    have hpos : 0 < (2 : ℝ) ^ (q : ℝ) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q : ℝ)
    rw [hm] at hpos
    exact_mod_cast hpos
  have hq : (0 : ℝ) ≤ q := by
    by_contra h
    have hlt : (2 : ℝ) ^ (q : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (lt_of_not_ge h)
    rw [hm] at hlt
    norm_cast at hlt
    omega
  have hnum : 0 ≤ q.num := by
    rw [Rat.num_nonneg]
    exact_mod_cast hq
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrep : (q : ℝ) * (q.den : ℝ) = (q.num.natAbs : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd]
    have hi : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum
    have hr : (q.num : ℝ) = ((q.num.natAbs : ℤ) : ℝ) :=
      congrArg (fun z : ℤ => (z : ℝ)) hi.symm
    simpa only [Int.cast_natCast] using hr
  have hp : m ^ q.den = 2 ^ q.num.natAbs := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_pow, Nat.cast_pow]
    rw [← hm]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (q : ℝ)) q.den]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (q : ℝ) (q.den : ℝ)]
    rw [hrep]
    exact Real.rpow_natCast (2 : ℝ) q.num.natAbs
  have hv : q.den * m.factorization 2 = q.num.natAbs := by
    have hcong := congrArg (fun z : ℕ => z.factorization 2) hp
    rw [Nat.factorization_pow_self Nat.prime_two] at hcong
    simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul] using hcong
  refine ⟨m.factorization 2, ?_⟩
  apply mul_right_cancel₀ hd
  rw [hrep]
  exact_mod_cast (hv.symm.trans (mul_comm q.den (m.factorization 2)))
