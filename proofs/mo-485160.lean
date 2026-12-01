import OMAStatements.S_mo_485160

open OMA.S_mo_485160

namespace OMA.X_mo_485160

private lemma dfact_even (k : ℕ) : dfact (2*k) = 2^k * k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, dfact, ih, pow_succ, Nat.factorial_succ]
    ring

private noncomputable def term : ℕ → ℝ :=
  hypTerm 1 2 2 (4/3) (5/3) (1/27)

private noncomputable def ratio (k : ℕ) : ℝ :=
  ((k:ℝ)+2)^2 / (3*(3*k+5)*(3*k+4))

private lemma term_succ (k : ℕ) : term (k+1) = term k * ratio k := by
  have h : (0:ℝ) ≤ k := Nat.cast_nonneg _
  unfold term ratio
  rw [hypTerm]
  congr 1
  field_simp
  ring

private noncomputable def u (k : ℕ) : ℝ :=
  4 * ((k+1).factorial:ℝ)^3 / ((3*(k+1)).factorial:ℝ)

private lemma u_eq (k : ℕ) : summand (k+1) = u k := by
  rw [summand, show 2*(k+1)-2 = 2*k by omega, dfact_even, u]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.factorial_succ k, Nat.cast_add, Nat.cast_one]
  have hpow : (4:ℝ)^(k+1) = 4*((2:ℝ)^k)^2 := by
    rw [pow_succ, show (4:ℝ) = 2*2 by norm_num, mul_pow]
    ring
  rw [hpow]
  simp only [Nat.cast_ofNat]
  have hfac : (0:ℝ) < (Nat.factorial (3*(k+1)) : ℝ) := by positivity
  field_simp
  <;> ring

private lemma u_succ (k : ℕ) : u (k+1) = u k * ratio k := by
  unfold u ratio
  have hidx : 3*(k+1+1) = (3*(k+1))+1+1+1 := by omega
  rw [hidx, Nat.factorial_succ (3*(k+1)+1+1), Nat.factorial_succ (3*(k+1)+1),
    Nat.factorial_succ (3*(k+1)), Nat.factorial_succ (k+1)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hfac : (0:ℝ) < (Nat.factorial (3*(k+1)) : ℝ) := by positivity
  field_simp
  <;> ring

end OMA.X_mo_485160

open OMA.X_mo_485160

theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have he (k : ℕ) : u k = (2/3) * term k := by
    induction k with
    | zero => norm_num [u,term,hypTerm,Nat.factorial]
    | succ k ih => rw [u_succ, term_succ, ih]; ring
  have hratio (k : ℕ) : 0 ≤ ratio k ∧ ratio k ≤ 1/3 := by
    have hn : (0:ℝ) ≤ k := Nat.cast_nonneg _
    unfold ratio
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [sq_nonneg (k:ℝ)]
  have hgeo (k : ℕ) : 0 ≤ term k ∧ term k ≤ (1/3)^k := by
    induction k with
    | zero => norm_num [term,hypTerm]
    | succ k ih =>
      rw [term_succ, pow_succ]
      exact ⟨mul_nonneg ih.1 (hratio k).1,
        mul_le_mul ih.2 (hratio k).2 (hratio k).1 (by positivity)⟩
  have hs : Summable term := Summable.of_nonneg_of_le (fun k => (hgeo k).1)
    (fun k => (hgeo k).2) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  simpa only [u_eq, he, hyp3F2, term] using hs.hasSum.mul_left (2/3)
