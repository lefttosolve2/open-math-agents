import OMAReductions.R_mo_330240_R1

/-!
A coefficient test for fourth powers in the span of Monsky's Example 2.
The coefficient formula was recorded by @davidNbreslauer (desk note #824289)
and formalized by @rongou (Left to Solve PR #204506). The triangular lowest
coefficient was also recorded in note #824661. The finite-residue-class
leading-degree tests of PRs #204506 and #224422 concern the opposite end
of each polynomial. Here a linear functional separating a fourth power
must meet every forward doubling interval along each of its nonzero
affine base-four sections.

Source: https://mathoverflow.net/questions/330240
Statement credit: Sudharsan Rajendiran. Parent reduction credit is retained in its import.
-/

namespace OMA.R_mo_330240_R1_H1_R1
open Polynomial OMA.S_mo_330240

private lemma even_step (j : ℕ) :
    A (2*(j+2)+2) =
      X^4 * A (2*j+2) + X^2 * A (2*j+3) + X * A (2*(j+1)+2) := by
  rw [show 2*(j+2)+2 = (2*j+2)+4 by omega, A]
  congr 2

private lemma odd_step (j : ℕ) :
    A (2*(j+2)+3) =
      X^4 * A (2*j+3) + X^2 * A (2*(j+1)+2) + X * A (2*(j+1)+3) := by
  rw [show 2*(j+2)+3 = (2*j+3)+4 by omega, A]
  congr 2

theorem triangular (j : ℕ) : ∃ u v : (ZMod 2)[X],
    A (2*j+2) = X^j * (1+X*u) ∧ A (2*j+3) = X^(j+1)*v := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact ⟨0,1,by simp [A], by simp [A]⟩
    | 1 => exact ⟨0,0,by norm_num [A],by norm_num [A]; ring_nf; rw [show (2 : (ZMod 2)[X]) = 0 from CharP.cast_eq_zero _ 2, mul_zero]⟩
    | j+2 =>
      obtain ⟨u,v,he,ho⟩ := ih j (by omega)
      obtain ⟨u',v',he',ho'⟩ := ih (j+1) (by omega)
      refine ⟨X*(1+X*u)+v+u', X^2*v+(1+X*u')+v', ?_, ?_⟩
      · rw [even_step,he,ho,he']
        simp only [pow_succ]; ring
      · rw [odd_step,ho,he',ho']
        simp only [pow_succ]; ring

theorem degree_bound (n : ℕ) : (A (n+2)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      norm_num [A] <;> exact (natDegree_add_le _ _).trans (by simp)
    | n+4 =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      rw [show n+4+2 = (n+2)+4 by omega,A]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · exact (natDegree_mul_le.trans (by simp; omega))
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]; convert (show 2+(A ((n+1)+2)).natDegree ≤ n+4 by omega) using 1
      · apply natDegree_mul_le.trans
        rw [natDegree_X]; convert (show 1+(A ((n+2)+2)).natDegree ≤ n+4 by omega) using 1

lemma coeff_pairing (L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2) (p : (ZMod 2)[X]) :
    L p = p.sum fun i a => a * L (X^i) := by
  conv_lhs => rw [← sum_C_mul_X_pow_eq p]
  simp only [Polynomial.sum, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma choose_two (m k : ℕ) :
    ((m+2).choose (k+2) : ZMod 2) = (m.choose k : ZMod 2) + m.choose (k+2) := by
  simp only [Nat.choose_succ_succ, Nat.cast_add]
  linear_combination (m.choose (k+1) : ZMod 2) * (by decide : (2 : ZMod 2) = 0)

private lemma choose_four (m k : ℕ) :
    ((m+4).choose (k+4) : ZMod 2) = (m.choose (k+4) : ZMod 2) + m.choose k := by
  rw [choose_two (m+2) (k+2), choose_two m k,choose_two m (k+2)]
  linear_combination (m.choose (k+2) : ZMod 2) * (by decide : (2 : ZMod 2) = 0)

private lemma below_diagonal {k j : ℕ} (lt : k < j) :
    (A (k+j+2)).coeff k = 0 := by
  let m := (k+j)/2
  obtain ⟨u,v,he,ho⟩ := triangular m
  by_cases h : (k+j)%2=0
  · rw [show k+j+2=2*m+2 by dsimp [m]; omega,he,coeff_X_pow_mul']
    simp [show ¬m≤k by dsimp [m]; omega]
  · rw [show k+j+2=2*m+3 by dsimp [m]; omega,ho,coeff_X_pow_mul']
    simp [show ¬m+1≤k by dsimp [m]; omega]

/-- The coefficient triangle of Monsky's second example is a slice of Pascal's
triangle modulo two. Every coefficient at an index above the diagonal is zero. -/
theorem binomial_coefficient (k j : ℕ) :
    (A (k+j+2)).coeff k = ((k+2*j+2).choose (3*j+2) : ZMod 2) := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases lt : k < j
    · rw [below_diagonal lt, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    by_cases small : k < 4
    · have hj : j ≤ 3 := by omega
      interval_cases k <;> interval_cases j <;> norm_num [A,coeff_X_pow_mul',coeff_X_mul,coeff_mul_X,coeff_X,coeff_X_pow] <;> decide
    obtain ⟨r,rfl⟩ : ∃ r, k = r+4 := ⟨k-4,by omega⟩
    cases j with
    | zero =>
      rw [show r+4+0+2=(r+2)+4 by omega,A]
      simp only [coeff_add,coeff_X_pow_mul',coeff_X_mul]
      have e1 : (A (r+2+1)).coeff (r+4-2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [show r+2+1=(r+1)+2 by omega]; have := degree_bound (r+1); omega)
      have e2 : (A (r+2+2)).coeff (r+4-1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by have := degree_bound (r+2); omega)
      simp only [show 4≤r+4 by omega,show 2≤r+4 by omega,
        e1,show (A (r+2+2)).coeff (r+3) = 0 from e2,if_pos,Nat.add_sub_cancel_right,add_zero]
      have ih0 := ih r (by omega) 0
      simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at ih0 ⊢
      rw [ih0]
      have p (m : ℕ) : ((m+4).choose 2 : ZMod 2) = m.choose 2 := by
        rw [choose_two (m+2) 0, choose_two m 0]
        simp only [Nat.choose_zero_right, Nat.cast_one]
        linear_combination (by decide : (2 : ZMod 2)=0)
      simpa only [show r+4+2=(r+2)+4 by omega] using (p (r+2)).symm
    | succ j =>
      rw [show r+4+(j+1)+2=(r+(j+1)+2)+4 by omega,A]
      simp only [coeff_add,coeff_X_pow_mul',coeff_X_mul]
      simp only [show 4≤r+4 by omega,show 2≤r+4 by omega,if_pos,
        Nat.add_sub_cancel_right,show r+4-2=r+2 by omega]
      have a := ih r (by omega) (j+1)
      have b := ih (r+2) (by omega) j
      have c := ih (r+3) (by omega) j
      rw [show r+(j+1)+2+1=(r+2)+j+2 by omega,show r+(j+1)+2+2=(r+3)+j+2 by omega,a,b,c]
      let m := r+2*j+4
      let e := 3*j+1
      rw [show r+4+2*(j+1)+2=m+4 by dsimp [m]; omega,
        show 3*(j+1)+2=e+4 by dsimp [e]; omega,choose_four]
      rw [show r+2*(j+1)+2=m by dsimp [m]; omega,show r+2+2*j+2=m by dsimp [m]; omega,
        show r+3+2*j+2=m+1 by dsimp [m]; omega,show 3*j+2=e+1 by rfl,
        Nat.choose_succ_succ m e,Nat.cast_add]
      linear_combination (m.choose (e+1) : ZMod 2) * (by decide : (2 : ZMod 2)=0)

/-- An annihilating linear functional has no forward doubling gap on
any iterated affine base-four section. -/
def H1 : Prop :=
  ∀ L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2, (∀ n, L (A n)=0) → ∀ s j : ℕ,
    L (X^((fun k : ℕ => 4*k+5)^[s] j)) ≠ 0 →
    ∃ k, j < k ∧ k ≤ 2*j ∧ L (X^((fun k : ℕ => 4*k+5)^[s] k)) ≠ 0

/-- Detect a sequence meeting the support restrictions and nonzero on
a fourth power by an explicit row of Pascal's triangle modulo two. -/
def H2 : Prop :=
  ∀ b : ℕ → ZMod 2, (∃ j : ℕ, b (4*j) ≠ 0) →
    (∀ s j : ℕ, b ((fun k : ℕ => 4*k+5)^[s] j) ≠ 0 →
      ∃ k, j < k ∧ k ≤ 2*j ∧ b ((fun k : ℕ => 4*k+5)^[s] k) ≠ 0) →
    ∃ n, (∑ k ∈ Finset.range (n+1),
      ((k+2*(n-k)+2).choose (3*(n-k)+2) : ZMod 2) * b k) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_330240_R1.H1 := by
  classical
  intro gap test j
  by_contra bad
  let W := Submodule.span (ZMod 2) (Set.range A)
  obtain ⟨L,nonzero,hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show (X : (ZMod 2)[X])^(4*j) ∉ W from bad) inferInstance
  have vanish (n : ℕ) : L (A n) = 0 := by
    have mem : L (A n) ∈ W.map L := ⟨A n,Submodule.subset_span (Set.mem_range_self _),rfl⟩
    rwa [hL,Submodule.mem_bot] at mem
  obtain ⟨n,detected⟩ := test (fun k => L (X^k)) ⟨j,nonzero⟩ (gap L vanish)
  apply detected
  have v := vanish (n+2)
  rw [coeff_pairing L, (A (n+2)).sum_over_range'
    (f := fun k (a : ZMod 2) => a * L (X^k)) (fun _ => zero_mul _) (n+1)
    (Nat.lt_succ_of_le (degree_bound n))] at v
  convert v using 2
  rename_i k hk
  have kn : k ≤ n := by simpa using hk
  have e := binomial_coefficient k (n-k)
  rw [Nat.add_sub_of_le kn] at e
  rw [e]

end OMA.R_mo_330240_R1_H1_R1
