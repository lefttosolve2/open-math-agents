import OMAStatements.S_mo_196087

namespace OMA.S_mo_196087.Aux

lemma summ (y : ℝ) (hy : |y| < 1) : Summable (fun i : ℕ => y ^ (2 ^ i)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) hy) ?_
  intro i
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg y) hy.le Nat.lt_two_pow_self.le

lemma inj : ∀ (k m k' m' : ℕ), (2 * m + 1) * 2 ^ k = (2 * m' + 1) * 2 ^ k' →
    m = m' ∧ k = k' := by
  intro k
  induction k with
  | zero =>
    intro m k' m' h
    cases k' with
    | zero =>
      simp only [pow_zero, mul_one] at h
      omega
    | succ j =>
      rw [pow_succ, ← mul_assoc] at h
      simp only [pow_zero, mul_one] at h
      generalize (2 * m' + 1) * 2 ^ j = t at h
      omega
  | succ i ih =>
    intro m k' m' h
    cases k' with
    | zero =>
      rw [pow_succ, ← mul_assoc] at h
      simp only [pow_zero, mul_one] at h
      generalize (2 * m + 1) * 2 ^ i = t at h
      omega
    | succ j =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h
      have h2 : (2 * m + 1) * 2 ^ i = (2 * m' + 1) * 2 ^ j :=
        Nat.eq_of_mul_eq_mul_right (by norm_num) h
      obtain ⟨h3, h4⟩ := ih m j m' h2
      exact ⟨h3, by omega⟩

lemma bij : Function.Bijective (fun p : ℕ × ℕ => (2 * p.1 + 1) * 2 ^ p.2 - 1) := by
  constructor
  · rintro ⟨m, k⟩ ⟨m', k'⟩ h
    simp only at h
    have h1 : 0 < (2 * m + 1) * 2 ^ k := by positivity
    have h2 : 0 < (2 * m' + 1) * 2 ^ k' := by positivity
    have h3 : (2 * m + 1) * 2 ^ k = (2 * m' + 1) * 2 ^ k' := by
      generalize (2 * m + 1) * 2 ^ k = A at h h1
      generalize (2 * m' + 1) * 2 ^ k' = B at h h2
      omega
    obtain ⟨a, b⟩ := inj k m k' m' h3
    subst a
    subst b
    rfl
  · intro n
    obtain ⟨k, r, hr, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨s, rfl⟩ := hr
    refine ⟨(s, k), ?_⟩
    show (2 * s + 1) * 2 ^ k - 1 = n
    rw [mul_comm, ← hn]
    omega

end OMA.S_mo_196087.Aux

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hF := OMA.S_mo_196087.Aux.summ x hx
  refine ⟨hF, ?_, ?_⟩
  · have hsq : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
      rw [← pow_mul, pow_succ, mul_comm]
    rw [hF.tsum_eq_zero_add]
    simp only [hsq, pow_zero, pow_one]
    ring
  · let e : ℕ × ℕ ≃ ℕ := Equiv.ofBijective _ OMA.S_mo_196087.Aux.bij
    have hh : Summable (fun n : ℕ => x ^ n * x) :=
      (summable_geometric_of_abs_lt_one hx).mul_right x
    have key : ∀ p : ℕ × ℕ, x ^ (e p) * x = (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2) := by
      intro p
      rw [← pow_succ, ← pow_mul]
      congr 1
      show (2 * p.1 + 1) * 2 ^ p.2 - 1 + 1 = (2 * p.1 + 1) * 2 ^ p.2
      have : 0 < (2 * p.1 + 1) * 2 ^ p.2 := by positivity
      omega
    have h2 : (fun p : ℕ × ℕ => (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2)) =
        (fun n : ℕ => x ^ n * x) ∘ e := by
      funext p
      exact (key p).symm
    have hf : Summable (fun p : ℕ × ℕ => (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2)) := by
      rw [h2]
      exact e.summable_iff.mpr hh
    refine ⟨hf.prod, ?_⟩
    have hp := hf.tsum_prod
    dsimp only at hp
    rw [← hp]
    calc ∑' p : ℕ × ℕ, (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2)
        = ∑' p : ℕ × ℕ, x ^ (e p) * x := tsum_congr (fun p => (key p).symm)
      _ = ∑' n : ℕ, x ^ n * x := e.tsum_eq (fun n => x ^ n * x)
      _ = x / (1 - x) := by
        rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hx]
        ring
