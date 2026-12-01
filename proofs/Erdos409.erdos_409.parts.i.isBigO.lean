import FormalConjectures.ErdosProblems.«409»

noncomputable def OMA.answer : ℕ → ℝ := fun n => √n

open Filter in
theorem OMA.solution : Erdos409.erdos_409.parts.i.isBigO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isBigO := by
  intro h; rw [h]; intro c hc
  have tq (p q : ℕ) (hp : p.Prime) : (p * q).totient + q ≤ p * q := by
    induction q using Nat.strong_induction_on with | _ q ih =>
      rcases q.eq_zero_or_pos with rfl | hq
      · simp
      by_cases hd : p ∣ q
      · obtain ⟨r, rfl⟩ := hd
        rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← mul_add]
        exact Nat.mul_le_mul_left p (ih r (by nlinarith [hp.two_le]))
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
        have := Nat.mul_le_mul_left (p - 1) q.totient_le
        nlinarith [Nat.sub_add_cancel hp.pos]
  refine .of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [OMA.answer, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Real.sqrt_nonneg _)]
  induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hp : n.Prime
    · simp [Nat.eq_zero_of_le_zero ((hc n hn).2 (by simpa using hp))]
    by_cases hn9 : 9 ≤ n
    · let p := n.minFac
      have hpp := Nat.minFac_prime (by omega : n ≠ 1)
      obtain ⟨q, hq⟩ := n.minFac_dvd
      have hpq : p ≤ q := Nat.le_of_mul_le_mul_left
        (by dsimp [p] at *; nlinarith [Nat.minFac_sq_le_self (by omega) hp]) hpp.pos
      have hr : √(n : ℝ) ≤ q := Real.sqrt_le_iff.2 ⟨by positivity,
        mod_cast (by rw [hq, sq]; exact Nat.mul_le_mul_right q hpq : n ≤ q ^ 2)⟩
      have hd : (n.totient : ℝ) + q ≤ n := mod_cast (hq ▸ tq p q hpp)
      have h2 : (3 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (mod_cast hn9)
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have hsd : √((n.totient + 1 : ℕ) : ℝ) ≤ √n - 1 / 3 :=
        Real.sqrt_le_iff.2 (by push_cast; constructor <;> nlinarith)
      have hlt : n.totient + 1 < n := by_contra fun h => by
        have := Real.sqrt_le_sqrt (mod_cast not_lt.1 h : (n : ℝ) ≤ (n.totient + 1 : ℕ)); linarith
      have hi := ih (n.totient + 1) hlt (by omega)
      have hst : (c n : ℝ) ≤ (c (n.totient + 1) : ℝ) + 1 := mod_cast (hc n hn).2 <| by
        change ((fun x => x.totient + 1)^[c (n.totient + 1) + 1] n).Prime
        rw [Function.iterate_succ_apply]; exact (hc _ (by positivity)).1
      linarith
    · have : (c n : ℝ) ≤ 1 := mod_cast (hc n hn).2 (by interval_cases n <;> decide)
      have : (1 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (mod_cast hn)
      linarith
