import OMAStatements.S_mo_13805
import Mathlib

theorem OMA.inner13805 {R : Type} [CommRing R] (g d : ℕ) (hg : 0 < g) (hd : d ∣ g) (G : ℕ → R) :
    ∑ e ∈ (g / d).divisors, G (d * e) = ∑ k ∈ g.divisors.filter (fun k => d ∣ k), G k := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hg
  obtain ⟨c, rfl⟩ := hd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · simp [h] at hg
    · exact h
  rw [Nat.mul_div_cancel_left c hd0]
  refine Finset.sum_nbij' (fun e => d * e) (fun k => k / d) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have hec : e ∣ c := Nat.dvd_of_mem_divisors he
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left d hec, by positivity⟩, Dvd.intro e rfl⟩
  · intro k hk
    rw [Finset.mem_filter, Nat.mem_divisors] at hk
    obtain ⟨⟨hkg, -⟩, ⟨e, rfl⟩⟩ := hk
    rw [Nat.mul_div_cancel_left e hd0, Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hd0 hkg, hc0.ne'⟩
  · intro e _
    exact Nat.mul_div_cancel_left e hd0
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro e _
    rfl

theorem OMA.mu13805 {R : Type} [CommRing R] (k : ℕ) :
    ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) = if k = 1 then 1 else 0 := by
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd m n := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left n hm
  rw [← hg]
  have hstep : ∀ d ∈ g.divisors, T (m / d) * T (n / d)
      = ∑ e ∈ (g / d).divisors, T (m * n / (d * e) ^ 2) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := hdg.trans (hg ▸ Nat.gcd_dvd_left m n)
    have hdn : d ∣ n := hdg.trans (hg ▸ Nat.gcd_dvd_right m n)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdg hg0
    have hgcd : Nat.gcd (m / d) (n / d) = g / d := by
      rw [hg]
      exact Nat.gcd_div hdm hdn
    rw [hT (m / d) (n / d) (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0)
      (Nat.div_pos (Nat.le_of_dvd hn hdn) hd0), hgcd]
    refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨m', hm'⟩ := hdm
    obtain ⟨n', hn'⟩ := hdn
    rw [hm', hn', Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0,
      show d * m' * (d * n') = d ^ 2 * (m' * n') by ring,
      show (d * e) ^ 2 = d ^ 2 * e ^ 2 by ring, Nat.mul_div_mul_left _ _ (by positivity)]
  calc T (m * n)
      = ∑ k ∈ g.divisors, (if k = 1 then (1 : R) else 0) * T (m * n / k ^ 2) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk
          rw [if_neg hk, zero_mul]
        · intro h
          exact absurd (Nat.one_mem_divisors.2 hg0.ne') h
    _ = ∑ k ∈ g.divisors, ∑ d ∈ k.divisors,
          ((ArithmeticFunction.moebius d : ℤ) : R) * T (m * n / k ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← OMA.mu13805 k, Finset.sum_mul]
    _ = ∑ k ∈ g.divisors, ∑ d ∈ g.divisors,
          (if d ∣ k then ((ArithmeticFunction.moebius d : ℤ) : R) * T (m * n / k ^ 2) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_filter,
          Nat.divisors_filter_dvd_of_dvd hg0.ne' (Nat.dvd_of_mem_divisors hk)]
    _ = ∑ d ∈ g.divisors, ∑ k ∈ g.divisors,
          (if d ∣ k then ((ArithmeticFunction.moebius d : ℤ) : R) * T (m * n / k ^ 2) else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : R)
          * ∑ e ∈ (g / d).divisors, T (m * n / (d * e) ^ 2) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, ← OMA.inner13805 g d hg0 (Nat.dvd_of_mem_divisors hd)
          (fun k => ((ArithmeticFunction.moebius d : ℤ) : R) * T (m * n / k ^ 2)), Finset.mul_sum]
    _ = ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : R) * (T (m / d) * T (n / d)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hstep d hd]
