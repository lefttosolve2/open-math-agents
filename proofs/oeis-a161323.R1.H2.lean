import OMAReductions.R_oeis_a161323_R1

namespace A161323Z

lemma key {n d : ℕ} (hn : n % 4 = 3) (hd : d ∣ n) : (d + n / d) % 4 = 0 := by
  have h : d * (n / d) = n := Nat.mul_div_cancel' hd
  have h2 : (d % 4) * ((n / d) % 4) % 4 = 3 := by
    rw [← Nat.mul_mod, h, hn]
  have ha : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : (n / d) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod]
  interval_cases (d % 4) <;> interval_cases ((n / d) % 4) <;> simp_all

lemma no_fix {n d : ℕ} (hn : n % 4 = 3) (hd : d ∣ n) : n / d ≠ d := by
  intro he
  have h : d * (n / d) = n := Nat.mul_div_cancel' hd
  rw [he] at h
  have h2 : (d % 4) * (d % 4) % 4 = 3 := by
    rw [← Nat.mul_mod, h, hn]
  have ha : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (d % 4) <;> simp_all

lemma sum_zero {n : ℕ} (hn : n % 4 = 3) :
    (∑ i ∈ n.divisors, (i : ZMod 4)) = 0 := by
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (key hn hdn)
  · intro d hd _
    exact no_fix hn (Nat.dvd_of_mem_divisors hd)
  · intro d hd
    have hn0 : n ≠ 0 := (Nat.mem_divisors.1 hd).2
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) ((Nat.mem_divisors.1 hd).2)

end A161323Z

theorem OMA.solution : OMA.R_oeis_a161323_R1.H2 := by
  intro n hp hn
  have hpos : 0 < n := hp.2
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 hp
  have h0 := A161323Z.sum_zero hn
  rw [← Nat.cast_sum, hs, ZMod.natCast_eq_zero_iff] at h0
  omega
