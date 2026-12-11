import OMAStatements.S_oeis_a363569
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a363569

open OMA.S_oeis_a363569 PowerSeries

private lemma coeff_pos (c : ℂ) (n N : ℕ) (hn : 0 < n) (hN : 0 < N) :
    coeff N (posTerm c n) = if n ∣ N then
      c ^ (2 * n - (N / n - 1)) * ((2 * n).choose (N / n - 1) : ℂ) else 0 := by
  have hexp : posTerm c n = (X * (X + C c) ^ (2 * n)).expand n hn.ne' := by
    simp [posTerm, map_mul, map_pow, map_add, expand_X, expand_C, add_comm]
  rw [hexp, coeff_expand]
  split_ifs with hd
  · have hpos := Nat.div_pos (Nat.le_of_dvd hN hd) hn
    rcases hq : N / n with _ | q
    · omega
    · rw [Nat.add_sub_cancel, coeff_succ_X_mul, add_pow, map_sum]
      have hterm : ∀ k ∈ Finset.range (2 * n + 1),
          coeff q (X ^ k * C c ^ (2 * n - k) * (((2 * n).choose k : ℕ) : PowerSeries ℂ)) =
          if q = k then c ^ (2 * n - k) * ((2 * n).choose k : ℂ) else 0 := fun k _ => by
        rw [show X ^ k * C c ^ (2 * n - k) * (((2 * n).choose k : ℕ) : PowerSeries ℂ) =
          C (c ^ (2 * n - k) * ((2 * n).choose k : ℂ)) * X ^ k by simp [map_mul, map_pow]; ring,
          coeff_C_mul, coeff_X_pow]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      split_ifs with hlt
      · rfl
      · rw [Finset.mem_range] at hlt; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

private lemma coeff_neg (c : ℂ) (j N : ℕ) (hj : 0 < j) :
    coeff N (negTerm c j) = if j ∣ N then
      (-c) ^ (N / j - (2 * j - 1)) * ((N / j).choose (2 * j - 1) : ℂ) else 0 := by
  have hbase : ∀ d s : ℕ, coeff s ((mk ((-c) ^ ·)) ^ (d + 1)) = (-c) ^ s * ((s + d).choose s : ℂ) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      intro s
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i l => coeff i ((mk ((-c) ^ ·)) ^ (d + 1)) * coeff l (mk ((-c) ^ ·)))]
      have ht : ∀ i ∈ Finset.range (s + 1), coeff i ((mk ((-c) ^ ·)) ^ (d + 1)) *
          coeff (s - i) (mk ((-c) ^ ·)) = (-c) ^ s * ((i + d).choose i : ℂ) := fun i hi => by
        rw [ih, coeff_mk, mul_right_comm, ← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Nat.cast_sum]
      congr 2; clear ih ht
      induction s with
      | zero => simp
      | succ s hs =>
        rw [Finset.sum_range_succ, hs, show s + 1 + (d + 1) = s + d + 2 by omega,
          show s + (d + 1) = s + d + 1 by omega, show s + 1 + d = s + d + 1 by omega]
        exact (Nat.choose_succ_succ (s + d + 1) s).symm
  have hexp : negTerm c j = (X ^ (2 * j - 1) * (mk ((-c) ^ ·)) ^ (2 * j)).expand j hj.ne' := by
    have hi : invGeom c j = (mk ((-c) ^ ·)).expand j hj.ne' := by ext; simp [invGeom, coeff_expand]
    simp only [negTerm, hi, map_mul, map_pow, expand_X, ← pow_mul]
    rw [show 2 * j ^ 2 - j = j * (2 * j - 1) by rw [show 2 * j ^ 2 = j * (2 * j) by ring, Nat.mul_sub_left_distrib, mul_one]]
  rw [hexp, coeff_expand]
  split_ifs with hd
  · rw [coeff_X_pow_mul']
    split_ifs with hle
    · conv_lhs => arg 2; rw [show 2 * j = (2 * j - 1) + 1 by omega]
      rw [hbase, Nat.sub_add_cancel hle, Nat.choose_symm hle]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

private lemma sum_Icc_pow2 (m : ℕ) (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ¬ n ∣ 2 ^ m → f n = 0) :
    ∑ n ∈ Finset.Icc 1 (2 ^ m), f n = ∑ a ∈ Finset.range (m + 1), f (2 ^ a) := by
  rw [← Finset.sum_image (f := f) (g := (2 ^ ·)) fun _ _ _ _ h => Nat.pow_right_injective le_rfl h]
  symm; refine Finset.sum_subset (fun _ h => ?_) fun n hn h => hf n (Finset.mem_Icc.mp hn).1 fun hd => ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp ha; omega)⟩
  · obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact h (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩)

theorem main_proof : type_of% @OMA.S_oeis_a363569.main := by
  refine ⟨fun m hm => ?_, fun p hp hp3 => ?_⟩
  · have h2m : 0 < 2 ^ m := by positivity
    rw [A, coeff_mk, if_neg h2m.ne', zero_add,
      sum_Icc_pow2 m _ fun n hn h => by simp [coeff_pos _ _ _ hn h2m, coeff_neg _ _ _ hn, h],
      Finset.sum_range_succ, Finset.sum_add_distrib,
      ← Finset.sum_range_reflect (fun u => coeff (2 ^ m) (negTerm Complex.I (2 ^ u))) m, ← Finset.sum_add_distrib]
    have hcan : ∑ a ∈ Finset.range m, (coeff (2 ^ m) (posTerm Complex.I (2 ^ a)) +
        coeff (2 ^ m) (negTerm Complex.I (2 ^ (m - 1 - a)))) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have ham := Finset.mem_range.mp ha; set u := m - 1 - a
      have hdiv : ∀ k ≤ m, 2 ^ m / 2 ^ k = 2 ^ (m - k) := fun k hk => by
        rw [← Nat.pow_sub_mul_pow 2 hk, Nat.mul_div_cancel _ (by positivity)]
      rw [coeff_pos _ _ _ (by positivity) h2m, coeff_neg _ _ _ (by positivity),
        if_pos (Nat.pow_dvd_pow 2 (by omega)), if_pos (Nat.pow_dvd_pow 2 (by omega)),
        hdiv a (by omega), hdiv u (by omega),
        show 2 * 2 ^ a = 2 ^ (m - u) by rw [← pow_succ', show a + 1 = m - u by omega],
        show 2 * 2 ^ u = 2 ^ (m - a) by rw [← pow_succ', show u + 1 = m - a by omega]]
      by_cases hle : 2 ^ (m - a) - 1 ≤ 2 ^ (m - u)
      · have hodd : Odd (2 ^ (m - u) - (2 ^ (m - a) - 1)) := by
          obtain ⟨q1, hq1⟩ := dvd_pow_self 2 (show m - u ≠ 0 by omega)
          obtain ⟨q2, hq2⟩ := dvd_pow_self 2 (show m - a ≠ 0 by omega)
          have : 1 ≤ 2 ^ (m - a) := Nat.one_le_two_pow
          exact ⟨q1 - q2, by omega⟩
        rw [neg_eq_neg_one_mul Complex.I, mul_pow, hodd.neg_one_pow]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hcan, zero_add, coeff_pos _ _ _ h2m h2m, coeff_neg _ _ _ h2m, if_pos dvd_rfl, if_pos dvd_rfl,
      Nat.div_self h2m]
    have h2le : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.choose_eq_zero_of_lt (show 1 < 2 * 2 ^ m - 1 by omega), Nat.cast_zero, mul_zero, add_zero,
      pow_mul, Complex.I_sq]
    exact (show Even (2 ^ m) by rw [show m = (m - 1) + 1 by omega, pow_succ']; exact even_two_mul _).neg_one_pow
  · rw [A, coeff_mk, if_neg hp.pos.ne', zero_add]
    have hsub : ∑ n ∈ Finset.Icc 1 p, (coeff p (posTerm Complex.I n) + coeff p (negTerm Complex.I n)) =
        ∑ n ∈ ({1, p} : Finset ℕ), (coeff p (posTerm Complex.I n) + coeff p (negTerm Complex.I n)) := by
      symm; refine Finset.sum_subset (fun x hx => ?_) fun n hn h => ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
      · have hnd : ¬ n ∣ p := fun hd => h (by rcases (Nat.dvd_prime hp).mp hd with rfl | rfl <;> simp)
        simp [coeff_pos _ _ _ (Finset.mem_Icc.mp hn).1 hp.pos, coeff_neg _ _ _ (Finset.mem_Icc.mp hn).1, hnd]
    rw [hsub, Finset.sum_pair (by omega),
      coeff_pos _ _ _ one_pos hp.pos, coeff_neg _ _ _ one_pos,
      coeff_pos _ _ _ hp.pos hp.pos, coeff_neg _ _ _ hp.pos,
      if_pos (one_dvd p), if_pos (one_dvd p), if_pos dvd_rfl, if_pos dvd_rfl,
      Nat.div_one, Nat.div_self hp.pos]
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    simp only [Nat.choose_eq_zero_of_lt (show 2 * 1 < p - 1 by omega),
      Nat.choose_eq_zero_of_lt (show 1 < 2 * p - 1 by omega),
      show 2 * 1 - 1 = 1 by decide, Nat.choose_one_right, Nat.sub_self, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, add_zero,
      pow_mul, Complex.I_sq, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    rw [show (-Complex.I) ^ (p - 1) = (-1 : ℂ) ^ ((p - 1) / 2) by
      conv_lhs => rw [show p - 1 = 2 * ((p - 1) / 2) by omega, pow_mul, neg_sq, Complex.I_sq]]
    ring

end OMA.P_oeis_a363569

theorem OMA.solution : type_of% @OMA.S_oeis_a363569.main := OMA.P_oeis_a363569.main_proof
