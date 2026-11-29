import OMAStatements.S_mse_2270159

open ArithmeticFunction

namespace OMA.S_mse_2270159

private lemma mod_sub_one_of_dvd {n k : ℕ} (hn : 1 ≤ n) (hk : k ∣ n) :
    (n - 1) % k = k - 1 := by
  obtain ⟨q, rfl⟩ := hk
  have hq : 1 ≤ q := by
    rcases q with _ | q
    · simp at hn
    · omega
  have hkpos : 1 ≤ k := by
    rcases k with _ | k
    · simp at hn
    · omega
  have hsub : k * q - 1 = k * (q - 1) + (k - 1) := by
    have hmul : k * q = k * (q - 1) + k := by
      calc
        k * q = k * (q - 1 + 1) := by congr 1; omega
        _ = k * (q - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_one_of_not_dvd {n k : ℕ} (hk : 1 ≤ k) (hndvd : ¬ k ∣ n) :
    (n - 1) % k + 1 = n % k := by
  have hmod_ne : n % k ≠ 0 := by
    intro h0
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : n % k < k := Nat.mod_lt n (by omega)
  have hsub : n - 1 = k * (n / k) + (n % k - 1) := by
    have hdiv := Nat.div_add_mod n k
    omega
  have hmod : (n - 1) % k = n % k - 1 := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma filter_dvd_Icc_eq_divisors {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).filter (fun k => k ∣ n) = n.divisors := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hkdvd⟩
    exact ⟨hkdvd, by omega⟩
  · rintro ⟨hkdvd, hn0⟩
    refine ⟨⟨?_, Nat.le_of_dvd (by omega) hkdvd⟩, hkdvd⟩
    rcases k with _ | k
    · simp [zero_dvd_iff] at hkdvd
      omega
    · omega

private lemma remainder_sum_identity (a : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, a d * (d : ℤ)) +
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), a k * ((n % k : ℕ) : ℤ) =
    (∑ k ∈ Finset.Icc 1 n, a k) +
      ∑ k ∈ Finset.Icc 1 n, a k * (((n - 1) % k : ℕ) : ℤ) := by
  have hrhs :
      (∑ k ∈ Finset.Icc 1 n, a k) +
        ∑ k ∈ Finset.Icc 1 n, a k * (((n - 1) % k : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, a k * (1 + (((n - 1) % k : ℕ) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hrhs, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => k ∣ n)]
  congr 1
  · rw [filter_dvd_Icc_eq_divisors hn]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hmod := mod_sub_one_of_dvd hn hdvd
    rw [hmod]
    have hcast : (1 : ℤ) + ((d - 1 : ℕ) : ℤ) = (d : ℤ) := by omega
    rw [hcast]
  · refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hmod := mod_sub_one_of_not_dvd hk.1.1 hk.2
    have hcast : (1 : ℤ) + (((n - 1) % k : ℕ) : ℤ) = ((n % k : ℕ) : ℤ) := by omega
    rw [hcast]

private def idZ : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩

private def moebiusMulId : ArithmeticFunction ℤ :=
  ⟨fun n => ArithmeticFunction.moebius n * (n : ℤ), by simp⟩

private lemma phiZ_mul_zeta : phiZ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = idZ := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have hsum :
      ∑ x ∈ n.divisorsAntidiagonal, phiZ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ n.divisors, (Nat.totient d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun d e => phiZ d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hmem := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdiv_ne : n / d ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨hdpos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2) hmem.1⟩
    simp [phiZ, ArithmeticFunction.zeta_apply, hdiv_ne]
  rw [hsum]
  change (∑ d ∈ n.divisors, (Nat.totient d : ℤ)) = (n : ℤ)
  exact_mod_cast Nat.sum_totient n

private lemma idZ_mul_moebiusMulId : idZ * moebiusMulId = 1 := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ArithmeticFunction.mul_apply]
    have hsum :
        ∑ x ∈ n.divisorsAntidiagonal, idZ x.1 * moebiusMulId x.2 =
        (n : ℤ) * ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hmulZ : (x.1 : ℤ) * (x.2 : ℤ) = (n : ℤ) := by exact_mod_cast hmul
      change (x.1 : ℤ) * (ArithmeticFunction.moebius x.2 * (x.2 : ℤ)) =
        (n : ℤ) * ArithmeticFunction.moebius x.2
      calc
        (x.1 : ℤ) * (ArithmeticFunction.moebius x.2 * (x.2 : ℤ))
            = (x.1 : ℤ) * (x.2 : ℤ) * ArithmeticFunction.moebius x.2 := by ring
        _ = (n : ℤ) * ArithmeticFunction.moebius x.2 := by rw [hmulZ]
    rw [hsum]
    have hzeta :
        ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.2 =
        ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.moebius) n := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx1 : x.1 ≠ 0 := by
        intro h0
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [h0, zero_mul] at hmul
        exact hn hmul.symm
      simp [ArithmeticFunction.zeta_apply, hx1]
    rw [hzeta, mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℤ),
      ArithmeticFunction.moebius_mul_coe_zeta]
    by_cases h1 : n = 1
    · subst h1
      simp
    · simp [ArithmeticFunction.one_apply_ne h1]

private lemma inv_phiZ_eq (g : ArithmeticFunction ℤ) (hg : phiZ * g = 1) (n : ℕ) :
    g n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (d : ℤ) := by
  have hmul : phiZ * (moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = 1 := by
    calc
      phiZ * (moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          = (phiZ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * moebiusMulId := by
            rw [mul_comm moebiusMulId, mul_assoc]
      _ = idZ * moebiusMulId := by rw [phiZ_mul_zeta]
      _ = 1 := idZ_mul_moebiusMulId
  have hgeq : g = moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    calc
      g = 1 * g := (one_mul g).symm
      _ = (phiZ * (moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))) * g := by
            rw [hmul]
      _ = (moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * (phiZ * g) := by
            rw [mul_comm phiZ, mul_assoc]
      _ = (moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * 1 := by rw [hg]
      _ = moebiusMulId * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := mul_one _
  rw [hgeq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (f := fun d e => moebiusMulId d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hmem := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdiv_ne : n / d ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hdpos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2) hmem.1⟩
  simp [moebiusMulId, ArithmeticFunction.zeta_apply, hdiv_ne]

end OMA.S_mse_2270159

theorem OMA.solution : type_of% @OMA.S_mse_2270159.main := by
  intro g hg n hn
  constructor
  · rw [OMA.S_mse_2270159.inv_phiZ_eq g hg n]
    simpa [OMA.S_mse_2270159.mertens] using
      OMA.S_mse_2270159.remainder_sum_identity (fun k => ArithmeticFunction.moebius k) hn
  · have ha :
        OMA.S_mse_2270159.a061020 n =
        ∑ d ∈ n.divisors, ArithmeticFunction.liouville d * (d : ℤ) := by
      unfold OMA.S_mse_2270159.a061020
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      simp [ArithmeticFunction.liouville_apply, hd0]
    rw [ha]
    simpa [OMA.S_mse_2270159.liouvilleSum] using
      OMA.S_mse_2270159.remainder_sum_identity (fun k => ArithmeticFunction.liouville k) hn
