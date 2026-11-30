import OMAReductions.R_Erdos1052_erdos_1052_R40

namespace A7E1052R40

lemma le2 (x : ℕ) : 2 * x ≤ 2 * x ^ 2 + 1 := by nlinarith

lemma ident (x : ℕ) :
    1 + 4 * x ^ 4 = ((2 * x ^ 2 + 1) - 2 * x) * (2 * x ^ 2 + 2 * x + 1) := by
  have h := le2 x
  zify [h]
  ring

lemma u_odd (x : ℕ) : ((2 * x ^ 2 + 1) - 2 * x) % 2 = 1 := by
  have h := le2 x
  have : x ≤ x ^ 2 := by nlinarith
  have e : (2 * x ^ 2 + 1) - 2 * x = 2 * (x ^ 2 - x) + 1 := by omega
  omega

lemma cop (x : ℕ) :
    Nat.Coprime ((2 * x ^ 2 + 1) - 2 * x) (2 * x ^ 2 + 2 * x + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp hu hv
  have h := le2 x
  have hv' : 2 * x ^ 2 + 2 * x + 1 = ((2 * x ^ 2 + 1) - 2 * x) + 4 * x := by omega
  rw [hv'] at hv
  have h4x : p ∣ 4 * x := (Nat.dvd_add_right hu).mp hv
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := u_odd x
    omega
  have hpx : p ∣ x := by
    rcases (Nat.Prime.dvd_mul hp).mp h4x with h4 | hx
    · have : p ∣ 2 ^ 2 := by norm_num; exact h4
      exact absurd (hp.dvd_of_dvd_pow this) (by
        intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
    · exact hx
  have hsum : (2 * x ^ 2 + 1) - 2 * x + 2 * x = 2 * x ^ 2 + 1 := by omega
  have h1 : p ∣ 2 * x ^ 2 + 1 := by
    rw [← hsum]; exact dvd_add hu (dvd_mul_of_dvd_right hpx 2)
  have h2 : p ∣ 2 * x ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpx (by norm_num)) 2
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma mod4 (x r : ℕ) (hr : r.Prime) (hd : r ∣ 1 + 4 * x ^ 4) : r % 4 = 1 := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have := Fact.mk hr
  have hz : ((1 + 4 * x ^ 4 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hsq : ((2 * x ^ 2 : ℕ) : ZMod r) ^ 2 = -1 := by
    push_cast at hz ⊢
    linear_combination hz
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hr.eq_two_or_odd
  rcases hodd with h | h
  · exact absurd h hr2
  · omega

lemma twins (x : ℕ) (hx : 2 ≤ x) : ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
      r₁ ∣ (2 * x ^ 2 + 1) - 2 * x ∧ r₂ ∣ 2 * x ^ 2 + 2 * x + 1 ∧
      r₁ % 4 = 1 ∧ r₂ % 4 = 1 := by
  have h := le2 x
  have hu1 : (2 * x ^ 2 + 1) - 2 * x ≠ 1 := by
    have : 2 * x + 2 ≤ 2 * x ^ 2 := by nlinarith
    omega
  have hv1 : 2 * x ^ 2 + 2 * x + 1 ≠ 1 := by omega
  refine ⟨((2 * x ^ 2 + 1) - 2 * x).minFac, (2 * x ^ 2 + 2 * x + 1).minFac,
    Nat.minFac_prime hu1, Nat.minFac_prime hv1, ?_, Nat.minFac_dvd _, Nat.minFac_dvd _, ?_, ?_⟩
  · intro he
    have hc := cop x
    have d1 := Nat.minFac_dvd ((2 * x ^ 2 + 1) - 2 * x)
    have d2 := Nat.minFac_dvd (2 * x ^ 2 + 2 * x + 1)
    rw [← he] at d2
    have hg := Nat.dvd_gcd d1 d2
    rw [Nat.Coprime.gcd_eq_one hc] at hg
    exact (Nat.minFac_prime hu1).one_lt.ne' (Nat.dvd_one.mp hg)
  · apply mod4 x _ (Nat.minFac_prime hu1)
    rw [ident x]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd _) _
  · apply mod4 x _ (Nat.minFac_prime hv1)
    rw [ident x]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _

end A7E1052R40

open A7E1052R40 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R40.H1 := by
  refine ⟨fun x _ => ⟨ident x, cop x, fun r hr hd => mod4 x r hr hd, twins x⟩, ?_⟩
  intro n hn ha hprod hmod
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization 2 with ha_def
  obtain ⟨m, hm⟩ : ∃ m, a = 4 * m + 2 := ⟨a / 4, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hx2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hpow : 1 + 2 ^ a = 1 + 4 * (2 ^ m) ^ 4 := by
    rw [hm, pow_add, mul_comm 4 m, pow_mul]; norm_num; ring
  obtain ⟨r₁, r₂, hr₁, hr₂, hne, hd₁, hd₂, hm₁, hm₂⟩ := twins (2 ^ m) hx2
  have hprodd : r₁ * r₂ ∣ 1 + 2 ^ a := by
    rw [hpow, ident]
    exact mul_dvd_mul hd₁ hd₂
  have h2n : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hdiv : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have mem : ∀ r, r.Prime → r % 4 = 1 → r ∣ 1 + 2 ^ a → r ∈ n.primeFactors := by
    intro r hr h4 hd
    have h2r : Nat.Coprime r 2 :=
      (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    have : r ∣ n := h2r.dvd_of_dvd_mul_left (hd.trans hdiv)
    exact Nat.mem_primeFactors.mpr ⟨hr, this, hn0⟩
  exact ⟨r₁, mem r₁ hr₁ hm₁ ((dvd_mul_right r₁ r₂).trans hprodd),
    r₂, mem r₂ hr₂ hm₂ ((dvd_mul_left r₂ r₁).trans hprodd), hne, hm₁, hm₂, hprodd⟩
