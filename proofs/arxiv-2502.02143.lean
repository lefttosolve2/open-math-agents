import OMAStatements.S_arxiv_2502_02143

namespace OMA.X_arxiv_2502_02143

theorem exists_cop (a b M : ℤ) (hab : IsCoprime a b) (hM : M ≠ 0) :
    ∃ t : ℤ, IsCoprime (a + b * t) M := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = M.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a) :=
    ⟨_, rfl⟩
  refine ⟨∏ p ∈ S, (p : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have h1' : (p : ℤ) ∣ a + b * ∏ q ∈ S, (q : ℤ) := Int.natCast_dvd.mpr h1
  have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hpa : (p : ℤ) ∣ a
  · have hpb : ¬ (p : ℤ) ∣ b := fun hb => hpP.not_unit (hab.isUnit_of_dvd' hpa hb)
    have hpt : ¬ (p : ℤ) ∣ ∏ q ∈ S, (q : ℤ) := by
      intro hdiv
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpP _).mp hdiv
      rw [hS] at hq
      have hqS := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqS.1
      have hpq' : p ∣ q := Int.natCast_dvd_natCast.mp hpq
      have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq'
      subst this
      exact hqS.2 hpa
    have : (p : ℤ) ∣ b * ∏ q ∈ S, (q : ℤ) := by
      have := dvd_sub h1' hpa; simpa using this
    rcases hpP.dvd_or_dvd this with h | h
    · exact hpb h
    · exact hpt h
  · have hpS : p ∈ S := by
      rw [hS]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, h2, Int.natAbs_ne_zero.mpr hM⟩, hpa⟩
    have hpt := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hpS
    apply hpa
    have := dvd_sub h1' (dvd_mul_of_dvd_right hpt b)
    simpa using this

end OMA.X_arxiv_2502_02143

open OMA.X_arxiv_2502_02143 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d hg hr1 hr2 hN
  have hgpos : 0 < Int.gcd r k := by
    rw [Nat.pos_iff_ne_zero]; intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp at hN
  set G : ℤ := (Int.gcd r k : ℤ) with hGdef
  have hrG : r = r / G * G := (Int.ediv_mul_cancel (Int.gcd_dvd_left r k)).symm
  have hkG : k = k / G * G := (Int.ediv_mul_cancel (Int.gcd_dvd_right r k)).symm
  have hcop : IsCoprime (k / G) (r / G) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hgpos)).symm
  have hGs : IsCoprime G s := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hr0 : r ^ 2 - 1 ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hr1) (by intro h; apply hr2; linarith)
  have hM : (r ^ 2 - 1) * (k ^ 2 * d - r * s) ≠ 0 := mul_ne_zero hr0 hN.ne'
  obtain ⟨t, ht⟩ := exists_cop (k / G) (r / G) _ hcop hM
  refine ⟨t, Int.isCoprime_iff_gcd_eq_one.mp ?_⟩
  have hY : k + r * t = G * (k / G + r / G * t) := by
    linear_combination hkG + t * hrG
  rw [hY]
  apply IsCoprime.mul_right
  · apply IsCoprime.mul_left
    · exact ⟨-1, r * (r / G), by linear_combination (-r) * hrG⟩
    · have e : s + 2 * k * t * d + r * t ^ 2 * d =
          s + G * (2 * (k / G) * t * d + (r / G) * t ^ 2 * d) := by
        linear_combination (2 * t * d) * hkG + (t ^ 2 * d) * hrG
      rw [e]
      exact hGs.symm.add_mul_left_left _
  · have hYM := ht.symm
    apply IsCoprime.mul_left
    · exact hYM.of_mul_left_left
    · obtain ⟨u, v, huv⟩ := hYM.of_mul_left_right
      refine ⟨-u * r, u * d * G ^ 2 * (k / G + r / G * t) + v, ?_⟩
      linear_combination huv + (-(u * d * (G * (k / G + r / G * t) + (k + r * t)))) * hY
