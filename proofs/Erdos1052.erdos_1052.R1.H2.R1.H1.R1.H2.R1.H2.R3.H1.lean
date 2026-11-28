import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
# Pre-verified proof of PR #41935 H1 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H1`)
If `n` is unitary perfect with unique repeated odd prime 5, any odd prime `q ∣ v₂(n)` dividing `2^{v₂(n)} + 1` equals 5.
Credit: @DPS0340
-/

namespace Scratch41935H1

open Finset

private lemma two_pow_add_one_dvd_two_mul_of_unitaryPerfect {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have hnpos : 0 < n := hn.2
  have hne : n ≠ 0 := hnpos.ne'
  set a := padicValNat 2 n
  have ha_eq : a = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  set p2 := 2 ^ a
  set m := n / p2
  have hp2_dvd : p2 ∣ n := by
    have hp2_eq : p2 = 2 ^ n.factorization 2 := by dsimp only [p2]; rw [ha_eq]
    rw [hp2_eq]
    exact Nat.ordProj_dvd n 2
  have hm_mul : p2 * m = n := Nat.mul_div_cancel' hp2_dvd
  have hcop_p2m : p2.Coprime m := by
    have hm_odd : ¬ (2 ∣ m) := by
      intro h2m
      have h1 : 2 ^ (a + 1) ∣ n := by
        rw [← hm_mul, pow_succ]
        exact Nat.mul_dvd_mul_left p2 h2m
      have h2 : a + 1 ≤ n.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h1
      omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd |>.pow_left a
  let U (k : ℕ) : Finset ℕ := (Finset.Icc 1 k).filter (fun d => d ∣ k ∧ d.Coprime (k / d))
  have hUn_eq : U n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hle⟩, hd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, by omega⟩, hd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hd, hcop⟩)
      · subst hdn
        refine ⟨⟨hnpos, le_refl d⟩, dvd_refl d, ?_⟩
        rw [Nat.div_self hnpos]
        exact Nat.coprime_one_right d
      · exact ⟨⟨h1, le_of_lt hlt⟩, hd, hcop⟩
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum_Un : ∑ d ∈ U n, d = 2 * n := by
    rw [hUn_eq, Finset.sum_insert hn_not_mem, hn.1]
    omega
  by_cases ha0 : a = 0
  · dsimp only [p2] at *
    rw [ha0]
    simp
  · have hp2_gt1 : 1 < p2 := by
      have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only [p2]
      omega
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero] at hm_mul
      exact hne hm_mul.symm
    let S1 : Finset ℕ := {1, p2}
    have hUn_prod : U n = (S1 ×ˢ U m).image (fun x => x.1 * x.2) := by
      ext d
      simp only [U, S1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd1, hdn⟩, hdn_dvd, hcop⟩
        have hd_pos : 0 < d := by omega
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hmul_d : d * (n / d) = n := Nat.mul_div_cancel' hdn_dvd
        have hnd_ne : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul_d; exact hne hmul_d.symm
        have hfac_n : n.factorization 2 = d.factorization 2 + (n / d).factorization 2 := by
          have hf := Nat.factorization_mul hd_ne hnd_ne
          rw [hmul_d] at hf
          exact congrArg (fun f => f 2) hf
        have h2cop : d.factorization 2 = 0 ∨ (n / d).factorization 2 = 0 := by
          by_contra h
          push Not at h
          have h2d : 2 ∣ d := by
            simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hd_ne).mpr (by omega : 1 ≤ d.factorization 2)
          have h2nd : 2 ∣ n / d := by
            simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hnd_ne).mpr (by omega : 1 ≤ (n / d).factorization 2)
          have h2gcd : 2 ∣ Nat.gcd d (n / d) := Nat.dvd_gcd h2d h2nd
          rw [hcop.gcd_eq_one] at h2gcd
          omega
        rcases h2cop with hd2_0 | hnd2_0
        · -- d is odd, so d ∣ m and d.Coprime (m / d)
          have hd_odd : ¬ (2 ∣ d) := by
            intro h2d
            have : 1 ≤ d.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hd_ne).mp (by simpa using h2d)
            omega
          have hcop_dp2 : d.Coprime p2 :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd_odd).symm.pow_right a
          have hdm : d ∣ m := (hcop_dp2.dvd_of_dvd_mul_left (hm_mul ▸ hdn_dvd))
          have hdiv_eq : n / d = p2 * (m / d) := by
            have h1 : d * (p2 * (m / d)) = p2 * (d * (m / d)) := by ring
            rw [Nat.mul_div_cancel' hdm, hm_mul] at h1
            exact Nat.eq_of_mul_eq_mul_left hd_pos ((Nat.mul_div_cancel' hdn_dvd).trans h1.symm)
          have hcop_m : d.Coprime (m / d) := by
            rw [hdiv_eq] at hcop
            exact hcop.coprime_dvd_right (dvd_mul_left (m / d) p2)
          refine ⟨(1, d), ⟨Or.inl rfl, ⟨⟨hd1, Nat.le_of_dvd hm_pos hdm⟩, hdm, hcop_m⟩⟩, one_mul d⟩
        · -- n / d is odd, so p2 ∣ d, write d = p2 * e with e ∣ m
          have hdp2 : p2 ∣ d := by
            have hda : d.factorization 2 = a := by omega
            have : 2 ^ d.factorization 2 ∣ d := Nat.ordProj_dvd d 2
            rwa [hda] at this
          set e := d / p2
          have he_mul : p2 * e = d := Nat.mul_div_cancel' hdp2
          have he_pos : 0 < e := by
            by_contra h0
            have he0 : e = 0 := Nat.eq_zero_of_not_pos h0
            rw [he0, mul_zero] at he_mul
            exact hd_ne he_mul.symm
          have hem : e ∣ m := by
            have h1 : p2 * e ∣ p2 * m := by rw [he_mul, hm_mul]; exact hdn_dvd
            exact (mul_dvd_mul_iff_left (by omega : p2 ≠ 0)).mp h1
          have hdiv_eq : n / d = m / e := by
            rw [← hm_mul, ← he_mul, Nat.mul_div_mul_left _ _ (by omega : 0 < p2)]
          have hcop_m : e.Coprime (m / e) := by
            rw [hdiv_eq, ← he_mul] at hcop
            exact hcop.coprime_dvd_left (dvd_mul_left e p2)
          refine ⟨(p2, e), ⟨Or.inr rfl, ⟨⟨he_pos, Nat.le_of_dvd hm_pos hem⟩, hem, hcop_m⟩⟩, he_mul⟩
      · rintro ⟨⟨c, e⟩, ⟨(rfl | rfl), ⟨⟨he1, hem_le⟩, hem, hcop_e⟩⟩, rfl⟩
        · rw [one_mul]
          have hed : e ∣ n := dvd_trans hem (hm_mul ▸ dvd_mul_left m p2)
          have hdiv_eq : n / e = p2 * (m / e) := by
            have h1 : e * (p2 * (m / e)) = p2 * (e * (m / e)) := by ring
            rw [Nat.mul_div_cancel' hem, hm_mul] at h1
            exact Nat.eq_of_mul_eq_mul_left (by omega) ((Nat.mul_div_cancel' hed).trans h1.symm)
          have hcop_ep2 : e.Coprime p2 := (hcop_p2m.coprime_dvd_right hem).symm
          refine ⟨⟨he1, Nat.le_of_dvd hnpos hed⟩, hed, ?_⟩
          rw [hdiv_eq]
          exact hcop_ep2.mul_right hcop_e
        · have hdn : p2 * e ∣ n := hm_mul ▸ Nat.mul_dvd_mul_left p2 hem
          have hdiv_eq : n / (p2 * e) = m / e := by
            rw [← hm_mul, Nat.mul_div_mul_left _ _ (by omega : 0 < p2)]
          have hcop_p2me : p2.Coprime (m / e) := hcop_p2m.coprime_dvd_right (Nat.div_dvd_of_dvd hem)
          refine ⟨⟨by nlinarith, Nat.le_of_dvd hnpos hdn⟩, hdn, ?_⟩
          rw [hdiv_eq]
          exact hcop_p2me.mul_left hcop_e
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((S1 ×ˢ U m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨c₁, e₁⟩ h₁ ⟨c₂, e₂⟩ h₂ heq
      dsimp only at heq
      obtain ⟨hc₁, he₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hc₂, he₂⟩ := Finset.mem_product.mp h₂
      dsimp only [S1] at hc₁ hc₂
      have he₁m : e₁ ∣ m := (Finset.mem_filter.mp he₁).2.1
      have he₂m : e₂ ∣ m := (Finset.mem_filter.mp he₂).2.1
      have he₁_cop : p2.Coprime e₁ := hcop_p2m.coprime_dvd_right he₁m
      have he₂_cop : p2.Coprime e₂ := hcop_p2m.coprime_dvd_right he₂m
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · simp at heq; exact Prod.ext rfl heq
      · have hc₂_eq : c₂ = p2 := Finset.mem_singleton.mp hc₂'
        subst hc₂_eq
        rw [one_mul] at heq
        have hp2e1 : p2 ∣ e₁ := heq ▸ dvd_mul_right p2 e₂
        have : p2 = 1 := Nat.dvd_one.mp (he₁_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p2) hp2e1)
        omega
      · have hc₁_eq : c₁ = p2 := Finset.mem_singleton.mp hc₁'
        subst hc₁_eq
        rw [one_mul] at heq
        have hp2e2 : p2 ∣ e₂ := heq.symm ▸ dvd_mul_right p2 e₁
        have : p2 = 1 := Nat.dvd_one.mp (he₂_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p2) hp2e2)
        omega
      · have hc₁_eq : c₁ = p2 := Finset.mem_singleton.mp hc₁'
        have hc₂_eq : c₂ = p2 := Finset.mem_singleton.mp hc₂'
        subst hc₁_eq; subst hc₂_eq
        have : e₁ = e₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) heq
        exact Prod.ext rfl this
    have hsum_prod : ∑ d ∈ U n, d = (1 + p2) * ∑ e ∈ U m, e := by
      rw [hUn_prod, Finset.sum_image hinj, Finset.sum_product]
      simp only [S1, Finset.sum_pair (by omega : (1 : ℕ) ≠ p2), one_mul]
      rw [← Finset.mul_sum]
      ring
    exact ⟨∑ e ∈ U m, e, by rw [← hsum_Un, hsum_prod, add_comm]⟩

private lemma prime_sq_dvd_pow_add_one {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 2 ^ (q * m) + 1) : q ^ 2 ∣ 2 ^ (q * m) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have h2m_dvd : q ∣ 2 ^ m + 1 := by
    have h0 : ((2 ^ (q * m) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    have hflt : ((2 ^ m : ℕ) : ZMod q) ^ q = ((2 ^ m : ℕ) : ZMod q) := ZMod.pow_card _
    have h1 : ((2 ^ m : ℕ) : ZMod q) + 1 = 0 := by
      rw [← hflt]
      simpa [mul_comm, pow_mul] using h0
    exact (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mp (by simpa using h1)
  obtain ⟨r, hr⟩ := h2m_dvd
  -- Expand (q * r - 1)^q + 1 in ℤ using add_pow
  have h2m_z : (2 ^ m : ℤ) = (q : ℤ) * (r : ℤ) + (-1 : ℤ) := by
    have hrZ : (2 ^ m : ℤ) + 1 = (q : ℤ) * (r : ℤ) := by exact_mod_cast hr
    linarith
  have hdvd_z : ((q : ℤ) ^ 2) ∣ ((2 ^ (q * m) + 1 : ℕ) : ℤ) := by
    have hpow : ((2 ^ (q * m) + 1 : ℕ) : ℤ) = ((q : ℤ) * (r : ℤ) + (-1 : ℤ)) ^ q + 1 := by
      rw [← h2m_z]
      push_cast
      rw [mul_comm, pow_mul]
    rw [hpow, add_pow]
    have hq_ge2 : 2 ≤ q := hq.two_le
    rw [Finset.sum_range_succ']
    have hq_succ : q = (q - 1) + 1 := by omega
    have hsum_q :
        ∑ k ∈ Finset.range q,
          ((q : ℤ) * (r : ℤ)) ^ (k + 1) * (-1 : ℤ) ^ (q - (k + 1)) * (q.choose (k + 1) : ℤ) =
        (∑ k ∈ Finset.range (q - 1),
          ((q : ℤ) * (r : ℤ)) ^ (k + 1 + 1) * (-1 : ℤ) ^ (q - (k + 1 + 1)) * (q.choose (k + 1 + 1) : ℤ)) +
        ((q : ℤ) * (r : ℤ)) ^ (0 + 1) * (-1 : ℤ) ^ (q - (0 + 1)) * (q.choose (0 + 1) : ℤ) := by
      let f : ℕ → ℤ := fun k =>
        ((q : ℤ) * (r : ℤ)) ^ (k + 1) * (-1 : ℤ) ^ (q - (k + 1)) * (q.choose (k + 1) : ℤ)
      change ∑ k ∈ Finset.range q, f k = (∑ k ∈ Finset.range (q - 1), f (k + 1)) + f 0
      rw [show Finset.range q = Finset.range ((q - 1) + 1) from congrArg Finset.range hq_succ]
      exact Finset.sum_range_succ' f (q - 1)
    rw [hsum_q]
    have h0_term : ((q : ℤ) * (r : ℤ)) ^ 0 * (-1 : ℤ) ^ (q - 0) * (q.choose 0 : ℤ) + 1 = 0 := by
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [Odd.neg_one_pow hq_odd]
      ring
    have h1_dvd : ((q : ℤ) ^ 2) ∣
        ((q : ℤ) * (r : ℤ)) ^ 1 * (-1 : ℤ) ^ (q - 1) * (q.choose 1 : ℤ) := by
      rw [Nat.choose_one_right, pow_one]
      refine ⟨(r : ℤ) * (-1 : ℤ) ^ (q - 1), ?_⟩
      ring
    have hrest_dvd : ((q : ℤ) ^ 2) ∣
        ∑ k ∈ Finset.range (q - 1),
          ((q : ℤ) * (r : ℤ)) ^ (k + 1 + 1) * (-1 : ℤ) ^ (q - (k + 1 + 1)) * (q.choose (k + 1 + 1) : ℤ) := by
      apply Finset.dvd_sum
      intro k _
      have hsq : ((q : ℤ) ^ 2) ∣ ((q : ℤ) * (r : ℤ)) ^ (k + 1 + 1) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (q : ℤ) (by omega)) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsq _) _
    have hcancel :
        (∑ k ∈ Finset.range (q - 1),
            ((q : ℤ) * (r : ℤ)) ^ (k + 1 + 1) * (-1 : ℤ) ^ (q - (k + 1 + 1)) * (q.choose (k + 1 + 1) : ℤ)) +
          ((q : ℤ) * (r : ℤ)) ^ (0 + 1) * (-1 : ℤ) ^ (q - (0 + 1)) * (q.choose (0 + 1) : ℤ) +
          ((q : ℤ) * (r : ℤ)) ^ 0 * (-1 : ℤ) ^ (q - 0) * (q.choose 0 : ℤ) + 1 =
        (∑ k ∈ Finset.range (q - 1),
            ((q : ℤ) * (r : ℤ)) ^ (k + 1 + 1) * (-1 : ℤ) ^ (q - (k + 1 + 1)) * (q.choose (k + 1 + 1) : ℤ)) +
          ((q : ℤ) * (r : ℤ)) ^ 1 * (-1 : ℤ) ^ (q - 1) * (q.choose 1 : ℤ) := by
      simp only [zero_add]
      linarith
    rw [hcancel]
    exact dvd_add hrest_dvd h1_dvd
  exact Int.ofNat_dvd.mp (by simpa using hdvd_z)

theorem h1 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → q ∣ 2 ^ padicValNat 2 n + 1 → q = 5 := by
  intro n hn hrep q hq hq2 hqa hq2a
  obtain ⟨m, hm⟩ := hqa
  have hq2_dvd_pow : q ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hm] at hq2a ⊢
    exact prime_sq_dvd_pow_add_one hq hq2 hq2a
  have hpow_dvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n :=
    two_pow_add_one_dvd_two_mul_of_unitaryPerfect hn
  have hq2_dvd_2n : q ^ 2 ∣ 2 * n := dvd_trans hq2_dvd_pow hpow_dvd_2n
  have hcop : (q ^ 2).Coprime 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)).symm.pow_left 2
  have hq2_dvd_n : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2_dvd_2n
  exact (hrep q).mp ⟨hq, hq2, hq2_dvd_n⟩

end Scratch41935H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H1 := Scratch41935H1.h1
