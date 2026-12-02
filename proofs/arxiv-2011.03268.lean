import OMAStatements.S_arxiv_2011_03268
import Mathlib

namespace OMA.S_arxiv_2011_03268

private lemma pow_prime_pow_sub_one_dvd {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : 1 ≤ p) :
    ∀ (v : ℕ), 1 ≤ v → ℓ ^ v ∣ p - 1 → ∀ t : ℕ, ℓ ^ (v + t) ∣ p ^ (ℓ ^ t) - 1 := by
  intro v hv hdv t
  induction t with
  | zero =>
    simpa using hdv
  | succ t ih =>
    set A := p ^ (ℓ ^ t)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hp
    rcases ih with ⟨c, hc⟩
    have hAeq : A = 1 + c * ℓ ^ (v + t) := by
      rw [mul_comm] at hc
      omega
    have hpow : p ^ (ℓ ^ (t + 1)) = A ^ ℓ := by
      rw [pow_succ, pow_mul]
    rw [hpow, hAeq, add_comm 1, add_pow]
    simp only [Nat.cast_id]
    have hsum_split : ∑ m ∈ Finset.range (ℓ + 1), (c * ℓ ^ (v + t)) ^ m * 1 ^ (ℓ - m) * ℓ.choose m =
        1 + ∑ m ∈ Finset.Ico 1 (ℓ + 1), (c * ℓ ^ (v + t)) ^ m * ℓ.choose m := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, mul_one, add_comm]
      congr 1
      have hIco : Finset.Ico 1 (ℓ + 1) = (Finset.range ℓ).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      rw [hIco, Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ => by simp
    rw [hsum_split, Nat.add_sub_cancel_left]
    refine Finset.dvd_sum fun m hm => ?_
    simp only [Finset.mem_Ico] at hm
    have hm1 : 1 ≤ m := hm.1
    have hml : m ≤ ℓ := by omega
    rw [mul_pow, ← pow_mul]
    by_cases hm_eq : m = ℓ
    · subst m
      have hexp : v + (t + 1) ≤ (v + t) * ℓ := by
        have hℓ2 : 2 ≤ ℓ := hℓ.two_le
        nlinarith
      exact (pow_dvd_pow ℓ hexp).trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · have hmlt : m < ℓ := lt_of_le_of_ne hml hm_eq
      have hdvd_ch : ℓ ∣ ℓ.choose m := hℓ.dvd_choose_self (by omega) hmlt
      have hexp : v + t ≤ (v + t) * m := Nat.le_mul_of_pos_right _ (by omega)
      have hpow_succ : ℓ ^ (v + (t + 1)) = ℓ ^ (v + t) * ℓ := by
        rw [← add_assoc, pow_succ]
      rw [hpow_succ]
      have hd2 : ℓ ^ (v + t) * ℓ ∣ (c ^ m * ℓ ^ ((v + t) * m)) * ℓ.choose m := by
        have h1 : ℓ ^ (v + t) ∣ c ^ m * ℓ ^ ((v + t) * m) :=
          dvd_mul_of_dvd_right (pow_dvd_pow ℓ hexp) _
        exact mul_dvd_mul h1 hdvd_ch
      exact hd2

private lemma pow_sub_one_dvd_of_dvd {p a b : ℕ} (hp : 1 ≤ p) (h : a ∣ b) :
    p ^ a - 1 ∣ p ^ b - 1 := by
  rcases h with ⟨k, rfl⟩
  rw [pow_mul]
  have h1 : (p ^ a : ℤ) - 1 ∣ (p ^ a : ℤ) ^ k - 1 := by
    simpa using sub_dvd_pow_sub_pow (p ^ a : ℤ) 1 k
  have hcast : ((p ^ a - 1 : ℕ) : ℤ) = (p ^ a : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp)]; simp
  have hcast2 : (((p ^ a) ^ k - 1 : ℕ) : ℤ) = (p ^ a : ℤ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hp))]; push_cast; simp
  rw [← hcast, ← hcast2] at h1
  exact Int.ofNat_dvd.mp h1

private lemma dvd_sub_one_iff_of_modEq {ℓ a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a ≡ b [MOD ℓ]) : ℓ ∣ a - 1 ↔ ℓ ∣ b - 1 := by
  have hsub : a - 1 ≡ b - 1 [MOD ℓ] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hsub]

private theorem w_main : ∀ (N p q : ℕ), p.Prime → Nat.Coprime p N → 1 ≤ q → q ≤ N - 1 → q ≡ p [MOD N] →
    ∀ d N' q' : ℕ, d = Nat.gcd N (q - 1) → N = d * N' → q - 1 = d * q' →
    ∀ k : ℕ, (d = 1 ∨ (d ^ k ∣ q' ∧ ¬ d ^ (k + 1) ∣ q')) →
      N ∣ ∑ i ∈ Finset.range (Nat.totient (N * d ^ (k + 1))), p ^ i := by
  intro N p q hp hcop hq1 hqN hqp d N' q' hd hNN' hqq' k _
  have hNpos : 0 < N := by omega
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.gcd_pos_of_pos_left _ hNpos
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  set f := Nat.totient (N * d ^ (k + 1))
  have hfpos : 0 < f := Nat.totient_pos.mpr (Nat.mul_pos hNpos (pow_pos hdpos _))
  have hgeom : (p - 1) * ∑ i ∈ Finset.range f, p ^ i = p ^ f - 1 := by
    have hz : ((p - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range f, p ^ i : ℕ) : ℤ) = ((p ^ f - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp1, Nat.cast_sub (Nat.one_le_pow _ _ hp1)]
      push_cast
      have h := mul_geom_sum (p : ℤ) f
      linarith
    exact Int.ofNat.inj (by simpa [Nat.cast_mul] using hz)
  suffices hdiv : N * (p - 1) ∣ p ^ f - 1 by
    rw [← hgeom, mul_comm (p - 1)] at hdiv
    exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp hdiv
  have hmul_ne : N * (p - 1) ≠ 0 := by
    have : p - 1 ≠ 0 := by omega
    exact mul_ne_zero hNpos.ne' this
  have hpf_ne : p ^ f - 1 ≠ 0 := by
    have : 1 < p ^ f := one_lt_pow₀ hp.one_lt hfpos.ne'
    omega
  rw [← Nat.factorization_le_iff_dvd hmul_ne hpf_ne]
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · have hsum_fac : (N * (p - 1)).factorization ℓ = N.factorization ℓ + (p - 1).factorization ℓ := by
      rw [Nat.factorization_mul hNpos.ne' (by omega : p - 1 ≠ 0)]
      rfl
    rw [hsum_fac]
    set e := N.factorization ℓ
    set v := (p - 1).factorization ℓ
    suffices hdvd_pow : ℓ ^ (e + v) ∣ p ^ f - 1 by
      exact (hℓ.pow_dvd_iff_le_factorization hpf_ne).mp hdvd_pow
    by_cases he : e = 0
    · rw [he, zero_add]
      have hv_dvd : ℓ ^ v ∣ p - 1 := Nat.ordProj_dvd (p - 1) ℓ
      have h1 : p - 1 ∣ p ^ f - 1 := by
        simpa using pow_sub_one_dvd_of_dvd hp1 (one_dvd f)
      exact hv_dvd.trans h1
    · have hℓN : ℓ ∣ N := hℓ.dvd_iff_one_le_factorization hNpos.ne' |>.mpr (by omega)
      have he_dvd : ℓ ^ e ∣ N := Nat.ordProj_dvd N ℓ
      by_cases hℓd : ℓ ∣ d
      · have hℓq : ℓ ∣ q - 1 := hℓd.trans (hd ▸ Nat.gcd_dvd_right N (q - 1))
        have hℓp : ℓ ∣ p - 1 :=
          (dvd_sub_one_iff_of_modEq hq1 hp1 (hqp.of_dvd hℓN)).mp hℓq
        have hv_pos : 1 ≤ v := hℓ.dvd_iff_one_le_factorization (by omega : p - 1 ≠ 0) |>.mp hℓp
        have hv_dvd : ℓ ^ v ∣ p - 1 := Nat.ordProj_dvd (p - 1) ℓ
        have hℓ_dk : ℓ ∣ d ^ (k + 1) := hℓd.trans (dvd_pow_self d (Nat.succ_ne_zero k))
        have hpow_Nd : ℓ ^ (e + 1) ∣ N * d ^ (k + 1) := by
          rw [pow_succ]
          exact mul_dvd_mul he_dvd hℓ_dk
        have htot_dvd : Nat.totient (ℓ ^ (e + 1)) ∣ f := Nat.totient_dvd_of_dvd hpow_Nd
        have hℓe_f : ℓ ^ e ∣ f := by
          rw [Nat.totient_prime_pow hℓ (Nat.succ_pos e), Nat.succ_sub_one] at htot_dvd
          exact (dvd_mul_right (ℓ ^ e) (ℓ - 1)).trans htot_dvd
        have hlte : ℓ ^ (v + e) ∣ p ^ (ℓ ^ e) - 1 :=
          pow_prime_pow_sub_one_dvd hℓ hp1 v hv_pos hv_dvd e
        rw [add_comm e v]
        exact hlte.trans (pow_sub_one_dvd_of_dvd hp1 hℓe_f)
      · have hℓq : ¬ ℓ ∣ q - 1 := by
          intro hq'
          exact hℓd (hd ▸ Nat.dvd_gcd hℓN hq')
        have hℓp : ¬ ℓ ∣ p - 1 :=
          mt (dvd_sub_one_iff_of_modEq hq1 hp1 (hqp.of_dvd hℓN)).mpr hℓq
        have hv0 : v = 0 := by
          by_contra hvne
          exact hℓp (hℓ.dvd_iff_one_le_factorization (by omega : p - 1 ≠ 0) |>.mpr (by omega))
        rw [hv0, add_zero]
        have hpow_Nd : ℓ ^ e ∣ N * d ^ (k + 1) := he_dvd.trans (dvd_mul_right N _)
        have htot_dvd : Nat.totient (ℓ ^ e) ∣ f := Nat.totient_dvd_of_dvd hpow_Nd
        have hcop_ℓ : Nat.Coprime p (ℓ ^ e) := hcop.coprime_dvd_right he_dvd
        have heuler : p ^ Nat.totient (ℓ ^ e) ≡ 1 [MOD ℓ ^ e] :=
          Nat.ModEq.pow_totient hcop_ℓ
        have hdvd_e : ℓ ^ e ∣ p ^ Nat.totient (ℓ ^ e) - 1 :=
          (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp1)).mp heuler.symm
        exact hdvd_e.trans (pow_sub_one_dvd_of_dvd hp1 htot_dvd)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

end OMA.S_arxiv_2011_03268

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := OMA.S_arxiv_2011_03268.w_main
