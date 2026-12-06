import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1
import Mathlib

/-!
Proof of BealConjecture.beal_conjecture.R3.H4.R1.H4.R1.H1:
Arithmetic, coprimality, 2-adic, mod-8, and Wieferich-power Taylor obstructions for
ramified distinct-prime cyclotomic solutions with primes p, r >= 5.
-/

namespace BealR3H4R1H4R1H1

private lemma mod_eq_one_of_prime_dvd_sub_one {m t : ℕ} (hm : 1 < m) (ht : 0 < t)
    (hq : ∀ q : ℕ, q.Prime → q ∣ t → m ∣ q - 1) : t % m = 1 := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact Nat.mod_eq_of_lt hm
    · let q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ n := Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hqd
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hklt : k < n := by
        have hq2 : 2 ≤ q := hqp.two_le
        nlinarith
      have hqm : m ∣ q - 1 := hq q hqp ⟨k, hk⟩
      have hqmod : q % m = 1 := by
        obtain ⟨c, hc⟩ := hqm
        have hq1 : 1 ≤ q := hqp.one_le
        have hqeq : q = m * c + 1 := by omega
        rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      have hkmod : k % m = 1 :=
        ih k hklt hkpos (fun d hd hdk => hq d hd (dvd_trans hdk ⟨q, by rw [hk, mul_comm]⟩))
      rw [hk, Nat.mul_mod, hqmod, hkmod, one_mul, Nat.mod_eq_of_lt hm]

private lemma odd_pow_even_mod_eight {u e : ℕ} (hu : Odd u) (he : Even e) : u ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hmod : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
    obtain ⟨m, rfl⟩ := hu
    omega
  have hsq : u ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have h2k : k + k = 2 * k := by omega
  rw [h2k, pow_mul, Nat.pow_mod, hsq, one_pow]
  decide

private lemma pow_sub_taylor (x s : ℤ) :
    ∀ k : ℕ, s ^ 2 ∣ (x - s) ^ (k + 1) - x ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * s * x ^ k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨q, hq⟩ := pow_sub_taylor x s k
    refine ⟨q * (x - s) + ((k + 1 : ℕ) : ℤ) * x ^ k, ?_⟩
    push_cast at hq ⊢
    have hpow : (x - s) ^ (k + 1 + 1) = (x - s) ^ (k + 1) * (x - s) := pow_succ _ _
    have hpowx : x ^ (k + 1 + 1) = x ^ (k + 1) * x := pow_succ _ _
    have hpowx2 : x ^ (k + 1) = x ^ k * x := pow_succ _ _
    rw [hpow, hpowx]
    linear_combination (x - s) * hq - ((k : ℤ) + 1) * s * hpowx2

/-- Super-Taylor congruence: when p is odd and p | u + v, (u + v) * p divides
the cyclotomic cofactor minus p * u ^ (p - 1). -/
private lemma super_taylor_cofactor {p : ℕ} (hodd : Odd p) (hp2 : 2 ≤ p) {u v : ℤ}
    (hpuv : (p : ℤ) ∣ u + v) :
    ∃ φ : ℤ, u ^ p + v ^ p = (u + v) * φ ∧ (u + v) * (p : ℤ) ∣ φ - (p : ℤ) * u ^ (p - 1) := by
  let S : ℤ := u + v
  let φ : ℤ := ∑ i ∈ Finset.range p, (-v) ^ i * u ^ (p - 1 - i)
  refine ⟨φ, ?_, ?_⟩
  · have h := geom_sum₂_mul (-v) u p
    rw [Odd.neg_pow hodd v] at h
    dsimp only [φ]
    linear_combination h
  · have hnv : -v = u - S := by dsimp only [S]; ring
    have hterm : ∀ i ∈ Finset.range p,
        S ^ 2 ∣ (-v) ^ i * u ^ (p - 1 - i) - u ^ (p - 1) + (i : ℤ) * S * u ^ (p - 2) := by
      intro i hi
      have hi' : i < p := Finset.mem_range.mp hi
      cases i with
      | zero =>
        simp
      | succ k =>
        rw [hnv]
        have h1 := pow_sub_taylor u S k
        have h2 := Dvd.dvd.mul_right h1 (u ^ (p - 1 - (k + 1)))
        have hexp1 : u ^ (k + 1) * u ^ (p - 1 - (k + 1)) = u ^ (p - 1) := by
          rw [← pow_add]; congr 1; omega
        have hexp2 : u ^ k * u ^ (p - 1 - (k + 1)) = u ^ (p - 2) := by
          rw [← pow_add]; congr 1; omega
        have hrew : ((u - S) ^ (k + 1) - u ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * S * u ^ k) *
              u ^ (p - 1 - (k + 1)) =
            (u - S) ^ (k + 1) * u ^ (p - 1 - (k + 1)) - u ^ (p - 1) +
              ((k + 1 : ℕ) : ℤ) * S * u ^ (p - 2) := by
          linear_combination -hexp1 + ((k + 1 : ℕ) : ℤ) * S * hexp2
        rwa [hrew] at h2
    have hsum_dvd : S ^ 2 ∣ ∑ i ∈ Finset.range p,
        ((-v) ^ i * u ^ (p - 1 - i) - u ^ (p - 1) + (i : ℤ) * S * u ^ (p - 2)) :=
      Finset.dvd_sum hterm
    have hsum_eq : (∑ i ∈ Finset.range p,
          ((-v) ^ i * u ^ (p - 1 - i) - u ^ (p - 1) + (i : ℤ) * S * u ^ (p - 2))) =
        (φ - (p : ℤ) * u ^ (p - 1)) + (∑ i ∈ Finset.range p, (i : ℤ)) * S * u ^ (p - 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum_eq] at hsum_dvd
    have hSp_S2 : S * (p : ℤ) ∣ S ^ 2 := by
      obtain ⟨c, hc⟩ := hpuv
      refine ⟨c, ?_⟩
      change S ^ 2 = S * (p : ℤ) * c
      rw [sq]
      linear_combination S * hc
    have hSp_sum : S * (p : ℤ) ∣ (φ - (p : ℤ) * u ^ (p - 1)) +
        (∑ i ∈ Finset.range p, (i : ℤ)) * S * u ^ (p - 2) :=
      dvd_trans hSp_S2 hsum_dvd
    have hp_tri : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
      obtain ⟨m, hm⟩ := hodd
      have h2 := Finset.sum_range_id_mul_two p
      have hpm : p * (p - 1) = (p * m) * 2 := by rw [hm]; simp only [Nat.add_sub_cancel]; ring
      have hnat : ∑ i ∈ Finset.range p, i = p * m := by omega
      refine ⟨(m : ℤ), ?_⟩
      rw [← Nat.cast_sum, hnat]; push_cast; rfl
    have hSp_tri : S * (p : ℤ) ∣ (∑ i ∈ Finset.range p, (i : ℤ)) * S * u ^ (p - 2) := by
      obtain ⟨c, hc⟩ := hp_tri
      refine ⟨c * u ^ (p - 2), ?_⟩
      rw [hc]
      ring
    have hfin := dvd_sub hSp_sum hSp_tri
    rwa [add_sub_cancel_right] at hfin

end BealR3H4R1H4R1H1

open BealR3H4R1H4R1H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1.H1 := by
  intro u v p r s t hu hv huv hp hp5 hr hr5 hrp hpd hs hpt ht hq heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hps : p ∣ s := by
    have hpsr : p ∣ s ^ r := by
      rw [← hs]
      exact dvd_mul_left p (u + v)
    exact hp.dvd_of_dvd_pow hpsr
  have hpr1 : p ^ (r - 1) ∣ u + v := by
    have hpr : p ^ r ∣ (u + v) * p := by
      rw [hs]
      exact pow_dvd_pow_of_dvd hps r
    have hpow : p ^ r = p ^ (r - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow] at hpr
    exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hpr
  have htge : 2 * p + 1 ≤ t := by
    let q := t.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ t := Nat.minFac_dvd t
    have hqm : 2 * p ∣ q - 1 := hq q hqp hqd
    obtain ⟨c, hc⟩ := hqm
    have hcpos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · have := hqp.two_le; omega
      · exact hpos
    have hqle : q ≤ t := Nat.le_of_dvd (by omega) hqd
    have hqge : 2 * p + 1 ≤ q := by
      have h2pc : 2 * p ≤ 2 * p * c := Nat.le_mul_of_pos_right _ hcpos
      have hq1 : 1 ≤ q := hqp.one_le
      omega
    omega
  have htmod : t % (2 * p) = 1 :=
    mod_eq_one_of_prime_dvd_sub_one (by omega) (by omega) hq
  have htrmod : t ^ r % (2 * p) = 1 := by
    rw [Nat.pow_mod, htmod, one_pow, Nat.mod_eq_of_lt (by omega)]
  have htodd : Odd t := by
    have ht2 : t % 2 = 1 := by
      have h := congrArg (· % 2) htmod
      have h2m : t % (2 * p) % 2 = t % 2 := Nat.mod_mod_of_dvd t ⟨p, rfl⟩
      omega
    exact Nat.odd_iff.mpr ht2
  -- Super-Taylor congruence in Z
  have hpuvZ : (p : ℤ) ∣ (u : ℤ) + (v : ℤ) := by exact_mod_cast hpd
  obtain ⟨φ, hφ_eq, hφ_dvd⟩ := super_taylor_cofactor hp_odd (by omega) hpuvZ
  have hdvd_nat : u + v ∣ u ^ p + v ^ p := hp_odd.nat_add_dvd_pow_add_pow u v
  have hQ_nat : (u + v) * (p * t ^ r) = u ^ p + v ^ p := by
    have h := Nat.mul_div_cancel' hdvd_nat
    rw [heq] at h
    exact h
  have hφ_val : φ = (p : ℤ) * (t : ℤ) ^ r := by
    have hQ_int : ((u : ℤ) + (v : ℤ)) * ((p : ℤ) * (t : ℤ) ^ r) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
      exact_mod_cast hQ_nat
    have hmul : ((u : ℤ) + (v : ℤ)) * φ = ((u : ℤ) + (v : ℤ)) * ((p : ℤ) * (t : ℤ) ^ r) := by
      linarith
    exact mul_left_cancel₀ (by positivity : ((u : ℤ) + (v : ℤ)) ≠ 0) hmul
  have htaylor : ((u + v : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) := by
    rw [hφ_val] at hφ_dvd
    have hfac : (p : ℤ) * (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) =
        ((t : ℤ) ^ r - (u : ℤ) ^ (p - 1)) * (p : ℤ) := by ring
    rw [hfac] at hφ_dvd
    have hpZ_ne : (p : ℤ) ≠ 0 := by positivity
    have hdiv := (mul_dvd_mul_iff_right hpZ_ne).mp hφ_dvd
    simpa [Nat.cast_add] using hdiv
  have hwief : (p : ℤ) ^ (r - 1) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) := by
    have hpr1Z : (p : ℤ) ^ (r - 1) ∣ ((u + v : ℕ) : ℤ) := by exact_mod_cast hpr1
    exact dvd_trans hpr1Z htaylor
  have hst : s.Coprime t := by
    apply Nat.coprime_of_dvd
    intro q hqp hqs hqt
    have hqm : 2 * p ∣ q - 1 := hq q hqp hqt
    have hq_gt_p : p < q := by
      obtain ⟨c, hc⟩ := hqm
      have hcpos : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hpos
        · have := hqp.two_le; omega
        · exact hpos
      have h2pc : 2 * p ≤ 2 * p * c := Nat.le_mul_of_pos_right _ hcpos
      have hq1 : 1 ≤ q := hqp.one_le
      omega
    have hq_uvp : q ∣ (u + v) * p := by
      rw [hs]
      exact dvd_pow hqs (by omega)
    have hq_uv : q ∣ u + v := by
      rcases hqp.dvd_mul.mp hq_uvp with hquv | hqp'
      · exact hquv
      · have hle := Nat.le_of_dvd hp.pos hqp'; omega
    have hqZ_uv : (q : ℤ) ∣ ((u + v : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hq_uv
    have hqZ_tr : (q : ℤ) ∣ (t : ℤ) ^ r := by
      exact_mod_cast (dvd_pow hqt (by omega : r ≠ 0))
    have hqZ_sub : (q : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) := dvd_trans hqZ_uv htaylor
    have hqZ_u : (q : ℤ) ∣ (u : ℤ) ^ (p - 1) := by
      have hsub := dvd_sub hqZ_tr hqZ_sub
      rwa [sub_sub_cancel] at hsub
    have hq_u : q ∣ u := hqp.dvd_of_dvd_pow (by exact_mod_cast hqZ_u)
    have hq_v : q ∣ v := (Nat.dvd_add_right hq_u).mp hq_uv
    have hqg : q ∣ Nat.gcd u v := Nat.dvd_gcd hq_u hq_v
    rw [huv.gcd_eq_one] at hqg
    exact hqp.ne_one (Nat.dvd_one.mp hqg)
  have h2s : 2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = 1 := by
    intro h2
    have h2r_sr : 2 ^ r ∣ (u + v) * p := by
      rw [hs]
      exact pow_dvd_pow_of_dvd h2 r
    have hcop2p : Nat.Coprime (2 ^ r) p := by
      apply Nat.Coprime.pow_left
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        obtain ⟨m, hm⟩ := hp_odd; omega)
    have h2r : 2 ^ r ∣ u + v := hcop2p.dvd_of_dvd_mul_right h2r_sr
    refine ⟨h2r, ?_⟩
    have h8_uv : 8 ∣ u + v := by
      have h8_2r : 8 ∣ 2 ^ r := by
        change 2 ^ 3 ∣ 2 ^ r
        exact Nat.pow_dvd_pow 2 (by omega)
      exact dvd_trans h8_2r h2r
    have h2uv : 2 ∣ u + v := dvd_trans (dvd_pow_self 2 (by omega : r ≠ 0)) h2r
    have hu_odd : Odd u := by
      by_contra hnu
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnu))
      have h2v : 2 ∣ v := (Nat.dvd_add_right h2u).mp h2uv
      have h2g : 2 ∣ Nat.gcd u v := Nat.dvd_gcd h2u h2v
      rw [huv.gcd_eq_one] at h2g
      omega
    have hp1_even : Even (p - 1) := by
      obtain ⟨m, hm⟩ := hp_odd
      exact ⟨m, by omega⟩
    have hup1 : u ^ (p - 1) % 8 = 1 := odd_pow_even_mod_eight hu_odd hp1_even
    have h8_sub : (8 : ℤ) ∣ (t : ℤ) ^ r - (u : ℤ) ^ (p - 1) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr h8_uv) htaylor
    obtain ⟨k, hk⟩ := h8_sub
    have htr_mod8 : ((t : ℤ) ^ r) % 8 = ((u : ℤ) ^ (p - 1)) % 8 := by
      have heqZ : (t : ℤ) ^ r = (u : ℤ) ^ (p - 1) + 8 * k := by linarith
      rw [heqZ, Int.add_mul_emod_self_left]
    have htr_nat : (t ^ r) % 8 = (u ^ (p - 1)) % 8 := by
      exact_mod_cast htr_mod8
    rw [htr_nat, hup1]
  exact ⟨hps, hpr1, htge, htmod, htrmod, htodd, hst, htaylor, hwief, h2s⟩
