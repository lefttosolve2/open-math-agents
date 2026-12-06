import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1
import Mathlib

/-!
Proof of BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H1:
Arithmetic, coprimality, 2-adic, mod-8, and Taylor cofactor obstructions for
unramified distinct-prime cyclotomic solutions with primes p, r >= 5.
-/

namespace BealR3H3R2H4R1H1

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

private lemma cofactor_identity_int {p : ℕ} (hodd : Odd p) (u v : ℤ) :
    ∃ φ : ℤ, u ^ p + v ^ p = (u + v) * φ ∧ (u + v) ∣ φ - (p : ℤ) * u ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, u ^ i * (-v) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul u (-v) p
    rw [Odd.neg_pow hodd v, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, u ^ i * (-v) ^ (p - 1 - i)) - (p : ℤ) * u ^ (p - 1)
        = ∑ i ∈ Finset.range p, (u ^ i * (-v) ^ (p - 1 - i) - u ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : u ^ (p - 1) = u ^ i * u ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-v) - u ∣ (-v) ^ (p - 1 - i) - u ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : u + v ∣ (-v) - u := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

end BealR3H3R2H4R1H1

open BealR3H3R2H4R1H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H1 := by
  intro u v p r s t hu hv huv hp hp5 hr hr5 hrp hnp hs ht hq heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · rw [zero_pow (by omega : r ≠ 0)] at hs; omega
    · rw [one_pow] at hs; omega
  have htge : 2 * p + 1 ≤ t := by
    let q := t.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ t := Nat.minFac_dvd t
    have hqm : 2 * p ∣ q - 1 := hq q hqp hqd
    obtain ⟨c, hc⟩ := hqm
    have hcpos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · have hq2 := hqp.two_le; omega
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
  have hnps : ¬ p ∣ s := by
    intro hps
    have hpsr : p ∣ s ^ r := dvd_pow hps (by omega)
    rw [← hs] at hpsr
    exact hnp hpsr
  -- Cofactor Taylor congruence in Z
  obtain ⟨φ, hφ_eq, hφ_dvd⟩ := cofactor_identity_int hp_odd (u : ℤ) (v : ℤ)
  have hdvd_nat : u + v ∣ u ^ p + v ^ p := hp_odd.nat_add_dvd_pow_add_pow u v
  have hQ_nat : (u + v) * t ^ r = u ^ p + v ^ p := by
    have h := Nat.mul_div_cancel' hdvd_nat
    rw [heq] at h
    exact h
  have hφ_val : φ = (t : ℤ) ^ r := by
    have hQ_int : ((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ r = (u : ℤ) ^ p + (v : ℤ) ^ p := by
      exact_mod_cast hQ_nat
    have hmul : ((u : ℤ) + (v : ℤ)) * φ = ((u : ℤ) + (v : ℤ)) * (t : ℤ) ^ r := by
      linarith
    exact mul_left_cancel₀ (by positivity : ((u : ℤ) + (v : ℤ)) ≠ 0) hmul
  have htaylor : ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) := by
    rw [← hs, Nat.cast_add, ← hφ_val]
    exact hφ_dvd
  have hst : s.Coprime t := by
    apply Nat.coprime_of_dvd
    intro q hqp hqs hqt
    have hqsr : q ∣ s ^ r := dvd_pow hqs (by omega)
    have hqtr : q ∣ t ^ r := dvd_pow hqt (by omega)
    have hqZ_sr : (q : ℤ) ∣ ((s ^ r : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hqsr
    have hqZ_tr : (q : ℤ) ∣ (t : ℤ) ^ r := by exact_mod_cast hqtr
    have hqZ_sub : (q : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) := dvd_trans hqZ_sr htaylor
    have hqZ_pu : (q : ℤ) ∣ (p : ℤ) * (u : ℤ) ^ (p - 1) := by
      have hsub := dvd_sub hqZ_tr hqZ_sub
      rwa [sub_sub_cancel] at hsub
    have hq_pu : q ∣ p * u ^ (p - 1) := by exact_mod_cast hqZ_pu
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
    have hq_u : q ∣ u := by
      rcases hqp.dvd_mul.mp hq_pu with hqp' | hqup
      · have hle := Nat.le_of_dvd hp.pos hqp'
        omega
      · exact hqp.dvd_of_dvd_pow hqup
    have hq_uv : q ∣ u + v := by rwa [hs]
    have hq_v : q ∣ v := (Nat.dvd_add_right hq_u).mp hq_uv
    have hqg : q ∣ Nat.gcd u v := Nat.dvd_gcd hq_u hq_v
    rw [huv.gcd_eq_one] at hqg
    exact hqp.ne_one (Nat.dvd_one.mp hqg)
  have h2s : 2 ∣ s → 2 ^ r ∣ u + v ∧ t ^ r % 8 = p % 8 := by
    intro h2
    have h2r : 2 ^ r ∣ u + v := by
      rw [hs]
      exact pow_dvd_pow_of_dvd h2 r
    refine ⟨h2r, ?_⟩
    have h8_sr : 8 ∣ s ^ r := by
      rw [← hs]
      have h8_2r : 8 ∣ 2 ^ r := by
        change 2 ^ 3 ∣ 2 ^ r
        exact Nat.pow_dvd_pow 2 (by omega)
      exact dvd_trans h8_2r h2r
    have h2uv : 2 ∣ u + v := dvd_trans (dvd_pow_self 2 (by omega : r ≠ 0)) h2r
    have hu_odd : Odd u := by
      by_contra hnu
      have h2u : 2 ∣ u := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnu) |> fun h => Nat.dvd_of_mod_eq_zero h
      have h2v : 2 ∣ v := (Nat.dvd_add_right h2u).mp h2uv
      have h2g : 2 ∣ Nat.gcd u v := Nat.dvd_gcd h2u h2v
      rw [huv.gcd_eq_one] at h2g
      omega
    have hp1_even : Even (p - 1) := by
      obtain ⟨m, hm⟩ := hp_odd
      exact ⟨m, by omega⟩
    have hup1 : u ^ (p - 1) % 8 = 1 := odd_pow_even_mod_eight hu_odd hp1_even
    have h8_sub : (8 : ℤ) ∣ (t : ℤ) ^ r - (p : ℤ) * (u : ℤ) ^ (p - 1) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr h8_sr) htaylor
    obtain ⟨k, hk⟩ := h8_sub
    have htr_mod8 : ((t : ℤ) ^ r) % 8 = ((p : ℤ) * (u : ℤ) ^ (p - 1)) % 8 := by
      have heqZ : (t : ℤ) ^ r = (p : ℤ) * (u : ℤ) ^ (p - 1) + 8 * k := by linarith
      rw [heqZ, Int.add_mul_emod_self_left]
    have htr_nat : (t ^ r) % 8 = (p * u ^ (p - 1)) % 8 := by
      exact_mod_cast htr_mod8
    rw [htr_nat, Nat.mul_mod, hup1, mul_one, Nat.mod_mod]
  exact ⟨hs2, htge, htmod, htrmod, htodd, hst, hnps, htaylor, h2s⟩
