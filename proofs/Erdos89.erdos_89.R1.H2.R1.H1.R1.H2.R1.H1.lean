import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos89.erdos_89.R1.H2.R1.H1.R1.H2.R1.H1

Proves that for every squarefree `d > 0` and every `r > 0`, the number of integer solutions
`(x, y) ∈ ℤ × ℤ` to `x ^ 2 + d * y ^ 2 = r` is at most `8 * r.natAbs.divisors.card`:

1. Partition solutions by `g = Nat.gcd x.natAbs y.natAbs` (`g ^ 2 ∣ N`, where `N = r.natAbs`),
   scaling down to primitive solutions of `x' ^ 2 + d * y' ^ 2 = M` (`M = N / g ^ 2`).
2. Every primitive solution has `Nat.Coprime y'.natAbs M`, giving a root `t ∈ ZMod M` of
   `t ^ 2 + d = 0` with `(x' : ZMod M) = t * (y' : ZMod M)`.
3. By the Brahmagupta–Fibonacci identity, any two solutions sharing the same root `t` differ by
   a unit solution `A ^ 2 + d * B ^ 2 = 1` (`≤ 4` possibilities), so each root yields at most
   `4` primitive solutions.
4. By CRT (`ZMod.chineseRemainder`), the root count `rootCount d M` is multiplicative; since
   `d` is squarefree, `rootCount d (p ^ e) ≤ 2` for odd primes `p` and `rootCount d (2 ^ e) ≤ 4`
   for all `e`, so `∑_{g^2 ∣ N} rootCount d (N / g ^ 2) ≤ 2 * N.divisors.card`.
-/

open Finset

namespace OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1

private noncomputable def rootCount (d M : ℕ) : ℕ :=
  if h : 0 < M then
    letI : NeZero M := ⟨h.ne'⟩
    (Finset.univ.filter fun t : ZMod M => t ^ 2 + (d : ZMod M) = 0).card
  else 0

private lemma rootCount_eq {d M : ℕ} (hM : 0 < M) :
    letI : NeZero M := ⟨hM.ne'⟩
    rootCount d M = (Finset.univ.filter fun t : ZMod M => t ^ 2 + (d : ZMod M) = 0).card := by
  simp [rootCount, hM]

private lemma rootCount_one (d : ℕ) : rootCount d 1 = 1 := by
  rw [rootCount_eq one_pos]
  have : (Finset.univ.filter fun t : ZMod 1 => t ^ 2 + (d : ZMod 1) = 0) = {0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim t 0, fun _ => Subsingleton.elim _ _⟩
  rw [this, Finset.card_singleton]

private lemma rootCount_mul {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    rootCount d (a * b) = rootCount d a * rootCount d b := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [rootCount_eq (Nat.mul_pos ha hb), rootCount_eq ha, rootCount_eq hb]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  let Sab := Finset.univ.filter fun t : ZMod (a * b) => t ^ 2 + (d : ZMod (a * b)) = 0
  let Sa := Finset.univ.filter fun t : ZMod a => t ^ 2 + (d : ZMod a) = 0
  let Sb := Finset.univ.filter fun t : ZMod b => t ^ 2 + (d : ZMod b) = 0
  have himg : Sab.image e = Sa ×ˢ Sb := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Sab, Sa, Sb]
    constructor
    · rintro ⟨t, ht, hte⟩
      have hmap : e (t ^ 2 + (d : ZMod (a * b))) = 0 := by rw [ht, map_zero]
      rw [map_add, map_pow, map_natCast, hte] at hmap
      exact ⟨by simpa using congrArg Prod.fst hmap, by simpa using congrArg Prod.snd hmap⟩
    · rintro ⟨hx, hy⟩
      refine ⟨e.symm (x, y), ?_, e.apply_symm_apply (x, y)⟩
      apply e.injective
      rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]
      ext <;> simpa using ‹_›
  rw [← Finset.card_product, ← himg, Finset.card_image_of_injective _ e.injective]

private lemma rootCount_odd_prime_pow_le {d p e : ℕ} (hsq : Squarefree d)
    (hp : p.Prime) (hp2 : p ≠ 2) : rootCount d (p ^ e) ≤ 2 := by
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  haveI : NeZero (p ^ e) := ⟨hpe.ne'⟩
  rw [rootCount_eq hpe]
  by_cases he0 : e = 0
  · subst he0
    have : (Finset.univ.filter fun t : ZMod (p ^ 0) => t ^ 2 + (d : ZMod (p ^ 0)) = 0).card ≤
        (Finset.univ : Finset (ZMod (p ^ 0))).card := Finset.card_filter_le _ _
    simpa [ZMod.card] using this.trans (by decide : 1 ≤ 2)
  let S := Finset.univ.filter fun t : ZMod (p ^ e) => t ^ 2 + (d : ZMod (p ^ e)) = 0
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have ht₀_eq : t₀ ^ 2 + (d : ZMod (p ^ e)) = 0 := (Finset.mem_filter.mp ht₀).2
    by_cases hpd : p ∣ d
    · by_cases he1 : e = 1
      · subst he1
        haveI : Fact p.Prime := ⟨hp⟩
        have hsub : S ⊆ {0} := by
          intro t ht
          have hteq : t ^ 2 + (d : ZMod (p ^ 1)) = 0 := (Finset.mem_filter.mp ht).2
          have hd0 : (d : ZMod (p ^ 1)) = 0 := by
            rw [pow_one]; exact (ZMod.natCast_eq_zero_iff d p).mpr hpd
          rw [hd0, add_zero] at hteq
          have hp_t2 : p ∣ t.val ^ 2 := by
            have h1 : p ^ 1 ∣ t.val ^ 2 := by
              rw [← ZMod.natCast_eq_zero_iff]
              simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using hteq
            simpa using h1
          have hp_t : p ∣ t.val := hp.dvd_of_dvd_pow hp_t2
          have ht0 : t = 0 := by
            have hlt : t.val < p := by simpa using t.val_lt
            have hv0 : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hp_t hlt
            rw [← ZMod.natCast_zmod_val t, hv0, Nat.cast_zero]
          simp [ht0]
        exact (Finset.card_le_card hsub).trans (by simp)
      · -- `e ≥ 2` and `p ∣ d`: impossible for squarefree `d`
        exfalso
        have hdvd_pe : p ^ e ∣ t₀.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using ht₀_eq
        have hdvd_p2 : p ^ 2 ∣ t₀.val ^ 2 + d :=
          dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ e)) hdvd_pe
        have hp_t0 : p ∣ t₀.val := by
          have h1 : p ∣ t₀.val ^ 2 + d := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd_p2
          have h2 : p ∣ t₀.val ^ 2 := (Nat.dvd_add_left hpd).mp h1
          exact hp.dvd_of_dvd_pow h2
        have hp2_t0 : p ^ 2 ∣ t₀.val ^ 2 := pow_dvd_pow_of_dvd hp_t0 2
        have hp2_d : p * p ∣ d := by
          have : p ^ 2 ∣ d := (Nat.dvd_add_right hp2_t0).mp hdvd_p2
          simpa [sq] using this
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2_d))
    · -- `¬ p ∣ d`: every root `t` satisfies `t = t₀ ∨ t = -t₀`
      have hpt0 : ¬ p ∣ t₀.val := by
        intro hpt
        have hdvd_pe : p ^ e ∣ t₀.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using ht₀_eq
        have h1 : p ∣ t₀.val ^ 2 + d := dvd_trans (dvd_pow_self p he0) hdvd_pe
        have h2 : p ∣ t₀.val ^ 2 := dvd_pow hpt (by decide : 2 ≠ 0)
        exact hpd ((Nat.dvd_add_right h2).mp h1)
      have hsub : S ⊆ {t₀, -t₀} := by
        intro t ht
        have hteq : t ^ 2 + (d : ZMod (p ^ e)) = 0 := (Finset.mem_filter.mp ht).2
        have hdiff_zero : ((t.val : ℤ) ^ 2 - (t₀.val : ℤ) ^ 2 : ZMod (p ^ e)) = 0 := by
          have h1 : (t ^ 2 : ZMod (p ^ e)) = t₀ ^ 2 := by
            have := congrArg (· - (d : ZMod (p ^ e))) (hteq.trans ht₀_eq.symm)
            simpa using this
          simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mpr h1
        have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((t.val : ℤ) - t₀.val) * ((t.val : ℤ) + t₀.val) := by
          have h1 : ((p ^ e : ℕ) : ℤ) ∣ (t.val : ℤ) ^ 2 - (t₀.val : ℤ) ^ 2 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa using hdiff_zero
          convert h1 using 1; ring
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        by_cases hminus : (p : ℤ) ∣ (t.val : ℤ) - t₀.val
        · have hplus_ndvd : ¬ (p : ℤ) ∣ (t.val : ℤ) + t₀.val := by
            intro hplus
            have h2t0 : (p : ℤ) ∣ 2 * (t₀.val : ℤ) := by
              have hsub_eq : 2 * (t₀.val : ℤ) = ((t.val : ℤ) + t₀.val) - ((t.val : ℤ) - t₀.val) := by ring
              rw [hsub_eq]
              exact dvd_sub hplus hminus
            have h2t0_nat : p ∣ 2 * t₀.val := Int.ofNat_dvd.mp (by simpa using h2t0)
            rcases hp.dvd_mul.mp h2t0_nat with h2 | ht0'
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
            · exact hpt0 ht0'
          have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((t.val : ℤ) + t₀.val) := by
            rw [Nat.cast_pow]
            exact (hp_int.coprime_iff_not_dvd.mpr hplus_ndvd).pow_left
          have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (t.val : ℤ) - t₀.val :=
            hcop.dvd_of_dvd_mul_right hdvd
          have hz : (((t.val : ℤ) - t₀.val : ℤ) : ZMod (p ^ e)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe_dvd
          have heq : t = t₀ := by
            have : t - t₀ = 0 := by simpa [ZMod.natCast_zmod_val] using hz
            exact sub_eq_zero.mp this
          simp [heq]
        · have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) ((t.val : ℤ) - t₀.val) := by
            rw [Nat.cast_pow]
            exact (hp_int.coprime_iff_not_dvd.mpr hminus).pow_left
          have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (t.val : ℤ) + t₀.val :=
            hcop.dvd_of_dvd_mul_left hdvd
          have hz : (((t.val : ℤ) + t₀.val : ℤ) : ZMod (p ^ e)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe_dvd
          have heq : t = -t₀ := by
            have : t + t₀ = 0 := by simpa [ZMod.natCast_zmod_val] using hz
            exact eq_neg_of_add_eq_zero_left this
          simp [heq]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma rootCount_two_pow_le {d e : ℕ} (hsq : Squarefree d) :
    rootCount d (2 ^ e) ≤ 4 := by
  have h2e : 0 < 2 ^ e := pow_pos (by decide) e
  haveI : NeZero (2 ^ e) := ⟨h2e.ne'⟩
  rw [rootCount_eq h2e]
  by_cases he : e ≤ 2
  · have hle : (Finset.univ.filter fun t : ZMod (2 ^ e) => t ^ 2 + (d : ZMod (2 ^ e)) = 0).card ≤
        (Finset.univ : Finset (ZMod (2 ^ e))).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, ZMod.card] at hle
    have hpow : 2 ^ e ≤ 4 := by interval_cases e <;> decide
    exact hle.trans hpow
  have he3 : 3 ≤ e := by omega
  let S := Finset.univ.filter fun t : ZMod (2 ^ e) => t ^ 2 + (d : ZMod (2 ^ e)) = 0
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have ht₀_eq : t₀ ^ 2 + (d : ZMod (2 ^ e)) = 0 := (Finset.mem_filter.mp ht₀).2
    by_cases h2d : 2 ∣ d
    · exfalso
      have hdvd_2e : 2 ^ e ∣ t₀.val ^ 2 + d := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using ht₀_eq
      have hdvd_4 : 4 ∣ t₀.val ^ 2 + d :=
        dvd_trans (show 4 ∣ 2 ^ e from by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ e)) hdvd_2e
      have h2_t0 : 2 ∣ t₀.val := by
        have h1 : 2 ∣ t₀.val ^ 2 + d := dvd_trans (by decide : 2 ∣ 4) hdvd_4
        exact Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_left h2d).mp h1)
      have h4_t0 : 4 ∣ t₀.val ^ 2 := by
        obtain ⟨k, hk⟩ := h2_t0; exact ⟨k ^ 2, by rw [hk]; ring⟩
      have h4_d : 2 * 2 ∣ d := (Nat.dvd_add_right h4_t0).mp hdvd_4
      exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 h4_d))
    · -- `¬ 2 ∣ d`: every root is odd, so `S ⊆ {t₀, t₀ + 2^(e-1), -t₀, -t₀ + 2^(e-1)}`
      have hodd_root : ∀ t ∈ S, ¬ 2 ∣ t.val := by
        intro t ht h2t
        have hteq : t ^ 2 + (d : ZMod (2 ^ e)) = 0 := (Finset.mem_filter.mp ht).2
        have hdvd_2e : 2 ^ e ∣ t.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using hteq
        have h1 : 2 ∣ t.val ^ 2 + d := dvd_trans (dvd_pow_self 2 (by omega)) hdvd_2e
        have h2 : 2 ∣ t.val ^ 2 := dvd_pow h2t (by decide : 2 ≠ 0)
        exact h2d ((Nat.dvd_add_right h2).mp h1)
      let half : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
      have hsub : S ⊆ {t₀, t₀ + half, -t₀, -t₀ + half} := by
        intro t ht
        have hteq : t ^ 2 + (d : ZMod (2 ^ e)) = 0 := (Finset.mem_filter.mp ht).2
        have hdiff_zero : ((t.val : ℤ) ^ 2 - (t₀.val : ℤ) ^ 2 : ZMod (2 ^ e)) = 0 := by
          have h1 : (t ^ 2 : ZMod (2 ^ e)) = t₀ ^ 2 := by
            have := congrArg (· - (d : ZMod (2 ^ e))) (hteq.trans ht₀_eq.symm)
            simpa using this
          simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mpr h1
        have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ ((t.val : ℤ) - t₀.val) * ((t.val : ℤ) + t₀.val) := by
          have h1 : ((2 ^ e : ℕ) : ℤ) ∣ (t.val : ℤ) ^ 2 - (t₀.val : ℤ) ^ 2 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa using hdiff_zero
          convert h1 using 1; ring
        have ht_odd : t.val % 2 = 1 := by have := hodd_root t ht; omega
        have ht0_odd : t₀.val % 2 = 1 := by have := hodd_root t₀ ht₀; omega
        have h2_minus : (2 : ℤ) ∣ (t.val : ℤ) - t₀.val := by omega
        have h2_plus : (2 : ℤ) ∣ (t.val : ℤ) + t₀.val := by omega
        obtain ⟨a, ha⟩ := h2_minus
        obtain ⟨b, hb⟩ := h2_plus
        have hab_sum : a + b = (t.val : ℤ) := by linarith
        have hpow_split : ((2 ^ e : ℕ) : ℤ) = 4 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
          have : 2 ^ e = 4 * 2 ^ (e - 2) := by
            have h1 : e = 2 + (e - 2) := by omega
            conv_lhs => rw [h1, pow_add]
            norm_num
          exact_mod_cast this
        have hdvd_ab : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ a * b := by
          rw [ha, hb, hpow_split] at hdvd
          have : 4 * ((2 ^ (e - 2) : ℕ) : ℤ) ∣ 4 * (a * b) := by
            convert hdvd using 1; ring
          exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp this
        have h2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
        have h_half_eq : ∀ z : ℤ, ((2 ^ (e - 1) : ℕ) : ℤ) ∣ z →
            (z : ZMod (2 ^ e)) = 0 ∨ (z : ZMod (2 ^ e)) = half := by
          intro z ⟨q, hq⟩
          have hpow1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
            have h1 : e = 1 + (e - 1) := by omega
            conv_lhs => rw [h1, pow_add]; norm_num
          rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
          · left
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨k, ?_⟩
            have hcast : ((2 ^ e : ℕ) : ℤ) = 2 * ((2 ^ (e - 1) : ℕ) : ℤ) := by exact_mod_cast hpow1
            rw [hq, hk, hcast]; ring
          · right
            have hdiff : ((2 ^ e : ℕ) : ℤ) ∣ z - ((2 ^ (e - 1) : ℕ) : ℤ) := by
              refine ⟨k, ?_⟩
              have hcast : ((2 ^ e : ℕ) : ℤ) = 2 * ((2 ^ (e - 1) : ℕ) : ℤ) := by exact_mod_cast hpow1
              rw [hq, hk, hcast]; ring
            have hz0 : ((z - ((2 ^ (e - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ e)) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff
            have : (z : ZMod (2 ^ e)) - half = 0 := by simpa [half] using hz0
            exact sub_eq_zero.mp this
        by_cases h2a : (2 : ℤ) ∣ a
        · have h2b_ndvd : ¬ (2 : ℤ) ∣ b := by
            intro h2b
            have : (2 : ℤ) ∣ (t.val : ℤ) := by rw [← hab_sum]; exact dvd_add h2a h2b
            have : 2 ∣ t.val := Int.ofNat_dvd.mp this
            omega
          have hcop : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) b := by
            rw [Nat.cast_pow]; exact (h2_int.coprime_iff_not_dvd.mpr h2b_ndvd).pow_left
          have ha_dvd : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ a := hcop.dvd_of_dvd_mul_right hdvd_ab
          have hm_dvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (t.val : ℤ) - t₀.val := by
            rw [ha]
            have hpow2 : ((2 ^ (e - 1) : ℕ) : ℤ) = 2 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
              have : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
                have h1 : e - 1 = 1 + (e - 2) := by omega
                conv_lhs => rw [h1, pow_add]; norm_num
              exact_mod_cast this
            rw [hpow2]; exact mul_dvd_mul_left 2 ha_dvd
          rcases h_half_eq _ hm_dvd with h0 | hh
          · have : t - t₀ = 0 := by simpa [ZMod.natCast_zmod_val] using h0
            simp [sub_eq_zero.mp this]
          · have : t - t₀ = half := by simpa [ZMod.natCast_zmod_val] using hh
            have : t = t₀ + half := by linear_combination this
            simp [this]
        · have hcop : IsCoprime ((2 ^ (e - 2) : ℕ) : ℤ) a := by
            rw [Nat.cast_pow]; exact (h2_int.coprime_iff_not_dvd.mpr h2a).pow_left
          have hb_dvd : ((2 ^ (e - 2) : ℕ) : ℤ) ∣ b := hcop.dvd_of_dvd_mul_left hdvd_ab
          have hp_dvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ (t.val : ℤ) + t₀.val := by
            rw [hb]
            have hpow2 : ((2 ^ (e - 1) : ℕ) : ℤ) = 2 * ((2 ^ (e - 2) : ℕ) : ℤ) := by
              have : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
                have h1 : e - 1 = 1 + (e - 2) := by omega
                conv_lhs => rw [h1, pow_add]; norm_num
              exact_mod_cast this
            rw [hpow2]; exact mul_dvd_mul_left 2 hb_dvd
          rcases h_half_eq _ hp_dvd with h0 | hh
          · have : t + t₀ = 0 := by simpa [ZMod.natCast_zmod_val] using h0
            simp [eq_neg_of_add_eq_zero_left this]
          · have : t + t₀ = half := by simpa [ZMod.natCast_zmod_val] using hh
            have : t = -t₀ + half := by linear_combination this
            simp [this]
      calc S.card ≤ ({t₀, t₀ + half, -t₀, -t₀ + half} : Finset (ZMod (2 ^ e))).card :=
            Finset.card_le_card hsub
        _ ≤ 4 := by
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right (Finset.card_le_two) 1
  · change S.card ≤ 4
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private noncomputable def rhoSum (d N : ℕ) : ℕ :=
  ∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N), rootCount d (N / g ^ 2)

private lemma rhoSum_mul {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    rhoSum d (a * b) = rhoSum d a * rhoSum d b := by
  classical
  unfold rhoSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let Sa := a.divisors.filter (fun g => g ^ 2 ∣ a)
  let Sb := b.divisors.filter (fun g => g ^ 2 ∣ b)
  let Sab := (a * b).divisors.filter (fun g => g ^ 2 ∣ a * b)
  refine (Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 * p.2) (fun g => (Nat.gcd g a, Nat.gcd g b))
    ?_ ?_ ?_ ?_ ?_).symm
  · intro ⟨g₁, g₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hg1 : g₁ ^ 2 ∣ a := (Finset.mem_filter.mp h1).2
    have hg2 : g₂ ^ 2 ∣ b := (Finset.mem_filter.mp h2).2
    have hmul : (g₁ * g₂) ^ 2 ∣ a * b := by
      rw [mul_pow]; exact mul_dvd_mul hg1 hg2
    have hdvd : g₁ * g₂ ∣ a * b := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hmul
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos ha hb).ne'⟩, hmul⟩
  · intro g hg
    obtain ⟨hgd, hg2⟩ := Finset.mem_filter.mp hg
    have hg_dvd : g ∣ a * b := (Nat.mem_divisors.mp hgd).1
    have h1_sq : (Nat.gcd g a) ^ 2 ∣ a := by
      have hga_cop : Nat.Coprime ((Nat.gcd g a) ^ 2) b :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).pow_left 2
      have hdiv_ab : (Nat.gcd g a) ^ 2 ∣ a * b :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left g a) 2) hg2
      exact hga_cop.dvd_of_dvd_mul_right hdiv_ab
    have h2_sq : (Nat.gcd g b) ^ 2 ∣ b := by
      have hgb_cop : Nat.Coprime ((Nat.gcd g b) ^ 2) a :=
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right g b)).pow_left 2
      have hdiv_ab : (Nat.gcd g b) ^ 2 ∣ a * b :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left g b) 2) hg2
      exact hgb_cop.dvd_of_dvd_mul_left hdiv_ab
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right g a, ha.ne'⟩, h1_sq⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right g b, hb.ne'⟩, h2_sq⟩⟩
  · intro ⟨g₁, g₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hg1 : g₁ ∣ a := (Nat.mem_divisors.mp (Finset.mem_filter.mp h1).1).1
    have hg2 : g₂ ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp h2).1).1
    have hc1 : Nat.Coprime g₂ a := hcop.symm.coprime_dvd_left hg2
    have hc2 : Nat.Coprime g₁ b := hcop.coprime_dvd_left hg1
    ext
    · dsimp only
      rw [Nat.Coprime.gcd_mul_right_cancel g₁ hc1, Nat.gcd_eq_left hg1]
    · dsimp only
      rw [Nat.Coprime.gcd_mul_left_cancel g₂ hc2, Nat.gcd_eq_left hg2]
  · intro g hg
    have hg_dvd : g ∣ a * b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    have hcop_g : Nat.Coprime (Nat.gcd g a) (Nat.gcd g b) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right g a) |>.coprime_dvd_right (Nat.gcd_dvd_right g b)
    rw [← Nat.Coprime.gcd_mul g hcop, Nat.gcd_eq_left hg_dvd]
  · intro ⟨g₁, g₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hg1 : g₁ ^ 2 ∣ a := (Finset.mem_filter.mp h1).2
    have hg2 : g₂ ^ 2 ∣ b := (Finset.mem_filter.mp h2).2
    have hdiv_eq : a * b / (g₁ * g₂) ^ 2 = (a / g₁ ^ 2) * (b / g₂ ^ 2) := by
      have hg1_pos : 0 < g₁ ^ 2 := Nat.pos_of_dvd_of_pos hg1 ha
      have hg2_pos : 0 < g₂ ^ 2 := Nat.pos_of_dvd_of_pos hg2 hb
      have hmul_pos : 0 < (g₁ * g₂) ^ 2 := by rw [mul_pow]; exact Nat.mul_pos hg1_pos hg2_pos
      apply Nat.eq_of_mul_eq_mul_left hmul_pos
      have h1' : g₁ ^ 2 * (a / g₁ ^ 2) = a := Nat.mul_div_cancel' hg1
      have h2' : g₂ ^ 2 * (b / g₂ ^ 2) = b := Nat.mul_div_cancel' hg2
      have h12 : (g₁ * g₂) ^ 2 ∣ a * b := by rw [mul_pow]; exact mul_dvd_mul hg1 hg2
      rw [Nat.mul_div_cancel' h12]
      calc a * b = (g₁ ^ 2 * (a / g₁ ^ 2)) * (g₂ ^ 2 * (b / g₂ ^ 2)) := by rw [h1', h2']
        _ = (g₁ * g₂) ^ 2 * ((a / g₁ ^ 2) * (b / g₂ ^ 2)) := by ring
    have ha'_pos : 0 < a / g₁ ^ 2 := Nat.div_pos (Nat.le_of_dvd ha hg1) (Nat.pos_of_dvd_of_pos hg1 ha)
    have hb'_pos : 0 < b / g₂ ^ 2 := Nat.div_pos (Nat.le_of_dvd hb hg2) (Nat.pos_of_dvd_of_pos hg2 hb)
    have hcop' : Nat.Coprime (a / g₁ ^ 2) (b / g₂ ^ 2) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hg1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hg2)
    rw [hdiv_eq, rootCount_mul ha'_pos hb'_pos hcop']

private lemma rhoSum_prime_pow_eq {d p e : ℕ} (hp : p.Prime) :
    rhoSum d (p ^ e) = ∑ k ∈ Finset.range (e / 2 + 1), rootCount d (p ^ (e - 2 * k)) := by
  classical
  unfold rhoSum
  refine Finset.sum_nbij' (fun g => g.factorization p) (fun k => p ^ k) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgd, hg2⟩ := Finset.mem_filter.mp hg
    have hg_dvd : g ∣ p ^ e := (Nat.mem_divisors.mp hgd).1
    obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have h2k : 2 * k ≤ e := by
      have : p ^ (2 * k) ∣ p ^ e := by simpa [← pow_mul, mul_comm] using hg2
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
    rw [Finset.mem_range]; simp [hp.factorization_pow]; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have h2k : 2 * k ≤ e := by omega
    have hg2 : (p ^ k) ^ 2 ∣ p ^ e := by
      rw [← pow_mul, mul_comm]; exact Nat.pow_dvd_pow p h2k
    have hgd : p ^ k ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgd, (pow_pos hp.pos e).ne'⟩, hg2⟩
  · intro g hg
    have hg_dvd : g ∣ p ^ e := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    simp [hp.factorization_pow]
  · intro k _
    simp [hp.factorization_pow]
  · intro g hg
    have hg_dvd : g ∣ p ^ e := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have hg2 : (p ^ k) ^ 2 ∣ p ^ e := (Finset.mem_filter.mp hg).2
    have h2k : 2 * k ≤ e := by
      have : p ^ (2 * k) ∣ p ^ e := by simpa [← pow_mul, mul_comm] using hg2
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
    simp only [hp.factorization_pow, Finsupp.single_eq_same]
    rw [← pow_mul, mul_comm k 2, Nat.pow_div h2k hp.pos]

private lemma rhoSum_odd_prime_pow_le {d p e : ℕ} (hsq : Squarefree d)
    (hp : p.Prime) (hp2 : p ≠ 2) : rhoSum d (p ^ e) ≤ e + 1 := by
  rw [rhoSum_prime_pow_eq hp]
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, Finset.sum_range_succ]
    have hlast : rootCount d (p ^ (m + m - 2 * m)) = 1 := by
      have : m + m - 2 * m = 0 := by omega
      rw [this, pow_zero, rootCount_one]
    have hrest : ∑ k ∈ Finset.range m, rootCount d (p ^ (m + m - 2 * k)) ≤ ∑ _k ∈ Finset.range m, 2 :=
      Finset.sum_le_sum fun _ _ => rootCount_odd_prime_pow_le hsq hp hp2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrest
    omega
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hrest : ∑ k ∈ Finset.range (m + 1), rootCount d (p ^ (2 * m + 1 - 2 * k)) ≤
        ∑ _k ∈ Finset.range (m + 1), 2 :=
      Finset.sum_le_sum fun _ _ => rootCount_odd_prime_pow_le hsq hp hp2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrest
    omega

private lemma rhoSum_two_pow_le {d e : ℕ} (hsq : Squarefree d) :
    rhoSum d (2 ^ e) ≤ 2 * (e + 1) := by
  rw [rhoSum_prime_pow_eq Nat.prime_two]
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, Finset.sum_range_succ]
    have hlast : rootCount d (2 ^ (m + m - 2 * m)) = 1 := by
      have : m + m - 2 * m = 0 := by omega
      rw [this, pow_zero, rootCount_one]
    have hrest : ∑ k ∈ Finset.range m, rootCount d (2 ^ (m + m - 2 * k)) ≤ ∑ _k ∈ Finset.range m, 4 :=
      Finset.sum_le_sum fun _ _ => rootCount_two_pow_le hsq
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrest
    omega
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hrest : ∑ k ∈ Finset.range (m + 1), rootCount d (2 ^ (2 * m + 1 - 2 * k)) ≤
        ∑ _k ∈ Finset.range (m + 1), 4 :=
      Finset.sum_le_sum fun _ _ => rootCount_two_pow_le hsq
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrest
    omega

private lemma rhoSum_le_two_mul_divisors {d N : ℕ} (hsq : Squarefree d) (hN : 0 < N) :
    rhoSum d N ≤ 2 * N.divisors.card := by
  have hfac : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne'
  have hprod_eq : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      rhoSum d (∏ p ∈ S, p ^ (N.factorization p)) =
        ∏ p ∈ S, rhoSum d (p ^ (N.factorization p)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      unfold rhoSum
      have : (1 : ℕ).divisors.filter (fun g => g ^ 2 ∣ 1) = {1} := by decide
      rw [this, Finset.sum_singleton]
      exact rootCount_one d
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hp_pr : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hpos1 : 0 < p ^ (N.factorization p) := pow_pos hp_pr.pos _
      have hpos2 : 0 < ∏ q ∈ s, q ^ (N.factorization q) :=
        Finset.prod_pos fun q hq => pow_pos (hs_pr q hq).pos _
      have hcop : Nat.Coprime (p ^ (N.factorization p)) (∏ q ∈ s, q ^ (N.factorization q)) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        exact ((Nat.coprime_primes hp_pr (hs_pr q hq)).mpr hne).pow _ _
      rw [rhoSum_mul hpos1 hpos2 hcop, ih hs_pr]
  have hS_pr : ∀ p ∈ N.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [← hfac, hprod_eq N.primeFactors hS_pr, hfac, Nat.card_divisors hN.ne']
  have hle : ∏ p ∈ N.primeFactors, rhoSum d (p ^ (N.factorization p)) ≤
      ∏ p ∈ N.primeFactors, ((if p = 2 then 2 else 1) * (N.factorization p + 1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    split_ifs with h2
    · subst h2; exact rhoSum_two_pow_le hsq
    · rw [one_mul]; exact rhoSum_odd_prime_pow_le hsq hp_pr h2
  rw [Finset.prod_mul_distrib] at hle
  have htwo : ∏ p ∈ N.primeFactors, (if p = 2 then 2 else 1) ≤ 2 := by
    by_cases h2 : 2 ∈ N.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2, if_pos rfl]
      have h1 : ∏ p ∈ N.primeFactors.erase 2, (if p = 2 then 2 else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (Finset.mem_erase.mp hp).1
      rw [h1, mul_one]
    · have h1 : ∏ p ∈ N.primeFactors, (if p = 2 then 2 else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (fun (h : p = 2) => h2 (h ▸ hp))
      rw [h1]; decide
  exact hle.trans (Nat.mul_le_mul_right _ htwo)

private lemma prim_card_le {d M : ℕ} (hd : 0 < d) (hM : 0 < M) (P : Finset (ℤ × ℤ))
    (hP_eq : ∀ v ∈ P, v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 = (M : ℤ))
    (hP_prim : ∀ v ∈ P, Nat.gcd v.1.natAbs v.2.natAbs = 1) :
    P.card ≤ 4 * rootCount d M := by
  classical
  haveI : NeZero M := ⟨hM.ne'⟩
  rw [rootCount_eq hM]
  let R := Finset.univ.filter fun t : ZMod M => t ^ 2 + (d : ZMod M) = 0
  let fiber : ZMod M → Finset (ℤ × ℤ) := fun t =>
    P.filter fun v => (v.1 : ZMod M) = t * (v.2 : ZMod M)
  have hcov : P ⊆ R.biUnion fiber := by
    intro v hv
    have heq := hP_eq v hv
    have hgcd := hP_prim v hv
    -- Show `Nat.Coprime v.2.natAbs M`
    have hcop_y : Nat.Coprime v.2.natAbs M := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpy : p ∣ v.2.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpyZ : (p : ℤ) ∣ v.2 := Int.ofNat_dvd_left.mpr hpy
      have hpMZ : (p : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr hpM
      have hpx2 : (p : ℤ) ∣ v.1 ^ 2 := by
        have h1 : (p : ℤ) ∣ (d : ℤ) * v.2 ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hpyZ (by decide : 2 ≠ 0)) _
        have : v.1 ^ 2 = (M : ℤ) - (d : ℤ) * v.2 ^ 2 := by linarith
        rw [this]; exact dvd_sub hpMZ h1
      have hpx : p ∣ v.1.natAbs := by
        have : p ∣ v.1.natAbs ^ 2 := by
          have := Int.ofNat_dvd_left.mp hpx2
          simpa [Int.natAbs_pow] using this
        exact hp.dvd_of_dvd_pow this
      have : p ∣ Nat.gcd v.1.natAbs v.2.natAbs := Nat.dvd_gcd hpx hpy
      rw [hgcd] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    -- Invert `v.2` in `ZMod M`
    have hunit : IsUnit (v.2 : ZMod M) := by
      have hu : IsUnit ((v.2.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_y
      rcases Int.natAbs_eq v.2 with hpos | hneg
      · rwa [hpos, Int.cast_natCast]
      · rw [hneg, Int.cast_neg, Int.cast_natCast]
        exact hu.neg
    obtain ⟨u, hu⟩ := hunit
    let t : ZMod M := (v.1 : ZMod M) * (u⁻¹ : (ZMod M)ˣ)
    have hty : t * (v.2 : ZMod M) = (v.1 : ZMod M) := by
      dsimp only [t]; rw [mul_assoc, ← hu]; simp
    have hroot : t ^ 2 + (d : ZMod M) = 0 := by
      have hcast : (v.1 : ZMod M) ^ 2 + (d : ZMod M) * (v.2 : ZMod M) ^ 2 = 0 := by
        have := congrArg (fun z : ℤ => (z : ZMod M)) heq
        simpa [ZMod.natCast_self] using this
      have hmul : (t ^ 2 + (d : ZMod M)) * (v.2 : ZMod M) ^ 2 = 0 := by
        have : (t ^ 2 + (d : ZMod M)) * (v.2 : ZMod M) ^ 2 =
            (t * (v.2 : ZMod M)) ^ 2 + (d : ZMod M) * (v.2 : ZMod M) ^ 2 := by ring
        rw [this, hty, hcast]
      have := congrArg (· * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2) hmul
      have hinv : (v.2 : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        rw [← hu]; simp
      have hlhs : (t ^ 2 + (d : ZMod M)) * (v.2 : ZMod M) ^ 2 * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2 =
          t ^ 2 + (d : ZMod M) := by
        calc (t ^ 2 + (d : ZMod M)) * (v.2 : ZMod M) ^ 2 * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) ^ 2
            = (t ^ 2 + (d : ZMod M)) * ((v.2 : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) ^ 2 := by ring
          _ = t ^ 2 + (d : ZMod M) := by rw [hinv]; ring
      simpa [hlhs] using this
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hroot⟩,
      Finset.mem_filter.mpr ⟨hv, hty.symm⟩⟩
  have hfiber_le : ∀ t ∈ R, (fiber t).card ≤ 4 := by
    intro t _
    by_cases hne : (fiber t).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨hv₀P, hv₀t⟩ := Finset.mem_filter.mp hv₀
      have heq0 := hP_eq v₀ hv₀P
      let units : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
      let phi : ℤ × ℤ → ℤ × ℤ := fun p =>
        (p.1 * v₀.1 - (d : ℤ) * p.2 * v₀.2, p.1 * v₀.2 + p.2 * v₀.1)
      have hsub : fiber t ⊆ units.image phi := by
        intro v hv
        obtain ⟨hvP, hvt⟩ := Finset.mem_filter.mp hv
        have heq := hP_eq v hvP
        have hcross_zero : ((v₀.1 * v.2 - v.1 * v₀.2 : ℤ) : ZMod M) = 0 := by
          push_cast; rw [hv₀t, hvt]; ring
        have hcross_dvd : (M : ℤ) ∣ v₀.1 * v.2 - v.1 * v₀.2 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcross_zero
        obtain ⟨B, hB⟩ := hcross_dvd
        have hbrah : (M : ℤ) ^ 2 = (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2) ^ 2 +
            (d : ℤ) * (v₀.1 * v.2 - v.1 * v₀.2) ^ 2 := by
          calc (M : ℤ) ^ 2 = (v₀.1 ^ 2 + (d : ℤ) * v₀.2 ^ 2) * (v.1 ^ 2 + (d : ℤ) * v.2 ^ 2) := by
                rw [heq0, heq]; ring
            _ = _ := by ring
        have hdot_sq_dvd : (M : ℤ) ^ 2 ∣ (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2) ^ 2 := by
          refine ⟨1 - (d : ℤ) * B ^ 2, ?_⟩
          rw [hB] at hbrah; linarith
        have hdot_dvd : (M : ℤ) ∣ v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2 := by
          have h1 : M ^ 2 ∣ (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2).natAbs ^ 2 := by
            have := Int.natAbs_dvd_natAbs.mpr hdot_sq_dvd
            simpa [Int.natAbs_pow] using this
          have h2 : M ∣ (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2).natAbs :=
            (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h1
          exact Int.ofNat_dvd_left.mpr h2
        obtain ⟨A, hA⟩ := hdot_dvd
        have hAB : A ^ 2 + (d : ℤ) * B ^ 2 = 1 := by
          have hM2 : (0 : ℤ) < (M : ℤ) ^ 2 := by positivity
          have : (M : ℤ) ^ 2 * (A ^ 2 + (d : ℤ) * B ^ 2) = (M : ℤ) ^ 2 * 1 := by
            rw [hA, hB] at hbrah; linarith
          exact mul_left_cancel₀ hM2.ne' this
        have hAB_mem : (A, B) ∈ units := by
          have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          have hB2_le : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg B]
          have hA2_le : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg B]
          have hA_range : A = -1 ∨ A = 0 ∨ A = 1 := by
            have : -1 ≤ A ∧ A ≤ 1 := ⟨by nlinarith, by nlinarith⟩
            omega
          have hB_range : B = -1 ∨ B = 0 ∨ B = 1 := by
            have : -1 ≤ B ∧ B ≤ 1 := ⟨by nlinarith, by nlinarith⟩
            omega
          rcases hA_range with rfl | rfl | rfl <;> rcases hB_range with rfl | rfl | rfl <;>
            simp [units] <;> nlinarith
        refine Finset.mem_image.mpr ⟨(A, B), hAB_mem, ?_⟩
        have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
        ext
        · dsimp only [phi]
          apply mul_left_cancel₀ hM_ne
          calc (M : ℤ) * (A * v₀.1 - (d : ℤ) * B * v₀.2)
              = ((M : ℤ) * A) * v₀.1 - (d : ℤ) * ((M : ℤ) * B) * v₀.2 := by ring
            _ = (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2) * v₀.1 -
                  (d : ℤ) * (v₀.1 * v.2 - v.1 * v₀.2) * v₀.2 := by rw [← hA, ← hB]
            _ = (v₀.1 ^ 2 + (d : ℤ) * v₀.2 ^ 2) * v.1 := by ring
            _ = (M : ℤ) * v.1 := by rw [heq0]
        · dsimp only [phi]
          apply mul_left_cancel₀ hM_ne
          calc (M : ℤ) * (A * v₀.2 + B * v₀.1)
              = ((M : ℤ) * A) * v₀.2 + ((M : ℤ) * B) * v₀.1 := by ring
            _ = (v₀.1 * v.1 + (d : ℤ) * v₀.2 * v.2) * v₀.2 +
                  (v₀.1 * v.2 - v.1 * v₀.2) * v₀.1 := by rw [← hA, ← hB]
            _ = (v₀.1 ^ 2 + (d : ℤ) * v₀.2 ^ 2) * v.2 := by ring
            _ = (M : ℤ) * v.2 := by rw [heq0]
      have hunits_le : units.card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right Finset.card_le_two 1
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hunits_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc P.card ≤ (R.biUnion fiber).card := Finset.card_le_card hcov
    _ ≤ ∑ t ∈ R, (fiber t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ R, 4 := Finset.sum_le_sum hfiber_le
    _ = 4 * R.card := by simp [mul_comm]

end OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro d hd hsq r hr V hV
  let N : ℕ := r.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hr.ne'
  have hr_eq : (N : ℤ) = r := Int.natAbs_of_nonneg hr.le
  let G := N.divisors.filter fun g => g ^ 2 ∣ N
  let slice : ℕ → Finset (ℤ × ℤ) := fun g =>
    V.filter fun v => Nat.gcd v.1.natAbs v.2.natAbs = g
  have hV_cov : V ⊆ G.biUnion slice := by
    intro v hv
    let g := Nat.gcd v.1.natAbs v.2.natAbs
    have hveq : v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 = (N : ℤ) := (hV v hv).trans hr_eq.symm
    have hg1 : (g : ℤ) ∣ v.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hg2 : (g : ℤ) ∣ v.2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hg2_dvd : g ^ 2 ∣ N := by
      have h1 : (g : ℤ) ^ 2 ∣ v.1 ^ 2 := pow_dvd_pow_of_dvd hg1 2
      have h2 : (g : ℤ) ^ 2 ∣ (d : ℤ) * v.2 ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg2 2) _
      have h3 : ((g ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := by
        rw [Nat.cast_pow, ← hveq]; exact dvd_add h1 h2
      exact Int.ofNat_dvd.mp h3
    have hg_dvd : g ∣ N := dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hg2_dvd
    exact Finset.mem_biUnion.mpr ⟨g,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, hN_pos.ne'⟩, hg2_dvd⟩,
      Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hslice_le : ∀ g ∈ G, (slice g).card ≤
      4 * OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.rootCount d (N / g ^ 2) := by
    intro g hg
    have hg2_dvd : g ^ 2 ∣ N := (Finset.mem_filter.mp hg).2
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 hN_pos
    have hM_pos : 0 < N / g ^ 2 := Nat.div_pos (Nat.le_of_dvd hN_pos hg2_dvd) (pow_pos hg_pos 2)
    let P := (slice g).image fun v => (v.1 / (g : ℤ), v.2 / (g : ℤ))
    have hinj : Set.InjOn (fun v : ℤ × ℤ => (v.1 / (g : ℤ), v.2 / (g : ℤ))) (slice g : Set (ℤ × ℤ)) := by
      intro u hu w hw heq
      have hug : Nat.gcd u.1.natAbs u.2.natAbs = g := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hwg : Nat.gcd w.1.natAbs w.2.natAbs = g := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have hu1 : (g : ℤ) ∣ u.1 := Int.ofNat_dvd_left.mpr (hug ▸ Nat.gcd_dvd_left _ _)
      have hu2 : (g : ℤ) ∣ u.2 := Int.ofNat_dvd_left.mpr (hug ▸ Nat.gcd_dvd_right _ _)
      have hw1 : (g : ℤ) ∣ w.1 := Int.ofNat_dvd_left.mpr (hwg ▸ Nat.gcd_dvd_left _ _)
      have hw2 : (g : ℤ) ∣ w.2 := Int.ofNat_dvd_left.mpr (hwg ▸ Nat.gcd_dvd_right _ _)
      have heq1 : u.1 / (g : ℤ) = w.1 / (g : ℤ) := congrArg Prod.fst heq
      have heq2 : u.2 / (g : ℤ) = w.2 / (g : ℤ) := congrArg Prod.snd heq
      ext
      · rw [← Int.mul_ediv_cancel' hu1, ← Int.mul_ediv_cancel' hw1, heq1]
      · rw [← Int.mul_ediv_cancel' hu2, ← Int.mul_ediv_cancel' hw2, heq2]
    have hcard_eq : (slice g).card = P.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    apply OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.prim_card_le hd hM_pos P
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hvV, hvg⟩ := Finset.mem_filter.mp hv
      have hveq : v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 = (N : ℤ) := (hV v hvV).trans hr_eq.symm
      have hv1 : (g : ℤ) ∣ v.1 := Int.ofNat_dvd_left.mpr (hvg ▸ Nat.gcd_dvd_left _ _)
      have hv2 : (g : ℤ) ∣ v.2 := Int.ofNat_dvd_left.mpr (hvg ▸ Nat.gcd_dvd_right _ _)
      have hg2_ne : ((g ^ 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hg_pos 2).ne'
      apply mul_left_cancel₀ hg2_ne
      have hmul_N : ((g ^ 2 : ℕ) : ℤ) * ((N / g ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hg2_dvd
      rw [hmul_N, ← hveq, Nat.cast_pow]
      have c1 : (g : ℤ) * (v.1 / (g : ℤ)) = v.1 := Int.mul_ediv_cancel' hv1
      have c2 : (g : ℤ) * (v.2 / (g : ℤ)) = v.2 := Int.mul_ediv_cancel' hv2
      calc (g : ℤ) ^ 2 * ((v.1 / (g : ℤ)) ^ 2 + (d : ℤ) * (v.2 / (g : ℤ)) ^ 2)
          = ((g : ℤ) * (v.1 / (g : ℤ))) ^ 2 + (d : ℤ) * ((g : ℤ) * (v.2 / (g : ℤ))) ^ 2 := by ring
        _ = v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 := by rw [c1, c2]
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hvg⟩ := Finset.mem_filter.mp hv
      have hv1 : (g : ℤ) ∣ v.1 := Int.ofNat_dvd_left.mpr (hvg ▸ Nat.gcd_dvd_left _ _)
      have hv2 : (g : ℤ) ∣ v.2 := Int.ofNat_dvd_left.mpr (hvg ▸ Nat.gcd_dvd_right _ _)
      have h1 : g * (v.1 / (g : ℤ)).natAbs = v.1.natAbs := by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' hv1)
        simpa [Int.natAbs_mul] using this
      have h2 : g * (v.2 / (g : ℤ)).natAbs = v.2.natAbs := by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' hv2)
        simpa [Int.natAbs_mul] using this
      have hmul : g * Nat.gcd (v.1 / (g : ℤ)).natAbs (v.2 / (g : ℤ)).natAbs = g * 1 := by
        rw [← Nat.gcd_mul_left, h1, h2, hvg, mul_one]
      exact Nat.mul_left_cancel hg_pos hmul
  have hsum : V.card ≤ 4 * OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.rhoSum d N := by
    calc V.card ≤ (G.biUnion slice).card := Finset.card_le_card hV_cov
      _ ≤ ∑ g ∈ G, (slice g).card := Finset.card_biUnion_le
      _ ≤ ∑ g ∈ G, 4 * OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.rootCount d (N / g ^ 2) :=
          Finset.sum_le_sum hslice_le
      _ = 4 * OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.rhoSum d N := by
          rw [← Finset.mul_sum]; rfl
  have hrho := OMA.P_Erdos89_R1_H2_R1_H1_R1_H2_R1_H1.rhoSum_le_two_mul_divisors hsq hN_pos
  change V.card ≤ 8 * N.divisors.card
  omega
