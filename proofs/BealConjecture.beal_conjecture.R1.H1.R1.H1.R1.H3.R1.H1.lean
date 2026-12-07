import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H3.R1.H1:
Full p-th cyclotomic descent over Z with super-Taylor congruence, 2 * p | q - 1 on
cofactor primes, and 2-adic / mod-8 obstructions for a ^ p + b ^ p = c ^ 3.
-/

namespace BealR1H1R1H1R1H3R1H1

private lemma exists_cube_of_mul_eq_cube_int {x y z : ℤ}
    (hcop : IsCoprime x y) (hmul : x * y = z ^ 3) :
    ∃ s t : ℤ, x = s ^ 3 ∧ y = t ^ 3 := by
  have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  obtain ⟨a, ha⟩ := exists_associated_pow_of_associated_pow_mul hcop
    (show Associated (z ^ 3) (x * y) by rw [hmul])
  obtain ⟨b, hb⟩ := exists_associated_pow_of_associated_pow_mul hcop.symm
    (show Associated (z ^ 3) (y * x) by rw [mul_comm, hmul])
  obtain ⟨ua, hua⟩ := ha
  obtain ⟨ub, hub⟩ := hb
  have ha' : ∃ a' : ℤ, x = a' ^ 3 := by
    rcases Int.units_eq_one_or ua with rfl | rfl
    · exact ⟨a, by simpa using hua.symm⟩
    · refine ⟨-a, ?_⟩; rw [hodd3.neg_pow, ← hua]; simp
  have hb' : ∃ b' : ℤ, y = b' ^ 3 := by
    rcases Int.units_eq_one_or ub with rfl | rfl
    · exact ⟨b, by simpa using hub.symm⟩
    · refine ⟨-b, ?_⟩; rw [hodd3.neg_pow, ← hub]; simp
  exact ⟨ha'.choose, hb'.choose, ha'.choose_spec, hb'.choose_spec⟩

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

private lemma cofactor_full_int {p : ℕ} (hodd : Odd p) (hp2 : 2 ≤ p) (a b : ℤ) :
    ∃ φ : ℤ, a ^ p + b ^ p = (a + b) * φ ∧
      (a + b) ∣ φ - (p : ℤ) * a ^ (p - 1) ∧
      ((p : ℤ) ∣ a + b → (a + b) * (p : ℤ) ∣ φ - (p : ℤ) * a ^ (p - 1)) := by
  let S : ℤ := a + b
  let φ : ℤ := ∑ i ∈ Finset.range p, (-b) ^ i * a ^ (p - 1 - i)
  refine ⟨φ, ?_, ?_, ?_⟩
  · have h := geom_sum₂_mul (-b) a p
    rw [Odd.neg_pow hodd b] at h
    dsimp only [φ]
    linear_combination h
  · have hsum : φ - (p : ℤ) * a ^ (p - 1) =
        ∑ i ∈ Finset.range p, ((-b) ^ i * a ^ (p - 1 - i) - a ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : a ^ (p - 1) = a ^ i * a ^ (p - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← sub_mul]
    have h1 : (-b) - a ∣ (-b) ^ i - a ^ i := sub_dvd_pow_sub_pow _ _ _
    have h2 : a + b ∣ (-b) - a := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_right (h2.trans h1) _
  · intro hpab
    have hnb : -b = a - S := by dsimp only [S]; ring
    have hterm : ∀ i ∈ Finset.range p,
        S ^ 2 ∣ (-b) ^ i * a ^ (p - 1 - i) - a ^ (p - 1) + (i : ℤ) * S * a ^ (p - 2) := by
      intro i hi
      have hi' : i < p := Finset.mem_range.mp hi
      cases i with
      | zero => simp
      | succ k =>
        rw [hnb]
        have h1 := pow_sub_taylor a S k
        have h2 := Dvd.dvd.mul_right h1 (a ^ (p - 1 - (k + 1)))
        have hexp1 : a ^ (k + 1) * a ^ (p - 1 - (k + 1)) = a ^ (p - 1) := by
          rw [← pow_add]; congr 1; omega
        have hexp2 : a ^ k * a ^ (p - 1 - (k + 1)) = a ^ (p - 2) := by
          rw [← pow_add]; congr 1; omega
        have hrew : ((a - S) ^ (k + 1) - a ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * S * a ^ k) *
              a ^ (p - 1 - (k + 1)) =
            (a - S) ^ (k + 1) * a ^ (p - 1 - (k + 1)) - a ^ (p - 1) +
              ((k + 1 : ℕ) : ℤ) * S * a ^ (p - 2) := by
          linear_combination -hexp1 + ((k + 1 : ℕ) : ℤ) * S * hexp2
        rwa [hrew] at h2
    have hsum_dvd : S ^ 2 ∣ ∑ i ∈ Finset.range p,
        ((-b) ^ i * a ^ (p - 1 - i) - a ^ (p - 1) + (i : ℤ) * S * a ^ (p - 2)) :=
      Finset.dvd_sum hterm
    have hsum_eq : (∑ i ∈ Finset.range p,
          ((-b) ^ i * a ^ (p - 1 - i) - a ^ (p - 1) + (i : ℤ) * S * a ^ (p - 2))) =
        (φ - (p : ℤ) * a ^ (p - 1)) + (∑ i ∈ Finset.range p, (i : ℤ)) * S * a ^ (p - 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsum_eq] at hsum_dvd
    have hSp_S2 : S * (p : ℤ) ∣ S ^ 2 := by
      obtain ⟨k, hk⟩ := hpab
      refine ⟨k, ?_⟩
      change S ^ 2 = S * (p : ℤ) * k
      rw [sq]
      linear_combination S * hk
    have hSp_sum := dvd_trans hSp_S2 hsum_dvd
    have hp_tri : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
      obtain ⟨m, hm⟩ := hodd
      have h2 := Finset.sum_range_id_mul_two p
      have hpm : p * (p - 1) = (p * m) * 2 := by rw [hm]; simp only [Nat.add_sub_cancel]; ring
      have hnat : ∑ i ∈ Finset.range p, i = p * m := by omega
      refine ⟨(m : ℤ), ?_⟩
      rw [← Nat.cast_sum, hnat]; push_cast; rfl
    have hSp_tri : S * (p : ℤ) ∣ (∑ i ∈ Finset.range p, (i : ℤ)) * S * a ^ (p - 2) := by
      obtain ⟨k, hk⟩ := hp_tri
      refine ⟨k * a ^ (p - 2), ?_⟩
      rw [hk]; ring
    have hfin := dvd_sub hSp_sum hSp_tri
    rwa [add_sub_cancel_right] at hfin

private lemma cofactor_pos_of_ne {p : ℕ} (hodd : Odd p) {a b φ : ℤ}
    (hab_ne : a + b ≠ 0) (hmul : a ^ p + b ^ p = (a + b) * φ) : 0 < φ := by
  have hmono : StrictMono (fun x : ℤ => x ^ p) := hodd.strictMono_pow
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have ha_lt : a < -b := by linarith
    have hp_lt : a ^ p < (-b) ^ p := hmono ha_lt
    rw [hodd.neg_pow] at hp_lt
    have hsum_neg : a ^ p + b ^ p < 0 := by linarith
    nlinarith
  · have ha_gt : -b < a := by linarith
    have hp_gt : (-b) ^ p < a ^ p := hmono ha_gt
    rw [hodd.neg_pow] at hp_gt
    have hsum_pos : 0 < a ^ p + b ^ p := by linarith
    nlinarith

private lemma odd_pow_int_mod2 {z : ℤ} (hz : z % 2 = 1) (n : ℕ) : z ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hz]; decide

private lemma odd_pow_even_mod_eight_int {a : ℤ} {e : ℕ} (ha : a % 2 = 1) (he : Even e) :
    a ^ e % 8 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have ha2 : a ^ 2 % 8 = 1 := by
    have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hsq : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by simp [sq, Int.mul_emod]
    rw [hsq]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  rw [show k + k = 2 * k by omega, pow_mul]
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Int.mul_emod, ih, ha2]; decide

private lemma odd_cube_mod_eight_int {t : ℤ} (ht : t % 2 = 1) : t ^ 3 % 8 = t % 8 := by
  have ht2 : t ^ 2 % 8 = 1 := odd_pow_even_mod_eight_int ht ⟨1, rfl⟩
  have h3 : t ^ 3 = t ^ 2 * t := by ring
  rw [h3, Int.mul_emod, ht2, one_mul, Int.emod_emod]

private lemma cofactor_odd_of_both_odd {p : ℕ} (hodd : Odd p) {a b φ : ℤ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hdvd : (a + b) ∣ φ - (p : ℤ) * a ^ (p - 1)) :
    φ % 2 = 1 := by
  have h2ab : (2 : ℤ) ∣ a + b := Int.dvd_of_emod_eq_zero (by omega)
  have h2sub : (2 : ℤ) ∣ φ - (p : ℤ) * a ^ (p - 1) := dvd_trans h2ab hdvd
  obtain ⟨k, hk⟩ := h2sub
  have ha_pow : a ^ (p - 1) % 2 = 1 := odd_pow_int_mod2 ha (p - 1)
  have hp_mod : (p : ℤ) % 2 = 1 := by
    obtain ⟨m, hm⟩ := hodd; omega
  have hprod : ((p : ℤ) * a ^ (p - 1)) % 2 = 1 := by
    rw [Int.mul_emod, hp_mod, ha_pow]; decide
  have hφ_eq : φ = (p : ℤ) * a ^ (p - 1) + 2 * k := by linarith
  rw [hφ_eq, Int.add_mul_emod_self_left, hprod]

private lemma prime_dvd_cofactor_congr_one {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hqp : q ≠ p) {a b φ : ℤ} (hab : IsCoprime a b)
    (hmul : a ^ p + b ^ p = (a + b) * φ) (htay : (a + b) ∣ φ - (p : ℤ) * a ^ (p - 1))
    (hqφ : (q : ℤ) ∣ φ) : 2 * p ∣ q - 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hnot : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
      rintro ⟨ha2, hb2⟩
      obtain ⟨u, v, huv⟩ := hab
      have h21 : (2 : ℤ) ∣ 1 := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ha2 u) (dvd_mul_of_dvd_right hb2 v)
      omega
    have ha_c : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb_c : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha_c with ha0 | ha1 <;> rcases hb_c with hb0 | hb1
    · exact hnot ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
    · have h2sum : (2 : ℤ) ∣ a ^ p + b ^ p := by
        rw [hmul]; exact dvd_mul_of_dvd_right hqφ _
      have h2ap : (2 : ℤ) ∣ a ^ p := dvd_pow (Int.dvd_of_emod_eq_zero ha0) (by omega)
      have h2bp : (2 : ℤ) ∣ b ^ p := by
        have h1 : b ^ p = (a ^ p + b ^ p) - a ^ p := by ring
        rw [h1]; exact dvd_sub h2sum h2ap
      have hbp1 : b ^ p % 2 = 1 := odd_pow_int_mod2 hb1 p
      omega
    · have h2sum : (2 : ℤ) ∣ a ^ p + b ^ p := by
        rw [hmul]; exact dvd_mul_of_dvd_right hqφ _
      have h2bp : (2 : ℤ) ∣ b ^ p := dvd_pow (Int.dvd_of_emod_eq_zero hb0) (by omega)
      have h2ap : (2 : ℤ) ∣ a ^ p := by
        have h1 : a ^ p = (a ^ p + b ^ p) - b ^ p := by ring
        rw [h1]; exact dvd_sub h2sum h2bp
      have hap1 : a ^ p % 2 = 1 := odd_pow_int_mod2 ha1 p
      omega
    · have hφ1 : φ % 2 = 1 := cofactor_odd_of_both_odd hp_odd ha1 hb1 htay
      omega
  have hq_not_b : ¬ (q : ℤ) ∣ b := by
    intro hqb
    have hq_ap : (q : ℤ) ∣ a ^ p := by
      have hq_sum : (q : ℤ) ∣ a ^ p + b ^ p := by
        rw [hmul]; exact dvd_mul_of_dvd_right hqφ _
      have h1 : a ^ p = (a ^ p + b ^ p) - b ^ p := by ring
      rw [h1]; exact dvd_sub hq_sum (dvd_pow hqb (by omega))
    have hqa : (q : ℤ) ∣ a := hqZ.dvd_of_dvd_pow hq_ap
    obtain ⟨u, v, huv⟩ := hab
    have hq1 : (q : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqa u) (dvd_mul_of_dvd_right hqb v)
    exact hq.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hq1))
  have hq_not_ab : ¬ (q : ℤ) ∣ a + b := by
    intro hqab
    have hq_sub : (q : ℤ) ∣ φ - (p : ℤ) * a ^ (p - 1) := dvd_trans hqab htay
    have hq_pa : (q : ℤ) ∣ (p : ℤ) * a ^ (p - 1) := by
      have h1 : (p : ℤ) * a ^ (p - 1) = φ - (φ - (p : ℤ) * a ^ (p - 1)) := by ring
      rw [h1]; exact dvd_sub hqφ hq_sub
    rcases hqZ.dvd_or_dvd hq_pa with hqp' | hqa'
    · have hqp_nat : q ∣ p := by exact_mod_cast hqp'
      rcases (Nat.dvd_prime hp).mp hqp_nat with h1 | heq
      · exact hq.ne_one h1
      · exact hqp heq
    · have hqa : (q : ℤ) ∣ a := hqZ.dvd_of_dvd_pow hqa'
      have hqb : (q : ℤ) ∣ b := by
        have h1 : b = (a + b) - a := by ring
        rw [h1]; exact dvd_sub hqab hqa
      exact hq_not_b hqb
  haveI : Fact q.Prime := ⟨hq⟩
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h0; exact hq_not_b ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h0)
  have hq_sum : (q : ℤ) ∣ a ^ p + b ^ p := by
    rw [hmul]; exact dvd_mul_of_dvd_right hqφ _
  have hap_eq : (a : ZMod q) ^ p = -((b : ZMod q) ^ p) := by
    have h0 : ((a ^ p + b ^ p : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_sum
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  let x : ZMod q := (a : ZMod q) * (-(b : ZMod q))⁻¹
  have hnb_ne : -(b : ZMod q) ≠ 0 := neg_ne_zero.mpr hb_ne
  have hxp : x ^ p = 1 := by
    dsimp only [x]
    rw [mul_pow, inv_pow, hp_odd.neg_pow, hap_eq]
    exact mul_inv_cancel₀ (neg_ne_zero.mpr (pow_ne_zero p hb_ne))
  have hx_ne_one : x ≠ 1 := by
    intro hx1
    have hab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
      have h1 : (a : ZMod q) = -(b : ZMod q) := by
        calc (a : ZMod q) = x * (-(b : ZMod q)) := by
              dsimp only [x]; rw [mul_assoc, inv_mul_cancel₀ hnb_ne, mul_one]
          _ = 1 * (-(b : ZMod q)) := by rw [hx1]
          _ = -(b : ZMod q) := one_mul _
      rw [h1]; ring
    have hcast : ((a + b : ℤ) : ZMod q) = 0 := by push_cast; exact hab0
    exact hq_not_ab ((ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mp hcast)
  have hx_ne_zero : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hxp; exact zero_ne_one hxp
  let u : (ZMod q)ˣ := Units.mk0 x hx_ne_zero
  have hup : u ^ p = 1 := by ext; simpa [u] using hxp
  have hu_ne1 : u ≠ 1 := by
    intro h1; apply hx_ne_one; simpa [u] using congrArg Units.val h1
  have hord_dvdp : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
  have hord_ne1 : orderOf u ≠ 1 := fun h1 => hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hordp : orderOf u = p := by
    rcases (Nat.dvd_prime hp).mp hord_dvdp with h1 | hp'
    · exact absurd h1 hord_ne1
    · exact hp'
  have hp_dvd : p ∣ q - 1 := by
    have hlag : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rw [hordp, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hlag
    exact hlag
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq2
    exact ⟨m, by omega⟩
  have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    obtain ⟨m, hm⟩ := hp_odd; omega)
  exact hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

private lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_6912 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 6912 := by
  intro h
  have h1 : l ∣ 2 ^ 8 * 3 ^ 3 := by simpa [show 2 ^ 8 * 3 ^ 3 = 6912 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso
    exact hc (Int.natCast_dvd.mp h1)
  · exact h2

lemma frey_darmon_merel_pp3 {p : ℕ} {a b c : ℤ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (heq : a ^ p + b ^ p = c ^ 3) :
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * c ^ 2 ∧ E.Δ = 6912 * a ^ p * b ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → p ∣ E.Δ.natAbs.factorization l) := by
  let E : WeierstrassCurve ℤ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3 * c ^ 2, a₆ := 2 * (a ^ p - b ^ p) }
  have hc4 : E.c₄ = 144 * c ^ 2 := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : E.Δ = 6912 * a ^ p * b ^ p := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination 1728 * (c ^ 3 + a ^ p + b ^ p) * heq.symm
  have hΔ0 : E.Δ ≠ 0 := by
    rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero p ha)) (pow_ne_zero p hb)
  refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
  · intro l hl h5 hlΔ hlc4
    have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    rw [hΔ] at hlΔ
    rw [hc4] at hlc4
    have hc2 : (l : ℤ) ∣ c ^ 2 :=
      int_dvd_of_prime_dvd_mul_const hl (by simpa using not_dvd_144 hl h5) hlc4
    have hlc : (l : ℤ) ∣ c := hlZ.dvd_of_dvd_pow hc2
    have habp : (l : ℤ) ∣ a ^ p * b ^ p :=
      int_dvd_of_prime_dvd_mul_const (c := 6912) hl (by simpa using not_dvd_6912 hl h5)
        (by simpa [mul_assoc] using hlΔ)
    have hl_sum : (l : ℤ) ∣ a ^ p + b ^ p := by rw [heq]; exact dvd_pow hlc (by norm_num)
    rcases hlZ.dvd_or_dvd habp with hlap | hlbp
    · have hla : (l : ℤ) ∣ a := hlZ.dvd_of_dvd_pow hlap
      have hlbp' : (l : ℤ) ∣ b ^ p := by
        have := dvd_sub hl_sum (dvd_pow hla hp.ne_zero); simpa using this
      exact hlZ.not_isUnit (hab.isUnit_of_dvd' hla (hlZ.dvd_of_dvd_pow hlbp'))
    · have hlb : (l : ℤ) ∣ b := hlZ.dvd_of_dvd_pow hlbp
      have hlap' : (l : ℤ) ∣ a ^ p := by
        have := dvd_sub hl_sum (dvd_pow hlb hp.ne_zero); simpa using this
      exact hlZ.not_isUnit (hab.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlap') hlb)
  · intro l hl h5
    have hnat : E.Δ.natAbs = 6912 * (a.natAbs * b.natAbs) ^ p := by
      rw [hΔ, mul_assoc, ← mul_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]
      norm_num
    have hne : (a.natAbs * b.natAbs) ^ p ≠ 0 :=
      pow_ne_zero p (mul_ne_zero (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb))
    rw [hnat, Nat.factorization_mul (by norm_num) hne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_6912 hl h5), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right p _

end BealR1H1R1H1R1H3R1H1

open BealR1H1R1H1R1H3R1H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro p a b c hp hp5 ha hb hc hab heq
  refine ⟨frey_darmon_merel_pp3 hp ha hb hab heq, ?_⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨φ, hφ_eq, hφ_tay, hφ_super⟩ := cofactor_full_int hp_odd (by omega) a b
  have hfac : (a + b) * φ = c ^ 3 := by linarith
  have hab_ne : a + b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfac; exact pow_ne_zero 3 hc hfac.symm
  have hφ_pos : 0 < φ := cofactor_pos_of_ne hp_odd hab_ne hφ_eq
  have h2c_common : (2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ a % 2 = 1 := by
    intro h2c
    have h8_c3 : (8 : ℤ) ∣ (a + b) * φ := by
      rw [hfac]
      change (2 : ℤ) ^ 3 ∣ c ^ 3
      exact pow_dvd_pow_of_dvd h2c 3
    have h2_sum : (2 : ℤ) ∣ a ^ p + b ^ p := by
      rw [heq]; exact dvd_pow h2c (by decide)
    have hab_both_odd : a % 2 = 1 ∧ b % 2 = 1 := by
      have hnot : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
        rintro ⟨ha2, hb2⟩
        obtain ⟨u, v, huv⟩ := hab
        have h21 : (2 : ℤ) ∣ 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ha2 u) (dvd_mul_of_dvd_right hb2 v)
        omega
      have ha_c : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb_c : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha_c with ha0 | ha1 <;> rcases hb_c with hb0 | hb1
      · exfalso; exact hnot ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
      · exfalso
        have h2ap : (2 : ℤ) ∣ a ^ p := dvd_pow (Int.dvd_of_emod_eq_zero ha0) (by omega)
        have h2bp : (2 : ℤ) ∣ b ^ p := by
          have h1 : b ^ p = (a ^ p + b ^ p) - a ^ p := by ring
          rw [h1]; exact dvd_sub h2_sum h2ap
        have hbp1 : b ^ p % 2 = 1 := odd_pow_int_mod2 hb1 p
        omega
      · exfalso
        have h2bp : (2 : ℤ) ∣ b ^ p := dvd_pow (Int.dvd_of_emod_eq_zero hb0) (by omega)
        have h2ap : (2 : ℤ) ∣ a ^ p := by
          have h1 : a ^ p = (a ^ p + b ^ p) - b ^ p := by ring
          rw [h1]; exact dvd_sub h2_sum h2bp
        have hap1 : a ^ p % 2 = 1 := odd_pow_int_mod2 ha1 p
        omega
      · exact ⟨ha1, hb1⟩
    have hφ_odd : φ % 2 = 1 := cofactor_odd_of_both_odd hp_odd hab_both_odd.1 hab_both_odd.2 hφ_tay
    have hcop8 : IsCoprime (8 : ℤ) φ := by
      change IsCoprime ((2 : ℤ) ^ 3) φ
      apply IsCoprime.pow_left
      refine ⟨-(φ / 2), 1, ?_⟩
      omega
    exact ⟨hcop8.dvd_of_dvd_mul_right h8_c3, hab_both_odd.1⟩
  by_cases hpd : (p : ℤ) ∣ a + b
  · -- Ramified branch: p | a + b
    right
    have hsuper := hφ_super hpd
    have hp_φ : (p : ℤ) ∣ φ := by
      have hp_sub : (p : ℤ) ∣ φ - (p : ℤ) * a ^ (p - 1) :=
        dvd_trans (dvd_mul_left (p : ℤ) (a + b)) hsuper
      have h1 : φ = (φ - (p : ℤ) * a ^ (p - 1)) + (p : ℤ) * a ^ (p - 1) := by ring
      rw [h1]; exact dvd_add hp_sub (dvd_mul_right _ _)
    obtain ⟨Q, hQ⟩ := hp_φ
    have hp_not_Q : ¬ (p : ℤ) ∣ Q := by
      intro hpQ
      have hp2_φ : (p : ℤ) ^ 2 ∣ φ := by
        obtain ⟨m, rfl⟩ := hpQ
        rw [hQ]; exact ⟨m, by ring⟩
      have hp2_sub : (p : ℤ) ^ 2 ∣ φ - (p : ℤ) * a ^ (p - 1) :=
        dvd_trans (by
          obtain ⟨m, hm⟩ := hpd
          refine ⟨m, ?_⟩; rw [hm]; ring) hsuper
      have hp2_pa : (p : ℤ) ^ 2 ∣ (p : ℤ) * a ^ (p - 1) := by
        have h1 : (p : ℤ) * a ^ (p - 1) = φ - (φ - (p : ℤ) * a ^ (p - 1)) := by ring
        rw [h1]; exact dvd_sub hp2_φ hp2_sub
      have hp_a : (p : ℤ) ∣ a := by
        have hdiv : (p : ℤ) ∣ a ^ (p - 1) := by
          obtain ⟨m, hm⟩ := hp2_pa
          refine ⟨m, ?_⟩
          have hpne : (p : ℤ) ≠ 0 := by positivity
          have : (p : ℤ) * a ^ (p - 1) = (p : ℤ) * ((p : ℤ) * m) := by linarith
          exact mul_left_cancel₀ hpne this
        exact hpZ.dvd_of_dvd_pow hdiv
      have hp_b : (p : ℤ) ∣ b := by
        have h1 : b = (a + b) - a := by ring
        rw [h1]; exact dvd_sub hpd hp_a
      obtain ⟨u, v, huv⟩ := hab
      have hp1 : (p : ℤ) ∣ 1 := by
        rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hp_a u) (dvd_mul_of_dvd_right hp_b v)
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))
    have hcop_ram : IsCoprime ((a + b) * (p : ℤ)) Q := by
      apply isCoprime_of_prime_dvd
      · rintro ⟨h0, -⟩
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact hab_ne h1
        · omega
      · intro l hl hl1 hl2
        have hl_ab : l ∣ a + b := by
          rcases hl.dvd_or_dvd hl1 with h | h
          · exact h
          · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp h
            exact absurd (hassoc.symm.dvd.trans hl2) hp_not_Q
        have hl_φ : l ∣ φ := by rw [hQ]; exact dvd_mul_of_dvd_right hl2 (p : ℤ)
        have hl_pa : l ∣ (p : ℤ) * a ^ (p - 1) := by
          have h1 : (p : ℤ) * a ^ (p - 1) = φ - (φ - (p : ℤ) * a ^ (p - 1)) := by ring
          rw [h1]; exact dvd_sub hl_φ (dvd_trans hl_ab hφ_tay)
        rcases hl.dvd_or_dvd hl_pa with hlp | hla'
        · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp hlp
          exact absurd (hassoc.symm.dvd.trans hl2) hp_not_Q
        · have hla : l ∣ a := hl.dvd_of_dvd_pow hla'
          have hlb : l ∣ b := by
            have h1 : b = (a + b) - a := by ring
            rw [h1]; exact dvd_sub hl_ab hla
          obtain ⟨u, v, huv⟩ := hab
          have hl1' : l ∣ 1 := by
            rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hla u) (dvd_mul_of_dvd_right hlb v)
          exact hl.not_unit (isUnit_of_dvd_one hl1')
    have hmul_ram : ((a + b) * (p : ℤ)) * Q = c ^ 3 := by
      rw [← hfac, hQ]; ring
    obtain ⟨s, t, hs, ht⟩ := exists_cube_of_mul_eq_cube_int hcop_ram hmul_ram
    have hQ_pos : 0 < Q := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by positivity
      nlinarith
    have ht_pos : 0 < t := by
      by_contra hle
      have hle0 : t ≤ 0 := by omega
      have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
      omega
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_pow (by decide)] at hs
      rcases mul_eq_zero.mp hs with h1 | h2
      · exact hab_ne h1
      · omega
    have hst : IsCoprime s t := by
      rw [hs, ht] at hcop_ram
      exact (IsCoprime.pow_left_iff (by decide)).mp ((IsCoprime.pow_right_iff (by decide)).mp hcop_ram)
    have hps : (p : ℤ) ∣ s := by
      have hps3 : (p : ℤ) ∣ s ^ 3 := by rw [← hs]; exact dvd_mul_left (p : ℤ) (a + b)
      exact hpZ.dvd_of_dvd_pow hps3
    have hpt : ¬ (p : ℤ) ∣ t := by
      intro hpt'
      have hpt3 : (p : ℤ) ∣ t ^ 3 := dvd_pow hpt' (by decide)
      rw [← ht] at hpt3
      exact hp_not_Q hpt3
    have htay : (a + b) ∣ t ^ 3 - a ^ (p - 1) := by
      rw [hQ, ht] at hsuper
      have hfac2 : (p : ℤ) * t ^ 3 - (p : ℤ) * a ^ (p - 1) = (t ^ 3 - a ^ (p - 1)) * (p : ℤ) := by ring
      rw [hfac2] at hsuper
      exact (mul_dvd_mul_iff_right (by positivity : (p : ℤ) ≠ 0)).mp hsuper
    have hp2_ab : (p : ℤ) ^ 2 ∣ a + b := by
      have hp3 : (p : ℤ) ^ 3 ∣ (a + b) * (p : ℤ) := by
        rw [hs]; exact pow_dvd_pow_of_dvd hps 3
      have hrew : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
      rw [hrew] at hp3
      exact (mul_dvd_mul_iff_right (by positivity : (p : ℤ) ≠ 0)).mp hp3
    have hwief : (p : ℤ) ^ 2 ∣ t ^ 3 - a ^ (p - 1) := dvd_trans hp2_ab htay
    have hq_congr : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1 := by
      intro q hqp hqt
      have hq_ne_p : q ≠ p := by intro h; subst h; exact hpt hqt
      have hqφ : (q : ℤ) ∣ φ := by
        rw [hQ, ht]; exact dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) (p : ℤ)
      exact prime_dvd_cofactor_congr_one hp hp5 hqp hq_ne_p hab hφ_eq hφ_tay hqφ
    have h2c : (2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = 1 := by
      intro h2c'
      obtain ⟨h8_ab, ha_odd⟩ := h2c_common h2c'
      refine ⟨h8_ab, ?_⟩
      have h8_sub : (8 : ℤ) ∣ t ^ 3 - a ^ (p - 1) := dvd_trans h8_ab htay
      obtain ⟨k, hk⟩ := h8_sub
      have hp1_even : Even (p - 1) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m, by omega⟩
      have hap1_8 : a ^ (p - 1) % 8 = 1 := odd_pow_even_mod_eight_int ha_odd hp1_even
      have ht3_8 : t ^ 3 % 8 = 1 := by
        have h1 : t ^ 3 = a ^ (p - 1) + 8 * k := by linarith
        rw [h1, Int.add_mul_emod_self_left, hap1_8]
      have ht_odd : t % 2 = 1 := by
        by_contra hte
        have h2t : (2 : ℤ) ∣ t := Int.dvd_of_emod_eq_zero (by omega)
        have h2t3 : (2 : ℤ) ∣ t ^ 3 := dvd_pow h2t (by decide)
        omega
      rw [← odd_cube_mod_eight_int ht_odd, ht3_8]
    exact ⟨hpd, s, t, hs_ne, ht_pos, hst, hps, hpt, hs, by rw [hφ_eq, hQ, ht], htay, hwief, hq_congr, h2c⟩
  · -- Unramified branch: ¬ p | a + b
    left
    have hcop_unram : IsCoprime (a + b) φ := by
      apply isCoprime_of_prime_dvd
      · rintro ⟨h0, -⟩; exact hab_ne h0
      · intro l hl hl1 hl2
        have hl_pa : l ∣ (p : ℤ) * a ^ (p - 1) := by
          have h1 : (p : ℤ) * a ^ (p - 1) = φ - (φ - (p : ℤ) * a ^ (p - 1)) := by ring
          rw [h1]; exact dvd_sub hl2 (dvd_trans hl1 hφ_tay)
        rcases hl.dvd_or_dvd hl_pa with hlp | hla'
        · have hassoc := (hl.dvd_prime_iff_associated hpZ).mp hlp
          exact hpd (hassoc.symm.dvd.trans hl1)
        · have hla : l ∣ a := hl.dvd_of_dvd_pow hla'
          have hlb : l ∣ b := by
            have h1 : b = (a + b) - a := by ring
            rw [h1]; exact dvd_sub hl1 hla
          obtain ⟨u, v, huv⟩ := hab
          have hl1' : l ∣ 1 := by
            rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hla u) (dvd_mul_of_dvd_right hlb v)
          exact hl.not_unit (isUnit_of_dvd_one hl1')
    obtain ⟨s, t, hs, ht⟩ := exists_cube_of_mul_eq_cube_int hcop_unram hfac
    have ht_pos : 0 < t := by
      by_contra hle
      have hle0 : t ≤ 0 := by omega
      have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
      omega
    have hs_ne : s ≠ 0 := by
      intro hs0; rw [hs0, zero_pow (by decide)] at hs; exact hab_ne hs
    have hst : IsCoprime s t := by
      rw [hs, ht] at hcop_unram
      exact (IsCoprime.pow_left_iff (by decide)).mp ((IsCoprime.pow_right_iff (by decide)).mp hcop_unram)
    have htay : (a + b) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) := by rwa [← ht]
    have hq_congr : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1 := by
      intro q hqp hqt
      have hq_ne_p : q ≠ p := by
        intro h; rcases h.symm with rfl
        have hp_φ : (p : ℤ) ∣ φ := by rw [ht]; exact dvd_pow hqt (by decide)
        have hp_sum : (p : ℤ) ∣ a ^ p + b ^ p := by rw [hφ_eq]; exact dvd_mul_of_dvd_right hp_φ _
        have hp_ab : (p : ℤ) ∣ a + b := by
          haveI : Fact p.Prime := ⟨hp⟩
          have h0 : ((a ^ p + b ^ p : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_sum
          push_cast at h0
          rw [ZMod.pow_card, ZMod.pow_card] at h0
          have hcast : ((a + b : ℤ) : ZMod p) = 0 := by push_cast; exact h0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) p).mp hcast
        exact hpd hp_ab
      have hqφ : (q : ℤ) ∣ φ := by rw [ht]; exact dvd_pow hqt (by decide)
      exact prime_dvd_cofactor_congr_one hp hp5 hqp hq_ne_p hab hφ_eq hφ_tay hqφ
    have h2c : (2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = (p : ℤ) % 8 := by
      intro h2c'
      obtain ⟨h8_ab, ha_odd⟩ := h2c_common h2c'
      refine ⟨h8_ab, ?_⟩
      have h8_sub : (8 : ℤ) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) := dvd_trans h8_ab htay
      obtain ⟨k, hk⟩ := h8_sub
      have hp1_even : Even (p - 1) := by obtain ⟨m, hm⟩ := hp_odd; exact ⟨m, by omega⟩
      have hap1_8 : a ^ (p - 1) % 8 = 1 := odd_pow_even_mod_eight_int ha_odd hp1_even
      have ht3_8 : t ^ 3 % 8 = (p : ℤ) % 8 := by
        have h1 : t ^ 3 = (p : ℤ) * a ^ (p - 1) + 8 * k := by linarith
        rw [h1, Int.add_mul_emod_self_left, Int.mul_emod, hap1_8, mul_one, Int.emod_emod]
      have ht_odd : t % 2 = 1 := by
        have hp_oddZ : (p : ℤ) % 2 = 1 := by obtain ⟨m, hm⟩ := hp_odd; omega
        by_contra hte
        have h2t : (2 : ℤ) ∣ t := Int.dvd_of_emod_eq_zero (by omega)
        have h2t3 : (2 : ℤ) ∣ t ^ 3 := dvd_pow h2t (by decide)
        omega
      rw [← odd_cube_mod_eight_int ht_odd, ht3_8]
    exact ⟨hpd, s, t, hs_ne, ht_pos, hst, hs, by rw [hφ_eq, ht], htay, hq_congr, h2c⟩
