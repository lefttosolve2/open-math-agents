import OMAReductions.R_oeis_a111677_R2_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

-- Step oeis-a111677.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a111677.R2.H2.R1
-- Credit: @Varun2616
-- Perfect powers below 10^(2d) in a unit residue class modulo 10^d: each has a prime exponent
-- p < 7d; squares contribute at most 8 (square roots of a unit), every odd p at most one
-- (unit power maps modulo 2^d and 5^d, with lifting the exponent for p = 5).

namespace Pw

/-- Two square roots of the same unit modulo `5 ^ d` agree up to sign. -/
lemma five_sign (d : ℕ) (b c : ℤ) (hc : ¬ (5 : ℤ) ∣ c) (h : (5 : ℤ) ^ d ∣ (b - c) * (b + c)) :
    (5 : ℤ) ^ d ∣ b - c ∨ (5 : ℤ) ^ d ∣ b + c := by
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  by_cases h1 : (5 : ℤ) ∣ b - c
  · left
    have h2 : ¬ (5 : ℤ) ∣ b + c := by
      intro h2
      apply hc
      omega
    exact h5.pow_dvd_of_dvd_mul_right d h2 h
  · right
    exact h5.pow_dvd_of_dvd_mul_left d h1 h

/-- The same modulo powers of two, with the loss of one factor. -/
lemma two_sign (k : ℕ) (b c : ℤ) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (h : (2 : ℤ) ^ (k + 2) ∣ (b - c) * (b + c)) :
    (2 : ℤ) ^ (k + 1) ∣ b - c ∨ (2 : ℤ) ^ (k + 1) ∣ b + c := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  obtain ⟨s, hs⟩ : (2 : ℤ) ∣ b - c := by omega
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ b + c := by omega
  have h' : (2 : ℤ) ^ k ∣ s * t := by
    have e : (b - c) * (b + c) = 2 ^ 2 * (s * t) := by rw [hs, ht]; ring
    rw [e, pow_add, mul_comm ((2 : ℤ) ^ k)] at h
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ^ 2 ≠ 0)).mp h
  by_cases h1 : (2 : ℤ) ∣ s
  · left
    have h3 : ¬ (2 : ℤ) ∣ t := by omega
    have := h2.pow_dvd_of_dvd_mul_right k h3 h'
    rw [hs, pow_succ']
    exact mul_dvd_mul_left 2 this
  · right
    have := h2.pow_dvd_of_dvd_mul_left k h1 h'
    rw [ht, pow_succ']
    exact mul_dvd_mul_left 2 this

/-- Odd prime powers are injective on units modulo `2 ^ d`. -/
lemma pow_inj_two (d p b c : ℕ) (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : b.Coprime 2) (hc : c.Coprime 2) (h : b ^ p ≡ c ^ p [MOD 2 ^ d]) :
    b ≡ c [MOD 2 ^ d] := by
  have hb' : b.Coprime (2 ^ d) := hb.pow_right d
  have hc' : c.Coprime (2 ^ d) := hc.pow_right d
  have hcop : (Nat.card (ZMod (2 ^ d))ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two hd, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow_left _
  have e : (ZMod.unitOfCoprime b hb') ^ p = (ZMod.unitOfCoprime c hc') ^ p := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa using this
  have := (powCoprime hcop).injective e
  have := congrArg Units.val this
  simp only [ZMod.coe_unitOfCoprime] at this
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this

/-- Odd prime powers other than the fifth are injective on units modulo `5 ^ d`. -/
lemma pow_inj_five (d p b c : ℕ) (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hb : b.Coprime 5) (hc : c.Coprime 5) (h : b ^ p ≡ c ^ p [MOD 5 ^ d]) :
    b ≡ c [MOD 5 ^ d] := by
  have hb' : b.Coprime (5 ^ d) := hb.pow_right d
  have hc' : c.Coprime (5 ^ d) := hc.pow_right d
  have hcop : (Nat.card (ZMod (5 ^ d))ˣ).Coprime p := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_five hd, show (5 : ℕ) - 1 = 2 ^ 2 from rfl]
    exact Nat.Coprime.mul_left
      (((Nat.coprime_primes Nat.prime_five hp).mpr (Ne.symm hp5)).pow_left _)
      (((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow_left _)
  have e : (ZMod.unitOfCoprime b hb') ^ p = (ZMod.unitOfCoprime c hc') ^ p := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa using this
  have := (powCoprime hcop).injective e
  have := congrArg Units.val this
  simp only [ZMod.coe_unitOfCoprime] at this
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this

/-- Fifth powers lose exactly one factor of five (lifting the exponent). -/
lemma five_five (k : ℕ) (b c : ℤ) (hc : ¬ (5 : ℤ) ∣ c) (h : (5 : ℤ) ^ (k + 1) ∣ b ^ 5 - c ^ 5) :
    (5 : ℤ) ^ k ∣ b - c := by
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num)
  have h1 : (5 : ℤ) ∣ b - c := by
    have h0 : (5 : ℤ) ∣ b ^ 5 - c ^ 5 := dvd_trans (dvd_pow_self 5 (by omega)) h
    have hb := Int.ModEq.pow_card_sub_one_eq_one (p := 5)
    have fermat : ∀ x : ℤ, (5 : ℤ) ∣ x ^ 5 - x := by
      intro x
      have : ∀ y : ZMod 5, y ^ 5 - y = 0 := by decide
      have := this (x : ZMod 5)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; exact this)
    have a1 := fermat b
    have a2 := fermat c
    omega
  have hb : ¬ (5 : ℤ) ∣ b := by omega
  have key := Int.emultiplicity_pow_sub_pow (p := 5) (by norm_num) (by decide)
    (x := b) (y := c) (by exact_mod_cast h1) (by exact_mod_cast hb) 5
  have h55 : emultiplicity (5 : ℕ) (5 : ℕ) = 1 :=
    (Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, by norm_num⟩).emultiplicity_self
  rw [h55] at key
  have h2 : ((k + 1 : ℕ) : ℕ∞) ≤ emultiplicity ((5 : ℕ) : ℤ) (b ^ 5 - c ^ 5) :=
    le_emultiplicity_of_pow_dvd (by exact_mod_cast h)
  rw [key] at h2
  have h3 : ((k : ℕ) : ℕ∞) ≤ emultiplicity ((5 : ℕ) : ℤ) (b - c) := by
    have : ((k : ℕ) : ℕ∞) + 1 ≤ emultiplicity ((5 : ℕ) : ℤ) (b - c) + 1 := by
      exact_mod_cast h2
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
  exact_mod_cast pow_dvd_of_le_emultiplicity h3

theorem count (d r : ℕ) (hd : 1000 < 10 ^ d) (hr : r < 10 ^ d) (hco : r.Coprime 10) :
    Set.ncard {m : ℕ | m < 10 ^ d * 10 ^ d ∧ m % 10 ^ d = r ∧
      ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m} ≤ 7 * d + 13 := by
  have hd4 : 4 ≤ d := by
    by_contra h
    have : 10 ^ d ≤ 10 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  set q := 10 ^ (k + 2) with hq
  let A : ℕ → Set ℕ := fun p => {m | m < q * q ∧ m % q = r ∧ ∃ b : ℕ, b ^ p = m}
  let P : Finset ℕ := (Finset.range (7 * (k + 2))).filter Nat.Prime
  have fin : ∀ p, (A p).Finite := fun p =>
    (Set.finite_Iio (q * q)).subset (fun m hm => hm.1)
  have cover : {m : ℕ | m < q * q ∧ m % q = r ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m}
      ⊆ ⋃ p ∈ P, A p := by
    rintro m ⟨hm, hmr, b, e, hb, he, hbe⟩
    obtain ⟨p, hp, j, hj⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
    have hbm : (b ^ j) ^ p = m := by rw [← pow_mul, mul_comm, ← hj, hbe]
    have hj0 : j ≠ 0 := by
      rintro rfl
      omega
    have h2 : 2 ^ p < 2 ^ (7 * (k + 2)) := by
      calc 2 ^ p ≤ (b ^ j) ^ p :=
            Nat.pow_le_pow_left (le_trans hb (Nat.le_self_pow hj0 b)) p
        _ < q * q := by omega
        _ = 100 ^ (k + 2) := by rw [hq, ← mul_pow]; norm_num
        _ ≤ 128 ^ (k + 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (7 * (k + 2)) := by rw [pow_mul]; norm_num
    have hpP : p ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp⟩
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp h2
    exact Set.mem_biUnion hpP ⟨hm, hmr, b ^ j, hbm⟩
  -- every root of an element is a unit modulo 10
  have unit : ∀ p b : ℕ, p ≠ 0 → (b ^ p) % q = r → b.Coprime 10 := by
    intro p b hp h
    have h10 : 10 ∣ q := hq ▸ dvd_pow_self 10 (by omega)
    have h1 : (b ^ p).Coprime 10 := by
      have : (b ^ p) % 10 = r % 10 := by rw [← h, Nat.mod_mod_of_dvd _ h10]
      have e1 : Nat.gcd (b ^ p) 10 = Nat.gcd r 10 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, this, ← Nat.gcd_rec, Nat.gcd_comm]
      exact e1.trans hco
    exact (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hp) _ _).mp h1
  have hq2 : q = 2 ^ (k + 2) * 5 ^ (k + 2) := by rw [hq, ← mul_pow]; norm_num
  have two : (A 2).ncard ≤ 8 := by
    by_cases hne : (A 2).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    obtain ⟨m0, hm0, hm0r, c, hc⟩ := hne
    let N := 2 ^ (k + 1) * 5 ^ (k + 2)
    have hN : q = 2 * N := by
      rw [hq2]; simp only [N]; rw [pow_succ 2 (k + 1)]; ring
    let B : Set ℕ := {b | b < q ∧ (b ^ 2) % q = r}
    have hB : A 2 ⊆ (fun b => b ^ 2) '' B := by
      rintro m ⟨hm, hmr, b, hb⟩
      refine ⟨b, ⟨?_, by rw [hb]; exact hmr⟩, hb⟩
      rw [← hb, sq] at hm
      exact Nat.mul_self_lt_mul_self_iff.mp hm
    have Bfin : B.Finite := (Set.finite_Iio q).subset (fun b hb => hb.1)
    let f : ℕ → Bool × Bool × Bool := fun b =>
      (decide ((5 : ℤ) ^ (k + 2) ∣ (b : ℤ) - c), decide ((2 : ℤ) ^ (k + 1) ∣ (b : ℤ) - c),
        decide (b < N))
    have inj : Set.InjOn f B := by
      intro x hx y hy hxy
      have hcr : (c ^ 2) % q = r := by rw [hc]; exact hm0r
      have cu := unit 2 c (by omega) hcr
      have fact : ∀ z ∈ B,
          ((5 : ℤ) ^ (k + 2) ∣ (z : ℤ) - c ∨ (5 : ℤ) ^ (k + 2) ∣ (z : ℤ) + c) ∧
          ((2 : ℤ) ^ (k + 1) ∣ (z : ℤ) - c ∨ (2 : ℤ) ^ (k + 1) ∣ (z : ℤ) + c) := by
        intro z hz
        have zu := unit 2 z (by omega) hz.2
        have hmod : c ^ 2 ≡ z ^ 2 [MOD q] := by
          unfold Nat.ModEq
          rw [hcr, hz.2]
        have hdvd : (q : ℤ) ∣ ((z : ℤ) - c) * ((z : ℤ) + c) := by
          have := Nat.modEq_iff_dvd.mp hmod
          push_cast at this
          have e : ((z : ℤ) - c) * ((z : ℤ) + c) = (z : ℤ) ^ 2 - (c : ℤ) ^ 2 := by ring
          rw [e]; exact this
        have hq3 : (q : ℤ) = 2 ^ (k + 2) * 5 ^ (k + 2) := by rw [hq2]; push_cast; ring
        have odd : ∀ w : ℕ, w.Coprime 10 → (w : ℤ) % 2 = 1 ∧ ¬ (5 : ℤ) ∣ (w : ℤ) := by
          intro w hw
          have a2 : ¬ 2 ∣ w := fun h => by
            have := Nat.dvd_gcd h (show 2 ∣ 10 by norm_num)
            rw [hw] at this; omega
          have a5 : ¬ 5 ∣ w := fun h => by
            have := Nat.dvd_gcd h (show 5 ∣ 10 by norm_num)
            rw [hw] at this; omega
          constructor
          · omega
          · exact_mod_cast a5
        refine ⟨five_sign (k + 2) _ _ (odd c cu).2 ?_,
          two_sign k _ _ (odd z zu).1 (odd c cu).1 ?_⟩
        · exact dvd_trans (hq3 ▸ dvd_mul_left _ _) hdvd
        · exact dvd_trans (hq3 ▸ dvd_mul_right _ _) hdvd
      simp only [f, Prod.mk.injEq, decide_eq_decide] at hxy
      obtain ⟨e5, e2, eN⟩ := hxy
      have d5 : (5 : ℤ) ^ (k + 2) ∣ (x : ℤ) - y := by
        by_cases h : (5 : ℤ) ^ (k + 2) ∣ (x : ℤ) - c
        · have := dvd_sub h (e5.mp h)
          rwa [sub_sub_sub_cancel_right] at this
        · have hx' := (fact x hx).1.resolve_left h
          have hy' := (fact y hy).1.resolve_left (fun h' => h (e5.mpr h'))
          have := dvd_sub hx' hy'
          rwa [add_sub_add_right_eq_sub] at this
      have d2 : (2 : ℤ) ^ (k + 1) ∣ (x : ℤ) - y := by
        by_cases h : (2 : ℤ) ^ (k + 1) ∣ (x : ℤ) - c
        · have := dvd_sub h (e2.mp h)
          rwa [sub_sub_sub_cancel_right] at this
        · have hx' := (fact x hx).2.resolve_left h
          have hy' := (fact y hy).2.resolve_left (fun h' => h (e2.mpr h'))
          have := dvd_sub hx' hy'
          rwa [add_sub_add_right_eq_sub] at this
      have dN : (N : ℤ) ∣ (x : ℤ) - y := by
        have cop : IsCoprime ((2 : ℤ) ^ (k + 1)) ((5 : ℤ) ^ (k + 2)) :=
          IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
        have := cop.mul_dvd d2 d5
        simpa [N] using this
      have xq : x < 2 * N := hN ▸ hx.1
      have yq : y < 2 * N := hN ▸ hy.1
      have habs : ((x : ℤ) - y).natAbs < N := by omega
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dN (by simpa using habs)
      omega
    calc (A 2).ncard ≤ ((fun b => b ^ 2) '' B).ncard :=
          Set.ncard_le_ncard hB (Bfin.image _)
      _ ≤ B.ncard := Set.ncard_image_le Bfin
      _ ≤ (Set.univ : Set (Bool × Bool × Bool)).ncard :=
          Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) inj
      _ = 8 := by simp [Set.ncard_univ]
  have odd : ∀ p, p.Prime → p ≠ 2 → (A p).ncard ≤ 1 := by
    intro p hp hp2
    rw [Set.ncard_le_one (fin p)]
    rintro m ⟨hm, hmr, b, hb⟩ n ⟨hn, hnr, c, hc⟩
    have bu := unit p b hp.ne_zero (by rw [hb]; exact hmr)
    have cu := unit p c hp.ne_zero (by rw [hc]; exact hnr)
    have b2 : b.Coprime 2 := bu.coprime_dvd_right (by norm_num)
    have b5 : b.Coprime 5 := bu.coprime_dvd_right (by norm_num)
    have c2 : c.Coprime 2 := cu.coprime_dvd_right (by norm_num)
    have c5 : c.Coprime 5 := cu.coprime_dvd_right (by norm_num)
    have hmod : b ^ p ≡ c ^ p [MOD q] := by
      unfold Nat.ModEq
      rw [hb, hc, hmr, hnr]
    have m2 : b ≡ c [MOD 2 ^ (k + 2)] :=
      pow_inj_two _ p b c (by omega) hp hp2 b2 c2
        (hmod.of_dvd (hq2 ▸ dvd_mul_right _ _))
    have m5 : b ≡ c [MOD 5 ^ (k + 1)] := by
      by_cases hp5 : p = 5
      · subst hp5
        have h := Nat.modEq_iff_dvd.mp (hmod.of_dvd (hq2 ▸ dvd_mul_left _ _))
        push_cast at h
        have hb5 : ¬ (5 : ℤ) ∣ (b : ℤ) := by
          intro h'
          have : 5 ∣ b := by exact_mod_cast h'
          have := Nat.dvd_gcd this (dvd_refl 5)
          rw [b5] at this; omega
        exact Nat.modEq_iff_dvd.mpr (five_five (k + 1) c b hb5 h)
      · exact (pow_inj_five _ p b c (by omega) hp hp2 hp5 b5 c5
          (hmod.of_dvd (hq2 ▸ dvd_mul_left _ _))).of_dvd (pow_dvd_pow 5 (by omega))
    let M := 2 ^ (k + 2) * 5 ^ (k + 1)
    have mM : b ≡ c [MOD M] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by norm_num))).mp ⟨m2, m5⟩
    have hqM : q = 5 * M := by
      rw [hq2]; simp only [M]; rw [pow_succ 5 (k + 1)]; ring
    have hqq : q * q ≤ M ^ 3 := by
      have h125 : 125 ≤ M := by
        have a : 2 ^ 4 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have a' : 5 ^ 3 ≤ 5 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 125 ≤ 2 ^ 4 * 5 ^ 3 := by norm_num
          _ ≤ M := Nat.mul_le_mul a a'
      calc q * q = 25 * M ^ 2 := by rw [hqM]; ring
        _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = M ^ 3 := by ring
    have p3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have small : ∀ x : ℕ, x ^ p < q * q → x < M := by
      intro x hx
      by_contra h
      push Not at h
      have M1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : M ^ 3 ≤ x ^ p :=
        le_trans (Nat.pow_le_pow_right M1 p3) (Nat.pow_le_pow_left h p)
      omega
    have : b = c := by
      have h1 := small b (hb ▸ hm)
      have h2 := small c (hc ▸ hn)
      unfold Nat.ModEq at mM
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at mM
    rw [← hb, ← hc, this]
  have Ufin : (⋃ p ∈ P, A p).Finite := P.finite_toSet.biUnion (fun p _ => fin p)
  have total : ∀ Q : Finset ℕ, (⋃ p ∈ Q, A p).ncard ≤ ∑ p ∈ Q, (A p).ncard := by
    intro Q
    induction Q using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  have bound : ∑ p ∈ P, (A p).ncard ≤ ∑ p ∈ P, (1 + if p = 2 then 7 else 0) := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases h2 : p = 2
    · subst h2; simpa using two
    · simpa [h2] using odd p (Finset.mem_filter.mp hp).2 h2
  have last : ∑ p ∈ P, (1 + if p = 2 then 7 else 0) ≤ 7 * (k + 2) + 7 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    have : P.card ≤ 7 * (k + 2) := le_trans (Finset.card_filter_le _ _) (by simp)
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    split <;> omega
  have := Set.ncard_le_ncard cover Ufin
  have := total P
  omega

end Pw

theorem OMA.solution : OMA.R_oeis_a111677_R2_H2_R1.H2 := by
  intro d r q hd hr hco
  exact Pw.count d r hd hr hco
