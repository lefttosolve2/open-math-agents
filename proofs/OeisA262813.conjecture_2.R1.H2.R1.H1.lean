import OMAReductions.R_OeisA262813_conjecture_2_R1_H2_R1

open Finset

namespace OeisA262813H1

private def chi (d : ℕ) : ℤ :=
  if d % 8 = 1 ∨ d % 8 = 3 then 1
  else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0

private def sqI (k : ℕ) : ℤ :=
  if k.sqrt ^ 2 = k then 1 else 0

private def divSum (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, chi d

private lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt b (by decide)
  revert ha hb
  generalize a % 8 = r
  generalize b % 8 = s
  intro hr hs
  interval_cases r <;> interval_cases s <;> decide

private lemma chi_pow (a k : ℕ) : chi (a ^ k) = chi a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; decide
  | succ k ih => rw [pow_succ, pow_succ, chi_mul, ih]

private lemma divSum_one : divSum 1 = 1 := by decide

private lemma divSum_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    divSum (m * n) = divSum m * divSum n := by
  unfold divSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Nat.mem_divisors] at h1 h2 ⊢
    exact ⟨mul_dvd_mul h1.1 h2.1, mul_ne_zero hm.ne' hn.ne'⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    have hd1a : p1.1 ∣ m := (Nat.mem_divisors.mp h1a).1
    have hd1b : p1.2 ∣ n := (Nat.mem_divisors.mp h1b).1
    have hd2a : p2.1 ∣ m := (Nat.mem_divisors.mp h2a).1
    have hd2b : p2.2 ∣ n := (Nat.mem_divisors.mp h2b).1
    have hc12 : Nat.Coprime p1.1 p2.2 := (hcop.coprime_dvd_left hd1a).coprime_dvd_right hd2b
    have hc21 : Nat.Coprime p2.1 p1.2 := (hcop.coprime_dvd_left hd2a).coprime_dvd_right hd1b
    have h1 : p1.1 ∣ p2.1 := hc12.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have h2 : p2.1 ∣ p1.1 := hc21.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hfst : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
    have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hd1a hm
    have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by dsimp only at heq; rw [← hfst] at heq; exact heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    have hdd : d ∣ m * n := (Nat.mem_divisors.mp hd).1
    set a := Nat.gcd d m
    set b := Nat.gcd d n
    have ham : a ∣ m := Nat.gcd_dvd_right d m
    have hbn : b ∣ n := Nat.gcd_dvd_right d n
    have had : a ∣ d := Nat.gcd_dvd_left d m
    have hbd : b ∣ d := Nat.gcd_dvd_left d n
    have hab_cop : Nat.Coprime a b := (hcop.coprime_dvd_left ham).coprime_dvd_right hbn
    have hab_dvd : a * b ∣ d := hab_cop.mul_dvd_of_dvd_of_dvd had hbd
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right d hm
    have hd_dvd_ab : d ∣ a * b := by
      have hcop_div : Nat.Coprime (d / a) (m / a) := Nat.coprime_div_gcd_div_gcd ha_pos
      have hmul_dvd : a * (d / a) ∣ a * ((m / a) * n) := by
        rw [Nat.mul_div_cancel' had, ← mul_assoc, Nat.mul_div_cancel' ham]
        exact hdd
      have hdiv_dvd : d / a ∣ (m / a) * n := (Nat.mul_dvd_mul_iff_left ha_pos).mp hmul_dvd
      have hdiv_n : d / a ∣ n := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
      have hdiv_d : d / a ∣ d := Nat.div_dvd_of_dvd had
      have hdiv_b : d / a ∣ b := Nat.dvd_gcd hdiv_d hdiv_n
      have := Nat.mul_dvd_mul_left a hdiv_b
      rwa [Nat.mul_div_cancel' had] at this
    have heq : a * b = d := Nat.dvd_antisymm hab_dvd hd_dvd_ab
    refine ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ham, hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hbn, hn.ne'⟩⟩, heq⟩
  · intro p _
    exact (chi_mul p.1 p.2).symm

private lemma divSum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    divSum (p ^ e) = ∑ k ∈ Finset.range (e + 1), chi p ^ k := by
  unfold divSum
  symm
  refine Finset.sum_nbij (fun k : ℕ => p ^ k) ?_ ?_ ?_ ?_
  · intro k hk
    have hke : k ≤ e := by rw [Finset.mem_range] at hk; omega
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p hke, pow_ne_zero e hp.ne_zero⟩
  · intro k1 _ k2 _ heq
    exact Nat.pow_right_injective hp.one_lt heq
  · intro d hd
    have hdd : d ∣ p ^ e := (Nat.mem_divisors.mp hd).1
    obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdd
    exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · intro k _
    exact (chi_pow p k).symm

private lemma divSum_prime_pow_split {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) (e : ℕ) :
    divSum (p ^ e) = (e + 1 : ℤ) := by
  rw [divSum_prime_pow hp e]
  have hchi : chi p = 1 := by unfold chi; rw [if_pos hmod]
  simp [hchi]

private lemma divSum_prime_pow_inert {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (e : ℕ) :
    divSum (p ^ e) = if Even e then 1 else 0 := by
  rw [divSum_prime_pow hp e]
  have hchi : chi p = -1 := by
    unfold chi
    rw [if_neg (by omega), if_pos hmod]
  rw [hchi]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have he1 : Even (k + k) := ⟨k, rfl⟩
      have ho : ¬ Even (k + k + 1) := by rintro ⟨m, hm⟩; omega
      rw [if_pos he1, if_neg ho, show (-1 : ℤ) ^ (k + k + 1) = -1 by
        rw [pow_succ, ← two_mul, pow_mul]; norm_num]
      ring
    · have ho : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
      have he2 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      rw [if_neg ho, if_pos he2, show (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num]
      ring

private lemma prime_dvd_choose_self {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ p.choose i := by
  have h := Nat.choose_mul_factorial_mul_factorial (le_of_lt hip)
  have hdvd : p ∣ p.choose i * i.factorial * (p - i).factorial := by
    rw [h]
    exact Nat.dvd_factorial hp.pos le_rfl
  have h1 : ¬ p ∣ i.factorial := fun hd => by
    have := hp.dvd_factorial.mp hd; omega
  have h2 : ¬ p ∣ (p - i).factorial := fun hd => by
    have := hp.dvd_factorial.mp hd; omega
  rcases hp.dvd_mul.mp hdvd with hmul | hlast
  · rcases hp.dvd_mul.mp hmul with hc | hf
    · exact hc
    · exact absurd hf h1
  · exact absurd hlast h2

private lemma freshman_zmod {p : ℕ} (hp : p.Prime) (a b : ZMod p) :
    (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [add_pow, Finset.sum_range_succ]
  rw [show Finset.range p = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_one, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self]
  have hmid : ∑ k ∈ Finset.range m,
      a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1) : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    obtain ⟨t, ht⟩ := prime_dvd_choose_self hp (by omega) (by omega : k + 1 < p)
    have hzp : ((p : ℕ) : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
    rw [ht, Nat.cast_mul, hzp, zero_mul, mul_zero]
  rw [hmid, zero_add, add_comm]

private lemma zmod_pow_p {p : ℕ} (hp : p.Prime) (x : ZMod p) : x ^ p = x := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnat : ∀ n : ℕ, (n : ZMod p) ^ p = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih => rw [Nat.cast_succ, freshman_zmod hp, ih, one_pow]
  rw [← ZMod.natCast_zmod_val x]
  exact hnat x.val

private lemma euler_criterion {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    (∃ c : ZMod p, c ^ 2 = a) ↔ a ^ ((p - 1) / 2) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2'
    · omega
    · exact hp2 h2'.symm
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by have := hp.two_le; omega
  have hh_pos : 1 ≤ h := by have := hp.two_le; omega
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le
    omega
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => ha (by rw [h0]; simp)
    have hpow : c * c ^ (2 * h) = c * 1 := by
      rw [← pow_succ', show 2 * h + 1 = p by omega, zmod_pow_p hp, mul_one]
    have hc2h : c ^ (2 * h) = 1 := mul_left_cancel₀ hc hpow
    rwa [← pow_mul]
  · intro hah
    let U : Finset (ZMod p) := Finset.univ.erase 0
    have hU_card : U.card = 2 * h := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    let Q : Finset (ZMod p) := U.image (fun x => x ^ 2)
    have hfib : ∀ y ∈ Q, (U.filter (fun u => u ^ 2 = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxU, rfl⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxU).1
      have hne : x ≠ -x := by
        intro heq
        have h2x : (2 : ZMod p) * x = 0 := by
          have hadd : x + x = 0 := by
            calc x + x = x - (-x) := by ring
              _ = x - x := congrArg (x - ·) heq.symm
              _ = 0 := sub_self x
          rwa [two_mul]
        exact (mul_eq_zero.mp h2x).elim htwo_ne hx0
      have hset : U.filter (fun u => u ^ 2 = x ^ 2) = {x, -x} := by
        ext u
        simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsq⟩
          have hfac : (u - x) * (u + x) = 0 := by
            calc (u - x) * (u + x) = u ^ 2 - x ^ 2 := by ring
              _ = 0 := sub_eq_zero.mpr hsq
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl)
          · exact ⟨hx0, rfl⟩
          · exact ⟨neg_ne_zero.mpr hx0, by ring⟩
      rw [hset, Finset.card_pair hne]
    have hU_eq : U.card = 2 * Q.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p => x ^ 2) (t := Q)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hQ_card : Q.card = h := by omega
    let P : Polynomial (ZMod p) := Polynomial.X ^ h - Polynomial.C 1
    have hP_ne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (by omega : h ≠ 0)).ne_zero
    have hP_deg : P.natDegree ≤ h := by
      calc P.natDegree
          ≤ max (Polynomial.X ^ h : Polynomial (ZMod p)).natDegree
              (Polynomial.C (1 : ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ h := by simp [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
    let R : Finset (ZMod p) := P.roots.toFinset
    have hQR : Q ⊆ R := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxU, rfl⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxU).1
      have hxpow : (x ^ 2) ^ h = 1 := by
        rw [← pow_mul]
        have hmul : x * x ^ (2 * h) = x * 1 := by
          rw [← pow_succ', show 2 * h + 1 = p by omega, zmod_pow_p hp, mul_one]
        exact mul_left_cancel₀ hx0 hmul
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, Polynomial.IsRoot, hxpow]
    have hR_le : R.card ≤ h :=
      le_trans (Multiset.toFinset_card_le _) ((Polynomial.card_roots' P).trans hP_deg)
    have hQeqR : Q = R := Finset.eq_of_subset_of_card_le hQR (by omega)
    have haR : a ∈ R := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, Polynomial.IsRoot, hah]
    rw [← hQeqR] at haR
    rcases Finset.mem_image.mp haR with ⟨c, _, hc⟩
    exact ⟨c, hc⟩

private lemma two_pow_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 2 - ((p - 1) / 2) / 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2'
    · omega
    · exact hp2 h2'.symm
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by have := hp.two_le; omega
  let f : ℕ → ℕ := fun k => if 2 * k ≤ h then 2 * k else p - 2 * k
  have hprod_bij : ∏ k ∈ Finset.Icc 1 h, ((f k : ℕ) : ZMod p) =
      ∏ k ∈ Finset.Icc 1 h, (k : ZMod p) := by
    refine Finset.prod_bij (fun k _ => f k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      dsimp only [f]
      split_ifs <;> omega
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      dsimp only [f] at heq
      split_ifs at heq <;> omega
    · intro y hy
      rw [Finset.mem_Icc] at hy
      by_cases hyv : y % 2 = 0
      · refine ⟨y / 2, Finset.mem_Icc.mpr (by omega), ?_⟩
        dsimp only [f]
        rw [if_pos (by omega)]
        omega
      · refine ⟨(p - y) / 2, Finset.mem_Icc.mpr (by omega), ?_⟩
        dsimp only [f]
        rw [if_neg (by omega)]
        omega
    · intro _ _; rfl
  have hterm : ∀ k ∈ Finset.Icc 1 h,
      (2 : ZMod p) * (k : ZMod p) =
        (if 2 * k ≤ h then (1 : ZMod p) else -1) * ((f k : ℕ) : ZMod p) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp only [f]
    split_ifs with hle
    · rw [one_mul, Nat.cast_mul]; rfl
    · have hle_p : 2 * k ≤ p := by omega
      rw [Nat.cast_sub hle_p, CharP.cast_eq_zero (ZMod p) p, zero_sub, Nat.cast_mul]
      ring
  have hcard_Icc : (Finset.Icc 1 h).card = h := by simp
  have hprod_eq : (2 : ZMod p) ^ h * (∏ k ∈ Finset.Icc 1 h, (k : ZMod p)) =
      (-1 : ZMod p) ^ (h - h / 2) * (∏ k ∈ Finset.Icc 1 h, (k : ZMod p)) := by
    calc (2 : ZMod p) ^ h * (∏ k ∈ Finset.Icc 1 h, (k : ZMod p))
        = (∏ _k ∈ Finset.Icc 1 h, (2 : ZMod p)) * (∏ k ∈ Finset.Icc 1 h, (k : ZMod p)) := by
          rw [Finset.prod_const, hcard_Icc]
      _ = ∏ k ∈ Finset.Icc 1 h, (2 : ZMod p) * (k : ZMod p) := by
          rw [Finset.prod_mul_distrib]
      _ = ∏ k ∈ Finset.Icc 1 h,
            (if 2 * k ≤ h then (1 : ZMod p) else -1) * ((f k : ℕ) : ZMod p) :=
          Finset.prod_congr rfl hterm
      _ = (∏ k ∈ Finset.Icc 1 h, if 2 * k ≤ h then (1 : ZMod p) else -1) *
            (∏ k ∈ Finset.Icc 1 h, ((f k : ℕ) : ZMod p)) := by
          rw [Finset.prod_mul_distrib]
      _ = (-1 : ZMod p) ^ (h - h / 2) * (∏ k ∈ Finset.Icc 1 h, (k : ZMod p)) := by
          rw [hprod_bij]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 h) (fun k => 2 * k ≤ h)]
          have h1 : ∏ k ∈ (Finset.Icc 1 h).filter (fun k => 2 * k ≤ h),
              (if 2 * k ≤ h then (1 : ZMod p) else -1) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            rw [if_pos (Finset.mem_filter.mp hk).2]
          have h2 : ∏ k ∈ (Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h),
              (if 2 * k ≤ h then (1 : ZMod p) else -1) =
              (-1 : ZMod p) ^ ((Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h)).card := by
            calc ∏ k ∈ (Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h),
                  (if 2 * k ≤ h then (1 : ZMod p) else -1)
                = ∏ _k ∈ (Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h), (-1 : ZMod p) :=
                  Finset.prod_congr rfl fun k hk => if_neg (Finset.mem_filter.mp hk).2
              _ = (-1 : ZMod p) ^ ((Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h)).card :=
                  Finset.prod_const _
          have hflt : (Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h) = Finset.Icc (h / 2 + 1) h := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          have hfc : ((Finset.Icc 1 h).filter (fun k => ¬ 2 * k ≤ h)).card = h - h / 2 := by
            rw [hflt, Nat.card_Icc]
            omega
          rw [h1, one_mul, h2, hfc]
  have hP_ne : ∏ k ∈ Finset.Icc 1 h, (k : ZMod p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    intro h0
    have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact mul_right_cancel₀ hP_ne hprod_eq

private lemma exists_sq_neg_two_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ c : ZMod p, c ^ 2 = -2) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2'
    · omega
    · exact hp2 h2'.symm
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  have hneg2_ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr htwo_ne
  rw [euler_criterion hp hp2 (-2) hneg2_ne]
  set h := (p - 1) / 2
  have hpow : (-2 : ZMod p) ^ h = (-1 : ZMod p) ^ (h + (h - h / 2)) := by
    rw [show (-2 : ZMod p) = (-1 : ZMod p) * 2 by ring, mul_pow, two_pow_half hp hp2, ← pow_add]
  rw [hpow]
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [heq]
        _ = 0 := add_neg_cancel 1
    exact htwo_ne this
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h1 | h3 | h5 | h7
  · have hev : Even (h + (h - h / 2)) := ⟨(h + (h - h / 2)) / 2, by omega⟩
    obtain ⟨k, hk⟩ := hev
    rw [hk, ← two_mul, pow_mul]
    simp [h1]
  · have hev : Even (h + (h - h / 2)) := ⟨(h + (h - h / 2)) / 2, by omega⟩
    obtain ⟨k, hk⟩ := hev
    rw [hk, ← two_mul, pow_mul]
    simp [h3]
  · have hodd : Odd (h + (h - h / 2)) := ⟨(h + (h - h / 2)) / 2, by omega⟩
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul]
    simp [h5, hneg1_ne1]
  · have hodd : Odd (h + (h - h / 2)) := ⟨(h + (h - h / 2)) / 2, by omega⟩
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul]
    simp [h7, hneg1_ne1]

private abbrev Z2 := Zsqrtd (-2)

private def znorm (z : Z2) : ℕ := z.re.natAbs ^ 2 + 2 * z.im.natAbs ^ 2

private def zconj (z : Z2) : Z2 := ⟨z.re, -z.im⟩

private def zofInt (k : ℤ) : Z2 := ⟨k, 0⟩

private lemma znorm_cast (z : Z2) : (znorm z : ℤ) = z.re ^ 2 + 2 * z.im ^ 2 := by
  unfold znorm
  push_cast
  simp only [sq_abs]

private lemma znorm_mul (x y : Z2) : znorm (x * y) = znorm x * znorm y := by
  have h : (znorm (x * y) : ℤ) = (znorm x * znorm y : ℤ) := by
    rw [znorm_cast, znorm_cast, znorm_cast]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  exact_mod_cast h

private lemma znorm_conj (z : Z2) : znorm (zconj z) = znorm z := by
  unfold znorm zconj
  simp [Int.natAbs_neg]

private lemma znorm_ofInt (k : ℤ) : znorm (zofInt k) = k.natAbs ^ 2 := by
  unfold znorm zofInt
  simp

private lemma znorm_one : znorm 1 = 1 := by
  unfold znorm
  simp

private lemma znorm_neg (z : Z2) : znorm (-z) = znorm z := by
  unfold znorm
  simp [Int.natAbs_neg]

private lemma znorm_pow (z : Z2) (k : ℕ) : znorm (z ^ k) = znorm z ^ k := by
  induction k with
  | zero => simp [znorm_one]
  | succ k ih => rw [pow_succ, pow_succ, znorm_mul, ih]

private lemma znorm_eq_zero (z : Z2) : znorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hz : z.re ^ 2 + 2 * z.im ^ 2 = 0 := by
      have := znorm_cast z; omega
    ext
    · simp only [Zsqrtd.re_zero]; nlinarith
    · simp only [Zsqrtd.im_zero]; nlinarith
  · rintro rfl
    unfold znorm
    simp

private lemma znorm_eq_one (z : Z2) : znorm z = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    unfold znorm at h
    have hb : z.im.natAbs = 0 := by
      by_contra hne
      have h1 : 1 ≤ z.im.natAbs := Nat.pos_of_ne_zero hne
      have h2 : 1 ≤ z.im.natAbs ^ 2 := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ z.im.natAbs * z.im.natAbs := Nat.mul_le_mul h1 h1
          _ = z.im.natAbs ^ 2 := (sq _).symm
      omega
    have ha : z.re.natAbs = 1 := by
      rw [hb] at h
      have hsq : z.re.natAbs ^ 2 = 1 := by simpa using h
      have hle : z.re.natAbs ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ z.re.natAbs := by omega
        have h4 : 4 ≤ z.re.natAbs ^ 2 := by
          calc 4 = 2 * 2 := by norm_num
            _ ≤ z.re.natAbs * z.re.natAbs := Nat.mul_le_mul h2 h2
            _ = z.re.natAbs ^ 2 := (sq _).symm
        omega
      have hge : 1 ≤ z.re.natAbs := by
        by_contra h0
        have hz0 : z.re.natAbs = 0 := by omega
        rw [hz0] at hsq
        omega
      omega
    have him0 : z.im = 0 := Int.natAbs_eq_zero.mp hb
    rcases Int.natAbs_eq z.re with h1 | h2
    · left
      rw [ha] at h1
      ext
      · simp only [Zsqrtd.re_one]; omega
      · simp only [Zsqrtd.im_one, him0]
    · right
      rw [ha] at h2
      ext
      · simp only [Zsqrtd.re_neg, Zsqrtd.re_one]; omega
      · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, neg_zero, him0]
  · rintro (rfl | rfl)
    · exact znorm_one
    · rw [znorm_neg, znorm_one]

private lemma z_mul_eq_zero {x y : Z2} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : znorm x * znorm y = 0 := by
    rw [← znorm_mul, h, (znorm_eq_zero 0).mpr rfl]
  rcases mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((znorm_eq_zero x).mp hx)
  · exact Or.inr ((znorm_eq_zero y).mp hy)

private lemma z_mul_left_cancel {x y z : Z2} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have h0 : x * (y - z) = 0 := by rw [mul_sub, h, sub_self]
  rcases z_mul_eq_zero h0 with h1 | h2
  · exact absurd h1 hx
  · exact sub_eq_zero.mp h2

private lemma zmul_conj (z : Z2) : z * zconj z = zofInt (znorm z : ℤ) := by
  ext
  · simp [zconj, zofInt, znorm_cast]
    ring
  · simp [zconj, zofInt]
    ring

private lemma zconj_mul (x y : Z2) : zconj (x * y) = zconj x * zconj y := by
  ext <;> simp [zconj] <;> ring

private lemma zconj_conj (z : Z2) : zconj (zconj z) = z := by
  ext <;> simp [zconj]

private lemma zofInt_mul (a b : ℤ) : zofInt (a * b) = zofInt a * zofInt b := by
  ext <;> simp [zofInt]

private lemma zofInt_dvd_iff (k : ℤ) (z : Z2) : zofInt k ∣ z ↔ k ∣ z.re ∧ k ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by simp [zofInt]⟩, ⟨w.im, by simp [zofInt]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [zofInt, ha, hb]⟩

private lemma znorm_dvd_of_dvd {x y : Z2} (h : x ∣ y) : znorm x ∣ znorm y := by
  rcases h with ⟨q, rfl⟩
  exact ⟨znorm q, znorm_mul x q⟩

private lemma euclid_div (x y : Z2) (hy : y ≠ 0) :
    ∃ q r : Z2, x = y * q + r ∧ znorm r < znorm y := by
  have hd_pos : 0 < znorm y := Nat.pos_of_ne_zero (fun h0 => hy ((znorm_eq_zero y).mp h0))
  set d : ℤ := (znorm y : ℤ)
  have hdZ : 0 < d := by dsimp only [d]; exact_mod_cast hd_pos
  set u : Z2 := x * zconj y
  set q1 : ℤ := (2 * u.re + d) / (2 * d)
  set q2 : ℤ := (2 * u.im + d) / (2 * d)
  set q : Z2 := ⟨q1, q2⟩
  set r : Z2 := x - y * q
  refine ⟨q, r, by dsimp only [r]; ring, ?_⟩
  have h1_dm := Int.mul_ediv_add_emod (2 * u.re + d) (2 * d)
  have h1_lo : 0 ≤ (2 * u.re + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have h1_hi : (2 * u.re + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
  have h2_dm := Int.mul_ediv_add_emod (2 * u.im + d) (2 * d)
  have h2_lo : 0 ≤ (2 * u.im + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have h2_hi : (2 * u.im + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
  have hsq1 : (2 * (u.re - d * q1)) ^ 2 ≤ d ^ 2 := by
    have hlo : -d ≤ 2 * (u.re - d * q1) := by linarith
    have hhi : 2 * (u.re - d * q1) ≤ d := by linarith
    nlinarith
  have hsq2 : (2 * (u.im - d * q2)) ^ 2 ≤ d ^ 2 := by
    have hlo : -d ≤ 2 * (u.im - d * q2) := by linarith
    have hhi : 2 * (u.im - d * q2) ≤ d := by linarith
    nlinarith
  have hrc : r * zconj y = u - zofInt d * q := by
    calc r * zconj y = x * zconj y - (y * zconj y) * q := by dsimp only [r]; ring
      _ = u - zofInt d * q := by rw [zmul_conj y]
  have hnorm_rc : (znorm (r * zconj y) : ℤ) = (u.re - d * q1) ^ 2 + 2 * (u.im - d * q2) ^ 2 := by
    rw [hrc, znorm_cast]
    simp [zofInt, q]
  have h4 : 4 * (znorm r : ℤ) * d < 4 * d * d := by
    have hmul : (znorm (r * zconj y) : ℤ) = (znorm r : ℤ) * d := by
      rw [znorm_mul, znorm_conj, Nat.cast_mul]
    nlinarith [hmul, hnorm_rc, hsq1, hsq2, hdZ]
  have hltZ : (znorm r : ℤ) < d := by nlinarith [h4, hdZ]
  dsimp only [d] at hltZ
  exact_mod_cast hltZ

private lemma bezout (x y : Z2) : ∃ g u v : Z2, g ∣ x ∧ g ∣ y ∧ u * x + v * y = g := by
  have hmain : ∀ k : ℕ, ∀ x y : Z2, znorm y = k → ∃ g u v : Z2, g ∣ x ∧ g ∣ y ∧ u * x + v * y = g := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hn
      by_cases hy : y = 0
      · subst hy
        exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩
      · obtain ⟨q, r, hqr, hrlt⟩ := euclid_div x y hy
        rw [hn] at hrlt
        obtain ⟨g, u, v, hgy, hgr, huv⟩ := ih (znorm r) hrlt y r rfl
        refine ⟨g, v, u - v * q, ?_, hgy, ?_⟩
        · rw [hqr]; exact dvd_add (dvd_mul_of_dvd_left hgy q) hgr
        · calc v * x + (u - v * q) * y = u * y + v * (x - y * q) := by ring
            _ = u * y + v * r := by rw [hqr]; ring
            _ = g := huv
  exact hmain (znorm y) x y rfl

private def Z2Irred (π : Z2) : Prop :=
  1 < znorm π ∧ ∀ a b : Z2, π = a * b → znorm a = 1 ∨ znorm b = 1

private lemma euclid_lemma {π x y : Z2} (hπ : Z2Irred π) (h : π ∣ x * y) : π ∣ x ∨ π ∣ y := by
  obtain ⟨g, u, v, hgπ, hgx, huv⟩ := bezout π x
  rcases hgπ with ⟨w, hw⟩
  rcases hπ.2 g w hw with hg1 | hw1
  · right
    rcases (znorm_eq_one g).mp hg1 with rfl | rfl
    · rcases h with ⟨t, ht⟩
      refine ⟨u * y + v * t, ?_⟩
      calc y = (u * π + v * x) * y := by rw [huv, one_mul]
        _ = u * π * y + v * (x * y) := by ring
        _ = u * π * y + v * (π * t) := by rw [ht]
        _ = π * (u * y + v * t) := by ring
    · rcases h with ⟨t, ht⟩
      refine ⟨-(u * y + v * t), ?_⟩
      calc y = -(u * π + v * x) * y := by rw [huv]; ring
        _ = -(u * π * y + v * (x * y)) := by ring
        _ = -(u * π * y + v * (π * t)) := by rw [ht]
        _ = π * -(u * y + v * t) := by ring
  · left
    rcases (znorm_eq_one w).mp hw1 with rfl | rfl
    · rwa [hw, mul_one]
    · rcases hgx with ⟨t, ht⟩
      exact ⟨-t, by rw [ht, hw]; ring⟩

private lemma exists_irred_dvd (z : Z2) (hz : 1 < znorm z) : ∃ π : Z2, Z2Irred π ∧ π ∣ z := by
  have hmain : ∀ k : ℕ, ∀ z : Z2, znorm z = k → 1 < znorm z → ∃ π : Z2, Z2Irred π ∧ π ∣ z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hn hz'
      by_cases hirr : Z2Irred z
      · exact ⟨z, hirr, dvd_refl z⟩
      · unfold Z2Irred at hirr
        push_neg at hirr
        obtain ⟨a, b, hab, ha1, hb1⟩ := hirr hz'
        have hmul : znorm a * znorm b = k := by rw [← znorm_mul, ← hab, hn]
        have ha_pos : 0 < znorm a := by
          by_contra h0; have : znorm a = 0 := by omega
          rw [this, zero_mul] at hmul; omega
        have hb_pos : 0 < znorm b := by
          by_contra h0; have : znorm b = 0 := by omega
          rw [this, mul_zero] at hmul; omega
        have ha_gt : 1 < znorm a := by omega
        have hb_ge2 : 2 ≤ znorm b := by omega
        have ha_lt : znorm a < k := by
          have := Nat.mul_le_mul_left (znorm a) hb_ge2
          omega
        obtain ⟨π, hπ, hπa⟩ := ih (znorm a) ha_lt a rfl ha_gt
        exact ⟨π, hπ, dvd_trans hπa ⟨b, hab⟩⟩
  exact hmain (znorm z) z rfl hz

private lemma irred_dvd_nat_factor {π : Z2} (hπ : Z2Irred π) :
    ∀ m : ℕ, 1 < m → π ∣ zofInt (m : ℤ) → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ π ∣ zofInt (p : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hdvd
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_refl m, hdvd⟩
    · set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      set m' := m / q
      have hm_eq : m = q * m' := (Nat.mul_div_cancel' hq_dvd).symm
      have hm'_gt : 1 < m' := by
        cases hm'_val : m' with
        | zero => rw [hm'_val, mul_zero] at hm_eq; omega
        | succ k =>
          cases k with
          | zero => rw [hm'_val, Nat.zero_add, mul_one] at hm_eq; exact absurd (hm_eq ▸ hq_prime) hp
          | succ k' => exact Nat.succ_lt_succ (Nat.succ_pos k')
      have hm'_lt : m' < m := by
        have := Nat.mul_le_mul_right m' hq_prime.two_le
        omega
      have hprod : zofInt (m : ℤ) = zofInt (q : ℤ) * zofInt (m' : ℤ) := by
        rw [← zofInt_mul, hm_eq, Nat.cast_mul]
      rw [hprod] at hdvd
      rcases euclid_lemma hπ hdvd with hq | hm'
      · exact ⟨q, hq_prime, hq_dvd, hq⟩
      · obtain ⟨p, hp', hpm', hπp⟩ := ih m' hm'_lt hm'_gt hm'
        exact ⟨p, hp', dvd_trans hpm' (Nat.div_dvd_of_dvd hq_dvd), hπp⟩

private lemma irred_norm_prime_or_sq {π : Z2} (hπ : Z2Irred π) :
    ∃ p : ℕ, p.Prime ∧ (znorm π = p ∨ znorm π = p ^ 2) := by
  have hdvd : π ∣ zofInt (znorm π : ℤ) := ⟨zconj π, (zmul_conj π).symm⟩
  obtain ⟨p, hp, _, hπp⟩ := irred_dvd_nat_factor hπ (znorm π) hπ.1 hdvd
  have hndvd : znorm π ∣ p ^ 2 := by
    have := znorm_dvd_of_dvd hπp
    simpa [znorm_ofInt] using this
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp).mp hndvd
  have hk0 : k ≠ 0 := fun h0 => by rw [h0, pow_zero] at hk; have := hπ.1; omega
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl
  · exact ⟨p, hp, Or.inl (by simpa using hk)⟩
  · exact ⟨p, hp, Or.inr hk⟩

private lemma split_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (z : Z2) (hz : znorm z = m * n) :
    ∃ x y : Z2, z = x * y ∧ znorm x = m ∧ znorm y = n := by
  have hmain : ∀ k : ℕ, ∀ {m n : ℕ} (_ : Nat.Coprime m n) (z : Z2),
      znorm z = k → znorm z = m * n → ∃ x y : Z2, z = x * y ∧ znorm x = m ∧ znorm y = n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m n hcop z hk hz
      by_cases hm1 : m = 1
      · subst hm1
        exact ⟨1, z, by ring, znorm_one, by simpa using hz⟩
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨z, 1, by ring, by simpa using hz, znorm_one⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hn1' : n = 1 := by simpa using hcop
        exact absurd hn1' hn1
      by_cases hn0 : n = 0
      · subst hn0
        have hm1' : m = 1 := by simpa using hcop
        exact absurd hm1' hm1
      have hgt : 1 < znorm z := by
        have h2m : 2 ≤ m := by omega
        have h2n : 2 ≤ n := by omega
        have := Nat.mul_le_mul h2m h2n
        omega
      obtain ⟨π, hπ, ⟨w, hw⟩⟩ := exists_irred_dvd z hgt
      obtain ⟨p, hp, hpnorm⟩ := irred_norm_prime_or_sq hπ
      have hπ_dvd_mn : znorm π ∣ m * n := by rw [← hz, hw, znorm_mul]; exact dvd_mul_right _ _
      have hp_dvd_mn : p ∣ m * n := by
        rcases hpnorm with h1 | h2
        · rwa [← h1]
        · exact dvd_trans ⟨p, by ring⟩ (h2 ▸ hπ_dvd_mn)
      rcases hp.dvd_mul.mp hp_dvd_mn with hpm | hpn
      · have hp_ndvd_n : ¬ p ∣ n := fun h => by
          have := Nat.dvd_gcd hpm h
          rw [hcop.gcd_eq_one] at this
          have := Nat.dvd_one.mp this
          have := hp.two_le; omega
        have hcop_πn : Nat.Coprime (znorm π) n := by
          rcases hpnorm with h1 | h2
          · rw [h1]; exact hp.coprime_iff_not_dvd.mpr hp_ndvd_n
          · rw [h2]; exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_n).pow_left 2
        have hπ_dvd_m : znorm π ∣ m := hcop_πn.dvd_of_dvd_mul_right hπ_dvd_mn
        obtain ⟨m', hm'⟩ := hπ_dvd_m
        have hw_norm : znorm w = m' * n := by
          have h1 : znorm π * znorm w = znorm π * (m' * n) := by
            rw [← znorm_mul, ← hw, hz, hm', mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by have := hπ.1; omega) h1
        have hw_lt : znorm w < k := by
          rw [← hk, hw, znorm_mul]
          have hw_pos : 0 < znorm w := by
            rw [hw_norm]
            have : 0 < m' := by
              by_contra h0; have : m' = 0 := by omega
              rw [this, mul_zero] at hm'; exact hm0 hm'
            exact Nat.mul_pos this (by omega)
          have h2 : 2 ≤ znorm π := hπ.1
          have := Nat.mul_le_mul_right (znorm w) h2
          omega
        have hcop' : Nat.Coprime m' n := hcop.coprime_dvd_left ⟨znorm π, by rw [hm', mul_comm]⟩
        obtain ⟨x', y, hxy, hx', hy⟩ := ih (znorm w) hw_lt hcop' w rfl hw_norm
        refine ⟨π * x', y, ?_, ?_, hy⟩
        · rw [hw, hxy]; ring
        · rw [znorm_mul, hx', hm']
      · have hp_ndvd_m : ¬ p ∣ m := fun h => by
          have := Nat.dvd_gcd h hpn
          rw [hcop.gcd_eq_one] at this
          have := Nat.dvd_one.mp this
          have := hp.two_le; omega
        have hcop_πm : Nat.Coprime (znorm π) m := by
          rcases hpnorm with h1 | h2
          · rw [h1]; exact hp.coprime_iff_not_dvd.mpr hp_ndvd_m
          · rw [h2]; exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left 2
        have hπ_dvd_n : znorm π ∣ n := hcop_πm.dvd_of_dvd_mul_left hπ_dvd_mn
        obtain ⟨n', hn'⟩ := hπ_dvd_n
        have hw_norm : znorm w = m * n' := by
          have h1 : znorm π * znorm w = znorm π * (m * n') := by
            rw [← znorm_mul, ← hw, hz, hn']; ring
          exact Nat.eq_of_mul_eq_mul_left (by have := hπ.1; omega) h1
        have hw_lt : znorm w < k := by
          rw [← hk, hw, znorm_mul]
          have hw_pos : 0 < znorm w := by
            rw [hw_norm]
            have : 0 < n' := by
              by_contra h0; have : n' = 0 := by omega
              rw [this, mul_zero] at hn'; exact hn0 hn'
            exact Nat.mul_pos (by omega) this
          have h2 : 2 ≤ znorm π := hπ.1
          have := Nat.mul_le_mul_right (znorm w) h2
          omega
        have hcop' : Nat.Coprime m n' := hcop.coprime_dvd_right ⟨znorm π, by rw [hn', mul_comm]⟩
        obtain ⟨x, y', hxy, hx, hy'⟩ := ih (znorm w) hw_lt hcop' w rfl hw_norm
        refine ⟨x, π * y', ?_, hx, ?_⟩
        · rw [hw, hxy]; ring
        · rw [znorm_mul, hy', hn']
  exact hmain (znorm z) hcop z rfl hz

private def repSet (m : ℕ) : Finset Z2 :=
  (((Finset.Icc (-(m : ℤ)) (m : ℤ)) ×ˢ (Finset.Icc (-(m : ℤ)) (m : ℤ))).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : Z2))).filter (fun z => znorm z = m)

private lemma mem_repSet {m : ℕ} {z : Z2} : z ∈ repSet m ↔ znorm z = m := by
  unfold repSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hz
    refine ⟨⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by ext <;> rfl⟩, hz⟩
    · have h1 : z.re ^ 2 + 2 * z.im ^ 2 = (m : ℤ) := by rw [← znorm_cast, hz]
      nlinarith
    · have h1 : z.re ^ 2 + 2 * z.im ^ 2 = (m : ℤ) := by rw [← znorm_cast, hz]
      nlinarith
    · have h1 : z.re ^ 2 + 2 * z.im ^ 2 = (m : ℤ) := by rw [← znorm_cast, hz]
      nlinarith
    · have h1 : z.re ^ 2 + 2 * z.im ^ 2 = (m : ℤ) := by rw [← znorm_cast, hz]
      nlinarith

private def r2 (m : ℕ) : ℕ := (repSet m).card

private lemma r2_one : r2 1 = 2 := by
  unfold r2
  have hset : repSet 1 = {(1 : Z2), (-1 : Z2)} := by
    ext z
    rw [mem_repSet, znorm_eq_one, Finset.mem_insert, Finset.mem_singleton]
  have hne : (1 : Z2) ≠ (-1 : Z2) := by
    intro h
    have := congrArg Zsqrtd.re h
    simp at this
  rw [hset, Finset.card_pair hne]

private lemma r2_mul_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    2 * r2 (m * n) = r2 m * r2 n := by
  unfold r2
  rw [← Finset.card_product]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Z2 × Z2 => p.1 * p.2) (t := repSet (m * n))
    (fun p hp => by
      simp only [Finset.mem_coe, Finset.mem_product, mem_repSet] at hp ⊢
      rw [znorm_mul, hp.1, hp.2])]
  have hfib : ∀ z ∈ repSet (m * n),
      ((repSet m ×ˢ repSet n).filter (fun p => p.1 * p.2 = z)).card = 2 := by
    intro z hz
    rw [mem_repSet] at hz
    obtain ⟨x0, y0, hxy0, hx0, hy0⟩ := split_coprime hcop z hz
    have hx0_ne : x0 ≠ 0 := fun h0 => by rw [h0, (znorm_eq_zero 0).mpr rfl] at hx0; omega
    have hne : (x0, y0) ≠ (-x0, -y0) := by
      intro heq
      have h1 : x0 = -x0 := congrArg Prod.fst heq
      have hra : x0.re = -x0.re := congrArg Zsqrtd.re h1
      have hrb : x0.im = -x0.im := congrArg Zsqrtd.im h1
      apply hx0_ne
      ext <;> simp <;> omega
    have hset : (repSet m ×ˢ repSet n).filter (fun p => p.1 * p.2 = z) = {(x0, y0), (-x0, -y0)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_repSet, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hprod⟩
        obtain ⟨g, u, v, hgx0, hgy, huv⟩ := bezout x0 y
        have hg1 : znorm g = 1 := by
          have hd1 : znorm g ∣ m := hx0 ▸ znorm_dvd_of_dvd hgx0
          have hd2 : znorm g ∣ n := hy ▸ znorm_dvd_of_dvd hgy
          have hd := Nat.dvd_gcd hd1 hd2
          rw [hcop.gcd_eq_one] at hd
          exact Nat.dvd_one.mp hd
        have hx0_dvd_x : x0 ∣ x := by
          rcases (znorm_eq_one g).mp hg1 with hg | hg
          · refine ⟨u * x + v * y0, ?_⟩
            calc x = (u * x0 + v * y) * x := by rw [huv, hg, one_mul]
              _ = u * x0 * x + v * (x * y) := by ring
              _ = u * x0 * x + v * (x0 * y0) := by rw [hprod, hxy0]
              _ = x0 * (u * x + v * y0) := by ring
          · refine ⟨-(u * x + v * y0), ?_⟩
            calc x = -(u * x0 + v * y) * x := by rw [huv, hg]; ring
              _ = -(u * x0 * x + v * (x * y)) := by ring
              _ = -(u * x0 * x + v * (x0 * y0)) := by rw [hprod, hxy0]
              _ = x0 * -(u * x + v * y0) := by ring
        rcases hx0_dvd_x with ⟨w, hw⟩
        have hw1 : znorm w = 1 := by
          have : m * 1 = m * znorm w := by
            calc m * 1 = znorm x := by rw [mul_one, hx]
              _ = znorm (x0 * w) := by rw [hw]
              _ = znorm x0 * znorm w := znorm_mul x0 w
              _ = m * znorm w := by rw [hx0]
          exact (Nat.eq_of_mul_eq_mul_left hm this).symm
        rcases (znorm_eq_one w).mp hw1 with rfl | rfl
        · left
          have hx_eq : x = x0 := by rw [hw, mul_one]
          have hy_eq : y = y0 := z_mul_left_cancel hx0_ne (by
            calc x0 * y = x * y := by rw [hx_eq]
              _ = z := hprod
              _ = x0 * y0 := hxy0)
          exact ⟨hx_eq, hy_eq⟩
        · right
          have hx_eq : x = -x0 := by rw [hw]; ring
          have hy_eq : y = -y0 := by
            have : x0 * (-y) = x0 * y0 := by
              calc x0 * (-y) = (-x0) * y := by ring
                _ = x * y := by rw [hx_eq]
                _ = x0 * y0 := by rw [hprod, hxy0]
            have hny := z_mul_left_cancel hx0_ne this
            calc y = -(-y) := (neg_neg y).symm
              _ = -y0 := by rw [hny]
          exact ⟨hx_eq, hy_eq⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hx0, hy0⟩, hxy0.symm⟩
        · exact ⟨⟨by rw [znorm_neg, hx0], by rw [znorm_neg, hy0]⟩, by rw [neg_mul_neg, hxy0]⟩
    rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma r2_prime_pow_inert {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (e : ℕ) :
    r2 (p ^ e) = if Even e then 2 else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp_dvd_both : ∀ z : Z2, p ∣ znorm z → zofInt (p : ℤ) ∣ z := by
    intro z hdz
    have hdzZ : (p : ℤ) ∣ z.re ^ 2 + 2 * z.im ^ 2 := by
      rw [← znorm_cast]; exact_mod_cast hdz
    have h0 : (z.re : ZMod p) ^ 2 + 2 * (z.im : ZMod p) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdzZ
      simpa using this
    have him : (p : ℤ) ∣ z.im := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_contra hne
      have hsq : ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) ^ 2 = -2 := by
        have h1 : (z.re : ZMod p) ^ 2 = -2 * (z.im : ZMod p) ^ 2 := by
          rw [eq_neg_of_add_eq_zero_left h0]; ring
        rw [mul_pow, h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
      have hbad := (exists_sq_neg_two_iff hp hp2).mp ⟨_, hsq⟩
      omega
    have hre : (p : ℤ) ∣ z.re := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have him0 : (z.im : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr him
      rw [him0] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
      exact eq_zero_of_pow_eq_zero h0
    exact (zofInt_dvd_iff (p : ℤ) z).mpr ⟨hre, him⟩
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rcases e with _ | _ | e
    · simp [r2_one]
    · have hne_ev : ¬ Even 1 := by rintro ⟨k, hk⟩; omega
      rw [if_neg hne_ev]
      unfold r2
      have hemp : repSet (p ^ 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_repSet, pow_one] at hz
        have hd : zofInt (p : ℤ) ∣ z := hp_dvd_both z (hz ▸ dvd_refl p)
        have hnd : p ^ 2 ∣ p := by
          have := znorm_dvd_of_dvd hd
          simpa [znorm_ofInt, hz] using this
        have hle := Nat.le_of_dvd hp.pos hnd
        have h2p := Nat.mul_le_mul_right p hp.two_le
        rw [sq] at hle
        omega
      rw [hemp, Finset.card_empty]
    · have hev_iff : Even (e + 2) ↔ Even e := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      have hcard : r2 (p ^ (e + 2)) = r2 (p ^ e) := by
        unfold r2
        symm
        refine Finset.card_bij (fun z _ => zofInt (p : ℤ) * z) ?_ ?_ ?_
        · intro z hz
          rw [mem_repSet] at hz ⊢
          rw [znorm_mul, znorm_ofInt, Int.natAbs_natCast, hz, pow_add]
          ring
        · intro z1 _ z2 _ heq
          have hp_ne : zofInt (p : ℤ) ≠ 0 := by
            intro h0
            have := congrArg Zsqrtd.re h0
            simp [zofInt] at this
            exact hp.ne_zero this
          exact z_mul_left_cancel hp_ne heq
        · intro w hw
          rw [mem_repSet] at hw
          have hpw : p ∣ znorm w := by
            rw [hw, pow_add]; exact dvd_mul_of_dvd_right ⟨p, by ring⟩ _
          obtain ⟨z, rfl⟩ := hp_dvd_both w hpw
          refine ⟨z, mem_repSet.mpr ?_, rfl⟩
          rw [znorm_mul, znorm_ofInt, Int.natAbs_natCast, pow_add] at hw
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hw, mul_comm])
      rw [hcard, ih e (by omega)]
      by_cases he : Even e
      · rw [if_pos he, if_pos (hev_iff.mpr he)]
      · rw [if_neg he, if_neg (fun h => he (hev_iff.mp h))]

private lemma r2_prime_pow_split {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) (e : ℕ) :
    r2 (p ^ e) = 2 * (e + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc⟩ := (exists_sq_neg_two_iff hp hp2).mpr hmod
  set x : ℤ := (c.val : ℤ)
  have hpx : (p : ℤ) ∣ x ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcx : (x : ZMod p) = c := by simp [x]
    simp [hcx, hc]
  obtain ⟨π, u, v, hπp, hπx, huv⟩ := bezout (zofInt (p : ℤ)) ⟨x, 1⟩
  have hπ_norm : znorm π = p := by
    have hnd : znorm π ∣ p ^ 2 := by
      have := znorm_dvd_of_dvd hπp
      simpa [znorm_ofInt] using this
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp).mp hnd
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      have h1 : zofInt (p : ℤ) ∣ (⟨x, -1⟩ : Z2) := by
        obtain ⟨t, ht⟩ := hpx
        have hxx : (⟨x, 1⟩ : Z2) * ⟨x, -1⟩ = zofInt (p : ℤ) * zofInt t := by
          ext <;> simp [zofInt] <;> linarith
        rcases (znorm_eq_one π).mp hk with hπ1 | hπn1
        · refine ⟨u * ⟨x, -1⟩ + v * zofInt t, ?_⟩
          calc (⟨x, -1⟩ : Z2) = (u * zofInt (p : ℤ) + v * ⟨x, 1⟩) * ⟨x, -1⟩ := by rw [huv, hπ1, one_mul]
            _ = u * zofInt (p : ℤ) * ⟨x, -1⟩ + v * ((⟨x, 1⟩ : Z2) * ⟨x, -1⟩) := by ring
            _ = u * zofInt (p : ℤ) * ⟨x, -1⟩ + v * (zofInt (p : ℤ) * zofInt t) := by rw [hxx]
            _ = zofInt (p : ℤ) * (u * ⟨x, -1⟩ + v * zofInt t) := by ring
        · refine ⟨-(u * ⟨x, -1⟩ + v * zofInt t), ?_⟩
          calc (⟨x, -1⟩ : Z2) = -(u * zofInt (p : ℤ) + v * ⟨x, 1⟩) * ⟨x, -1⟩ := by rw [huv, hπn1]; ring
            _ = -(u * zofInt (p : ℤ) * ⟨x, -1⟩ + v * ((⟨x, 1⟩ : Z2) * ⟨x, -1⟩)) := by ring
            _ = -(u * zofInt (p : ℤ) * ⟨x, -1⟩ + v * (zofInt (p : ℤ) * zofInt t)) := by rw [hxx]
            _ = zofInt (p : ℤ) * -(u * ⟨x, -1⟩ + v * zofInt t) := by ring
      have hdiv1 := ((zofInt_dvd_iff (p : ℤ) ⟨x, -1⟩).mp h1).2
      have h1N : p ∣ 1 := by
        rcases dvd_neg.mp hdiv1 with ⟨t, ht⟩
        refine ⟨t.natAbs, ?_⟩
        have := congrArg Int.natAbs ht
        simpa [Int.natAbs_mul] using this
      have hle := Nat.le_of_dvd (by decide) h1N
      have := hp.two_le
      omega
    have hk2 : k ≠ 2 := by
      intro h2
      rw [h2] at hk
      rcases hπp with ⟨w, hw⟩
      have hw1 : znorm w = 1 := by
        have : p ^ 2 * 1 = p ^ 2 * znorm w := by
          calc p ^ 2 * 1 = znorm (zofInt (p : ℤ)) := by rw [mul_one, znorm_ofInt, Int.natAbs_natCast]
            _ = znorm (π * w) := by rw [hw]
            _ = znorm π * znorm w := znorm_mul π w
            _ = p ^ 2 * znorm w := by rw [hk]
        exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this).symm
      have hp_dvd_x1 : zofInt (p : ℤ) ∣ (⟨x, 1⟩ : Z2) := by
        rcases (znorm_eq_one w).mp hw1 with rfl | rfl
        · rwa [hw, mul_one]
        · rcases hπx with ⟨t, ht⟩
          exact ⟨-t, by rw [ht, hw]; ring⟩
      have hdiv1 := ((zofInt_dvd_iff (p : ℤ) ⟨x, 1⟩).mp hp_dvd_x1).2
      have h1N : p ∣ 1 := by
        rcases hdiv1 with ⟨t, ht⟩
        refine ⟨t.natAbs, ?_⟩
        have := congrArg Int.natAbs ht
        simpa [Int.natAbs_mul] using this
      have hle := Nat.le_of_dvd (by decide) h1N
      have := hp.two_le
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hk
    exact hk
  have hπ_irred : Z2Irred π := by
    refine ⟨by rw [hπ_norm]; exact hp.one_lt, fun a b hab => ?_⟩
    have hm : znorm a * znorm b = p := by rw [← znorm_mul, ← hab, hπ_norm]
    rcases (Nat.dvd_prime hp).mp ⟨znorm b, hm.symm⟩ with ha | ha
    · exact Or.inl ha
    · right
      have : p * 1 = p * znorm b := by
        calc p * 1 = p := mul_one p
          _ = znorm a * znorm b := hm.symm
          _ = p * znorm b := by rw [ha]
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
  have hπ_ne_conj : ¬ π ∣ zconj π := by
    rintro ⟨w, hw⟩
    have hw1 : znorm w = 1 := by
      have : p * 1 = p * znorm w := by
        calc p * 1 = znorm (zconj π) := by rw [mul_one, znorm_conj, hπ_norm]
          _ = znorm (π * w) := by rw [hw]
          _ = znorm π * znorm w := znorm_mul π w
          _ = p * znorm w := by rw [hπ_norm]
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
    rcases (znorm_eq_one w).mp hw1 with rfl | rfl
    · rw [mul_one] at hw
      have him0 : π.im = 0 := by
        have := congrArg Zsqrtd.im hw; simp [zconj] at this; omega
      have hsq : π.re.natAbs ^ 2 = p := by
        have := hπ_norm; unfold znorm at this; simp [him0] at this; exact this
      have hndvd : π.re.natAbs ∣ p := ⟨π.re.natAbs, by rw [← hsq, sq]⟩
      rcases (Nat.dvd_prime hp).mp hndvd with h1 | hp'
      · rw [h1] at hsq; have := hp.two_le; omega
      · rw [hp', sq] at hsq
        have h2p := Nat.mul_le_mul_right p hp.two_le
        omega
    · have hre0 : π.re = 0 := by
        have := congrArg Zsqrtd.re hw; simp [zconj] at this; omega
      have h2sq : 2 * π.im.natAbs ^ 2 = p := by
        have := hπ_norm; unfold znorm at this; simp [hre0] at this; exact this
      have h2p : 2 ∣ p := ⟨π.im.natAbs ^ 2, h2sq.symm⟩
      rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
      · omega
      · exact hp2 h2.symm
  have hπ_ne : π ≠ 0 := fun h0 => by rw [h0, (znorm_eq_zero 0).mpr rfl] at hπ_norm; exact hp.ne_zero hπ_norm.symm
  have hcπ_ne : zconj π ≠ 0 := fun h0 => by
    have := znorm_conj π; rw [h0, (znorm_eq_zero 0).mpr rfl, hπ_norm] at this; exact hp.ne_zero this.symm
  have hπ_ndvd_pow : ∀ k : ℕ, 1 ≤ k → ¬ π ∣ zconj π ^ k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hd
      rw [pow_succ] at hd
      rcases euclid_lemma hπ_irred hd with h1 | h2
      · by_cases hk0 : k = 0
        · subst hk0
          have h1' : znorm π ∣ 1 := by simpa [znorm_one] using znorm_dvd_of_dvd h1
          rw [hπ_norm] at h1'; have := Nat.le_of_dvd (by decide) h1'; have := hp.two_le; omega
        · exact ih (by omega) h1
      · exact hπ_ne_conj h2
  have hsurj : ∀ (m : ℕ) (z : Z2), znorm z = p ^ m →
      ∃ (s : Bool) (k : ℕ), k ≤ m ∧ z = (if s then (1 : Z2) else -1) * π ^ k * zconj π ^ (m - k) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero] at hz
      rcases (znorm_eq_one z).mp hz with rfl | rfl
      · exact ⟨true, 0, le_rfl, by simp⟩
      · exact ⟨false, 0, le_rfl, by simp⟩
    | succ m ih =>
      intro z hz
      have hdiv_prod : π ∣ z * zconj z := by
        rw [zmul_conj z, hz, pow_succ, Nat.cast_mul, zofInt_mul]
        exact dvd_mul_of_dvd_right ⟨zconj π, by rw [zmul_conj π, hπ_norm]⟩ _
      rcases euclid_lemma hπ_irred hdiv_prod with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hwn : znorm w = p ^ m := by
          have : p * znorm w = p * p ^ m := by
            calc p * znorm w = znorm π * znorm w := by rw [hπ_norm]
              _ = znorm (π * w) := (znorm_mul π w).symm
              _ = znorm z := by rw [← hw]
              _ = p ^ (m + 1) := hz
              _ = p * p ^ m := by rw [pow_succ']
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨s, k, hkm, hweq⟩ := ih w hwn
        refine ⟨s, k + 1, by omega, ?_⟩
        rw [hw, hweq, Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
      · have hcz : zconj π ∣ z := by
          refine ⟨zconj w, ?_⟩
          have hc' := congrArg zconj hw
          rw [zconj_conj, zconj_mul] at hc'
          exact hc'
        rcases hcz with ⟨w', hw'⟩
        have hwn : znorm w' = p ^ m := by
          have : p * znorm w' = p * p ^ m := by
            calc p * znorm w' = znorm (zconj π) * znorm w' := by rw [znorm_conj, hπ_norm]
              _ = znorm (zconj π * w') := (znorm_mul (zconj π) w').symm
              _ = znorm z := by rw [← hw']
              _ = p ^ (m + 1) := hz
              _ = p * p ^ m := by rw [pow_succ']
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨s, k, hkm, hweq⟩ := ih w' hwn
        refine ⟨s, k, by omega, ?_⟩
        rw [hw', hweq, show m + 1 - k = (m - k) + 1 by omega, pow_succ]
        ring
  unfold r2
  have hcard : (repSet (p ^ e)).card = (Finset.univ : Finset (Bool × Fin (e + 1))).card := by
    symm
    refine Finset.card_bij
      (fun (x : Bool × Fin (e + 1)) _ =>
        (if x.1 then (1 : Z2) else -1) * π ^ x.2.val * zconj π ^ (e - x.2.val)) ?_ ?_ ?_
    · intro x _
      rw [mem_repSet, znorm_mul, znorm_mul, znorm_pow, znorm_pow, znorm_conj, hπ_norm]
      have h1 : znorm (if x.1 then (1 : Z2) else -1) = 1 := by
        cases x.1 <;> simp [znorm_one, znorm_neg]
      rw [h1, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp x.2.isLt)]
    · intro x1 _ x2 _ heq
      rcases x1 with ⟨s1, k1⟩
      rcases x2 with ⟨s2, k2⟩
      dsimp only at heq
      have hkeq : k1.val = k2.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (π ^ k1.val * zconj π ^ (e - k2.val)) *
              ((if s1 then (1 : Z2) else -1) * zconj π ^ (k2.val - k1.val)) =
              (π ^ k1.val * zconj π ^ (e - k2.val)) *
              ((if s2 then (1 : Z2) else -1) * π ^ (k2.val - k1.val)) := by
            have ha1 : e - k1.val = (e - k2.val) + (k2.val - k1.val) := by omega
            have ha2 : k2.val = k1.val + (k2.val - k1.val) := by omega
            calc (π ^ k1.val * zconj π ^ (e - k2.val)) *
                  ((if s1 then (1 : Z2) else -1) * zconj π ^ (k2.val - k1.val))
                = (if s1 then (1 : Z2) else -1) * π ^ k1.val *
                  (zconj π ^ (e - k2.val) * zconj π ^ (k2.val - k1.val)) := by ring
              _ = (if s1 then (1 : Z2) else -1) * π ^ k1.val * zconj π ^ (e - k1.val) := by
                  rw [← pow_add, ← ha1]
              _ = (if s2 then (1 : Z2) else -1) * π ^ k2.val * zconj π ^ (e - k2.val) := heq
              _ = (if s2 then (1 : Z2) else -1) * (π ^ k1.val * π ^ (k2.val - k1.val)) *
                  zconj π ^ (e - k2.val) := by rw [← pow_add, ← ha2]
              _ = (π ^ k1.val * zconj π ^ (e - k2.val)) *
                  ((if s2 then (1 : Z2) else -1) * π ^ (k2.val - k1.val)) := by ring
          have hne_fac : π ^ k1.val * zconj π ^ (e - k2.val) ≠ 0 := by
            intro h0
            rcases z_mul_eq_zero h0 with h' | h'
            · have := znorm_pow π k1.val
              rw [h', (znorm_eq_zero 0).mpr rfl, hπ_norm] at this
              exact pow_ne_zero k1.val hp.ne_zero this.symm
            · have := znorm_pow (zconj π) (e - k2.val)
              rw [h', (znorm_eq_zero 0).mpr rfl, znorm_conj, hπ_norm] at this
              exact pow_ne_zero (e - k2.val) hp.ne_zero this.symm
          have hcancel := z_mul_left_cancel hne_fac h1
          have hπdvd : π ∣ zconj π ^ (k2.val - k1.val) := by
            obtain ⟨d, hd⟩ : ∃ d, k2.val - k1.val = d + 1 := ⟨k2.val - k1.val - 1, by omega⟩
            refine ⟨(if s1 then (1 : Z2) else -1) * (if s2 then (1 : Z2) else -1) * π ^ d, ?_⟩
            have hsq : (if s1 then (1 : Z2) else -1) * (if s1 then (1 : Z2) else -1) = 1 := by
              cases s1 <;> simp
            calc zconj π ^ (k2.val - k1.val)
                = (if s1 then (1 : Z2) else -1) * ((if s1 then (1 : Z2) else -1) * zconj π ^ (k2.val - k1.val)) := by
                  rw [← mul_assoc, hsq, one_mul]
              _ = (if s1 then (1 : Z2) else -1) * ((if s2 then (1 : Z2) else -1) * π ^ (k2.val - k1.val)) := by
                  rw [hcancel]
              _ = π * ((if s1 then (1 : Z2) else -1) * (if s2 then (1 : Z2) else -1) * π ^ d) := by
                  rw [hd, pow_succ]; ring
          exact hπ_ndvd_pow (k2.val - k1.val) (by omega) hπdvd
        · have h1 : (π ^ k2.val * zconj π ^ (e - k1.val)) *
              ((if s2 then (1 : Z2) else -1) * zconj π ^ (k1.val - k2.val)) =
              (π ^ k2.val * zconj π ^ (e - k1.val)) *
              ((if s1 then (1 : Z2) else -1) * π ^ (k1.val - k2.val)) := by
            have ha1 : e - k2.val = (e - k1.val) + (k1.val - k2.val) := by omega
            have ha2 : k1.val = k2.val + (k1.val - k2.val) := by omega
            calc (π ^ k2.val * zconj π ^ (e - k1.val)) *
                  ((if s2 then (1 : Z2) else -1) * zconj π ^ (k1.val - k2.val))
                = (if s2 then (1 : Z2) else -1) * π ^ k2.val *
                  (zconj π ^ (e - k1.val) * zconj π ^ (k1.val - k2.val)) := by ring
              _ = (if s2 then (1 : Z2) else -1) * π ^ k2.val * zconj π ^ (e - k2.val) := by
                  rw [← pow_add, ← ha1]
              _ = (if s1 then (1 : Z2) else -1) * π ^ k1.val * zconj π ^ (e - k1.val) := heq.symm
              _ = (if s1 then (1 : Z2) else -1) * (π ^ k2.val * π ^ (k1.val - k2.val)) *
                  zconj π ^ (e - k1.val) := by rw [← pow_add, ← ha2]
              _ = (π ^ k2.val * zconj π ^ (e - k1.val)) *
                  ((if s1 then (1 : Z2) else -1) * π ^ (k1.val - k2.val)) := by ring
          have hne_fac : π ^ k2.val * zconj π ^ (e - k1.val) ≠ 0 := by
            intro h0
            rcases z_mul_eq_zero h0 with h' | h'
            · have := znorm_pow π k2.val
              rw [h', (znorm_eq_zero 0).mpr rfl, hπ_norm] at this
              exact pow_ne_zero k2.val hp.ne_zero this.symm
            · have := znorm_pow (zconj π) (e - k1.val)
              rw [h', (znorm_eq_zero 0).mpr rfl, znorm_conj, hπ_norm] at this
              exact pow_ne_zero (e - k1.val) hp.ne_zero this.symm
          have hcancel := z_mul_left_cancel hne_fac h1
          have hπdvd : π ∣ zconj π ^ (k1.val - k2.val) := by
            obtain ⟨d, hd⟩ : ∃ d, k1.val - k2.val = d + 1 := ⟨k1.val - k2.val - 1, by omega⟩
            refine ⟨(if s2 then (1 : Z2) else -1) * (if s1 then (1 : Z2) else -1) * π ^ d, ?_⟩
            have hsq : (if s2 then (1 : Z2) else -1) * (if s2 then (1 : Z2) else -1) = 1 := by
              cases s2 <;> simp
            calc zconj π ^ (k1.val - k2.val)
                = (if s2 then (1 : Z2) else -1) * ((if s2 then (1 : Z2) else -1) * zconj π ^ (k1.val - k2.val)) := by
                  rw [← mul_assoc, hsq, one_mul]
              _ = (if s2 then (1 : Z2) else -1) * ((if s1 then (1 : Z2) else -1) * π ^ (k1.val - k2.val)) := by
                  rw [hcancel]
              _ = π * ((if s2 then (1 : Z2) else -1) * (if s1 then (1 : Z2) else -1) * π ^ d) := by
                  rw [hd, pow_succ]; ring
          exact hπ_ndvd_pow (k1.val - k2.val) (by omega) hπdvd
      have hk_fin : k1 = k2 := Fin.ext hkeq
      subst hk_fin
      have hne_fac : π ^ k1.val * zconj π ^ (e - k1.val) ≠ 0 := by
        intro h0
        rcases z_mul_eq_zero h0 with h' | h'
        · have := znorm_pow π k1.val
          rw [h', (znorm_eq_zero 0).mpr rfl, hπ_norm] at this
          exact pow_ne_zero k1.val hp.ne_zero this.symm
        · have := znorm_pow (zconj π) (e - k1.val)
          rw [h', (znorm_eq_zero 0).mpr rfl, znorm_conj, hπ_norm] at this
          exact pow_ne_zero (e - k1.val) hp.ne_zero this.symm
      have hseq : (if s1 then (1 : Z2) else -1) = (if s2 then (1 : Z2) else -1) := by
        apply z_mul_left_cancel hne_fac
        calc (π ^ k1.val * zconj π ^ (e - k1.val)) * (if s1 then (1 : Z2) else -1)
            = (if s1 then (1 : Z2) else -1) * π ^ k1.val * zconj π ^ (e - k1.val) := by ring
          _ = (if s2 then (1 : Z2) else -1) * π ^ k1.val * zconj π ^ (e - k1.val) := heq
          _ = (π ^ k1.val * zconj π ^ (e - k1.val)) * (if s2 then (1 : Z2) else -1) := by ring
      have hs_eq : s1 = s2 := by
        cases s1 <;> cases s2
        · rfl
        · have := congrArg Zsqrtd.re hseq; simp at this
        · have := congrArg Zsqrtd.re hseq; simp at this
        · rfl
      subst hs_eq
      rfl
    · intro z hz
      rw [mem_repSet] at hz
      obtain ⟨s, k, hke, hzeq⟩ := hsurj e z hz
      exact ⟨(s, ⟨k, Nat.lt_succ_of_le hke⟩), Finset.mem_univ _, hzeq.symm⟩
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private lemma r2_eq_two_divSum {m : ℕ} (hm : 0 < m) (hodd : m % 2 = 1) :
    (r2 m : ℤ) = 2 * divSum m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [r2_one, divSum_one]; norm_num
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p % 2 = 1 := by
        by_contra hne
        have h2 : 2 ∣ p := by omega
        have : 2 ∣ m := dvd_trans h2 hpm
        omega
      set e := m.factorization p
      have he_pos : 1 ≤ e := by
        have h1 : p ^ 1 ∣ m := by simpa using hpm
        exact (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp h1
      have hpe_dvd : p ^ e ∣ m :=
        (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr le_rfl
      set m' := m / p ^ e
      have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm'_pos : 0 < m' :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hm'_odd : m' % 2 = 1 := by
        have hpe_odd : p ^ e % 2 = 1 := by
          rw [Nat.pow_mod, hp_odd, one_pow]
          rfl
        have hmul_odd : (p ^ e * m') % 2 = 1 := hm_eq ▸ hodd
        rw [Nat.mul_mod, hpe_odd, one_mul, Nat.mod_mod] at hmul_odd
        exact hmul_odd
      have hp_ndvd_m' : ¬ p ∣ m' := by
        intro hpm'
        have hd1 : p ^ (e + 1) ∣ m := by
          rw [hm_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ e) hpm'
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp hd1
        omega
      have hcop : Nat.Coprime (p ^ e) m' :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_m').pow_left e
      have hpe_gt1 : 1 < p ^ e := by
        have : p ≤ p ^ e := calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
        have := hp.two_le; omega
      have hm'_lt : m' < m := by
        have h2 : 2 ≤ p ^ e := hpe_gt1
        have := Nat.mul_le_mul_right m' h2
        omega
      have hih := ih m' hm'_lt hm'_pos hm'_odd
      have hmul_r2 : 2 * (r2 m : ℤ) = (r2 (p ^ e) : ℤ) * (r2 m' : ℤ) := by
        rw [hm_eq]
        exact_mod_cast r2_mul_coprime (pow_pos hp.pos e) hm'_pos hcop
      have hmul_div : divSum m = divSum (p ^ e) * divSum m' := by
        rw [hm_eq]
        exact divSum_mul_coprime (pow_pos hp.pos e) hm'_pos hcop
      have hpe_eq : (r2 (p ^ e) : ℤ) = 2 * divSum (p ^ e) := by
        have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hmod8 with h1 | h3 | h5 | h7
        · rw [r2_prime_pow_split hp (Or.inl h1) e, divSum_prime_pow_split hp (Or.inl h1) e]
          push_cast; ring
        · rw [r2_prime_pow_split hp (Or.inr h3) e, divSum_prime_pow_split hp (Or.inr h3) e]
          push_cast; ring
        · rw [r2_prime_pow_inert hp (Or.inl h5) e, divSum_prime_pow_inert hp (Or.inl h5) e]
          split_ifs <;> norm_num
        · rw [r2_prime_pow_inert hp (Or.inr h7) e, divSum_prime_pow_inert hp (Or.inr h7) e]
          split_ifs <;> norm_num
      rw [hpe_eq, hih] at hmul_r2
      rw [hmul_div]
      linarith

private lemma nat_sq_inj {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    rw [hd] at h
    have hexp : (a + (d + 1)) ^ 2 = a ^ 2 + 2 * a * (d + 1) + (d + 1) ^ 2 := by ring
    have hd1 : 1 ≤ (d + 1) ^ 2 := by
      have : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
      omega
    omega
  · exact heq
  · obtain ⟨d, hd⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
    rw [hd] at h
    have hexp : (b + (d + 1)) ^ 2 = b ^ 2 + 2 * b * (d + 1) + (d + 1) ^ 2 := by ring
    have hd1 : 1 ≤ (d + 1) ^ 2 := by
      have : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
      omega
    omega

private lemma sqrt_sq_eq_iff (k : ℕ) : k.sqrt ^ 2 = k ↔ ∃ s : ℕ, s ^ 2 = k := by
  constructor
  · exact fun h => ⟨k.sqrt, h⟩
  · rintro ⟨s, rfl⟩
    have hs : s = (s ^ 2).sqrt := Nat.eq_sqrt'.mpr ⟨le_rfl, by
      have h : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega⟩
    rw [← hs]

private lemma signed_natCast_natAbs (b : Bool) (n : ℕ) :
    (if b then (n : ℤ) else -(n : ℤ)).natAbs = n := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  · simp only [↓reduceIte, Int.natAbs_natCast]

private lemma signed_natCast_inj {b1 b2 : Bool} {n1 n2 : ℕ} (h1 : 0 < n1) (h2 : 0 < n2)
    (heq : (if b1 then (n1 : ℤ) else -(n1 : ℤ)) = (if b2 then (n2 : ℤ) else -(n2 : ℤ))) :
    b1 = b2 ∧ n1 = n2 := by
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

private lemma card_Smain_eq (r N : ℕ) (hrN : r ≤ N)
    (hab_parity : ∀ z ∈ repSet (8 * r + 1), z.re.natAbs % 2 = 1 ∧ 2 ∣ z.im.natAbs) :
    ((repSet (8 * r + 1)).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im ≠ 0)).card =
      4 * ((((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
        (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * r + 1)).filter (fun p => 0 < p.1)).card := by
  set m := 8 * r + 1
  set Apos := (((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
    (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = m)).filter (fun p => 0 < p.1)
  set Smain := (repSet m).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im ≠ 0)
  have hcard : Smain.card = ((Finset.univ : Finset (Bool × Bool)) ×ˢ Apos).card := by
    symm
    refine Finset.card_bij
      (fun (x : (Bool × Bool) × (ℕ × ℕ)) _ =>
        (⟨if x.1.1 then ((2 * x.2.2 + 1 : ℕ) : ℤ) else -((2 * x.2.2 + 1 : ℕ) : ℤ),
          if x.1.2 then ((2 * x.2.1 : ℕ) : ℤ) else -((2 * x.2.1 : ℕ) : ℤ)⟩ : Z2)) ?_ ?_ ?_
    · intro ⟨⟨sa, sb⟩, ⟨y, z⟩⟩ hx
      rcases Finset.mem_product.mp hx with ⟨_, hA⟩
      simp only [Apos, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hA
      rcases hA with ⟨⟨⟨_, hz1, _⟩, heq⟩, hy_pos⟩
      simp only [Smain, Finset.mem_filter, mem_repSet]
      have ha_abs := signed_natCast_natAbs sa (2 * z + 1)
      have hb_abs := signed_natCast_natAbs sb (2 * y)
      refine ⟨?_, ?_, ?_⟩
      · unfold znorm; dsimp only; rw [ha_abs, hb_abs]
        have h8 : 2 * (2 * y) ^ 2 = 8 * y ^ 2 := by ring
        omega
      · rw [ha_abs]; omega
      · intro h0; cases sb <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> omega
    · intro ⟨⟨sa1, sb1⟩, ⟨y1, z1⟩⟩ hx1 ⟨⟨sa2, sb2⟩, ⟨y2, z2⟩⟩ hx2 heq
      rcases Finset.mem_product.mp hx1 with ⟨_, hA1⟩
      rcases Finset.mem_product.mp hx2 with ⟨_, hA2⟩
      have hy1 : 0 < y1 := (Finset.mem_filter.mp hA1).2
      have hy2 : 0 < y2 := (Finset.mem_filter.mp hA2).2
      have hre := congrArg Zsqrtd.re heq
      have him := congrArg Zsqrtd.im heq
      dsimp only at hre him
      obtain ⟨hsa, hz_eq⟩ := signed_natCast_inj (by omega) (by omega) hre
      obtain ⟨hsb, hy_eq⟩ := signed_natCast_inj (by omega) (by omega) him
      have hz' : z1 = z2 := by omega
      have hy' : y1 = y2 := by omega
      subst hsa; subst hsb; subst hz'; subst hy'; rfl
    · intro w hw
      simp only [Smain, Finset.mem_filter] at hw
      rcases hw with ⟨hwm, ha3, hbne⟩
      have hpar := hab_parity w hwm
      set z := (w.re.natAbs - 1) / 2
      set y := w.im.natAbs / 2
      have hz_eq : 2 * z + 1 = w.re.natAbs := by omega
      have hy_eq : 2 * y = w.im.natAbs := by omega
      have hz1 : 1 ≤ z := by omega
      have hy1 : 0 < y := by have := Int.natAbs_pos.mpr hbne; omega
      have heq_m : (2 * z + 1) ^ 2 + 8 * y ^ 2 = m := by
        have hn := mem_repSet.mp hwm
        unfold znorm at hn
        rw [← hz_eq, ← hy_eq] at hn
        have h8 : 2 * (2 * y) ^ 2 = 8 * y ^ 2 := by ring
        omega
      have hm : m = 8 * r + 1 := rfl
      have hy_le : y ≤ N := by nlinarith [hrN, hm]
      have hz_le : z ≤ N := by
        have : 4 * z * (z + 1) + 1 ≤ 8 * r + 1 := by nlinarith [hm]
        nlinarith [hrN]
      have hmemA : (y, z) ∈ Apos := by
        simp only [Apos, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        exact ⟨⟨⟨by omega, hz1, by omega⟩, heq_m⟩, hy1⟩
      refine ⟨((decide (0 ≤ w.re), decide (0 ≤ w.im)), (y, z)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemA⟩, ?_⟩
      ext
      · dsimp only
        by_cases hre : 0 ≤ w.re
        · rw [if_pos (decide_eq_true hre)]; omega
        · rw [if_neg (by simp [hre])]; omega
      · dsimp only
        by_cases him : 0 ≤ w.im
        · rw [if_pos (decide_eq_true him)]; omega
        · rw [if_neg (by simp [him])]; omega
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]

private lemma card_Sy0_eq (r N : ℕ) (hrN : r ≤ N)
    (hab_parity : ∀ z ∈ repSet (8 * r + 1), z.re.natAbs % 2 = 1 ∧ 2 ∣ z.im.natAbs) :
    ((repSet (8 * r + 1)).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im = 0)).card =
      2 * ((((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
        (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * r + 1)).filter (fun p => p.1 = 0)).card := by
  set m := 8 * r + 1
  set Azero := (((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
    (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = m)).filter (fun p => p.1 = 0)
  set Sy0 := (repSet m).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im = 0)
  have hcard : Sy0.card = ((Finset.univ : Finset Bool) ×ˢ Azero).card := by
    symm
    refine Finset.card_bij
      (fun (x : Bool × (ℕ × ℕ)) _ =>
        (⟨if x.1 then ((2 * x.2.2 + 1 : ℕ) : ℤ) else -((2 * x.2.2 + 1 : ℕ) : ℤ), 0⟩ : Z2)) ?_ ?_ ?_
    · intro ⟨sa, ⟨y, z⟩⟩ hx
      rcases Finset.mem_product.mp hx with ⟨_, hA⟩
      simp only [Azero, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hA
      rcases hA with ⟨⟨⟨_, hz1, _⟩, heq⟩, rfl⟩
      simp only [Sy0, Finset.mem_filter, mem_repSet]
      have ha_abs := signed_natCast_natAbs sa (2 * z + 1)
      refine ⟨?_, ?_, trivial⟩
      · unfold znorm; dsimp only; rw [ha_abs]
        have h0 : (0 : ℤ).natAbs = 0 := rfl
        rw [h0]
        nlinarith [heq]
      · rw [ha_abs]; omega
    · intro ⟨sa1, ⟨y1, z1⟩⟩ hx1 ⟨sa2, ⟨y2, z2⟩⟩ hx2 heq
      rcases Finset.mem_product.mp hx1 with ⟨_, hA1⟩
      rcases Finset.mem_product.mp hx2 with ⟨_, hA2⟩
      have hy1 : y1 = 0 := (Finset.mem_filter.mp hA1).2
      have hy2 : y2 = 0 := (Finset.mem_filter.mp hA2).2
      have hre := congrArg Zsqrtd.re heq
      dsimp only at hre
      obtain ⟨hsa, hz_eq⟩ := signed_natCast_inj (by omega) (by omega) hre
      have hz' : z1 = z2 := by omega
      subst hsa; subst hz'; rw [hy1, hy2]
    · intro w hw
      simp only [Sy0, Finset.mem_filter] at hw
      rcases hw with ⟨hwm, ha3, hb0⟩
      have hpar := hab_parity w hwm
      set z := (w.re.natAbs - 1) / 2
      have hz_eq : 2 * z + 1 = w.re.natAbs := by omega
      have hz1 : 1 ≤ z := by omega
      have heq_m : (2 * z + 1) ^ 2 + 8 * 0 ^ 2 = m := by
        have hn := mem_repSet.mp hwm
        unfold znorm at hn
        rw [← hz_eq, hb0] at hn
        simpa using hn
      have hm : m = 8 * r + 1 := rfl
      have hz_le : z ≤ N := by
        have : 4 * z * (z + 1) + 1 = 8 * r + 1 := by nlinarith [hm]
        nlinarith [hrN]
      have hmemA : (0, z) ∈ Azero := by
        simp only [Azero, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        exact ⟨⟨⟨by omega, hz1, by omega⟩, heq_m⟩, trivial⟩
      refine ⟨(decide (0 ≤ w.re), (0, z)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemA⟩, ?_⟩
      ext
      · dsimp only
        by_cases hre : 0 ≤ w.re
        · rw [if_pos (decide_eq_true hre)]; omega
        · rw [if_neg (by simp [hre])]; omega
      · exact hb0.symm
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool]

private lemma card_Sa1_eq (r : ℕ) (hr_pos : 1 ≤ r)
    (hab_parity : ∀ z ∈ repSet (8 * r + 1), z.re.natAbs % 2 = 1 ∧ 2 ∣ z.im.natAbs) :
    (((repSet (8 * r + 1)).filter (fun z => z.re.natAbs = 1)).card : ℤ) = 4 * sqI r := by
  set m := 8 * r + 1
  set Sa1 := (repSet m).filter (fun z => z.re.natAbs = 1)
  unfold sqI
  by_cases hsq : r.sqrt ^ 2 = r
  · rw [if_pos hsq]
    set y0 := r.sqrt
    have hy0_pos : 1 ≤ y0 := by
      by_contra h0
      have hy0 : y0 = 0 := by omega
      rw [hy0] at hsq
      omega
    have hcard : Sa1.card = (Finset.univ : Finset (Bool × Bool)).card := by
      symm
      refine Finset.card_bij
        (fun (x : Bool × Bool) _ =>
          (⟨if x.1 then ((1 : ℕ) : ℤ) else -((1 : ℕ) : ℤ),
            if x.2 then ((2 * y0 : ℕ) : ℤ) else -((2 * y0 : ℕ) : ℤ)⟩ : Z2)) ?_ ?_ ?_
      · intro ⟨sa, sb⟩ _
        simp only [Sa1, Finset.mem_filter, mem_repSet]
        have ha_abs := signed_natCast_natAbs sa 1
        have hb_abs := signed_natCast_natAbs sb (2 * y0)
        refine ⟨?_, ha_abs⟩
        unfold znorm; dsimp only; rw [ha_abs, hb_abs]
        have h8 : 1 ^ 2 + 2 * (2 * y0) ^ 2 = 8 * y0 ^ 2 + 1 := by ring
        omega
      · intro ⟨sa1, sb1⟩ _ ⟨sa2, sb2⟩ _ heq
        have hre := congrArg Zsqrtd.re heq
        have him := congrArg Zsqrtd.im heq
        dsimp only at hre him
        obtain ⟨hsa, _⟩ := signed_natCast_inj (by decide) (by decide) hre
        obtain ⟨hsb, _⟩ := signed_natCast_inj (by omega) (by omega) him
        subst hsa; subst hsb; rfl
      · intro w hw
        simp only [Sa1, Finset.mem_filter] at hw
        rcases hw with ⟨hwm, ha1⟩
        have hpar := hab_parity w hwm
        have hy_eq : w.im.natAbs = 2 * y0 := by
          have hn := mem_repSet.mp hwm
          unfold znorm at hn
          rw [ha1] at hn
          have hm : m = 8 * r + 1 := rfl
          have h4 : 2 * (2 * y0) ^ 2 = 8 * y0 ^ 2 := by ring
          have hsq_eq : w.im.natAbs ^ 2 = (2 * y0) ^ 2 := by omega
          exact nat_sq_inj hsq_eq
        refine ⟨(decide (0 ≤ w.re), decide (0 ≤ w.im)), Finset.mem_univ _, ?_⟩
        ext
        · dsimp only
          by_cases hre : 0 ≤ w.re
          · rw [if_pos (decide_eq_true hre)]; omega
          · rw [if_neg (by simp [hre])]; omega
        · dsimp only
          by_cases him : 0 ≤ w.im
          · rw [if_pos (decide_eq_true him)]; omega
          · rw [if_neg (by simp [him])]; omega
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    decide
  · rw [if_neg hsq]
    have hemp : Sa1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Sa1, Finset.mem_filter] at hw
      rcases hw with ⟨hwm, ha1⟩
      have hpar := hab_parity w hwm
      obtain ⟨y, hy⟩ := hpar.2
      have hn := mem_repSet.mp hwm
      unfold znorm at hn
      rw [ha1, hy] at hn
      have hm : m = 8 * r + 1 := rfl
      have h8 : 1 ^ 2 + 2 * (2 * y) ^ 2 = 8 * y ^ 2 + 1 := by ring
      have hysq : y ^ 2 = r := by omega
      exact hsq ((sqrt_sq_eq_iff r).mpr ⟨y, hysq⟩)
    rw [hemp, Finset.card_empty]
    decide

private lemma card_Azero_eq (r N : ℕ) (hr_pos : 1 ≤ r) (hrN : r ≤ N) :
    (((((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
      (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = 8 * r + 1)).filter
      (fun p => p.1 = 0)).card : ℤ) = sqI (8 * r + 1) := by
  set m := 8 * r + 1
  set Azero := (((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter
    (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = m)).filter (fun p => p.1 = 0)
  unfold sqI
  by_cases hsq : m.sqrt ^ 2 = m
  · rw [if_pos hsq]
    have hm : m = 8 * r + 1 := rfl
    have hs_odd : m.sqrt % 2 = 1 := by
      by_contra hne
      have h2 : 2 ∣ m.sqrt := by omega
      obtain ⟨t, ht⟩ := h2
      rw [ht] at hsq
      have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      omega
    have hs_ge3 : 3 ≤ m.sqrt := by
      by_contra hlt
      have hs1 : m.sqrt = 1 := by omega
      rw [hs1] at hsq
      omega
    set z0 := (m.sqrt - 1) / 2
    have hz0_eq : 2 * z0 + 1 = m.sqrt := by omega
    have hz0_ge1 : 1 ≤ z0 := by omega
    have hz0_leN : z0 ≤ N := by
      have h4 : (2 * z0 + 1) ^ 2 = 8 * r + 1 := by rw [hz0_eq, hsq]
      have hexp : (2 * z0 + 1) ^ 2 = 4 * z0 ^ 2 + 4 * z0 + 1 := by ring
      have hsq_ge : z0 ≤ z0 ^ 2 := by
        have hmul := Nat.mul_le_mul_left z0 hz0_ge1
        rw [mul_one, ← sq] at hmul
        exact hmul
      omega
    have hset : Azero = {(0, z0)} := by
      ext ⟨y, z⟩
      simp only [Azero, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Ico, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, _⟩, heq⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        have h1 : (2 * z + 1) ^ 2 = (2 * z0 + 1) ^ 2 := by
          rw [hz0_eq, hsq]
          simpa using heq
        have h2 := nat_sq_inj h1
        omega
      · rintro ⟨rfl, rfl⟩
        have heq0 : (2 * z0 + 1) ^ 2 + 8 * 0 ^ 2 = m := by
          rw [hz0_eq, hsq]
          simp
        exact ⟨⟨⟨by omega, hz0_ge1, by omega⟩, heq0⟩, rfl⟩
    rw [hset, Finset.card_singleton]
    rfl
  · rw [if_neg hsq]
    have hemp : Azero = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨y, z⟩ hp
      simp only [Azero, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, heq⟩, rfl⟩
      have h1 : (2 * z + 1) ^ 2 = m := by simpa using heq
      exact hsq ((sqrt_sq_eq_iff m).mpr ⟨2 * z + 1, h1⟩)
    rw [hemp, Finset.card_empty]
    rfl

private lemma repSet_parity (r : ℕ) :
    ∀ z ∈ repSet (8 * r + 1), z.re.natAbs % 2 = 1 ∧ 2 ∣ z.im.natAbs := by
  intro z hz
  rw [mem_repSet] at hz
  unfold znorm at hz
  have ha_odd : z.re.natAbs % 2 = 1 := by
    by_contra hne
    have : z.re.natAbs = 2 * (z.re.natAbs / 2) := by omega
    rw [this] at hz
    have : (2 * (z.re.natAbs / 2)) ^ 2 = 4 * (z.re.natAbs / 2) ^ 2 := by ring
    omega
  have ha_sq_mod8 : z.re.natAbs ^ 2 % 8 = 1 := by
    set t := z.re.natAbs / 2
    have ht : z.re.natAbs = 2 * t + 1 := by omega
    rw [ht]
    have h1 : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have h2 : 2 ∣ t * (t + 1) := Nat.two_dvd_mul_add_one t
    obtain ⟨u, hu⟩ := h2
    rw [h1, hu]; omega
  have hb_even : 2 ∣ z.im.natAbs := by
    by_contra hnd
    have hbo : z.im.natAbs % 2 = 1 := by omega
    set u := z.im.natAbs / 2
    have hu : z.im.natAbs = 2 * u + 1 := by omega
    rw [hu] at hz
    have hsq : 2 * (2 * u + 1) ^ 2 = 8 * (u * (u + 1)) + 2 := by ring
    omega
  exact ⟨ha_odd, hb_even⟩

private lemma target_identity (r N : ℕ) (hrN : r ≤ N) :
    (2 : ℤ) * ((∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
      if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 : ℕ) : ℤ) =
      divSum (8 * r + 1) + sqI (8 * r + 1) - 2 * sqI r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hsum0 : ∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
        (if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * 0 + 1 then 1 else 0 : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z hz => ?_
      have hz1 : 1 ≤ z := (Finset.mem_Ico.mp hz).1
      have h3 : 3 ≤ 2 * z + 1 := by omega
      have h9 : 9 ≤ (2 * z + 1) ^ 2 := by
        calc 9 = 3 * 3 := by norm_num
          _ ≤ (2 * z + 1) * (2 * z + 1) := Nat.mul_le_mul h3 h3
          _ = (2 * z + 1) ^ 2 := (sq _).symm
      rw [if_neg (by omega)]
    rw [hsum0]
    have h1 : divSum 1 = 1 := divSum_one
    have h2 : sqI 1 = 1 := by decide
    have h3 : sqI 0 = 1 := by decide
    simp only [Nat.zero_add, Nat.cast_zero, mul_zero, h1, h2, h3]
    norm_num
  · have hr_pos : 1 ≤ r := by omega
    set m := 8 * r + 1
    have hm_odd : m % 2 = 1 := by omega
    have hr2 := r2_eq_two_divSum (m := m) (by omega) hm_odd
    let A : Finset (ℕ × ℕ) :=
      ((range (N + 1)) ×ˢ (Ico 1 (N + 1))).filter (fun p => (2 * p.2 + 1) ^ 2 + 8 * p.1 ^ 2 = m)
    have hA_card : A.card = ∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
        (if (2 * z + 1) ^ 2 + 8 * y ^ 2 = m then 1 else 0 : ℕ) := by
      simp only [A, Finset.card_filter, Finset.sum_product]
    let Apos : Finset (ℕ × ℕ) := A.filter (fun p => 0 < p.1)
    let Azero : Finset (ℕ × ℕ) := A.filter (fun p => p.1 = 0)
    have hA_split : A.card = Apos.card + Azero.card := by
      have hdisj : Disjoint Apos Azero := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion : Apos ∪ Azero = A := by
        ext p
        simp only [Apos, Azero, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hp0 : p.1 = 0
          · exact Or.inr ⟨h, hp0⟩
          · exact Or.inl ⟨h, by omega⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hAzero_card : (Azero.card : ℤ) = sqI m := card_Azero_eq r N hr_pos hrN
    have hab_parity := repSet_parity r
    let Smain : Finset Z2 := (repSet m).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im ≠ 0)
    let Sy0 : Finset Z2 := (repSet m).filter (fun z => 3 ≤ z.re.natAbs ∧ z.im = 0)
    let Sa1 : Finset Z2 := (repSet m).filter (fun z => z.re.natAbs = 1)
    have hS_split : (repSet m).card = Smain.card + Sy0.card + Sa1.card := by
      have hd1 : Disjoint Smain Sy0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
      have hd2 : Disjoint (Smain ∪ Sy0) Sa1 := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hunion : (Smain ∪ Sy0) ∪ Sa1 = repSet m := by
        ext z
        simp only [Smain, Sy0, Sa1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hz
          have ha_odd := (hab_parity z hz).1
          by_cases ha1 : z.re.natAbs = 1
          · exact Or.inr ⟨hz, ha1⟩
          · have ha3 : 3 ≤ z.re.natAbs := by omega
            by_cases hb0 : z.im = 0
            · exact Or.inl (Or.inr ⟨hz, ha3, hb0⟩)
            · exact Or.inl (Or.inl ⟨hz, ha3, hb0⟩)
      rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hSmain_card : Smain.card = 4 * Apos.card := card_Smain_eq r N hrN hab_parity
    have hSy0_card : Sy0.card = 2 * Azero.card := card_Sy0_eq r N hrN hab_parity
    have hSa1_card : (Sa1.card : ℤ) = 4 * sqI r := card_Sa1_eq r hr_pos hab_parity
    have hZ : ((repSet m).card : ℤ) =
        4 * (Apos.card : ℤ) + 2 * (Azero.card : ℤ) + 4 * sqI r := by
      have h1 : ((repSet m).card : ℤ) = (Smain.card : ℤ) + (Sy0.card : ℤ) + (Sa1.card : ℤ) := by
        exact_mod_cast hS_split
      rw [h1, hSmain_card, hSy0_card, hSa1_card]
      push_cast; ring
    have hAZ : (A.card : ℤ) = (Apos.card : ℤ) + (Azero.card : ℤ) := by exact_mod_cast hA_split
    rw [← hA_card]
    change (r2 m : ℤ) = 2 * divSum m at hr2
    unfold r2 at hr2
    linarith [hr2, hZ, hAZ, hAzero_card]

end OeisA262813H1

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1_H2_R1.H1 := by
  intro r N hrN
  exact OeisA262813H1.target_identity r N hrN
