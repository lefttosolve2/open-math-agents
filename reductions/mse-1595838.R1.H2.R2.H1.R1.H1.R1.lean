import OMAReductions.R_mse_1595838_R1_H2_R2_H1_R1
import Mathlib

namespace OMA.R_mse_1595838_R1_H2_R2_H1_R1_H1_R1

open Nat Finset

lemma fib_binomial {K : Type} [Field K] (z : K) (hz : z ^ 2 = 5) (n : ℕ) :
    2 * (1 + z) ^ n = (2 : K) ^ n *
      (2 * (fib (n + 1) : K) + (z - 1) * (fib n : K)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ, fib_add_two, Nat.cast_add]
    linear_combination (2 : K) ^ n * (fib n : K) * hz

lemma prime_fib_neighbor (p : ℕ) (hp : p.Prime) (ht : p ≠ 2) (hf : p ≠ 5) :
    p ∣ fib (p - 1) ∨ p ∣ fib (p + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have two : (2 : K) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime K prime_two ht
  have five : (5 : K) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime K (by decide : Nat.Prime 5) hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  have zn : z ≠ 0 := fun h => five (by rw [← hz, h]; simp)
  have eq (w : K) (hw : w ^ 2 = 5) :
      1 + w ^ p = 2 * (fib (p + 1) : K) + (w - 1) * (fib p : K) := by
    have h := fib_binomial w hw p
    rw [add_pow_char _ _ p, one_pow, show (2 : K) ^ p = 2 from
      map_natCast (frobenius K p) 2] at h
    exact mul_left_cancel₀ two h
  have a := eq z hz
  have b := eq (-z) (by rwa [neg_sq])
  rw [(hp.odd_of_ne_two ht).neg_pow] at b
  have c : (fib p : K) * z = z ^ p := by
    apply mul_left_cancel₀ two
    linear_combination b - a
  have d : 2 * (fib (p + 1) : K) = 1 + (fib p : K) := by
    linear_combination -a - c
  have sq : (fib p : K) ^ 2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 zn)
    rw [one_mul, ← mul_pow, c, ← pow_mul, Nat.mul_comm p, pow_mul, hz]
    exact map_natCast (frobenius K p) 5
  rcases sq_eq_one_iff.mp sq with h | h
  · left
    apply (CharP.cast_eq_zero_iff K p _).mp
    have split : fib (p + 1) = fib (p - 1) + fib p := by
      exact fib_add_one hp.ne_zero
    rw [split, Nat.cast_add, h] at d
    apply mul_left_cancel₀ two
    linear_combination d
  · right
    apply (CharP.cast_eq_zero_iff K p _).mp
    rw [h] at d
    exact (mul_eq_zero.mp (by simpa using d : 2 * (fib (p + 1) : K) = 0)).resolve_left two

lemma prime_group {r p : ℕ} (hr : Odd r) (h5 : ¬ 5 ∣ r) (hp : p.Prime)
    (ht : p ≠ 2) (ha : p ∣ fib (2*r)) :
    ∃ d ∈ r.divisors, 7 ≤ d ∧ p ∈ (fib (2*d)).primeFactors ∧
      (2*d ∣ p - 1 ∨ 2*d ∣ p + 1) := by
  have hr0 : 0 < r := by omega
  have hf : p ≠ 5 := by
    rintro rfl
    have he : 5 ∣ fib (Nat.gcd 5 (2*r)) := by
      rw [fib_gcd]
      exact Nat.dvd_gcd (by decide) ha
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 5 (2*r)) with h | h
    · rw [h] at he; exact absurd he (by decide)
    · exact h5 ((hp.dvd_mul.mp (gcd_eq_left_iff_dvd.mp h)).resolve_left (by decide))
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two ht)
  obtain ⟨k, hk, hpm⟩ : ∃ k, p ∣ fib (2*k) ∧ (2*k = p - 1 ∨ 2*k = p + 1) := by
    rcases prime_fib_neighbor p hp ht hf with h | h
    · have e : 2*((p-1)/2) = p - 1 := by omega
      exact ⟨(p-1)/2, e.symm ▸ h, Or.inl e⟩
    · have e : 2*((p+1)/2) = p + 1 := by omega
      exact ⟨(p+1)/2, e.symm ▸ h, Or.inr e⟩
  set d := Nat.gcd r k
  have hd : d ∣ r := Nat.gcd_dvd_left _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hr0
  have ho : ¬ 2 ∣ d := fun h => hr.not_two_dvd_nat (h.trans hd)
  have hpd : p ∣ fib (2*d) := by
    rw [show 2*d = Nat.gcd (2*r) (2*k) from (Nat.gcd_mul_left ..).symm, fib_gcd]
    exact Nat.dvd_gcd ha hk
  have hl : 7 ≤ d := by
    have hd5 : d ≠ 5 := fun h => h5 (h ▸ hd)
    have h1 := hp.one_lt
    by_contra! hlt
    have h : d = 1 ∨ d = 3 := by omega
    rcases h with h | h
    · rw [h, show fib (2*1) = 1 by decide] at hpd
      exact hp.not_dvd_one hpd
    · rw [h, show fib (2*3) = 2^3 by decide] at hpd
      exact ht ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow hpd))
  refine ⟨d, mem_divisors.mpr ⟨hd, hr0.ne'⟩, hl,
    mem_primeFactors.mpr ⟨hp, hpd, (fib_pos.mpr (by omega)).ne'⟩, ?_⟩
  have hdk : 2*d ∣ 2*k := mul_dvd_mul_left 2 (Nat.gcd_dvd_right _ _)
  rcases hpm with h | h
  · exact Or.inl (h ▸ hdk)
  · exact Or.inr (h ▸ hdk)

lemma harmonic_mono_aux {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [harmonic_succ]
    exact le_add_of_le_of_nonneg ih (by positivity)

lemma inverse_sum_le {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, (i : ℚ)⁻¹ ≤ harmonic s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s lt ih =>
    have hm : m ∉ s := fun h => (lt_irrefl m) (lt m h)
    have pos : ∀ i ∈ s, 0 < i := fun i hi => hs i (mem_insert_of_mem hi)
    have hc : s.card + 1 ≤ m := by
      have sub : insert m s ⊆ Icc 1 m := by
        intro i hi
        refine mem_Icc.mpr ⟨hs i hi, ?_⟩
        rcases mem_insert.mp hi with rfl | h
        · exact le_rfl
        · exact (lt i h).le
      simpa [hm] using card_le_card sub
    rw [sum_insert hm, card_insert_of_notMem hm, harmonic_succ, add_comm]
    exact add_le_add (ih pos) (inv_anti₀ (by positivity) (by exact_mod_cast hc))

lemma sum_progression (d : ℕ) (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 < p ∧ (2*d ∣ p - 1 ∨ 2*d ∣ p + 1)) :
    ∑ p ∈ s, (p : ℚ)⁻¹ ≤ harmonic s.card / d := by
  have data : ∀ p ∈ s, ∃ j, 0 < j ∧ d*j ≤ p ∧
      ((Even j ∧ p = d*j + 1) ∨ (Odd j ∧ p + 1 = d*(j + 1))) := by
    intro p hp
    obtain ⟨gt, left | right⟩ := hs p hp
    · obtain ⟨k, hk⟩ := left
      rw [show 2 * d * k = d * (2 * k) by ring] at hk
      have h : k ≠ 0 := by rintro rfl; simp at hk; omega
      refine ⟨2*k, by omega, ?_, Or.inl ⟨even_two_mul _, ?_⟩⟩ <;> omega
    · obtain ⟨k, hk⟩ := right
      have h : k ≠ 0 := by rintro rfl; simp at hk
      obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero h
      refine ⟨2*j+1, by omega, ?_, Or.inr ⟨⟨j, rfl⟩, ?_⟩⟩ <;> nlinarith
  choose! f hpos hbound hform using data
  have inj : Set.InjOn f ↑s := by
    intro p hp q hq he
    have a := hform p hp
    rw [he] at a
    rcases a with ⟨e,l⟩ | ⟨o,l⟩ <;> rcases hform q hq with ⟨e',r⟩ | ⟨o',r⟩
    · omega
    · exact (o'.not_two_dvd_nat (even_iff_two_dvd.mp e)).elim
    · exact (o.not_two_dvd_nat (even_iff_two_dvd.mp e')).elim
    · omega
  have h := inverse_sum_le (s := s.image f)
    (by intro i hi; obtain ⟨p, hp, rfl⟩ := mem_image.mp hi; exact hpos p hp)
  rw [sum_image inj, Finset.card_image_of_injOn inj] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (d : ℚ)))
  rw [sum_div]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv, ← mul_inv, mul_comm]
  have hi := hpos p hp
  exact inv_anti₀ (by positivity) (by exact_mod_cast hbound p hp)

lemma fib_even_bound (d : ℕ) : fib (2*d) < 3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [mul_add, mul_one, fib_add_two, pow_succ]
    by_cases h : d = 0
    · subst d; decide
    obtain ⟨k, eq⟩ : ∃ k, 2*d = k+1 := ⟨2*d-1, by omega⟩
    rw [eq] at ih ⊢
    have hle := @fib_le_fib_succ k
    rw [fib_add_two]
    omega

lemma size_bound (d k : ℕ) (hd : 7 ≤ d) (h : (2*d-1)^k ≤ fib (2*d)) :
    3*k < d := by
  by_cases hl : 14 ≤ d
  · have h1 : 3^(3*k) < 3^d := calc
      _ = 27^k := by rw [pow_mul]; norm_num
      _ ≤ (2*d-1)^k := Nat.pow_le_pow_left (by omega) _
      _ < 3^d := h.trans_lt (fib_even_bound d)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h1
  by_contra! hbad
  have hbig : (2*d-1)^((d+2)/3) ≤ fib (2*d) :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : (d+2)/3 ≤ k)) h
  interval_cases d <;> revert hbig <;> decide

lemma group_card (d : ℕ) (hd : 7 ≤ d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∈ (fib (2*d)).primeFactors ∧ (2*d ∣ p - 1 ∨ 2*d ∣ p + 1)) :
    3 * s.card < d ∧ ∀ p ∈ s, 2*d-1 ≤ p := by
  have hp : ∀ p ∈ s, 2*d-1 ≤ p := by
    intro p h
    obtain ⟨mem, a | b⟩ := hs p h
    · have := (prime_of_mem_primeFactors mem).two_le
      have := Nat.le_of_dvd (by omega) a
      omega
    · have := Nat.le_of_dvd (by omega) b
      omega
  refine ⟨size_bound d _ hd ?_, hp⟩
  have hsub : s ⊆ (fib (2*d)).primeFactors := fun p h => (hs p h).1
  have hpos : 0 < fib (2*d) := fib_pos.mpr (by omega)
  calc
    _ = ∏ _p ∈ s, (2*d-1) := by rw [prod_const]
    _ ≤ ∏ p ∈ s, p := prod_le_prod (fun _ _ => Nat.zero_le _) hp
    _ ≤ fib (2*d) := Nat.le_of_dvd hpos <|
      (prod_dvd_prod_of_subset _ _ _ hsub).trans (prod_primeFactors_dvd _)

lemma mass_bound {s : Finset ℕ} {d : ℕ} (hd : 7 ≤ d)
    (hs : ∀ p ∈ s, p ∈ (fib (2*d)).primeFactors ∧ (2*d ∣ p - 1 ∨ 2*d ∣ p + 1)) :
    ∑ p ∈ s, (p : ℚ)⁻¹ ≤ min (1/6 : ℚ) (harmonic ((d-1)/3) / d) := by
  obtain ⟨hc, hp⟩ := group_card d hd s hs
  apply le_min
  · have hden : 0 < ((2*d-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2*d-1 by omega)
    calc
      _ ≤ ∑ _p ∈ s, ((2*d-1 : ℕ) : ℚ)⁻¹ :=
        sum_le_sum (fun p h => inv_anti₀ hden (by exact_mod_cast hp p h))
      _ ≤ 1/6 := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_div_iff₀ hden (by norm_num), one_mul]
        exact_mod_cast (show s.card * 6 ≤ 2*d-1 by omega)
  · have h := sum_progression d (by omega) s
      (fun p h => ⟨(prime_of_mem_primeFactors (hs p h).1).one_lt, (hs p h).2⟩)
    exact h.trans (div_le_div_of_nonneg_right (harmonic_mono_aux (by omega)) (by positivity))


lemma sparse_reciprocals {s : Finset ℕ} {m : ℕ} (hm : 0 < m) (hs : ∀ p ∈ s, m ≤ p) :
    ∑ p ∈ s, (p : ℚ)⁻¹ ≤ (s.card : ℚ) / m := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p h => inv_anti₀ (by positivity) (by exact_mod_cast hs p h)

lemma exceptional_49 {p : ℕ} (h : p ∣ fib (2*49)) (hp : p.Prime)
    (hcong : 2*49 ∣ p - 1 ∨ 2*49 ∣ p + 1) (hne : p ≠ 97) : 1000 ≤ p := by
  have h98 : fib (2*49) = 135301852344706746049 := by rw [← fastFib_eq]; decide +kernel
  rw [h98] at h
  have hp2 := hp.two_le
  by_contra! ht
  rcases hcong with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he : p = 98*k+1 := by omega
    have hlo : 1 ≤ k := by omega
    have hhi : k ≤ 10 := by omega
    rw [he] at h
    interval_cases k <;> revert h <;> decide
  · have he : p = 98*k-1 := by omega
    have hlo : 2 ≤ k := by omega
    have hhi : k ≤ 10 := by omega
    rw [he] at h
    interval_cases k <;> revert h <;> decide

lemma group_special {s : Finset ℕ} {d : ℕ} (hd : 7 ≤ d)
    (hs : ∀ p ∈ s, p ∈ (fib (2*d)).primeFactors ∧ (2*d ∣ p - 1 ∨ 2*d ∣ p + 1)) :
    ∑ p ∈ s, (p : ℚ)⁻¹ ≤
      if d = 7 then 3/25 else if d = 49 then 1/35 else
        if d = 11 ∨ d = 13 then 1/9 else 1/6 := by
  obtain ⟨hc, hlo⟩ := group_card d hd s hs
  split
  · subst d
    have hsub : s ⊆ ({13,29} : Finset ℕ) := by
      intro p hp
      obtain ⟨hprime,hdiv,_⟩ := mem_primeFactors.mp (hs p hp).1
      rw [show fib (2*7) = 13*29 by decide] at hdiv
      simp only [mem_insert, mem_singleton]
      exact (hprime.dvd_mul.mp hdiv).imp
        (prime_dvd_prime_iff_eq hprime (by decide)).mp (prime_dvd_prime_iff_eq hprime (by decide)).mp
    refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    norm_num
  split
  · subst d
    have hbound : ∀ p ∈ s.erase 97, 1000 ≤ p := by
      intro p h
      obtain ⟨hne, hp⟩ := mem_erase.mp h
      obtain ⟨hprime,hdiv,_⟩ := mem_primeFactors.mp (hs p hp).1
      exact exceptional_49 hdiv hprime (hs p hp).2 hne
    have hsmall := sparse_reciprocals (by decide) hbound
    have hcard : (((s.erase 97).card : ℕ) : ℚ) ≤ 16 := by
      have := card_le_card (erase_subset 97 s)
      exact_mod_cast (show (s.erase 97).card ≤ 16 by omega)
    by_cases h97 : 97 ∈ s
    · rw [← add_sum_erase s _ h97]
      norm_num at hsmall ⊢
      linarith
    · rw [erase_eq_of_notMem h97] at hsmall hcard
      norm_num at hsmall
      linarith
  split
  next h =>
    have hbound : ∀ p ∈ s, 36 ≤ p := by
      intro p hp
      obtain ⟨hprime,hdiv,_⟩ := mem_primeFactors.mp (hs p hp).1
      have hcong := (hs p hp).2
      have hl := hlo p hp
      by_contra! ht
      rcases h with rfl | rfl
      · have h : p = 21 ∨ p = 23 := by omega
        rcases h with rfl | rfl
        · exact absurd hprime (by decide)
        · exact absurd hdiv (by decide)
      · have h : p = 25 ∨ p = 27 := by omega
        rcases h with rfl | rfl <;> exact absurd hprime (by decide)
    have hcard : (s.card : ℚ) ≤ 4 := by exact_mod_cast (show s.card ≤ 4 by omega)
    have hsmall := sparse_reciprocals (by decide) hbound
    norm_num at hsmall
    linarith
  · exact (mass_bound hd hs).trans (min_le_left ..)

lemma harmonic_log_bound (d : ℕ) (hd : 7 ≤ d) :
    (harmonic ((d-1)/3) : ℝ) ≤ Real.log d := by
  set m := (d-1)/3
  have hm : 0 < m := by omega
  have hht : (3 : ℝ) * m ≤ d := by exact_mod_cast (show 3*m ≤ d by omega)
  have hlog := Real.log_le_log (by positivity) hht
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have h3 : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  exact (harmonic_le_one_add_log m).trans (by linarith)

lemma mass_geometric {b d i : ℕ} (hb : 7 ≤ b) (hsmall : b ≤ 17) (hi : 1 ≤ i)
    (hd : b^i ≤ d) :
    harmonic ((d-1)/3) / (d : ℚ) ≤ (3*i : ℚ) / (b : ℚ)^i := by
  have hd7 : 7 ≤ d := hb.trans ((Nat.le_self_pow (by omega) b).trans hd)
  have hlog : Real.log b ≤ 3 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [h3]
    calc
      _ ≤ (17 : ℝ) := by exact_mod_cast hsmall
      _ ≤ (27/10 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hbal : (b : ℝ)^i ≤ d := by exact_mod_cast hd
  have hratio : 1 ≤ (d : ℝ) / (b : ℝ)^i := (one_le_div (by positivity)).mpr hbal
  have haux := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) / (b : ℝ)^i by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at haux
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h : (harmonic ((d-1)/3) : ℝ) ≤ 3 * i * ((d : ℝ) / (b : ℝ)^i) := by
    nlinarith only [harmonic_log_bound d hd7, haux,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg (show (0 : ℝ) ≤ 3*(i:ℝ) - 1 by linarith) (sub_nonneg.mpr hratio)]
  have h' : (harmonic ((d-1)/3) : ℝ) / d ≤ 3 * i / (b : ℝ)^i := by
    rw [div_le_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact h'

lemma mass_step {b d i : ℕ} (hb : 7 ≤ b) (hsmall : b ≤ 17) (hi : 1 ≤ i)
    (hd : b^(i+1) ≤ d) :
    harmonic ((d-1)/3) / (d : ℚ) + 3*((i:ℚ)+2) / ((b-2 : ℚ) * (b:ℚ)^(i+1)) ≤
      3*((i:ℚ)+1) / ((b-2 : ℚ) * (b:ℚ)^i) := by
  apply add_le_of_le_sub_right
  refine (mass_geometric hb hsmall (by omega) hd).trans ?_
  have h : (7:ℚ) ≤ b := by exact_mod_cast hb
  have h2 : 0 < (b:ℚ) - 2 := by linarith
  have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi
  rw [pow_succ]
  push_cast
  field_simp
  linarith

lemma tail_bound {b p m k : ℕ} {F : ℕ → ℚ}
    (hb : 7 ≤ b) (hb' : b ≤ 17) (hp : b ≤ p)
    (hm : 1 ≤ m) (hk : m ≤ k)
    (hF : ∀ i : ℕ, 1 ≤ i → F i ≤ harmonic ((p^i-1)/3) / (p^i : ℕ))
    (hbase : (∑ i ∈ range (m+1), F i) +
      3*((m:ℚ)+1) / ((b-2 : ℚ) * (b:ℚ)^m) ≤ 4/21) :
    ∑ i ∈ range (k+1), F i ≤ 4/21 := by
  have h : (7:ℚ) ≤ b := by exact_mod_cast hb
  have h2 : 0 < (b:ℚ) - 2 := by linarith
  suffices hx : (∑ i ∈ range (k+1), F i) +
      3*((k:ℚ)+1) / ((b-2 : ℚ) * (b:ℚ)^k) ≤ 4/21 from
      (le_add_of_nonneg_right (by positivity)).trans hx
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hkm ih =>
    have hu := hF (k+1) (by omega)
    have hl := mass_step hb hb' (hm.trans hkm) (Nat.pow_le_pow_left hp (k+1))
    rw [sum_range_succ, Nat.cast_succ, show (k:ℚ)+1+1 = k+2 by ring]
    linarith only [hu, hl, ih]

lemma power_bound {p k : ℕ} (hp : p.Prime) (hlarge : 7 ≤ p) (hk : 1 ≤ k)
    {F : ℕ → ℚ} (h0 : F 0 = 0)
    (hgen : ∀ i : ℕ, 1 ≤ i → F i ≤ min (1/6 : ℚ) (harmonic ((p^i-1)/3) / (p^i : ℕ)))
    (hsp : ∀ i : ℕ, 1 ≤ i → F i ≤
      if p^i = 7 then 3/25 else if p^i = 49 then 1/35 else
        if p^i = 11 ∨ p^i = 13 then 1/9 else 1/6) :
    ∑ i ∈ range (k+1), F i ≤ 4/21 := by
  have hF := fun i hi => (hgen i hi).trans (min_le_right ..)
  have h1 := (hgen 1 le_rfl).trans (min_le_left ..)
  by_cases h17 : 17 ≤ p
  · refine tail_bound (b := 17) (m := 1) (by decide) le_rfl h17 le_rfl hk hF ?_
    norm_num [sum_range_succ, h0]
    linarith
  have hle : p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  have hl := hsp 1 le_rfl
  rcases hle with rfl | h
  · by_cases hk1 : k = 1
    · subst k; norm_num [sum_range_succ, h0]; linarith
    have h2 := hsp 2 (by decide)
    refine tail_bound (b := 7) (m := 2) le_rfl (by decide) le_rfl (by decide) (by omega) hF ?_
    norm_num [sum_range_succ, h0] at h2 hl ⊢
    linarith
  · refine tail_bound (b := 11) (m := 1) (by decide) (by decide) (by omega) le_rfl hk hF ?_
    rcases h with rfl | rfl <;> norm_num [sum_range_succ, h0] at hl ⊢ <;> linarith

lemma sieve {a r : ℕ} (hr : Odd r) (h5 : ¬5 ∣ r) (ha : a ∣ fib (2*r)) :
    (∑ p ∈ a.primeFactors.erase 2, (p : ℚ)⁻¹ ≤
      ∑ d ∈ r.divisors with 7 ≤ d, min (1/6 : ℚ) (harmonic ((d-1)/3) / d)) ∧
    (¬3 ∣ r → IsPrimePow r → ∑ p ∈ a.primeFactors.erase 2, (p : ℚ)⁻¹ ≤ 4/21) := by
  have data : ∀ p ∈ a.primeFactors.erase 2,
      ∃ d ∈ r.divisors, 7 ≤ d ∧ p ∈ (fib (2*d)).primeFactors ∧
      (2*d ∣ p - 1 ∨ 2*d ∣ p + 1) := by
    intro p h
    obtain ⟨hn, hm⟩ := mem_erase.mp h
    obtain ⟨hp, hp', _⟩ := mem_primeFactors.mp hm
    exact prime_group hr h5 hp hn (hp'.trans ha)
  choose! f hf hlarge hprime hcong using data
  let s (d : ℕ) := (a.primeFactors.erase 2).filter (fun p => f p = d)
  have hs : ∀ d, ∀ p ∈ s d, p ∈ (fib (2*d)).primeFactors ∧ (2*d ∣ p - 1 ∨ 2*d ∣ p + 1) := by
    intro d p h
    obtain ⟨hm, rfl⟩ := mem_filter.mp h
    exact ⟨hprime p hm, hcong p hm⟩
  constructor
  · have hmap : ∀ p ∈ a.primeFactors.erase 2, f p ∈ r.divisors.filter (fun d => 7 ≤ d) :=
      fun p h => mem_filter.mpr ⟨hf p h, hlarge p h⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    exact sum_le_sum fun d hd => mass_bound (mem_filter.mp hd).2 (hs d)
  · intro h3 hpp
    rw [← sum_fiberwise_of_maps_to hf]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff r).mp hpp
    have hd : p ∣ p^k := dvd_pow_self p hk.ne'
    have hp7 : 7 ≤ p := by
      have ho := hr.not_two_dvd_nat
      have hp2 := hp.two_le
      by_contra! h
      interval_cases p <;> contradiction
    have high (i : ℕ) (hi : 1 ≤ i) : 7 ≤ p^i :=
      hp7.trans (Nat.le_self_pow (by omega) p)
    rw [sum_divisors_prime_pow hp]
    refine power_bound (F := fun i => ∑ q ∈ s (p^i), (q : ℚ)⁻¹) hp hp7 hk ?_
      (fun i hi => mass_bound (high i hi) (hs _)) (fun i hi => group_special (high i hi) (hs _))
    have empty : s 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨h, he⟩ := mem_filter.mp hq
      have := hlarge q h
      omega
    simp [empty]

lemma prod_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    1 - ∑ p ∈ s, (p : ℚ)⁻¹ ≤ ∏ p ∈ s, (1 - (p : ℚ)⁻¹) ∧
    ∏ p ∈ s, (1 - (p : ℚ)⁻¹) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    obtain ⟨hl, hu⟩ := ih (fun q h => hs q (mem_insert_of_mem h))
    have hp := hs p (mem_insert_self ..)
    have hi : (p : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
    have hp' : 0 ≤ (p : ℚ)⁻¹ := by positivity
    rw [sum_insert h, prod_insert h]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu hp']
    · linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hi)]

lemma totient_cap {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ a) :
    (a.totient : ℚ) ≤ (a : ℚ) * (1 - (p : ℚ)⁻¹) := by
  have hm : p ∈ a.primeFactors := mem_primeFactors.mpr ⟨hp, hd, ha.ne'⟩
  rw [totient_eq_mul_prod_factors, ← mul_prod_erase _ _ hm, ← mul_assoc]
  apply mul_le_of_le_one_right
  · have : (p : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
  · exact (prod_bounds _ (fun q h => pos_of_mem_primeFactors (mem_of_mem_erase h))).2

lemma totient_floor {a : ℕ} (ha : 0 < a) :
    (a : ℚ) * (1 - ∑ p ∈ a.primeFactors.erase 2, (p : ℚ)⁻¹) ≤
      (if 2 ∣ a then 2 else 1 : ℚ) * (a.totient : ℚ) := by
  have h := (prod_bounds (a.primeFactors.erase 2)
    (fun q h => pos_of_mem_primeFactors (mem_of_mem_erase h))).1
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a)).trans_eq ?_
  rw [totient_eq_mul_prod_factors]
  by_cases ht : 2 ∣ a
  · have hm : 2 ∈ a.primeFactors := mem_primeFactors.mpr ⟨prime_two, ht, ha.ne'⟩
    rw [← mul_prod_erase _ _ hm, if_pos ht, Nat.cast_ofNat]
    ring
  · have hm : 2 ∉ a.primeFactors := fun h => ht (mem_primeFactors.mp h).2.1
    rw [if_neg ht, one_mul, erase_eq_of_notMem hm]

lemma fib_ratio {n : ℕ} (hn : 8 < n) :
    8 * fib n < 5 * fib (n+1) ∧ 21 * fib (n+1) < 34 * fib n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n-8, by omega⟩
  have h := fib_pos.mpr (show 0 < k by omega)
  have h' := fib_pos.mpr (show 0 < k+1 by omega)
  have a : fib (k+8) = fib k * 13 + fib (k+1) * 21 := fib_add k 7
  have b : fib (k+8+1) = fib k * 21 + fib (k+1) * 34 := fib_add k 8
  omega

lemma smaller_mass {n : ℕ} (hn : 8 < n) (he : Even (fib (n+1)))
    (eq : (fib n).totient = (fib (n+1)).totient) :
    4/21 < ∑ p ∈ (fib n).primeFactors.erase 2, (p : ℚ)⁻¹ := by
  have hp := fib_pos.mpr (show 0 < n by omega)
  have ha : ¬2 ∣ fib n := fun h =>
    prime_two.not_dvd_one ((fib_coprime_fib_succ n).gcd_eq_one ▸ Nat.dvd_gcd h he.two_dvd)
  have hl := totient_floor hp
  rw [if_neg ha, one_mul, eq] at hl
  have hu := totient_cap (fib_pos.mpr (Nat.succ_pos n)) prime_two he.two_dvd
  have hratio : 21 * (fib (n+1) : ℚ) < 34 * (fib n : ℚ) := by
    exact_mod_cast (fib_ratio hn).2
  by_contra! hbad
  have hm := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℚ) (fib n))
  norm_num at hu
  linarith

lemma larger_mass {n : ℕ} (hn : 8 < n) (he : Even (fib (n+1))) (h4 : 4 ∣ n)
    (eq : (fib n).totient = (fib (n+1)).totient) :
    1/6 < ∑ p ∈ (fib (n+1)).primeFactors.erase 2, (p : ℚ)⁻¹ := by
  have hl := totient_floor (fib_pos.mpr (Nat.succ_pos n))
  rw [if_pos he.two_dvd, ← eq] at hl
  have hd : 3 ∣ fib n := fib_dvd 4 n h4
  have hu := totient_cap (fib_pos.mpr (show 0 < n by omega)) prime_three hd
  have hratio : 8 * (fib n : ℚ) < 5 * (fib (n+1) : ℚ) := by
    exact_mod_cast (fib_ratio hn).1
  by_contra! hbad
  have hm := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℚ) (fib (n+1)))
  norm_num at hu
  linarith

lemma small_index_obstruction {n r : ℕ} (hn : 8 < n) (he : Even (fib (n+1)))
    (hr : Odd r) (hnr : n = r ∨ n = 2*r) (hf : ¬5 ∣ r)
    (eq : (fib n).totient = (fib (n+1)).totient) :
    ¬ IsPrimePow r ∧
      4/21 < ∑ d ∈ r.divisors with 7 ≤ d, min (1/6 : ℚ) (harmonic ((d-1)/3) / d) := by
  have hn2 : n ∣ 2*r := by
    rcases hnr with rfl | rfl
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h3 : ¬3 ∣ r := by
    intro h
    have h3n : 3 ∣ n := by omega
    have hd : 2 ∣ fib n := fib_dvd 3 n h3n
    have := Nat.dvd_gcd hd he.two_dvd
    rw [(fib_coprime_fib_succ n).gcd_eq_one] at this
    exact prime_two.not_dvd_one this
  obtain ⟨hd, hp⟩ := sieve hr hf (fib_dvd n (2*r) hn2)
  have h := smaller_mass hn he eq
  exact ⟨fun hpp => h.not_ge (hp h3 hpp), h.trans_le hd⟩

lemma prime_power_indices {n r : ℕ} (hn : 8 < n) (he : Even (fib (n+1)))
    (hr : Odd r) (hnr : n = r ∨ n = 2*r) (hf : ¬5 ∣ r) (hp : IsPrimePow r) :
    (fib n).totient ≠ (fib (n+1)).totient :=
  fun eq => (small_index_obstruction hn he hr hnr hf eq).1 hp

def H1 : Prop :=
  ∀ n r : ℕ, 8 < n → Even (fib (n+1)) → ¬ (fib n).Prime → Odd r →
    (n = r ∨ n = 2*r) →
    (5 ∣ r ∨ (¬ IsPrimePow r ∧
      4/21 < ∑ d ∈ r.divisors with 7 ≤ d, min (1/6 : ℚ) (harmonic ((d-1)/3) / d))) →
    (fib n).totient ≠ (fib (n+1)).totient

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Even (fib (n+1)) → 4 ∣ n →
    (5 ∣ n+1 ∨
      1/6 < ∑ d ∈ (n+1).divisors with 7 ≤ d, min (1/6 : ℚ) (harmonic ((d-1)/3) / d)) →
    (fib n).totient ≠ (fib (n+1)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R2_H1_R1.H1 := by
  intro smaller larger n hn he hc eq
  by_cases h4 : 4 ∣ n
  · refine larger n hn he h4 ?_ eq
    by_cases h5 : 5 ∣ n+1
    · exact Or.inl h5
    have hr : Odd (n+1) := Nat.odd_iff.mpr (by omega)
    have hd := (sieve hr h5 (fib_dvd (n+1) _ (dvd_mul_left _ _))).1
    exact Or.inr ((larger_mass hn he h4 eq).trans_le hd)
  · obtain ⟨r, hr, hnr⟩ : ∃ r, Odd r ∧ (n = r ∨ n = 2*r) := by
      by_cases h : 2 ∣ n
      · exact ⟨n/2, Nat.odd_iff.mpr (by omega), Or.inr (by omega)⟩
      · exact ⟨n, Nat.odd_iff.mpr (by omega), Or.inl rfl⟩
    refine smaller n r hn he hc hr hnr ?_ eq
    by_cases h5 : 5 ∣ r
    · exact Or.inl h5
    exact Or.inr (small_index_obstruction hn he hr hnr h5 eq)

end OMA.R_mse_1595838_R1_H2_R2_H1_R1_H1_R1
