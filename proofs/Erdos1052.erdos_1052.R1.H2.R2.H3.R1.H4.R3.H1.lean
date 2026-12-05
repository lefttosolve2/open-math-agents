import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace X

lemma prodIcc (n : ℕ) : (1:ℝ)/4 + (1/2)^(n+2) ≤ ∏ b ∈ Finset.Icc 1 (n+1), (1 - (1/2:ℝ)^b) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h1 : (0:ℝ) < (1/2)^(n+2) := by positivity
    have h2 : (1/2:ℝ)^(n+2) ≤ 1/4 := by
      calc (1/2:ℝ)^(n+2) ≤ (1/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/4 := by norm_num
    have e : (1/2:ℝ)^(n+1+2) = (1/2)^(n+2) * (1/2) := pow_succ _ _
    have e' : (1/2:ℝ)^(n+1+1) = (1/2)^(n+2) := rfl
    rw [e, e']
    have h3 : 0 ≤ 1 - (1/2:ℝ)^(n+2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih h3]

lemma prod_ge (n : ℕ) (hn : 0 < n) :
    (1:ℝ)/4 ≤ ∏ b ∈ n.divisors, (1 - (1/2:ℝ)^b) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
    have := Nat.divisor_le hd
    have := Nat.pos_of_mem_divisors hd
    simp only [Finset.mem_Icc]; omega
  have hnn : ∀ b ∈ Finset.Icc 1 n, (0:ℝ) ≤ 1 - (1/2:ℝ)^b := fun b _ => by
    have : (1/2:ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hle : ∏ b ∈ Finset.Icc 1 n \ n.divisors, (1 - (1/2:ℝ)^b) ≤ 1 :=
    Finset.prod_le_one (fun b hb => hnn b (Finset.sdiff_subset hb)) (fun b _ => by
      have : (0:ℝ) ≤ (1/2:ℝ)^b := by positivity
      linarith)
  have hP : 0 ≤ ∏ b ∈ n.divisors, (1 - (1/2:ℝ)^b) :=
    Finset.prod_nonneg (fun b hb => hnn b (hsub hb))
  have := Finset.prod_sdiff hsub (f := fun b => (1 - (1/2:ℝ)^b))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := prodIcc m
  have : (0:ℝ) < (1/2)^(m+2) := by positivity
  nlinarith

noncomputable def r (d : ℕ) : ℝ := (cyclotomic d ℝ).eval 2 / 2 ^ (Nat.totient d)

lemma hprod (n : ℕ) (hn : 0 < n) : ∏ d ∈ n.divisors, r d = 1 - (1/2:ℝ)^n := by
  unfold r
  rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  have : (0:ℝ) < 2^n := by positivity
  field_simp
  rw [mul_sub, ← mul_pow]; norm_num

lemma r_eq (n : ℕ) (hn : 0 < n) :
    ∏ x ∈ n.divisorsAntidiagonal, (1 - (1/2:ℝ)^x.2) ^ (μ x.1) = r n := by
  have := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero (f := r) (g := fun n => 1 - (1/2:ℝ)^n)
    (fun d _ => by
      unfold r
      have := cyclotomic_pos' d (R := ℝ) (x := 2) (by norm_num)
      positivity)
    (fun d hd => by
      have : (1/2:ℝ)^d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith)).1 hprod n hn
  exact this

lemma zpow_ge (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    a ≤ a ^ z := by
  rcases hz with rfl | rfl | rfl
  · simpa using h1
  · simp
  · rw [zpow_neg_one]
    calc a ≤ 1 := h1
      _ ≤ a⁻¹ := one_le_inv₀ h0 |>.2 h1

lemma r_ge (n : ℕ) (hn : 0 < n) : (1:ℝ)/4 ≤ r n := by
  rw [← r_eq n hn]
  refine le_trans (prod_ge n hn) ?_
  have e := Nat.prod_divisorsAntidiagonal' (f := fun _ b => (1 - (1/2:ℝ)^b)) (n := n)
  try simp only at e
  rw [← e]
  apply Finset.prod_le_prod
  · intro x hx
    have : (1/2:ℝ)^x.2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro x hx
    have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal hx
    have hp := Nat.pos_of_mem_divisors h2
    have : (1/2:ℝ)^x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact zpow_ge _ (by linarith) (by linarith [(by positivity : (0:ℝ) < (1/2)^x.2)]) _ (moebius_eq_or _)

lemma odd_tot : ∀ m : ℕ, Odd m → m ≤ Nat.totient m ^ 2 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro ho
    have hpo : Odd p := (Nat.Odd.of_mul_right (by rw [← pow_succ, Nat.sub_add_cancel hk]; exact ho) : Odd p)
    have hp3 : 3 ≤ p := by
      rcases hpo with ⟨c, hc⟩; have := hp.two_le; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have h2 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      rw [show q + 3 - 1 = q + 2 by omega]; nlinarith
    calc p ^ (j + 1) = p ^ j * p := pow_succ _ _
      _ ≤ (p ^ j * p ^ j) * (p - 1) ^ 2 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) h2
      _ = (p ^ j * (p - 1)) ^ 2 := by ring
  | zero => intro h; simp at h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro ho
    have hoa : Odd a := Nat.Odd.of_mul_left ho
    have hob : Odd b := Nat.Odd.of_mul_right ho
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hoa) (ihb hob)

lemma tot_bound (n : ℕ) (hn : 0 < n) : n ≤ 2 * Nat.totient n ^ 2 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcop, mul_pow]
  have h1 := odd_tot m hm
  have h2 : 2 ^ k ≤ 2 * Nat.totient (2 ^ k) ^ 2 := by
    rcases k with _ | j
    · simp
    · rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [Nat.reduceSub, mul_one]
      rw [pow_succ, ← pow_mul]
      have : 2 ^ j ≤ 2 ^ (j * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc 2 ^ k * m ≤ (2 * Nat.totient (2 ^ k) ^ 2) * Nat.totient m ^ 2 := Nat.mul_le_mul h2 h1
    _ = _ := by ring

lemma pow_big : ∀ t, 10 ≤ t → 8 * t ^ 2 < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have e : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [e]; nlinarith

lemma tot_small : ∀ n < 163, 8 ∣ n → 16 ≤ n → 4 * n < 2 ^ Nat.totient n := by decide +kernel

theorem big (n : ℕ) (hn : 16 ≤ n) (h8 : 8 ∣ n) : n < ((cyclotomic n ℤ).eval 2).natAbs := by
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.totient n := ⟨_, rfl⟩
  have hb := tot_bound n (by omega)
  rw [← ht] at hb
  have hp : 4 * n < 2 ^ t := by
    by_cases ht10 : 10 ≤ t
    · have := pow_big t ht10; nlinarith
    · have : n < 163 := by
        have : t ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      rw [ht]; exact tot_small n this h8 hn
  have hr := r_ge n (by omega)
  have hv : ((((cyclotomic n ℤ).eval 2 : ℤ)) : ℝ) = (cyclotomic n ℝ).eval 2 := by
    have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℝ)
    simpa using this.symm
  have hrv : (cyclotomic n ℝ).eval 2 = r n * 2 ^ t := by
    unfold r; rw [← ht]; field_simp
  have hpR : 4 * (n:ℝ) < 2 ^ t := by exact_mod_cast hp
  have h2 : (0:ℝ) < 2 ^ t := by positivity
  have key : (n:ℝ) < (((cyclotomic n ℤ).eval 2 : ℤ) : ℝ) := by
    rw [hv, hrv]; nlinarith
  have key' : (n:ℤ) < (cyclotomic n ℤ).eval 2 := by exact_mod_cast key
  have := Int.natAbs_of_nonneg (show (0:ℤ) ≤ (cyclotomic n ℤ).eval 2 by omega)
  omega

def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ p : ℕ, p.Prime → p ∣ ((cyclotomic n ℤ).eval 2).natAbs → p ≤ n) →
    ((cyclotomic n ℤ).eval 2).natAbs ∣ n

theorem sol : H2 := by
  intro n hn hsmall
  set c := ((cyclotomic n ℤ).eval 2).natAbs with hc
  have hpos : 0 < (cyclotomic n ℤ).eval 2 := cyclotomic_pos' n (by norm_num)
  have hc0 : c ≠ 0 := by omega
  have hdvd : ∀ g, g ∣ n → g < n → (2 ^ g - 1) * c ∣ 2 ^ n - 1 := by
    intro g hg hgn
    have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.2 ⟨hg, hgn⟩)
    have h2 := Polynomial.eval_dvd (x := (2:ℤ)) h
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    rw [Int.natAbs_mul] at h3
    have e1 : ((2:ℤ) ^ g - 1).natAbs = 2 ^ g - 1 := by
      have : (((2 ^ g - 1 : ℕ)) : ℤ) = (2:ℤ) ^ g - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    have e2 : ((2:ℤ) ^ n - 1).natAbs = 2 ^ n - 1 := by
      have : (((2 ^ n - 1 : ℕ)) : ℤ) = (2:ℤ) ^ n - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    rwa [e1, e2] at h3
  have hn1 : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [← Nat.factorization_le_iff_dvd hc0 (by omega)]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  by_cases hqc : q ∣ c
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hqc]
  have := Fact.mk hq
  have hcd : c ∣ 2 ^ n - 1 := by simpa using hdvd 1 (one_dvd _) (by omega)
  have hqn : q ∣ 2 ^ n - 1 := dvd_trans hqc hcd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ 2 ^ n - 1 := by
      rw [← even_iff_two_dvd, Nat.even_sub (Nat.one_le_two_pow)]
      simp [Nat.even_pow]; omega
    exact this hqn
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  -- 2^n = 1 and 2^(q-1) = 1 in ZMod q
  have z1 : (2 : ZMod q) ^ n = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ q).2 hqn
    rw [Nat.cast_sub Nat.one_le_two_pow] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2:ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have z2 : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set g := n.gcd (q - 1) with hg
  have zg : (2 : ZMod q) ^ g = 1 := pow_gcd_eq_one.2 ⟨z1, z2⟩
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hglt : g < n := by
    rcases (Nat.le_of_dvd (by omega) hgn).lt_or_eq with h | h
    · exact h
    · exfalso
      have : n ∣ q - 1 := h ▸ Nat.gcd_dvd_right n (q - 1)
      have := Nat.le_of_dvd (by have := hq.two_le; omega) this
      have := hsmall q hq hqc
      omega
  have hqg : q ∣ 2 ^ g - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rw [zg, sub_self]
  have hgt : 1 < 2 ^ g := Nat.one_lt_two_pow (by omega)
  have hq2g : ¬ q ∣ 2 ^ g := by
    intro h
    have := (Nat.Prime.dvd_of_dvd_pow hq h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have lte := padicValNat.pow_sub_pow (p := q) hqodd (x := 2 ^ g) (y := 1) hgt hqg hq2g
    (n := n / g) (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
  rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hgn] at lte
  have hf := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by omega) hc0) hn1).2 (hdvd g hgn hglt) q
  rw [Nat.factorization_mul (by omega) hc0, Finsupp.add_apply] at hf
  simp only [Nat.factorization_def _ hq] at hf ⊢
  rw [lte] at hf
  have hnd : (n / g).factorization q ≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
      (by omega)).2 (Nat.div_dvd_of_dvd hgn) q
  simp only [Nat.factorization_def _ hq] at hnd
  omega

theorem exists_prime (n : ℕ) (hn : 16 ≤ n) (h8 : 8 ∣ n) :
    ∃ q, q.Prime ∧ n < q ∧ q ∣ ((cyclotomic n ℤ).eval 2).natAbs := by
  by_contra hcon
  push Not at hcon
  have hd := sol n (by omega) (fun p hp hd => by
    by_contra h; exact absurd (hcon p hp (by omega)) (not_not.2 hd))
  have := Nat.le_of_dvd (by omega) hd
  have := big n hn h8
  omega

theorem prim (n : ℕ) (hn : 16 ≤ n) (h8 : 8 ∣ n) :
    ∃ q, q.Prime ∧ n < q ∧ IsPrimitiveRoot (2 : ZMod q) n := by
  obtain ⟨q, hq, hnq, hqd⟩ := exists_prime n hn h8
  refine ⟨q, hq, hnq, ?_⟩
  have := Fact.mk hq
  have hne : NeZero ((n : ℕ) : ZMod q) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have e := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
  simp only [eq_intCast, Int.cast_ofNat] at e
  rw [IsRoot, e]
  have : (q:ℤ) ∣ (cyclotomic n ℤ).eval 2 := Int.natCast_dvd.2 hqd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 this

end X

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3.H1 := by
  intro a ha h4
  by_cases h4a : a = 4
  · subst h4a
    refine ⟨17, by norm_num, by norm_num, ?_, by norm_num⟩
    have := Fact.mk (show Nat.Prime 17 by norm_num)
    exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  obtain ⟨q, hq, hnq, hprim⟩ := X.prim (2 * a) (by omega) (by omega)
  have := Fact.mk hq
  have ho : orderOf (2 : ZMod q) = 2 * a := hprim.eq_orderOf.symm
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_eq_zero_iff'.mpr] at ho
    · omega
    · intro m hm; rw [zero_pow (by omega)]; exact zero_ne_one
  refine ⟨q, hq, ?_, ho, ho ▸ ZMod.orderOf_dvd_card_sub_one h2⟩
  have hx : ((2 : ZMod q) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]; exact hprim.pow_eq_one
  have hx1 : (2 : ZMod q) ^ a ≠ 1 := by
    intro h
    have := (hprim.pow_eq_one_iff_dvd a).1 h
    have := Nat.le_of_dvd (by omega) this
    omega
  have hm : (2 : ZMod q) ^ a + 1 = 0 := by
    have : ((2 : ZMod q) ^ a - 1) * ((2 : ZMod q) ^ a + 1) = 0 := by
      linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hx1
    · exact h
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact hm
