import OMAReductions.R_oeis_a210444_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step oeis-a210444.R1.H1: hypothesis H1 of reduction oeis-a210444.R1
-- Credit: @green-notes

open Finset OMA.S_oeis_a210444

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def isPrimeFast (n : ℕ) : Bool :=
  1 < n && (smallPrimes.all fun p => p * p > n || n % p != 0)

private lemma smallPrimes_mem {q : ℕ} (hq : q.Prime) (hlt : q < 80) : q ∈ smallPrimes := by
  have h : ∀ n ∈ Finset.range 80, n.Prime → n ∈ smallPrimes := by decide +kernel
  exact h q (Finset.mem_range.mpr hlt) hq

private lemma isPrimeFast_sound {n : ℕ} (hn : n < 6400) (hf : isPrimeFast n = true) : n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true'] at hf
  obtain ⟨h1, hall⟩ := hf
  by_contra hnp
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hdvd : q ∣ n := Nat.minFac_dvd n
  have hsq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt : q < 80 := by nlinarith
  have hmem := smallPrimes_mem hq hlt
  rcases hall q hmem with hgt | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)

private def gSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => gSum p e + p ^ (e + 1)

private lemma gSum_eq_sum_range (p e : ℕ) :
    gSum p e = (Finset.range (e + 1)).sum (fun j => p ^ j) := by
  induction e with
  | zero => simp [gSum]
  | succ e ih => simp [gSum, Finset.sum_range_succ, ih]

private lemma geomSum_eq (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * gSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [gSum]; omega
  | succ e ih =>
    change (p - 1) * (gSum p e + p ^ (e + 1)) + 1 = p ^ (e + 2)
    rw [Nat.mul_add]
    have h1 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1) * p ^ (e + 1) + 1 * p ^ (e + 1) := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * p ^ (e + 1) := by rw [← Nat.add_mul]
        _ = p * p ^ (e + 1) := by rw [Nat.sub_add_cancel hp]
        _ = p ^ (e + 1) * p := Nat.mul_comm _ _
        _ = p ^ (e + 2) := (pow_succ p (e + 1)).symm
    omega

private lemma sum_divisors_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    ∑ d ∈ (m * p ^ e).divisors, d = (∑ d ∈ m.divisors, d) * gSum p e := by
  have hcop : Nat.Coprime m (p ^ e) := ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right e
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hmul
  rw [hmul, gSum_eq_sum_range]
  congr 1
  have hs := ArithmeticFunction.sigma_one_apply_prime_pow (i := e) hp
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hs
  exact hs

private lemma cov_mul_prime_pow {m S p : ℕ} (hm : 0 < m)
    (hm_cov : ∀ k ≤ S, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) (e : ℕ) :
    ∀ k ≤ S * gSum p e, ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = k := by
  induction e with
  | zero =>
    simpa [gSum] using hm_cov
  | succ e ih =>
    intro k hk
    have hgeom : gSum p (e + 1) = gSum p e + p ^ (e + 1) := rfl
    rw [hgeom, Nat.mul_add] at hk
    let P := p ^ (e + 1)
    have hPpos : 0 < P := pow_pos hp.pos _
    let c := min (k / P) S
    let r := k - c * P
    have hc_le_S : c ≤ S := min_le_right _ _
    have hc_mul_le : c * P ≤ k :=
      (Nat.mul_le_mul_right P (min_le_left _ _)).trans (Nat.div_mul_le_self k P)
    have hr_le : r ≤ S * gSum p e := by
      by_cases hdiv : k / P ≤ S
      · have hc_eq : c = k / P := min_eq_left hdiv
        have hr_lt : r < P := by
          have hdm := Nat.div_add_mod k P
          have hmod := Nat.mod_lt k hPpos
          have hcomm : P * (k / P) = (k / P) * P := Nat.mul_comm _ _
          dsimp [r]; rw [hc_eq]; omega
        have hgs := geomSum_eq p e hp.one_lt.le
        have hle1 : p - 1 ≤ S := by omega
        have hmul1 : (p - 1) * gSum p e ≤ S * gSum p e := Nat.mul_le_mul_right _ hle1
        omega
      · have hdiv2 : S < k / P := Nat.lt_of_not_le hdiv
        have hc_eq : c = S := min_eq_right hdiv2.le
        have hSmul : S * P ≤ k := (Nat.mul_le_mul_right P hdiv2.le).trans (Nat.div_mul_le_self k P)
        change k ≤ S * gSum p e + S * P at hk
        dsimp [r]; rw [hc_eq]; omega
    obtain ⟨s₁, hs₁_sub, hs₁_sum⟩ := ih r hr_le
    obtain ⟨s₂, hs₂_sub, hs₂_sum⟩ := hm_cov c hc_le_S
    refine ⟨s₁ ∪ s₂.image (· * P), ?_, ?_⟩
    · apply Finset.union_subset
      · intro x hx
        have hx_dvd := (Nat.mem_divisors.mp (hs₁_sub hx)).1
        exact Nat.mem_divisors.mpr ⟨hx_dvd.trans (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p (Nat.le_succ e))), (Nat.mul_pos hm hPpos).ne'⟩
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hd_dvd := (Nat.mem_divisors.mp (hs₂_sub hd)).1
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd_dvd P, (Nat.mul_pos hm hPpos).ne'⟩
    · have hdisj : Disjoint s₁ (s₂.image (· * P)) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx₂
        have hx_dvd := (Nat.mem_divisors.mp (hs₁_sub hx₁)).1
        have hP_dvd : P ∣ m * p ^ e := (dvd_mul_left P d).trans hx_dvd
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        have hpm : p ∣ m := by
          rw [show P = p * p ^ e from pow_succ' p e] at hP_dvd
          exact (Nat.mul_dvd_mul_iff_right hpe_pos).mp hP_dvd
        exact hndvd hpm
      rw [Finset.sum_union hdisj, hs₁_sum, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hPpos hab)]
      rw [← Finset.sum_mul, hs₂_sum]
      omega

private def prodOf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodOf rest

private def checkCert : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (p, e) :: rest, m, S =>
    isPrimeFast p && (p < 6400) && (0 < e) && (m % p != 0) && (p ≤ S + 1) &&
    checkCert rest (m * p ^ e) (S * gSum p e)

private lemma practical_of_checkCert (cert : List (ℕ × ℕ)) (m S : ℕ)
    (hm : 0 < m) (hS : ∑ d ∈ m.divisors, d = S)
    (hcov : ∀ k ≤ S, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k)
    (hcert : checkCert cert m S = true) :
    Practical (m * prodOf cert) := by
  induction cert generalizing m S with
  | nil =>
    simpa [prodOf, Practical, hS] using ⟨hm, fun k hk => hcov k (hS ▸ hk)⟩
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcert
    obtain ⟨⟨⟨⟨⟨hp_fast, hp_lt⟩, _⟩, hmod⟩, hle⟩, hrest⟩ := hcert
    have hp : p.Prime := isPrimeFast_sound hp_lt hp_fast
    have hndvd : ¬ p ∣ m := fun hd => hmod (Nat.dvd_iff_mod_eq_zero.mp hd)
    have hm' : 0 < m * p ^ e := Nat.mul_pos hm (pow_pos hp.pos e)
    have hS' : ∑ d ∈ (m * p ^ e).divisors, d = S * gSum p e := by
      rw [sum_divisors_mul_prime_pow hp hndvd, hS]
    have hcov' := cov_mul_prime_pow hm hcov hp hndvd hle e
    have ih_res := ih (m * p ^ e) (S * gSum p e) hm' hS' hcov' hrest
    simpa [prodOf, Nat.mul_assoc] using ih_res

private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma modPowFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [modPowFuel]
  | succ fuel ih =>
    rw [modPowFuel]
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have he2 : e = (e / 2) * 2 := by omega
      conv_rhs => rw [he2, pow_mul, sq]
      simp [Nat.mod_mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have he2 : e = (e / 2) * 2 + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_mul, sq]
      simp [Nat.mod_mul_mod]

private def modPow (a e m : ℕ) : ℕ := modPowFuel 26 a e m

private lemma modPow_eq {a e m : ℕ} (he : e < 67108864) : modPow a e m = a ^ e % m :=
  modPowFuel_eq 26 a e m (by norm_num at *; exact he)

private def checkFacs (p a prev : ℕ) (isP : ℕ → Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, e) :: rest =>
    prev < q && 0 < e && isP q &&
    Nat.gcd (modPow a ((p - 1) / q) p - 1) p == 1 &&
    checkFacs p a q isP rest

private def checkPock (isP : ℕ → Bool) (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let F := prodOf qs
  1 < p && p < 67108864 && p ≤ F * F && (p - 1) % F == 0 &&
  modPow a (p - 1) p == 1 &&
  checkFacs p a 0 isP qs

private lemma coprime_prodOf_of_lt {q e prev : ℕ} (hq : q.Prime) (hpq : prev < q)
    (qs : List (ℕ × ℕ)) (hstrict : ∀ x ∈ qs, q < x.1 ∧ x.1.Prime) :
    Nat.Coprime (q ^ e) (prodOf qs) := by
  induction qs with
  | nil => simp [prodOf]
  | cons hd tl ih =>
    rcases hd with ⟨q', e'⟩
    have hqq' := hstrict (q', e') List.mem_cons_self
    have hcop1 : Nat.Coprime (q ^ e) (q' ^ e') := by
      apply Nat.Coprime.pow
      exact hq.coprime_iff_not_dvd.mpr fun hd => by
        rcases hqq'.2.eq_one_or_self_of_dvd q hd with h1 | h2
        · exact hq.ne_one h1
        · omega
    exact hcop1.mul_right (ih fun x hx => hstrict x (List.mem_cons_of_mem _ hx))

private lemma checkFacs_lt {p a prev : ℕ} {isP : ℕ → Bool}
    (hisP : ∀ q, isP q = true → q.Prime) {qs : List (ℕ × ℕ)}
    (h : checkFacs p a prev isP qs = true) : ∀ x ∈ qs, prev < x.1 ∧ x.1.Prime := by
  induction qs generalizing prev with
  | nil => intro x hx; simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [checkFacs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact ⟨h.1.1.1.1, hisP q h.1.1.2⟩
    · have hih := ih h.2 x htl
      exact ⟨Nat.lt_trans h.1.1.1.1 hih.1, hih.2⟩

private lemma dvd_prodOf_step {p a prev m : ℕ} {isP : ℕ → Bool}
    (hisP : ∀ q, isP q = true → q.Prime)
    {qs : List (ℕ × ℕ)}
    (hcf : checkFacs p a prev isP qs = true)
    (hdvd_one : ∀ q e, (q, e) ∈ qs → q.Prime → 0 < e →
      Nat.gcd (modPow a ((p - 1) / q) p - 1) p = 1 → q ^ e ∣ m) :
    prodOf qs ∣ m := by
  induction qs generalizing prev with
  | nil => simp [prodOf]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [checkFacs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcf
    obtain ⟨⟨⟨⟨hlt, he⟩, hq_b⟩, hgcd⟩, hrest⟩ := hcf
    have hq : q.Prime := hisP q hq_b
    have h1 : q ^ e ∣ m := hdvd_one q e List.mem_cons_self hq he hgcd
    have h2 : prodOf tl ∣ m := ih hrest fun q' e' hmem => hdvd_one q' e' (List.mem_cons_of_mem _ hmem)
    have hcop : Nat.Coprime (q ^ e) (prodOf tl) :=
      coprime_prodOf_of_lt hq hlt tl (checkFacs_lt hisP hrest)
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma prodOf_dvd_of_mem {qs : List (ℕ × ℕ)} {q e : ℕ} (hmem : (q, e) ∈ qs) :
    q ^ e ∣ prodOf qs := by
  induction qs with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨q', e'⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih htl) _

private lemma pock_sound {isP : ℕ → Bool} (hisP : ∀ q, isP q = true → q.Prime)
    {p a : ℕ} {qs : List (ℕ × ℕ)} (hpock : checkPock isP p a qs = true) : p.Prime := by
  simp only [checkPock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpock
  obtain ⟨⟨⟨⟨⟨hp1, hp_lt⟩, hFsq⟩, hFdvd_mod⟩, ha1⟩, hfacs⟩ := hpock
  by_contra hnp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have ha1' : a ^ (p - 1) % p = 1 := by
    rw [← modPow_eq (by omega)]
    exact ha1
  have ha_zmod : (a : ZMod r) ^ (p - 1) = 1 := by
    have hdm := Nat.div_add_mod (a ^ (p - 1)) p
    rw [ha1'] at hdm
    have hc : ((a ^ (p - 1) : ℕ) : ZMod r) = ((p * (a ^ (p - 1) / p) + 1 : ℕ) : ZMod r) :=
      congrArg Nat.cast hdm.symm
    push_cast at hc
    have hp0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr_dvd
    rw [hp0, zero_mul, zero_add] at hc
    exact hc
  have ha_ne : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_zmod
    exact zero_ne_one ha_zmod
  let u : (ZMod r)ˣ := Units.mk0 (a : ZMod r) ha_ne
  have hu_pow : u ^ (p - 1) = 1 := by
    ext; simp [u, ha_zmod]
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hFdvd : prodOf qs ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFdvd_mod
  have hF_dvd_ord : prodOf qs ∣ orderOf u := by
    refine dvd_prodOf_step hisP hfacs ?_
    intro q e hmem hq he hgcd
    have hqe_dvd : q ^ e ∣ p - 1 := (prodOf_dvd_of_mem hmem).trans hFdvd
    have hnot_dvd : ¬ orderOf u ∣ (p - 1) / q := by
      intro hdvd_q
      have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_q
      let v := modPow a ((p - 1) / q) p
      have hv_pos : 1 ≤ v := by
        by_contra hlt
        have hv0 : v = 0 := by omega
        change Nat.gcd (v - 1) p = 1 at hgcd
        rw [hv0] at hgcd
        simp at hgcd
        omega
      have hv_eq : v = a ^ ((p - 1) / q) % p :=
        modPow_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have hv_zmod : (v : ZMod r) = 1 := by
        have hdm := Nat.div_add_mod (a ^ ((p - 1) / q)) p
        rw [← hv_eq] at hdm
        have hc : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = ((p * (a ^ ((p - 1) / q) / p) + v : ℕ) : ZMod r) :=
          congrArg Nat.cast hdm.symm
        push_cast at hc
        have hp0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr_dvd
        rw [hp0, zero_mul, zero_add] at hc
        have huq' : (a : ZMod r) ^ ((p - 1) / q) = 1 := by
          have := congrArg Units.val huq
          simpa [u] using this
        rw [huq'] at hc
        exact hc.symm
      have hr_dvd_v1 : r ∣ v - 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_sub hv_pos, hv_zmod, Nat.cast_one, sub_self]
      change Nat.gcd (v - 1) p = 1 at hgcd
      have hr_dvd_gcd : r ∣ Nat.gcd (v - 1) p := Nat.dvd_gcd hr_dvd_v1 hr_dvd
      rw [hgcd, Nat.dvd_one] at hr_dvd_gcd
      exact hr.ne_one hr_dvd_gcd
    by_contra hnot_qe
    have hm_pos : orderOf u ≠ 0 := (orderOf_pos u).ne'
    have hp1_ne : p - 1 ≠ 0 := by omega
    have hq_dvd_p1 : q ∣ p - 1 := (dvd_trans (dvd_pow_self q he.ne') hqe_dvd)
    have hdiv_ne : (p - 1) / q ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hq_dvd_p1
      rw [h0, mul_zero] at this
      omega
    have hfac_lt : (orderOf u).factorization q < e := by
      by_contra hge
      exact hnot_qe ((hq.pow_dvd_iff_le_factorization hm_pos).mpr (not_lt.mp hge))
    have hfac_p1 : e ≤ (p - 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization hp1_ne).mp hqe_dvd
    have hfac_m_le : (orderOf u).factorization ≤ ((p - 1) / q).factorization := by
      have hm_le_p1 := (Nat.factorization_le_iff_dvd hm_pos hp1_ne).mpr hord_dvd
      have hmul_eq : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hq_dvd_p1
      have hfac_div : ((p - 1) / q).factorization = (p - 1).factorization - q.factorization := by
        conv_rhs => rw [← hmul_eq, Nat.factorization_mul hq.ne_zero hdiv_ne]
        ext s; simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply]; omega
      intro t
      rw [hfac_div, Finsupp.tsub_apply]
      by_cases ht : t = q
      · subst ht
        rw [hq.factorization, Finsupp.single_eq_same]
        omega
      · rw [hq.factorization, Finsupp.single_apply, if_neg (Ne.symm ht), Nat.sub_zero]
        exact hm_le_p1 t
    exact hnot_dvd ((Nat.factorization_le_iff_dvd hm_pos hdiv_ne).mp hfac_m_le)
  have hord_dvd_r1 : orderOf u ∣ r - 1 := by
    have h1 : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr] at h1
    exact h1
  have hF_dvd_r1 : prodOf qs ∣ r - 1 := hF_dvd_ord.trans hord_dvd_r1
  have hr1 : 1 < r := hr.one_lt
  have hF_le_r1 : prodOf qs ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr1) hF_dvd_r1
  have hF_lt_r : prodOf qs < r := by omega
  have hFsq_lt : prodOf qs * prodOf qs < r * r :=
    Nat.mul_lt_mul'' hF_lt_r hF_lt_r
  linarith
private def bigCerts : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (6829, 2, [(2,2),(3,1),(569,1)]),
  (10243, 7, [(2,1),(3,2),(569,1)]),
  (19417, 5, [(2,3),(3,1),(809,1)]),
  (21737, 5, [(2,3),(11,1),(13,1)]),
  (22613, 2, [(2,2),(5653,1)]),
  (25703, 5, [(2,1),(71,1),(181,1)]),
  (26399, 7, [(2,1),(67,1),(197,1)]),
  (27689, 3, [(2,3),(3461,1)]),
  (30241, 11, [(2,5),(3,3)]),
  (31741, 6, [(2,2),(3,1),(5,1),(23,2)]),
  (87917, 2, [(2,2),(31,1),(709,1)]),
  (94349, 2, [(2,2),(103,1)]),
  (119533, 2, [(2,2),(3,1),(7,1),(1423,1)]),
  (64301, 2, [(2,2),(5,2),(643,1)]),
  (128603, 2, [(2,1),(64301,1)]),
  (9907, 2, [(2,1),(3,1),(13,1),(127,1)]),
  (178327, 5, [(2,1),(3,2),(9907,1)]),
  (112919, 7, [(2,1),(13,1),(43,1)]),
  (225839, 11, [(2,1),(112919,1)]),
  (48353, 3, [(2,5),(1511,1)]),
  (290119, 3, [(2,1),(3,1),(48353,1)]),
  (199211, 2, [(2,1),(5,1),(11,1),(1811,1)]),
  (398423, 5, [(2,1),(199211,1)]),
  (501383, 5, [(2,1),(7,1),(59,1)]),
  (701761, 13, [(2,6),(3,1),(5,1)]),
  (1428209, 3, [(2,4),(23,1),(3881,1)]),
  (74471, 11, [(2,1),(5,1),(11,1),(677,1)]),
  (446827, 2, [(2,1),(3,1),(74471,1)]),
  (1787309, 2, [(2,2),(446827,1)]),
  (11317, 2, [(2,2),(3,1),(23,1)]),
  (543217, 7, [(2,4),(3,1),(11317,1)]),
  (2172869, 2, [(2,2),(543217,1)]),
  (8263, 3, [(2,1),(3,5)]),
  (4015819, 3, [(2,1),(3,5),(8263,1)])
]

private def isSmallPrime (q : ℕ) : Bool := q < 6400 && isPrimeFast q

private def checkBigCerts (acc : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (p, a, qs) :: rest =>
    checkPock (fun q => isSmallPrime q || acc.contains q) p a qs &&
    checkBigCerts (p :: acc) rest

private lemma bigCerts_ok : checkBigCerts [] bigCerts = true := by decide +kernel

private lemma checkBigCerts_sound (acc : List ℕ) (cs : List (ℕ × ℕ × List (ℕ × ℕ)))
    (hacc : ∀ q, acc.contains q = true → q.Prime)
    (hcs : checkBigCerts acc cs = true) :
    ∀ x ∈ cs, x.1.Prime := by
  induction cs generalizing acc with
  | nil => intro x hx; simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨p, a, qs⟩
    simp only [checkBigCerts, Bool.and_eq_true] at hcs
    have hp : p.Prime := pock_sound (fun q hq => by
      simp only [Bool.or_eq_true] at hq
      rcases hq with hs | ha
      · simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact isPrimeFast_sound hs.1 hs.2
      · exact hacc q ha) hcs.1
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact hp
    · refine ih (p :: acc) (fun q hq => ?_) hcs.2 x htl
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hq
      rcases hq with rfl | hmem
      · exact hp
      · exact hacc q hmem

private def bigPrimes : List ℕ := bigCerts.map (·.1)

private lemma bigPrimes_prime {q : ℕ} (hq : bigPrimes.contains q = true) : q.Prime := by
  simp only [bigPrimes, List.contains_iff_mem, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact checkBigCerts_sound [] bigCerts (by simp) bigCerts_ok x hx

private def isP2 (q : ℕ) : Bool := (q < 6400 && isPrimeFast q) || bigPrimes.contains q

private lemma isP2_sound {q : ℕ} (hq : isP2 q = true) : q.Prime := by
  simp only [isP2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨h1, h2⟩ | hb
  · exact isPrimeFast_sound h1 h2
  · exact bigPrimes_prime hb

private abbrev Row := ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)

private def checkRow (n : ℕ) (r : Row) : Bool :=
  let (k, cert, a1, qs1, a2, qs2) := r
  let m := k * n
  0 < k && k < n && prodOf cert == m && checkCert cert 1 1 &&
  checkPock isP2 (m - 1) a1 qs1 && checkPock isP2 (m + 1) a2 qs2

private lemma row_sound {n : ℕ} {r : Row} (h : checkRow n r = true) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  rcases r with ⟨k, cert, a1, qs1, a2, qs2⟩
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hk0, hkn⟩, hprod⟩, hcert⟩, hp1⟩, hp2⟩ := h
  refine ⟨k, hk0, hkn, ?_, pock_sound (fun _ => isP2_sound) hp1, pock_sound (fun _ => isP2_sound) hp2⟩
  rw [← hprod]
  simpa using practical_of_checkCert cert 1 1 (by decide) (by decide) (fun t ht => by
    interval_cases t
    · exact ⟨∅, Finset.empty_subset _, rfl⟩
    · exact ⟨{1}, by decide, by decide⟩) hcert

private def checkChunk (n : ℕ) : List Row → Bool
  | [] => true
  | r :: rest => checkRow n r && checkChunk (n + 1) rest

private lemma checkChunk_sound {lo : ℕ} {rs : List Row} (h : checkChunk lo rs = true)
    {n : ℕ} (h1 : lo ≤ n) (h2 : n < lo + rs.length) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  induction rs generalizing lo with
  | nil => simp at h2; omega
  | cons r rest ih =>
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · exact heq ▸ row_sound h.1
    · exact ih h.2 (by omega) (by simp at h2; omega)
private def ch0 : List Row := [
  (15,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (6,[(2,1),(3,1),(11,1),(83,1)],2,[(2,2),(37,2)],3,[(2,1),(3,1),(11,1),(83,1)]),
  (228,[(2,3),(3,1),(19,1),(457,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,1),(19,1),(457,1)]),
  (36,[(2,2),(3,3),(5,1),(61,1)],2,[(2,1),(43,1),(383,1)],2,[(2,2),(3,3),(5,1)]),
  (30,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (4,[(2,3),(3,3),(17,1)],13,[(2,1),(5,1),(367,1)],5,[(2,3),(3,3)]),
  (468,[(2,2),(3,2),(13,1),(919,1)],2,[(2,1),(5,1),(41,1),(1049,1)],5,[(2,2),(3,2),(13,1),(919,1)]),
  (6,[(2,4),(3,1),(5,1),(23,1)],13,[(2,1),(31,1),(89,1)],11,[(2,4),(3,1),(5,1)]),
  (50,[(2,1),(3,1),(5,2),(307,1)],3,[(2,5),(1439,1)],3,[(2,1),(3,1),(5,2),(307,1)]),
  (156,[(2,3),(3,1),(13,1),(461,1)],7,[(2,1),(5,1),(19,1),(757,1)],11,[(2,3),(3,1),(13,1),(461,1)]),
  (30,[(2,1),(3,1),(5,1),(13,1),(71,1)],3,[(2,3),(3461,1)],3,[(2,1),(3,1),(5,1),(13,1)]),
  (10,[(2,3),(3,1),(5,1),(7,1),(11,1)],19,[(2,1),(31,1),(149,1)],13,[(2,3),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(5,2),(37,1)],3,[(2,3),(2081,1)],2,[(2,1),(3,2),(5,2)]),
  (285,[(2,1),(3,1),(5,1),(19,1),(463,1)],2,[(2,2),(17,1),(3881,1)],17,[(2,1),(3,1),(5,1),(19,1)]),
  (20,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (24,[(2,8),(3,1),(29,1)],7,[(2,1),(5,1),(17,1)],5,[(2,8)]),
  (798,[(2,1),(3,1),(7,1),(19,1),(929,1)],2,[(2,2),(5,1),(101,1)],3,[(2,1),(3,1),(7,1),(19,1),(929,1)]),
  (3,[(2,1),(3,2),(5,1),(31,1)],2,[(2,2),(17,1)],6,[(2,1),(3,2),(5,1)]),
  (12,[(2,2),(3,1),(7,2),(19,1)],2,[(2,1),(5,1),(1117,1)],5,[(2,2),(3,1),(7,2)]),
  (24,[(2,5),(3,1),(233,1)],5,[(2,1),(53,1),(211,1)],11,[(2,5),(3,1),(233,1)]),
  (156,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (90,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (18,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (2,[(2,4),(3,2),(13,1)],14,[(2,1),(5,1),(11,1)],10,[(2,4),(3,2)]),
  (504,[(2,3),(3,2),(7,1),(937,1)],5,[(2,1),(389,1)],11,[(2,3),(3,2),(7,1),(937,1)]),
  (21,[(2,1),(3,1),(7,2),(67,1)],3,[(2,4),(1231,1)],7,[(2,1),(3,1),(7,2)]),
  (70,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (6,[(2,3),(3,1),(5,1),(47,1)],7,[(2,1),(2819,1)],14,[(2,3),(3,1),(5,1)]),
  (480,[(2,5),(3,1),(5,1),(941,1)],7,[(2,1),(225839,1)],7,[(2,5),(3,1),(5,1),(941,1)]),
  (10,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (90,[(2,1),(3,2),(5,1),(23,1),(41,1)],3,[(2,2),(7,2),(433,1)],3,[(2,1),(3,2),(5,1),(23,1)]),
  (33,[(2,4),(3,1),(11,1),(59,1)],7,[(2,1),(5,2),(7,1)],10,[(2,4),(3,1),(11,1)]),
  (8,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (12,[(2,3),(3,1),(11,1),(43,1)],7,[(2,1),(5,2),(227,1)],7,[(2,3),(3,1),(11,1)]),
  (456,[(2,3),(3,1),(19,1),(947,1)],17,[(2,1),(5,1),(7,1),(31,1)],5,[(2,3),(3,1),(19,1),(947,1)]),
  (11,[(2,2),(3,1),(11,1),(79,1)],2,[(2,1),(13,1),(401,1)],7,[(2,2),(3,1),(11,1)]),
  (102,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (15,[(2,1),(3,1),(5,3),(19,1)],3,[(2,3),(13,1),(137,1)],3,[(2,1),(3,1),(5,3)]),
  (70,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (21,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(953,1)],11,[(2,1),(73,1),(5483,1)],11,[(2,3),(3,1),(5,1),(7,1),(953,1)]),
  (28,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (18,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (42,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (6,[(2,1),(3,2),(11,1),(29,1)],2,[(2,2),(5,1),(7,1)],10,[(2,1),(3,2),(11,1)]),
  (84,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (330,[(2,1),(3,1),(5,1),(7,1),(11,1),(137,1)],2,[(2,2),(61,1),(1297,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (5,[(2,6),(3,1),(5,2)],7,[(2,1),(2399,1)],7,[(2,6),(3,1)]),
  (72,[(2,3),(3,2),(31,2)],11,[(2,1),(5,1),(11,1),(17,1)],10,[(2,3),(3,2),(31,2)])
]

private lemma c0 (n : ℕ) (l0 : 912 ≤ n) (r0 : n < 962) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 912 ch0 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch0] using r0)

private def ch1 : List Row := [
  (111,[(2,1),(3,1),(13,1),(37,2)],2,[(2,2),(5,1),(19,1)],5,[(2,1),(3,1),(13,1),(37,2)]),
  (10,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (48,[(2,6),(3,1),(241,1)],7,[(2,1),(5,1),(7,1),(661,1)],5,[(2,6),(3,1),(241,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (2,[(2,2),(3,1),(7,1),(23,1)],2,[(2,1),(5,1),(193,1)],5,[(2,2),(3,1),(7,1)]),
  (546,[(2,1),(3,1),(7,1),(13,1),(967,1)],2,[(2,2),(5,1),(26399,1)],3,[(2,1),(3,1),(7,1),(13,1),(967,1)]),
  (36,[(2,5),(3,2),(11,2)],7,[(2,1),(7,1),(19,1)],7,[(2,5),(3,2)]),
  (22,[(2,1),(3,1),(11,1),(17,1),(19,1)],2,[(2,2),(73,2)],14,[(2,1),(3,1),(11,1),(17,1)]),
  (15,[(2,1),(3,1),(5,2),(97,1)],2,[(2,2),(3637,1)],3,[(2,1),(3,1),(5,2)]),
  (912,[(2,4),(3,1),(19,1),(971,1)],7,[(2,1),(5,2),(89,1)],10,[(2,4),(3,1),(19,1),(971,1)]),
  (10,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (54,[(2,1),(3,3),(7,1),(139,1)],2,[(2,2),(5,1),(37,1)],3,[(2,1),(3,3),(7,1)]),
  (102,[(2,2),(3,1),(17,1),(487,1)],2,[(2,1),(13,1),(3821,1)],11,[(2,2),(3,1),(17,1),(487,1)]),
  (2,[(2,1),(3,1),(5,2),(13,1)],2,[(2,2),(487,1)],3,[(2,1),(3,1),(5,2)]),
  (57,[(2,4),(3,1),(19,1),(61,1)],7,[(2,1),(5,1),(5563,1)],5,[(2,4),(3,1),(19,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(977,1)],2,[(2,1),(199,1),(1031,1)],2,[(2,2),(3,1),(5,1),(7,1),(977,1)]),
  (14,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (72,[(2,3),(3,2),(11,1),(89,1)],5,[(2,1),(13,1),(2711,1)],17,[(2,3),(3,2),(11,1)]),
  (6,[(2,3),(3,1),(5,1),(7,2)],11,[(2,1),(2939,1)],22,[(2,3),(3,1),(5,1)]),
  (18,[(2,1),(3,4),(109,1)],3,[(2,3),(2207,1)],3,[(2,1),(3,4)]),
  (120,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (546,[(2,1),(3,1),(7,1),(13,1),(983,1)],2,[(2,2),(109,1),(1231,1)],7,[(2,1),(3,1),(7,1),(13,1),(983,1)]),
  (22,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (72,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (12,[(2,3),(3,1),(17,1),(29,1)],7,[(2,1),(5,1),(7,1),(13,2)],5,[(2,3),(3,1),(17,1)]),
  (24,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (21,[(2,2),(3,1),(7,1),(13,1),(19,1)],5,[(2,1),(11,1),(23,1)],2,[(2,2),(3,1),(7,1),(13,1)]),
  (288,[(2,5),(3,2),(23,1),(43,1)],7,[(2,1),(5,1),(7,1),(13,1)],7,[(2,5),(3,2),(23,1)]),
  (3,[(2,1),(3,3),(5,1),(11,1)],3,[(2,3),(7,1)],10,[(2,1),(3,3),(5,1)]),
  (480,[(2,5),(3,1),(5,1),(991,1)],7,[(2,1),(7,1),(61,1)],7,[(2,5),(3,1),(5,1),(991,1)]),
  (51,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (66,[(2,1),(3,2),(11,1),(331,1)],3,[(2,16)],2,[(2,1),(3,2),(11,1),(331,1)]),
  (33,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (18,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (27,[(2,2),(3,4),(83,1)],6,[(2,1),(5,1),(2689,1)],5,[(2,2),(3,4)]),
  (396,[(2,2),(3,2),(11,1),(997,1)],2,[(2,1),(5,1),(13,1),(3037,1)],2,[(2,2),(3,2),(11,1),(997,1)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(499,1)],3,[(2,3),(13,1),(2447,1)],12,[(2,1),(3,1),(5,1),(17,1)]),
  (2,[(2,1),(3,3),(37,1)],2,[(2,2),(499,1)],3,[(2,1),(3,3)]),
  (3,[(2,3),(3,1),(5,3)],17,[(2,1),(1499,1)],14,[(2,3),(3,1),(5,3)]),
  (102,[(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)],2,[(2,2),(5,2),(1021,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (44,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (30,[(2,1),(3,1),(5,1),(17,1),(59,1)],3,[(2,3),(3761,1)],21,[(2,1),(3,1),(5,1),(17,1)]),
  (45,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (4,[(2,2),(3,1),(5,1),(67,1)],2,[(2,1),(7,2)],2,[(2,2),(3,1),(5,1),(67,1)]),
  (117,[(2,1),(3,2),(13,1),(503,1)],2,[(2,2),(5,2),(11,1)],3,[(2,1),(3,2),(13,1),(503,1)]),
  (150,[(2,1),(3,1),(5,2),(19,1),(53,1)],3,[(2,3),(79,1)],2,[(2,1),(3,1),(5,2),(19,1)]),
  (31,[(2,4),(3,2),(7,1),(31,1)],5,[(2,1),(17,1),(919,1)],23,[(2,4),(3,2),(7,1)]),
  (570,[(2,1),(3,1),(5,1),(19,1),(1009,1)],3,[(2,3),(29,1),(37,1)],2,[(2,1),(3,1),(5,1),(19,1),(1009,1)]),
  (33,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (60,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)])
]

private lemma c1 (n : ℕ) (l0 : 962 ≤ n) (r0 : n < 1012) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 962 ch1 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch1] using r0)

private def ch2 : List Row := [
  (81,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (546,[(2,1),(3,1),(7,1),(13,1),(1013,1)],3,[(2,3),(47,1),(1471,1)],12,[(2,1),(3,1),(7,1),(13,1),(1013,1)]),
  (2,[(2,2),(3,1),(13,2)],2,[(2,1),(1013,1)],2,[(2,2),(3,1),(13,2)]),
  (6,[(2,1),(3,1),(5,1),(7,1),(29,1)],3,[(2,3),(761,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (18,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (84,[(2,2),(3,3),(7,1),(113,1)],2,[(2,1),(11,2),(353,1)],6,[(2,2),(3,3),(7,1)]),
  (171,[(2,1),(3,2),(19,1),(509,1)],2,[(2,2),(7,1),(6217,1)],6,[(2,1),(3,2),(19,1),(509,1)]),
  (672,[(2,5),(3,1),(7,1),(1019,1)],5,[(2,1),(89,1),(3847,1)],11,[(2,5),(3,1),(7,1),(1019,1)]),
  (1,[(2,2),(3,1),(5,1),(17,1)],2,[(2,1),(509,1)],10,[(2,2),(3,1),(5,1)]),
  (360,[(2,3),(3,2),(5,1),(1021,1)],11,[(2,1),(37,1),(4967,1)],7,[(2,3),(3,2),(5,1),(1021,1)]),
  (6,[(2,2),(3,1),(7,1),(73,1)],2,[(2,1),(5,1),(613,1)],5,[(2,2),(3,1),(7,1)]),
  (4,[(2,2),(3,1),(11,1),(31,1)],2,[(2,1),(5,1),(409,1)],2,[(2,2),(3,1),(11,1)]),
  (15,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (36,[(2,2),(3,2),(5,2),(41,1)],2,[(2,1),(19,1),(971,1)],2,[(2,2),(3,2),(5,2)]),
  (13,[(2,1),(3,3),(13,1),(19,1)],3,[(2,3),(1667,1)],2,[(2,1),(3,3),(13,1)]),
  (126,[(2,1),(3,2),(7,1),(13,1),(79,1)],3,[(2,3),(5,2),(647,1)],2,[(2,1),(3,2),(7,1),(13,1)]),
  (30,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (8,[(2,3),(3,1),(7,3)],11,[(2,1),(5,1),(823,1)],10,[(2,3),(3,1),(7,3)]),
  (18,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (750,[(2,1),(3,1),(5,3),(1031,1)],6,[(2,7),(7,1)],13,[(2,1),(3,1),(5,3),(1031,1)]),
  (1,[(2,3),(3,1),(43,1)],14,[(2,1),(5,1),(103,1)],5,[(2,3),(3,1),(43,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(1033,1)],2,[(2,1),(53,1),(4093,1)],2,[(2,2),(3,1),(5,1),(7,1),(1033,1)]),
  (27,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (68,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (30,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (156,[(2,2),(3,1),(13,1),(17,1),(61,1)],6,[(2,1),(5,1),(7,1),(2311,1)],5,[(2,2),(3,1),(13,1),(17,1)]),
  (99,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (462,[(2,1),(3,1),(7,1),(11,1),(1039,1)],3,[(2,4),(19,1),(1579,1)],2,[(2,1),(3,1),(7,1),(11,1),(1039,1)]),
  (3,[(2,4),(3,1),(5,1),(13,1)],7,[(2,1),(1559,1)],7,[(2,4),(3,1),(5,1)]),
  (78,[(2,1),(3,2),(13,1),(347,1)],2,[(2,2),(53,1),(383,1)],6,[(2,1),(3,2),(13,1),(347,1)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(521,1)],2,[(2,2),(181,1)],3,[(2,1),(3,1),(5,1),(17,1),(521,1)]),
  (24,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (2,[(2,3),(3,2),(29,1)],5,[(2,1),(7,1),(149,1)],7,[(2,3),(3,2)]),
  (6,[(2,1),(3,1),(5,1),(11,1),(19,1)],2,[(2,2),(1567,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (150,[(2,2),(3,1),(5,2),(523,1)],2,[(2,1),(7,2),(1601,1)],6,[(2,2),(3,1),(5,2),(523,1)]),
  (144,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (9,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (408,[(2,3),(3,1),(17,1),(1049,1)],7,[(2,1),(5,1),(127,1)],5,[(2,3),(3,1),(17,1),(1049,1)]),
  (1,[(2,1),(3,1),(5,2),(7,1)],3,[(2,3),(131,1)],7,[(2,1),(3,1),(5,2)]),
  (408,[(2,3),(3,1),(17,1),(1051,1)],5,[(2,1),(7,1),(109,1)],14,[(2,3),(3,1),(17,1),(1051,1)]),
  (99,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (10,[(2,1),(3,4),(5,1),(13,1)],3,[(2,5),(7,1)],3,[(2,1),(3,4)]),
  (48,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (90,[(2,1),(3,2),(5,2),(211,1)],2,[(2,2),(7,1),(3391,1)],6,[(2,1),(3,2),(5,2)]),
  (2,[(2,6),(3,1),(11,1)],7,[(2,1),(5,1),(211,1)],5,[(2,6)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (120,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (6,[(2,3),(3,1),(5,1),(53,1)],13,[(2,1),(11,1),(17,2)],19,[(2,3),(3,1),(5,1)]),
  (588,[(2,2),(3,1),(7,2),(1061,1)],2,[(2,1),(17,1),(59,1)],2,[(2,2),(3,1),(7,2),(1061,1)])
]

private lemma c2 (n : ℕ) (l0 : 1012 ≤ n) (r0 : n < 1062) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1012 ch2 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch2] using r0)

private def ch3 : List Row := [
  (34,[(2,2),(3,2),(17,1),(59,1)],2,[(2,1),(7,1),(2579,1)],2,[(2,2),(3,2),(17,1)]),
  (864,[(2,5),(3,3),(1063,1)],13,[(2,1),(5,1),(29,1),(3167,1)],5,[(2,5),(3,3),(1063,1)]),
  (60,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (2,[(2,1),(3,1),(5,1),(71,1)],3,[(2,4),(7,1)],2,[(2,1),(3,1),(5,1),(71,1)]),
  (42,[(2,2),(3,1),(7,1),(13,1),(41,1)],6,[(2,1),(5,1),(11,2)],5,[(2,2),(3,1),(7,1),(13,1)]),
  (210,[(2,1),(3,1),(5,1),(7,1),(11,1),(97,1)],3,[(2,2),(13,1),(31,1)],6,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (4,[(2,4),(3,1),(89,1)],7,[(2,1),(5,1),(7,1)],5,[(2,4),(3,1),(89,1)]),
  (882,[(2,1),(3,2),(7,2),(1069,1)],3,[(2,3),(19,1),(6203,1)],7,[(2,1),(3,2),(7,2),(1069,1)]),
  (9,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (2,[(2,1),(3,2),(7,1),(17,1)],2,[(2,2),(5,1),(107,1)],3,[(2,1),(3,2),(7,1)]),
  (96,[(2,9),(3,1),(67,1)],7,[(2,1),(5,1),(41,1)],5,[(2,9)]),
  (30,[(2,1),(3,1),(5,1),(29,1),(37,1)],2,[(2,2),(13,1),(619,1)],6,[(2,1),(3,1),(5,1),(29,1)]),
  (92,[(2,3),(3,1),(23,1),(179,1)],5,[(2,1),(127,1),(389,1)],17,[(2,3),(3,1),(23,1)]),
  (6,[(2,1),(3,1),(5,2),(43,1)],3,[(2,4),(13,1)],3,[(2,1),(3,1),(5,2)]),
  (33,[(2,2),(3,1),(11,1),(269,1)],2,[(2,1),(41,1),(433,1)],2,[(2,2),(3,1),(11,1),(269,1)]),
  (70,[(2,1),(3,1),(5,1),(7,1),(359,1)],2,[(2,2),(47,1),(401,1)],3,[(2,1),(3,1),(5,1),(7,1),(359,1)]),
  (21,[(2,1),(3,1),(7,3),(11,1)],2,[(2,2),(5659,1)],6,[(2,1),(3,1),(7,3)]),
  (18,[(2,1),(3,2),(13,1),(83,1)],3,[(2,2),(5,1),(971,1)],3,[(2,1),(3,2),(13,1)]),
  (7,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (78,[(2,1),(3,1),(13,1),(23,1),(47,1)],2,[(2,2),(107,1)],6,[(2,1),(3,1),(13,1),(23,1)]),
  (90,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (40,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (45,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (60,[(2,2),(3,1),(5,2),(7,1),(31,1)],2,[(2,1),(11,2),(269,1)],2,[(2,2),(3,1),(5,2)]),
  (33,[(2,1),(3,2),(11,1),(181,1)],2,[(2,2),(17,2)],6,[(2,1),(3,2),(11,1)]),
  (714,[(2,1),(3,1),(7,1),(17,1),(1087,1)],2,[(2,2),(11,1),(31,1)],3,[(2,1),(3,1),(7,1),(17,1),(1087,1)]),
  (24,[(2,9),(3,1),(17,1)],7,[(2,1),(5,1),(7,1),(373,1)],5,[(2,9)]),
  (10,[(2,1),(3,2),(5,1),(11,2)],3,[(2,3),(1361,1)],2,[(2,1),(3,2),(5,1),(11,2)]),
  (36,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (450,[(2,1),(3,2),(5,2),(1091,1)],2,[(2,2),(139,1),(883,1)],15,[(2,1),(3,2),(5,2),(1091,1)]),
  (1,[(2,2),(3,1),(7,1),(13,1)],2,[(2,1),(5,1),(109,1)],5,[(2,2),(3,1),(7,1)]),
  (576,[(2,6),(3,2),(1093,1)],5,[(2,1),(7,1),(193,1)],11,[(2,6),(3,2),(1093,1)]),
  (132,[(2,3),(3,1),(11,1),(547,1)],5,[(2,1),(103,1),(701,1)],13,[(2,3),(3,1),(11,1),(547,1)]),
  (6,[(2,1),(3,2),(5,1),(73,1)],3,[(2,3),(821,1)],3,[(2,1),(3,2),(5,1)]),
  (90,[(2,4),(3,2),(5,1),(137,1)],7,[(2,1),(149,1),(331,1)],17,[(2,4),(3,2),(5,1)]),
  (630,[(2,1),(3,2),(5,1),(7,1),(1097,1)],2,[(2,2),(11,1),(113,1)],11,[(2,1),(3,2),(5,1),(7,1),(1097,1)]),
  (21,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(157,1)],3,[(2,3),(13,1),(317,1)],11,[(2,1),(3,1),(5,1),(7,1)]),
  (3,[(2,2),(3,1),(5,2),(11,1)],2,[(2,1),(17,1),(97,1)],6,[(2,2),(3,1),(5,2)]),
  (50,[(2,1),(3,1),(5,2),(367,1)],6,[(2,3),(7,1),(983,1)],2,[(2,1),(3,1),(5,2),(367,1)]),
  (84,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (984,[(2,3),(3,1),(41,1),(1103,1)],7,[(2,1),(5,2),(7,2)],5,[(2,3),(3,1),(41,1),(1103,1)]),
  (5,[(2,4),(3,1),(5,1),(23,1)],13,[(2,1),(31,1),(89,1)],11,[(2,4),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(5,1),(13,1),(17,1)],3,[(2,4),(11,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (30,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (10,[(2,1),(3,3),(5,1),(41,1)],2,[(2,2),(2767,1)],3,[(2,1),(3,3),(5,1)]),
  (90,[(2,3),(3,2),(5,1),(277,1)],7,[(2,1),(73,1),(683,1)],11,[(2,3),(3,2),(5,1)]),
  (672,[(2,5),(3,1),(7,1),(1109,1)],5,[(2,1),(17,1),(23,1),(953,1)],11,[(2,5),(3,1),(7,1),(1109,1)]),
  (3,[(2,1),(3,2),(5,1),(37,1)],3,[(2,8)],3,[(2,1),(3,2),(5,1)]),
  (30,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)])
]

private lemma c3 (n : ℕ) (l0 : 1062 ≤ n) (r0 : n < 1112) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1062 ch3 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch3] using r0)

private def ch4 : List Row := [
  (9,[(2,3),(3,2),(139,1)],5,[(2,1),(5003,1)],11,[(2,3),(3,2),(139,1)]),
  (14,[(2,1),(3,1),(7,2),(53,1)],2,[(2,2),(5,1),(19,1)],3,[(2,1),(3,1),(7,2)]),
  (555,[(2,1),(3,1),(5,1),(37,1),(557,1)],2,[(2,2),(7,1),(71,1)],6,[(2,1),(3,1),(5,1),(37,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(223,1)],2,[(2,2),(23,1),(509,1)],3,[(2,1),(3,1),(5,1),(7,1),(223,1)]),
  (10,[(2,3),(3,2),(5,1),(31,1)],7,[(2,1),(7,1),(797,1)],7,[(2,3),(3,2),(5,1)]),
  (666,[(2,1),(3,2),(37,1),(1117,1)],3,[(2,4),(5,1),(17,1)],3,[(2,1),(3,2),(37,1),(1117,1)]),
  (126,[(2,2),(3,2),(7,1),(13,1),(43,1)],5,[(2,1),(11,1),(19,1)],10,[(2,2),(3,2),(7,1),(13,1)]),
  (80,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (3,[(2,5),(3,1),(5,1),(7,1)],11,[(2,1),(23,1),(73,1)],11,[(2,5),(3,1)]),
  (228,[(2,2),(3,1),(19,2),(59,1)],2,[(2,1),(47,1),(2719,1)],2,[(2,2),(3,1),(19,2)]),
  (15,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (666,[(2,1),(3,2),(37,1),(1123,1)],2,[(2,2),(13,1),(19,1)],3,[(2,1),(3,2),(37,1),(1123,1)]),
  (87,[(2,2),(3,1),(29,1),(281,1)],2,[(2,1),(13,1),(3761,1)],2,[(2,2),(3,1),(29,1)]),
  (8,[(2,3),(3,2),(5,3)],7,[(2,1),(11,1),(409,1)],7,[(2,3),(3,2),(5,3)]),
  (108,[(2,3),(3,3),(563,1)],5,[(2,1),(41,1),(1483,1)],7,[(2,3),(3,3),(563,1)]),
  (6,[(2,1),(3,1),(7,2),(23,1)],3,[(2,3),(5,1),(13,2)],2,[(2,1),(3,1),(7,2)]),
  (5,[(2,3),(3,1),(5,1),(47,1)],7,[(2,1),(2819,1)],14,[(2,3),(3,1),(5,1)]),
  (750,[(2,1),(3,1),(5,3),(1129,1)],2,[(2,2),(7,1),(30241,1)],3,[(2,1),(3,1),(5,3),(1129,1)]),
  (6,[(2,2),(3,1),(5,1),(113,1)],2,[(2,1),(3389,1)],2,[(2,2),(3,1),(5,1),(113,1)]),
  (18,[(2,1),(3,3),(13,1),(29,1)],2,[(2,2),(7,1),(727,1)],11,[(2,1),(3,3),(13,1)]),
  (99,[(2,2),(3,2),(11,1),(283,1)],2,[(2,1),(137,1),(409,1)],6,[(2,2),(3,2),(11,1)]),
  (126,[(2,1),(3,2),(7,1),(11,1),(103,1)],2,[(2,2),(89,1),(401,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (2,[(2,2),(3,4),(7,1)],2,[(2,1),(11,1),(103,1)],2,[(2,2),(3,4)]),
  (96,[(2,5),(3,1),(5,1),(227,1)],11,[(2,1),(157,1),(347,1)],7,[(2,5),(3,1),(5,1)]),
  (42,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (116,[(2,2),(3,1),(29,1),(379,1)],6,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(29,1),(379,1)]),
  (234,[(2,2),(3,2),(13,1),(569,1)],6,[(2,1),(5,1),(31,1),(859,1)],2,[(2,2),(3,2),(13,1),(569,1)]),
  (72,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (11,[(2,2),(3,1),(5,1),(11,1),(19,1)],2,[(2,1),(6269,1)],14,[(2,2),(3,1),(5,1),(11,1)]),
  (12,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (234,[(2,2),(3,2),(13,1),(571,1)],2,[(2,1),(53,1),(2521,1)],6,[(2,2),(3,2),(13,1),(571,1)]),
  (16,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (45,[(2,3),(3,2),(5,1),(11,1),(13,1)],7,[(2,1),(7,1),(3677,1)],17,[(2,3),(3,2),(5,1)]),
  (24,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (15,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (60,[(2,2),(3,1),(5,1),(31,1),(37,1)],2,[(2,1),(19,1),(1811,1)],14,[(2,2),(3,1),(5,1),(31,1)]),
  (9,[(2,2),(3,2),(7,1),(41,1)],2,[(2,1),(5,1),(1033,1)],5,[(2,2),(3,2),(7,1)]),
  (72,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (30,[(2,2),(3,1),(5,3),(23,1)],2,[(2,1),(47,1),(367,1)],7,[(2,2),(3,1),(5,3)]),
  (552,[(2,3),(3,1),(23,1),(1151,1)],17,[(2,1),(5,2),(97,1)],7,[(2,3),(3,1),(23,1),(1151,1)]),
  (1,[(2,7),(3,2)],17,[(2,1),(5,2)],5,[(2,7)]),
  (540,[(2,2),(3,3),(5,1),(1153,1)],2,[(2,1),(193,1),(1613,1)],10,[(2,2),(3,3),(5,1),(1153,1)]),
  (180,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (2,[(2,1),(3,1),(5,1),(7,1),(11,1)],2,[(2,2),(577,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (3,[(2,2),(3,1),(17,2)],2,[(2,1),(1733,1)],2,[(2,2),(3,1),(17,2)]),
  (306,[(2,1),(3,2),(13,1),(17,1),(89,1)],3,[(2,3),(5,1),(53,1)],3,[(2,1),(3,2),(13,1),(17,1)]),
  (24,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (42,[(2,1),(3,1),(7,1),(19,1),(61,1)],2,[(2,2),(43,1),(283,1)],3,[(2,1),(3,1),(7,1),(19,1)]),
  (6,[(2,4),(3,1),(5,1),(29,1)],7,[(2,1),(7,2)],13,[(2,4),(3,1),(5,1)]),
  (12,[(2,2),(3,4),(43,1)],2,[(2,1),(5,1),(7,1),(199,1)],2,[(2,2),(3,4)])
]

private lemma c4 (n : ℕ) (l0 : 1112 ≤ n) (r0 : n < 1162) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1112 ch4 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch4] using r0)

private def ch5 : List Row := [
  (9,[(2,1),(3,2),(7,1),(83,1)],3,[(2,3),(1307,1)],2,[(2,1),(3,2),(7,1)]),
  (1026,[(2,1),(3,3),(19,1),(1163,1)],2,[(2,2),(11,1),(47,1)],3,[(2,1),(3,3),(19,1),(1163,1)]),
  (68,[(2,4),(3,1),(17,1),(97,1)],13,[(2,1),(5,2),(1583,1)],10,[(2,4),(3,1),(17,1)]),
  (84,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(53,1)],3,[(2,4),(1093,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(389,1)],2,[(2,2),(179,1)],6,[(2,1),(3,1),(7,1),(11,1)]),
  (234,[(2,5),(3,2),(13,1),(73,1)],11,[(2,1),(5,1),(151,1)],7,[(2,5),(3,2),(13,1)]),
  (198,[(2,1),(3,2),(7,1),(11,1),(167,1)],2,[(2,2),(5,1),(71,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (2,[(2,2),(3,2),(5,1),(13,1)],2,[(2,1),(7,1),(167,1)],7,[(2,2),(3,2),(5,1)]),
  (1128,[(2,3),(3,1),(47,1),(1171,1)],5,[(2,1),(7,1),(94349,1)],7,[(2,3),(3,1),(47,1),(1171,1)]),
  (165,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (60,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (243,[(2,1),(3,5),(587,1)],3,[(2,5),(5,1),(1783,1)],2,[(2,1),(3,5),(587,1)]),
  (102,[(2,1),(3,1),(5,2),(17,1),(47,1)],3,[(2,3),(71,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (3,[(2,3),(3,2),(7,2)],5,[(2,1),(41,1)],17,[(2,3),(3,2)]),
  (60,[(2,2),(3,1),(5,1),(11,1),(107,1)],2,[(2,1),(17,1),(31,1)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (36,[(2,3),(3,2),(19,1),(31,1)],5,[(2,1),(7,1),(13,1),(233,1)],14,[(2,3),(3,2),(19,1)]),
  (8,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (3,[(2,2),(3,1),(5,1),(59,1)],2,[(2,1),(29,1),(61,1)],6,[(2,2),(3,1),(5,1)]),
  (468,[(2,2),(3,2),(13,1),(1181,1)],2,[(2,1),(7,1),(11,1),(37,1)],6,[(2,2),(3,2),(13,1),(1181,1)]),
  (16,[(2,5),(3,1),(197,1)],14,[(2,1),(5,1),(31,1)],7,[(2,5),(3,1),(197,1)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(13,2)],2,[(2,1),(23,1),(1543,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (45,[(2,5),(3,2),(5,1),(37,1)],7,[(2,1),(17,1),(1567,1)],11,[(2,5),(3,2)]),
  (28,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (153,[(2,1),(3,2),(17,1),(593,1)],3,[(2,4),(11,1),(1031,1)],11,[(2,1),(3,2),(17,1),(593,1)]),
  (696,[(2,3),(3,1),(29,1),(1187,1)],7,[(2,1),(5,2),(13,1),(31,1)],7,[(2,3),(3,1),(29,1),(1187,1)]),
  (6,[(2,3),(3,4),(11,1)],5,[(2,1),(7,1),(509,1)],7,[(2,3),(3,4)]),
  (42,[(2,1),(3,1),(7,1),(29,1),(41,1)],3,[(2,4),(3121,1)],7,[(2,1),(3,1),(7,1),(29,1)]),
  (9,[(2,1),(3,2),(5,1),(7,1),(17,1)],2,[(2,2),(2677,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (100,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (21,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (510,[(2,1),(3,1),(5,1),(17,1),(1193,1)],2,[(2,2),(37,1),(4111,1)],12,[(2,1),(3,1),(5,1),(17,1),(1193,1)]),
  (15,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (210,[(2,1),(3,1),(5,2),(7,1),(239,1)],2,[(2,2),(43,1),(1459,1)],6,[(2,1),(3,1),(5,2),(7,1)]),
  (72,[(2,5),(3,2),(13,1),(23,1)],11,[(2,1),(5,1),(79,1)],5,[(2,5),(3,2),(13,1)]),
  (4,[(2,2),(3,2),(7,1),(19,1)],2,[(2,1),(2393,1)],2,[(2,2),(3,2),(7,1)]),
  (135,[(2,1),(3,3),(5,1),(599,1)],3,[(2,6),(7,1)],2,[(2,1),(3,3),(5,1),(599,1)]),
  (120,[(2,3),(3,1),(5,1),(11,1),(109,1)],7,[(2,1),(7,1),(43,1)],7,[(2,3),(3,1),(5,1),(11,1)]),
  (4,[(2,6),(3,1),(5,2)],7,[(2,1),(2399,1)],7,[(2,6),(3,1)]),
  (900,[(2,2),(3,2),(5,2),(1201,1)],2,[(2,1),(7,1),(13,1),(5939,1)],2,[(2,2),(3,2),(5,2),(1201,1)]),
  (540,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (66,[(2,1),(3,2),(11,1),(401,1)],2,[(2,2),(23,1),(863,1)],3,[(2,1),(3,2),(11,1),(401,1)]),
  (12,[(2,4),(3,1),(7,1),(43,1)],5,[(2,1),(31,1),(233,1)],22,[(2,4),(3,1),(7,1)]),
  (150,[(2,1),(3,1),(5,3),(241,1)],2,[(2,2),(73,1),(619,1)],3,[(2,1),(3,1),(5,3)]),
  (23,[(2,1),(3,2),(23,1),(67,1)],3,[(2,3),(3467,1)],3,[(2,1),(3,2),(23,1)]),
  (126,[(2,1),(3,2),(7,1),(17,1),(71,1)],3,[(2,4),(5,1),(1901,1)],3,[(2,1),(3,2),(7,1),(17,1)]),
  (81,[(2,3),(3,4),(151,1)],5,[(2,1),(7,1),(29,1)],13,[(2,3),(3,4)]),
  (20,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (9,[(2,1),(3,2),(5,1),(11,2)],3,[(2,3),(1361,1)],2,[(2,1),(3,2),(5,1),(11,2)]),
  (138,[(2,1),(3,1),(7,1),(23,1),(173,1)],2,[(2,2),(41,1),(1019,1)],3,[(2,1),(3,1),(7,1),(23,1)])
]

private lemma c5 (n : ℕ) (l0 : 1162 ≤ n) (r0 : n < 1212) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1162 ch5 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch5] using r0)

private def ch6 : List Row := [
  (19,[(2,2),(3,1),(19,1),(101,1)],2,[(2,1),(29,1),(397,1)],2,[(2,2),(3,1),(19,1)]),
  (714,[(2,1),(3,1),(7,1),(17,1),(1213,1)],3,[(2,5),(5,1),(5413,1)],7,[(2,1),(3,1),(7,1),(17,1),(1213,1)]),
  (120,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (8,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (12,[(2,8),(3,1),(19,1)],11,[(2,1),(5,1),(1459,1)],5,[(2,8)]),
  (714,[(2,1),(3,1),(7,1),(17,1),(1217,1)],3,[(2,3),(47,1),(2311,1)],3,[(2,1),(3,1),(7,1),(17,1),(1217,1)]),
  (5,[(2,1),(3,1),(5,1),(7,1),(29,1)],3,[(2,3),(761,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (12,[(2,2),(3,1),(23,1),(53,1)],2,[(2,1),(71,1)],2,[(2,2),(3,1),(23,1)]),
  (27,[(2,2),(3,3),(5,1),(61,1)],2,[(2,1),(43,1),(383,1)],2,[(2,2),(3,3),(5,1)]),
  (8,[(2,3),(3,1),(11,1),(37,1)],5,[(2,1),(19,1),(257,1)],13,[(2,3),(3,1),(11,1)]),
  (6,[(2,2),(3,1),(13,1),(47,1)],2,[(2,1),(5,1),(733,1)],6,[(2,2),(3,1),(13,1)]),
  (504,[(2,3),(3,2),(7,1),(1223,1)],17,[(2,1),(5,1),(53,1),(1163,1)],10,[(2,3),(3,2),(7,1),(1223,1)]),
  (3,[(2,3),(3,3),(17,1)],13,[(2,1),(5,1),(367,1)],5,[(2,3),(3,3)]),
  (6,[(2,1),(3,1),(5,2),(7,2)],2,[(2,2),(11,1),(167,1)],6,[(2,1),(3,1),(5,2)]),
  (165,[(2,1),(3,1),(5,1),(11,1),(613,1)],3,[(2,4),(47,1)],3,[(2,1),(3,1),(5,1),(11,1),(613,1)]),
  (76,[(2,2),(3,1),(19,1),(409,1)],2,[(2,1),(5,3),(373,1)],2,[(2,2),(3,1),(19,1),(409,1)]),
  (60,[(2,4),(3,1),(5,1),(307,1)],14,[(2,1),(11,1),(17,1)],14,[(2,4),(3,1),(5,1),(307,1)]),
  (540,[(2,2),(3,3),(5,1),(1229,1)],2,[(2,1),(167,1),(1987,1)],2,[(2,2),(3,3),(5,1),(1229,1)]),
  (1,[(2,1),(3,1),(5,1),(41,1)],2,[(2,2),(307,1)],3,[(2,1),(3,1),(5,1),(41,1)]),
  (570,[(2,1),(3,1),(5,1),(19,1),(1231,1)],2,[(2,2),(11,1),(37,1)],3,[(2,1),(3,1),(5,1),(19,1),(1231,1)]),
  (45,[(2,4),(3,2),(5,1),(7,1),(11,1)],13,[(2,1),(53,1),(523,1)],31,[(2,4),(3,2),(5,1)]),
  (26,[(2,1),(3,2),(13,1),(137,1)],3,[(2,3),(4007,1)],2,[(2,1),(3,2),(13,1)]),
  (147,[(2,1),(3,1),(7,2),(617,1)],2,[(2,2),(101,1),(449,1)],3,[(2,1),(3,1),(7,2),(617,1)]),
  (168,[(2,3),(3,1),(5,1),(7,1),(13,1),(19,1)],17,[(2,1),(227,1),(457,1)],31,[(2,3),(3,1),(5,1),(7,1)]),
  (13,[(2,2),(3,1),(13,1),(103,1)],2,[(2,1),(29,1),(277,1)],2,[(2,2),(3,1),(13,1)]),
  (666,[(2,1),(3,2),(37,1),(1237,1)],3,[(2,5),(5,1),(19,1)],2,[(2,1),(3,2),(37,1),(1237,1)]),
  (180,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (48,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (9,[(2,3),(3,2),(5,1),(31,1)],7,[(2,1),(7,1),(797,1)],7,[(2,3),(3,2),(5,1)]),
  (78,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (4,[(2,3),(3,3),(23,1)],5,[(2,1),(13,1),(191,1)],11,[(2,3),(3,3)]),
  (6,[(2,1),(3,1),(11,1),(113,1)],3,[(2,5),(233,1)],2,[(2,1),(3,1),(11,1),(113,1)]),
  (117,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (26,[(2,1),(3,1),(5,1),(13,1),(83,1)],6,[(2,4),(7,1),(17,2)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (93,[(2,1),(3,1),(7,1),(31,1),(89,1)],2,[(2,2),(59,1),(491,1)],7,[(2,1),(3,1),(7,1),(31,1)]),
  (264,[(2,3),(3,1),(11,1),(29,1),(43,1)],5,[(2,1),(241,1),(683,1)],14,[(2,3),(3,1),(11,1),(29,1)]),
  (6,[(2,6),(3,2),(13,1)],5,[(2,1),(19,1),(197,1)],7,[(2,6),(3,2)]),
  (858,[(2,1),(3,1),(11,1),(13,1),(1249,1)],3,[(2,3),(5,1),(73,1)],2,[(2,1),(3,1),(11,1),(13,1),(1249,1)]),
  (21,[(2,1),(3,1),(5,4),(7,1)],3,[(2,3),(17,1),(193,1)],2,[(2,1),(3,1),(5,4)]),
  (8,[(2,3),(3,2),(139,1)],5,[(2,1),(5003,1)],11,[(2,3),(3,2),(139,1)]),
  (144,[(2,6),(3,2),(313,1)],5,[(2,1),(109,1),(827,1)],11,[(2,6),(3,2)]),
  (84,[(2,2),(3,1),(7,2),(179,1)],2,[(2,1),(5,3),(421,1)],6,[(2,2),(3,1),(7,2)]),
  (5,[(2,1),(3,1),(5,1),(11,1),(19,1)],2,[(2,2),(1567,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (36,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (102,[(2,4),(3,1),(17,1),(157,1)],7,[(2,1),(5,1),(23,1),(557,1)],10,[(2,4),(3,1),(17,1)]),
  (64,[(2,6),(3,1),(419,1)],5,[(2,1),(19,1),(29,1)],7,[(2,6),(3,1),(419,1)]),
  (6,[(2,2),(3,1),(17,1),(37,1)],2,[(2,1),(7,3)],2,[(2,2),(3,1),(17,1)]),
  (600,[(2,3),(3,1),(5,2),(1259,1)],7,[(2,1),(7,1),(79,1)],14,[(2,3),(3,1),(5,2),(1259,1)]),
  (5,[(2,2),(3,2),(5,2),(7,1)],2,[(2,1),(47,1)],10,[(2,2),(3,2),(5,2)]),
  (18,[(2,1),(3,2),(13,1),(97,1)],3,[(2,3),(2837,1)],12,[(2,1),(3,2),(13,1)])
]

private lemma c6 (n : ℕ) (l0 : 1212 ≤ n) (r0 : n < 1262) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1212 ch6 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch6] using r0)

private def ch7 : List Row := [
  (135,[(2,1),(3,3),(5,1),(631,1)],3,[(2,7),(11,3)],11,[(2,1),(3,3),(5,1),(631,1)]),
  (64,[(2,6),(3,1),(421,1)],7,[(2,1),(5,1),(59,1)],5,[(2,6),(3,1),(421,1)]),
  (27,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (6,[(2,1),(3,1),(5,1),(11,1),(23,1)],2,[(2,2),(7,1),(271,1)],6,[(2,1),(3,1),(5,1),(11,1)]),
  (28,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (120,[(2,3),(3,1),(5,1),(7,1),(181,1)],19,[(2,1),(19,1),(4001,1)],11,[(2,3),(3,1),(5,1),(7,1)]),
  (255,[(2,2),(3,1),(5,1),(17,1),(317,1)],2,[(2,1),(269,1),(601,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (22,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (18,[(2,2),(3,2),(5,1),(127,1)],2,[(2,1),(11,1),(1039,1)],2,[(2,2),(3,2),(5,1)]),
  (60,[(2,2),(3,1),(5,1),(31,1),(41,1)],2,[(2,1),(7,1),(13,1),(419,1)],2,[(2,2),(3,1),(5,1),(31,1)]),
  (5,[(2,3),(3,1),(5,1),(53,1)],13,[(2,1),(11,1),(17,2)],19,[(2,3),(3,1),(5,1)]),
  (96,[(2,5),(3,1),(19,1),(67,1)],7,[(2,1),(7,2),(29,1)],7,[(2,5),(3,1),(19,1)]),
  (3,[(2,1),(3,1),(7,2),(13,1)],3,[(2,2),(5,1),(191,1)],3,[(2,1),(3,1),(7,2)]),
  (2,[(2,1),(3,1),(5,2),(17,1)],2,[(2,2),(7,2)],3,[(2,1),(3,1),(5,2)]),
  (15,[(2,2),(3,1),(5,1),(11,1),(29,1)],2,[(2,1),(7,1),(1367,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (624,[(2,4),(3,1),(13,1),(1277,1)],5,[(2,1),(398423,1)],19,[(2,4),(3,1),(13,1),(1277,1)]),
  (46,[(2,2),(3,2),(23,1),(71,1)],2,[(2,1),(7,1),(13,1),(17,1)],2,[(2,2),(3,2),(23,1)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(1279,1)],2,[(2,2),(7,1),(23,1),(1847,1)],30,[(2,1),(3,1),(5,1),(31,1),(1279,1)]),
  (12,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (18,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (144,[(2,5),(3,2),(641,1)],5,[(2,1),(241,1)],11,[(2,5),(3,2),(641,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(1283,1)],11,[(2,1),(19,1),(79,1)],11,[(2,3),(3,1),(5,1),(7,1),(1283,1)]),
  (8,[(2,5),(3,1),(107,1)],7,[(2,1),(5,1),(13,1)],10,[(2,5),(3,1),(107,1)]),
  (24,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (132,[(2,3),(3,1),(11,1),(643,1)],17,[(2,1),(5,3),(7,1)],5,[(2,3),(3,1),(11,1),(643,1)]),
  (30,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)]),
  (84,[(2,5),(3,1),(7,2),(23,1)],13,[(2,1),(5,1),(31,1),(349,1)],13,[(2,5),(3,1),(7,2)]),
  (858,[(2,1),(3,1),(11,1),(13,1),(1289,1)],6,[(2,3),(5,1),(43,1)],3,[(2,1),(3,1),(11,1),(13,1),(1289,1)]),
  (1,[(2,1),(3,1),(5,1),(43,1)],6,[(2,3),(7,1)],2,[(2,1),(3,1),(5,1),(43,1)]),
  (648,[(2,3),(3,4),(1291,1)],5,[(2,1),(31,1),(103,1)],13,[(2,3),(3,4),(1291,1)]),
  (129,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (250,[(2,1),(3,1),(5,3),(431,1)],3,[(2,4),(89,1)],10,[(2,1),(3,1),(5,3)]),
  (270,[(2,2),(3,3),(5,1),(647,1)],2,[(2,1),(73,1),(2393,1)],2,[(2,2),(3,3),(5,1),(647,1)]),
  (24,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (2,[(2,5),(3,4)],7,[(2,1),(5,1),(7,1)],7,[(2,5),(3,4)]),
  (546,[(2,1),(3,1),(7,1),(13,1),(1297,1)],6,[(2,6),(5,1),(2213,1)],2,[(2,1),(3,1),(7,1),(13,1),(1297,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(59,1)],2,[(2,2),(31,1),(157,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (242,[(2,1),(3,1),(11,2),(433,1)],2,[(2,2),(7,1),(103,1)],3,[(2,1),(3,1),(11,2)]),
  (9,[(2,2),(3,2),(5,2),(13,1)],2,[(2,1),(5849,1)],6,[(2,2),(3,2),(5,2)]),
  (1110,[(2,1),(3,1),(5,1),(37,1),(1301,1)],2,[(2,2),(149,1),(2423,1)],13,[(2,1),(3,1),(5,1),(37,1),(1301,1)]),
  (1,[(2,1),(3,1),(7,1),(31,1)],2,[(2,2),(5,2)],6,[(2,1),(3,1),(7,1)]),
  (744,[(2,3),(3,1),(31,1),(1303,1)],11,[(2,1),(5,1),(7,1),(11,1),(1259,1)],5,[(2,3),(3,1),(31,1),(1303,1)]),
  (72,[(2,6),(3,2),(163,1)],5,[(2,1),(13,1),(23,1)],14,[(2,6),(3,2)]),
  (24,[(2,3),(3,3),(5,1),(29,1)],7,[(2,1),(7,1),(2237,1)],7,[(2,3),(3,3)]),
  (192,[(2,7),(3,1),(653,1)],7,[(2,1),(5,3),(17,1)],5,[(2,7),(3,1),(653,1)]),
  (540,[(2,2),(3,3),(5,1),(1307,1)],2,[(2,1),(23,1),(67,1)],2,[(2,2),(3,3),(5,1),(1307,1)]),
  (4,[(2,4),(3,1),(109,1)],7,[(2,1),(5,1),(523,1)],10,[(2,4),(3,1),(109,1)]),
  (18,[(2,1),(3,2),(7,1),(11,1),(17,1)],3,[(2,3),(5,1),(19,1)],2,[(2,1),(3,2),(7,1),(11,1)]),
  (63,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (12,[(2,2),(3,2),(19,1),(23,1)],2,[(2,1),(5,1),(11,2)],6,[(2,2),(3,2),(19,1)])
]

private lemma c7 (n : ℕ) (l0 : 1262 ≤ n) (r0 : n < 1312) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1262 ch7 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch7] using r0)

private def ch8 : List Row := [
  (126,[(2,6),(3,2),(7,1),(41,1)],19,[(2,1),(5,1),(61,1)],5,[(2,6),(3,2)]),
  (6,[(2,1),(3,1),(13,1),(101,1)],2,[(2,2),(11,1),(179,1)],3,[(2,1),(3,1),(13,1),(101,1)]),
  (5,[(2,1),(3,2),(5,1),(73,1)],3,[(2,3),(821,1)],3,[(2,1),(3,2),(5,1)]),
  (114,[(2,1),(3,1),(5,1),(19,1),(263,1)],2,[(2,2),(11,1),(3407,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (18,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (80,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(659,1)],3,[(2,3),(19,1),(2003,1)],3,[(2,1),(3,1),(7,1),(11,1),(659,1)]),
  (750,[(2,1),(3,1),(5,3),(1319,1)],3,[(2,6),(13,1),(29,1)],2,[(2,1),(3,1),(5,3),(1319,1)]),
  (1,[(2,3),(3,1),(5,1),(11,1)],13,[(2,1),(659,1)],13,[(2,3),(3,1),(5,1)]),
  (810,[(2,1),(3,4),(5,1),(1321,1)],3,[(2,3),(131,1)],3,[(2,1),(3,4),(5,1),(1321,1)]),
  (144,[(2,5),(3,2),(661,1)],5,[(2,1),(11,1),(17,1),(509,1)],17,[(2,5),(3,2),(661,1)]),
  (14,[(2,1),(3,3),(7,3)],3,[(2,3),(5,1),(463,1)],3,[(2,1),(3,3),(7,3)]),
  (138,[(2,3),(3,1),(23,1),(331,1)],7,[(2,1),(5,1),(11,2)],13,[(2,3),(3,1),(23,1)]),
  (6,[(2,1),(3,1),(5,2),(53,1)],2,[(2,2),(1987,1)],6,[(2,1),(3,1),(5,2)]),
  (7,[(2,1),(3,1),(7,1),(13,1),(17,1)],3,[(2,6),(5,1)],2,[(2,1),(3,1),(7,1),(13,1)]),
  (720,[(2,4),(3,2),(5,1),(1327,1)],11,[(2,1),(11,1),(137,1)],23,[(2,4),(3,2),(5,1),(1327,1)]),
  (36,[(2,6),(3,2),(83,1)],5,[(2,1),(11,1),(41,1)],7,[(2,6),(3,2)]),
  (68,[(2,2),(3,1),(17,1),(443,1)],2,[(2,1),(5,1),(7,1),(1291,1)],5,[(2,2),(3,1),(17,1),(443,1)]),
  (9,[(2,1),(3,2),(5,1),(7,1),(19,1)],3,[(2,6),(11,1)],10,[(2,1),(3,2),(5,1),(7,1)]),
  (12,[(2,2),(3,1),(11,3)],2,[(2,1),(5,1),(1597,1)],7,[(2,2),(3,1),(11,3)]),
  (5,[(2,2),(3,2),(5,1),(37,1)],2,[(2,1),(3329,1)],6,[(2,2),(3,2),(5,1)]),
  (360,[(2,3),(3,2),(5,1),(31,1),(43,1)],7,[(2,1),(7,1),(151,1)],7,[(2,3),(3,2),(5,1),(31,1)]),
  (105,[(2,1),(3,1),(5,1),(7,1),(23,1),(29,1)],2,[(2,2),(19,2)],30,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (6,[(2,1),(3,2),(5,1),(89,1)],3,[(2,3),(7,1),(11,1)],14,[(2,1),(3,2),(5,1)]),
  (33,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (114,[(2,1),(3,1),(7,1),(19,1),(191,1)],3,[(2,5),(11,1),(433,1)],2,[(2,1),(3,1),(7,1),(19,1)]),
  (21,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)]),
  (12,[(2,2),(3,1),(13,1),(103,1)],2,[(2,1),(29,1),(277,1)],2,[(2,2),(3,1),(13,1)]),
  (3,[(2,2),(3,1),(5,1),(67,1)],2,[(2,1),(7,2)],2,[(2,2),(3,1),(5,1),(67,1)]),
  (90,[(2,1),(3,4),(5,1),(149,1)],3,[(2,4),(19,1),(397,1)],3,[(2,1),(3,4),(5,1)]),
  (21,[(2,1),(3,1),(7,1),(11,1),(61,1)],2,[(2,2),(5,1),(1409,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (126,[(2,1),(3,2),(7,1),(17,1),(79,1)],3,[(2,8),(661,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (2,[(2,7),(3,1),(7,1)],5,[(2,1),(17,1),(79,1)],13,[(2,7)]),
  (96,[(2,5),(3,1),(5,1),(269,1)],7,[(2,1),(11,1),(5869,1)],7,[(2,5),(3,1),(5,1)]),
  (468,[(2,3),(3,2),(13,1),(673,1)],5,[(2,1),(11,2),(19,1)],7,[(2,3),(3,2),(13,1)]),
  (84,[(2,2),(3,2),(7,1),(449,1)],2,[(2,1),(11,1),(37,1)],10,[(2,2),(3,2),(7,1),(449,1)]),
  (45,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (120,[(2,3),(3,1),(5,1),(19,1),(71,1)],7,[(2,1),(29,1),(2791,1)],21,[(2,3),(3,1),(5,1),(19,1)]),
  (3,[(2,1),(3,4),(5,2)],3,[(2,4),(11,1)],3,[(2,1),(3,4)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (126,[(2,4),(3,2),(7,1),(13,2)],11,[(2,1),(5,2),(3407,1)],5,[(2,4),(3,2),(7,1)]),
  (16,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (147,[(2,1),(3,1),(7,2),(677,1)],2,[(2,2),(17,1),(2927,1)],6,[(2,1),(3,1),(7,2),(677,1)]),
  (36,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (5,[(2,2),(3,1),(5,1),(113,1)],2,[(2,1),(3389,1)],2,[(2,2),(3,1),(5,1),(113,1)]),
  (66,[(2,1),(3,1),(11,1),(23,1),(59,1)],3,[(2,3),(5,1),(2239,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (51,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (72,[(2,3),(3,4),(151,1)],5,[(2,1),(7,1),(29,1)],13,[(2,3),(3,4)]),
  (9,[(2,4),(3,2),(5,1),(17,1)],13,[(2,1),(29,1),(211,1)],7,[(2,4),(3,2)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(1361,1)],2,[(2,1),(17,1),(31,1),(1627,1)],2,[(2,2),(3,2),(5,1),(7,1),(1361,1)])
]

private lemma c8 (n : ℕ) (l0 : 1312 ≤ n) (r0 : n < 1362) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1312 ch8 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch8] using r0)

private def ch9 : List Row := [
  (34,[(2,2),(3,1),(17,1),(227,1)],2,[(2,1),(13,2)],2,[(2,2),(3,1),(17,1),(227,1)]),
  (294,[(2,1),(3,1),(7,2),(29,1),(47,1)],3,[(2,4),(5,1),(5009,1)],2,[(2,1),(3,1),(7,2),(29,1)]),
  (3,[(2,2),(3,1),(11,1),(31,1)],2,[(2,1),(5,1),(409,1)],2,[(2,2),(3,1),(11,1)]),
  (2,[(2,1),(3,1),(5,1),(7,1),(13,1)],3,[(2,3),(11,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (297,[(2,1),(3,3),(11,1),(683,1)],2,[(2,2),(5,2),(4057,1)],7,[(2,1),(3,3),(11,1),(683,1)]),
  (924,[(2,2),(3,1),(7,1),(11,1),(1367,1)],2,[(2,1),(13,2),(37,1)],2,[(2,2),(3,1),(7,1),(11,1),(1367,1)]),
  (10,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (60,[(2,2),(3,1),(5,1),(37,2)],6,[(2,1),(7,1),(5867,1)],6,[(2,2),(3,1),(5,1),(37,2)]),
  (6,[(2,2),(3,1),(5,1),(137,1)],2,[(2,1),(7,1),(587,1)],2,[(2,2),(3,1),(5,1),(137,1)]),
  (152,[(2,3),(3,1),(19,1),(457,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,1),(19,1),(457,1)]),
  (6,[(2,3),(3,1),(7,3)],11,[(2,1),(5,1),(823,1)],10,[(2,3),(3,1),(7,3)]),
  (1176,[(2,3),(3,1),(7,2),(1373,1)],5,[(2,1),(11,1),(23,1),(3191,1)],19,[(2,3),(3,1),(7,2),(1373,1)]),
  (20,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (150,[(2,1),(3,1),(5,5),(11,1)],3,[(2,3),(7,1),(29,1)],2,[(2,1),(3,1),(5,5)]),
  (3,[(2,5),(3,1),(43,1)],5,[(2,1),(2063,1)],13,[(2,5),(3,1)]),
  (20,[(2,2),(3,4),(5,1),(17,1)],2,[(2,1),(7,2),(281,1)],7,[(2,2),(3,4)]),
  (24,[(2,4),(3,1),(13,1),(53,1)],11,[(2,1),(5,1),(3307,1)],5,[(2,4),(3,1),(13,1)]),
  (108,[(2,2),(3,3),(7,1),(197,1)],2,[(2,1),(5,1),(53,1)],6,[(2,2),(3,3),(7,1)]),
  (4,[(2,4),(3,1),(5,1),(23,1)],13,[(2,1),(31,1),(89,1)],11,[(2,4),(3,1),(5,1)]),
  (720,[(2,4),(3,2),(5,1),(1381,1)],7,[(2,1),(13,1),(167,1)],19,[(2,4),(3,2),(5,1),(1381,1)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(691,1)],11,[(2,3),(7,2),(29,1)],2,[(2,1),(3,1),(5,1),(17,1),(691,1)]),
  (104,[(2,3),(3,1),(13,1),(461,1)],7,[(2,1),(5,1),(19,1),(757,1)],11,[(2,3),(3,1),(13,1),(461,1)]),
  (657,[(2,3),(3,2),(73,1),(173,1)],7,[(2,1),(7,1),(107,1)],7,[(2,3),(3,2),(73,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (3,[(2,1),(3,3),(7,1),(11,1)],2,[(2,2),(1039,1)],3,[(2,1),(3,3),(7,1)]),
  (24,[(2,3),(3,1),(19,1),(73,1)],5,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(19,1)]),
  (300,[(2,4),(3,1),(5,2),(347,1)],7,[(2,1),(17,1),(37,1)],17,[(2,4),(3,1),(5,2)]),
  (190,[(2,1),(3,1),(5,1),(19,1),(463,1)],2,[(2,2),(17,1),(3881,1)],17,[(2,1),(3,1),(5,1),(19,1)]),
  (57,[(2,1),(3,1),(5,1),(19,1),(139,1)],2,[(2,2),(29,1),(683,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (12,[(2,2),(3,1),(13,1),(107,1)],6,[(2,1),(5,1),(1669,1)],2,[(2,2),(3,1),(13,1)]),
  (5,[(2,4),(3,1),(5,1),(29,1)],7,[(2,1),(7,2)],13,[(2,4),(3,1),(5,1)]),
  (156,[(2,2),(3,1),(7,1),(13,1),(199,1)],2,[(2,1),(179,1),(607,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (60,[(2,3),(3,1),(5,1),(17,1),(41,1)],19,[(2,1),(19,1),(31,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (2,[(2,1),(3,2),(5,1),(31,1)],2,[(2,2),(17,1)],6,[(2,1),(3,2),(5,1)]),
  (108,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (126,[(2,1),(3,2),(7,1),(11,1),(127,1)],2,[(2,2),(5,1),(13,1),(677,1)],10,[(2,1),(3,2),(7,1),(11,1)]),
  (16,[(2,5),(3,1),(233,1)],5,[(2,1),(53,1),(211,1)],11,[(2,5),(3,1),(233,1)]),
  (1368,[(2,3),(3,2),(19,1),(1399,1)],17,[(2,1),(5,1),(23,1),(53,1)],5,[(2,3),(3,2),(19,1),(1399,1)]),
  (24,[(2,6),(3,1),(5,2),(7,1)],11,[(2,1),(107,1)],29,[(2,6),(3,1)]),
  (60,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (216,[(2,4),(3,3),(701,1)],7,[(2,1),(5,1),(11,1),(2753,1)],5,[(2,4),(3,3),(701,1)]),
  (126,[(2,1),(3,2),(7,1),(23,1),(61,1)],3,[(2,3),(19,1),(1163,1)],2,[(2,1),(3,2),(7,1),(23,1)]),
  (13,[(2,2),(3,3),(13,2)],2,[(2,1),(5,3)],5,[(2,2),(3,3),(13,2)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (42,[(2,2),(3,1),(7,1),(19,1),(37,1)],10,[(2,1),(5,2),(1181,1)],15,[(2,2),(3,1),(7,1),(19,1)]),
  (14,[(2,1),(3,1),(7,2),(67,1)],3,[(2,4),(1231,1)],7,[(2,1),(3,1),(7,2)]),
  (51,[(2,7),(3,1),(11,1),(17,1)],5,[(2,1),(7,1),(23,1)],7,[(2,7),(3,1)]),
  (630,[(2,1),(3,2),(5,1),(7,1),(1409,1)],2,[(2,2),(313,1)],11,[(2,1),(3,2),(5,1),(7,1),(1409,1)]),
  (3,[(2,1),(3,2),(5,1),(47,1)],2,[(2,2),(7,1),(151,1)],3,[(2,1),(3,2),(5,1)]),
  (228,[(2,2),(3,1),(17,1),(19,1),(83,1)],2,[(2,1),(7,1),(11,1),(2089,1)],2,[(2,2),(3,1),(17,1),(19,1)])
]

private lemma c9 (n : ℕ) (l0 : 1362 ≤ n) (r0 : n < 1412) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1362 ch9 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch9] using r0)

private def ch10 : List Row := [
  (90,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (70,[(2,1),(3,2),(5,1),(7,1),(157,1)],2,[(2,2),(79,1)],12,[(2,1),(3,2),(5,1),(7,1)]),
  (135,[(2,1),(3,3),(5,1),(7,1),(101,1)],3,[(2,3),(107,1)],7,[(2,1),(3,3),(5,1),(7,1)]),
  (108,[(2,2),(3,3),(5,1),(283,1)],2,[(2,1),(109,1),(701,1)],2,[(2,2),(3,3),(5,1)]),
  (22,[(2,4),(3,1),(11,1),(59,1)],7,[(2,1),(5,2),(7,1)],10,[(2,4),(3,1),(11,1)]),
  (234,[(2,1),(3,2),(13,2),(109,1)],3,[(2,3),(7,1),(31,1)],2,[(2,1),(3,2),(13,2)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(709,1)],2,[(2,2),(17,1),(4817,1)],12,[(2,1),(3,1),(7,1),(11,1),(709,1)]),
  (8,[(2,3),(3,1),(11,1),(43,1)],7,[(2,1),(5,2),(227,1)],7,[(2,3),(3,1),(11,1)]),
  (3,[(2,2),(3,1),(5,1),(71,1)],2,[(2,1),(2129,1)],2,[(2,2),(3,1),(5,1),(71,1)]),
  (18,[(2,1),(3,2),(7,2),(29,1)],3,[(2,3),(23,1)],2,[(2,1),(3,2),(7,2)]),
  (11,[(2,1),(3,2),(11,1),(79,1)],3,[(2,3),(5,1),(17,1)],5,[(2,1),(3,2),(11,1)]),
  (684,[(2,2),(3,2),(19,1),(1423,1)],2,[(2,1),(5,1),(131,1)],6,[(2,2),(3,2),(19,1),(1423,1)]),
  (3,[(2,4),(3,1),(89,1)],7,[(2,1),(5,1),(7,1)],5,[(2,4),(3,1),(89,1)]),
  (10,[(2,1),(3,1),(5,3),(19,1)],3,[(2,3),(13,1),(137,1)],3,[(2,1),(3,1),(5,3)]),
  (33,[(2,1),(3,1),(11,1),(23,1),(31,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (726,[(2,1),(3,1),(11,2),(1427,1)],3,[(2,5),(5,3)],2,[(2,1),(3,1),(11,2),(1427,1)]),
  (1,[(2,2),(3,1),(7,1),(17,1)],2,[(2,1),(23,1)],2,[(2,2),(3,1),(7,1)]),
  (810,[(2,1),(3,4),(5,1),(1429,1)],3,[(2,4),(73,1)],2,[(2,1),(3,4),(5,1),(1429,1)]),
  (27,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)]),
  (20,[(2,2),(3,3),(5,1),(53,1)],2,[(2,1),(41,1),(349,1)],13,[(2,2),(3,3),(5,1)]),
  (69,[(2,3),(3,1),(23,1),(179,1)],5,[(2,1),(127,1),(389,1)],17,[(2,3),(3,1),(23,1)]),
  (624,[(2,4),(3,1),(13,1),(1433,1)],7,[(2,1),(5,1),(11,2)],7,[(2,4),(3,1),(13,1),(1433,1)]),
  (28,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (30,[(2,1),(3,1),(5,2),(7,1),(41,1)],3,[(2,3),(5381,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (72,[(2,5),(3,2),(359,1)],7,[(2,1),(5,1),(7,2)],5,[(2,5),(3,2),(359,1)]),
  (56,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (171,[(2,1),(3,2),(19,1),(719,1)],3,[(2,3),(7,1),(4391,1)],2,[(2,1),(3,2),(19,1),(719,1)]),
  (480,[(2,5),(3,1),(5,1),(1439,1)],7,[(2,1),(7,1),(103,1)],7,[(2,5),(3,1),(5,1),(1439,1)]),
  (37,[(2,5),(3,2),(5,1),(37,1)],7,[(2,1),(17,1),(1567,1)],11,[(2,5),(3,2)]),
  (12,[(2,2),(3,1),(11,1),(131,1)],6,[(2,1),(5,1),(7,1),(13,1)],7,[(2,2),(3,1),(11,1)]),
  (39,[(2,1),(3,1),(7,1),(13,1),(103,1)],2,[(2,2),(17,1),(827,1)],3,[(2,1),(3,1),(7,1),(13,1)]),
  (74,[(2,1),(3,1),(13,1),(37,2)],2,[(2,2),(5,1),(19,1)],5,[(2,1),(3,1),(13,1),(37,2)]),
  (30,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (108,[(2,2),(3,3),(5,1),(17,2)],2,[(2,1),(7,1),(71,1)],2,[(2,2),(3,3),(5,1)]),
  (27,[(2,1),(3,4),(241,1)],3,[(2,7),(5,1)],2,[(2,1),(3,4),(241,1)]),
  (936,[(2,3),(3,2),(13,1),(1447,1)],11,[(2,1),(5,1),(17,1),(31,1)],7,[(2,3),(3,2),(13,1),(1447,1)]),
  (54,[(2,4),(3,3),(181,1)],11,[(2,1),(5,1),(7,1),(1117,1)],5,[(2,4),(3,3)]),
  (78,[(2,1),(3,3),(7,1),(13,1),(23,1)],2,[(2,2),(5,1),(5651,1)],3,[(2,1),(3,3),(7,1)]),
  (96,[(2,6),(3,1),(5,2),(29,1)],7,[(2,1),(79,1),(881,1)],21,[(2,6),(3,1),(5,2)]),
  (588,[(2,2),(3,1),(7,2),(1451,1)],2,[(2,1),(127,1),(3359,1)],2,[(2,2),(3,1),(7,2),(1451,1)]),
  (1,[(2,2),(3,1),(11,2)],2,[(2,1),(5,2)],2,[(2,2),(3,1),(11,2)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(1453,1)],3,[(2,3),(53,1),(3187,1)],2,[(2,1),(3,1),(5,1),(31,1),(1453,1)]),
  (408,[(2,4),(3,1),(17,1),(727,1)],7,[(2,1),(5,1),(11,1),(5393,1)],5,[(2,4),(3,1),(17,1)]),
  (10,[(2,1),(3,1),(5,2),(97,1)],2,[(2,2),(3637,1)],3,[(2,1),(3,1),(5,2)]),
  (15,[(2,4),(3,1),(5,1),(7,1),(13,1)],11,[(2,1),(61,1),(179,1)],11,[(2,4),(3,1),(5,1)]),
  (84,[(2,2),(3,1),(7,1),(31,1),(47,1)],2,[(2,1),(11,1),(5563,1)],2,[(2,2),(3,1),(7,1),(31,1)]),
  (29,[(2,1),(3,6),(29,1)],11,[(2,3),(5,1),(7,1)],2,[(2,1),(3,6)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(1459,1)],2,[(2,2),(127,1),(2671,1)],3,[(2,1),(3,1),(5,1),(31,1),(1459,1)]),
  (45,[(2,2),(3,2),(5,2),(73,1)],2,[(2,1),(107,1),(307,1)],6,[(2,2),(3,2),(5,2)]),
  (68,[(2,2),(3,1),(17,1),(487,1)],2,[(2,1),(13,1),(3821,1)],11,[(2,2),(3,1),(17,1),(487,1)])
]

private lemma c10 (n : ℕ) (l0 : 1412 ≤ n) (r0 : n < 1462) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1412 ch10 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch10] using r0)

private def ch11 : List Row := [
  (60,[(2,3),(3,1),(5,1),(17,1),(43,1)],7,[(2,1),(61,1),(719,1)],11,[(2,3),(3,1),(5,1),(17,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(11,1),(19,1)],3,[(2,4),(13,1),(211,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (33,[(2,3),(3,2),(11,1),(61,1)],7,[(2,1),(5,1),(4831,1)],5,[(2,3),(3,2),(11,1)]),
  (132,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (297,[(2,1),(3,3),(11,1),(733,1)],3,[(2,3),(5,2),(7,1)],2,[(2,1),(3,3),(11,1),(733,1)]),
  (64,[(2,6),(3,2),(163,1)],5,[(2,1),(13,1),(23,1)],14,[(2,6),(3,2)]),
  (126,[(2,3),(3,2),(7,1),(367,1)],5,[(2,1),(23,1),(4021,1)],13,[(2,3),(3,2),(7,1)]),
  (102,[(2,1),(3,1),(13,1),(17,1),(113,1)],2,[(2,2),(47,1),(797,1)],3,[(2,1),(3,1),(13,1),(17,1)]),
  (4,[(2,3),(3,1),(5,1),(7,2)],11,[(2,1),(2939,1)],22,[(2,3),(3,1),(5,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(1471,1)],2,[(2,1),(7,1),(31,1),(2237,1)],6,[(2,2),(3,1),(5,1),(11,1),(1471,1)]),
  (180,[(2,8),(3,2),(5,1),(23,1)],7,[(2,1),(137,1),(967,1)],13,[(2,8),(3,2)]),
  (80,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (3,[(2,1),(3,1),(11,1),(67,1)],3,[(2,2),(5,1),(13,1)],3,[(2,1),(3,1),(11,1),(67,1)]),
  (90,[(2,1),(3,2),(5,3),(59,1)],10,[(2,2),(7,1),(11,1),(431,1)],3,[(2,1),(3,2),(5,3)]),
  (7,[(2,2),(3,2),(7,1),(41,1)],2,[(2,1),(5,1),(1033,1)],5,[(2,2),(3,2),(7,1)]),
  (24,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (675,[(2,1),(3,3),(5,2),(739,1)],3,[(2,4),(23,1),(2711,1)],3,[(2,1),(3,3),(5,2)]),
  (8,[(2,3),(3,1),(17,1),(29,1)],7,[(2,1),(5,1),(7,1),(13,2)],5,[(2,3),(3,1),(17,1)]),
  (21,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (528,[(2,4),(3,1),(11,1),(1481,1)],5,[(2,1),(17,1),(109,1)],7,[(2,4),(3,1),(11,1),(1481,1)]),
  (1,[(2,1),(3,1),(13,1),(19,1)],3,[(2,3),(5,1)],2,[(2,1),(3,1),(13,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(1483,1)],13,[(2,1),(139,1),(4481,1)],31,[(2,3),(3,1),(5,1),(7,1),(1483,1)]),
  (18,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (2,[(2,1),(3,3),(5,1),(11,1)],3,[(2,3),(7,1)],10,[(2,1),(3,3),(5,1)]),
  (288,[(2,6),(3,2),(743,1)],5,[(2,1),(7,2),(11,1)],7,[(2,6),(3,2),(743,1)]),
  (690,[(2,1),(3,1),(5,1),(23,1),(1487,1)],2,[(2,2),(179,1),(1433,1)],6,[(2,1),(3,1),(5,1),(23,1),(1487,1)]),
  (1,[(2,4),(3,1),(31,1)],5,[(2,1),(743,1)],14,[(2,4),(3,1)]),
  (1122,[(2,1),(3,1),(11,1),(17,1),(1489,1)],3,[(2,9),(13,1)],2,[(2,1),(3,1),(11,1),(17,1),(1489,1)]),
  (33,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (22,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (60,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (1416,[(2,3),(3,1),(59,1),(1493,1)],5,[(2,1),(13,1),(17,1),(4783,1)],7,[(2,3),(3,1),(59,1),(1493,1)]),
  (3,[(2,1),(3,3),(83,1)],3,[(2,7)],2,[(2,1),(3,3),(83,1)]),
  (6,[(2,1),(3,1),(5,1),(13,1),(23,1)],3,[(2,3),(19,1)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (48,[(2,7),(3,1),(11,1),(17,1)],5,[(2,1),(7,1),(23,1)],7,[(2,7),(3,1)]),
  (170,[(2,1),(3,1),(5,1),(17,1),(499,1)],3,[(2,3),(13,1),(2447,1)],12,[(2,1),(3,1),(5,1),(17,1)]),
  (45,[(2,1),(3,2),(5,1),(7,1),(107,1)],3,[(2,4),(11,1),(383,1)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (870,[(2,1),(3,1),(5,1),(29,1),(1499,1)],3,[(2,6),(7,1),(41,1)],10,[(2,1),(3,1),(5,1),(29,1),(1499,1)]),
  (2,[(2,3),(3,1),(5,3)],17,[(2,1),(1499,1)],14,[(2,3),(3,1),(5,3)]),
  (780,[(2,2),(3,1),(5,1),(13,1),(19,1),(79,1)],2,[(2,1),(7,1),(241,1)],2,[(2,2),(3,1),(5,1),(13,1),(19,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(751,1)],6,[(2,4),(5,1),(4337,1)],2,[(2,1),(3,1),(7,1),(11,1),(751,1)]),
  (154,[(2,1),(3,2),(7,1),(11,1),(167,1)],2,[(2,2),(5,1),(71,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (12,[(2,7),(3,1),(47,1)],5,[(2,1),(7,1),(1289,1)],13,[(2,7),(3,1)]),
  (96,[(2,5),(3,1),(5,1),(7,1),(43,1)],11,[(2,1),(29,1),(47,1)],11,[(2,5),(3,1),(5,1)]),
  (30,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (6,[(2,1),(3,1),(11,1),(137,1)],3,[(2,4),(5,1),(113,1)],3,[(2,1),(3,1),(11,1),(137,1)]),
  (15,[(2,2),(3,1),(5,1),(13,1),(29,1)],2,[(2,1),(43,1),(263,1)],2,[(2,2),(3,1),(5,1),(13,1)]),
  (78,[(2,1),(3,2),(13,1),(503,1)],2,[(2,2),(5,2),(11,1)],3,[(2,1),(3,2),(13,1),(503,1)]),
  (42,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(1511,1)],11,[(2,1),(19,1),(127,1)],11,[(2,3),(3,1),(5,1),(7,1),(1511,1)])
]

private lemma c11 (n : ℕ) (l0 : 1462 ≤ n) (r0 : n < 1512) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1462 ch11 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch11] using r0)

private def ch12 : List Row := [
  (5,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (54,[(2,1),(3,3),(17,1),(89,1)],2,[(2,2),(5,2),(19,1)],3,[(2,1),(3,3),(17,1)]),
  (435,[(2,1),(3,1),(5,1),(29,1),(757,1)],3,[(2,2),(7,1),(43,1)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (22,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (87,[(2,2),(3,1),(29,1),(379,1)],6,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(29,1),(379,1)]),
  (126,[(2,1),(3,2),(7,1),(37,1),(41,1)],2,[(2,2),(5,1),(19,1),(503,1)],3,[(2,1),(3,2),(7,1),(37,1)]),
  (5,[(2,1),(3,1),(5,1),(11,1),(23,1)],2,[(2,2),(7,1),(271,1)],6,[(2,1),(3,1),(5,1),(11,1)]),
  (90,[(2,1),(3,2),(5,1),(7,2),(31,1)],3,[(2,2),(11,1),(13,1)],7,[(2,1),(3,2),(5,1),(7,2)]),
  (9,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (12,[(2,2),(3,3),(13,2)],2,[(2,1),(5,3)],5,[(2,2),(3,3),(13,2)]),
  (150,[(2,2),(3,1),(5,2),(761,1)],2,[(2,1),(7,1),(23,1),(709,1)],6,[(2,2),(3,1),(5,2),(761,1)]),
  (720,[(2,4),(3,2),(5,1),(1523,1)],7,[(2,1),(349,1),(1571,1)],13,[(2,4),(3,2),(5,1),(1523,1)]),
  (12,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (54,[(2,1),(3,3),(5,2),(61,1)],3,[(2,2),(7,1),(17,1)],3,[(2,1),(3,3),(5,2)]),
  (12,[(2,3),(3,1),(7,1),(109,1)],13,[(2,1),(5,1),(1831,1)],10,[(2,3),(3,1),(7,1)]),
  (114,[(2,1),(3,2),(19,1),(509,1)],2,[(2,2),(7,1),(6217,1)],6,[(2,1),(3,2),(19,1),(509,1)]),
  (75,[(2,3),(3,1),(5,2),(191,1)],7,[(2,1),(11,1),(5209,1)],19,[(2,3),(3,1),(5,2)]),
  (318,[(2,1),(3,1),(11,1),(53,1),(139,1)],3,[(2,2),(5,1),(7,1),(23,1)],11,[(2,1),(3,1),(11,1),(53,1)]),
  (7,[(2,1),(3,2),(5,1),(7,1),(17,1)],2,[(2,2),(2677,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (702,[(2,1),(3,3),(13,1),(1531,1)],3,[(2,3),(5,1),(97,1)],12,[(2,1),(3,3),(13,1),(1531,1)]),
  (54,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (4,[(2,2),(3,1),(7,1),(73,1)],2,[(2,1),(5,1),(613,1)],5,[(2,2),(3,1),(7,1)]),
  (282,[(2,2),(3,1),(13,1),(47,1),(59,1)],2,[(2,1),(7,1),(11,1),(53,2)],2,[(2,2),(3,1),(13,1),(47,1)]),
  (30,[(2,1),(3,1),(5,2),(307,1)],3,[(2,5),(1439,1)],3,[(2,1),(3,1),(5,2),(307,1)]),
  (10,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (36,[(2,2),(3,2),(29,1),(53,1)],2,[(2,1),(5,1),(11,1),(503,1)],6,[(2,2),(3,2),(29,1)]),
  (174,[(2,2),(3,1),(29,1),(769,1)],2,[(2,1),(5,1),(7,1),(3823,1)],2,[(2,2),(3,1),(29,1),(769,1)]),
  (40,[(2,3),(3,4),(5,1),(19,1)],7,[(2,1),(7,1),(4397,1)],7,[(2,3),(3,4)]),
  (6,[(2,3),(3,1),(5,1),(7,1),(11,1)],19,[(2,1),(31,1),(149,1)],13,[(2,3),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(23,1),(67,1)],3,[(2,3),(3467,1)],3,[(2,1),(3,2),(23,1)]),
  (20,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (864,[(2,5),(3,3),(1543,1)],7,[(2,1),(5,2),(7,1),(13,1)],5,[(2,5),(3,3),(1543,1)]),
  (18,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (12,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (525,[(2,1),(3,1),(5,2),(7,1),(773,1)],3,[(2,7),(17,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (6,[(2,1),(3,1),(7,1),(13,1),(17,1)],3,[(2,6),(5,1)],2,[(2,1),(3,1),(7,1),(13,1)]),
  (9,[(2,2),(3,4),(43,1)],2,[(2,1),(5,1),(7,1),(199,1)],2,[(2,2),(3,4)]),
  (1548,[(2,2),(3,2),(43,1),(1549,1)],6,[(2,1),(5,2),(7,1),(13,1)],7,[(2,2),(3,2),(43,1),(1549,1)]),
  (3,[(2,1),(3,1),(5,2),(31,1)],3,[(2,3),(7,1),(83,1)],3,[(2,1),(3,1),(5,2)]),
  (18,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (51,[(2,4),(3,1),(17,1),(97,1)],13,[(2,1),(5,2),(1583,1)],10,[(2,4),(3,1),(17,1)]),
  (684,[(2,2),(3,2),(19,1),(1553,1)],2,[(2,1),(5,3),(7,1)],2,[(2,2),(3,2),(19,1),(1553,1)]),
  (20,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (126,[(2,1),(3,2),(5,1),(7,1),(311,1)],3,[(2,3),(19,1),(1289,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (147,[(2,2),(3,1),(7,2),(389,1)],2,[(2,1),(5,1),(89,1)],2,[(2,2),(3,1),(7,2)]),
  (66,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (15,[(2,1),(3,1),(5,1),(19,1),(41,1)],3,[(2,3),(23,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(1559,1)],2,[(2,1),(499,1),(1031,1)],6,[(2,2),(3,1),(5,1),(11,1),(1559,1)]),
  (2,[(2,4),(3,1),(5,1),(13,1)],7,[(2,1),(1559,1)],7,[(2,4),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)])
]

private lemma c12 (n : ℕ) (l0 : 1512 ≤ n) (r0 : n < 1562) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1512 ch12 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch12] using r0)

private def ch13 : List Row := [
  (21,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (170,[(2,1),(3,1),(5,1),(17,1),(521,1)],2,[(2,2),(181,1)],3,[(2,1),(3,1),(5,1),(17,1),(521,1)]),
  (45,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (13,[(2,1),(3,3),(13,1),(29,1)],2,[(2,2),(7,1),(727,1)],11,[(2,1),(3,3),(13,1)]),
  (936,[(2,3),(3,2),(13,1),(1567,1)],7,[(2,1),(5,1),(7,1),(23,1)],7,[(2,3),(3,2),(13,1),(1567,1)]),
  (39,[(2,5),(3,1),(7,2),(13,1)],31,[(2,1),(5,2),(1223,1)],10,[(2,5),(3,1),(7,2)]),
  (100,[(2,2),(3,1),(5,2),(523,1)],2,[(2,1),(7,2),(1601,1)],6,[(2,2),(3,1),(5,2),(523,1)]),
  (6,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (612,[(2,2),(3,2),(17,1),(1571,1)],2,[(2,1),(5,2),(7,1),(41,1)],2,[(2,2),(3,2),(17,1),(1571,1)]),
  (6,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (6,[(2,1),(3,1),(11,2),(13,1)],2,[(2,2),(7,1),(337,1)],22,[(2,1),(3,1),(11,2)]),
  (297,[(2,1),(3,3),(11,1),(787,1)],2,[(2,2),(19,1),(6151,1)],6,[(2,1),(3,3),(11,1),(787,1)]),
  (4,[(2,2),(3,2),(5,2),(7,1)],2,[(2,1),(47,1)],10,[(2,2),(3,2),(5,2)]),
  (12,[(2,5),(3,1),(197,1)],14,[(2,1),(5,1),(31,1)],7,[(2,5),(3,1),(197,1)]),
  (180,[(2,2),(3,2),(5,1),(19,1),(83,1)],2,[(2,1),(71,1),(1999,1)],6,[(2,2),(3,2),(5,1),(19,1)]),
  (66,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (1512,[(2,3),(3,3),(7,1),(1579,1)],5,[(2,1),(17,1),(23,1),(43,1)],17,[(2,3),(3,3),(7,1),(1579,1)]),
  (21,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (32,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (51,[(2,1),(3,1),(7,1),(17,1),(113,1)],3,[(2,3),(5,1),(2017,1)],3,[(2,1),(3,1),(7,1),(17,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(1583,1)],2,[(2,1),(7,3),(1523,1)],10,[(2,2),(3,1),(5,1),(11,1),(1583,1)]),
  (2,[(2,5),(3,2),(11,1)],5,[(2,1),(1583,1)],7,[(2,5),(3,2)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (18,[(2,2),(3,2),(13,1),(61,1)],2,[(2,1),(7,1),(2039,1)],2,[(2,2),(3,2),(13,1)]),
  (210,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (75,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (528,[(2,4),(3,1),(7,1),(11,1),(227,1)],17,[(2,1),(5,1),(53,1),(1583,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (4,[(2,3),(3,1),(5,1),(53,1)],13,[(2,1),(11,1),(17,2)],19,[(2,3),(3,1),(5,1)]),
  (810,[(2,1),(3,4),(5,1),(37,1),(43,1)],2,[(2,2),(107,1),(3011,1)],6,[(2,1),(3,4),(5,1),(37,1)]),
  (69,[(2,3),(3,1),(23,1),(199,1)],5,[(2,1),(11,1),(4993,1)],7,[(2,3),(3,1),(23,1)]),
  (36,[(2,2),(3,5),(59,1)],2,[(2,1),(53,1),(541,1)],2,[(2,2),(3,5)]),
  (195,[(2,1),(3,1),(5,1),(13,1),(797,1)],2,[(2,2),(7,1),(17,1),(653,1)],3,[(2,1),(3,1),(5,1),(13,1),(797,1)]),
  (12,[(2,2),(3,1),(5,1),(11,1),(29,1)],2,[(2,1),(7,1),(1367,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (3,[(2,2),(3,2),(7,1),(19,1)],2,[(2,1),(2393,1)],2,[(2,2),(3,2),(7,1)]),
  (690,[(2,1),(3,1),(5,1),(23,1),(1597,1)],3,[(2,3),(181,1)],2,[(2,1),(3,1),(5,1),(23,1),(1597,1)]),
  (36,[(2,3),(3,2),(17,1),(47,1)],5,[(2,1),(7,2),(587,1)],7,[(2,3),(3,2),(17,1)]),
  (28,[(2,2),(3,1),(7,1),(13,1),(41,1)],6,[(2,1),(5,1),(11,2)],5,[(2,2),(3,1),(7,1),(13,1)]),
  (3,[(2,6),(3,1),(5,2)],7,[(2,1),(2399,1)],7,[(2,6),(3,1)]),
  (1302,[(2,1),(3,1),(7,1),(31,1),(1601,1)],2,[(2,2),(5,3),(11,1)],6,[(2,1),(3,1),(7,1),(31,1),(1601,1)]),
  (5,[(2,1),(3,2),(5,1),(89,1)],3,[(2,3),(7,1),(11,1)],14,[(2,1),(3,2),(5,1)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(229,1)],2,[(2,1),(19,1),(2531,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (147,[(2,2),(3,1),(7,2),(401,1)],2,[(2,1),(31,1),(3803,1)],2,[(2,2),(3,1),(7,2)]),
  (6,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (45,[(2,1),(3,2),(5,1),(11,1),(73,1)],3,[(2,2),(7,1),(29,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (624,[(2,4),(3,1),(13,1),(1607,1)],5,[(2,1),(501383,1)],7,[(2,4),(3,1),(13,1),(1607,1)]),
  (41,[(2,3),(3,1),(41,1),(67,1)],5,[(2,1),(7,1),(17,1),(277,1)],7,[(2,3),(3,1),(41,1)]),
  (648,[(2,3),(3,4),(1609,1)],7,[(2,1),(5,1),(41,1),(2543,1)],5,[(2,3),(3,4),(1609,1)]),
  (21,[(2,1),(3,1),(5,1),(7,2),(23,1)],3,[(2,4),(2113,1)],15,[(2,1),(3,1),(5,1),(7,2)]),
  (88,[(2,3),(3,2),(11,1),(179,1)],5,[(2,1),(73,1),(971,1)],14,[(2,3),(3,2),(11,1)])
]

private lemma c13 (n : ℕ) (l0 : 1562 ≤ n) (r0 : n < 1612) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1562 ch13 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch13] using r0)

private def ch14 : List Row := [
  (15,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (990,[(2,1),(3,2),(5,1),(11,1),(1613,1)],2,[(2,2),(7,1),(13,1),(41,1)],3,[(2,1),(3,2),(5,1),(11,1),(1613,1)]),
  (22,[(2,2),(3,1),(11,1),(269,1)],2,[(2,1),(41,1),(433,1)],2,[(2,2),(3,1),(11,1),(269,1)]),
  (156,[(2,2),(3,1),(5,1),(13,1),(17,1),(19,1)],2,[(2,1),(103,1),(1223,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (138,[(2,5),(3,1),(23,1),(101,1)],5,[(2,1),(7,1),(17,1),(937,1)],7,[(2,5),(3,1),(23,1)]),
  (14,[(2,1),(3,1),(7,3),(11,1)],2,[(2,2),(5659,1)],6,[(2,1),(3,1),(7,3)]),
  (399,[(2,1),(3,1),(7,1),(19,1),(809,1)],2,[(2,2),(5,1),(13,2)],3,[(2,1),(3,1),(7,1),(19,1),(809,1)]),
  (1470,[(2,1),(3,1),(5,1),(7,2),(1619,1)],3,[(2,3),(521,1)],7,[(2,1),(3,1),(5,1),(7,2),(1619,1)]),
  (1,[(2,2),(3,4),(5,1)],2,[(2,1),(809,1)],2,[(2,2),(3,4)]),
  (540,[(2,2),(3,3),(5,1),(1621,1)],2,[(2,1),(541,1)],2,[(2,2),(3,3),(5,1),(1621,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(811,1)],3,[(2,3),(5,1),(17,1)],2,[(2,1),(3,1),(7,1),(11,1),(811,1)]),
  (60,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (33,[(2,3),(3,1),(7,1),(11,1),(29,1)],13,[(2,1),(5,1),(23,1),(233,1)],5,[(2,3),(3,1),(7,1),(11,1)]),
  (60,[(2,2),(3,1),(5,4),(13,1)],2,[(2,1),(29,1),(41,2)],7,[(2,2),(3,1),(5,4)]),
  (30,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (966,[(2,1),(3,1),(7,1),(23,1),(1627,1)],6,[(2,5),(5,1),(11,1)],2,[(2,1),(3,1),(7,1),(23,1),(1627,1)]),
  (6,[(2,3),(3,1),(11,1),(37,1)],5,[(2,1),(19,1),(257,1)],13,[(2,3),(3,1),(11,1)]),
  (22,[(2,1),(3,2),(11,1),(181,1)],2,[(2,2),(17,2)],6,[(2,1),(3,2),(11,1)]),
  (114,[(2,2),(3,1),(5,1),(19,1),(163,1)],2,[(2,1),(53,1),(1753,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (16,[(2,9),(3,1),(17,1)],7,[(2,1),(5,1),(7,1),(373,1)],5,[(2,9)]),
  (30,[(2,1),(3,1),(5,1),(23,1),(71,1)],2,[(2,2),(37,1),(331,1)],6,[(2,1),(3,1),(5,1),(23,1)]),
  (102,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (24,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (57,[(2,2),(3,1),(19,1),(409,1)],2,[(2,1),(5,3),(373,1)],2,[(2,2),(3,1),(19,1),(409,1)]),
  (1290,[(2,1),(3,1),(5,1),(43,1),(1637,1)],3,[(2,4),(59,1),(2237,1)],14,[(2,1),(3,1),(5,1),(43,1),(1637,1)]),
  (4,[(2,3),(3,2),(7,1),(13,1)],17,[(2,1),(5,2),(131,1)],10,[(2,3),(3,2),(7,1)]),
  (30,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (27,[(2,3),(3,3),(5,1),(41,1)],7,[(2,1),(13,2)],7,[(2,3),(3,3)]),
  (88,[(2,3),(3,1),(11,1),(547,1)],5,[(2,1),(103,1),(701,1)],13,[(2,3),(3,1),(11,1),(547,1)]),
  (174,[(2,2),(3,1),(29,1),(821,1)],2,[(2,1),(23,1),(6211,1)],2,[(2,2),(3,1),(29,1),(821,1)]),
  (204,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (5,[(2,2),(3,1),(5,1),(137,1)],2,[(2,1),(7,1),(587,1)],2,[(2,2),(3,1),(5,1),(137,1)]),
  (36,[(2,2),(3,2),(5,1),(7,1),(47,1)],2,[(2,1),(29,1),(1021,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (192,[(2,7),(3,1),(823,1)],14,[(2,1),(5,1),(11,1),(13,2)],5,[(2,7),(3,1),(823,1)]),
  (14,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (45,[(2,4),(3,2),(5,1),(103,1)],13,[(2,1),(7,1),(5297,1)],7,[(2,4),(3,2),(5,1)]),
  (42,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (2,[(2,2),(3,1),(5,2),(11,1)],2,[(2,1),(17,1),(97,1)],6,[(2,2),(3,1),(5,2)]),
  (30,[(2,1),(3,1),(5,1),(13,1),(127,1)],3,[(2,3),(41,1)],10,[(2,1),(3,1),(5,1),(13,1)]),
  (36,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (56,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (285,[(2,1),(3,1),(5,1),(19,1),(827,1)],2,[(2,2),(191,1)],12,[(2,1),(3,1),(5,1),(19,1),(827,1)]),
  (318,[(2,1),(3,1),(5,1),(53,1),(331,1)],6,[(2,4),(7,1),(37,1)],3,[(2,1),(3,1),(5,1),(53,1)]),
  (3,[(2,3),(3,3),(23,1)],5,[(2,1),(13,1),(191,1)],11,[(2,3),(3,3)]),
  (870,[(2,1),(3,1),(5,1),(29,1),(1657,1)],2,[(2,2),(103,1),(3499,1)],6,[(2,1),(3,1),(5,1),(29,1),(1657,1)]),
  (234,[(2,2),(3,2),(13,1),(829,1)],6,[(2,1),(5,1),(11,1),(3527,1)],15,[(2,2),(3,2),(13,1),(829,1)]),
  (20,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (171,[(2,2),(3,2),(5,1),(19,1),(83,1)],2,[(2,1),(71,1),(1999,1)],6,[(2,2),(3,2),(5,1),(19,1)]),
  (42,[(2,1),(3,1),(7,1),(11,1),(151,1)],3,[(2,7),(5,1)],2,[(2,1),(3,1),(7,1),(11,1)])
]

private lemma c14 (n : ℕ) (l0 : 1612 ≤ n) (r0 : n < 1662) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1612 ch14 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch14] using r0)

private def ch15 : List Row := [
  (35,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (630,[(2,1),(3,2),(5,1),(7,1),(1663,1)],3,[(2,3),(173,1)],3,[(2,1),(3,2),(5,1),(7,1),(1663,1)]),
  (30,[(2,8),(3,1),(5,1),(13,1)],7,[(2,1),(11,1),(2269,1)],19,[(2,8)]),
  (2,[(2,1),(3,2),(5,1),(37,1)],3,[(2,8)],3,[(2,1),(3,2),(5,1)]),
  (12,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (1020,[(2,2),(3,1),(5,1),(17,1),(1667,1)],2,[(2,1),(83,1),(10243,1)],2,[(2,2),(3,1),(5,1),(17,1),(1667,1)]),
  (6,[(2,3),(3,2),(139,1)],5,[(2,1),(5003,1)],11,[(2,3),(3,2),(139,1)]),
  (630,[(2,1),(3,2),(5,1),(7,1),(1669,1)],2,[(2,2),(11,1),(23,1),(1039,1)],3,[(2,1),(3,2),(5,1),(7,1),(1669,1)]),
  (57,[(2,1),(3,1),(5,1),(19,1),(167,1)],2,[(2,2),(53,1),(449,1)],13,[(2,1),(3,1),(5,1),(19,1)]),
  (370,[(2,1),(3,1),(5,1),(37,1),(557,1)],2,[(2,2),(7,1),(71,1)],6,[(2,1),(3,1),(5,1),(37,1)]),
  (81,[(2,3),(3,4),(11,1),(19,1)],7,[(2,1),(5,1),(29,1),(467,1)],5,[(2,3),(3,4)]),
  (24,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (3,[(2,1),(3,4),(31,1)],3,[(2,2),(5,1),(251,1)],3,[(2,1),(3,4)]),
  (78,[(2,1),(3,1),(5,2),(13,1),(67,1)],3,[(2,3),(7,1),(2333,1)],3,[(2,1),(3,1),(5,2),(13,1)]),
  (48,[(2,6),(3,1),(419,1)],5,[(2,1),(19,1),(29,1)],7,[(2,6),(3,1),(419,1)]),
  (84,[(2,2),(3,2),(7,1),(13,1),(43,1)],5,[(2,1),(11,1),(19,1)],10,[(2,2),(3,2),(7,1),(13,1)]),
  (195,[(2,1),(3,1),(5,1),(13,1),(839,1)],3,[(2,3),(7,1),(5843,1)],3,[(2,1),(3,1),(5,1),(13,1),(839,1)]),
  (12,[(2,2),(3,1),(23,1),(73,1)],6,[(2,1),(7,1),(1439,1)],2,[(2,2),(3,1),(23,1)]),
  (2,[(2,5),(3,1),(5,1),(7,1)],11,[(2,1),(23,1),(73,1)],11,[(2,5),(3,1)]),
  (168,[(2,3),(3,1),(7,1),(41,2)],5,[(2,1),(337,1)],19,[(2,3),(3,1),(7,1),(41,2)]),
  (6,[(2,2),(3,1),(29,2)],2,[(2,1),(5,1),(1009,1)],2,[(2,2),(3,1),(29,2)]),
  (10,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (48,[(2,6),(3,1),(421,1)],7,[(2,1),(5,1),(59,1)],5,[(2,6),(3,1),(421,1)]),
  (36,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (35,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (54,[(2,1),(3,3),(7,1),(241,1)],3,[(2,3),(59,1)],2,[(2,1),(3,3),(7,1)]),
  (21,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (72,[(2,3),(3,3),(563,1)],5,[(2,1),(41,1),(1483,1)],7,[(2,3),(3,3),(563,1)]),
  (6,[(2,2),(3,1),(5,1),(13,2)],2,[(2,1),(37,1),(137,1)],2,[(2,2),(3,1),(5,1),(13,2)]),
  (522,[(2,1),(3,2),(19,1),(29,1),(89,1)],2,[(2,2),(5,2),(7,1),(13,1)],3,[(2,1),(3,2),(19,1),(29,1)]),
  (14,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (816,[(2,4),(3,1),(17,1),(1693,1)],5,[(2,1),(317,1),(2179,1)],11,[(2,4),(3,1),(17,1),(1693,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(11,2)],3,[(2,6),(397,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (4,[(2,2),(3,1),(5,1),(113,1)],2,[(2,1),(3389,1)],2,[(2,2),(3,1),(5,1),(113,1)]),
  (90,[(2,6),(3,2),(5,1),(53,1)],7,[(2,1),(167,1),(457,1)],13,[(2,6),(3,2)]),
  (714,[(2,1),(3,1),(7,1),(17,1),(1697,1)],3,[(2,3),(311,1)],2,[(2,1),(3,1),(7,1),(17,1),(1697,1)]),
  (66,[(2,2),(3,2),(11,1),(283,1)],2,[(2,1),(137,1),(409,1)],6,[(2,2),(3,2),(11,1)]),
  (720,[(2,4),(3,2),(5,1),(1699,1)],7,[(2,1),(7,1),(23,1),(29,1)],7,[(2,4),(3,2),(5,1),(1699,1)]),
  (3,[(2,2),(3,1),(5,2),(17,1)],2,[(2,1),(2549,1)],6,[(2,2),(3,1),(5,2)]),
  (60,[(2,2),(3,6),(5,1),(7,1)],2,[(2,1),(11,1),(4639,1)],2,[(2,2),(3,6)]),
  (24,[(2,4),(3,1),(23,1),(37,1)],5,[(2,1),(13,1),(1571,1)],11,[(2,4),(3,1),(23,1)]),
  (120,[(2,3),(3,1),(5,1),(13,1),(131,1)],7,[(2,1),(7,1),(11,1),(1327,1)],14,[(2,3),(3,1),(5,1),(13,1)]),
  (28,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (144,[(2,4),(3,2),(5,1),(11,1),(31,1)],14,[(2,1),(7,1),(13,1),(19,1)],14,[(2,4),(3,2),(5,1)]),
  (288,[(2,6),(3,2),(853,1)],5,[(2,1),(11,1),(23,1),(971,1)],13,[(2,6),(3,2),(853,1)]),
  (156,[(2,2),(3,2),(13,1),(569,1)],6,[(2,1),(5,1),(31,1),(859,1)],2,[(2,2),(3,2),(13,1),(569,1)]),
  (30,[(2,3),(3,1),(5,1),(7,1),(61,1)],23,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(5,1),(7,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(1709,1)],11,[(2,1),(29,1),(53,1)],22,[(2,3),(3,1),(5,1),(7,1),(1709,1)]),
  (7,[(2,1),(3,2),(5,1),(7,1),(19,1)],3,[(2,6),(11,1)],10,[(2,1),(3,2),(5,1),(7,1)]),
  (192,[(2,6),(3,1),(29,1),(59,1)],17,[(2,1),(5,1),(7,1),(13,1)],5,[(2,6),(3,1),(29,1)])
]

private lemma c15 (n : ℕ) (l0 : 1662 ≤ n) (r0 : n < 1712) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1662 ch15 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch15] using r0)

private def ch16 : List Row := [
  (6,[(2,5),(3,1),(107,1)],7,[(2,1),(5,1),(13,1)],10,[(2,5),(3,1),(107,1)]),
  (156,[(2,2),(3,2),(13,1),(571,1)],2,[(2,1),(53,1),(2521,1)],6,[(2,2),(3,2),(13,1),(571,1)]),
  (243,[(2,1),(3,5),(857,1)],2,[(2,2),(5,3),(7,2)],3,[(2,1),(3,5),(857,1)]),
  (102,[(2,1),(3,1),(5,1),(7,3),(17,1)],3,[(2,4),(13,1),(29,2)],2,[(2,1),(3,1),(5,1),(7,3)]),
  (25,[(2,2),(3,1),(5,2),(11,1),(13,1)],2,[(2,1),(89,1),(241,1)],6,[(2,2),(3,1),(5,2)]),
  (414,[(2,1),(3,2),(17,1),(23,1),(101,1)],2,[(2,2),(7,1),(53,1)],3,[(2,1),(3,2),(17,1),(23,1)]),
  (210,[(2,2),(3,1),(5,1),(7,1),(859,1)],2,[(2,1),(11,1),(23,2)],6,[(2,2),(3,1),(5,1),(7,1),(859,1)]),
  (10,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (12,[(2,5),(3,1),(5,1),(43,1)],11,[(2,1),(17,1),(607,1)],7,[(2,5),(3,1),(5,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(1721,1)],2,[(2,1),(19,1),(71,1)],2,[(2,2),(3,1),(5,1),(11,1),(1721,1)]),
  (1,[(2,1),(3,1),(7,1),(41,1)],3,[(2,3),(5,1),(43,1)],3,[(2,1),(3,1),(7,1)]),
  (1110,[(2,1),(3,1),(5,1),(37,1),(1723,1)],3,[(2,4),(119533,1)],11,[(2,1),(3,1),(5,1),(37,1),(1723,1)]),
  (222,[(2,3),(3,1),(37,1),(431,1)],5,[(2,1),(31,1),(6173,1)],11,[(2,3),(3,1),(37,1)]),
  (20,[(2,2),(3,1),(5,3),(23,1)],2,[(2,1),(47,1),(367,1)],7,[(2,2),(3,1),(5,3)]),
  (207,[(2,1),(3,2),(23,1),(863,1)],6,[(2,5),(5,1),(7,1)],2,[(2,1),(3,2),(23,1),(863,1)]),
  (174,[(2,1),(3,1),(11,1),(29,1),(157,1)],3,[(2,4),(7,1),(2683,1)],3,[(2,1),(3,1),(11,1),(29,1)]),
  (19,[(2,6),(3,3),(19,1)],13,[(2,1),(5,1),(7,2)],5,[(2,6),(3,3)]),
  (12,[(2,2),(3,1),(7,1),(13,1),(19,1)],5,[(2,1),(11,1),(23,1)],2,[(2,2),(3,1),(7,1),(13,1)]),
  (102,[(2,2),(3,1),(5,1),(17,1),(173,1)],2,[(2,1),(83,1),(1063,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (120,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (375,[(2,2),(3,1),(5,3),(433,1)],2,[(2,1),(37,1),(67,1)],6,[(2,2),(3,1),(5,3)]),
  (984,[(2,3),(3,1),(41,1),(1733,1)],7,[(2,1),(5,1),(7,1),(17,1),(1433,1)],5,[(2,3),(3,1),(41,1),(1733,1)]),
  (2,[(2,2),(3,1),(17,2)],2,[(2,1),(1733,1)],2,[(2,2),(3,1),(17,2)]),
  (138,[(2,1),(3,1),(5,1),(23,1),(347,1)],2,[(2,2),(7,1),(17,1),(503,1)],6,[(2,1),(3,1),(5,1),(23,1)]),
  (18,[(2,4),(3,2),(7,1),(31,1)],5,[(2,1),(17,1),(919,1)],23,[(2,4),(3,2),(7,1)]),
  (16,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (6,[(2,2),(3,1),(11,1),(79,1)],2,[(2,1),(13,1),(401,1)],7,[(2,2),(3,1),(11,1)]),
  (42,[(2,1),(3,1),(7,1),(37,1),(47,1)],2,[(2,2),(19,1),(31,2)],3,[(2,1),(3,1),(7,1),(37,1)]),
  (4,[(2,4),(3,1),(5,1),(29,1)],7,[(2,1),(7,2)],13,[(2,4),(3,1),(5,1)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(1741,1)],7,[(2,1),(7,1),(419,1)],7,[(2,3),(3,1),(5,1),(13,1),(1741,1)]),
  (75,[(2,1),(3,1),(5,2),(13,1),(67,1)],3,[(2,3),(7,1),(2333,1)],3,[(2,1),(3,1),(5,2),(13,1)]),
  (6,[(2,1),(3,2),(7,1),(83,1)],3,[(2,3),(1307,1)],2,[(2,1),(3,2),(7,1)]),
  (3,[(2,4),(3,1),(109,1)],7,[(2,1),(5,1),(523,1)],10,[(2,4),(3,1),(109,1)]),
  (90,[(2,1),(3,2),(5,2),(349,1)],3,[(2,3),(67,1)],2,[(2,1),(3,2),(5,2)]),
  (13,[(2,1),(3,2),(13,1),(97,1)],3,[(2,3),(2837,1)],12,[(2,1),(3,2),(13,1)]),
  (1014,[(2,1),(3,1),(13,2),(1747,1)],3,[(2,6),(89,1)],7,[(2,1),(3,1),(13,2),(1747,1)]),
  (9,[(2,2),(3,2),(19,1),(23,1)],2,[(2,1),(5,1),(11,2)],6,[(2,2),(3,2),(19,1)]),
  (10,[(2,1),(3,1),(5,1),(11,1),(53,1)],3,[(2,4),(1093,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (6,[(2,2),(3,1),(5,3),(7,1)],2,[(2,1),(29,1),(181,1)],2,[(2,2),(3,1),(5,3)]),
  (12,[(2,2),(3,1),(17,1),(103,1)],2,[(2,1),(5,1),(11,1),(191,1)],2,[(2,2),(3,1),(17,1)]),
  (19,[(2,3),(3,1),(19,1),(73,1)],5,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(19,1)]),
  (780,[(2,2),(3,1),(5,1),(13,1),(1753,1)],2,[(2,1),(7,1),(101,1)],2,[(2,2),(3,1),(5,1),(13,1),(1753,1)]),
  (228,[(2,3),(3,1),(19,1),(877,1)],13,[(2,1),(5,1),(7,1),(29,1)],5,[(2,3),(3,1),(19,1),(877,1)]),
  (6,[(2,1),(3,4),(5,1),(13,1)],3,[(2,5),(7,1)],3,[(2,1),(3,4)]),
  (60,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (174,[(2,1),(3,1),(7,1),(29,1),(251,1)],2,[(2,2),(23,1),(3323,1)],6,[(2,1),(3,1),(7,1),(29,1)]),
  (51,[(2,1),(3,2),(17,1),(293,1)],3,[(2,3),(7,1),(1601,1)],10,[(2,1),(3,2),(17,1)]),
  (630,[(2,1),(3,2),(5,1),(7,1),(1759,1)],3,[(2,3),(71,1),(1951,1)],3,[(2,1),(3,2),(5,1),(7,1),(1759,1)]),
  (3,[(2,5),(3,1),(5,1),(11,1)],7,[(2,1),(7,1),(13,1)],7,[(2,5),(3,1)]),
  (162,[(2,1),(3,5),(587,1)],3,[(2,5),(5,1),(1783,1)],2,[(2,1),(3,5),(587,1)])
]

private lemma c16 (n : ℕ) (l0 : 1712 ≤ n) (r0 : n < 1762) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1712 ch16 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch16] using r0)

private def ch17 : List Row := [
  (195,[(2,1),(3,1),(5,1),(13,1),(881,1)],3,[(2,2),(7,2),(1753,1)],3,[(2,1),(3,1),(5,1),(13,1),(881,1)]),
  (360,[(2,3),(3,2),(5,1),(41,1),(43,1)],11,[(2,1),(11,1),(17,1),(1697,1)],7,[(2,3),(3,2),(5,1),(41,1)]),
  (2,[(2,3),(3,2),(7,2)],5,[(2,1),(41,1)],17,[(2,3),(3,2)]),
  (72,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (252,[(2,3),(3,2),(7,1),(883,1)],13,[(2,1),(5,1),(191,1)],5,[(2,3),(3,2),(7,1),(883,1)]),
  (24,[(2,3),(3,2),(19,1),(31,1)],5,[(2,1),(7,1),(13,1),(233,1)],14,[(2,3),(3,2),(19,1)]),
  (36,[(2,5),(3,2),(13,1),(17,1)],5,[(2,1),(11,2),(263,1)],7,[(2,5),(3,2)]),
  (828,[(2,2),(3,2),(23,1),(29,1),(61,1)],2,[(2,1),(5,1),(71,1),(2063,1)],2,[(2,2),(3,2),(23,1),(29,1)]),
  (2,[(2,2),(3,1),(5,1),(59,1)],2,[(2,1),(29,1),(61,1)],6,[(2,2),(3,1),(5,1)]),
  (42,[(2,1),(3,1),(7,2),(11,1),(23,1)],2,[(2,2),(5,1),(3719,1)],5,[(2,1),(3,1),(7,2)]),
  (51,[(2,2),(3,1),(17,1),(443,1)],2,[(2,1),(5,1),(7,1),(1291,1)],5,[(2,2),(3,1),(17,1),(443,1)]),
  (40,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (273,[(2,1),(3,1),(7,1),(13,1),(887,1)],2,[(2,2),(5,2),(29,1)],3,[(2,1),(3,1),(7,1),(13,1),(887,1)]),
  (48,[(2,4),(3,1),(5,2),(71,1)],7,[(2,1),(41,1),(1039,1)],11,[(2,4),(3,1),(5,2)]),
  (23,[(2,4),(3,1),(23,1),(37,1)],5,[(2,1),(13,1),(1571,1)],11,[(2,4),(3,1),(23,1)]),
  (810,[(2,1),(3,4),(5,1),(1777,1)],3,[(2,3),(7,1),(25703,1)],10,[(2,1),(3,4),(5,1),(1777,1)]),
  (21,[(2,1),(3,1),(7,2),(127,1)],3,[(2,3),(13,1),(359,1)],3,[(2,1),(3,1),(7,2)]),
  (102,[(2,1),(3,2),(17,1),(593,1)],3,[(2,4),(11,1),(1031,1)],11,[(2,1),(3,2),(17,1),(593,1)]),
  (15,[(2,2),(3,1),(5,2),(89,1)],2,[(2,1),(7,1),(1907,1)],22,[(2,2),(3,1),(5,2)]),
  (18,[(2,1),(3,2),(13,1),(137,1)],3,[(2,3),(4007,1)],2,[(2,1),(3,2),(13,1)]),
  (4,[(2,3),(3,4),(11,1)],5,[(2,1),(7,1),(509,1)],7,[(2,3),(3,4)]),
  (1140,[(2,2),(3,1),(5,1),(19,1),(1783,1)],2,[(2,1),(7,3),(2963,1)],2,[(2,2),(3,1),(5,1),(19,1),(1783,1)]),
  (312,[(2,6),(3,1),(13,1),(223,1)],5,[(2,1),(53,1),(59,1)],17,[(2,6),(3,1),(13,1)]),
  (6,[(2,1),(3,2),(5,1),(7,1),(17,1)],2,[(2,2),(2677,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (42,[(2,2),(3,1),(7,1),(19,1),(47,1)],6,[(2,1),(5,1),(13,1),(577,1)],2,[(2,2),(3,1),(7,1),(19,1)]),
  (1104,[(2,4),(3,1),(23,1),(1787,1)],5,[(2,1),(19,1),(193,1)],11,[(2,4),(3,1),(23,1),(1787,1)]),
  (14,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (858,[(2,1),(3,1),(11,1),(13,1),(1789,1)],3,[(2,4),(5,1),(7,1),(2741,1)],2,[(2,1),(3,1),(11,1),(13,1),(1789,1)]),
  (99,[(2,1),(3,2),(5,1),(11,1),(179,1)],6,[(2,3),(17,1),(1303,1)],10,[(2,1),(3,2),(5,1),(11,1)]),
  (10,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (15,[(2,8),(3,1),(5,1),(7,1)],13,[(2,1),(89,1)],11,[(2,8)]),
  (54,[(2,1),(3,3),(11,1),(163,1)],2,[(2,2),(5,1),(47,1)],5,[(2,1),(3,3),(11,1)]),
  (5,[(2,1),(3,1),(5,1),(13,1),(23,1)],3,[(2,3),(19,1)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(359,1)],2,[(2,2),(47,1),(401,1)],3,[(2,1),(3,1),(5,1),(7,1),(359,1)]),
  (63,[(2,2),(3,2),(7,1),(449,1)],2,[(2,1),(11,1),(37,1)],10,[(2,2),(3,2),(7,1),(449,1)]),
  (90,[(2,1),(3,3),(5,1),(599,1)],3,[(2,6),(7,1)],2,[(2,1),(3,3),(5,1),(599,1)]),
  (39,[(2,1),(3,1),(13,1),(29,1),(31,1)],6,[(2,3),(5,1),(1753,1)],2,[(2,1),(3,1),(13,1),(29,1)]),
  (48,[(2,4),(3,1),(7,1),(257,1)],13,[(2,1),(5,2),(11,1)],10,[(2,4),(3,1),(7,1)]),
  (5,[(2,3),(3,2),(5,3)],7,[(2,1),(11,1),(409,1)],7,[(2,3),(3,2),(5,3)]),
  (750,[(2,1),(3,1),(5,3),(1801,1)],2,[(2,2),(7,1),(19,1),(2539,1)],3,[(2,1),(3,1),(5,3),(1801,1)]),
  (186,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (360,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (12,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (24,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (3,[(2,1),(3,2),(7,1),(43,1)],3,[(2,3),(677,1)],3,[(2,1),(3,2),(7,1)]),
  (144,[(2,4),(3,2),(13,1),(139,1)],5,[(2,1),(281,1)],14,[(2,4),(3,2),(13,1)]),
  (75,[(2,4),(3,1),(5,2),(113,1)],7,[(2,1),(151,1),(449,1)],13,[(2,4),(3,1),(5,2)]),
  (18,[(2,1),(3,5),(67,1)],6,[(2,4),(5,1),(11,1)],2,[(2,1),(3,5)]),
  (27,[(2,1),(3,3),(5,1),(181,1)],2,[(2,2),(19,1),(643,1)],3,[(2,1),(3,3),(5,1)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(1811,1)],2,[(2,2),(7,2),(13,1)],3,[(2,1),(3,1),(5,1),(31,1),(1811,1)])
]

private lemma c17 (n : ℕ) (l0 : 1762 ≤ n) (r0 : n < 1812) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1762 ch17 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch17] using r0)

private def ch18 : List Row := [
  (35,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (90,[(2,1),(3,2),(5,1),(7,2),(37,1)],3,[(2,5),(5099,1)],2,[(2,1),(3,2),(5,1),(7,2)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(907,1)],3,[(2,3),(67,1),(863,1)],2,[(2,1),(3,1),(5,1),(17,1),(907,1)]),
  (6,[(2,1),(3,2),(5,1),(11,2)],3,[(2,3),(1361,1)],2,[(2,1),(3,2),(5,1),(11,2)]),
  (27,[(2,3),(3,3),(227,1)],13,[(2,1),(5,1),(4903,1)],10,[(2,3),(3,3),(227,1)]),
  (66,[(2,1),(3,1),(11,1),(23,1),(79,1)],3,[(2,4),(5,1),(1499,1)],3,[(2,1),(3,1),(11,1),(23,1)]),
  (9,[(2,1),(3,4),(101,1)],3,[(2,3),(5,1),(409,1)],2,[(2,1),(3,4)]),
  (60,[(2,2),(3,1),(5,1),(17,1),(107,1)],2,[(2,1),(197,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (12,[(2,4),(3,1),(5,1),(7,1),(13,1)],11,[(2,1),(61,1),(179,1)],11,[(2,4),(3,1),(5,1)]),
  (80,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (546,[(2,2),(3,1),(7,1),(13,1),(911,1)],2,[(2,1),(5,1),(53,1),(1877,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (720,[(2,4),(3,2),(5,1),(1823,1)],17,[(2,1),(13,1),(19,1),(2657,1)],14,[(2,4),(3,2),(5,1),(1823,1)]),
  (8,[(2,8),(3,1),(19,1)],11,[(2,1),(5,1),(1459,1)],5,[(2,8)]),
  (36,[(2,2),(3,2),(5,2),(73,1)],2,[(2,1),(107,1),(307,1)],6,[(2,2),(3,2),(5,2)]),
  (3,[(2,1),(3,1),(11,1),(83,1)],2,[(2,2),(37,2)],3,[(2,1),(3,1),(11,1),(83,1)]),
  (4,[(2,2),(3,2),(7,1),(29,1)],2,[(2,1),(13,1),(281,1)],6,[(2,2),(3,2),(7,1)]),
  (114,[(2,3),(3,1),(19,1),(457,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,1),(19,1),(457,1)]),
  (390,[(2,1),(3,1),(5,1),(13,1),(31,1),(59,1)],2,[(2,2),(178327,1)],3,[(2,1),(3,1),(5,1),(13,1),(31,1)]),
  (18,[(2,2),(3,3),(5,1),(61,1)],2,[(2,1),(43,1),(383,1)],2,[(2,2),(3,3),(5,1)]),
  (1218,[(2,1),(3,1),(7,1),(29,1),(1831,1)],2,[(2,2),(103,1),(5413,1)],3,[(2,1),(3,1),(7,1),(29,1),(1831,1)]),
  (15,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (4,[(2,2),(3,1),(13,1),(47,1)],2,[(2,1),(5,1),(733,1)],6,[(2,2),(3,1),(13,1)]),
  (45,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (30,[(2,1),(3,1),(5,2),(367,1)],6,[(2,3),(7,1),(983,1)],2,[(2,1),(3,1),(5,2),(367,1)]),
  (2,[(2,3),(3,3),(17,1)],13,[(2,1),(5,1),(367,1)],5,[(2,3),(3,3)]),
  (24,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (234,[(2,2),(3,2),(13,1),(919,1)],2,[(2,1),(5,1),(41,1),(1049,1)],5,[(2,2),(3,2),(13,1),(919,1)]),
  (110,[(2,1),(3,1),(5,1),(11,1),(613,1)],3,[(2,4),(47,1)],3,[(2,1),(3,1),(5,1),(11,1),(613,1)]),
  (3,[(2,4),(3,1),(5,1),(23,1)],13,[(2,1),(31,1),(89,1)],11,[(2,4),(3,1),(5,1)]),
  (108,[(2,2),(3,3),(7,1),(263,1)],2,[(2,1),(89,1),(1117,1)],6,[(2,2),(3,3),(7,1)]),
  (25,[(2,1),(3,1),(5,2),(307,1)],3,[(2,5),(1439,1)],3,[(2,1),(3,1),(5,2),(307,1)]),
  (324,[(2,2),(3,4),(19,1),(97,1)],2,[(2,1),(5,1),(211,1)],2,[(2,2),(3,4),(19,1)]),
  (78,[(2,3),(3,1),(13,1),(461,1)],7,[(2,1),(5,1),(19,1),(757,1)],11,[(2,3),(3,1),(13,1),(461,1)]),
  (6,[(2,1),(3,3),(5,1),(41,1)],2,[(2,2),(2767,1)],3,[(2,1),(3,3),(5,1)]),
  (15,[(2,1),(3,1),(5,1),(13,1),(71,1)],3,[(2,3),(3461,1)],3,[(2,1),(3,1),(5,1),(13,1)]),
  (810,[(2,1),(3,4),(5,1),(1847,1)],2,[(2,2),(7,2),(17,1)],3,[(2,1),(3,4),(5,1),(1847,1)]),
  (5,[(2,3),(3,1),(5,1),(7,1),(11,1)],19,[(2,1),(31,1),(149,1)],13,[(2,3),(3,1),(5,1)]),
  (192,[(2,6),(3,1),(43,2)],5,[(2,1),(139,1),(1277,1)],11,[(2,6),(3,1),(43,2)]),
  (9,[(2,1),(3,2),(5,2),(37,1)],3,[(2,3),(2081,1)],2,[(2,1),(3,2),(5,2)]),
  (98,[(2,1),(3,1),(7,2),(617,1)],2,[(2,2),(101,1),(449,1)],3,[(2,1),(3,1),(7,2),(617,1)]),
  (144,[(2,6),(3,2),(463,1)],7,[(2,1),(7,1),(43,1)],7,[(2,6),(3,2)]),
  (96,[(2,5),(3,1),(17,1),(109,1)],5,[(2,1),(29,1),(3067,1)],7,[(2,5),(3,1),(17,1)]),
  (10,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (132,[(2,2),(3,1),(5,1),(7,1),(11,1),(53,1)],2,[(2,1),(23,1),(5323,1)],17,[(2,2),(3,1),(5,1),(7,1),(11,1)]),
  (12,[(2,8),(3,1),(29,1)],7,[(2,1),(5,1),(17,1)],5,[(2,8)]),
  (120,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (399,[(2,1),(3,1),(7,1),(19,1),(929,1)],2,[(2,2),(5,1),(101,1)],3,[(2,1),(3,1),(7,1),(19,1),(929,1)]),
  (90,[(2,1),(3,2),(5,1),(11,1),(13,2)],2,[(2,2),(151,1)],11,[(2,1),(3,2),(5,1),(11,1)]),
  (6,[(2,3),(3,2),(5,1),(31,1)],7,[(2,1),(7,1),(797,1)],7,[(2,3),(3,2),(5,1)]),
  (858,[(2,1),(3,1),(11,1),(13,1),(1861,1)],3,[(2,6),(61,1)],2,[(2,1),(3,1),(11,1),(13,1),(1861,1)])
]

private lemma c18 (n : ℕ) (l0 : 1812 ≤ n) (r0 : n < 1862) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1812 ch18 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch18] using r0)

private def ch19 : List Row := [
  (6,[(2,2),(3,1),(7,2),(19,1)],2,[(2,1),(5,1),(1117,1)],5,[(2,2),(3,1),(7,2)]),
  (44,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (12,[(2,5),(3,1),(233,1)],5,[(2,1),(53,1),(211,1)],11,[(2,5),(3,1),(233,1)]),
  (48,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (78,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (750,[(2,1),(3,1),(5,3),(1867,1)],3,[(2,3),(383,1)],2,[(2,1),(3,1),(5,3),(1867,1)]),
  (45,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (62,[(2,1),(3,1),(7,1),(31,1),(89,1)],2,[(2,2),(59,1),(491,1)],7,[(2,1),(3,1),(7,1),(31,1)]),
  (9,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (750,[(2,1),(3,1),(5,3),(1871,1)],3,[(2,4),(7,1),(11,1)],2,[(2,1),(3,1),(5,3),(1871,1)]),
  (1,[(2,4),(3,2),(13,1)],14,[(2,1),(5,1),(11,1)],10,[(2,4),(3,2)]),
  (990,[(2,1),(3,2),(5,1),(11,1),(1873,1)],2,[(2,2),(13,3)],19,[(2,1),(3,2),(5,1),(11,1),(1873,1)]),
  (252,[(2,3),(3,2),(7,1),(937,1)],5,[(2,1),(389,1)],11,[(2,3),(3,2),(7,1),(937,1)]),
  (14,[(2,1),(3,1),(5,4),(7,1)],3,[(2,3),(17,1),(193,1)],2,[(2,1),(3,1),(5,4)]),
  (93,[(2,2),(3,1),(7,1),(31,1),(67,1)],2,[(2,1),(83,1),(1051,1)],10,[(2,2),(3,1),(7,1),(31,1)]),
  (816,[(2,4),(3,1),(17,1),(1877,1)],31,[(2,1),(5,1),(97,1),(1579,1)],5,[(2,4),(3,1),(17,1),(1877,1)]),
  (35,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (858,[(2,1),(3,1),(11,1),(13,1),(1879,1)],2,[(2,2),(5,1),(149,1)],3,[(2,1),(3,1),(11,1),(13,1),(1879,1)]),
  (3,[(2,3),(3,1),(5,1),(47,1)],7,[(2,1),(2819,1)],14,[(2,3),(3,1),(5,1)]),
  (12,[(2,2),(3,3),(11,1),(19,1)],6,[(2,1),(5,1),(37,1)],2,[(2,2),(3,3),(11,1)]),
  (819,[(2,1),(3,2),(7,1),(13,1),(941,1)],2,[(2,2),(17,1),(19,1)],7,[(2,1),(3,2),(7,1),(13,1)]),
  (210,[(2,1),(3,1),(5,1),(7,2),(269,1)],2,[(2,2),(11,2),(19,1)],3,[(2,1),(3,1),(5,1),(7,2)]),
  (5,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (12,[(2,2),(3,1),(5,1),(13,1),(29,1)],2,[(2,1),(43,1),(263,1)],2,[(2,2),(3,1),(5,1),(13,1)]),
  (45,[(2,1),(3,2),(5,1),(23,1),(41,1)],3,[(2,2),(7,2),(433,1)],3,[(2,1),(3,2),(5,1),(23,1)]),
  (4,[(2,2),(3,1),(17,1),(37,1)],2,[(2,1),(7,3)],2,[(2,2),(3,1),(17,1)]),
  (159,[(2,5),(3,1),(53,1),(59,1)],11,[(2,1),(5,1),(11,1),(2729,1)],5,[(2,5),(3,1),(53,1)]),
  (780,[(2,2),(3,1),(5,1),(13,1),(1889,1)],2,[(2,1),(443,1),(1663,1)],2,[(2,2),(3,1),(5,1),(13,1),(1889,1)]),
  (4,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(31,1),(61,1)],2,[(2,1),(7,1),(239,1)],18,[(2,2),(3,1),(5,1),(11,1),(31,1)]),
  (6,[(2,3),(3,1),(11,1),(43,1)],7,[(2,1),(5,2),(227,1)],7,[(2,3),(3,1),(11,1)]),
  (90,[(2,1),(3,3),(5,1),(631,1)],3,[(2,7),(11,3)],11,[(2,1),(3,3),(5,1),(631,1)]),
  (228,[(2,3),(3,1),(19,1),(947,1)],17,[(2,1),(5,1),(7,1),(31,1)],5,[(2,3),(3,1),(19,1),(947,1)]),
  (336,[(2,4),(3,1),(5,1),(7,1),(379,1)],26,[(2,1),(17,1),(61,1)],13,[(2,4),(3,1),(5,1),(7,1)]),
  (18,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(271,1)],2,[(2,2),(41,1),(347,1)],3,[(2,1),(3,1),(5,1),(7,1),(271,1)]),
  (51,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (28,[(2,2),(3,2),(7,1),(211,1)],2,[(2,1),(5,1),(13,1),(409,1)],18,[(2,2),(3,2),(7,1)]),
  (63,[(2,2),(3,2),(5,2),(7,1),(19,1)],2,[(2,1),(97,1),(617,1)],2,[(2,2),(3,2),(5,2)]),
  (1242,[(2,1),(3,3),(23,1),(1901,1)],13,[(2,4),(5,1),(11,1),(2683,1)],2,[(2,1),(3,3),(23,1),(1901,1)]),
  (35,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (54,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (123,[(2,4),(3,1),(7,1),(17,1),(41,1)],22,[(2,1),(5,1),(11,1),(2129,1)],5,[(2,4),(3,1),(7,1),(17,1)]),
  (12,[(2,2),(3,2),(5,1),(127,1)],2,[(2,1),(11,1),(1039,1)],2,[(2,2),(3,2),(5,1)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(953,1)],11,[(2,1),(73,1),(5483,1)],11,[(2,3),(3,1),(5,1),(7,1),(953,1)]),
  (780,[(2,2),(3,1),(5,1),(13,1),(1907,1)],2,[(2,1),(7,1),(181,1)],2,[(2,2),(3,1),(5,1),(13,1),(1907,1)]),
  (14,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (30,[(2,1),(3,1),(5,1),(23,1),(83,1)],2,[(2,2),(103,1)],3,[(2,1),(3,1),(5,1),(23,1)]),
  (9,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (2,[(2,1),(3,1),(7,2),(13,1)],3,[(2,2),(5,1),(191,1)],3,[(2,1),(3,1),(7,2)])
]

private lemma c19 (n : ℕ) (l0 : 1862 ≤ n) (r0 : n < 1912) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1862 ch19 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch19] using r0)

private def ch20 : List Row := [
  (21,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (1170,[(2,1),(3,2),(5,1),(13,1),(1913,1)],3,[(2,8),(7,1)],2,[(2,1),(3,2),(5,1),(13,1),(1913,1)]),
  (3,[(2,1),(3,2),(11,1),(29,1)],2,[(2,2),(5,1),(7,1)],10,[(2,1),(3,2),(11,1)]),
  (294,[(2,1),(3,1),(5,1),(7,2),(383,1)],3,[(2,6),(19,1)],2,[(2,1),(3,1),(5,1),(7,2)]),
  (42,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (44,[(2,2),(3,3),(11,1),(71,1)],2,[(2,1),(181,1)],2,[(2,2),(3,3),(11,1)]),
  (165,[(2,1),(3,1),(5,1),(7,1),(11,1),(137,1)],2,[(2,2),(61,1),(1297,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (12,[(2,2),(3,1),(19,1),(101,1)],2,[(2,1),(29,1),(397,1)],2,[(2,2),(3,1),(19,1)]),
  (8,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (42,[(2,1),(3,1),(7,1),(17,1),(113,1)],3,[(2,3),(5,1),(2017,1)],3,[(2,1),(3,1),(7,1),(17,1)]),
  (36,[(2,3),(3,2),(31,2)],11,[(2,1),(5,1),(11,1),(17,1)],10,[(2,3),(3,2),(31,2)]),
  (96,[(2,5),(3,2),(641,1)],5,[(2,1),(241,1)],11,[(2,5),(3,2),(641,1)]),
  (93,[(2,2),(3,1),(13,1),(31,1),(37,1)],2,[(2,1),(5,1),(29,1),(617,1)],5,[(2,2),(3,1),(13,1),(31,1)]),
  (6,[(2,1),(3,1),(5,2),(7,1),(11,1)],2,[(2,2),(2887,1)],7,[(2,1),(3,1),(5,2)]),
  (5,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (90,[(2,1),(3,2),(5,1),(41,1),(47,1)],2,[(2,2),(191,1)],13,[(2,1),(3,2),(5,1),(41,1)]),
  (24,[(2,6),(3,1),(241,1)],7,[(2,1),(5,1),(7,1),(661,1)],5,[(2,6),(3,1),(241,1)]),
  (88,[(2,3),(3,1),(11,1),(643,1)],17,[(2,1),(5,3),(7,1)],5,[(2,3),(3,1),(11,1),(643,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(1931,1)],11,[(2,1),(11,1),(17,1),(4337,1)],37,[(2,3),(3,1),(5,1),(7,1),(1931,1)]),
  (1,[(2,2),(3,1),(7,1),(23,1)],2,[(2,1),(5,1),(193,1)],5,[(2,2),(3,1),(7,1)]),
  (1416,[(2,3),(3,1),(59,1),(1933,1)],5,[(2,1),(7,1),(193,1)],7,[(2,3),(3,1),(59,1),(1933,1)]),
  (552,[(2,4),(3,1),(23,1),(967,1)],5,[(2,1),(17,2),(1847,1)],7,[(2,4),(3,1),(23,1)]),
  (22,[(2,1),(3,2),(5,1),(11,1),(43,1)],3,[(2,3),(17,1),(313,1)],2,[(2,1),(3,2),(5,1),(11,1)]),
  (18,[(2,5),(3,2),(11,2)],7,[(2,1),(7,1),(19,1)],7,[(2,5),(3,2)]),
  (30,[(2,1),(3,1),(5,1),(13,1),(149,1)],2,[(2,2),(73,1)],12,[(2,1),(3,1),(5,1),(13,1)]),
  (11,[(2,1),(3,1),(11,1),(17,1),(19,1)],2,[(2,2),(73,2)],14,[(2,1),(3,1),(11,1),(17,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (138,[(2,3),(3,1),(5,1),(23,1),(97,1)],7,[(2,1),(11,1),(43,1)],7,[(2,3),(3,1),(5,1),(23,1)]),
  (180,[(2,2),(3,3),(5,1),(647,1)],2,[(2,1),(73,1),(2393,1)],2,[(2,2),(3,3),(5,1),(647,1)]),
  (456,[(2,4),(3,1),(19,1),(971,1)],7,[(2,1),(5,2),(89,1)],10,[(2,4),(3,1),(19,1),(971,1)]),
  (774,[(2,1),(3,2),(29,1),(43,1),(67,1)],3,[(2,3),(5,1),(7,1),(41,1)],3,[(2,1),(3,2),(29,1),(43,1)]),
  (5,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (348,[(2,2),(3,1),(5,1),(29,1),(389,1)],2,[(2,1),(7,1),(13,1),(3719,1)],2,[(2,2),(3,1),(5,1),(29,1)]),
  (27,[(2,1),(3,3),(7,1),(139,1)],2,[(2,2),(5,1),(37,1)],3,[(2,1),(3,3),(7,1)]),
  (10,[(2,1),(3,1),(5,1),(11,1),(59,1)],2,[(2,2),(31,1),(157,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (51,[(2,2),(3,1),(17,1),(487,1)],2,[(2,1),(13,1),(3821,1)],11,[(2,2),(3,1),(17,1),(487,1)]),
  (1320,[(2,3),(3,1),(5,1),(11,1),(1949,1)],7,[(2,1),(17,2),(4451,1)],14,[(2,3),(3,1),(5,1),(11,1),(1949,1)]),
  (1,[(2,1),(3,1),(5,2),(13,1)],2,[(2,2),(487,1)],3,[(2,1),(3,1),(5,2)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(1951,1)],2,[(2,2),(7,1),(11,1),(43,1)],3,[(2,1),(3,1),(5,1),(31,1),(1951,1)]),
  (66,[(2,6),(3,1),(11,1),(61,1)],17,[(2,1),(5,1),(13,1),(991,1)],5,[(2,6),(3,1),(11,1)]),
  (6,[(2,1),(3,3),(7,1),(31,1)],2,[(2,2),(29,1)],6,[(2,1),(3,3),(7,1)]),
  (210,[(2,2),(3,1),(5,1),(7,1),(977,1)],2,[(2,1),(199,1),(1031,1)],2,[(2,2),(3,1),(5,1),(7,1),(977,1)]),
  (36,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (7,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(19,1),(103,1)],2,[(2,1),(13,1),(101,1)],10,[(2,2),(3,1),(5,1),(7,1),(19,1)]),
  (36,[(2,3),(3,2),(11,1),(89,1)],5,[(2,1),(13,1),(2711,1)],17,[(2,3),(3,2),(11,1)]),
  (128,[(2,7),(3,1),(653,1)],7,[(2,1),(5,3),(17,1)],5,[(2,7),(3,1),(653,1)]),
  (3,[(2,3),(3,1),(5,1),(7,2)],11,[(2,1),(2939,1)],22,[(2,3),(3,1),(5,1)]),
  (690,[(2,1),(3,1),(5,1),(23,1),(37,1),(53,1)],3,[(2,7),(11,1)],11,[(2,1),(3,1),(5,1),(23,1),(37,1)])
]

private lemma c20 (n : ℕ) (l0 : 1912 ≤ n) (r0 : n < 1962) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1912 ch20 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch20] using r0)

private def ch21 : List Row := [
  (9,[(2,1),(3,4),(109,1)],3,[(2,3),(2207,1)],3,[(2,1),(3,4)]),
  (6,[(2,1),(3,1),(13,1),(151,1)],3,[(2,9)],2,[(2,1),(3,1),(13,1),(151,1)]),
  (60,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (42,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (273,[(2,1),(3,1),(7,1),(13,1),(983,1)],2,[(2,2),(109,1),(1231,1)],7,[(2,1),(3,1),(7,1),(13,1),(983,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (11,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (72,[(2,3),(3,2),(11,1),(179,1)],5,[(2,1),(73,1),(971,1)],14,[(2,3),(3,2),(11,1)]),
  (36,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (62,[(2,1),(3,3),(31,1),(73,1)],3,[(2,3),(5,2),(13,1)],2,[(2,1),(3,3),(31,1)]),
  (6,[(2,3),(3,1),(17,1),(29,1)],7,[(2,1),(5,1),(7,1),(13,2)],5,[(2,3),(3,1),(17,1)]),
  (924,[(2,2),(3,1),(7,1),(11,1),(1973,1)],2,[(2,1),(5,2),(19,2)],13,[(2,2),(3,1),(7,1),(11,1),(1973,1)]),
  (12,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (102,[(2,1),(3,1),(5,2),(17,1),(79,1)],3,[(2,3),(13,2)],2,[(2,1),(3,1),(5,2),(17,1)]),
  (48,[(2,7),(3,1),(13,1),(19,1)],5,[(2,1),(47,1),(1009,1)],7,[(2,7),(3,1)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(659,1)],3,[(2,3),(19,1),(2003,1)],3,[(2,1),(3,1),(7,1),(11,1),(659,1)]),
  (144,[(2,5),(3,2),(23,1),(43,1)],7,[(2,1),(5,1),(7,1),(13,1)],7,[(2,5),(3,2),(23,1)]),
  (1890,[(2,1),(3,3),(5,1),(7,1),(1979,1)],2,[(2,2),(11,1),(13,2)],7,[(2,1),(3,3),(5,1),(7,1),(1979,1)]),
  (26,[(2,3),(3,2),(5,1),(11,1),(13,1)],7,[(2,1),(7,1),(3677,1)],17,[(2,3),(3,2),(5,1)]),
  (108,[(2,2),(3,3),(7,1),(283,1)],2,[(2,1),(23,1),(4651,1)],2,[(2,2),(3,3),(7,1)]),
  (240,[(2,5),(3,1),(5,1),(991,1)],7,[(2,1),(7,1),(61,1)],7,[(2,5),(3,1),(5,1),(991,1)]),
  (96,[(2,5),(3,2),(661,1)],5,[(2,1),(11,1),(17,1),(509,1)],17,[(2,5),(3,2),(661,1)]),
  (48,[(2,10),(3,1),(31,1)],11,[(2,1),(5,1),(89,1)],5,[(2,10)]),
  (60,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (33,[(2,1),(3,2),(11,1),(331,1)],3,[(2,16)],2,[(2,1),(3,2),(11,1),(331,1)]),
  (1116,[(2,2),(3,2),(31,1),(1987,1)],6,[(2,1),(5,1),(11,1),(19,1)],2,[(2,2),(3,2),(31,1),(1987,1)]),
  (24,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (10,[(2,1),(3,2),(5,1),(13,1),(17,1)],3,[(2,4),(11,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (9,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (18,[(2,1),(3,2),(11,1),(181,1)],2,[(2,2),(17,2)],6,[(2,1),(3,2),(11,1)]),
  (24,[(2,6),(3,2),(83,1)],5,[(2,1),(11,1),(41,1)],7,[(2,6),(3,2)]),
  (870,[(2,1),(3,1),(5,1),(29,1),(1993,1)],2,[(2,2),(11,1),(157,1)],3,[(2,1),(3,1),(5,1),(29,1),(1993,1)]),
  (198,[(2,2),(3,2),(11,1),(997,1)],2,[(2,1),(5,1),(13,1),(3037,1)],2,[(2,2),(3,2),(11,1),(997,1)]),
  (6,[(2,1),(3,2),(5,1),(7,1),(19,1)],3,[(2,6),(11,1)],10,[(2,1),(3,2),(5,1),(7,1)]),
  (333,[(2,2),(3,2),(37,1),(499,1)],2,[(2,1),(17,1),(113,1)],6,[(2,2),(3,2),(37,1)]),
  (936,[(2,3),(3,2),(13,1),(1997,1)],7,[(2,1),(5,1),(41,1),(47,1)],11,[(2,3),(3,2),(13,1),(1997,1)]),
  (1,[(2,1),(3,3),(37,1)],2,[(2,2),(499,1)],3,[(2,1),(3,3)]),
  (918,[(2,1),(3,3),(17,1),(1999,1)],3,[(2,3),(5,1),(13,1),(3529,1)],2,[(2,1),(3,3),(17,1),(1999,1)]),
  (51,[(2,4),(3,1),(5,3),(17,1)],7,[(2,1),(13,1),(3923,1)],31,[(2,4),(3,1),(5,3)]),
  (70,[(2,1),(3,1),(5,1),(7,1),(23,1),(29,1)],2,[(2,2),(19,2)],30,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (51,[(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)],2,[(2,2),(5,2),(1021,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (1710,[(2,1),(3,2),(5,1),(19,1),(2003,1)],3,[(2,3),(7,1),(31,1),(1973,1)],12,[(2,1),(3,2),(5,1),(19,1),(2003,1)]),
  (22,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (66,[(2,1),(3,1),(5,1),(11,1),(401,1)],3,[(2,3),(7,1),(17,1)],11,[(2,1),(3,1),(5,1),(11,1),(401,1)]),
  (15,[(2,1),(3,1),(5,1),(17,1),(59,1)],3,[(2,3),(3761,1)],21,[(2,1),(3,1),(5,1),(17,1)]),
  (14,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)]),
  (66,[(2,4),(3,1),(11,1),(251,1)],5,[(2,1),(23,1),(43,1)],13,[(2,4),(3,1),(11,1)]),
  (12,[(2,2),(3,1),(7,2),(41,1)],2,[(2,1),(17,1),(709,1)],2,[(2,2),(3,1),(7,2)]),
  (2,[(2,2),(3,1),(5,1),(67,1)],2,[(2,1),(7,2)],2,[(2,2),(3,1),(5,1),(67,1)]),
  (828,[(2,2),(3,2),(23,1),(2011,1)],2,[(2,1),(419,1),(1987,1)],2,[(2,2),(3,2),(23,1),(2011,1)])
]

private lemma c21 (n : ℕ) (l0 : 1962 ≤ n) (r0 : n < 2012) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 1962 ch21 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch21] using r0)

private def ch22 : List Row := [
  (81,[(2,2),(3,4),(503,1)],2,[(2,1),(5,1),(43,1)],2,[(2,2),(3,4),(503,1)]),
  (14,[(2,1),(3,1),(7,1),(11,1),(61,1)],2,[(2,2),(5,1),(1409,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (75,[(2,1),(3,1),(5,2),(19,1),(53,1)],3,[(2,3),(79,1)],2,[(2,1),(3,1),(5,2),(19,1)]),
  (12,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (50,[(2,6),(3,2),(5,2),(7,1)],17,[(2,1),(101,1),(499,1)],11,[(2,6),(3,2)]),
  (1386,[(2,1),(3,2),(7,1),(11,1),(2017,1)],3,[(2,3),(5,1),(47,1)],5,[(2,1),(3,2),(7,1),(11,1),(2017,1)]),
  (285,[(2,1),(3,1),(5,1),(19,1),(1009,1)],3,[(2,3),(29,1),(37,1)],2,[(2,1),(3,1),(5,1),(19,1),(1009,1)]),
  (312,[(2,3),(3,2),(13,1),(673,1)],5,[(2,1),(11,2),(19,1)],7,[(2,3),(3,2),(13,1)]),
  (27,[(2,2),(3,3),(5,1),(101,1)],2,[(2,1),(11,1),(37,1)],2,[(2,2),(3,3),(5,1)]),
  (90,[(2,1),(3,2),(5,1),(43,1),(47,1)],3,[(2,7),(7,2)],2,[(2,1),(3,2),(5,1),(43,1)]),
  (30,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (456,[(2,3),(3,1),(7,1),(17,2),(19,1)],5,[(2,1),(379,1),(1217,1)],11,[(2,3),(3,1),(7,1),(17,2)]),
  (45,[(2,3),(3,2),(5,1),(11,1),(23,1)],7,[(2,1),(13,1),(31,1)],17,[(2,3),(3,2),(5,1)]),
  (2,[(2,1),(3,4),(5,2)],3,[(2,4),(11,1)],3,[(2,1),(3,4)]),
  (273,[(2,1),(3,1),(7,1),(13,1),(1013,1)],3,[(2,3),(47,1),(1471,1)],12,[(2,1),(3,1),(7,1),(13,1),(1013,1)]),
  (1176,[(2,3),(3,1),(7,2),(2027,1)],13,[(2,1),(5,4),(1907,1)],5,[(2,3),(3,1),(7,2),(2027,1)]),
  (1,[(2,2),(3,1),(13,2)],2,[(2,1),(1013,1)],2,[(2,2),(3,1),(13,2)]),
  (1092,[(2,2),(3,1),(7,1),(13,1),(2029,1)],2,[(2,1),(19,1),(199,1)],2,[(2,2),(3,1),(7,1),(13,1),(2029,1)]),
  (3,[(2,1),(3,1),(5,1),(7,1),(29,1)],3,[(2,3),(761,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (98,[(2,1),(3,1),(7,2),(677,1)],2,[(2,2),(17,1),(2927,1)],6,[(2,1),(3,1),(7,2),(677,1)]),
  (9,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (510,[(2,1),(3,1),(5,1),(17,1),(19,1),(107,1)],2,[(2,2),(13,1),(127,1)],11,[(2,1),(3,1),(5,1),(17,1),(19,1)]),
  (42,[(2,2),(3,3),(7,1),(113,1)],2,[(2,1),(11,2),(353,1)],6,[(2,2),(3,3),(7,1)]),
  (12,[(2,2),(3,1),(5,1),(11,1),(37,1)],2,[(2,1),(29,1),(421,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (102,[(2,3),(3,1),(17,1),(509,1)],14,[(2,1),(5,1),(19,1),(1093,1)],5,[(2,3),(3,1),(17,1),(509,1)]),
  (34,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (336,[(2,5),(3,1),(7,1),(1019,1)],5,[(2,1),(89,1),(3847,1)],11,[(2,5),(3,1),(7,1),(1019,1)]),
  (810,[(2,1),(3,4),(5,1),(2039,1)],2,[(2,2),(283,1),(1459,1)],3,[(2,1),(3,4),(5,1),(2039,1)]),
  (6,[(2,4),(3,2),(5,1),(17,1)],13,[(2,1),(29,1),(211,1)],7,[(2,4),(3,2)]),
  (162,[(2,1),(3,4),(13,1),(157,1)],7,[(2,4),(5,1),(4133,1)],5,[(2,1),(3,4),(13,1)]),
  (180,[(2,3),(3,2),(5,1),(1021,1)],11,[(2,1),(37,1),(4967,1)],7,[(2,3),(3,2),(5,1),(1021,1)]),
  (24,[(2,3),(3,3),(227,1)],13,[(2,1),(5,1),(4903,1)],10,[(2,3),(3,3),(227,1)]),
  (3,[(2,2),(3,1),(7,1),(73,1)],2,[(2,1),(5,1),(613,1)],5,[(2,2),(3,1),(7,1)]),
  (480,[(2,5),(3,1),(5,2),(409,1)],11,[(2,1),(193,1),(2543,1)],7,[(2,5),(3,1),(5,2)]),
  (2,[(2,2),(3,1),(11,1),(31,1)],2,[(2,1),(5,1),(409,1)],2,[(2,2),(3,1),(11,1)]),
  (594,[(2,1),(3,3),(11,1),(23,1),(89,1)],2,[(2,2),(13,1),(67,1)],3,[(2,1),(3,3),(11,1),(23,1)]),
  (99,[(2,11),(3,2),(11,1)],23,[(2,1),(5,3),(811,1)],5,[(2,11)]),
  (198,[(2,1),(3,3),(11,1),(683,1)],2,[(2,2),(5,2),(4057,1)],7,[(2,1),(3,3),(11,1),(683,1)]),
  (18,[(2,2),(3,2),(5,2),(41,1)],2,[(2,1),(19,1),(971,1)],2,[(2,2),(3,2),(5,2)]),
  (102,[(2,1),(3,1),(7,1),(17,1),(293,1)],6,[(2,4),(5,2),(523,1)],5,[(2,1),(3,1),(7,1),(17,1)]),
  (11,[(2,2),(3,3),(11,1),(19,1)],6,[(2,1),(5,1),(37,1)],2,[(2,2),(3,3),(11,1)]),
  (1230,[(2,1),(3,1),(5,1),(41,1),(2053,1)],2,[(2,2),(157,1),(4021,1)],3,[(2,1),(3,1),(5,1),(41,1),(2053,1)]),
  (63,[(2,1),(3,2),(7,1),(13,1),(79,1)],3,[(2,3),(5,2),(647,1)],2,[(2,1),(3,2),(7,1),(13,1)]),
  (4,[(2,2),(3,1),(5,1),(137,1)],2,[(2,1),(7,1),(587,1)],2,[(2,2),(3,1),(5,1),(137,1)]),
  (15,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (336,[(2,4),(3,1),(7,1),(11,2),(17,1)],26,[(2,1),(5,2),(23,1)],5,[(2,4),(3,1),(7,1),(11,2)]),
  (4,[(2,3),(3,1),(7,3)],11,[(2,1),(5,1),(823,1)],10,[(2,3),(3,1),(7,3)]),
  (150,[(2,1),(3,1),(5,2),(29,1),(71,1)],3,[(2,4),(97,1)],10,[(2,1),(3,1),(5,2),(29,1)]),
  (9,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (22,[(2,1),(3,2),(11,1),(229,1)],2,[(2,2),(5,1),(2267,1)],6,[(2,1),(3,2),(11,1),(229,1)])
]

private lemma c22 (n : ℕ) (l0 : 2012 ≤ n) (r0 : n < 2062) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2012 ch22 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch22] using r0)

private def ch23 : List Row := [
  (375,[(2,1),(3,1),(5,3),(1031,1)],6,[(2,7),(7,1)],13,[(2,1),(3,1),(5,3),(1031,1)]),
  (1104,[(2,4),(3,1),(23,1),(2063,1)],33,[(2,1),(5,2),(11,1),(41,1)],5,[(2,4),(3,1),(23,1),(2063,1)]),
  (2,[(2,5),(3,1),(43,1)],5,[(2,1),(2063,1)],13,[(2,5),(3,1)]),
  (126,[(2,1),(3,2),(5,1),(7,2),(59,1)],2,[(2,2),(29,1),(2243,1)],6,[(2,1),(3,2),(5,1),(7,2)]),
  (210,[(2,2),(3,1),(5,1),(7,1),(1033,1)],2,[(2,1),(53,1),(4093,1)],2,[(2,2),(3,1),(5,1),(7,1),(1033,1)]),
  (16,[(2,4),(3,1),(13,1),(53,1)],11,[(2,1),(5,1),(3307,1)],5,[(2,4),(3,1),(13,1)]),
  (171,[(2,2),(3,2),(11,1),(19,1),(47,1)],2,[(2,1),(7,1),(13,1),(29,1)],2,[(2,2),(3,2),(11,1),(19,1)]),
  (882,[(2,1),(3,2),(7,2),(2069,1)],3,[(2,3),(11,1),(89,1)],2,[(2,1),(3,2),(7,2),(2069,1)]),
  (34,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (30,[(2,1),(3,1),(5,1),(19,1),(109,1)],3,[(2,4),(11,1),(353,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (15,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (170,[(2,1),(3,1),(5,1),(17,1),(691,1)],11,[(2,3),(7,2),(29,1)],2,[(2,1),(3,1),(5,1),(17,1),(691,1)]),
  (78,[(2,2),(3,1),(13,1),(17,1),(61,1)],6,[(2,1),(5,1),(7,1),(2311,1)],5,[(2,2),(3,1),(13,1),(17,1)]),
  (66,[(2,1),(3,1),(5,2),(11,1),(83,1)],3,[(2,2),(7,1),(67,1)],3,[(2,1),(3,1),(5,2),(11,1)]),
  (85,[(2,2),(3,1),(5,1),(17,1),(173,1)],2,[(2,1),(83,1),(1063,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (84,[(2,2),(3,1),(7,1),(31,1),(67,1)],2,[(2,1),(83,1),(1051,1)],10,[(2,2),(3,1),(7,1),(31,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(1039,1)],3,[(2,4),(19,1),(1579,1)],2,[(2,1),(3,1),(7,1),(11,1),(1039,1)]),
  (2,[(2,1),(3,3),(7,1),(11,1)],2,[(2,2),(1039,1)],3,[(2,1),(3,3),(7,1)]),
  (24,[(2,8),(3,1),(5,1),(13,1)],7,[(2,1),(11,1),(2269,1)],19,[(2,8)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(2081,1)],13,[(2,1),(19,1),(157,1)],19,[(2,3),(3,1),(5,1),(7,1),(2081,1)]),
  (39,[(2,1),(3,2),(13,1),(347,1)],2,[(2,2),(53,1),(383,1)],6,[(2,1),(3,2),(13,1),(347,1)]),
  (1830,[(2,1),(3,1),(5,1),(61,1),(2083,1)],3,[(2,4),(37,1),(47,1)],2,[(2,1),(3,1),(5,1),(61,1),(2083,1)]),
  (147,[(2,2),(3,1),(7,2),(521,1)],2,[(2,1),(47,1),(3259,1)],2,[(2,2),(3,1),(7,2)]),
  (38,[(2,1),(3,1),(5,1),(19,1),(139,1)],2,[(2,2),(29,1),(683,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (12,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (780,[(2,2),(3,1),(5,1),(13,1),(2087,1)],2,[(2,1),(331,1),(2459,1)],6,[(2,2),(3,1),(5,1),(13,1),(2087,1)]),
  (1,[(2,3),(3,2),(29,1)],5,[(2,1),(7,1),(149,1)],7,[(2,3),(3,2)]),
  (888,[(2,3),(3,1),(37,1),(2089,1)],23,[(2,1),(5,1),(103,1),(1801,1)],7,[(2,3),(3,1),(37,1),(2089,1)]),
  (3,[(2,1),(3,1),(5,1),(11,1),(19,1)],2,[(2,2),(1567,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (40,[(2,3),(3,1),(5,1),(17,1),(41,1)],19,[(2,1),(19,1),(31,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (75,[(2,2),(3,1),(5,2),(523,1)],2,[(2,1),(7,2),(1601,1)],6,[(2,2),(3,1),(5,2),(523,1)]),
  (54,[(2,1),(3,3),(7,1),(13,1),(23,1)],2,[(2,2),(5,1),(5651,1)],3,[(2,1),(3,3),(7,1)]),
  (72,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(419,1)],3,[(2,4),(7,1),(1459,1)],3,[(2,1),(3,1),(5,1),(13,1),(419,1)]),
  (63,[(2,4),(3,2),(7,1),(131,1)],5,[(2,1),(103,1),(641,1)],26,[(2,4),(3,2),(7,1)]),
  (66,[(2,1),(3,3),(11,1),(233,1)],3,[(2,5),(5,2)],2,[(2,1),(3,3),(11,1)]),
  (204,[(2,3),(3,1),(17,1),(1049,1)],7,[(2,1),(5,1),(127,1)],5,[(2,3),(3,1),(17,1),(1049,1)]),
  (900,[(2,2),(3,2),(5,2),(2099,1)],2,[(2,1),(577,1),(1637,1)],6,[(2,2),(3,2),(5,2),(2099,1)]),
  (3,[(2,2),(3,2),(5,2),(7,1)],2,[(2,1),(47,1)],10,[(2,2),(3,2),(5,2)]),
  (30,[(2,1),(3,1),(5,1),(11,1),(191,1)],2,[(2,2),(7,1),(2251,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (204,[(2,3),(3,1),(17,1),(1051,1)],5,[(2,1),(7,1),(109,1)],14,[(2,3),(3,1),(17,1),(1051,1)]),
  (144,[(2,4),(3,3),(701,1)],7,[(2,1),(5,1),(11,1),(2753,1)],5,[(2,4),(3,3),(701,1)]),
  (108,[(2,5),(3,3),(263,1)],7,[(2,1),(5,1),(31,1),(733,1)],5,[(2,5),(3,3)]),
  (156,[(2,2),(3,1),(5,1),(13,1),(421,1)],2,[(2,1),(113,1),(1453,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (5,[(2,1),(3,4),(5,1),(13,1)],3,[(2,5),(7,1)],3,[(2,1),(3,4)]),
  (54,[(2,1),(3,3),(7,2),(43,1)],3,[(2,4),(13,1),(547,1)],2,[(2,1),(3,3),(7,2)]),
  (24,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (28,[(2,2),(3,1),(7,1),(19,1),(37,1)],10,[(2,1),(5,2),(1181,1)],15,[(2,2),(3,1),(7,1),(19,1)]),
  (45,[(2,1),(3,2),(5,2),(211,1)],2,[(2,2),(7,1),(3391,1)],6,[(2,1),(3,2),(5,2)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(2111,1)],2,[(2,1),(23,1),(53,1)],2,[(2,2),(3,2),(5,1),(7,1),(2111,1)])
]

private lemma c23 (n : ℕ) (l0 : 2062 ≤ n) (r0 : n < 2112) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2062 ch23 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch23] using r0)

private def ch24 : List Row := [
  (1,[(2,6),(3,1),(11,1)],7,[(2,1),(5,1),(211,1)],5,[(2,6)]),
  (984,[(2,3),(3,1),(41,1),(2113,1)],7,[(2,1),(5,1),(53,1),(3923,1)],5,[(2,3),(3,1),(41,1),(2113,1)]),
  (30,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (2,[(2,1),(3,2),(5,1),(47,1)],2,[(2,2),(7,1),(151,1)],3,[(2,1),(3,2),(5,1)]),
  (180,[(2,4),(3,2),(5,1),(23,2)],7,[(2,1),(37,1),(5147,1)],44,[(2,4),(3,2),(5,1)]),
  (120,[(2,3),(3,1),(5,1),(29,1),(73,1)],7,[(2,1),(71,1),(1789,1)],11,[(2,3),(3,1),(5,1),(29,1)]),
  (60,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (90,[(2,1),(3,2),(5,1),(13,1),(163,1)],2,[(2,2),(7,3)],3,[(2,1),(3,2),(5,1),(13,1)]),
  (3,[(2,3),(3,1),(5,1),(53,1)],13,[(2,1),(11,1),(17,2)],19,[(2,3),(3,1),(5,1)]),
  (90,[(2,1),(3,3),(5,1),(7,1),(101,1)],3,[(2,3),(107,1)],7,[(2,1),(3,3),(5,1),(7,1)]),
  (294,[(2,2),(3,1),(7,2),(1061,1)],2,[(2,1),(17,1),(59,1)],2,[(2,2),(3,1),(7,2),(1061,1)]),
  (30,[(2,1),(3,1),(5,1),(11,1),(193,1)],3,[(2,3),(19,1),(419,1)],15,[(2,1),(3,1),(5,1),(11,1)]),
  (17,[(2,2),(3,2),(17,1),(59,1)],2,[(2,1),(7,1),(2579,1)],2,[(2,2),(3,2),(17,1)]),
  (48,[(2,4),(3,1),(5,3),(17,1)],7,[(2,1),(13,1),(3923,1)],31,[(2,4),(3,1),(5,3)]),
  (432,[(2,5),(3,3),(1063,1)],13,[(2,1),(5,1),(29,1),(3167,1)],5,[(2,5),(3,3),(1063,1)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(709,1)],2,[(2,2),(17,1),(4817,1)],12,[(2,1),(3,1),(7,1),(11,1),(709,1)]),
  (30,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (1188,[(2,2),(3,3),(11,1),(2129,1)],2,[(2,1),(5,3),(67,1)],2,[(2,2),(3,3),(11,1),(2129,1)]),
  (1,[(2,1),(3,1),(5,1),(71,1)],3,[(2,4),(7,1)],2,[(2,1),(3,1),(5,1),(71,1)]),
  (960,[(2,6),(3,1),(5,1),(2131,1)],11,[(2,1),(11,1),(13,1),(23,1)],19,[(2,6),(3,1),(5,1),(2131,1)]),
  (21,[(2,2),(3,1),(7,1),(13,1),(41,1)],6,[(2,1),(5,1),(11,2)],5,[(2,2),(3,1),(7,1),(13,1)]),
  (16,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (105,[(2,1),(3,1),(5,1),(7,1),(11,1),(97,1)],3,[(2,2),(13,1),(31,1)],6,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (24,[(2,3),(3,1),(5,1),(7,1),(61,1)],23,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(5,1),(7,1)]),
  (2,[(2,4),(3,1),(89,1)],7,[(2,1),(5,1),(7,1)],5,[(2,4),(3,1),(89,1)]),
  (1014,[(2,1),(3,1),(13,2),(2137,1)],2,[(2,2),(271,1),(1999,1)],6,[(2,1),(3,1),(13,2),(2137,1)]),
  (441,[(2,1),(3,2),(7,2),(1069,1)],3,[(2,3),(19,1),(6203,1)],7,[(2,1),(3,2),(7,2),(1069,1)]),
  (22,[(2,1),(3,1),(11,1),(23,1),(31,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (33,[(2,2),(3,1),(5,1),(11,1),(107,1)],2,[(2,1),(17,1),(31,1)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (1272,[(2,3),(3,1),(53,1),(2141,1)],7,[(2,1),(5,2),(7,1),(31,1)],5,[(2,3),(3,1),(53,1),(2141,1)]),
  (1,[(2,1),(3,2),(7,1),(17,1)],2,[(2,2),(5,1),(107,1)],3,[(2,1),(3,2),(7,1)]),
  (810,[(2,1),(3,4),(5,1),(2143,1)],2,[(2,2),(641,1)],12,[(2,1),(3,4),(5,1),(2143,1)]),
  (48,[(2,9),(3,1),(67,1)],7,[(2,1),(5,1),(41,1)],5,[(2,9)]),
  (18,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)]),
  (15,[(2,1),(3,1),(5,1),(29,1),(37,1)],2,[(2,2),(13,1),(619,1)],6,[(2,1),(3,1),(5,1),(29,1)]),
  (1140,[(2,2),(3,1),(5,1),(19,2),(113,1)],2,[(2,1),(7,1),(79,1),(2213,1)],2,[(2,2),(3,1),(5,1),(19,2)]),
  (46,[(2,3),(3,1),(23,1),(179,1)],5,[(2,1),(127,1),(389,1)],17,[(2,3),(3,1),(23,1)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(307,1)],2,[(2,1),(23,1),(2803,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (3,[(2,1),(3,1),(5,2),(43,1)],3,[(2,4),(13,1)],3,[(2,1),(3,1),(5,2)]),
  (72,[(2,3),(3,4),(239,1)],13,[(2,1),(5,1),(17,1),(911,1)],7,[(2,3),(3,4)]),
  (60,[(2,5),(3,1),(5,1),(269,1)],7,[(2,1),(11,1),(5869,1)],7,[(2,5),(3,1),(5,1)]),
  (1050,[(2,1),(3,1),(5,2),(7,1),(2153,1)],3,[(2,3),(13,1),(21737,1)],2,[(2,1),(3,1),(5,2),(7,1),(2153,1)]),
  (35,[(2,1),(3,1),(5,1),(7,1),(359,1)],2,[(2,2),(47,1),(401,1)],3,[(2,1),(3,1),(5,1),(7,1),(359,1)]),
  (150,[(2,1),(3,1),(5,3),(431,1)],3,[(2,4),(89,1)],10,[(2,1),(3,1),(5,3)]),
  (132,[(2,4),(3,1),(7,2),(11,2)],13,[(2,1),(5,1),(149,1)],5,[(2,4),(3,1),(7,2)]),
  (114,[(2,1),(3,2),(19,1),(719,1)],3,[(2,3),(7,1),(4391,1)],2,[(2,1),(3,2),(19,1),(719,1)]),
  (9,[(2,1),(3,2),(13,1),(83,1)],3,[(2,2),(5,1),(971,1)],3,[(2,1),(3,2),(13,1)]),
  (228,[(2,2),(3,1),(17,1),(19,1),(127,1)],2,[(2,1),(5,3),(11,1)],5,[(2,2),(3,1),(17,1),(19,1)]),
  (109,[(2,4),(3,3),(5,1),(109,1)],7,[(2,1),(7,1),(67,1)],11,[(2,4),(3,3),(5,1)]),
  (1248,[(2,5),(3,1),(13,1),(2161,1)],5,[(2,1),(421,1),(3203,1)],19,[(2,5),(3,1),(13,1),(2161,1)])
]

private lemma c24 (n : ℕ) (l0 : 2112 ≤ n) (r0 : n < 2162) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2112 ch24 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch24] using r0)

private def ch25 : List Row := [
  (39,[(2,1),(3,1),(13,1),(23,1),(47,1)],2,[(2,2),(107,1)],6,[(2,1),(3,1),(13,1),(23,1)]),
  (26,[(2,1),(3,1),(7,1),(13,1),(103,1)],2,[(2,2),(17,1),(827,1)],3,[(2,1),(3,1),(7,1),(13,1)]),
  (45,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (162,[(2,1),(3,4),(5,1),(433,1)],6,[(2,3),(7,1),(6263,1)],2,[(2,1),(3,4),(5,1)]),
  (20,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (186,[(2,1),(3,1),(11,1),(31,1),(197,1)],3,[(2,2),(5,1),(7,1),(2879,1)],3,[(2,1),(3,1),(11,1),(31,1)]),
  (51,[(2,3),(3,1),(17,1),(271,1)],5,[(2,1),(59,1),(937,1)],29,[(2,3),(3,1),(17,1)]),
  (18,[(2,1),(3,4),(241,1)],3,[(2,7),(5,1)],2,[(2,1),(3,4),(241,1)]),
  (30,[(2,2),(3,1),(5,2),(7,1),(31,1)],2,[(2,1),(11,2),(269,1)],2,[(2,2),(3,1),(5,2)]),
  (462,[(2,1),(3,1),(7,1),(11,1),(13,1),(167,1)],3,[(2,3),(5,3),(17,1)],7,[(2,1),(3,1),(7,1),(11,1),(13,1)]),
  (29,[(2,2),(3,1),(29,1),(181,1)],2,[(2,1),(7,1),(11,1),(409,1)],2,[(2,2),(3,1),(29,1)]),
  (204,[(2,2),(3,1),(17,1),(41,1),(53,1)],2,[(2,1),(5,1),(97,1)],5,[(2,2),(3,1),(17,1),(41,1)]),
  (357,[(2,1),(3,1),(7,1),(17,1),(1087,1)],2,[(2,2),(11,1),(31,1)],3,[(2,1),(3,1),(7,1),(17,1),(1087,1)]),
  (64,[(2,6),(3,1),(5,2),(29,1)],7,[(2,1),(79,1),(881,1)],21,[(2,6),(3,1),(5,2)]),
  (12,[(2,9),(3,1),(17,1)],7,[(2,1),(5,1),(7,1),(373,1)],5,[(2,9)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(311,1)],3,[(2,3),(19,1),(1289,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (5,[(2,1),(3,2),(5,1),(11,2)],3,[(2,3),(1361,1)],2,[(2,1),(3,2),(5,1),(11,2)]),
  (930,[(2,1),(3,1),(5,1),(31,1),(2179,1)],2,[(2,2),(17,2),(1753,1)],3,[(2,1),(3,1),(5,1),(31,1),(2179,1)]),
  (18,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (272,[(2,4),(3,1),(17,1),(727,1)],7,[(2,1),(5,1),(11,1),(5393,1)],5,[(2,4),(3,1),(17,1)]),
  (225,[(2,1),(3,2),(5,2),(1091,1)],2,[(2,2),(139,1),(883,1)],15,[(2,1),(3,2),(5,2),(1091,1)]),
  (54,[(2,1),(3,3),(37,1),(59,1)],3,[(2,3),(5,1),(7,1),(421,1)],2,[(2,1),(3,3),(37,1)]),
  (3,[(2,3),(3,2),(7,1),(13,1)],17,[(2,1),(5,2),(131,1)],10,[(2,3),(3,2),(7,1)]),
  (54,[(2,1),(3,3),(5,1),(19,1),(23,1)],2,[(2,2),(13,1),(2269,1)],3,[(2,1),(3,3),(5,1),(19,1)]),
  (288,[(2,6),(3,2),(1093,1)],5,[(2,1),(7,1),(193,1)],11,[(2,6),(3,2),(1093,1)]),
  (64,[(2,6),(3,7)],5,[(2,1),(47,1),(1489,1)],13,[(2,6),(3,7)]),
  (66,[(2,3),(3,1),(11,1),(547,1)],5,[(2,1),(103,1),(701,1)],13,[(2,3),(3,1),(11,1),(547,1)]),
  (240,[(2,4),(3,1),(5,1),(11,1),(199,1)],7,[(2,1),(347,1),(757,1)],13,[(2,4),(3,1),(5,1),(11,1)]),
  (3,[(2,1),(3,2),(5,1),(73,1)],3,[(2,3),(821,1)],3,[(2,1),(3,2),(5,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (45,[(2,4),(3,2),(5,1),(137,1)],7,[(2,1),(149,1),(331,1)],17,[(2,4),(3,2),(5,1)]),
  (40,[(2,3),(3,1),(5,1),(17,1),(43,1)],7,[(2,1),(61,1),(719,1)],11,[(2,3),(3,1),(5,1),(17,1)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(1097,1)],2,[(2,2),(11,1),(113,1)],11,[(2,1),(3,2),(5,1),(7,1),(1097,1)]),
  (48,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (13,[(2,2),(3,2),(13,1),(61,1)],2,[(2,1),(7,1),(2039,1)],2,[(2,2),(3,2),(13,1)]),
  (96,[(2,5),(3,1),(13,3)],7,[(2,1),(5,1),(7,1),(23,1)],17,[(2,5),(3,1),(13,3)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(157,1)],3,[(2,3),(13,1),(317,1)],11,[(2,1),(3,1),(5,1),(7,1)]),
  (198,[(2,1),(3,3),(11,1),(733,1)],3,[(2,3),(5,2),(7,1)],2,[(2,1),(3,3),(11,1),(733,1)]),
  (117,[(2,3),(3,2),(5,2),(11,1),(13,1)],7,[(2,1),(41,1),(43,1)],19,[(2,3),(3,2),(5,2)]),
  (132,[(2,2),(3,1),(11,1),(31,1),(71,1)],2,[(2,1),(5,1),(17,1),(1709,1)],2,[(2,2),(3,1),(11,1),(31,1)]),
  (25,[(2,1),(3,1),(5,2),(367,1)],6,[(2,3),(7,1),(983,1)],2,[(2,1),(3,1),(5,2),(367,1)]),
  (1080,[(2,3),(3,3),(5,1),(2203,1)],7,[(2,1),(563,1),(2113,1)],17,[(2,3),(3,3),(5,1),(2203,1)]),
  (42,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (4,[(2,2),(3,2),(5,1),(7,2)],2,[(2,1),(4409,1)],2,[(2,2),(3,2),(5,1)]),
  (492,[(2,3),(3,1),(41,1),(1103,1)],7,[(2,1),(5,2),(7,2)],5,[(2,3),(3,1),(41,1),(1103,1)]),
  (1650,[(2,1),(3,1),(5,2),(11,1),(2207,1)],2,[(2,2),(353,1),(2579,1)],3,[(2,1),(3,1),(5,2),(11,1),(2207,1)]),
  (31,[(2,5),(3,1),(23,1),(31,1)],5,[(2,1),(7,1),(4889,1)],7,[(2,5),(3,1),(23,1)]),
  (48,[(2,4),(3,1),(47,2)],19,[(2,1),(5,1),(23,1),(461,1)],5,[(2,4),(3,1),(47,2)]),
  (9,[(2,1),(3,2),(5,1),(13,1),(17,1)],3,[(2,4),(11,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (2,[(2,1),(3,1),(11,1),(67,1)],3,[(2,2),(5,1),(13,1)],3,[(2,1),(3,1),(11,1),(67,1)])
]

private lemma c25 (n : ℕ) (l0 : 2162 ≤ n) (r0 : n < 2212) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2162 ch25 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch25] using r0)

private def ch26 : List Row := [
  (15,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (1110,[(2,1),(3,1),(5,1),(37,1),(2213,1)],2,[(2,2),(13,1),(97,1)],6,[(2,1),(3,1),(5,1),(37,1),(2213,1)]),
  (5,[(2,1),(3,3),(5,1),(41,1)],2,[(2,2),(2767,1)],3,[(2,1),(3,3),(5,1)]),
  (48,[(2,4),(3,1),(5,1),(443,1)],11,[(2,1),(17,1),(53,1)],13,[(2,4),(3,1),(5,1),(443,1)]),
  (45,[(2,3),(3,2),(5,1),(277,1)],7,[(2,1),(73,1),(683,1)],11,[(2,3),(3,2),(5,1)]),
  (450,[(2,1),(3,3),(5,2),(739,1)],3,[(2,4),(23,1),(2711,1)],3,[(2,1),(3,3),(5,2)]),
  (336,[(2,5),(3,1),(7,1),(1109,1)],5,[(2,1),(17,1),(23,1),(953,1)],11,[(2,5),(3,1),(7,1),(1109,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (3,[(2,2),(3,2),(5,1),(37,1)],2,[(2,1),(3329,1)],6,[(2,2),(3,2),(5,1)]),
  (888,[(2,3),(3,1),(37,1),(2221,1)],5,[(2,1),(83,1),(109,2)],13,[(2,3),(3,1),(37,1),(2221,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (6,[(2,1),(3,3),(13,1),(19,1)],3,[(2,3),(1667,1)],2,[(2,1),(3,3),(13,1)]),
  (48,[(2,8),(3,1),(139,1)],13,[(2,1),(5,3),(7,1)],5,[(2,8),(3,1)]),
  (12,[(2,2),(3,1),(5,2),(89,1)],2,[(2,1),(7,1),(1907,1)],22,[(2,2),(3,1),(5,2)]),
  (7,[(2,1),(3,1),(7,2),(53,1)],2,[(2,2),(5,1),(19,1)],3,[(2,1),(3,1),(7,2)]),
  (84,[(2,2),(3,1),(7,1),(17,1),(131,1)],2,[(2,1),(11,2),(773,1)],10,[(2,2),(3,1),(7,1),(17,1)]),
  (435,[(2,2),(3,1),(5,1),(29,1),(557,1)],2,[(2,1),(7,1),(37,1),(1871,1)],2,[(2,2),(3,1),(5,1),(29,1)]),
  (192,[(2,6),(3,2),(743,1)],5,[(2,1),(7,2),(11,1)],7,[(2,6),(3,2),(743,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(223,1)],2,[(2,2),(23,1),(509,1)],3,[(2,1),(3,1),(5,1),(7,1),(223,1)]),
  (42,[(2,1),(3,1),(7,1),(23,1),(97,1)],2,[(2,2),(5,2),(937,1)],5,[(2,1),(3,1),(7,1),(23,1)]),
  (5,[(2,3),(3,2),(5,1),(31,1)],7,[(2,1),(7,1),(797,1)],7,[(2,3),(3,2),(5,1)]),
  (6,[(2,1),(3,1),(7,1),(11,1),(29,1)],2,[(2,2),(17,1),(197,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (333,[(2,1),(3,2),(37,1),(1117,1)],3,[(2,4),(5,1),(17,1)],3,[(2,1),(3,2),(37,1),(1117,1)]),
  (22,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (63,[(2,2),(3,2),(7,1),(13,1),(43,1)],5,[(2,1),(11,1),(19,1)],10,[(2,2),(3,2),(7,1),(13,1)]),
  (1116,[(2,2),(3,2),(31,1),(2237,1)],6,[(2,1),(5,1),(41,1),(6089,1)],5,[(2,2),(3,2),(31,1),(2237,1)]),
  (40,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (990,[(2,1),(3,2),(5,1),(11,1),(2239,1)],3,[(2,5),(113,1)],2,[(2,1),(3,2),(5,1),(11,1),(2239,1)]),
  (12,[(2,8),(3,1),(5,1),(7,1)],13,[(2,1),(89,1)],11,[(2,8)]),
  (2,[(2,1),(3,3),(83,1)],3,[(2,7)],2,[(2,1),(3,3),(83,1)]),
  (114,[(2,2),(3,1),(19,2),(59,1)],2,[(2,1),(47,1),(2719,1)],2,[(2,2),(3,1),(19,2)]),
  (1890,[(2,1),(3,3),(5,1),(7,1),(2243,1)],2,[(2,2),(11,1),(23,1),(59,1)],6,[(2,1),(3,3),(5,1),(7,1),(2243,1)]),
  (25,[(2,2),(3,1),(5,2),(11,1),(17,1)],2,[(2,1),(7,1),(4007,1)],7,[(2,2),(3,1),(5,2)]),
  (240,[(2,4),(3,1),(5,2),(449,1)],7,[(2,1),(13,1),(17,1),(23,1)],22,[(2,4),(3,1),(5,2)]),
  (333,[(2,1),(3,2),(37,1),(1123,1)],2,[(2,2),(13,1),(19,1)],3,[(2,1),(3,2),(37,1),(1123,1)]),
  (30,[(2,1),(3,2),(5,1),(7,1),(107,1)],3,[(2,4),(11,1),(383,1)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (45,[(2,3),(3,2),(5,1),(281,1)],7,[(2,1),(37,1),(1367,1)],13,[(2,3),(3,2),(5,1)]),
  (408,[(2,3),(3,1),(13,1),(17,1),(173,1)],11,[(2,1),(5,1),(89,1),(1031,1)],5,[(2,3),(3,1),(13,1),(17,1)]),
  (4,[(2,3),(3,2),(5,3)],7,[(2,1),(11,1),(409,1)],7,[(2,3),(3,2),(5,3)]),
  (900,[(2,2),(3,2),(5,2),(2251,1)],2,[(2,1),(7,1),(37,1),(3911,1)],7,[(2,2),(3,2),(5,2),(2251,1)]),
  (54,[(2,3),(3,3),(563,1)],5,[(2,1),(41,1),(1483,1)],7,[(2,3),(3,3),(563,1)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(751,1)],6,[(2,4),(5,1),(4337,1)],2,[(2,1),(3,1),(7,1),(11,1),(751,1)]),
  (3,[(2,1),(3,1),(7,2),(23,1)],3,[(2,3),(5,1),(13,2)],2,[(2,1),(3,1),(7,2)]),
  (12,[(2,2),(3,1),(5,1),(11,1),(41,1)],2,[(2,1),(83,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (8,[(2,7),(3,1),(47,1)],5,[(2,1),(7,1),(1289,1)],13,[(2,7),(3,1)]),
  (504,[(2,3),(3,2),(7,1),(37,1),(61,1)],5,[(2,1),(13,1),(67,1)],31,[(2,3),(3,2),(7,1),(37,1)]),
  (585,[(2,1),(3,2),(5,1),(13,1),(1129,1)],3,[(2,5),(7,1),(5897,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (20,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (3,[(2,2),(3,1),(5,1),(113,1)],2,[(2,1),(3389,1)],2,[(2,2),(3,1),(5,1),(113,1)]),
  (18,[(2,1),(3,2),(7,1),(17,1),(19,1)],3,[(2,3),(5087,1)],2,[(2,1),(3,2),(7,1),(17,1)])
]

private lemma c26 (n : ℕ) (l0 : 2212 ≤ n) (r0 : n < 2262) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2212 ch26 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch26] using r0)

private def ch27 : List Row := [
  (9,[(2,1),(3,3),(13,1),(29,1)],2,[(2,2),(7,1),(727,1)],11,[(2,1),(3,3),(13,1)]),
  (54,[(2,1),(3,3),(31,1),(73,1)],3,[(2,3),(5,2),(13,1)],2,[(2,1),(3,3),(31,1)]),
  (153,[(2,3),(3,2),(17,1),(283,1)],13,[(2,1),(5,1),(11,1),(47,1)],5,[(2,3),(3,2),(17,1)]),
  (28,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (63,[(2,1),(3,2),(7,1),(11,1),(103,1)],2,[(2,2),(89,1),(401,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(2267,1)],2,[(2,1),(1428209,1)],2,[(2,2),(3,2),(5,1),(7,1),(2267,1)]),
  (1,[(2,2),(3,4),(7,1)],2,[(2,1),(11,1),(103,1)],2,[(2,2),(3,4)]),
  (1050,[(2,1),(3,1),(5,2),(7,1),(2269,1)],3,[(2,4),(17,1),(19,1)],13,[(2,1),(3,1),(5,2),(7,1),(2269,1)]),
  (48,[(2,5),(3,1),(5,1),(227,1)],11,[(2,1),(157,1),(347,1)],7,[(2,5),(3,1),(5,1)]),
  (290,[(2,1),(3,1),(5,1),(29,1),(757,1)],3,[(2,2),(7,1),(43,1)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (21,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (1890,[(2,1),(3,3),(5,1),(7,1),(2273,1)],3,[(2,5),(17,1),(53,1)],3,[(2,1),(3,3),(5,1),(7,1),(2273,1)]),
  (58,[(2,2),(3,1),(29,1),(379,1)],6,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(29,1),(379,1)]),
  (48,[(2,4),(3,1),(5,2),(7,1),(13,1)],19,[(2,1),(71,1),(769,1)],17,[(2,4),(3,1),(5,2)]),
  (117,[(2,2),(3,2),(13,1),(569,1)],6,[(2,1),(5,1),(31,1),(859,1)],2,[(2,2),(3,2),(13,1),(569,1)]),
  (36,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (36,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (78,[(2,1),(3,1),(13,1),(43,1),(53,1)],6,[(2,5),(5,1),(11,1)],2,[(2,1),(3,1),(13,1),(43,1)]),
  (6,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (1032,[(2,3),(3,1),(43,1),(2281,1)],29,[(2,1),(5,1),(17,1),(61,1)],5,[(2,3),(3,1),(43,1),(2281,1)]),
  (6,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (100,[(2,2),(3,1),(5,2),(761,1)],2,[(2,1),(7,1),(23,1),(709,1)],6,[(2,2),(3,1),(5,2),(761,1)]),
  (117,[(2,2),(3,2),(13,1),(571,1)],2,[(2,1),(53,1),(2521,1)],6,[(2,2),(3,2),(13,1),(571,1)]),
  (102,[(2,1),(3,1),(5,1),(17,1),(457,1)],2,[(2,2),(11,1),(5297,1)],6,[(2,1),(3,1),(5,1),(17,1)]),
  (8,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (1296,[(2,4),(3,4),(2287,1)],7,[(2,1),(5,2),(11,1),(17,1)],5,[(2,4),(3,4),(2287,1)]),
  (51,[(2,4),(3,1),(11,1),(13,1),(17,1)],5,[(2,1),(41,1),(1423,1)],7,[(2,4),(3,1),(11,1)]),
  (8,[(2,3),(3,1),(7,1),(109,1)],13,[(2,1),(5,1),(1831,1)],10,[(2,3),(3,1),(7,1)]),
  (12,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (42,[(2,1),(3,1),(7,1),(29,1),(79,1)],2,[(2,2),(5,1),(17,1)],5,[(2,1),(3,1),(7,1),(29,1)]),
  (50,[(2,3),(3,1),(5,2),(191,1)],7,[(2,1),(11,1),(5209,1)],19,[(2,3),(3,1),(5,2)]),
  (1254,[(2,1),(3,1),(11,1),(19,1),(2293,1)],2,[(2,2),(5,1),(109,1)],5,[(2,1),(3,1),(11,1),(19,1),(2293,1)]),
  (30,[(2,2),(3,1),(5,1),(31,1),(37,1)],2,[(2,1),(19,1),(1811,1)],14,[(2,2),(3,1),(5,1),(31,1)]),
  (12,[(2,2),(3,4),(5,1),(17,1)],2,[(2,1),(7,2),(281,1)],7,[(2,2),(3,4)]),
  (72,[(2,6),(3,2),(7,1),(41,1)],19,[(2,1),(5,1),(61,1)],5,[(2,6),(3,2)]),
  (1410,[(2,1),(3,1),(5,1),(47,1),(2297,1)],3,[(2,4),(13,1),(23,1)],2,[(2,1),(3,1),(5,1),(47,1),(2297,1)]),
  (36,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (90,[(2,1),(3,2),(5,1),(11,2),(19,1)],2,[(2,2),(13,1),(23,1)],3,[(2,1),(3,2),(5,1),(11,2)]),
  (15,[(2,2),(3,1),(5,3),(23,1)],2,[(2,1),(47,1),(367,1)],7,[(2,2),(3,1),(5,3)]),
  (188,[(2,2),(3,1),(13,1),(47,1),(59,1)],2,[(2,1),(7,1),(11,1),(53,2)],2,[(2,2),(3,1),(13,1),(47,1)]),
  (276,[(2,3),(3,1),(23,1),(1151,1)],17,[(2,1),(5,2),(97,1)],7,[(2,3),(3,1),(23,1),(1151,1)]),
  (60,[(2,2),(3,1),(5,1),(7,2),(47,1)],2,[(2,1),(59,1),(1171,1)],2,[(2,2),(3,1),(5,1),(7,2)]),
  (47,[(2,8),(3,2),(47,1)],5,[(2,1),(29,1),(1867,1)],7,[(2,8),(3,2)]),
  (456,[(2,3),(3,1),(5,1),(19,1),(461,1)],7,[(2,1),(7,1),(193,1)],7,[(2,3),(3,1),(5,1),(19,1)]),
  (270,[(2,2),(3,3),(5,1),(1153,1)],2,[(2,1),(193,1),(1613,1)],10,[(2,2),(3,3),(5,1),(1153,1)]),
  (116,[(2,2),(3,1),(29,1),(769,1)],2,[(2,1),(5,1),(7,1),(3823,1)],2,[(2,2),(3,1),(29,1),(769,1)]),
  (90,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (1080,[(2,3),(3,3),(5,1),(2309,1)],7,[(2,1),(463,1),(2693,1)],7,[(2,3),(3,3),(5,1),(2309,1)]),
  (1,[(2,1),(3,1),(5,1),(7,1),(11,1)],2,[(2,2),(577,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (1482,[(2,1),(3,1),(13,1),(19,1),(2311,1)],3,[(2,2),(5,2),(29,1)],3,[(2,1),(3,1),(13,1),(19,1),(2311,1)])
]

private lemma c27 (n : ℕ) (l0 : 2262 ≤ n) (r0 : n < 2312) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2262 ch27 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch27] using r0)

private def ch28 : List Row := [
  (9,[(2,3),(3,2),(17,2)],5,[(2,1),(101,1)],7,[(2,3),(3,2),(17,2)]),
  (36,[(2,2),(3,4),(257,1)],2,[(2,1),(17,1),(31,1)],2,[(2,2),(3,4)]),
  (153,[(2,1),(3,2),(13,1),(17,1),(89,1)],3,[(2,3),(5,1),(53,1)],3,[(2,1),(3,2),(13,1),(17,1)]),
  (114,[(2,1),(3,1),(5,1),(19,1),(463,1)],2,[(2,2),(17,1),(3881,1)],17,[(2,1),(3,1),(5,1),(19,1)]),
  (12,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (54,[(2,1),(3,3),(7,1),(331,1)],2,[(2,2),(31,1),(1009,1)],11,[(2,1),(3,3),(7,1)]),
  (21,[(2,1),(3,1),(7,1),(19,1),(61,1)],2,[(2,2),(43,1),(283,1)],3,[(2,1),(3,1),(7,1),(19,1)]),
  (350,[(2,1),(3,1),(5,2),(7,1),(773,1)],3,[(2,7),(17,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (3,[(2,4),(3,1),(5,1),(29,1)],7,[(2,1),(7,2)],13,[(2,4),(3,1),(5,1)]),
  (162,[(2,1),(3,4),(11,1),(211,1)],3,[(2,6),(5,3)],14,[(2,1),(3,4),(11,1)]),
  (6,[(2,2),(3,4),(43,1)],2,[(2,1),(5,1),(7,1),(199,1)],2,[(2,2),(3,4)]),
  (96,[(2,5),(3,1),(23,1),(101,1)],5,[(2,1),(7,1),(17,1),(937,1)],7,[(2,5),(3,1),(23,1)]),
  (42,[(2,3),(3,1),(7,2),(83,1)],5,[(2,1),(37,1),(1319,1)],17,[(2,3),(3,1),(7,2)]),
  (2,[(2,1),(3,1),(5,2),(31,1)],3,[(2,3),(7,1),(83,1)],3,[(2,1),(3,1),(5,2)]),
  (513,[(2,1),(3,3),(19,1),(1163,1)],2,[(2,2),(11,1),(47,1)],3,[(2,1),(3,3),(19,1),(1163,1)]),
  (204,[(2,2),(3,1),(13,1),(17,1),(179,1)],2,[(2,1),(71,1),(3343,1)],2,[(2,2),(3,1),(13,1),(17,1)]),
  (34,[(2,4),(3,1),(17,1),(97,1)],13,[(2,1),(5,2),(1583,1)],10,[(2,4),(3,1),(17,1)]),
  (408,[(2,3),(3,1),(17,2),(137,1)],7,[(2,1),(5,1),(167,1)],5,[(2,3),(3,1),(17,2)]),
  (42,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (18,[(2,1),(3,4),(7,1),(37,1)],2,[(2,2),(17,1),(617,1)],6,[(2,1),(3,4),(7,1)]),
  (54,[(2,3),(3,3),(11,1),(53,1)],5,[(2,1),(79,1),(797,1)],7,[(2,3),(3,3),(11,1)]),
  (1674,[(2,1),(3,3),(31,1),(2333,1)],3,[(2,5),(5,1),(7,1),(11,1)],2,[(2,1),(3,3),(31,1),(2333,1)]),
  (77,[(2,1),(3,1),(7,1),(11,1),(389,1)],2,[(2,2),(179,1)],6,[(2,1),(3,1),(7,1),(11,1)]),
  (36,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (117,[(2,5),(3,2),(13,1),(73,1)],11,[(2,1),(5,1),(151,1)],7,[(2,5),(3,2),(13,1)]),
  (10,[(2,1),(3,1),(5,1),(19,1),(41,1)],3,[(2,3),(23,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (99,[(2,1),(3,2),(7,1),(11,1),(167,1)],2,[(2,2),(5,1),(71,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (1452,[(2,2),(3,1),(11,2),(2339,1)],2,[(2,1),(17,1),(23,1),(43,1)],2,[(2,2),(3,1),(11,2),(2339,1)]),
  (1,[(2,2),(3,2),(5,1),(13,1)],2,[(2,1),(7,1),(167,1)],7,[(2,2),(3,2),(5,1)]),
  (1110,[(2,1),(3,1),(5,1),(37,1),(2341,1)],2,[(2,2),(11,1),(73,1)],3,[(2,1),(3,1),(5,1),(37,1),(2341,1)]),
  (636,[(2,3),(3,1),(53,1),(1171,1)],7,[(2,1),(5,1),(11,2),(1231,1)],5,[(2,3),(3,1),(53,1)]),
  (14,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (138,[(2,4),(3,1),(23,1),(293,1)],13,[(2,1),(5,1),(7,1),(4621,1)],5,[(2,4),(3,1),(23,1)]),
  (90,[(2,1),(3,2),(5,2),(7,1),(67,1)],3,[(2,3),(23,1),(31,1)],3,[(2,1),(3,2),(5,2),(7,1)]),
  (30,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (840,[(2,3),(3,1),(5,1),(7,1),(2347,1)],11,[(2,1),(19,1),(29,1),(1789,1)],11,[(2,3),(3,1),(5,1),(7,1),(2347,1)]),
  (396,[(2,4),(3,2),(11,1),(587,1)],5,[(2,1),(101,1),(4603,1)],7,[(2,4),(3,2),(11,1)]),
  (18,[(2,1),(3,6),(29,1)],11,[(2,3),(5,1),(7,1)],2,[(2,1),(3,6)]),
  (51,[(2,1),(3,1),(5,2),(17,1),(47,1)],3,[(2,3),(71,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (1512,[(2,3),(3,3),(7,1),(2351,1)],17,[(2,1),(5,1),(19,1),(53,1)],10,[(2,3),(3,3),(7,1),(2351,1)]),
  (15,[(2,4),(3,2),(5,1),(7,2)],29,[(2,1),(31,1),(569,1)],23,[(2,4),(3,2),(5,1)]),
  (126,[(2,1),(3,2),(7,1),(13,1),(181,1)],2,[(2,2),(19,1),(47,1)],3,[(2,1),(3,2),(7,1),(13,1)]),
  (30,[(2,2),(3,1),(5,1),(11,1),(107,1)],2,[(2,1),(17,1),(31,1)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (4,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (18,[(2,3),(3,2),(19,1),(31,1)],5,[(2,1),(7,1),(13,1),(233,1)],14,[(2,3),(3,2),(19,1)]),
  (720,[(2,4),(3,2),(5,1),(2357,1)],7,[(2,1),(7,1),(43,1),(2819,1)],21,[(2,4),(3,2),(5,1),(2357,1)]),
  (4,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (138,[(2,1),(3,1),(7,1),(23,1),(337,1)],2,[(2,2),(5,1),(41,1)],6,[(2,1),(3,1),(7,1),(23,1)]),
  (114,[(2,4),(3,1),(5,1),(19,1),(59,1)],7,[(2,1),(7,1),(11,1),(1747,1)],13,[(2,4),(3,1),(5,1),(19,1)]),
  (198,[(2,1),(3,3),(11,1),(787,1)],2,[(2,2),(19,1),(6151,1)],6,[(2,1),(3,3),(11,1),(787,1)])
]

private lemma c28 (n : ℕ) (l0 : 2312 ≤ n) (r0 : n < 2362) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2312 ch28 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch28] using r0)

private def ch29 : List Row := [
  (234,[(2,2),(3,2),(13,1),(1181,1)],2,[(2,1),(7,1),(11,1),(37,1)],6,[(2,2),(3,2),(13,1),(1181,1)]),
  (24,[(2,3),(3,1),(17,1),(139,1)],7,[(2,1),(5,1),(53,1)],5,[(2,3),(3,1),(17,1)]),
  (8,[(2,5),(3,1),(197,1)],14,[(2,1),(5,1),(31,1)],7,[(2,5),(3,1),(197,1)]),
  (18,[(2,1),(3,2),(5,1),(11,1),(43,1)],3,[(2,3),(17,1),(313,1)],2,[(2,1),(3,2),(5,1),(11,1)]),
  (30,[(2,2),(3,1),(5,1),(7,1),(13,2)],2,[(2,1),(23,1),(1543,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (44,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (105,[(2,6),(3,1),(5,1),(7,1),(37,1)],17,[(2,1),(13,1),(73,1)],22,[(2,6),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(23,1),(103,1)],3,[(2,4),(5,1),(13,1)],2,[(2,1),(3,2),(23,1)]),
  (14,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (912,[(2,4),(3,1),(19,1),(2371,1)],7,[(2,1),(5,2),(59,1)],10,[(2,4),(3,1),(19,1),(2371,1)]),
  (345,[(2,2),(3,1),(5,1),(23,1),(593,1)],2,[(2,1),(31,1),(67,1)],2,[(2,2),(3,1),(5,1),(23,1)]),
  (34,[(2,1),(3,1),(7,1),(17,1),(113,1)],3,[(2,3),(5,1),(2017,1)],3,[(2,1),(3,1),(7,1),(17,1)]),
  (348,[(2,3),(3,1),(29,1),(1187,1)],7,[(2,1),(5,2),(13,1),(31,1)],7,[(2,3),(3,1),(29,1),(1187,1)]),
  (6,[(2,1),(3,1),(5,3),(19,1)],3,[(2,3),(13,1),(137,1)],3,[(2,1),(3,1),(5,3)]),
  (3,[(2,3),(3,4),(11,1)],5,[(2,1),(7,1),(509,1)],7,[(2,3),(3,4)]),
  (1404,[(2,2),(3,3),(13,1),(2377,1)],2,[(2,1),(7,1),(127,1),(1877,1)],7,[(2,2),(3,3),(13,1),(2377,1)]),
  (21,[(2,1),(3,1),(7,1),(29,1),(41,1)],3,[(2,4),(3121,1)],7,[(2,1),(3,1),(7,1),(29,1)]),
  (12,[(2,2),(3,2),(13,1),(61,1)],2,[(2,1),(7,1),(2039,1)],2,[(2,2),(3,2),(13,1)]),
  (33,[(2,2),(3,1),(5,1),(7,1),(11,1),(17,1)],2,[(2,1),(107,1),(367,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (1188,[(2,2),(3,3),(11,1),(2381,1)],2,[(2,1),(31,1),(43,1)],2,[(2,2),(3,3),(11,1),(2381,1)]),
  (50,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (1656,[(2,3),(3,2),(23,1),(2383,1)],5,[(2,1),(859,1),(2297,1)],7,[(2,3),(3,2),(23,1),(2383,1)]),
  (153,[(2,4),(3,2),(17,1),(149,1)],7,[(2,1),(5,3),(1459,1)],5,[(2,4),(3,2),(17,1)]),
  (12,[(2,2),(3,3),(5,1),(53,1)],2,[(2,1),(41,1),(349,1)],13,[(2,2),(3,3),(5,1)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(1193,1)],2,[(2,2),(37,1),(4111,1)],12,[(2,1),(3,1),(5,1),(17,1),(1193,1)]),
  (6,[(2,1),(3,1),(7,1),(11,1),(31,1)],3,[(2,4),(5,1),(179,1)],2,[(2,1),(3,1),(7,1),(11,1)]),
  (9,[(2,2),(3,3),(199,1)],2,[(2,1),(5,1),(7,1),(307,1)],2,[(2,2),(3,3),(199,1)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(2389,1)],7,[(2,1),(839,1),(2221,1)],11,[(2,3),(3,1),(5,1),(13,1),(2389,1)]),
  (105,[(2,1),(3,1),(5,2),(7,1),(239,1)],2,[(2,2),(43,1),(1459,1)],6,[(2,1),(3,1),(5,2),(7,1)]),
  (130,[(2,1),(3,1),(5,1),(13,1),(797,1)],2,[(2,2),(7,1),(17,1),(653,1)],3,[(2,1),(3,1),(5,1),(13,1),(797,1)]),
  (36,[(2,5),(3,2),(13,1),(23,1)],11,[(2,1),(5,1),(79,1)],5,[(2,5),(3,2),(13,1)]),
  (1176,[(2,3),(3,1),(7,2),(2393,1)],5,[(2,1),(19,1),(103,1)],11,[(2,3),(3,1),(7,2),(2393,1)]),
  (2,[(2,2),(3,2),(7,1),(19,1)],2,[(2,1),(2393,1)],2,[(2,2),(3,2),(7,1)]),
  (72,[(2,3),(3,2),(5,1),(479,1)],7,[(2,1),(7,1),(109,1)],17,[(2,3),(3,2),(5,1),(479,1)]),
  (252,[(2,4),(3,2),(7,1),(599,1)],11,[(2,1),(5,1),(11,2)],5,[(2,4),(3,2),(7,1)]),
  (24,[(2,3),(3,2),(17,1),(47,1)],5,[(2,1),(7,2),(587,1)],7,[(2,3),(3,2),(17,1)]),
  (60,[(2,3),(3,1),(5,1),(11,1),(109,1)],7,[(2,1),(7,1),(43,1)],7,[(2,3),(3,1),(5,1),(11,1)]),
  (1680,[(2,4),(3,1),(5,1),(7,1),(2399,1)],13,[(2,1),(19,1),(67,1)],17,[(2,4),(3,1),(5,1),(7,1),(2399,1)]),
  (2,[(2,6),(3,1),(5,2)],7,[(2,1),(2399,1)],7,[(2,6),(3,1)]),
  (138,[(2,1),(3,1),(7,4),(23,1)],3,[(2,3),(83,1)],2,[(2,1),(3,1),(7,4)]),
  (450,[(2,2),(3,2),(5,2),(1201,1)],2,[(2,1),(7,1),(13,1),(5939,1)],2,[(2,2),(3,2),(5,2),(1201,1)]),
  (16,[(2,4),(3,3),(89,1)],5,[(2,1),(47,1),(409,1)],13,[(2,4),(3,3)]),
  (270,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (396,[(2,2),(3,2),(5,1),(11,1),(13,1),(37,1)],2,[(2,1),(7,1),(59,1),(1153,1)],6,[(2,2),(3,2),(5,1),(11,1)]),
  (33,[(2,1),(3,2),(11,1),(401,1)],2,[(2,2),(23,1),(863,1)],3,[(2,1),(3,2),(11,1),(401,1)]),
  (180,[(2,2),(3,2),(5,1),(29,1),(83,1)],2,[(2,1),(7,2),(4421,1)],10,[(2,2),(3,2),(5,1),(29,1)]),
  (6,[(2,4),(3,1),(7,1),(43,1)],5,[(2,1),(31,1),(233,1)],22,[(2,4),(3,1),(7,1)]),
  (30,[(2,1),(3,2),(5,1),(11,1),(73,1)],3,[(2,2),(7,1),(29,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (75,[(2,1),(3,1),(5,3),(241,1)],2,[(2,2),(73,1),(619,1)],3,[(2,1),(3,1),(5,3)]),
  (1452,[(2,2),(3,1),(11,2),(2411,1)],2,[(2,1),(5,1),(7,1),(13,1),(3847,1)],2,[(2,2),(3,1),(11,2),(2411,1)])
]

private lemma c29 (n : ℕ) (l0 : 2362 ≤ n) (r0 : n < 2412) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2362 ch29 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch29] using r0)

private def ch30 : List Row := [
  (34,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (204,[(2,2),(3,1),(17,1),(19,1),(127,1)],2,[(2,1),(5,3),(11,1)],5,[(2,2),(3,1),(17,1),(19,1)]),
  (63,[(2,1),(3,2),(7,1),(17,1),(71,1)],3,[(2,4),(5,1),(1901,1)],3,[(2,1),(3,2),(7,1),(17,1)]),
  (14,[(2,1),(3,1),(5,1),(7,2),(23,1)],3,[(2,4),(2113,1)],15,[(2,1),(3,1),(5,1),(7,2)]),
  (207,[(2,4),(3,2),(23,1),(151,1)],17,[(2,1),(5,1),(13,1),(3847,1)],7,[(2,4),(3,2),(23,1)]),
  (1770,[(2,1),(3,1),(5,1),(59,1),(2417,1)],3,[(2,3),(37,1),(97,1)],2,[(2,1),(3,1),(5,1),(59,1),(2417,1)]),
  (10,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (1218,[(2,1),(3,1),(7,1),(29,1),(41,1),(59,1)],2,[(2,2),(5,1),(179,1)],7,[(2,1),(3,1),(7,1),(29,1),(41,1)]),
  (36,[(2,4),(3,2),(5,1),(11,2)],7,[(2,1),(43,1),(1013,1)],7,[(2,4),(3,2),(5,1)]),
  (18,[(2,1),(3,4),(269,1)],3,[(2,3),(13,1),(419,1)],2,[(2,1),(3,4),(269,1)]),
  (69,[(2,1),(3,1),(7,1),(23,1),(173,1)],2,[(2,2),(41,1),(1019,1)],3,[(2,1),(3,1),(7,1),(23,1)]),
  (1710,[(2,1),(3,2),(5,1),(19,1),(2423,1)],3,[(2,5),(7,1),(53,1)],2,[(2,1),(3,2),(5,1),(19,1),(2423,1)]),
  (13,[(2,3),(3,1),(13,1),(101,1)],7,[(2,1),(5,1),(23,1)],7,[(2,3),(3,1),(13,1)]),
  (6,[(2,1),(3,1),(5,2),(97,1)],2,[(2,2),(3637,1)],3,[(2,1),(3,1),(5,2)]),
  (357,[(2,1),(3,1),(7,1),(17,1),(1213,1)],3,[(2,5),(5,1),(5413,1)],7,[(2,1),(3,1),(7,1),(17,1),(1213,1)]),
  (266,[(2,1),(3,1),(7,1),(19,1),(809,1)],2,[(2,2),(5,1),(13,2)],3,[(2,1),(3,1),(7,1),(19,1),(809,1)]),
  (60,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (330,[(2,1),(3,1),(5,1),(7,1),(11,1),(347,1)],3,[(2,5),(37,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (4,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (42,[(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)],2,[(2,2),(5,2),(1021,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (6,[(2,8),(3,1),(19,1)],11,[(2,1),(5,1),(1459,1)],5,[(2,8)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(811,1)],3,[(2,3),(5,1),(17,1)],2,[(2,1),(3,1),(7,1),(11,1),(811,1)]),
  (357,[(2,1),(3,1),(7,1),(17,1),(1217,1)],3,[(2,3),(47,1),(2311,1)],3,[(2,1),(3,1),(7,1),(17,1),(1217,1)]),
  (138,[(2,1),(3,1),(5,1),(23,1),(487,1)],3,[(2,2),(7,1),(11,1),(1091,1)],15,[(2,1),(3,1),(5,1),(23,1)]),
  (3,[(2,2),(3,2),(7,1),(29,1)],2,[(2,1),(13,1),(281,1)],6,[(2,2),(3,2),(7,1)]),
  (1500,[(2,2),(3,1),(5,3),(2437,1)],2,[(2,1),(7,2),(11,1),(3391,1)],10,[(2,2),(3,1),(5,3),(2437,1)]),
  (6,[(2,2),(3,1),(23,1),(53,1)],2,[(2,1),(71,1)],2,[(2,2),(3,1),(23,1)]),
  (20,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (21,[(2,3),(3,1),(5,1),(7,1),(61,1)],23,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(5,1),(7,1)]),
  (1230,[(2,1),(3,1),(5,1),(41,1),(2441,1)],2,[(2,2),(11,1),(13,1),(29,1)],3,[(2,1),(3,1),(5,1),(41,1),(2441,1)]),
  (4,[(2,3),(3,1),(11,1),(37,1)],5,[(2,1),(19,1),(257,1)],13,[(2,3),(3,1),(11,1)]),
  (96,[(2,5),(3,1),(7,1),(349,1)],5,[(2,1),(149,1),(787,1)],17,[(2,5),(3,1),(7,1)]),
  (3,[(2,2),(3,1),(13,1),(47,1)],2,[(2,1),(5,1),(733,1)],6,[(2,2),(3,1),(13,1)]),
  (76,[(2,2),(3,1),(5,1),(19,1),(163,1)],2,[(2,1),(53,1),(1753,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (252,[(2,3),(3,2),(7,1),(1223,1)],17,[(2,1),(5,1),(53,1),(1163,1)],10,[(2,3),(3,2),(7,1),(1223,1)]),
  (2040,[(2,3),(3,1),(5,1),(17,1),(2447,1)],7,[(2,1),(397,1),(6287,1)],21,[(2,3),(3,1),(5,1),(17,1),(2447,1)]),
  (5,[(2,4),(3,2),(5,1),(17,1)],13,[(2,1),(29,1),(211,1)],7,[(2,4),(3,2)]),
  (72,[(2,3),(3,2),(31,1),(79,1)],5,[(2,1),(131,1),(673,1)],14,[(2,3),(3,2),(31,1)]),
  (3,[(2,1),(3,1),(5,2),(7,2)],2,[(2,2),(11,1),(167,1)],6,[(2,1),(3,1),(5,2)]),
  (68,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (180,[(2,4),(3,2),(5,1),(613,1)],7,[(2,1),(73,1),(3023,1)],11,[(2,4),(3,2),(5,1)]),
  (456,[(2,3),(3,1),(11,1),(19,1),(223,1)],5,[(2,1),(17,1),(167,1)],41,[(2,3),(3,1),(11,1),(19,1)]),
  (38,[(2,2),(3,1),(19,1),(409,1)],2,[(2,1),(5,3),(373,1)],2,[(2,2),(3,1),(19,1),(409,1)]),
  (48,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (30,[(2,4),(3,1),(5,1),(307,1)],14,[(2,1),(11,1),(17,1)],14,[(2,4),(3,1),(5,1),(307,1)]),
  (44,[(2,2),(3,3),(7,1),(11,1),(13,1)],2,[(2,1),(191,1)],2,[(2,2),(3,3),(7,1)]),
  (270,[(2,2),(3,3),(5,1),(1229,1)],2,[(2,1),(167,1),(1987,1)],2,[(2,2),(3,3),(5,1),(1229,1)]),
  (2340,[(2,2),(3,2),(5,1),(13,1),(2459,1)],2,[(2,1),(17,1),(83,1)],2,[(2,2),(3,2),(5,1),(13,1),(2459,1)]),
  (11,[(2,2),(3,1),(5,1),(11,1),(41,1)],2,[(2,1),(83,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (462,[(2,1),(3,1),(7,1),(11,1),(23,1),(107,1)],3,[(2,2),(5,1),(13,1),(4373,1)],5,[(2,1),(3,1),(7,1),(11,1),(23,1)])
]

private lemma c30 (n : ℕ) (l0 : 2412 ≤ n) (r0 : n < 2462) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2412 ch30 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch30] using r0)

private def ch31 : List Row := [
  (285,[(2,1),(3,1),(5,1),(19,1),(1231,1)],2,[(2,2),(11,1),(37,1)],3,[(2,1),(3,1),(5,1),(19,1),(1231,1)]),
  (116,[(2,2),(3,1),(29,1),(821,1)],2,[(2,1),(23,1),(6211,1)],2,[(2,2),(3,1),(29,1),(821,1)]),
  (300,[(2,7),(3,1),(5,2),(7,1),(11,1)],13,[(2,1),(61,1),(73,1)],26,[(2,7),(3,1),(5,2)]),
  (102,[(2,1),(3,1),(5,1),(17,2),(29,1)],2,[(2,2),(239,1)],3,[(2,1),(3,1),(5,1),(17,2)]),
  (13,[(2,1),(3,2),(13,1),(137,1)],3,[(2,3),(4007,1)],2,[(2,1),(3,2),(13,1)]),
  (1176,[(2,3),(3,1),(7,2),(2467,1)],17,[(2,1),(5,1),(290119,1)],5,[(2,3),(3,1),(7,2),(2467,1)]),
  (165,[(2,2),(3,1),(5,1),(11,1),(617,1)],2,[(2,1),(7,1),(17,1),(29,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (128,[(2,7),(3,1),(823,1)],14,[(2,1),(5,1),(11,1),(13,2)],5,[(2,7),(3,1),(823,1)]),
  (84,[(2,3),(3,1),(5,1),(7,1),(13,1),(19,1)],17,[(2,1),(227,1),(457,1)],31,[(2,3),(3,1),(5,1),(7,1)]),
  (318,[(2,1),(3,1),(7,1),(53,1),(353,1)],3,[(2,4),(67,1)],2,[(2,1),(3,1),(7,1),(53,1)]),
  (30,[(2,4),(3,2),(5,1),(103,1)],13,[(2,1),(7,1),(5297,1)],7,[(2,4),(3,2),(5,1)]),
  (1254,[(2,1),(3,1),(11,1),(19,1),(2473,1)],2,[(2,2),(5,1),(7,1),(17,1)],3,[(2,1),(3,1),(11,1),(19,1),(2473,1)]),
  (333,[(2,1),(3,2),(37,1),(1237,1)],3,[(2,5),(5,1),(19,1)],2,[(2,1),(3,2),(37,1),(1237,1)]),
  (14,[(2,1),(3,2),(5,2),(7,1),(11,1)],3,[(2,3),(61,1)],2,[(2,1),(3,2),(5,2)]),
  (90,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (924,[(2,2),(3,1),(7,1),(11,1),(2477,1)],2,[(2,1),(37,1),(157,1)],2,[(2,2),(3,1),(7,1),(11,1),(2477,1)]),
  (24,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (18,[(2,1),(3,2),(37,1),(67,1)],2,[(2,2),(5,1),(23,1)],5,[(2,1),(3,2),(37,1)]),
  (15,[(2,4),(3,1),(5,2),(31,1)],7,[(2,1),(7,1),(2657,1)],7,[(2,4),(3,1),(5,2)]),
  (190,[(2,1),(3,1),(5,1),(19,1),(827,1)],2,[(2,2),(191,1)],12,[(2,1),(3,1),(5,1),(19,1),(827,1)]),
  (39,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (204,[(2,2),(3,1),(13,1),(17,1),(191,1)],2,[(2,1),(5,1),(37,3)],7,[(2,2),(3,1),(13,1),(17,1)]),
  (2,[(2,3),(3,3),(23,1)],5,[(2,1),(13,1),(191,1)],11,[(2,3),(3,3)]),
  (60,[(2,2),(3,1),(5,2),(7,1),(71,1)],2,[(2,1),(127,1),(587,1)],6,[(2,2),(3,1),(5,2),(7,1)]),
  (3,[(2,1),(3,1),(11,1),(113,1)],3,[(2,5),(233,1)],2,[(2,1),(3,1),(11,1),(113,1)]),
  (156,[(2,2),(3,2),(13,1),(829,1)],6,[(2,1),(5,1),(11,1),(3527,1)],15,[(2,2),(3,2),(13,1),(829,1)]),
  (315,[(2,3),(3,2),(5,1),(7,1),(311,1)],19,[(2,1),(13,1),(43,1)],37,[(2,3),(3,2),(5,1),(7,1)]),
  (120,[(2,3),(3,1),(5,1),(19,1),(131,1)],17,[(2,1),(23,1),(43,1)],28,[(2,3),(3,1),(5,1),(19,1)]),
  (13,[(2,1),(3,1),(5,1),(13,1),(83,1)],6,[(2,4),(7,1),(17,2)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (192,[(2,6),(3,1),(47,1),(53,1)],17,[(2,1),(5,1),(13,2)],5,[(2,6),(3,1),(47,1)]),
  (96,[(2,7),(3,1),(7,1),(89,1)],11,[(2,1),(5,1),(47,1),(509,1)],5,[(2,7),(3,1),(7,1)]),
  (40,[(2,3),(3,2),(5,1),(277,1)],7,[(2,1),(73,1),(683,1)],11,[(2,3),(3,2),(5,1)]),
  (132,[(2,3),(3,1),(11,1),(29,1),(43,1)],5,[(2,1),(241,1),(683,1)],14,[(2,3),(3,1),(11,1),(29,1)]),
  (102,[(2,1),(3,1),(5,1),(17,1),(499,1)],3,[(2,3),(13,1),(2447,1)],12,[(2,1),(3,1),(5,1),(17,1)]),
  (3,[(2,6),(3,2),(13,1)],5,[(2,1),(19,1),(197,1)],7,[(2,6),(3,2)]),
  (54,[(2,1),(3,3),(11,1),(227,1)],2,[(2,2),(13,1),(2593,1)],3,[(2,1),(3,3),(11,1)]),
  (429,[(2,1),(3,1),(11,1),(13,1),(1249,1)],3,[(2,3),(5,1),(73,1)],2,[(2,1),(3,1),(11,1),(13,1),(1249,1)]),
  (8,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (39,[(2,2),(3,1),(5,4),(13,1)],2,[(2,1),(29,1),(41,2)],7,[(2,2),(3,1),(5,4)]),
  (48,[(2,4),(3,1),(41,1),(61,1)],5,[(2,1),(193,1)],7,[(2,4),(3,1),(41,1)]),
  (4,[(2,3),(3,2),(139,1)],5,[(2,1),(5003,1)],11,[(2,3),(3,2),(139,1)]),
  (1656,[(2,3),(3,2),(23,1),(2503,1)],5,[(2,1),(7,1),(107,1),(2767,1)],7,[(2,3),(3,2),(23,1),(2503,1)]),
  (72,[(2,6),(3,2),(313,1)],5,[(2,1),(109,1),(827,1)],11,[(2,6),(3,2)]),
  (38,[(2,1),(3,1),(5,1),(19,1),(167,1)],2,[(2,2),(53,1),(449,1)],13,[(2,1),(3,1),(5,1),(19,1)]),
  (42,[(2,2),(3,1),(7,2),(179,1)],2,[(2,1),(5,3),(421,1)],6,[(2,2),(3,1),(7,2)]),
  (24,[(2,3),(3,1),(23,1),(109,1)],5,[(2,1),(67,1),(449,1)],11,[(2,3),(3,1),(23,1)]),
  (5,[(2,2),(3,1),(5,1),(11,1),(19,1)],2,[(2,1),(6269,1)],14,[(2,2),(3,1),(5,1),(11,1)]),
  (102,[(2,1),(3,1),(13,1),(17,1),(193,1)],2,[(2,2),(137,1)],3,[(2,1),(3,1),(13,1),(17,1)]),
  (18,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (2,[(2,1),(3,4),(31,1)],3,[(2,2),(5,1),(251,1)],3,[(2,1),(3,4)])
]

private lemma c31 (n : ℕ) (l0 : 2462 ≤ n) (r0 : n < 2512) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2462 ch31 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch31] using r0)

private def ch32 : List Row := [
  (51,[(2,4),(3,1),(17,1),(157,1)],7,[(2,1),(5,1),(23,1),(557,1)],10,[(2,4),(3,1),(17,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(359,1)],2,[(2,2),(47,1),(401,1)],3,[(2,1),(3,1),(5,1),(7,1),(359,1)]),
  (32,[(2,6),(3,1),(419,1)],5,[(2,1),(19,1),(29,1)],7,[(2,6),(3,1),(419,1)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(503,1)],3,[(2,3),(7,1),(31,1)],14,[(2,1),(3,1),(5,1),(13,1),(503,1)]),
  (3,[(2,2),(3,1),(17,1),(37,1)],2,[(2,1),(7,3)],2,[(2,2),(3,1),(17,1)]),
  (130,[(2,1),(3,1),(5,1),(13,1),(839,1)],3,[(2,3),(7,1),(5843,1)],3,[(2,1),(3,1),(5,1),(13,1),(839,1)]),
  (300,[(2,3),(3,1),(5,2),(1259,1)],7,[(2,1),(7,1),(79,1)],14,[(2,3),(3,1),(5,2),(1259,1)]),
  (18,[(2,1),(3,2),(11,1),(229,1)],2,[(2,2),(5,1),(2267,1)],6,[(2,1),(3,2),(11,1),(229,1)]),
  (3,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (1272,[(2,3),(3,1),(53,1),(2521,1)],7,[(2,1),(5,1),(13,1),(17,1)],5,[(2,3),(3,1),(53,1),(2521,1)]),
  (9,[(2,1),(3,2),(13,1),(97,1)],3,[(2,3),(2837,1)],12,[(2,1),(3,2),(13,1)]),
  (4,[(2,2),(3,1),(29,2)],2,[(2,1),(5,1),(1009,1)],2,[(2,2),(3,1),(29,2)]),
  (147,[(2,2),(3,1),(7,2),(631,1)],2,[(2,1),(29,1),(6397,1)],18,[(2,2),(3,1),(7,2),(631,1)]),
  (114,[(2,1),(3,1),(5,2),(19,1),(101,1)],3,[(2,3),(11,1),(3271,1)],10,[(2,1),(3,1),(5,2),(19,1)]),
  (32,[(2,6),(3,1),(421,1)],7,[(2,1),(5,1),(59,1)],5,[(2,6),(3,1),(421,1)]),
  (66,[(2,1),(3,1),(7,1),(11,1),(19,2)],2,[(2,2),(5,1),(31,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (21,[(2,5),(3,1),(7,1),(79,1)],5,[(2,1),(11,1),(19,1)],31,[(2,5),(3,1),(7,1)]),
  (40,[(2,3),(3,2),(5,1),(281,1)],7,[(2,1),(37,1),(1367,1)],13,[(2,3),(3,2),(5,1)]),
  (3,[(2,1),(3,1),(5,1),(11,1),(23,1)],2,[(2,2),(7,1),(271,1)],6,[(2,1),(3,1),(5,1),(11,1)]),
  (1302,[(2,1),(3,1),(7,1),(31,1),(2531,1)],3,[(2,7),(5,1),(19,1)],2,[(2,1),(3,1),(7,1),(31,1),(2531,1)]),
  (14,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (30,[(2,1),(3,1),(5,1),(17,1),(149,1)],2,[(2,2),(11,2)],11,[(2,1),(3,1),(5,1),(17,1)]),
  (60,[(2,3),(3,1),(5,1),(7,1),(181,1)],19,[(2,1),(19,1),(4001,1)],11,[(2,3),(3,1),(5,1),(7,1)]),
  (4,[(2,2),(3,1),(5,1),(13,2)],2,[(2,1),(37,1),(137,1)],2,[(2,2),(3,1),(5,1),(13,2)]),
  (132,[(2,5),(3,1),(11,1),(317,1)],7,[(2,1),(5,3),(13,1)],10,[(2,5),(3,1),(11,1)]),
  (24,[(2,3),(3,1),(43,1),(59,1)],7,[(2,1),(7,1),(4349,1)],21,[(2,3),(3,1),(43,1)]),
  (11,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (1302,[(2,1),(3,1),(7,1),(31,1),(2539,1)],3,[(2,4),(307,1)],3,[(2,1),(3,1),(7,1),(31,1),(2539,1)]),
  (9,[(2,2),(3,2),(5,1),(127,1)],2,[(2,1),(11,1),(1039,1)],2,[(2,2),(3,2),(5,1)]),
  (10,[(2,1),(3,1),(5,1),(7,1),(11,2)],3,[(2,6),(397,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (30,[(2,2),(3,1),(5,1),(31,1),(41,1)],2,[(2,1),(7,1),(13,1),(419,1)],2,[(2,2),(3,1),(5,1),(31,1)]),
  (1794,[(2,1),(3,1),(13,1),(23,1),(2543,1)],3,[(2,2),(5,1),(11,1),(89,1)],3,[(2,1),(3,1),(13,1),(23,1),(2543,1)]),
  (13,[(2,4),(3,1),(13,1),(53,1)],11,[(2,1),(5,1),(3307,1)],5,[(2,4),(3,1),(13,1)]),
  (174,[(2,1),(3,1),(5,1),(29,1),(509,1)],2,[(2,2),(149,1),(743,1)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (48,[(2,5),(3,1),(19,1),(67,1)],7,[(2,1),(7,2),(29,1)],7,[(2,5),(3,1),(19,1)]),
  (44,[(2,2),(3,2),(11,1),(283,1)],2,[(2,1),(137,1),(409,1)],6,[(2,2),(3,2),(11,1)]),
  (24,[(2,5),(3,1),(7,2),(13,1)],31,[(2,1),(5,2),(1223,1)],10,[(2,5),(3,1),(7,2)]),
  (1428,[(2,2),(3,1),(7,1),(17,1),(2549,1)],2,[(2,1),(5,1),(239,1)],5,[(2,2),(3,1),(7,1),(17,1),(2549,1)]),
  (1,[(2,1),(3,1),(5,2),(17,1)],2,[(2,2),(7,2)],3,[(2,1),(3,1),(5,2)]),
  (1470,[(2,1),(3,1),(5,1),(7,2),(2551,1)],3,[(2,4),(223,1)],2,[(2,1),(3,1),(5,1),(7,2),(2551,1)]),
  (21,[(2,3),(3,1),(7,1),(11,1),(29,1)],13,[(2,1),(5,1),(23,1),(233,1)],5,[(2,3),(3,1),(7,1),(11,1)]),
  (16,[(2,4),(3,1),(23,1),(37,1)],5,[(2,1),(13,1),(1571,1)],11,[(2,4),(3,1),(23,1)]),
  (690,[(2,2),(3,1),(5,1),(23,1),(1277,1)],2,[(2,1),(599,1),(1471,1)],2,[(2,2),(3,1),(5,1),(23,1)]),
  (6,[(2,1),(3,1),(5,1),(7,1),(73,1)],3,[(2,5),(479,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (23,[(2,2),(3,2),(23,1),(71,1)],2,[(2,1),(7,1),(13,1),(17,1)],2,[(2,2),(3,2),(23,1)]),
  (1044,[(2,2),(3,2),(29,1),(2557,1)],5,[(2,1),(7,1),(47,1),(4057,1)],2,[(2,2),(3,2),(29,1),(2557,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(1279,1)],2,[(2,2),(7,1),(23,1),(1847,1)],30,[(2,1),(3,1),(5,1),(31,1),(1279,1)]),
  (192,[(2,6),(3,2),(853,1)],5,[(2,1),(11,1),(23,1),(971,1)],13,[(2,6),(3,2),(853,1)]),
  (6,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (108,[(2,2),(3,3),(13,1),(197,1)],2,[(2,1),(41,1),(3373,1)],6,[(2,2),(3,3),(13,1)])
]

private lemma c32 (n : ℕ) (l0 : 2512 ≤ n) (r0 : n < 2562) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2512 ch32 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch32] using r0)

private def ch33 : List Row := [
  (9,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (54,[(2,1),(3,3),(11,1),(233,1)],3,[(2,5),(5,2)],2,[(2,1),(3,3),(11,1)]),
  (72,[(2,5),(3,2),(641,1)],5,[(2,1),(241,1)],11,[(2,5),(3,2),(641,1)]),
  (24,[(2,3),(3,4),(5,1),(19,1)],7,[(2,1),(7,1),(4397,1)],7,[(2,3),(3,4)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(1283,1)],11,[(2,1),(19,1),(79,1)],11,[(2,3),(3,1),(5,1),(7,1),(1283,1)]),
  (126,[(2,1),(3,2),(7,1),(17,1),(151,1)],6,[(2,4),(5,1),(13,1)],5,[(2,1),(3,2),(7,1),(17,1)]),
  (4,[(2,5),(3,1),(107,1)],7,[(2,1),(5,1),(13,1)],10,[(2,5),(3,1),(107,1)]),
  (72,[(2,3),(3,2),(7,1),(367,1)],5,[(2,1),(23,1),(4021,1)],13,[(2,3),(3,2),(7,1)]),
  (12,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (162,[(2,1),(3,5),(857,1)],2,[(2,2),(5,3),(7,2)],3,[(2,1),(3,5),(857,1)]),
  (66,[(2,3),(3,1),(11,1),(643,1)],17,[(2,1),(5,3),(7,1)],5,[(2,3),(3,1),(11,1),(643,1)]),
  (234,[(2,1),(3,2),(13,1),(31,1),(83,1)],11,[(2,5),(5,1),(53,1)],19,[(2,1),(3,2),(13,1),(31,1)]),
  (15,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)]),
  (588,[(2,2),(3,1),(5,2),(7,2),(103,1)],2,[(2,1),(131,1),(5779,1)],2,[(2,2),(3,1),(5,2),(7,2)]),
  (42,[(2,5),(3,1),(7,2),(23,1)],13,[(2,1),(5,1),(31,1),(349,1)],13,[(2,5),(3,1),(7,2)]),
  (140,[(2,2),(3,1),(5,1),(7,1),(859,1)],2,[(2,1),(11,1),(23,2)],6,[(2,2),(3,1),(5,1),(7,1),(859,1)]),
  (429,[(2,1),(3,1),(11,1),(13,1),(1289,1)],6,[(2,3),(5,1),(43,1)],3,[(2,1),(3,1),(11,1),(13,1),(1289,1)]),
  (1518,[(2,1),(3,1),(11,1),(23,1),(2579,1)],3,[(2,3),(5,1),(97,1)],3,[(2,1),(3,1),(11,1),(23,1),(2579,1)]),
  (8,[(2,5),(3,1),(5,1),(43,1)],11,[(2,1),(17,1),(607,1)],7,[(2,5),(3,1),(5,1)]),
  (342,[(2,1),(3,2),(19,1),(29,1),(89,1)],2,[(2,2),(5,2),(7,1),(13,1)],3,[(2,1),(3,2),(19,1),(29,1)]),
  (324,[(2,3),(3,4),(1291,1)],5,[(2,1),(31,1),(103,1)],13,[(2,3),(3,4),(1291,1)]),
  (4,[(2,2),(3,2),(7,1),(41,1)],2,[(2,1),(5,1),(1033,1)],5,[(2,2),(3,2),(7,1)]),
  (240,[(2,7),(3,1),(5,1),(17,1),(19,1)],13,[(2,1),(7,1),(11,1),(4027,1)],7,[(2,7),(3,1),(5,1)]),
  (468,[(2,2),(3,2),(5,1),(11,1),(13,1),(47,1)],2,[(2,1),(53,1),(101,1)],6,[(2,2),(3,2),(5,1),(11,1)]),
  (125,[(2,1),(3,1),(5,3),(431,1)],3,[(2,4),(89,1)],10,[(2,1),(3,1),(5,3)]),
  (36,[(2,2),(3,2),(13,1),(199,1)],2,[(2,1),(5,1),(67,1)],6,[(2,2),(3,2),(13,1)]),
  (135,[(2,2),(3,3),(5,1),(647,1)],2,[(2,1),(73,1),(2393,1)],2,[(2,2),(3,3),(5,1),(647,1)]),
  (138,[(2,1),(3,2),(23,1),(863,1)],6,[(2,5),(5,1),(7,1)],2,[(2,1),(3,2),(23,1),(863,1)]),
  (12,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (1710,[(2,1),(3,2),(5,1),(19,1),(2591,1)],3,[(2,4),(7,1),(13,1),(17,1)],19,[(2,1),(3,2),(5,1),(19,1),(2591,1)]),
  (1,[(2,5),(3,4)],7,[(2,1),(5,1),(7,1)],7,[(2,5),(3,4)]),
  (1806,[(2,1),(3,1),(7,1),(43,1),(2593,1)],2,[(2,2),(17,2),(4051,1)],6,[(2,1),(3,1),(7,1),(43,1),(2593,1)]),
  (273,[(2,1),(3,1),(7,1),(13,1),(1297,1)],6,[(2,6),(5,1),(2213,1)],2,[(2,1),(3,1),(7,1),(13,1),(1297,1)]),
  (68,[(2,2),(3,1),(5,1),(17,1),(173,1)],2,[(2,1),(83,1),(1063,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (12,[(2,4),(3,1),(11,1),(59,1)],7,[(2,1),(5,2),(7,1)],10,[(2,4),(3,1),(11,1)]),
  (6,[(2,1),(3,1),(7,2),(53,1)],2,[(2,2),(5,1),(19,1)],3,[(2,1),(3,1),(7,2)]),
  (121,[(2,1),(3,1),(11,2),(433,1)],2,[(2,2),(7,1),(103,1)],3,[(2,1),(3,1),(11,2)]),
  (408,[(2,3),(3,1),(17,1),(23,1),(113,1)],13,[(2,1),(5,1),(19,1),(5581,1)],5,[(2,3),(3,1),(17,1),(23,1)]),
  (42,[(2,4),(3,1),(5,2),(7,1),(13,1)],19,[(2,1),(71,1),(769,1)],17,[(2,4),(3,1),(5,2)]),
  (8,[(2,3),(3,2),(17,2)],5,[(2,1),(101,1)],7,[(2,3),(3,2),(17,2)]),
  (555,[(2,1),(3,1),(5,1),(37,1),(1301,1)],2,[(2,2),(149,1),(2423,1)],13,[(2,1),(3,1),(5,1),(37,1),(1301,1)]),
  (936,[(2,3),(3,2),(13,1),(19,1),(137,1)],5,[(2,1),(7,1),(17,1),(29,1)],11,[(2,3),(3,2),(13,1),(19,1)]),
  (12,[(2,4),(3,2),(7,1),(31,1)],5,[(2,1),(17,1),(919,1)],23,[(2,4),(3,2),(7,1)]),
  (102,[(2,1),(3,1),(5,1),(17,1),(521,1)],2,[(2,2),(181,1)],3,[(2,1),(3,1),(5,1),(17,1),(521,1)]),
  (372,[(2,3),(3,1),(31,1),(1303,1)],11,[(2,1),(5,1),(7,1),(11,1),(1259,1)],5,[(2,3),(3,1),(31,1),(1303,1)]),
  (4,[(2,2),(3,1),(11,1),(79,1)],2,[(2,1),(13,1),(401,1)],7,[(2,2),(3,1),(11,1)]),
  (36,[(2,6),(3,2),(163,1)],5,[(2,1),(13,1),(23,1)],14,[(2,6),(3,2)]),
  (2550,[(2,1),(3,1),(5,2),(17,1),(2609,1)],2,[(2,2),(29,1),(83,1)],3,[(2,1),(3,1),(5,2),(17,1),(2609,1)]),
  (12,[(2,3),(3,3),(5,1),(29,1)],7,[(2,1),(7,1),(2237,1)],7,[(2,3),(3,3)]),
  (42,[(2,1),(3,1),(7,2),(373,1)],3,[(2,2),(5,1),(5483,1)],11,[(2,1),(3,1),(7,2),(373,1)])
]

private lemma c33 (n : ℕ) (l0 : 2562 ≤ n) (r0 : n < 2612) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2562 ch33 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch33] using r0)

private def ch34 : List Row := [
  (96,[(2,7),(3,1),(653,1)],7,[(2,1),(5,3),(17,1)],5,[(2,7),(3,1),(653,1)]),
  (50,[(2,1),(3,1),(5,2),(13,1),(67,1)],3,[(2,3),(7,1),(2333,1)],3,[(2,1),(3,1),(5,2),(13,1)]),
  (270,[(2,2),(3,3),(5,1),(1307,1)],2,[(2,1),(23,1),(67,1)],2,[(2,2),(3,3),(5,1),(1307,1)]),
  (60,[(2,2),(3,1),(5,2),(523,1)],2,[(2,1),(7,2),(1601,1)],6,[(2,2),(3,1),(5,2),(523,1)]),
  (2,[(2,4),(3,1),(109,1)],7,[(2,1),(5,1),(523,1)],10,[(2,4),(3,1),(109,1)]),
  (1656,[(2,3),(3,2),(23,1),(2617,1)],7,[(2,1),(5,4),(3467,1)],5,[(2,3),(3,2),(23,1),(2617,1)]),
  (9,[(2,1),(3,2),(7,1),(11,1),(17,1)],3,[(2,3),(5,1),(19,1)],2,[(2,1),(3,2),(7,1),(11,1)]),
  (30,[(2,1),(3,4),(5,1),(97,1)],3,[(2,3),(7,1),(23,1)],2,[(2,1),(3,4),(5,1)]),
  (75,[(2,2),(3,1),(5,3),(131,1)],2,[(2,1),(19,1),(5171,1)],2,[(2,2),(3,1),(5,3)]),
  (900,[(2,2),(3,2),(5,2),(2621,1)],2,[(2,1),(37,1),(127,1)],2,[(2,2),(3,2),(5,2),(2621,1)]),
  (6,[(2,2),(3,2),(19,1),(23,1)],2,[(2,1),(5,1),(11,2)],6,[(2,2),(3,2),(19,1)]),
  (456,[(2,3),(3,1),(19,1),(43,1),(61,1)],5,[(2,1),(17,1),(127,1)],7,[(2,3),(3,1),(19,1),(43,1)]),
  (63,[(2,6),(3,2),(7,1),(41,1)],19,[(2,1),(5,1),(61,1)],5,[(2,6),(3,2)]),
  (4,[(2,2),(3,1),(5,3),(7,1)],2,[(2,1),(29,1),(181,1)],2,[(2,2),(3,1),(5,3)]),
  (3,[(2,1),(3,1),(13,1),(101,1)],2,[(2,2),(11,1),(179,1)],3,[(2,1),(3,1),(13,1),(101,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(37,1),(71,1)],2,[(2,1),(337,1),(1637,1)],2,[(2,2),(3,1),(5,1),(7,1),(37,1)]),
  (14,[(2,3),(3,2),(7,1),(73,1)],17,[(2,1),(5,1),(13,1),(283,1)],15,[(2,3),(3,2),(7,1)]),
  (468,[(2,2),(3,2),(11,1),(13,1),(239,1)],2,[(2,1),(5,1),(61,1),(2017,1)],2,[(2,2),(3,2),(11,1),(13,1)]),
  (57,[(2,1),(3,1),(5,1),(19,1),(263,1)],2,[(2,2),(11,1),(3407,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (152,[(2,3),(3,1),(19,1),(877,1)],13,[(2,1),(5,1),(7,1),(29,1)],5,[(2,3),(3,1),(19,1),(877,1)]),
  (9,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (1230,[(2,1),(3,1),(5,1),(41,1),(2633,1)],2,[(2,2),(19,1),(43,1)],3,[(2,1),(3,1),(5,1),(41,1),(2633,1)]),
  (40,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (126,[(2,1),(3,2),(5,1),(7,1),(17,1),(31,1)],3,[(2,3),(47,1),(883,1)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (252,[(2,4),(3,2),(7,1),(659,1)],11,[(2,1),(5,1),(181,1)],5,[(2,4),(3,2),(7,1)]),
  (34,[(2,1),(3,2),(17,1),(293,1)],3,[(2,3),(7,1),(1601,1)],10,[(2,1),(3,2),(17,1)]),
  (375,[(2,1),(3,1),(5,3),(1319,1)],3,[(2,6),(13,1),(29,1)],2,[(2,1),(3,1),(5,3),(1319,1)]),
  (360,[(2,3),(3,2),(5,1),(7,1),(13,1),(29,1)],17,[(2,1),(19,1),(23,1),(1087,1)],31,[(2,3),(3,2),(5,1),(7,1)]),
  (2,[(2,5),(3,1),(5,1),(11,1)],7,[(2,1),(7,1),(13,1)],7,[(2,5),(3,1)]),
  (30,[(2,1),(3,1),(5,1),(19,1),(139,1)],2,[(2,2),(29,1),(683,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (405,[(2,1),(3,4),(5,1),(1321,1)],3,[(2,3),(131,1)],3,[(2,1),(3,4),(5,1),(1321,1)]),
  (130,[(2,1),(3,1),(5,1),(13,1),(881,1)],3,[(2,2),(7,2),(1753,1)],3,[(2,1),(3,1),(5,1),(13,1),(881,1)]),
  (72,[(2,5),(3,2),(661,1)],5,[(2,1),(11,1),(17,1),(509,1)],17,[(2,5),(3,2),(661,1)]),
  (126,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (7,[(2,1),(3,3),(7,3)],3,[(2,3),(5,1),(463,1)],3,[(2,1),(3,3),(7,3)]),
  (2646,[(2,1),(3,3),(7,2),(2647,1)],3,[(2,3),(5,1),(23,2)],5,[(2,1),(3,3),(7,2),(2647,1)]),
  (69,[(2,3),(3,1),(23,1),(331,1)],7,[(2,1),(5,1),(11,2)],13,[(2,3),(3,1),(23,1)]),
  (168,[(2,3),(3,2),(7,1),(883,1)],13,[(2,1),(5,1),(191,1)],5,[(2,3),(3,2),(7,1),(883,1)]),
  (3,[(2,1),(3,1),(5,2),(53,1)],2,[(2,2),(1987,1)],6,[(2,1),(3,1),(5,2)]),
  (48,[(2,4),(3,1),(11,1),(241,1)],5,[(2,1),(7,1),(61,1)],21,[(2,4),(3,1),(11,1)]),
  (24,[(2,5),(3,2),(13,1),(17,1)],5,[(2,1),(11,2),(263,1)],7,[(2,5),(3,2)]),
  (54,[(2,1),(3,3),(7,1),(379,1)],7,[(2,2),(5,1),(13,1),(19,1)],29,[(2,1),(3,3),(7,1),(379,1)]),
  (360,[(2,4),(3,2),(5,1),(1327,1)],11,[(2,1),(11,1),(137,1)],23,[(2,4),(3,2),(5,1),(1327,1)]),
  (50,[(2,1),(3,2),(5,3),(59,1)],10,[(2,2),(7,1),(11,1),(431,1)],3,[(2,1),(3,2),(5,3)]),
  (18,[(2,6),(3,2),(83,1)],5,[(2,1),(11,1),(41,1)],7,[(2,6),(3,2)]),
  (1170,[(2,1),(3,2),(5,1),(13,1),(2657,1)],3,[(2,4),(11,1),(17,1)],3,[(2,1),(3,2),(5,1),(13,1),(2657,1)]),
  (34,[(2,2),(3,1),(17,1),(443,1)],2,[(2,1),(5,1),(7,1),(1291,1)],5,[(2,2),(3,1),(17,1),(443,1)]),
  (1080,[(2,3),(3,3),(5,1),(2659,1)],7,[(2,1),(37,1),(151,1)],7,[(2,3),(3,3),(5,1),(2659,1)]),
  (24,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (182,[(2,1),(3,1),(7,1),(13,1),(887,1)],2,[(2,2),(5,2),(29,1)],3,[(2,1),(3,1),(7,1),(13,1),(887,1)])
]

private lemma c34 (n : ℕ) (l0 : 2612 ≤ n) (r0 : n < 2662) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2612 ch34 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch34] using r0)

private def ch35 : List Row := [
  (6,[(2,2),(3,1),(11,3)],2,[(2,1),(5,1),(1597,1)],7,[(2,2),(3,1),(11,3)]),
  (2040,[(2,3),(3,1),(5,1),(17,1),(2663,1)],19,[(2,1),(7,1),(13,1),(19,1)],19,[(2,3),(3,1),(5,1),(17,1),(2663,1)]),
  (20,[(2,5),(3,2),(5,1),(37,1)],7,[(2,1),(17,1),(1567,1)],11,[(2,5),(3,2)]),
  (90,[(2,1),(3,2),(5,2),(13,1),(41,1)],3,[(2,3),(7,1),(4283,1)],3,[(2,1),(3,2),(5,2),(13,1)]),
  (180,[(2,3),(3,2),(5,1),(31,1),(43,1)],7,[(2,1),(7,1),(151,1)],7,[(2,3),(3,2),(5,1),(31,1)]),
  (14,[(2,1),(3,1),(7,2),(127,1)],3,[(2,3),(13,1),(359,1)],3,[(2,1),(3,1),(7,2)]),
  (66,[(2,3),(3,1),(11,1),(23,1),(29,1)],5,[(2,1),(17,1),(5179,1)],17,[(2,3),(3,1),(11,1),(23,1)]),
  (12,[(2,2),(3,1),(17,1),(157,1)],2,[(2,1),(67,1),(239,1)],2,[(2,2),(3,1),(17,1)]),
  (3,[(2,1),(3,2),(5,1),(89,1)],3,[(2,3),(7,1),(11,1)],14,[(2,1),(3,2),(5,1)]),
  (1410,[(2,1),(3,1),(5,1),(47,1),(2671,1)],2,[(2,2),(673,1)],6,[(2,1),(3,1),(5,1),(47,1),(2671,1)]),
  (204,[(2,6),(3,1),(17,1),(167,1)],5,[(2,1),(449,1)],7,[(2,6),(3,1),(17,1)]),
  (10,[(2,1),(3,5),(5,1),(11,1)],3,[(2,3),(13,1),(257,1)],3,[(2,1),(3,5)]),
  (57,[(2,1),(3,1),(7,1),(19,1),(191,1)],3,[(2,5),(11,1),(433,1)],2,[(2,1),(3,1),(7,1),(19,1)]),
  (66,[(2,1),(3,1),(5,2),(11,1),(107,1)],2,[(2,2),(19,1),(23,1)],3,[(2,1),(3,1),(5,2),(11,1)]),
  (27,[(2,2),(3,4),(223,1)],7,[(2,1),(5,3),(17,2)],2,[(2,2),(3,4)]),
  (1110,[(2,1),(3,1),(5,1),(37,1),(2677,1)],2,[(2,2),(199,1),(3733,1)],6,[(2,1),(3,1),(5,1),(37,1),(2677,1)]),
  (6,[(2,2),(3,1),(13,1),(103,1)],2,[(2,1),(29,1),(277,1)],2,[(2,2),(3,1),(13,1)]),
  (28,[(2,2),(3,1),(7,1),(19,1),(47,1)],6,[(2,1),(5,1),(13,1),(577,1)],2,[(2,2),(3,1),(7,1),(19,1)]),
  (213,[(2,3),(3,1),(5,1),(67,1),(71,1)],11,[(2,1),(61,1),(4679,1)],7,[(2,3),(3,1),(5,1),(67,1)]),
  (42,[(2,1),(3,1),(7,2),(383,1)],3,[(2,3),(5,2),(563,1)],2,[(2,1),(3,1),(7,2),(383,1)]),
  (45,[(2,1),(3,4),(5,1),(149,1)],3,[(2,4),(19,1),(397,1)],3,[(2,1),(3,4),(5,1)]),
  (1224,[(2,3),(3,2),(17,1),(2683,1)],7,[(2,1),(5,1),(197,1)],5,[(2,3),(3,2),(17,1),(2683,1)]),
  (18,[(2,3),(3,2),(11,1),(61,1)],7,[(2,1),(5,1),(4831,1)],5,[(2,3),(3,2),(11,1)]),
  (66,[(2,1),(3,2),(5,1),(11,1),(179,1)],6,[(2,3),(17,1),(1303,1)],10,[(2,1),(3,2),(5,1),(11,1)]),
  (63,[(2,1),(3,2),(7,1),(17,1),(79,1)],3,[(2,8),(661,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (1230,[(2,1),(3,1),(5,1),(41,1),(2687,1)],3,[(2,4),(7,1),(23,1)],3,[(2,1),(3,1),(5,1),(41,1),(2687,1)]),
  (1,[(2,7),(3,1),(7,1)],5,[(2,1),(17,1),(79,1)],13,[(2,7)]),
  (1248,[(2,5),(3,1),(13,1),(2689,1)],7,[(2,1),(5,1),(7,1),(191,1)],5,[(2,5),(3,1),(13,1),(2689,1)]),
  (48,[(2,5),(3,1),(5,1),(269,1)],7,[(2,1),(11,1),(5869,1)],7,[(2,5),(3,1),(5,1)]),
  (32,[(2,5),(3,2),(13,1),(23,1)],11,[(2,1),(5,1),(79,1)],5,[(2,5),(3,2),(13,1)]),
  (234,[(2,3),(3,2),(13,1),(673,1)],5,[(2,1),(11,2),(19,1)],7,[(2,3),(3,2),(13,1)]),
  (1224,[(2,3),(3,2),(17,1),(2693,1)],7,[(2,1),(5,1),(7,3)],5,[(2,3),(3,2),(17,1),(2693,1)]),
  (42,[(2,2),(3,2),(7,1),(449,1)],2,[(2,1),(11,1),(37,1)],10,[(2,2),(3,2),(7,1),(449,1)]),
  (150,[(2,1),(3,1),(5,3),(7,2),(11,1)],3,[(2,3),(13,3)],3,[(2,1),(3,1),(5,3)]),
  (108,[(2,5),(3,3),(337,1)],5,[(2,1),(197,1),(739,1)],13,[(2,5),(3,3)]),
  (26,[(2,1),(3,1),(13,1),(29,1),(31,1)],6,[(2,3),(5,1),(1753,1)],2,[(2,1),(3,1),(13,1),(29,1)]),
  (60,[(2,3),(3,1),(5,1),(19,1),(71,1)],7,[(2,1),(29,1),(2791,1)],21,[(2,3),(3,1),(5,1),(19,1)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(2699,1)],2,[(2,1),(7,2),(173,1)],7,[(2,2),(3,1),(5,1),(29,1),(2699,1)]),
  (69,[(2,2),(3,4),(5,2),(23,1)],2,[(2,1),(7,2),(1901,1)],2,[(2,2),(3,4),(5,2)]),
  (180,[(2,2),(3,2),(5,1),(37,1),(73,1)],2,[(2,1),(7,2),(11,2)],6,[(2,2),(3,2),(5,1),(37,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (124,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (63,[(2,4),(3,2),(7,1),(13,2)],11,[(2,1),(5,2),(3407,1)],5,[(2,4),(3,2),(7,1)]),
  (36,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (8,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (1566,[(2,1),(3,3),(29,1),(2707,1)],3,[(2,3),(5,1),(131,1)],3,[(2,1),(3,3),(29,1),(2707,1)]),
  (84,[(2,4),(3,1),(7,1),(677,1)],17,[(2,1),(5,1),(23,2)],15,[(2,4),(3,1),(7,1),(677,1)]),
  (2,[(2,1),(3,2),(7,1),(43,1)],3,[(2,3),(677,1)],3,[(2,1),(3,2),(7,1)]),
  (18,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (1518,[(2,1),(3,1),(11,1),(23,1),(2711,1)],3,[(2,5),(128603,1)],2,[(2,1),(3,1),(11,1),(23,1),(2711,1)])
]

private lemma c35 (n : ℕ) (l0 : 2662 ≤ n) (r0 : n < 2712) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2662 ch35 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch35] using r0)

private def ch36 : List Row := [
  (45,[(2,3),(3,3),(5,1),(113,1)],7,[(2,1),(7,1),(23,1),(379,1)],7,[(2,3),(3,3),(5,1)]),
  (2124,[(2,2),(3,2),(59,1),(2713,1)],6,[(2,1),(5,1),(211,1),(2731,1)],2,[(2,2),(3,2),(59,1),(2713,1)]),
  (33,[(2,1),(3,1),(11,1),(23,1),(59,1)],3,[(2,3),(5,1),(2239,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (18,[(2,1),(3,3),(5,1),(181,1)],2,[(2,2),(19,1),(643,1)],3,[(2,1),(3,3),(5,1)]),
  (117,[(2,2),(3,2),(7,1),(13,1),(97,1)],2,[(2,1),(5,1),(43,1),(739,1)],5,[(2,2),(3,2),(7,1),(13,1)]),
  (144,[(2,4),(3,2),(11,1),(13,1),(19,1)],5,[(2,1),(53,1),(3691,1)],7,[(2,4),(3,2),(11,1)]),
  (36,[(2,3),(3,4),(151,1)],5,[(2,1),(7,1),(29,1)],13,[(2,3),(3,4)]),
  (1350,[(2,1),(3,3),(5,2),(2719,1)],3,[(2,3),(19,2)],17,[(2,1),(3,3),(5,2),(2719,1)]),
  (45,[(2,5),(3,2),(5,2),(17,1)],7,[(2,1),(19,1),(3221,1)],7,[(2,5),(3,2),(5,2)]),
  (170,[(2,1),(3,1),(5,1),(17,1),(907,1)],3,[(2,3),(67,1),(863,1)],2,[(2,1),(3,1),(5,1),(17,1),(907,1)]),
  (630,[(2,2),(3,2),(5,1),(7,1),(1361,1)],2,[(2,1),(17,1),(31,1),(1627,1)],2,[(2,2),(3,2),(5,1),(7,1),(1361,1)]),
  (66,[(2,1),(3,1),(7,1),(11,1),(389,1)],2,[(2,2),(179,1)],6,[(2,1),(3,1),(7,1),(11,1)]),
  (17,[(2,2),(3,1),(17,1),(227,1)],2,[(2,1),(13,2)],2,[(2,2),(3,1),(17,1),(227,1)]),
  (714,[(2,1),(3,1),(5,2),(7,1),(17,1),(109,1)],3,[(2,4),(277,1)],7,[(2,1),(3,1),(5,2),(7,1),(17,1)]),
  (147,[(2,1),(3,1),(7,2),(29,1),(47,1)],3,[(2,4),(5,1),(5009,1)],2,[(2,1),(3,1),(7,2),(29,1)]),
  (6,[(2,1),(3,4),(101,1)],3,[(2,3),(5,1),(409,1)],2,[(2,1),(3,4)]),
  (90,[(2,4),(3,2),(5,1),(11,1),(31,1)],14,[(2,1),(7,1),(13,1),(19,1)],14,[(2,4),(3,2),(5,1)]),
  (2112,[(2,6),(3,1),(11,1),(2729,1)],10,[(2,1),(7,1),(17,1),(61,1)],7,[(2,6),(3,1),(11,1),(2729,1)]),
  (1,[(2,1),(3,1),(5,1),(7,1),(13,1)],3,[(2,3),(11,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (1332,[(2,2),(3,2),(37,1),(2731,1)],2,[(2,1),(5,1),(7,1),(157,1)],5,[(2,2),(3,2),(37,1),(2731,1)]),
  (351,[(2,2),(3,3),(13,1),(683,1)],2,[(2,1),(5,1),(7,2),(19,1)],2,[(2,2),(3,3),(13,1)]),
  (364,[(2,2),(3,1),(7,1),(13,1),(911,1)],2,[(2,1),(5,1),(53,1),(1877,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (462,[(2,2),(3,1),(7,1),(11,1),(1367,1)],2,[(2,1),(13,2),(37,1)],2,[(2,2),(3,1),(7,1),(11,1),(1367,1)]),
  (198,[(2,1),(3,2),(5,1),(11,1),(547,1)],3,[(2,3),(13,1),(41,1)],7,[(2,1),(3,2),(5,1),(11,1)]),
  (5,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (300,[(2,2),(3,1),(5,2),(7,1),(17,1),(23,1)],2,[(2,1),(571,1)],2,[(2,2),(3,1),(5,2),(7,1)]),
  (30,[(2,2),(3,1),(5,1),(37,2)],6,[(2,1),(7,1),(5867,1)],6,[(2,2),(3,1),(5,1),(37,2)]),
  (2,[(2,1),(3,1),(11,1),(83,1)],2,[(2,2),(37,2)],3,[(2,1),(3,1),(11,1),(83,1)]),
  (3,[(2,2),(3,1),(5,1),(137,1)],2,[(2,1),(7,1),(587,1)],2,[(2,2),(3,1),(5,1),(137,1)]),
  (2562,[(2,1),(3,1),(7,1),(61,1),(2741,1)],6,[(2,3),(5,1),(419,2)],2,[(2,1),(3,1),(7,1),(61,1),(2741,1)]),
  (76,[(2,3),(3,1),(19,1),(457,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,1),(19,1),(457,1)]),
  (114,[(2,1),(3,1),(13,1),(19,1),(211,1)],2,[(2,2),(5,2),(53,1)],6,[(2,1),(3,1),(13,1),(19,1)]),
  (3,[(2,3),(3,1),(7,3)],11,[(2,1),(5,1),(823,1)],10,[(2,3),(3,1),(7,3)]),
  (12,[(2,2),(3,3),(5,1),(61,1)],2,[(2,1),(43,1),(383,1)],2,[(2,2),(3,3),(5,1)]),
  (588,[(2,3),(3,1),(7,2),(1373,1)],5,[(2,1),(11,1),(23,1),(3191,1)],19,[(2,3),(3,1),(7,2),(1373,1)]),
  (24,[(2,3),(3,1),(41,1),(67,1)],5,[(2,1),(7,1),(17,1),(277,1)],7,[(2,3),(3,1),(41,1)]),
  (10,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (1092,[(2,2),(3,1),(7,1),(13,1),(2749,1)],2,[(2,1),(29,1),(73,1)],2,[(2,2),(3,1),(7,1),(13,1),(2749,1)]),
  (75,[(2,1),(3,1),(5,5),(11,1)],3,[(2,3),(7,1),(29,1)],2,[(2,1),(3,1),(5,5)]),
  (30,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (21,[(2,6),(3,1),(7,1),(43,1)],26,[(2,1),(5,1),(5779,1)],5,[(2,6),(3,1),(7,1)]),
  (1020,[(2,2),(3,1),(5,1),(17,1),(2753,1)],2,[(2,1),(11,1),(109,1)],2,[(2,2),(3,1),(5,1),(17,1),(2753,1)]),
  (10,[(2,2),(3,4),(5,1),(17,1)],2,[(2,1),(7,2),(281,1)],7,[(2,2),(3,4)]),
  (204,[(2,2),(3,1),(5,1),(17,1),(19,1),(29,1)],2,[(2,1),(97,1),(2897,1)],18,[(2,2),(3,1),(5,1),(17,1)]),
  (12,[(2,4),(3,1),(13,1),(53,1)],11,[(2,1),(5,1),(3307,1)],5,[(2,4),(3,1),(13,1)]),
  (156,[(2,2),(3,2),(13,1),(919,1)],2,[(2,1),(5,1),(41,1),(1049,1)],5,[(2,2),(3,2),(13,1),(919,1)]),
  (54,[(2,2),(3,3),(7,1),(197,1)],2,[(2,1),(5,1),(53,1)],6,[(2,2),(3,3),(7,1)]),
  (42,[(2,1),(3,1),(7,1),(31,1),(89,1)],2,[(2,2),(59,1),(491,1)],7,[(2,1),(3,1),(7,1),(31,1)]),
  (2,[(2,4),(3,1),(5,1),(23,1)],13,[(2,1),(31,1),(89,1)],11,[(2,4),(3,1),(5,1)]),
  (48,[(2,4),(3,1),(11,1),(251,1)],5,[(2,1),(23,1),(43,1)],13,[(2,4),(3,1),(11,1)])
]

private lemma c36 (n : ℕ) (l0 : 2712 ≤ n) (r0 : n < 2762) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2712 ch36 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch36] using r0)

private def ch37 : List Row := [
  (360,[(2,4),(3,2),(5,1),(1381,1)],7,[(2,1),(13,1),(167,1)],19,[(2,4),(3,2),(5,1),(1381,1)]),
  (30,[(2,1),(3,3),(5,1),(307,1)],3,[(2,3),(13,1),(797,1)],2,[(2,1),(3,3),(5,1),(307,1)]),
  (222,[(2,3),(3,1),(37,1),(691,1)],5,[(2,1),(7,1),(41,1),(1069,1)],7,[(2,3),(3,1),(37,1)]),
  (12,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (52,[(2,3),(3,1),(13,1),(461,1)],7,[(2,1),(5,1),(19,1),(757,1)],11,[(2,3),(3,1),(13,1),(461,1)]),
  (1584,[(2,4),(3,2),(11,1),(2767,1)],5,[(2,1),(23,1),(151,1)],7,[(2,4),(3,2),(11,1),(2767,1)]),
  (750,[(2,5),(3,1),(5,3),(173,1)],7,[(2,1),(971,1)],13,[(2,5),(3,1),(5,3)]),
  (10,[(2,1),(3,1),(5,1),(13,1),(71,1)],3,[(2,3),(3461,1)],3,[(2,1),(3,1),(5,1),(13,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (180,[(2,2),(3,2),(5,1),(17,1),(163,1)],2,[(2,1),(7,1),(23,1),(1549,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (6,[(2,3),(3,3),(7,1),(11,1)],19,[(2,1),(5,1),(1663,1)],5,[(2,3),(3,3)]),
  (126,[(2,1),(3,2),(7,1),(47,1),(59,1)],2,[(2,2),(113,1),(773,1)],3,[(2,1),(3,2),(7,1),(47,1)]),
  (12,[(2,3),(3,1),(19,1),(73,1)],5,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(19,1)]),
  (6,[(2,1),(3,2),(5,2),(37,1)],3,[(2,3),(2081,1)],2,[(2,1),(3,2),(5,2)]),
  (150,[(2,4),(3,1),(5,2),(347,1)],7,[(2,1),(17,1),(37,1)],17,[(2,4),(3,1),(5,2)]),
  (1596,[(2,2),(3,1),(7,1),(19,1),(2777,1)],6,[(2,1),(5,1),(13,1),(103,1)],2,[(2,2),(3,1),(7,1),(19,1),(2777,1)]),
  (95,[(2,1),(3,1),(5,1),(19,1),(463,1)],2,[(2,2),(17,1),(3881,1)],17,[(2,1),(3,1),(5,1),(19,1)]),
  (60,[(2,2),(3,1),(5,1),(7,1),(397,1)],2,[(2,1),(11,2),(13,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (30,[(2,3),(3,1),(5,2),(139,1)],7,[(2,1),(7,2),(23,1)],7,[(2,3),(3,1),(5,2)]),
  (62,[(2,1),(3,3),(31,1),(103,1)],2,[(2,2),(5,1),(37,1)],3,[(2,1),(3,3),(31,1)]),
  (6,[(2,2),(3,1),(13,1),(107,1)],6,[(2,1),(5,1),(1669,1)],2,[(2,2),(3,1),(13,1)]),
  (186,[(2,1),(3,1),(11,2),(23,1),(31,1)],3,[(2,2),(7,2),(19,1)],3,[(2,1),(3,1),(11,2)]),
  (8,[(2,8),(3,1),(29,1)],7,[(2,1),(5,1),(17,1)],5,[(2,8)]),
  (222,[(2,1),(3,1),(5,1),(37,1),(557,1)],2,[(2,2),(7,1),(71,1)],6,[(2,1),(3,1),(5,1),(37,1)]),
  (78,[(2,2),(3,1),(7,1),(13,1),(199,1)],2,[(2,1),(179,1),(607,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (266,[(2,1),(3,1),(7,1),(19,1),(929,1)],2,[(2,2),(5,1),(101,1)],3,[(2,1),(3,1),(7,1),(19,1),(929,1)]),
  (30,[(2,3),(3,1),(5,1),(17,1),(41,1)],19,[(2,1),(19,1),(31,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (1218,[(2,1),(3,1),(7,1),(29,1),(2789,1)],3,[(2,3),(5,3),(43,1)],2,[(2,1),(3,1),(7,1),(29,1),(2789,1)]),
  (1,[(2,1),(3,2),(5,1),(31,1)],2,[(2,2),(17,1)],6,[(2,1),(3,2),(5,1)]),
  (2058,[(2,1),(3,1),(7,3),(2791,1)],2,[(2,2),(439,1),(3271,1)],6,[(2,1),(3,1),(7,3),(2791,1)]),
  (54,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (4,[(2,2),(3,1),(7,2),(19,1)],2,[(2,1),(5,1),(1117,1)],5,[(2,2),(3,1),(7,2)]),
  (63,[(2,1),(3,2),(7,1),(11,1),(127,1)],2,[(2,2),(5,1),(13,1),(677,1)],10,[(2,1),(3,2),(7,1),(11,1)]),
  (174,[(2,1),(3,1),(5,1),(13,1),(29,1),(43,1)],3,[(2,3),(31,1),(37,1)],10,[(2,1),(3,1),(5,1),(13,1),(29,1)]),
  (8,[(2,5),(3,1),(233,1)],5,[(2,1),(53,1),(211,1)],11,[(2,5),(3,1),(233,1)]),
  (1530,[(2,1),(3,2),(5,1),(17,1),(2797,1)],3,[(2,4),(7,1),(19,1)],2,[(2,1),(3,2),(5,1),(17,1),(2797,1)]),
  (684,[(2,3),(3,2),(19,1),(1399,1)],17,[(2,1),(5,1),(23,1),(53,1)],5,[(2,3),(3,2),(19,1),(1399,1)]),
  (52,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (12,[(2,6),(3,1),(5,2),(7,1)],11,[(2,1),(107,1)],29,[(2,6),(3,1)]),
  (2088,[(2,3),(3,2),(29,1),(2801,1)],5,[(2,1),(7,1),(23,1),(41,1)],7,[(2,3),(3,2),(29,1),(2801,1)]),
  (30,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (1716,[(2,2),(3,1),(11,1),(13,1),(2803,1)],2,[(2,1),(17,1),(193,1)],6,[(2,2),(3,1),(11,1),(13,1),(2803,1)]),
  (108,[(2,4),(3,3),(701,1)],7,[(2,1),(5,1),(11,1),(2753,1)],5,[(2,4),(3,3),(701,1)]),
  (6,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (63,[(2,1),(3,2),(7,1),(23,1),(61,1)],3,[(2,3),(19,1),(1163,1)],2,[(2,1),(3,2),(7,1),(23,1)]),
  (84,[(2,2),(3,1),(7,2),(401,1)],2,[(2,1),(31,1),(3803,1)],2,[(2,2),(3,1),(7,2)]),
  (44,[(2,5),(3,3),(11,1),(13,1)],7,[(2,1),(5,2),(7,1),(353,1)],5,[(2,5),(3,3)]),
  (240,[(2,4),(3,1),(5,1),(53,2)],13,[(2,1),(19,1),(113,1)],7,[(2,4),(3,1),(5,1),(53,2)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (168,[(2,3),(3,2),(7,1),(937,1)],5,[(2,1),(389,1)],11,[(2,3),(3,2),(7,1),(937,1)])
]

private lemma c37 (n : ℕ) (l0 : 2762 ≤ n) (r0 : n < 2812) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2762 ch37 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch37] using r0)

private def ch38 : List Row := [
  (21,[(2,2),(3,1),(7,1),(19,1),(37,1)],10,[(2,1),(5,2),(1181,1)],15,[(2,2),(3,1),(7,1),(19,1)]),
  (30,[(2,1),(3,1),(5,1),(29,1),(97,1)],2,[(2,2),(17,2)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (7,[(2,1),(3,1),(7,2),(67,1)],3,[(2,4),(1231,1)],7,[(2,1),(3,1),(7,2)]),
  (198,[(2,1),(3,2),(5,1),(11,1),(563,1)],3,[(2,3),(7,1),(37,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (72,[(2,11),(3,2),(11,1)],23,[(2,1),(5,3),(811,1)],5,[(2,11)]),
  (64,[(2,6),(3,2),(313,1)],5,[(2,1),(109,1),(827,1)],11,[(2,6),(3,2)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(1409,1)],2,[(2,2),(313,1)],11,[(2,1),(3,2),(5,1),(7,1),(1409,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(2819,1)],2,[(2,1),(13,1),(67,1),(2039,1)],2,[(2,2),(3,2),(5,1),(7,1),(2819,1)]),
  (2,[(2,3),(3,1),(5,1),(47,1)],7,[(2,1),(2819,1)],14,[(2,3),(3,1),(5,1)]),
  (138,[(2,1),(3,1),(7,1),(13,1),(23,1),(31,1)],3,[(2,4),(29,1),(839,1)],2,[(2,1),(3,1),(7,1),(13,1),(23,1)]),
  (114,[(2,2),(3,1),(17,1),(19,1),(83,1)],2,[(2,1),(7,1),(11,1),(2089,1)],2,[(2,2),(3,1),(17,1),(19,1)]),
  (546,[(2,1),(3,2),(7,1),(13,1),(941,1)],2,[(2,2),(17,1),(19,1)],7,[(2,1),(3,2),(7,1),(13,1)]),
  (45,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (48,[(2,4),(3,1),(5,2),(113,1)],7,[(2,1),(151,1),(449,1)],13,[(2,4),(3,1),(5,2)]),
  (35,[(2,1),(3,2),(5,1),(7,1),(157,1)],2,[(2,2),(79,1)],12,[(2,1),(3,2),(5,1),(7,1)]),
  (66,[(2,1),(3,1),(11,2),(257,1)],2,[(2,2),(5,1),(19,1),(491,1)],6,[(2,1),(3,1),(11,2)]),
  (240,[(2,6),(3,1),(5,1),(7,1),(101,1)],13,[(2,1),(19,1),(53,1)],22,[(2,6),(3,1),(5,1)]),
  (30,[(2,1),(3,2),(5,1),(23,1),(41,1)],3,[(2,2),(7,2),(433,1)],3,[(2,1),(3,2),(5,1),(23,1)]),
  (54,[(2,2),(3,3),(5,1),(283,1)],2,[(2,1),(109,1),(701,1)],2,[(2,2),(3,3),(5,1)]),
  (42,[(2,1),(3,1),(7,1),(19,1),(149,1)],2,[(2,2),(5,2),(29,1)],5,[(2,1),(3,1),(7,1),(19,1)]),
  (11,[(2,4),(3,1),(11,1),(59,1)],7,[(2,1),(5,2),(7,1)],10,[(2,4),(3,1),(11,1)]),
  (1716,[(2,2),(3,1),(11,1),(13,1),(2833,1)],2,[(2,1),(541,1),(4493,1)],10,[(2,2),(3,1),(11,1),(13,1),(2833,1)]),
  (117,[(2,1),(3,2),(13,2),(109,1)],3,[(2,3),(7,1),(31,1)],2,[(2,1),(3,2),(13,2)]),
  (10,[(2,1),(3,4),(5,2),(7,1)],2,[(2,2),(19,1),(373,1)],6,[(2,1),(3,4),(5,2)]),
  (207,[(2,2),(3,2),(23,1),(709,1)],2,[(2,1),(5,2),(59,1)],2,[(2,2),(3,2),(23,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(2837,1)],2,[(2,1),(1787309,1)],14,[(2,2),(3,2),(5,1),(7,1),(2837,1)]),
  (4,[(2,3),(3,1),(11,1),(43,1)],7,[(2,1),(5,2),(227,1)],7,[(2,3),(3,1),(11,1)]),
  (192,[(2,6),(3,1),(17,1),(167,1)],5,[(2,1),(449,1)],7,[(2,6),(3,1),(17,1)]),
  (30,[(2,4),(3,1),(5,2),(71,1)],7,[(2,1),(41,1),(1039,1)],11,[(2,4),(3,1),(5,2)]),
  (152,[(2,3),(3,1),(19,1),(947,1)],17,[(2,1),(5,1),(7,1),(31,1)],5,[(2,3),(3,1),(19,1),(947,1)]),
  (9,[(2,1),(3,2),(7,2),(29,1)],3,[(2,3),(23,1)],2,[(2,1),(3,2),(7,2)]),
  (1404,[(2,2),(3,3),(13,1),(2843,1)],6,[(2,1),(5,1),(11,1),(131,1)],2,[(2,2),(3,3),(13,1),(2843,1)]),
  (12,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (108,[(2,2),(3,3),(5,1),(569,1)],2,[(2,1),(7,1),(17,1),(1291,1)],2,[(2,2),(3,3),(5,1),(569,1)]),
  (342,[(2,2),(3,2),(19,1),(1423,1)],2,[(2,1),(5,1),(131,1)],6,[(2,2),(3,2),(19,1),(1423,1)]),
  (34,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (84,[(2,7),(3,1),(7,1),(89,1)],11,[(2,1),(5,1),(47,1),(509,1)],5,[(2,7),(3,1),(7,1)]),
  (48,[(2,4),(3,1),(7,1),(11,1),(37,1)],31,[(2,1),(5,3),(547,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (5,[(2,1),(3,1),(5,3),(19,1)],3,[(2,3),(13,1),(137,1)],3,[(2,1),(3,1),(5,3)]),
  (1650,[(2,1),(3,1),(5,2),(11,1),(2851,1)],2,[(2,2),(29,1),(107,1)],3,[(2,1),(3,1),(5,2),(11,1),(2851,1)]),
  (24,[(2,5),(3,1),(23,1),(31,1)],5,[(2,1),(7,1),(4889,1)],7,[(2,5),(3,1),(23,1)]),
  (34,[(2,1),(3,2),(17,1),(317,1)],3,[(2,3),(5,3)],7,[(2,1),(3,2),(17,1),(317,1)]),
  (363,[(2,1),(3,1),(11,2),(1427,1)],3,[(2,5),(5,3)],2,[(2,1),(3,1),(11,2),(1427,1)]),
  (150,[(2,1),(3,1),(5,3),(571,1)],3,[(2,3),(199,1)],3,[(2,1),(3,1),(5,3)]),
  (7,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (1386,[(2,1),(3,2),(7,1),(11,1),(2857,1)],3,[(2,3),(5,2),(13,1)],3,[(2,1),(3,2),(7,1),(11,1),(2857,1)]),
  (405,[(2,1),(3,4),(5,1),(1429,1)],3,[(2,4),(73,1)],2,[(2,1),(3,4),(5,1),(1429,1)]),
  (280,[(2,3),(3,1),(5,1),(7,1),(953,1)],11,[(2,1),(73,1),(5483,1)],11,[(2,3),(3,1),(5,1),(7,1),(953,1)]),
  (15,[(2,2),(3,1),(5,2),(11,1),(13,1)],2,[(2,1),(89,1),(241,1)],6,[(2,2),(3,1),(5,2)]),
  (1050,[(2,1),(3,1),(5,2),(7,1),(2861,1)],3,[(2,4),(191,1)],3,[(2,1),(3,1),(5,2),(7,1),(2861,1)])
]

private lemma c38 (n : ℕ) (l0 : 2812 ≤ n) (r0 : n < 2862) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2812 ch38 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch38] using r0)

private def ch39 : List Row := [
  (10,[(2,2),(3,3),(5,1),(53,1)],2,[(2,1),(41,1),(349,1)],13,[(2,2),(3,3),(5,1)]),
  (36,[(2,2),(3,2),(7,1),(409,1)],2,[(2,1),(29,1),(1777,1)],2,[(2,2),(3,2),(7,1),(409,1)]),
  (93,[(2,4),(3,1),(31,1),(179,1)],7,[(2,1),(5,2),(7,1),(761,1)],5,[(2,4),(3,1),(31,1)]),
  (6,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (312,[(2,4),(3,1),(13,1),(1433,1)],7,[(2,1),(5,1),(11,2)],7,[(2,4),(3,1),(13,1),(1433,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(47,1),(61,1)],2,[(2,1),(13,1),(29,1),(1597,1)],6,[(2,2),(3,1),(5,1),(7,1),(47,1)]),
  (14,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (108,[(2,2),(3,3),(19,1),(151,1)],2,[(2,1),(5,2),(6197,1)],2,[(2,2),(3,3),(19,1)]),
  (15,[(2,1),(3,1),(5,2),(7,1),(41,1)],3,[(2,3),(5381,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (2,[(2,1),(3,2),(11,1),(29,1)],2,[(2,2),(5,1),(7,1)],10,[(2,1),(3,2),(11,1)]),
  (36,[(2,5),(3,2),(359,1)],7,[(2,1),(5,1),(7,2)],5,[(2,5),(3,2),(359,1)]),
  (66,[(2,1),(3,1),(11,1),(13,2),(17,1)],3,[(2,4),(7,1),(1693,1)],10,[(2,1),(3,1),(11,1),(13,2)]),
  (28,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (12,[(2,2),(3,1),(5,3),(23,1)],2,[(2,1),(47,1),(367,1)],7,[(2,2),(3,1),(5,3)]),
  (348,[(2,4),(3,1),(29,1),(719,1)],5,[(2,1),(7,1),(11,1),(67,1)],13,[(2,4),(3,1),(29,1)]),
  (110,[(2,1),(3,1),(5,1),(7,1),(11,1),(137,1)],2,[(2,2),(61,1),(1297,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (240,[(2,5),(3,1),(5,1),(1439,1)],7,[(2,1),(7,1),(103,1)],7,[(2,5),(3,1),(5,1),(1439,1)]),
  (1128,[(2,3),(3,1),(47,1),(2879,1)],11,[(2,1),(5,1),(7,1),(17,1),(2729,1)],5,[(2,3),(3,1),(47,1),(2879,1)]),
  (35,[(2,6),(3,2),(5,2),(7,1)],17,[(2,1),(101,1),(499,1)],11,[(2,6),(3,2)]),
  (288,[(2,5),(3,2),(43,1),(67,1)],5,[(2,1),(577,1)],7,[(2,5),(3,2),(43,1)]),
  (6,[(2,2),(3,1),(11,1),(131,1)],6,[(2,1),(5,1),(7,1),(13,1)],7,[(2,2),(3,1),(11,1)]),
  (24,[(2,3),(3,2),(31,2)],11,[(2,1),(5,1),(11,1),(17,1)],10,[(2,3),(3,2),(31,2)]),
  (180,[(2,4),(3,2),(5,1),(7,1),(103,1)],17,[(2,1),(19,2)],23,[(2,4),(3,2),(5,1),(7,1)]),
  (72,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (37,[(2,1),(3,1),(13,1),(37,2)],2,[(2,2),(5,1),(19,1)],5,[(2,1),(3,1),(13,1),(37,2)]),
  (1680,[(2,4),(3,1),(5,1),(7,1),(2887,1)],13,[(2,1),(853,1),(2843,1)],11,[(2,4),(3,1),(5,1),(7,1),(2887,1)]),
  (15,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (78,[(2,1),(3,4),(13,1),(107,1)],2,[(2,2),(5,1),(19,1),(593,1)],3,[(2,1),(3,4),(13,1)]),
  (54,[(2,2),(3,3),(5,1),(17,2)],2,[(2,1),(7,1),(71,1)],2,[(2,2),(3,3),(5,1)]),
  (90,[(2,1),(3,2),(5,1),(7,2),(59,1)],2,[(2,2),(29,1),(2243,1)],6,[(2,1),(3,2),(5,1),(7,2)]),
  (16,[(2,6),(3,1),(241,1)],7,[(2,1),(5,1),(7,1),(661,1)],5,[(2,6),(3,1),(241,1)]),
  (36,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (468,[(2,3),(3,2),(13,1),(1447,1)],11,[(2,1),(5,1),(17,1),(31,1)],7,[(2,3),(3,2),(13,1),(1447,1)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (27,[(2,4),(3,3),(181,1)],11,[(2,1),(5,1),(7,1),(1117,1)],5,[(2,4),(3,3)]),
  (1890,[(2,1),(3,3),(5,1),(7,1),(2897,1)],3,[(2,10),(5347,1)],2,[(2,1),(3,3),(5,1),(7,1),(2897,1)]),
  (39,[(2,1),(3,3),(7,1),(13,1),(23,1)],2,[(2,2),(5,1),(5651,1)],3,[(2,1),(3,3),(7,1)]),
  (18,[(2,1),(3,2),(13,1),(223,1)],3,[(2,2),(5,1),(2609,1)],3,[(2,1),(3,2),(13,1)]),
  (48,[(2,6),(3,1),(5,2),(29,1)],7,[(2,1),(79,1),(881,1)],21,[(2,6),(3,1),(5,2)]),
  (368,[(2,4),(3,1),(23,1),(967,1)],5,[(2,1),(17,2),(1847,1)],7,[(2,4),(3,1),(23,1)]),
  (294,[(2,2),(3,1),(7,2),(1451,1)],2,[(2,1),(127,1),(3359,1)],2,[(2,2),(3,1),(7,2),(1451,1)]),
  (1104,[(2,4),(3,1),(23,1),(2903,1)],13,[(2,1),(5,1),(53,1),(6047,1)],7,[(2,4),(3,1),(23,1),(2903,1)]),
  (12,[(2,5),(3,2),(11,2)],7,[(2,1),(7,1),(19,1)],7,[(2,5),(3,2)]),
  (18,[(2,1),(3,2),(5,1),(7,1),(83,1)],3,[(2,6),(19,1)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(1453,1)],3,[(2,3),(53,1),(3187,1)],2,[(2,1),(3,1),(5,1),(31,1),(1453,1)]),
  (14,[(2,1),(3,2),(7,1),(17,1),(19,1)],3,[(2,3),(5087,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (204,[(2,4),(3,1),(17,1),(727,1)],7,[(2,1),(5,1),(11,1),(5393,1)],5,[(2,4),(3,1),(17,1)]),
  (1008,[(2,4),(3,2),(7,1),(2909,1)],11,[(2,1),(5,1),(11,1),(19,1)],5,[(2,4),(3,2),(7,1),(2909,1)]),
  (5,[(2,1),(3,1),(5,2),(97,1)],2,[(2,2),(3637,1)],3,[(2,1),(3,1),(5,2)]),
  (600,[(2,3),(3,1),(5,2),(41,1),(71,1)],14,[(2,1),(7,1),(73,1),(1709,1)],7,[(2,3),(3,1),(5,2),(41,1)])
]

private lemma c39 (n : ℕ) (l0 : 2862 ≤ n) (r0 : n < 2912) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2862 ch39 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch39] using r0)

private def ch40 : List Row := [
  (21,[(2,5),(3,1),(7,2),(13,1)],31,[(2,1),(5,2),(1223,1)],10,[(2,5),(3,1),(7,2)]),
  (304,[(2,4),(3,1),(19,1),(971,1)],7,[(2,1),(5,2),(89,1)],10,[(2,4),(3,1),(19,1),(971,1)]),
  (42,[(2,2),(3,1),(7,1),(31,1),(47,1)],2,[(2,1),(11,1),(5563,1)],2,[(2,2),(3,1),(7,1),(31,1)]),
  (6,[(2,1),(3,1),(5,1),(11,1),(53,1)],3,[(2,4),(1093,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (22,[(2,3),(3,6),(11,1)],17,[(2,1),(5,2),(1283,1)],5,[(2,3),(3,6)]),
  (1224,[(2,3),(3,2),(17,1),(2917,1)],7,[(2,1),(7,1),(181,1)],7,[(2,3),(3,2),(17,1),(2917,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(1459,1)],2,[(2,2),(127,1),(2671,1)],3,[(2,1),(3,1),(5,1),(31,1),(1459,1)]),
  (18,[(2,1),(3,3),(7,1),(139,1)],2,[(2,2),(5,1),(37,1)],3,[(2,1),(3,3),(7,1)]),
  (87,[(2,3),(3,1),(5,1),(29,1),(73,1)],7,[(2,1),(71,1),(1789,1)],11,[(2,3),(3,1),(5,1),(29,1)]),
  (12,[(2,2),(3,1),(23,1),(127,1)],2,[(2,1),(5,2),(701,1)],2,[(2,2),(3,1),(23,1)]),
  (34,[(2,2),(3,1),(17,1),(487,1)],2,[(2,1),(13,1),(3821,1)],11,[(2,2),(3,1),(17,1),(487,1)]),
  (36,[(2,2),(3,2),(37,1),(79,1)],5,[(2,1),(11,1),(4783,1)],2,[(2,2),(3,2),(37,1)]),
  (30,[(2,3),(3,1),(5,1),(17,1),(43,1)],7,[(2,1),(61,1),(719,1)],11,[(2,3),(3,1),(5,1),(17,1)]),
  (2,[(2,1),(3,2),(5,2),(13,1)],3,[(2,3),(17,1)],2,[(2,1),(3,2),(5,2)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(11,1),(19,1)],3,[(2,4),(13,1),(211,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (1050,[(2,1),(3,1),(5,2),(7,1),(2927,1)],2,[(2,2),(89,2)],3,[(2,1),(3,1),(5,2),(7,1),(2927,1)]),
  (19,[(2,4),(3,1),(19,1),(61,1)],7,[(2,1),(5,1),(5563,1)],5,[(2,4),(3,1),(19,1)]),
  (90,[(2,1),(3,2),(5,1),(29,1),(101,1)],3,[(2,3),(83,1)],2,[(2,1),(3,2),(5,1),(29,1)]),
  (66,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (140,[(2,2),(3,1),(5,1),(7,1),(977,1)],2,[(2,1),(199,1),(1031,1)],2,[(2,2),(3,1),(5,1),(7,1),(977,1)]),
  (234,[(2,3),(3,2),(13,1),(733,1)],5,[(2,1),(17,2),(1187,1)],7,[(2,3),(3,2),(13,1)]),
  (306,[(2,1),(3,2),(7,1),(17,1),(419,1)],3,[(2,3),(43,1),(2609,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (32,[(2,6),(3,2),(163,1)],5,[(2,1),(13,1),(23,1)],14,[(2,6),(3,2)]),
  (450,[(2,1),(3,2),(5,3),(587,1)],2,[(2,2),(11,1),(13,1),(2309,1)],3,[(2,1),(3,2),(5,3)]),
  (63,[(2,3),(3,2),(7,1),(367,1)],5,[(2,1),(23,1),(4021,1)],13,[(2,3),(3,2),(7,1)]),
  (24,[(2,3),(3,2),(11,1),(89,1)],5,[(2,1),(13,1),(2711,1)],17,[(2,3),(3,2),(11,1)]),
  (51,[(2,1),(3,1),(13,1),(17,1),(113,1)],2,[(2,2),(47,1),(797,1)],3,[(2,1),(3,1),(13,1),(17,1)]),
  (2418,[(2,1),(3,1),(13,1),(31,1),(2939,1)],2,[(2,2),(5,3),(61,1)],5,[(2,1),(3,1),(13,1),(31,1),(2939,1)]),
  (2,[(2,3),(3,1),(5,1),(7,2)],11,[(2,1),(2939,1)],22,[(2,3),(3,1),(5,1)]),
  (60,[(2,2),(3,1),(5,1),(17,1),(173,1)],2,[(2,1),(83,1),(1063,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (330,[(2,2),(3,1),(5,1),(11,1),(1471,1)],2,[(2,1),(7,1),(31,1),(2237,1)],6,[(2,2),(3,1),(5,1),(11,1),(1471,1)]),
  (6,[(2,1),(3,4),(109,1)],3,[(2,3),(2207,1)],3,[(2,1),(3,4)]),
  (90,[(2,8),(3,2),(5,1),(23,1)],7,[(2,1),(137,1),(967,1)],13,[(2,8),(3,2)]),
  (168,[(2,3),(3,1),(5,1),(7,1),(19,1),(31,1)],11,[(2,1),(11,1),(43,1)],29,[(2,3),(3,1),(5,1),(7,1)]),
  (40,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (96,[(2,5),(3,1),(7,1),(421,1)],13,[(2,1),(5,1),(19,1),(1489,1)],5,[(2,5),(3,1),(7,1)]),
  (96,[(2,7),(3,1),(11,1),(67,1)],5,[(2,1),(71,1),(1993,1)],14,[(2,7),(3,1),(11,1)]),
  (182,[(2,1),(3,1),(7,1),(13,1),(983,1)],2,[(2,2),(109,1),(1231,1)],7,[(2,1),(3,1),(7,1),(13,1),(983,1)]),
  (45,[(2,1),(3,2),(5,3),(59,1)],10,[(2,2),(7,1),(11,1),(431,1)],3,[(2,1),(3,2),(5,3)]),
  (762,[(2,1),(3,1),(13,1),(127,1),(227,1)],3,[(2,2),(5,1),(29,1),(3877,1)],3,[(2,1),(3,1),(13,1),(127,1)]),
  (15,[(2,3),(3,3),(5,1),(41,1)],7,[(2,1),(13,2)],7,[(2,3),(3,3)]),
  (1620,[(2,2),(3,4),(5,1),(2953,1)],2,[(2,1),(19,1),(31,2)],2,[(2,2),(3,4),(5,1),(2953,1)]),
  (12,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (24,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (1098,[(2,3),(3,2),(61,1),(739,1)],5,[(2,1),(1033,1)],7,[(2,3),(3,2),(61,1)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(2957,1)],11,[(2,1),(809,1),(2851,1)],7,[(2,3),(3,1),(5,1),(13,1),(2957,1)]),
  (4,[(2,3),(3,1),(17,1),(29,1)],7,[(2,1),(5,1),(7,1),(13,2)],5,[(2,3),(3,1),(17,1)]),
  (12,[(2,2),(3,1),(11,1),(269,1)],2,[(2,1),(41,1),(433,1)],2,[(2,2),(3,1),(11,1),(269,1)]),
  (18,[(2,5),(3,2),(5,1),(37,1)],7,[(2,1),(17,1),(1567,1)],11,[(2,5),(3,2)]),
  (8,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)])
]

private lemma c40 (n : ℕ) (l0 : 2912 ≤ n) (r0 : n < 2962) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2912 ch40 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch40] using r0)

private def ch41 : List Row := [
  (264,[(2,4),(3,1),(11,1),(1481,1)],5,[(2,1),(17,1),(109,1)],7,[(2,4),(3,1),(11,1),(1481,1)]),
  (1590,[(2,1),(3,1),(5,1),(53,1),(2963,1)],13,[(2,8),(7,1),(11,1)],2,[(2,1),(3,1),(5,1),(53,1),(2963,1)]),
  (7,[(2,2),(3,1),(7,1),(13,1),(19,1)],5,[(2,1),(11,1),(23,1)],2,[(2,2),(3,1),(7,1),(13,1)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(593,1)],2,[(2,2),(17,1),(19,1)],6,[(2,1),(3,1),(5,1),(13,1),(593,1)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(1483,1)],13,[(2,1),(139,1),(4481,1)],31,[(2,3),(3,1),(5,1),(7,1),(1483,1)]),
  (96,[(2,5),(3,2),(23,1),(43,1)],7,[(2,1),(5,1),(7,1),(13,1)],7,[(2,5),(3,2),(23,1)]),
  (9,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (1320,[(2,3),(3,1),(5,1),(11,1),(2969,1)],13,[(2,1),(17,1),(73,1)],7,[(2,3),(3,1),(5,1),(11,1),(2969,1)]),
  (1,[(2,1),(3,3),(5,1),(11,1)],3,[(2,3),(7,1)],10,[(2,1),(3,3),(5,1)]),
  (1950,[(2,1),(3,1),(5,2),(13,1),(2971,1)],3,[(2,3),(181,1),(4001,1)],15,[(2,1),(3,1),(5,2),(13,1),(2971,1)]),
  (144,[(2,6),(3,2),(743,1)],5,[(2,1),(7,2),(11,1)],7,[(2,6),(3,2),(743,1)]),
  (160,[(2,5),(3,1),(5,1),(991,1)],7,[(2,1),(7,1),(61,1)],7,[(2,5),(3,1),(5,1),(991,1)]),
  (345,[(2,1),(3,1),(5,1),(23,1),(1487,1)],2,[(2,2),(179,1),(1433,1)],6,[(2,1),(3,1),(5,1),(23,1),(1487,1)]),
  (18,[(2,1),(3,2),(5,2),(7,1),(17,1)],2,[(2,2),(11,1),(1217,1)],3,[(2,1),(3,2),(5,2)]),
  (17,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (120,[(2,3),(3,1),(5,1),(13,1),(229,1)],7,[(2,1),(7,1),(17,1),(19,1)],23,[(2,3),(3,1),(5,1),(13,1)]),
  (561,[(2,1),(3,1),(11,1),(17,1),(1489,1)],3,[(2,9),(13,1)],2,[(2,1),(3,1),(11,1),(17,1),(1489,1)]),
  (22,[(2,1),(3,2),(11,1),(331,1)],3,[(2,16)],2,[(2,1),(3,2),(11,1),(331,1)]),
  (372,[(2,4),(3,1),(5,1),(31,1),(149,1)],7,[(2,1),(11,1),(41,1),(1229,1)],14,[(2,4),(3,1),(5,1),(31,1)]),
  (108,[(2,2),(3,3),(11,1),(271,1)],2,[(2,1),(17,2)],2,[(2,2),(3,3),(11,1)]),
  (11,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (96,[(2,5),(3,1),(19,1),(157,1)],5,[(2,1),(131,1),(1093,1)],7,[(2,5),(3,1),(19,1)]),
  (30,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (6,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (708,[(2,3),(3,1),(59,1),(1493,1)],5,[(2,1),(13,1),(17,1),(4783,1)],7,[(2,3),(3,1),(59,1),(1493,1)]),
  (96,[(2,5),(3,1),(29,1),(103,1)],11,[(2,1),(5,3),(31,1)],5,[(2,5),(3,1),(29,1)]),
  (9,[(2,2),(3,4),(83,1)],6,[(2,1),(5,1),(2689,1)],5,[(2,2),(3,4)]),
  (30,[(2,1),(3,1),(5,1),(7,2),(61,1)],2,[(2,2),(29,1),(773,1)],6,[(2,1),(3,1),(5,1),(7,2)]),
  (3,[(2,1),(3,1),(5,1),(13,1),(23,1)],3,[(2,3),(19,1)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (132,[(2,2),(3,2),(11,1),(997,1)],2,[(2,1),(5,1),(13,1),(3037,1)],2,[(2,2),(3,2),(11,1),(997,1)]),
  (24,[(2,7),(3,1),(11,1),(17,1)],5,[(2,1),(7,1),(23,1)],7,[(2,7),(3,1)]),
  (60,[(2,2),(3,1),(5,1),(41,1),(73,1)],2,[(2,1),(7,1),(101,1)],11,[(2,2),(3,1),(5,1),(41,1)]),
  (85,[(2,1),(3,1),(5,1),(17,1),(499,1)],3,[(2,3),(13,1),(2447,1)],12,[(2,1),(3,1),(5,1),(17,1)]),
  (54,[(2,1),(3,3),(5,1),(599,1)],3,[(2,6),(7,1)],2,[(2,1),(3,3),(5,1),(599,1)]),
  (78,[(2,3),(3,1),(7,1),(13,1),(107,1)],5,[(2,1),(331,1)],17,[(2,3),(3,1),(7,1),(13,1)]),
  (14,[(2,1),(3,4),(7,1),(37,1)],2,[(2,2),(17,1),(617,1)],6,[(2,1),(3,4),(7,1)]),
  (435,[(2,1),(3,1),(5,1),(29,1),(1499,1)],3,[(2,6),(7,1),(41,1)],10,[(2,1),(3,1),(5,1),(29,1),(1499,1)]),
  (1452,[(2,2),(3,1),(11,2),(2999,1)],2,[(2,1),(7,1),(61,1),(5099,1)],2,[(2,2),(3,1),(11,2),(2999,1)]),
  (1,[(2,3),(3,1),(5,3)],17,[(2,1),(1499,1)],14,[(2,3),(3,1),(5,3)]),
  (1092,[(2,2),(3,1),(7,1),(13,1),(3001,1)],2,[(2,1),(5,1),(17,1),(37,1)],2,[(2,2),(3,1),(7,1),(13,1),(3001,1)]),
  (390,[(2,2),(3,1),(5,1),(13,1),(19,1),(79,1)],2,[(2,1),(7,1),(241,1)],2,[(2,2),(3,1),(5,1),(13,1),(19,1)]),
  (34,[(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)],2,[(2,2),(5,2),(1021,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (348,[(2,4),(3,1),(29,1),(751,1)],7,[(2,1),(5,1),(107,1)],5,[(2,4),(3,1),(29,1)]),
  (216,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (77,[(2,1),(3,2),(7,1),(11,1),(167,1)],2,[(2,2),(5,1),(71,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (750,[(2,1),(3,1),(5,3),(31,1),(97,1)],3,[(2,4),(47,1),(2999,1)],2,[(2,1),(3,1),(5,3),(31,1)]),
  (6,[(2,7),(3,1),(47,1)],5,[(2,1),(7,1),(1289,1)],13,[(2,7),(3,1)]),
  (10,[(2,1),(3,1),(5,1),(17,1),(59,1)],3,[(2,3),(3761,1)],21,[(2,1),(3,1),(5,1),(17,1)]),
  (48,[(2,5),(3,1),(5,1),(7,1),(43,1)],11,[(2,1),(29,1),(47,1)],11,[(2,5),(3,1),(5,1)]),
  (1200,[(2,4),(3,1),(5,2),(3011,1)],7,[(2,1),(37,1),(157,1)],26,[(2,4),(3,1),(5,2),(3011,1)])
]

private lemma c41 (n : ℕ) (l0 : 2962 ≤ n) (r0 : n < 3012) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 2962 ch41 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch41] using r0)

private def ch42 : List Row := [
  (15,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (294,[(2,1),(3,1),(7,2),(23,1),(131,1)],3,[(2,2),(5,1),(13,1),(3407,1)],3,[(2,1),(3,1),(7,2),(23,1)]),
  (3,[(2,1),(3,1),(11,1),(137,1)],3,[(2,4),(5,1),(113,1)],3,[(2,1),(3,1),(11,1),(137,1)]),
  (70,[(2,1),(3,2),(5,2),(7,1),(67,1)],3,[(2,3),(23,1),(31,1)],3,[(2,1),(3,2),(5,2),(7,1)]),
  (45,[(2,3),(3,2),(5,1),(13,1),(29,1)],31,[(2,1),(11,1),(31,1)],7,[(2,3),(3,2),(5,1),(13,1)]),
  (174,[(2,1),(3,1),(7,1),(29,1),(431,1)],2,[(2,2),(37,1),(3547,1)],7,[(2,1),(3,1),(7,1),(29,1)]),
  (39,[(2,1),(3,2),(13,1),(503,1)],2,[(2,2),(5,2),(11,1)],3,[(2,1),(3,2),(13,1),(503,1)]),
  (1482,[(2,1),(3,1),(13,1),(19,1),(3019,1)],2,[(2,2),(263,1),(4253,1)],6,[(2,1),(3,1),(13,1),(19,1),(3019,1)]),
  (21,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (50,[(2,1),(3,1),(5,2),(19,1),(53,1)],3,[(2,3),(79,1)],2,[(2,1),(3,1),(5,2),(19,1)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(1511,1)],11,[(2,1),(19,1),(127,1)],11,[(2,3),(3,1),(5,1),(7,1),(1511,1)]),
  (2070,[(2,1),(3,2),(5,1),(23,1),(3023,1)],3,[(2,3),(7,1),(131,1)],2,[(2,1),(3,2),(5,1),(23,1),(3023,1)]),
  (80,[(2,8),(3,3),(5,1),(7,1)],13,[(2,1),(29,1),(43,1)],17,[(2,8),(3,3)]),
  (312,[(2,3),(3,1),(5,2),(11,2),(13,1)],17,[(2,1),(449,1),(1051,1)],7,[(2,3),(3,1),(5,2),(11,2)]),
  (27,[(2,1),(3,3),(17,1),(89,1)],2,[(2,2),(5,2),(19,1)],3,[(2,1),(3,3),(17,1)]),
  (190,[(2,1),(3,1),(5,1),(19,1),(1009,1)],3,[(2,3),(29,1),(37,1)],2,[(2,1),(3,1),(5,1),(19,1),(1009,1)]),
  (384,[(2,9),(3,1),(757,1)],7,[(2,1),(5,3),(4651,1)],5,[(2,9),(3,1)]),
  (258,[(2,1),(3,1),(13,1),(43,1),(233,1)],3,[(2,3),(5,1),(7,1),(2791,1)],3,[(2,1),(3,1),(13,1),(43,1)]),
  (11,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (258,[(2,1),(3,1),(7,1),(43,1),(433,1)],2,[(2,2),(137,1),(1427,1)],3,[(2,1),(3,1),(7,1),(43,1)]),
  (81,[(2,3),(3,4),(379,1)],11,[(2,1),(5,1),(41,1),(599,1)],7,[(2,3),(3,4)]),
  (20,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (63,[(2,1),(3,2),(7,1),(37,1),(41,1)],2,[(2,2),(5,1),(19,1),(503,1)],3,[(2,1),(3,2),(7,1),(37,1)]),
  (48,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (27,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (1290,[(2,1),(3,1),(5,1),(43,1),(3037,1)],3,[(2,5),(23,1),(5323,1)],14,[(2,1),(3,1),(5,1),(43,1),(3037,1)]),
  (45,[(2,1),(3,2),(5,1),(7,2),(31,1)],3,[(2,2),(11,1),(13,1)],7,[(2,1),(3,2),(5,1),(7,2)]),
  (182,[(2,1),(3,1),(7,1),(13,1),(1013,1)],3,[(2,3),(47,1),(1471,1)],12,[(2,1),(3,1),(7,1),(13,1),(1013,1)]),
  (21,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (1092,[(2,2),(3,1),(7,1),(13,1),(3041,1)],2,[(2,1),(5,1),(73,1),(4549,1)],5,[(2,2),(3,1),(7,1),(13,1),(3041,1)]),
  (6,[(2,2),(3,3),(13,2)],2,[(2,1),(5,3)],5,[(2,2),(3,3),(13,2)]),
  (126,[(2,1),(3,2),(7,1),(17,1),(179,1)],3,[(2,3),(11,1),(4357,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (75,[(2,2),(3,1),(5,2),(761,1)],2,[(2,1),(7,1),(23,1),(709,1)],6,[(2,2),(3,1),(5,2),(761,1)]),
  (2,[(2,1),(3,1),(5,1),(7,1),(29,1)],3,[(2,3),(761,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (360,[(2,4),(3,2),(5,1),(1523,1)],7,[(2,1),(349,1),(1571,1)],13,[(2,4),(3,2),(5,1),(1523,1)]),
  (120,[(2,3),(3,1),(5,1),(11,1),(277,1)],7,[(2,1),(7,3)],7,[(2,3),(3,1),(5,1),(11,1)]),
  (6,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (1728,[(2,6),(3,3),(3049,1)],7,[(2,1),(5,1),(11,1),(211,1)],10,[(2,6),(3,3),(3049,1)]),
  (27,[(2,1),(3,3),(5,2),(61,1)],3,[(2,2),(7,1),(17,1)],3,[(2,1),(3,3),(5,2)]),
  (28,[(2,2),(3,3),(7,1),(113,1)],2,[(2,1),(11,2),(353,1)],6,[(2,2),(3,3),(7,1)]),
  (6,[(2,3),(3,1),(7,1),(109,1)],13,[(2,1),(5,1),(1831,1)],10,[(2,3),(3,1),(7,1)]),
  (66,[(2,1),(3,1),(11,1),(43,1),(71,1)],3,[(2,3),(89,1)],7,[(2,1),(3,1),(11,1),(43,1)]),
  (57,[(2,1),(3,2),(19,1),(509,1)],2,[(2,2),(7,1),(6217,1)],6,[(2,1),(3,2),(19,1),(509,1)]),
  (60,[(2,2),(3,1),(5,2),(13,1),(47,1)],2,[(2,1),(37,1),(2477,1)],10,[(2,2),(3,1),(5,2),(13,1)]),
  (87,[(2,4),(3,1),(29,1),(191,1)],7,[(2,1),(5,1),(11,1),(2417,1)],5,[(2,4),(3,1),(29,1)]),
  (224,[(2,5),(3,1),(7,1),(1019,1)],5,[(2,1),(89,1),(3847,1)],11,[(2,5),(3,1),(7,1),(1019,1)]),
  (159,[(2,1),(3,1),(11,1),(53,1),(139,1)],3,[(2,2),(5,1),(7,1),(23,1)],11,[(2,1),(3,1),(11,1),(53,1)]),
  (162,[(2,1),(3,4),(7,1),(19,1),(23,1)],2,[(2,2),(229,1)],3,[(2,1),(3,4),(7,1)]),
  (4,[(2,4),(3,2),(5,1),(17,1)],13,[(2,1),(29,1),(211,1)],7,[(2,4),(3,2)]),
  (2508,[(2,2),(3,1),(11,1),(19,1),(3061,1)],2,[(2,1),(23,1),(157,1)],2,[(2,2),(3,1),(11,1),(19,1),(3061,1)])
]

private lemma c42 (n : ℕ) (l0 : 3012 ≤ n) (r0 : n < 3062) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3012 ch42 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch42] using r0)

private def ch43 : List Row := [
  (351,[(2,1),(3,3),(13,1),(1531,1)],3,[(2,3),(5,1),(97,1)],12,[(2,1),(3,3),(13,1),(1531,1)]),
  (120,[(2,3),(3,2),(5,1),(1021,1)],11,[(2,1),(37,1),(4967,1)],7,[(2,3),(3,2),(5,1),(1021,1)]),
  (27,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (66,[(2,1),(3,1),(5,1),(11,1),(613,1)],3,[(2,4),(47,1)],3,[(2,1),(3,1),(5,1),(11,1),(613,1)]),
  (2,[(2,2),(3,1),(7,1),(73,1)],2,[(2,1),(5,1),(613,1)],5,[(2,2),(3,1),(7,1)]),
  (2046,[(2,1),(3,1),(11,1),(31,1),(3067,1)],3,[(2,3),(5,1),(7,1),(73,1)],2,[(2,1),(3,1),(11,1),(31,1),(3067,1)]),
  (141,[(2,2),(3,1),(13,1),(47,1),(59,1)],2,[(2,1),(7,1),(11,1),(53,2)],2,[(2,2),(3,1),(13,1),(47,1)]),
  (28,[(2,2),(3,2),(7,1),(11,1),(31,1)],2,[(2,1),(5,1),(13,1),(661,1)],5,[(2,2),(3,2),(7,1),(11,1)]),
  (15,[(2,1),(3,1),(5,2),(307,1)],3,[(2,5),(1439,1)],3,[(2,1),(3,1),(5,2),(307,1)]),
  (240,[(2,4),(3,1),(5,1),(37,1),(83,1)],7,[(2,1),(401,1),(919,1)],13,[(2,4),(3,1),(5,1),(37,1)]),
  (5,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (180,[(2,2),(3,2),(5,1),(7,1),(439,1)],2,[(2,1),(193,1),(1433,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (18,[(2,2),(3,2),(29,1),(53,1)],2,[(2,1),(5,1),(11,1),(503,1)],6,[(2,2),(3,2),(29,1)]),
  (12,[(2,2),(3,2),(5,2),(41,1)],2,[(2,1),(19,1),(971,1)],2,[(2,2),(3,2),(5,2)]),
  (87,[(2,2),(3,1),(29,1),(769,1)],2,[(2,1),(5,1),(7,1),(3823,1)],2,[(2,2),(3,1),(29,1),(769,1)]),
  (714,[(2,1),(3,1),(7,1),(17,2),(181,1)],3,[(2,4),(61,1),(2251,1)],2,[(2,1),(3,1),(7,1),(17,2)]),
  (20,[(2,3),(3,4),(5,1),(19,1)],7,[(2,1),(7,1),(4397,1)],7,[(2,3),(3,4)]),
  (2340,[(2,2),(3,2),(5,1),(13,1),(3079,1)],2,[(2,1),(709,1),(5081,1)],7,[(2,2),(3,2),(5,1),(13,1),(3079,1)]),
  (3,[(2,3),(3,1),(5,1),(7,1),(11,1)],19,[(2,1),(31,1),(149,1)],13,[(2,3),(3,1),(5,1)]),
  (42,[(2,1),(3,2),(7,1),(13,1),(79,1)],3,[(2,3),(5,2),(647,1)],2,[(2,1),(3,2),(7,1),(13,1)]),
  (9,[(2,1),(3,2),(23,1),(67,1)],3,[(2,3),(3467,1)],3,[(2,1),(3,2),(23,1)]),
  (1200,[(2,4),(3,1),(5,2),(3083,1)],7,[(2,1),(7,3),(5393,1)],7,[(2,4),(3,1),(5,2),(3083,1)]),
  (10,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (132,[(2,2),(3,1),(5,1),(11,1),(617,1)],2,[(2,1),(7,1),(17,1),(29,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (432,[(2,5),(3,3),(1543,1)],7,[(2,1),(5,2),(7,1),(13,1)],5,[(2,5),(3,3),(1543,1)]),
  (6,[(2,1),(3,3),(7,3)],3,[(2,3),(5,1),(463,1)],3,[(2,1),(3,3),(7,3)]),
  (9,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (2808,[(2,3),(3,3),(13,1),(3089,1)],11,[(2,1),(5,1),(7,1),(17,1),(37,1)],5,[(2,3),(3,3),(13,1),(3089,1)]),
  (6,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (270,[(2,1),(3,3),(5,1),(11,1),(281,1)],3,[(2,3),(7,2),(2129,1)],2,[(2,1),(3,3),(5,1),(11,1)]),
  (324,[(2,4),(3,4),(773,1)],5,[(2,1),(13,1),(53,1)],11,[(2,4),(3,4)]),
  (250,[(2,1),(3,1),(5,3),(1031,1)],6,[(2,7),(7,1)],13,[(2,1),(3,1),(5,3),(1031,1)]),
  (3,[(2,1),(3,1),(7,1),(13,1),(17,1)],3,[(2,6),(5,1)],2,[(2,1),(3,1),(7,1),(13,1)]),
  (72,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (15,[(2,3),(3,3),(5,1),(43,1)],7,[(2,1),(7,1),(31,1)],7,[(2,3),(3,3)]),
  (60,[(2,2),(3,1),(5,1),(19,1),(163,1)],2,[(2,1),(53,1),(1753,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (774,[(2,2),(3,2),(43,1),(1549,1)],6,[(2,1),(5,2),(7,1),(13,1)],7,[(2,2),(3,2),(43,1),(1549,1)]),
  (140,[(2,2),(3,1),(5,1),(7,1),(1033,1)],2,[(2,1),(53,1),(4093,1)],2,[(2,2),(3,1),(5,1),(7,1),(1033,1)]),
  (12,[(2,4),(3,1),(5,2),(31,1)],7,[(2,1),(7,1),(2657,1)],7,[(2,4),(3,1),(5,2)]),
  (228,[(2,2),(3,1),(7,1),(19,1),(443,1)],2,[(2,1),(337,1),(1049,1)],10,[(2,2),(3,1),(7,1),(19,1)]),
  (9,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (1164,[(2,2),(3,1),(29,1),(97,1),(107,1)],6,[(2,1),(5,1),(251,1)],6,[(2,2),(3,1),(29,1),(97,1)]),
  (123,[(2,5),(3,1),(41,1),(97,1)],7,[(2,1),(5,1),(73,1)],5,[(2,5),(3,1),(41,1)]),
  (38,[(2,1),(3,3),(5,1),(19,1),(23,1)],2,[(2,2),(13,1),(2269,1)],3,[(2,1),(3,3),(5,1),(19,1)]),
  (342,[(2,2),(3,2),(19,1),(1553,1)],2,[(2,1),(5,3),(7,1)],2,[(2,2),(3,2),(19,1),(1553,1)]),
  (54,[(2,1),(3,3),(13,1),(239,1)],5,[(2,5),(7,2)],3,[(2,1),(3,3),(13,1)]),
  (10,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (1440,[(2,5),(3,2),(5,1),(3109,1)],7,[(2,1),(31,1),(163,1)],14,[(2,5),(3,2),(5,1),(3109,1)]),
  (63,[(2,1),(3,2),(5,1),(7,1),(311,1)],3,[(2,3),(19,1),(1289,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (52,[(2,2),(3,1),(13,1),(17,1),(61,1)],6,[(2,1),(5,1),(7,1),(2311,1)],5,[(2,2),(3,1),(13,1),(17,1)])
]

private lemma c43 (n : ℕ) (l0 : 3062 ≤ n) (r0 : n < 3112) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3062 ch43 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch43] using r0)

private def ch44 : List Row := [
  (126,[(2,4),(3,2),(7,1),(389,1)],13,[(2,1),(5,1),(113,1)],5,[(2,4),(3,2),(7,1)]),
  (36,[(2,2),(3,2),(11,1),(283,1)],2,[(2,1),(137,1),(409,1)],6,[(2,2),(3,2),(11,1)]),
  (33,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (492,[(2,2),(3,1),(5,1),(7,1),(41,1),(89,1)],2,[(2,1),(19,1),(31,1),(1301,1)],2,[(2,2),(3,1),(5,1),(7,1),(41,1)]),
  (30,[(2,3),(3,1),(5,1),(19,1),(41,1)],7,[(2,1),(7,1),(11,1),(607,1)],35,[(2,3),(3,1),(5,1),(19,1)]),
  (154,[(2,1),(3,1),(7,1),(11,1),(1039,1)],3,[(2,4),(19,1),(1579,1)],2,[(2,1),(3,1),(7,1),(11,1),(1039,1)]),
  (330,[(2,2),(3,1),(5,1),(11,1),(1559,1)],2,[(2,1),(499,1),(1031,1)],6,[(2,2),(3,1),(5,1),(11,1),(1559,1)]),
  (1152,[(2,7),(3,2),(3119,1)],7,[(2,1),(7,1),(17,1),(31,1)],7,[(2,7),(3,2),(3119,1)]),
  (1,[(2,4),(3,1),(5,1),(13,1)],7,[(2,1),(1559,1)],7,[(2,4),(3,1),(5,1)]),
  (1200,[(2,4),(3,1),(5,2),(3121,1)],17,[(2,1),(811,1),(2309,1)],14,[(2,4),(3,1),(5,2),(3121,1)]),
  (9,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)]),
  (26,[(2,1),(3,2),(13,1),(347,1)],2,[(2,2),(53,1),(383,1)],6,[(2,1),(3,2),(13,1),(347,1)]),
  (27,[(2,2),(3,3),(11,1),(71,1)],2,[(2,1),(181,1)],2,[(2,2),(3,3),(11,1)]),
  (42,[(2,1),(3,1),(5,5),(7,1)],3,[(2,4),(13,1),(631,1)],7,[(2,1),(3,1),(5,5)]),
  (85,[(2,1),(3,1),(5,1),(17,1),(521,1)],2,[(2,2),(181,1)],3,[(2,1),(3,1),(5,1),(17,1),(521,1)]),
  (30,[(2,1),(3,1),(5,1),(53,1),(59,1)],3,[(2,4),(11,1),(13,1)],2,[(2,1),(3,1),(5,1),(53,1)]),
  (180,[(2,5),(3,2),(5,1),(17,1),(23,1)],7,[(2,1),(7,1),(131,1)],13,[(2,5),(3,2),(5,1)]),
  (8,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (78,[(2,1),(3,1),(13,1),(31,1),(101,1)],5,[(2,3),(7,3)],14,[(2,1),(3,1),(13,1),(31,1)]),
  (10,[(2,3),(3,3),(5,1),(29,1)],7,[(2,1),(7,1),(2237,1)],7,[(2,3),(3,3)]),
  (174,[(2,1),(3,1),(13,1),(29,1),(241,1)],2,[(2,2),(5,1),(97,1)],3,[(2,1),(3,1),(13,1),(29,1)]),
  (468,[(2,3),(3,2),(13,1),(1567,1)],7,[(2,1),(5,1),(7,1),(23,1)],7,[(2,3),(3,2),(13,1),(1567,1)]),
  (2,[(2,1),(3,1),(5,1),(11,1),(19,1)],2,[(2,2),(1567,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (63,[(2,6),(3,2),(7,3)],5,[(2,1),(173,1),(571,1)],13,[(2,6),(3,2)]),
  (1200,[(2,4),(3,1),(5,2),(3137,1)],7,[(2,1),(11,1),(139,1)],23,[(2,4),(3,1),(5,2),(3137,1)]),
  (50,[(2,2),(3,1),(5,2),(523,1)],2,[(2,1),(7,2),(1601,1)],6,[(2,2),(3,1),(5,2),(523,1)]),
  (42,[(2,1),(3,1),(7,1),(43,1),(73,1)],2,[(2,2),(23,1),(1433,1)],3,[(2,1),(3,1),(7,1),(43,1)]),
  (3,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (48,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (306,[(2,2),(3,2),(17,1),(1571,1)],2,[(2,1),(5,2),(7,1),(41,1)],2,[(2,2),(3,2),(17,1),(1571,1)]),
  (36,[(2,2),(3,2),(7,1),(449,1)],2,[(2,1),(11,1),(37,1)],10,[(2,2),(3,2),(7,1),(449,1)]),
  (3,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (30,[(2,1),(3,1),(5,2),(17,1),(37,1)],2,[(2,2),(103,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (3,[(2,1),(3,1),(11,2),(13,1)],2,[(2,2),(7,1),(337,1)],22,[(2,1),(3,1),(11,2)]),
  (136,[(2,3),(3,1),(17,1),(1049,1)],7,[(2,1),(5,1),(127,1)],5,[(2,3),(3,1),(17,1),(1049,1)]),
  (264,[(2,5),(3,1),(11,1),(787,1)],13,[(2,1),(5,1),(41,1),(2027,1)],5,[(2,5),(3,1),(11,1)]),
  (60,[(2,2),(3,1),(5,1),(47,1),(67,1)],2,[(2,1),(17,1),(5557,1)],2,[(2,2),(3,1),(5,1),(47,1)]),
  (2,[(2,2),(3,2),(5,2),(7,1)],2,[(2,1),(47,1)],10,[(2,2),(3,2),(5,2)]),
  (12,[(2,2),(3,1),(23,1),(137,1)],6,[(2,1),(5,1),(19,1),(199,1)],2,[(2,2),(3,1),(23,1)]),
  (6,[(2,5),(3,1),(197,1)],14,[(2,1),(5,1),(31,1)],7,[(2,5),(3,1),(197,1)]),
  (136,[(2,3),(3,1),(17,1),(1051,1)],5,[(2,1),(7,1),(109,1)],14,[(2,3),(3,1),(17,1),(1051,1)]),
  (90,[(2,2),(3,2),(5,1),(19,1),(83,1)],2,[(2,1),(71,1),(1999,1)],6,[(2,2),(3,2),(5,1),(19,1)]),
  (54,[(2,1),(3,3),(5,1),(631,1)],3,[(2,7),(11,3)],11,[(2,1),(3,3),(5,1),(631,1)]),
  (33,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(11,1),(41,1)],3,[(2,5),(13,1),(683,1)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (756,[(2,3),(3,3),(7,1),(1579,1)],5,[(2,1),(17,1),(23,1),(43,1)],17,[(2,3),(3,3),(7,1),(1579,1)]),
  (22,[(2,1),(3,5),(11,1),(13,1)],3,[(2,3),(7,1),(17,1)],2,[(2,1),(3,5)]),
  (36,[(2,5),(3,2),(5,1),(79,1)],7,[(2,1),(23,1),(2473,1)],11,[(2,5),(3,2),(5,1)]),
  (42,[(2,1),(3,1),(7,1),(29,1),(109,1)],3,[(2,3),(5,1),(3319,1)],11,[(2,1),(3,1),(7,1),(29,1)])
]

private lemma c44 (n : ℕ) (l0 : 3112 ≤ n) (r0 : n < 3162) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3112 ch44 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch44] using r0)

private def ch45 : List Row := [
  (16,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (2214,[(2,1),(3,3),(41,1),(3163,1)],3,[(2,8),(5,1),(5471,1)],5,[(2,1),(3,3),(41,1),(3163,1)]),
  (27,[(2,2),(3,3),(7,1),(113,1)],2,[(2,1),(11,2),(353,1)],6,[(2,2),(3,3),(7,1)]),
  (30,[(2,1),(3,2),(5,2),(211,1)],2,[(2,2),(7,1),(3391,1)],6,[(2,1),(3,2),(5,2)]),
  (330,[(2,2),(3,1),(5,1),(11,1),(1583,1)],2,[(2,1),(7,3),(1523,1)],10,[(2,2),(3,1),(5,1),(11,1),(1583,1)]),
  (1380,[(2,2),(3,1),(5,1),(23,1),(3167,1)],2,[(2,1),(953,1),(2293,1)],6,[(2,2),(3,1),(5,1),(23,1),(3167,1)]),
  (1,[(2,5),(3,2),(11,1)],5,[(2,1),(1583,1)],7,[(2,5),(3,2)]),
  (2088,[(2,3),(3,2),(29,1),(3169,1)],7,[(2,1),(5,1),(13,1),(23,1)],5,[(2,3),(3,2),(29,1),(3169,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (20,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (9,[(2,2),(3,2),(13,1),(61,1)],2,[(2,1),(7,1),(2039,1)],2,[(2,2),(3,2),(13,1)]),
  (30,[(2,1),(3,1),(5,1),(19,1),(167,1)],2,[(2,2),(53,1),(449,1)],13,[(2,1),(3,1),(5,1),(19,1)]),
  (105,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (42,[(2,1),(3,1),(5,2),(7,1),(127,1)],2,[(2,2),(17,1),(37,1)],3,[(2,1),(3,1),(5,2),(7,1)]),
  (90,[(2,4),(3,2),(5,1),(397,1)],7,[(2,1),(7,1),(17,1),(1201,1)],11,[(2,4),(3,2),(5,1)]),
  (40,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (264,[(2,4),(3,1),(7,1),(11,1),(227,1)],17,[(2,1),(5,1),(53,1),(1583,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (18,[(2,1),(3,2),(11,1),(17,2)],2,[(2,2),(5,1),(2861,1)],3,[(2,1),(3,2),(11,1),(17,2)]),
  (2,[(2,3),(3,1),(5,1),(53,1)],13,[(2,1),(11,1),(17,2)],19,[(2,3),(3,1),(5,1)]),
  (1410,[(2,1),(3,1),(5,1),(47,1),(3181,1)],3,[(2,3),(7,1),(13,1),(61,1)],2,[(2,1),(3,1),(5,1),(47,1),(3181,1)]),
  (405,[(2,1),(3,4),(5,1),(37,1),(43,1)],2,[(2,2),(107,1),(3011,1)],6,[(2,1),(3,4),(5,1),(37,1)]),
  (196,[(2,2),(3,1),(7,2),(1061,1)],2,[(2,1),(17,1),(59,1)],2,[(2,2),(3,1),(7,2),(1061,1)]),
  (72,[(2,7),(3,2),(199,1)],5,[(2,1),(83,1),(1381,1)],7,[(2,7),(3,2)]),
  (18,[(2,1),(3,2),(5,1),(7,2),(13,1)],3,[(2,4),(3583,1)],2,[(2,1),(3,2),(5,1),(7,2)]),
  (18,[(2,2),(3,5),(59,1)],2,[(2,1),(53,1),(541,1)],2,[(2,2),(3,5)]),
  (2304,[(2,8),(3,2),(3187,1)],5,[(2,1),(7,2),(31,1)],11,[(2,8),(3,2),(3187,1)]),
  (210,[(2,3),(3,1),(5,1),(7,1),(797,1)],13,[(2,1),(37,1),(83,1)],11,[(2,3),(3,1),(5,1),(7,1)]),
  (288,[(2,5),(3,3),(1063,1)],13,[(2,1),(5,1),(29,1),(3167,1)],5,[(2,5),(3,3),(1063,1)]),
  (6,[(2,2),(3,1),(5,1),(11,1),(29,1)],2,[(2,1),(7,1),(1367,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (1368,[(2,3),(3,2),(19,1),(3191,1)],5,[(2,1),(401,1),(5443,1)],7,[(2,3),(3,2),(19,1),(3191,1)]),
  (20,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (30,[(2,1),(3,1),(5,1),(31,1),(103,1)],2,[(2,2),(7,1),(11,1),(311,1)],3,[(2,1),(3,1),(5,1),(31,1)]),
  (345,[(2,1),(3,1),(5,1),(23,1),(1597,1)],3,[(2,3),(181,1)],2,[(2,1),(3,1),(5,1),(23,1),(1597,1)]),
  (36,[(2,2),(3,4),(5,1),(71,1)],2,[(2,1),(131,1),(439,1)],2,[(2,2),(3,4),(5,1)]),
  (18,[(2,3),(3,2),(17,1),(47,1)],5,[(2,1),(7,2),(587,1)],7,[(2,3),(3,2),(17,1)]),
  (804,[(2,2),(3,1),(23,1),(67,1),(139,1)],2,[(2,1),(7,1),(13,1),(29,1)],10,[(2,2),(3,1),(23,1),(67,1)]),
  (14,[(2,2),(3,1),(7,1),(13,1),(41,1)],6,[(2,1),(5,1),(11,2)],5,[(2,2),(3,1),(7,1),(13,1)]),
  (162,[(2,1),(3,4),(7,1),(457,1)],2,[(2,2),(23,1),(43,1)],3,[(2,1),(3,4),(7,1)]),
  (42,[(2,8),(3,1),(5,2),(7,1)],11,[(2,1),(11,1),(41,1)],13,[(2,8),(3,1)]),
  (70,[(2,1),(3,1),(5,1),(7,1),(11,1),(97,1)],3,[(2,2),(13,1),(31,1)],6,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (651,[(2,1),(3,1),(7,1),(31,1),(1601,1)],2,[(2,2),(5,3),(11,1)],6,[(2,1),(3,1),(7,1),(31,1),(1601,1)]),
  (1530,[(2,1),(3,2),(5,1),(17,1),(3203,1)],2,[(2,2),(7,2),(11,1),(2273,1)],3,[(2,1),(3,2),(5,1),(17,1),(3203,1)]),
  (12,[(2,4),(3,3),(89,1)],5,[(2,1),(47,1),(409,1)],13,[(2,4),(3,3)]),
  (306,[(2,1),(3,2),(5,1),(17,1),(641,1)],3,[(2,3),(7,1),(83,1)],3,[(2,1),(3,2),(5,1),(17,1)]),
  (30,[(2,2),(3,1),(5,1),(7,1),(229,1)],2,[(2,1),(19,1),(2531,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (294,[(2,1),(3,2),(7,2),(1069,1)],3,[(2,3),(19,1),(6203,1)],7,[(2,1),(3,2),(7,2),(1069,1)]),
  (99,[(2,3),(3,2),(11,1),(401,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,2),(11,1)]),
  (1848,[(2,3),(3,1),(7,1),(11,1),(3209,1)],23,[(2,1),(5,1),(347,1)],15,[(2,3),(3,1),(7,1),(11,1),(3209,1)]),
  (3,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (222,[(2,1),(3,1),(13,2),(19,1),(37,1)],7,[(2,3),(5,1),(71,1)],2,[(2,1),(3,1),(13,2)])
]

private lemma c45 (n : ℕ) (l0 : 3162 ≤ n) (r0 : n < 3212) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3162 ch45 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch45] using r0)

private def ch46 : List Row := [
  (114,[(2,3),(3,1),(11,1),(19,1),(73,1)],5,[(2,1),(223,1),(821,1)],17,[(2,3),(3,1),(11,1),(19,1)]),
  (40,[(2,3),(3,3),(5,1),(7,1),(17,1)],23,[(2,1),(13,1),(4943,1)],22,[(2,3),(3,3),(5,1)]),
  (1110,[(2,2),(3,1),(5,1),(37,1),(1607,1)],2,[(2,1),(13,1),(43,1),(3191,1)],2,[(2,2),(3,1),(5,1),(37,1)]),
  (72,[(2,3),(3,2),(5,1),(643,1)],17,[(2,1),(13,1),(29,1)],7,[(2,3),(3,2),(5,1),(643,1)]),
  (32,[(2,9),(3,1),(67,1)],7,[(2,1),(5,1),(41,1)],5,[(2,9)]),
  (1596,[(2,2),(3,1),(7,1),(19,1),(3217,1)],2,[(2,1),(5,1),(367,1)],2,[(2,2),(3,1),(7,1),(19,1),(3217,1)]),
  (324,[(2,3),(3,4),(1609,1)],7,[(2,1),(5,1),(41,1),(2543,1)],5,[(2,3),(3,4),(1609,1)]),
  (10,[(2,1),(3,1),(5,1),(29,1),(37,1)],2,[(2,2),(13,1),(619,1)],6,[(2,1),(3,1),(5,1),(29,1)]),
  (72,[(2,5),(3,2),(5,1),(7,1),(23,1)],11,[(2,1),(19,1),(6101,1)],19,[(2,5),(3,2),(5,1)]),
  (1440,[(2,5),(3,2),(5,1),(3221,1)],7,[(2,1),(11,1),(43,1),(4903,1)],7,[(2,5),(3,2),(5,1),(3221,1)]),
  (44,[(2,3),(3,2),(11,1),(179,1)],5,[(2,1),(73,1),(971,1)],14,[(2,3),(3,2),(11,1)]),
  (60,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (102,[(2,4),(3,1),(13,1),(17,1),(31,1)],7,[(2,1),(7,1),(83,1)],7,[(2,4),(3,1),(13,1)]),
  (2,[(2,1),(3,1),(5,2),(43,1)],3,[(2,4),(13,1)],3,[(2,1),(3,1),(5,2)]),
  (495,[(2,1),(3,2),(5,1),(11,1),(1613,1)],2,[(2,2),(7,1),(13,1),(41,1)],3,[(2,1),(3,2),(5,1),(11,1),(1613,1)]),
  (324,[(2,2),(3,4),(7,1),(461,1)],2,[(2,1),(37,1),(71,1)],2,[(2,2),(3,4),(7,1)]),
  (11,[(2,2),(3,1),(11,1),(269,1)],2,[(2,1),(41,1),(433,1)],2,[(2,2),(3,1),(11,1),(269,1)]),
  (1248,[(2,5),(3,1),(13,1),(3229,1)],19,[(2,1),(5,1),(79,1),(5101,1)],5,[(2,5),(3,1),(13,1),(3229,1)]),
  (78,[(2,2),(3,1),(5,1),(13,1),(17,1),(19,1)],2,[(2,1),(103,1),(1223,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (32,[(2,5),(3,2),(359,1)],7,[(2,1),(5,1),(7,2)],5,[(2,5),(3,2),(359,1)]),
  (69,[(2,5),(3,1),(23,1),(101,1)],5,[(2,1),(7,1),(17,1),(937,1)],7,[(2,5),(3,1),(23,1)]),
  (84,[(2,2),(3,1),(7,1),(53,1),(61,1)],2,[(2,1),(5,1),(13,1),(2089,1)],5,[(2,2),(3,1),(7,1),(53,1)]),
  (7,[(2,1),(3,1),(7,3),(11,1)],2,[(2,2),(5659,1)],6,[(2,1),(3,1),(7,3)]),
  (108,[(2,2),(3,3),(5,1),(647,1)],2,[(2,1),(73,1),(2393,1)],2,[(2,2),(3,3),(5,1),(647,1)]),
  (372,[(2,4),(3,1),(31,1),(809,1)],7,[(2,1),(5,1),(7,1),(29,1)],5,[(2,4),(3,1),(31,1)]),
  (6,[(2,1),(3,2),(13,1),(83,1)],3,[(2,2),(5,1),(971,1)],3,[(2,1),(3,2),(13,1)]),
  (735,[(2,1),(3,1),(5,1),(7,2),(1619,1)],3,[(2,3),(521,1)],7,[(2,1),(3,1),(5,1),(7,2),(1619,1)]),
  (30,[(2,1),(3,1),(5,1),(41,1),(79,1)],3,[(2,4),(6073,1)],10,[(2,1),(3,1),(5,1),(41,1)]),
  (3,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(463,1)],3,[(2,3),(19,2)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (270,[(2,2),(3,3),(5,1),(1621,1)],2,[(2,1),(541,1)],2,[(2,2),(3,3),(5,1),(1621,1)]),
  (26,[(2,1),(3,1),(13,1),(23,1),(47,1)],2,[(2,2),(107,1)],6,[(2,1),(3,1),(13,1),(23,1)]),
  (228,[(2,4),(3,1),(19,1),(811,1)],7,[(2,1),(5,1),(37,1),(1999,1)],15,[(2,4),(3,1),(19,1)]),
  (6,[(2,1),(3,1),(5,1),(11,1),(59,1)],2,[(2,2),(31,1),(157,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (30,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (96,[(2,5),(3,1),(17,1),(191,1)],7,[(2,1),(5,1),(7,1),(61,1)],7,[(2,5),(3,1),(17,1)]),
  (21,[(2,4),(3,1),(7,2),(29,1)],5,[(2,1),(67,1),(509,1)],13,[(2,4),(3,1),(7,2)]),
  (32,[(2,5),(3,2),(19,2)],5,[(2,1),(227,1)],7,[(2,5),(3,2),(19,2)]),
  (30,[(2,2),(3,1),(5,4),(13,1)],2,[(2,1),(29,1),(41,2)],7,[(2,2),(3,1),(5,4)]),
  (1140,[(2,2),(3,1),(5,1),(19,1),(3251,1)],2,[(2,1),(47,1),(89,1)],6,[(2,2),(3,1),(5,1),(19,1),(3251,1)]),
  (15,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (1770,[(2,1),(3,1),(5,1),(59,1),(3253,1)],3,[(2,4),(7,1),(101,1)],2,[(2,1),(3,1),(5,1),(59,1),(3253,1)]),
  (483,[(2,1),(3,1),(7,1),(23,1),(1627,1)],6,[(2,5),(5,1),(11,1)],2,[(2,1),(3,1),(7,1),(23,1),(1627,1)]),
  (20,[(2,2),(3,1),(5,2),(7,1),(31,1)],2,[(2,1),(11,2),(269,1)],2,[(2,2),(3,1),(5,2)]),
  (3,[(2,3),(3,1),(11,1),(37,1)],5,[(2,1),(19,1),(257,1)],13,[(2,3),(3,1),(11,1)]),
  (1140,[(2,2),(3,1),(5,1),(19,1),(3257,1)],2,[(2,1),(601,1),(3089,1)],7,[(2,2),(3,1),(5,1),(19,1),(3257,1)]),
  (11,[(2,1),(3,2),(11,1),(181,1)],2,[(2,2),(17,2)],6,[(2,1),(3,2),(11,1)]),
  (2418,[(2,1),(3,1),(13,1),(31,1),(3259,1)],3,[(2,2),(5,1),(23,1),(37,1)],6,[(2,1),(3,1),(13,1),(31,1),(3259,1)]),
  (57,[(2,2),(3,1),(5,1),(19,1),(163,1)],2,[(2,1),(53,1),(1753,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (238,[(2,1),(3,1),(7,1),(17,1),(1087,1)],2,[(2,2),(11,1),(31,1)],3,[(2,1),(3,1),(7,1),(17,1),(1087,1)])
]

private lemma c46 (n : ℕ) (l0 : 3212 ≤ n) (r0 : n < 3262) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3212 ch46 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch46] using r0)

private def ch47 : List Row := [
  (30,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (240,[(2,4),(3,1),(5,1),(13,1),(251,1)],7,[(2,1),(7,2),(61,1)],7,[(2,4),(3,1),(5,1),(13,1)]),
  (8,[(2,9),(3,1),(17,1)],7,[(2,1),(5,1),(7,1),(373,1)],5,[(2,9)]),
  (132,[(2,2),(3,1),(5,1),(11,1),(653,1)],2,[(2,1),(229,1),(941,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (15,[(2,1),(3,1),(5,1),(23,1),(71,1)],2,[(2,2),(37,1),(331,1)],6,[(2,1),(3,1),(5,1),(23,1)]),
  (54,[(2,1),(3,6),(11,2)],3,[(2,5),(37,1)],2,[(2,1),(3,6)]),
  (51,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (162,[(2,1),(3,4),(7,1),(467,1)],3,[(2,3),(53,1),(1249,1)],2,[(2,1),(3,4),(7,1)]),
  (12,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (1080,[(2,3),(3,3),(5,1),(3271,1)],13,[(2,1),(601,1),(2939,1)],14,[(2,3),(3,3),(5,1),(3271,1)]),
  (69,[(2,3),(3,1),(23,1),(409,1)],5,[(2,1),(157,1),(719,1)],7,[(2,3),(3,1),(23,1)]),
  (150,[(2,1),(3,2),(5,2),(1091,1)],2,[(2,2),(139,1),(883,1)],15,[(2,1),(3,2),(5,2),(1091,1)]),
  (645,[(2,1),(3,1),(5,1),(43,1),(1637,1)],3,[(2,4),(59,1),(2237,1)],14,[(2,1),(3,1),(5,1),(43,1),(1637,1)]),
  (60,[(2,2),(3,1),(5,3),(131,1)],2,[(2,1),(19,1),(5171,1)],2,[(2,2),(3,1),(5,3)]),
  (2,[(2,3),(3,2),(7,1),(13,1)],17,[(2,1),(5,2),(131,1)],10,[(2,3),(3,2),(7,1)]),
  (126,[(2,1),(3,2),(7,1),(29,1),(113,1)],2,[(2,2),(5,2),(4129,1)],3,[(2,1),(3,2),(7,1),(29,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (192,[(2,6),(3,2),(1093,1)],5,[(2,1),(7,1),(193,1)],11,[(2,6),(3,2),(1093,1)]),
  (15,[(2,4),(3,1),(5,2),(41,1)],13,[(2,1),(17,1),(1447,1)],7,[(2,4),(3,1),(5,2)]),
  (12,[(2,2),(3,1),(17,1),(193,1)],2,[(2,1),(5,1),(31,1)],22,[(2,2),(3,1),(17,1)]),
  (44,[(2,3),(3,1),(11,1),(547,1)],5,[(2,1),(103,1),(701,1)],13,[(2,3),(3,1),(11,1),(547,1)]),
  (6,[(2,1),(3,1),(7,2),(67,1)],3,[(2,4),(1231,1)],7,[(2,1),(3,1),(7,2)]),
  (87,[(2,2),(3,1),(29,1),(821,1)],2,[(2,1),(23,1),(6211,1)],2,[(2,2),(3,1),(29,1),(821,1)]),
  (2,[(2,1),(3,2),(5,1),(73,1)],3,[(2,3),(821,1)],3,[(2,1),(3,2),(5,1)]),
  (102,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (276,[(2,2),(3,1),(19,1),(23,1),(173,1)],2,[(2,1),(5,1),(257,1)],2,[(2,2),(3,1),(19,1),(23,1)]),
  (30,[(2,4),(3,2),(5,1),(137,1)],7,[(2,1),(149,1),(331,1)],17,[(2,4),(3,2),(5,1)]),
  (228,[(2,2),(3,1),(11,1),(13,1),(19,1),(23,1)],6,[(2,1),(5,1),(31,1),(41,1)],5,[(2,2),(3,1),(11,1),(13,1)]),
  (18,[(2,2),(3,2),(5,1),(7,1),(47,1)],2,[(2,1),(29,1),(1021,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (210,[(2,1),(3,2),(5,1),(7,1),(1097,1)],2,[(2,2),(11,1),(113,1)],11,[(2,1),(3,2),(5,1),(7,1),(1097,1)]),
  (96,[(2,7),(3,1),(823,1)],14,[(2,1),(5,1),(11,1),(13,2)],5,[(2,7),(3,1),(823,1)]),
  (66,[(2,1),(3,1),(11,1),(37,1),(89,1)],3,[(2,3),(7,1),(3881,1)],2,[(2,1),(3,1),(11,1),(37,1)]),
  (7,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (138,[(2,1),(3,1),(5,1),(23,1),(659,1)],2,[(2,2),(19,1),(31,1)],3,[(2,1),(3,1),(5,1),(23,1)]),
  (87,[(2,5),(3,1),(29,1),(103,1)],11,[(2,1),(5,3),(31,1)],5,[(2,5),(3,1),(29,1)]),
  (10,[(2,1),(3,1),(5,1),(7,1),(157,1)],3,[(2,3),(13,1),(317,1)],11,[(2,1),(3,1),(5,1),(7,1)]),
  (21,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (1470,[(2,1),(3,1),(5,1),(7,2),(3299,1)],3,[(2,3),(733,1)],2,[(2,1),(3,1),(5,1),(7,2),(3299,1)]),
  (1,[(2,2),(3,1),(5,2),(11,1)],2,[(2,1),(17,1),(97,1)],6,[(2,2),(3,1),(5,2)]),
  (2142,[(2,1),(3,2),(7,1),(17,1),(3301,1)],2,[(2,2),(5,1),(349,1)],6,[(2,1),(3,2),(7,1),(17,1),(3301,1)]),
  (15,[(2,1),(3,1),(5,1),(13,1),(127,1)],3,[(2,3),(41,1)],10,[(2,1),(3,1),(5,1),(13,1)]),
  (46,[(2,1),(3,2),(23,1),(367,1)],3,[(2,7),(1187,1)],7,[(2,1),(3,2),(23,1)]),
  (18,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (150,[(2,1),(3,1),(5,3),(661,1)],2,[(2,2),(11,1),(19,1)],3,[(2,1),(3,1),(5,3)]),
  (28,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (1140,[(2,2),(3,1),(5,1),(19,1),(3307,1)],2,[(2,1),(701,1),(2689,1)],2,[(2,2),(3,1),(5,1),(19,1),(3307,1)]),
  (204,[(2,4),(3,1),(17,1),(827,1)],33,[(2,1),(5,1),(13,1),(29,1)],7,[(2,4),(3,1),(17,1),(827,1)]),
  (328,[(2,3),(3,1),(41,1),(1103,1)],7,[(2,1),(5,2),(7,2)],5,[(2,3),(3,1),(41,1),(1103,1)]),
  (159,[(2,1),(3,1),(5,1),(53,1),(331,1)],6,[(2,4),(7,1),(37,1)],3,[(2,1),(3,1),(5,1),(53,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(11,1),(43,1)],2,[(2,2),(23,1),(41,1)],6,[(2,1),(3,2),(5,1),(7,1)])
]

private lemma c47 (n : ℕ) (l0 : 3262 ≤ n) (r0 : n < 3312) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3262 ch47 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch47] using r0)

private def ch48 : List Row := [
  (19,[(2,4),(3,2),(19,1),(23,1)],5,[(2,1),(73,1),(431,1)],14,[(2,4),(3,2),(19,1)]),
  (1584,[(2,4),(3,2),(11,1),(3313,1)],17,[(2,1),(5,1),(509,1)],7,[(2,4),(3,2),(11,1),(3313,1)]),
  (435,[(2,1),(3,1),(5,1),(29,1),(1657,1)],2,[(2,2),(103,1),(3499,1)],6,[(2,1),(3,1),(5,1),(29,1),(1657,1)]),
  (6,[(2,1),(3,2),(5,1),(13,1),(17,1)],3,[(2,4),(11,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (117,[(2,2),(3,2),(13,1),(829,1)],6,[(2,1),(5,1),(11,1),(3527,1)],15,[(2,2),(3,2),(13,1),(829,1)]),
  (234,[(2,1),(3,2),(13,1),(31,1),(107,1)],3,[(2,4),(139,1)],2,[(2,1),(3,2),(13,1),(31,1)]),
  (10,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (1710,[(2,1),(3,2),(5,1),(19,1),(3319,1)],6,[(2,5),(7,1),(13,1)],2,[(2,1),(3,2),(5,1),(19,1),(3319,1)]),
  (222,[(2,4),(3,1),(5,1),(37,1),(83,1)],7,[(2,1),(401,1),(919,1)],13,[(2,4),(3,1),(5,1),(37,1)]),
  (22,[(2,1),(3,4),(11,1),(41,1)],2,[(2,2),(5,1),(13,1),(281,1)],3,[(2,1),(3,4),(11,1)]),
  (21,[(2,1),(3,1),(7,1),(11,1),(151,1)],3,[(2,7),(5,1)],2,[(2,1),(3,1),(7,1),(11,1)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(3323,1)],14,[(2,1),(7,1),(17,1),(23,1)],7,[(2,3),(3,1),(5,1),(13,1),(3323,1)]),
  (30,[(2,3),(3,2),(5,1),(277,1)],7,[(2,1),(73,1),(683,1)],11,[(2,3),(3,2),(5,1)]),
  (36,[(2,2),(3,2),(5,2),(7,1),(19,1)],2,[(2,1),(97,1),(617,1)],2,[(2,2),(3,2),(5,2)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(1663,1)],3,[(2,3),(173,1)],3,[(2,1),(3,2),(5,1),(7,1),(1663,1)]),
  (224,[(2,5),(3,1),(7,1),(1109,1)],5,[(2,1),(17,1),(23,1),(953,1)],11,[(2,5),(3,1),(7,1),(1109,1)]),
  (15,[(2,8),(3,1),(5,1),(13,1)],7,[(2,1),(11,1),(2269,1)],19,[(2,8)]),
  (1722,[(2,1),(3,1),(7,1),(41,1),(3329,1)],3,[(2,3),(17,1),(61,1)],2,[(2,1),(3,1),(7,1),(41,1),(3329,1)]),
  (1,[(2,1),(3,2),(5,1),(37,1)],3,[(2,8)],3,[(2,1),(3,2),(5,1)]),
  (1188,[(2,2),(3,3),(11,1),(3331,1)],5,[(2,1),(7,1),(13,1),(17,1)],6,[(2,2),(3,3),(11,1),(3331,1)]),
  (6,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (10,[(2,1),(3,1),(5,1),(11,1),(101,1)],3,[(2,4),(2083,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (1023,[(2,1),(3,1),(11,1),(31,1),(1667,1)],3,[(2,3),(5,1),(7,1),(13,1)],2,[(2,1),(3,1),(11,1),(31,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(23,1),(29,1)],2,[(2,2),(19,2)],30,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (3,[(2,3),(3,2),(139,1)],5,[(2,1),(5003,1)],11,[(2,3),(3,2),(139,1)]),
  (216,[(2,3),(3,3),(47,1),(71,1)],7,[(2,1),(5,1),(7,2),(1471,1)],10,[(2,3),(3,3),(47,1)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(1669,1)],2,[(2,2),(11,1),(23,1),(1039,1)],3,[(2,1),(3,2),(5,1),(7,1),(1669,1)]),
  (8,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (75,[(2,2),(3,1),(5,3),(167,1)],2,[(2,1),(251,1)],2,[(2,2),(3,1),(5,3)]),
  (252,[(2,2),(3,2),(7,1),(13,1),(257,1)],2,[(2,1),(5,1),(59,1),(1427,1)],5,[(2,2),(3,2),(7,1),(13,1)]),
  (185,[(2,1),(3,1),(5,1),(37,1),(557,1)],2,[(2,2),(7,1),(71,1)],6,[(2,1),(3,1),(5,1),(37,1)]),
  (1674,[(2,1),(3,3),(31,1),(3343,1)],2,[(2,2),(5,1),(73,1),(3833,1)],3,[(2,1),(3,3),(31,1),(3343,1)]),
  (117,[(2,4),(3,2),(11,1),(13,1),(19,1)],5,[(2,1),(53,1),(3691,1)],7,[(2,4),(3,2),(11,1)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(223,1)],2,[(2,2),(23,1),(509,1)],3,[(2,1),(3,1),(5,1),(7,1),(223,1)]),
  (12,[(2,3),(3,1),(7,1),(239,1)],11,[(2,1),(5,2),(11,1)],5,[(2,3),(3,1),(7,1),(239,1)]),
  (2376,[(2,3),(3,3),(11,1),(3347,1)],7,[(2,1),(5,1),(809,1)],5,[(2,3),(3,3),(11,1),(3347,1)]),
  (134,[(2,3),(3,3),(31,1),(67,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,3),(31,1)]),
  (48,[(2,4),(3,1),(17,1),(197,1)],13,[(2,1),(5,3),(643,1)],5,[(2,4),(3,1),(17,1)]),
  (39,[(2,1),(3,1),(5,2),(13,1),(67,1)],3,[(2,3),(7,1),(2333,1)],3,[(2,1),(3,1),(5,2),(13,1)]),
  (222,[(2,1),(3,2),(37,1),(1117,1)],3,[(2,4),(5,1),(17,1)],3,[(2,1),(3,2),(37,1),(1117,1)]),
  (24,[(2,6),(3,1),(419,1)],5,[(2,1),(19,1),(29,1)],7,[(2,6),(3,1),(419,1)]),
  (24,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (42,[(2,2),(3,2),(7,1),(13,1),(43,1)],5,[(2,1),(11,1),(19,1)],10,[(2,2),(3,2),(7,1),(13,1)]),
  (210,[(2,1),(3,1),(5,2),(7,1),(11,1),(61,1)],2,[(2,2),(13,1),(17,1)],14,[(2,1),(3,1),(5,2),(7,1)]),
  (270,[(2,3),(3,3),(5,1),(839,1)],7,[(2,1),(137,1),(3307,1)],14,[(2,3),(3,3),(5,1)]),
  (144,[(2,4),(3,4),(373,1)],5,[(2,1),(7,1),(11,1),(43,1)],7,[(2,4),(3,4)]),
  (6,[(2,2),(3,1),(23,1),(73,1)],6,[(2,1),(7,1),(1439,1)],2,[(2,2),(3,1),(23,1)]),
  (1512,[(2,3),(3,3),(7,1),(3359,1)],5,[(2,1),(1259,1)],19,[(2,3),(3,3),(7,1),(3359,1)]),
  (1,[(2,5),(3,1),(5,1),(7,1)],11,[(2,1),(23,1),(73,1)],11,[(2,5),(3,1)]),
  (2142,[(2,1),(3,2),(7,1),(17,1),(3361,1)],2,[(2,2),(5,1),(73,1),(4931,1)],3,[(2,1),(3,2),(7,1),(17,1),(3361,1)])
]

private lemma c48 (n : ℕ) (l0 : 3312 ≤ n) (r0 : n < 3362) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3312 ch48 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch48] using r0)

private def ch49 : List Row := [
  (84,[(2,3),(3,1),(7,1),(41,2)],5,[(2,1),(337,1)],19,[(2,3),(3,1),(7,1),(41,2)]),
  (76,[(2,2),(3,1),(19,2),(59,1)],2,[(2,1),(47,1),(2719,1)],2,[(2,2),(3,1),(19,2)]),
  (3,[(2,2),(3,1),(29,2)],2,[(2,1),(5,1),(1009,1)],2,[(2,2),(3,1),(29,2)]),
  (216,[(2,3),(3,3),(5,1),(673,1)],7,[(2,1),(7,1),(193,1)],14,[(2,3),(3,3),(5,1)]),
  (5,[(2,1),(3,2),(5,1),(11,1),(17,1)],2,[(2,2),(7,1),(601,1)],6,[(2,1),(3,2),(5,1),(11,1)]),
  (930,[(2,1),(3,1),(5,1),(7,1),(13,1),(31,1),(37,1)],2,[(2,2),(541,1)],3,[(2,1),(3,1),(5,1),(7,1),(13,1)]),
  (24,[(2,6),(3,1),(421,1)],7,[(2,1),(5,1),(59,1)],5,[(2,6),(3,1),(421,1)]),
  (222,[(2,1),(3,2),(37,1),(1123,1)],2,[(2,2),(13,1),(19,1)],3,[(2,1),(3,2),(37,1),(1123,1)]),
  (18,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (1800,[(2,3),(3,2),(5,2),(3371,1)],11,[(2,1),(11,1),(83,1),(3323,1)],19,[(2,3),(3,2),(5,2),(3371,1)]),
  (29,[(2,2),(3,1),(29,1),(281,1)],2,[(2,1),(13,1),(3761,1)],2,[(2,2),(3,1),(29,1)]),
  (1920,[(2,7),(3,1),(5,1),(3373,1)],7,[(2,1),(13,1),(83,1),(3001,1)],7,[(2,7),(3,1),(5,1),(3373,1)]),
  (27,[(2,1),(3,3),(7,1),(241,1)],3,[(2,3),(59,1)],2,[(2,1),(3,3),(7,1)]),
  (10,[(2,1),(3,3),(5,4)],2,[(2,2),(11,1),(13,1)],6,[(2,1),(3,3),(5,4)]),
  (27,[(2,4),(3,3),(211,1)],7,[(2,1),(5,2),(1823,1)],7,[(2,4),(3,3)]),
  (24,[(2,3),(3,1),(11,1),(307,1)],5,[(2,1),(7,2),(827,1)],7,[(2,3),(3,1),(11,1),(307,1)]),
  (36,[(2,3),(3,3),(563,1)],5,[(2,1),(41,1),(1483,1)],7,[(2,3),(3,3),(563,1)]),
  (342,[(2,1),(3,2),(19,1),(31,1),(109,1)],3,[(2,5),(7,2)],3,[(2,1),(3,2),(19,1),(31,1)]),
  (3,[(2,2),(3,1),(5,1),(13,2)],2,[(2,1),(37,1),(137,1)],2,[(2,2),(3,1),(5,1),(13,2)]),
  (2,[(2,1),(3,1),(7,2),(23,1)],3,[(2,3),(5,1),(13,2)],2,[(2,1),(3,1),(7,2)]),
  (261,[(2,1),(3,2),(19,1),(29,1),(89,1)],2,[(2,2),(5,2),(7,1),(13,1)],3,[(2,1),(3,2),(19,1),(29,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(17,1),(199,1)],2,[(2,1),(41,1),(73,1)],7,[(2,2),(3,1),(5,1),(11,1),(17,1)]),
  (7,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(677,1)],2,[(2,2),(149,1)],12,[(2,1),(3,1),(5,1),(13,1),(677,1)]),
  (408,[(2,4),(3,1),(17,1),(1693,1)],5,[(2,1),(317,1),(2179,1)],11,[(2,4),(3,1),(17,1),(1693,1)]),
  (390,[(2,1),(3,2),(5,1),(13,1),(1129,1)],3,[(2,5),(7,1),(5897,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (9,[(2,2),(3,2),(7,1),(11,2)],2,[(2,1),(5,1),(3049,1)],2,[(2,2),(3,2),(7,1)]),
  (1410,[(2,1),(3,1),(5,1),(47,1),(3389,1)],3,[(2,3),(11,1),(13,1),(4177,1)],7,[(2,1),(3,1),(5,1),(47,1),(3389,1)]),
  (2,[(2,2),(3,1),(5,1),(113,1)],2,[(2,1),(3389,1)],2,[(2,2),(3,1),(5,1),(113,1)]),
  (1380,[(2,2),(3,1),(5,1),(23,1),(3391,1)],2,[(2,1),(823,1),(2843,1)],2,[(2,2),(3,1),(5,1),(23,1),(3391,1)]),
  (45,[(2,6),(3,2),(5,1),(53,1)],7,[(2,1),(167,1),(457,1)],13,[(2,6),(3,2)]),
  (6,[(2,1),(3,3),(13,1),(29,1)],2,[(2,2),(7,1),(727,1)],11,[(2,1),(3,3),(13,1)]),
  (357,[(2,1),(3,1),(7,1),(17,1),(1697,1)],3,[(2,3),(311,1)],2,[(2,1),(3,1),(7,1),(17,1),(1697,1)]),
  (42,[(2,1),(3,1),(5,1),(7,2),(97,1)],2,[(2,2),(43,1),(829,1)],3,[(2,1),(3,1),(5,1),(7,2)]),
  (33,[(2,2),(3,2),(11,1),(283,1)],2,[(2,1),(137,1),(409,1)],6,[(2,2),(3,2),(11,1)]),
  (54,[(2,1),(3,3),(43,1),(79,1)],2,[(2,2),(11,2)],3,[(2,1),(3,3),(43,1)]),
  (360,[(2,4),(3,2),(5,1),(1699,1)],7,[(2,1),(7,1),(23,1),(29,1)],7,[(2,4),(3,2),(5,1),(1699,1)]),
  (42,[(2,1),(3,2),(7,1),(11,1),(103,1)],2,[(2,2),(89,1),(401,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (30,[(2,4),(3,1),(5,3),(17,1)],7,[(2,1),(13,1),(3923,1)],31,[(2,4),(3,1),(5,3)]),
  (108,[(2,2),(3,3),(19,1),(179,1)],2,[(2,1),(43,1),(4271,1)],6,[(2,2),(3,3),(19,1)]),
  (30,[(2,2),(3,6),(5,1),(7,1)],2,[(2,1),(11,1),(4639,1)],2,[(2,2),(3,6)]),
  (54,[(2,1),(3,3),(41,1),(83,1)],6,[(2,4),(5,1),(2297,1)],2,[(2,1),(3,3),(41,1)]),
  (12,[(2,4),(3,1),(23,1),(37,1)],5,[(2,1),(13,1),(1571,1)],11,[(2,4),(3,1),(23,1)]),
  (32,[(2,5),(3,1),(5,1),(227,1)],11,[(2,1),(157,1),(347,1)],7,[(2,5),(3,1),(5,1)]),
  (60,[(2,3),(3,1),(5,1),(13,1),(131,1)],7,[(2,1),(7,1),(11,1),(1327,1)],14,[(2,3),(3,1),(5,1),(13,1)]),
  (1590,[(2,1),(3,1),(5,1),(53,1),(3407,1)],3,[(2,3),(19,1),(157,1)],2,[(2,1),(3,1),(5,1),(53,1),(3407,1)]),
  (14,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (858,[(2,1),(3,1),(7,1),(11,1),(13,1),(487,1)],3,[(2,3),(5,1),(83,1)],2,[(2,1),(3,1),(7,1),(11,1),(13,1)]),
  (72,[(2,4),(3,2),(5,1),(11,1),(31,1)],14,[(2,1),(7,1),(13,1),(19,1)],14,[(2,4),(3,2),(5,1)]),
  (42,[(2,1),(3,3),(7,1),(379,1)],7,[(2,2),(5,1),(13,1),(19,1)],29,[(2,1),(3,3),(7,1),(379,1)])
]

private lemma c49 (n : ℕ) (l0 : 3362 ≤ n) (r0 : n < 3412) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3362 ch49 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch49] using r0)

private def ch50 : List Row := [
  (144,[(2,6),(3,2),(853,1)],5,[(2,1),(11,1),(23,1),(971,1)],13,[(2,6),(3,2),(853,1)]),
  (1530,[(2,1),(3,2),(5,1),(17,1),(3413,1)],3,[(2,9),(7,1)],3,[(2,1),(3,2),(5,1),(17,1),(3413,1)]),
  (78,[(2,2),(3,2),(13,1),(569,1)],6,[(2,1),(5,1),(31,1),(859,1)],2,[(2,2),(3,2),(13,1),(569,1)]),
  (150,[(2,1),(3,1),(5,3),(683,1)],3,[(2,3),(11,1),(5821,1)],2,[(2,1),(3,1),(5,3)]),
  (15,[(2,3),(3,1),(5,1),(7,1),(61,1)],23,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(5,1),(7,1)]),
  (24,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(1709,1)],11,[(2,1),(29,1),(53,1)],22,[(2,3),(3,1),(5,1),(7,1),(1709,1)]),
  (78,[(2,1),(3,1),(13,2),(263,1)],3,[(2,3),(5,1),(59,1)],2,[(2,1),(3,1),(13,2)]),
  (4,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (78,[(2,1),(3,1),(11,1),(13,1),(311,1)],2,[(2,2),(19,1),(3511,1)],3,[(2,1),(3,1),(11,1),(13,1)]),
  (96,[(2,6),(3,1),(29,1),(59,1)],17,[(2,1),(5,1),(7,1),(13,1)],5,[(2,6),(3,1),(29,1)]),
  (4,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (3,[(2,5),(3,1),(107,1)],7,[(2,1),(5,1),(13,1)],10,[(2,5),(3,1),(107,1)]),
  (6,[(2,1),(3,1),(5,2),(137,1)],2,[(2,2),(11,1),(467,1)],3,[(2,1),(3,1),(5,2)]),
  (78,[(2,2),(3,2),(13,1),(571,1)],2,[(2,1),(53,1),(2521,1)],6,[(2,2),(3,2),(13,1),(571,1)]),
  (126,[(2,1),(3,2),(7,1),(23,1),(149,1)],3,[(2,3),(5,2),(17,1)],2,[(2,1),(3,2),(7,1),(23,1)]),
  (189,[(2,2),(3,3),(7,1),(857,1)],6,[(2,1),(5,1),(67,1),(967,1)],5,[(2,2),(3,3),(7,1),(857,1)]),
  (88,[(2,3),(3,3),(11,1),(127,1)],13,[(2,1),(5,3),(17,1)],10,[(2,3),(3,3),(11,1)]),
  (51,[(2,1),(3,1),(5,1),(7,3),(17,1)],3,[(2,4),(13,1),(29,2)],2,[(2,1),(3,1),(5,1),(7,3)]),
  (30,[(2,1),(3,1),(5,1),(47,1),(73,1)],6,[(2,4),(7,1),(919,1)],3,[(2,1),(3,1),(5,1),(47,1)]),
  (15,[(2,3),(3,2),(5,1),(11,1),(13,1)],7,[(2,1),(7,1),(3677,1)],17,[(2,3),(3,2),(5,1)]),
  (1380,[(2,2),(3,1),(5,1),(23,1),(3433,1)],2,[(2,1),(13,1),(257,1)],11,[(2,2),(3,1),(5,1),(23,1),(3433,1)]),
  (207,[(2,1),(3,2),(17,1),(23,1),(101,1)],2,[(2,2),(7,1),(53,1)],3,[(2,1),(3,2),(17,1),(23,1)]),
  (8,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (105,[(2,2),(3,1),(5,1),(7,1),(859,1)],2,[(2,1),(11,1),(23,2)],6,[(2,2),(3,1),(5,1),(7,1),(859,1)]),
  (396,[(2,2),(3,2),(7,1),(11,1),(491,1)],10,[(2,1),(5,2),(163,1)],2,[(2,2),(3,2),(7,1),(11,1)]),
  (5,[(2,1),(3,2),(5,1),(191,1)],2,[(2,2),(4297,1)],3,[(2,1),(3,2),(5,1),(191,1)]),
  (372,[(2,2),(3,1),(19,1),(31,1),(181,1)],5,[(2,1),(7,1),(23,1),(29,1)],7,[(2,2),(3,1),(19,1),(31,1)]),
  (6,[(2,5),(3,1),(5,1),(43,1)],11,[(2,1),(17,1),(607,1)],7,[(2,5),(3,1),(5,1)]),
  (20,[(2,2),(3,1),(5,1),(31,1),(37,1)],2,[(2,1),(19,1),(1811,1)],14,[(2,2),(3,1),(5,1),(31,1)]),
  (330,[(2,2),(3,1),(5,1),(11,1),(1721,1)],2,[(2,1),(19,1),(71,1)],2,[(2,2),(3,1),(5,1),(11,1),(1721,1)]),
  (210,[(2,1),(3,1),(5,1),(7,1),(11,1),(313,1)],2,[(2,2),(23,1),(29,1)],6,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (3,[(2,2),(3,2),(7,1),(41,1)],2,[(2,1),(5,1),(1033,1)],5,[(2,2),(3,2),(7,1)]),
  (96,[(2,5),(3,1),(5,1),(13,1),(53,1)],7,[(2,1),(17,1),(71,1)],7,[(2,5),(3,1),(5,1),(13,1)]),
  (1188,[(2,3),(3,3),(11,1),(1723,1)],5,[(2,1),(463,1),(4421,1)],19,[(2,3),(3,3),(11,1)]),
  (24,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (111,[(2,3),(3,1),(37,1),(431,1)],5,[(2,1),(31,1),(6173,1)],11,[(2,3),(3,1),(37,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(3449,1)],2,[(2,1),(2172869,1)],17,[(2,2),(3,2),(5,1),(7,1),(3449,1)]),
  (10,[(2,2),(3,1),(5,3),(23,1)],2,[(2,1),(47,1),(367,1)],7,[(2,2),(3,1),(5,3)]),
  (12,[(2,2),(3,1),(7,1),(17,1),(29,1)],2,[(2,1),(5,1),(41,1)],6,[(2,2),(3,1),(7,1),(17,1)]),
  (156,[(2,4),(3,1),(13,1),(863,1)],14,[(2,1),(5,1),(7,3)],5,[(2,4),(3,1),(13,1),(863,1)]),
  (184,[(2,3),(3,1),(23,1),(1151,1)],17,[(2,1),(5,2),(97,1)],7,[(2,3),(3,1),(23,1),(1151,1)]),
  (87,[(2,1),(3,1),(11,1),(29,1),(157,1)],3,[(2,4),(7,1),(2683,1)],3,[(2,1),(3,1),(11,1),(29,1)]),
  (102,[(2,1),(3,1),(5,1),(17,1),(691,1)],11,[(2,3),(7,2),(29,1)],2,[(2,1),(3,1),(5,1),(17,1),(691,1)]),
  (70,[(2,8),(3,3),(5,1),(7,1)],13,[(2,1),(29,1),(43,1)],17,[(2,8),(3,3)]),
  (1944,[(2,3),(3,5),(3457,1)],5,[(2,1),(7,1),(11,1),(17,2)],17,[(2,3),(3,5),(3457,1)]),
  (6,[(2,2),(3,1),(7,1),(13,1),(19,1)],5,[(2,1),(11,1),(23,1)],2,[(2,2),(3,1),(7,1),(13,1)]),
  (180,[(2,2),(3,3),(5,1),(1153,1)],2,[(2,1),(193,1),(1613,1)],10,[(2,2),(3,3),(5,1),(1153,1)]),
  (51,[(2,2),(3,1),(5,1),(17,1),(173,1)],2,[(2,1),(83,1),(1063,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (2040,[(2,3),(3,1),(5,1),(17,1),(3461,1)],11,[(2,1),(7,1),(11,1),(19,2)],7,[(2,3),(3,1),(5,1),(17,1),(3461,1)])
]

private lemma c50 (n : ℕ) (l0 : 3412 ≤ n) (r0 : n < 3462) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3412 ch50 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch50] using r0)

private def ch51 : List Row := [
  (60,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (2430,[(2,1),(3,5),(5,1),(3463,1)],3,[(2,4),(11,1),(137,1)],2,[(2,1),(3,5),(5,1),(3463,1)]),
  (348,[(2,5),(3,1),(29,1),(433,1)],7,[(2,1),(5,1),(7,1),(17,1)],5,[(2,5),(3,1),(29,1)]),
  (10,[(2,1),(3,2),(5,2),(7,1),(11,1)],3,[(2,3),(61,1)],2,[(2,1),(3,2),(5,2)]),
  (492,[(2,3),(3,1),(41,1),(1733,1)],7,[(2,1),(5,1),(7,1),(17,1),(1433,1)],5,[(2,3),(3,1),(41,1),(1733,1)]),
  (1464,[(2,3),(3,1),(61,1),(3467,1)],5,[(2,1),(7,1),(11,1),(23,1)],13,[(2,3),(3,1),(61,1),(3467,1)]),
  (1,[(2,2),(3,1),(17,2)],2,[(2,1),(1733,1)],2,[(2,2),(3,1),(17,2)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(3469,1)],6,[(2,1),(11,1),(13,1),(17,1)],6,[(2,2),(3,2),(5,1),(7,1),(3469,1)]),
  (69,[(2,1),(3,1),(5,1),(23,1),(347,1)],2,[(2,2),(7,1),(17,1),(503,1)],6,[(2,1),(3,1),(5,1),(23,1)]),
  (102,[(2,1),(3,2),(13,1),(17,1),(89,1)],3,[(2,3),(5,1),(53,1)],3,[(2,1),(3,2),(13,1),(17,1)]),
  (9,[(2,4),(3,2),(7,1),(31,1)],5,[(2,1),(17,1),(919,1)],23,[(2,4),(3,2),(7,1)]),
  (144,[(2,4),(3,2),(23,1),(151,1)],17,[(2,1),(5,1),(13,1),(3847,1)],7,[(2,4),(3,2),(23,1)]),
  (8,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (24,[(2,3),(3,1),(5,2),(139,1)],7,[(2,1),(7,2),(23,1)],7,[(2,3),(3,1),(5,2)]),
  (3,[(2,2),(3,1),(11,1),(79,1)],2,[(2,1),(13,1),(401,1)],7,[(2,2),(3,1),(11,1)]),
  (14,[(2,1),(3,1),(7,1),(19,1),(61,1)],2,[(2,2),(43,1),(283,1)],3,[(2,1),(3,1),(7,1),(19,1)]),
  (21,[(2,1),(3,1),(7,1),(37,1),(47,1)],2,[(2,2),(19,1),(31,2)],3,[(2,1),(3,1),(7,1),(37,1)]),
  (168,[(2,3),(3,1),(7,3),(71,1)],17,[(2,1),(5,1),(211,1)],20,[(2,3),(3,1),(7,3)]),
  (2,[(2,4),(3,1),(5,1),(29,1)],7,[(2,1),(7,2)],13,[(2,4),(3,1),(5,1)]),
  (330,[(2,1),(3,1),(5,1),(11,1),(59,2)],3,[(2,3),(7,1),(73,1)],3,[(2,1),(3,1),(5,1),(11,1),(59,2)]),
  (780,[(2,3),(3,1),(5,1),(13,1),(1741,1)],7,[(2,1),(7,1),(419,1)],7,[(2,3),(3,1),(5,1),(13,1),(1741,1)]),
  (4,[(2,2),(3,4),(43,1)],2,[(2,1),(5,1),(7,1),(199,1)],2,[(2,2),(3,4)]),
  (153,[(2,2),(3,2),(13,1),(17,1),(67,1)],6,[(2,1),(5,2),(7,1),(1523,1)],6,[(2,2),(3,2),(13,1),(17,1)]),
  (24,[(2,3),(3,1),(5,1),(17,1),(41,1)],19,[(2,1),(19,1),(31,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (3,[(2,1),(3,2),(7,1),(83,1)],3,[(2,3),(1307,1)],2,[(2,1),(3,2),(7,1)]),
  (96,[(2,5),(3,1),(11,1),(317,1)],7,[(2,1),(5,3),(13,1)],10,[(2,5),(3,1),(11,1)]),
  (9,[(2,5),(3,2),(109,1)],31,[(2,1),(5,1),(43,1)],5,[(2,5),(3,2)]),
  (342,[(2,1),(3,3),(19,1),(1163,1)],2,[(2,2),(11,1),(47,1)],3,[(2,1),(3,3),(19,1),(1163,1)]),
  (45,[(2,1),(3,2),(5,2),(349,1)],3,[(2,3),(67,1)],2,[(2,1),(3,2),(5,2)]),
  (2178,[(2,1),(3,2),(11,2),(3491,1)],2,[(2,2),(313,1),(6073,1)],3,[(2,1),(3,2),(11,2),(3491,1)]),
  (51,[(2,2),(3,3),(17,1),(97,1)],6,[(2,1),(5,1),(11,1),(1619,1)],2,[(2,2),(3,3),(17,1)]),
  (246,[(2,1),(3,1),(7,1),(41,1),(499,1)],2,[(2,2),(11,1),(59,1)],3,[(2,1),(3,1),(7,1),(41,1)]),
  (507,[(2,1),(3,1),(13,2),(1747,1)],3,[(2,6),(89,1)],7,[(2,1),(3,1),(13,2),(1747,1)]),
  (28,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (18,[(2,4),(3,2),(19,1),(23,1)],5,[(2,1),(73,1),(431,1)],14,[(2,4),(3,2),(19,1)]),
  (60,[(2,2),(3,1),(5,1),(13,1),(269,1)],2,[(2,1),(7,2),(2141,1)],7,[(2,2),(3,1),(5,1),(13,1)]),
  (5,[(2,1),(3,1),(5,1),(11,1),(53,1)],3,[(2,4),(1093,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (2418,[(2,1),(3,1),(13,1),(31,1),(3499,1)],2,[(2,2),(5,1),(109,1),(3881,1)],10,[(2,1),(3,1),(13,1),(31,1),(3499,1)]),
  (3,[(2,2),(3,1),(5,3),(7,1)],2,[(2,1),(29,1),(181,1)],2,[(2,2),(3,1),(5,3)]),
  (112,[(2,4),(3,2),(7,1),(389,1)],13,[(2,1),(5,1),(113,1)],5,[(2,4),(3,2),(7,1)]),
  (6,[(2,2),(3,1),(17,1),(103,1)],2,[(2,1),(5,1),(11,1),(191,1)],2,[(2,2),(3,1),(17,1)]),
  (300,[(2,2),(3,1),(5,2),(31,1),(113,1)],2,[(2,1),(97,1),(5417,1)],6,[(2,2),(3,1),(5,2),(31,1)]),
  (78,[(2,5),(3,2),(13,1),(73,1)],11,[(2,1),(5,1),(151,1)],7,[(2,5),(3,2),(13,1)]),
  (90,[(2,1),(3,2),(5,2),(701,1)],3,[(2,3),(7,1),(43,1)],3,[(2,1),(3,2),(5,2),(701,1)]),
  (390,[(2,2),(3,1),(5,1),(13,1),(1753,1)],2,[(2,1),(7,1),(101,1)],2,[(2,2),(3,1),(5,1),(13,1),(1753,1)]),
  (66,[(2,1),(3,2),(7,1),(11,1),(167,1)],2,[(2,2),(5,1),(71,1)],6,[(2,1),(3,2),(7,1),(11,1)]),
  (114,[(2,3),(3,1),(19,1),(877,1)],13,[(2,1),(5,1),(7,1),(29,1)],5,[(2,3),(3,1),(19,1),(877,1)]),
  (120,[(2,3),(3,1),(5,1),(11,2),(29,1)],7,[(2,1),(7,1),(19,1),(1583,1)],13,[(2,3),(3,1),(5,1),(11,2)]),
  (3,[(2,1),(3,4),(5,1),(13,1)],3,[(2,5),(7,1)],3,[(2,1),(3,4)]),
  (2460,[(2,2),(3,1),(5,1),(41,1),(3511,1)],2,[(2,1),(19,1),(37,1),(6143,1)],2,[(2,2),(3,1),(5,1),(41,1),(3511,1)])
]

private lemma c51 (n : ℕ) (l0 : 3462 ≤ n) (r0 : n < 3512) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3462 ch51 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch51] using r0)

private def ch52 : List Row := [
  (30,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (424,[(2,3),(3,1),(53,1),(1171,1)],7,[(2,1),(5,1),(11,2),(1231,1)],5,[(2,3),(3,1),(53,1)]),
  (87,[(2,1),(3,1),(7,1),(29,1),(251,1)],2,[(2,2),(23,1),(3323,1)],6,[(2,1),(3,1),(7,1),(29,1)]),
  (462,[(2,1),(3,1),(5,1),(7,1),(11,1),(19,1),(37,1)],3,[(2,3),(41,1),(4951,1)],10,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (55,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (2736,[(2,4),(3,2),(19,1),(3517,1)],26,[(2,1),(5,1),(17,1),(23,2)],5,[(2,4),(3,2),(19,1),(3517,1)]),
  (315,[(2,1),(3,2),(5,1),(7,1),(1759,1)],3,[(2,3),(71,1),(1951,1)],3,[(2,1),(3,2),(5,1),(7,1),(1759,1)]),
  (20,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (123,[(2,6),(3,1),(5,1),(11,1),(41,1)],7,[(2,1),(71,1),(3049,1)],19,[(2,6),(3,1),(5,1)]),
  (258,[(2,1),(3,1),(7,1),(43,1),(503,1)],3,[(2,7),(47,1)],2,[(2,1),(3,1),(7,1),(43,1)]),
  (81,[(2,1),(3,5),(587,1)],3,[(2,5),(5,1),(1783,1)],2,[(2,1),(3,5),(587,1)]),
  (156,[(2,2),(3,1),(13,2),(271,1)],2,[(2,1),(283,1),(971,1)],2,[(2,2),(3,1),(13,2)]),
  (120,[(2,5),(3,1),(5,1),(881,1)],7,[(2,1),(23,1),(29,1)],11,[(2,5),(3,1),(5,1),(881,1)]),
  (34,[(2,1),(3,1),(5,2),(17,1),(47,1)],3,[(2,3),(71,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (180,[(2,3),(3,2),(5,1),(41,1),(43,1)],11,[(2,1),(11,1),(17,1),(1697,1)],7,[(2,3),(3,2),(5,1),(41,1)]),
  (1080,[(2,3),(3,3),(5,1),(3527,1)],7,[(2,1),(19,1),(59,1)],7,[(2,3),(3,3),(5,1),(3527,1)]),
  (1,[(2,3),(3,2),(7,2)],5,[(2,1),(41,1)],17,[(2,3),(3,2)]),
  (1320,[(2,3),(3,1),(5,1),(11,1),(3529,1)],13,[(2,1),(103,1),(22613,1)],14,[(2,3),(3,1),(5,1),(11,1),(3529,1)]),
  (36,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (20,[(2,2),(3,1),(5,1),(11,1),(107,1)],2,[(2,1),(17,1),(31,1)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (126,[(2,3),(3,2),(7,1),(883,1)],13,[(2,1),(5,1),(191,1)],5,[(2,3),(3,2),(7,1),(883,1)]),
  (2100,[(2,2),(3,1),(5,2),(7,1),(3533,1)],2,[(2,1),(631,1),(5879,1)],6,[(2,2),(3,1),(5,2),(7,1),(3533,1)]),
  (12,[(2,3),(3,2),(19,1),(31,1)],5,[(2,1),(7,1),(13,1),(233,1)],14,[(2,3),(3,2),(19,1)]),
  (54,[(2,1),(3,3),(5,1),(7,1),(101,1)],3,[(2,3),(107,1)],7,[(2,1),(3,3),(5,1),(7,1)]),
  (18,[(2,5),(3,2),(13,1),(17,1)],5,[(2,1),(11,2),(263,1)],7,[(2,5),(3,2)]),
  (226,[(2,1),(3,3),(113,1),(131,1)],3,[(2,7),(5,1),(1249,1)],3,[(2,1),(3,3),(113,1)]),
  (414,[(2,2),(3,2),(23,1),(29,1),(61,1)],2,[(2,1),(5,1),(71,1),(2063,1)],2,[(2,2),(3,2),(23,1),(29,1)]),
  (2268,[(2,2),(3,4),(7,1),(3539,1)],2,[(2,1),(5,2),(229,1)],5,[(2,2),(3,4),(7,1),(3539,1)]),
  (1,[(2,2),(3,1),(5,1),(59,1)],2,[(2,1),(29,1),(61,1)],6,[(2,2),(3,1),(5,1)]),
  (1488,[(2,4),(3,1),(31,1),(3541,1)],5,[(2,1),(83,1),(31741,1)],13,[(2,4),(3,1),(31,1),(3541,1)]),
  (21,[(2,1),(3,1),(7,2),(11,1),(23,1)],2,[(2,2),(5,1),(3719,1)],5,[(2,1),(3,1),(7,2)]),
  (156,[(2,2),(3,2),(13,1),(1181,1)],2,[(2,1),(7,1),(11,1),(37,1)],6,[(2,2),(3,2),(13,1),(1181,1)]),
  (30,[(2,4),(3,1),(5,1),(443,1)],11,[(2,1),(17,1),(53,1)],13,[(2,4),(3,1),(5,1),(443,1)]),
  (252,[(2,2),(3,2),(5,1),(7,1),(709,1)],2,[(2,1),(223,1),(2003,1)],10,[(2,2),(3,2),(5,1),(7,1)]),
  (20,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (1836,[(2,2),(3,3),(17,1),(3547,1)],2,[(2,1),(5,1),(701,1)],2,[(2,2),(3,3),(17,1),(3547,1)]),
  (375,[(2,2),(3,1),(5,3),(887,1)],2,[(2,1),(13,1),(73,1)],6,[(2,2),(3,1),(5,3)]),
  (20,[(2,2),(3,1),(5,1),(7,1),(13,2)],2,[(2,1),(23,1),(1543,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (24,[(2,4),(3,1),(5,2),(71,1)],7,[(2,1),(41,1),(1039,1)],11,[(2,4),(3,1),(5,2)]),
  (90,[(2,1),(3,2),(5,1),(53,1),(67,1)],2,[(2,2),(109,1),(733,1)],3,[(2,1),(3,2),(5,1),(53,1)]),
  (15,[(2,5),(3,2),(5,1),(37,1)],7,[(2,1),(17,1),(1567,1)],11,[(2,5),(3,2)]),
  (6,[(2,1),(3,1),(11,1),(17,1),(19,1)],2,[(2,2),(73,2)],14,[(2,1),(3,1),(11,1),(17,1)]),
  (1020,[(2,3),(3,1),(5,1),(17,1),(1777,1)],23,[(2,1),(31,1),(59,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (32,[(2,5),(3,2),(5,1),(79,1)],7,[(2,1),(23,1),(2473,1)],11,[(2,5),(3,2),(5,1)]),
  (60,[(2,4),(3,1),(5,1),(7,1),(127,1)],11,[(2,1),(107,1),(997,1)],17,[(2,4),(3,1),(5,1),(7,1)]),
  (1920,[(2,7),(3,1),(5,1),(3557,1)],7,[(2,1),(7,1),(11,1),(61,1)],17,[(2,7),(3,1),(5,1),(3557,1)]),
  (51,[(2,1),(3,2),(17,1),(593,1)],3,[(2,4),(11,1),(1031,1)],11,[(2,1),(3,2),(17,1),(593,1)]),
  (2430,[(2,1),(3,5),(5,1),(3559,1)],3,[(2,4),(23,1),(71,1)],2,[(2,1),(3,5),(5,1),(3559,1)]),
  (66,[(2,4),(3,1),(5,1),(11,1),(89,1)],7,[(2,1),(29,1),(4051,1)],7,[(2,4),(3,1),(5,1),(11,1)]),
  (232,[(2,3),(3,1),(29,1),(1187,1)],7,[(2,1),(5,2),(13,1),(31,1)],7,[(2,3),(3,1),(29,1),(1187,1)])
]

private lemma c52 (n : ℕ) (l0 : 3512 ≤ n) (r0 : n < 3562) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3512 ch52 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch52] using r0)

private def ch53 : List Row := [
  (9,[(2,1),(3,2),(13,1),(137,1)],3,[(2,3),(4007,1)],2,[(2,1),(3,2),(13,1)]),
  (270,[(2,1),(3,3),(5,1),(7,1),(509,1)],6,[(2,3),(19,1),(6329,1)],3,[(2,1),(3,3),(5,1),(7,1)]),
  (2,[(2,3),(3,4),(11,1)],5,[(2,1),(7,1),(509,1)],7,[(2,3),(3,4)]),
  (36,[(2,2),(3,2),(5,1),(23,1),(31,1)],2,[(2,1),(7,1),(89,1)],2,[(2,2),(3,2),(5,1),(23,1)]),
  (570,[(2,2),(3,1),(5,1),(19,1),(1783,1)],2,[(2,1),(7,3),(2963,1)],2,[(2,2),(3,1),(5,1),(19,1),(1783,1)]),
  (14,[(2,1),(3,1),(7,1),(29,1),(41,1)],3,[(2,4),(3121,1)],7,[(2,1),(3,1),(7,1),(29,1)]),
  (156,[(2,6),(3,1),(13,1),(223,1)],5,[(2,1),(53,1),(59,1)],17,[(2,6),(3,1),(13,1)]),
  (30,[(2,1),(3,1),(5,1),(43,1),(83,1)],2,[(2,2),(13,1),(29,1)],3,[(2,1),(3,1),(5,1),(43,1)]),
  (3,[(2,1),(3,2),(5,1),(7,1),(17,1)],2,[(2,2),(2677,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (1998,[(2,1),(3,3),(37,1),(3571,1)],3,[(2,3),(839,1)],2,[(2,1),(3,3),(37,1),(3571,1)]),
  (21,[(2,2),(3,1),(7,1),(19,1),(47,1)],6,[(2,1),(5,1),(13,1),(577,1)],2,[(2,2),(3,1),(7,1),(19,1)]),
  (80,[(2,4),(3,2),(5,1),(397,1)],7,[(2,1),(7,1),(17,1),(1201,1)],11,[(2,4),(3,2),(5,1)]),
  (552,[(2,4),(3,1),(23,1),(1787,1)],5,[(2,1),(19,1),(193,1)],11,[(2,4),(3,1),(23,1),(1787,1)]),
  (12,[(2,2),(3,1),(5,2),(11,1),(13,1)],2,[(2,1),(89,1),(241,1)],6,[(2,2),(3,1),(5,2)]),
  (7,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (96,[(2,5),(3,1),(7,2),(73,1)],22,[(2,1),(5,1),(23,1),(1493,1)],10,[(2,5),(3,1),(7,2)]),
  (429,[(2,1),(3,1),(11,1),(13,1),(1789,1)],3,[(2,4),(5,1),(7,1),(2741,1)],2,[(2,1),(3,1),(11,1),(13,1),(1789,1)]),
  (170,[(2,1),(3,1),(5,1),(17,1),(1193,1)],2,[(2,2),(37,1),(4111,1)],12,[(2,1),(3,1),(5,1),(17,1),(1193,1)]),
  (150,[(2,3),(3,1),(5,3),(179,1)],7,[(2,1),(7,1),(11,2)],14,[(2,3),(3,1),(5,3)]),
  (2142,[(2,1),(3,2),(7,1),(17,1),(3581,1)],2,[(2,2),(5,3),(23,2)],3,[(2,1),(3,2),(7,1),(17,1),(3581,1)]),
  (5,[(2,1),(3,2),(5,1),(199,1)],2,[(2,2),(11,2)],3,[(2,1),(3,2),(5,1),(199,1)]),
  (1080,[(2,3),(3,3),(5,1),(3583,1)],7,[(2,1),(773,1),(2503,1)],7,[(2,3),(3,3),(5,1),(3583,1)]),
  (78,[(2,10),(3,1),(7,1),(13,1)],17,[(2,1),(5,2),(5591,1)],5,[(2,10)]),
  (70,[(2,1),(3,1),(5,2),(7,1),(239,1)],2,[(2,2),(43,1),(1459,1)],6,[(2,1),(3,1),(5,2),(7,1)]),
  (27,[(2,1),(3,3),(11,1),(163,1)],2,[(2,2),(5,1),(47,1)],5,[(2,1),(3,3),(11,1)]),
  (150,[(2,1),(3,1),(5,2),(17,1),(211,1)],3,[(2,6),(7,1),(1201,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (24,[(2,5),(3,2),(13,1),(23,1)],11,[(2,1),(5,1),(79,1)],5,[(2,5),(3,2),(13,1)]),
  (798,[(2,1),(3,1),(7,1),(19,1),(37,1),(97,1)],2,[(2,2),(5,1),(89,1)],3,[(2,1),(3,1),(7,1),(19,1),(37,1)]),
  (21,[(2,1),(3,1),(5,1),(7,1),(359,1)],2,[(2,2),(47,1),(401,1)],3,[(2,1),(3,1),(5,1),(7,1),(359,1)]),
  (60,[(2,2),(3,4),(5,1),(7,1),(19,1)],6,[(2,1),(17,1),(6337,1)],2,[(2,2),(3,4),(5,1)]),
  (66,[(2,4),(3,1),(11,1),(449,1)],7,[(2,1),(5,1),(151,1)],15,[(2,4),(3,1),(11,1)]),
  (2760,[(2,3),(3,1),(5,1),(23,1),(3593,1)],11,[(2,1),(17,1),(263,1)],13,[(2,3),(3,1),(5,1),(23,1),(3593,1)]),
  (45,[(2,1),(3,3),(5,1),(599,1)],3,[(2,6),(7,1)],2,[(2,1),(3,3),(5,1),(599,1)]),
  (246,[(2,1),(3,1),(5,1),(41,1),(719,1)],3,[(2,4),(31,1),(1783,1)],10,[(2,1),(3,1),(5,1),(41,1)]),
  (63,[(2,2),(3,2),(7,1),(29,1),(31,1)],2,[(2,1),(227,1),(499,1)],18,[(2,2),(3,2),(7,1),(29,1)]),
  (40,[(2,3),(3,1),(5,1),(11,1),(109,1)],7,[(2,1),(7,1),(43,1)],7,[(2,3),(3,1),(5,1),(11,1)]),
  (24,[(2,4),(3,1),(7,1),(257,1)],13,[(2,1),(5,2),(11,1)],10,[(2,4),(3,1),(7,1)]),
  (108,[(2,2),(3,3),(59,1),(61,1)],2,[(2,1),(5,1),(47,1),(827,1)],2,[(2,2),(3,3),(59,1)]),
  (28,[(2,6),(3,2),(5,2),(7,1)],17,[(2,1),(101,1),(499,1)],11,[(2,6),(3,2)]),
  (42,[(2,1),(3,1),(7,1),(13,1),(277,1)],7,[(2,3),(5,1),(19,1)],2,[(2,1),(3,1),(7,1),(13,1)]),
  (375,[(2,1),(3,1),(5,3),(1801,1)],2,[(2,2),(7,1),(19,1),(2539,1)],3,[(2,1),(3,1),(5,3),(1801,1)]),
  (300,[(2,2),(3,2),(5,2),(1201,1)],2,[(2,1),(7,1),(13,1),(5939,1)],2,[(2,2),(3,2),(5,2),(1201,1)]),
  (93,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (144,[(2,4),(3,2),(5,1),(7,1),(103,1)],17,[(2,1),(19,2)],23,[(2,4),(3,2),(5,1),(7,1)]),
  (180,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (1296,[(2,4),(3,4),(3607,1)],11,[(2,1),(5,1),(7,1),(11,1),(13,1)],7,[(2,4),(3,4),(3607,1)]),
  (6,[(2,4),(3,1),(11,1),(41,1)],5,[(2,1),(79,1)],14,[(2,4),(3,1),(11,1)]),
  (22,[(2,1),(3,2),(11,1),(401,1)],2,[(2,2),(23,1),(863,1)],3,[(2,1),(3,2),(11,1),(401,1)]),
  (12,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (270,[(2,1),(3,3),(5,1),(23,1),(157,1)],3,[(2,3),(47,1),(2593,1)],2,[(2,1),(3,3),(5,1),(23,1)])
]

private lemma c53 (n : ℕ) (l0 : 3562 ≤ n) (r0 : n < 3612) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3562 ch53 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch53] using r0)

private def ch54 : List Row := [
  (4,[(2,4),(3,1),(7,1),(43,1)],5,[(2,1),(31,1),(233,1)],22,[(2,4),(3,1),(7,1)]),
  (1680,[(2,4),(3,1),(5,1),(7,1),(3613,1)],17,[(2,1),(23,1),(127,1)],11,[(2,4),(3,1),(5,1),(7,1),(3613,1)]),
  (72,[(2,4),(3,2),(13,1),(139,1)],5,[(2,1),(281,1)],14,[(2,4),(3,2),(13,1)]),
  (50,[(2,1),(3,1),(5,3),(241,1)],2,[(2,2),(73,1),(619,1)],3,[(2,1),(3,1),(5,3)]),
  (105,[(2,5),(3,1),(5,1),(7,1),(113,1)],11,[(2,1),(13,1),(17,1),(859,1)],34,[(2,5),(3,1),(5,1),(7,1)]),
  (2430,[(2,1),(3,5),(5,1),(3617,1)],2,[(2,2),(11,1),(53,1),(3769,1)],3,[(2,1),(3,5),(5,1),(3617,1)]),
  (9,[(2,1),(3,5),(67,1)],6,[(2,4),(5,1),(11,1)],2,[(2,1),(3,5)]),
  (168,[(2,3),(3,1),(7,2),(11,1),(47,1)],13,[(2,1),(5,1),(163,1)],5,[(2,3),(3,1),(7,2)]),
  (42,[(2,3),(3,1),(5,1),(7,1),(181,1)],19,[(2,1),(19,1),(4001,1)],11,[(2,3),(3,1),(5,1),(7,1)]),
  (42,[(2,1),(3,2),(7,1),(17,1),(71,1)],3,[(2,4),(5,1),(1901,1)],3,[(2,1),(3,2),(7,1),(17,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(1811,1)],2,[(2,2),(7,2),(13,1)],3,[(2,1),(3,1),(5,1),(31,1),(1811,1)]),
  (2400,[(2,5),(3,1),(5,2),(3623,1)],7,[(2,1),(19,1),(41,1),(5581,1)],13,[(2,5),(3,1),(5,2),(3623,1)]),
  (27,[(2,3),(3,4),(151,1)],5,[(2,1),(7,1),(29,1)],13,[(2,3),(3,4)]),
  (558,[(2,1),(3,2),(5,3),(29,1),(31,1)],3,[(2,2),(7,1),(13,1),(5557,1)],6,[(2,1),(3,2),(5,3)]),
  (45,[(2,1),(3,2),(5,1),(7,2),(37,1)],3,[(2,5),(5099,1)],2,[(2,1),(3,2),(5,1),(7,2)]),
  (46,[(2,1),(3,2),(13,1),(23,1),(31,1)],3,[(2,3),(5,1),(43,1)],2,[(2,1),(3,2),(13,1),(23,1)]),
  (630,[(2,3),(3,2),(5,1),(7,1),(907,1)],13,[(2,1),(37,1),(67,1)],11,[(2,3),(3,2),(5,1),(7,1)]),
  (42,[(2,1),(3,1),(7,1),(19,1),(191,1)],3,[(2,5),(11,1),(433,1)],2,[(2,1),(3,1),(7,1),(19,1)]),
  (3,[(2,1),(3,2),(5,1),(11,2)],3,[(2,3),(1361,1)],2,[(2,1),(3,2),(5,1),(11,2)]),
  (1350,[(2,1),(3,3),(5,2),(3631,1)],3,[(2,3),(7,1),(17,1),(19,1)],10,[(2,1),(3,3),(5,2),(3631,1)]),
  (30,[(2,5),(3,1),(5,1),(227,1)],11,[(2,1),(157,1),(347,1)],7,[(2,5),(3,1),(5,1)]),
  (46,[(2,1),(3,1),(7,1),(23,1),(173,1)],2,[(2,2),(41,1),(1019,1)],3,[(2,1),(3,1),(7,1),(23,1)]),
  (33,[(2,1),(3,1),(11,1),(23,1),(79,1)],3,[(2,4),(5,1),(1499,1)],3,[(2,1),(3,1),(11,1),(23,1)]),
  (246,[(2,1),(3,1),(5,1),(41,1),(727,1)],3,[(2,8),(7,1)],2,[(2,1),(3,1),(5,1),(41,1)]),
  (15,[(2,2),(3,3),(5,1),(101,1)],2,[(2,1),(11,1),(37,1)],2,[(2,2),(3,3),(5,1)]),
  (1596,[(2,2),(3,1),(7,1),(19,1),(3637,1)],2,[(2,1),(5,2),(17,1),(6829,1)],2,[(2,2),(3,1),(7,1),(19,1),(3637,1)]),
  (30,[(2,2),(3,1),(5,1),(17,1),(107,1)],2,[(2,1),(197,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (238,[(2,1),(3,1),(7,1),(17,1),(1213,1)],3,[(2,5),(5,1),(5413,1)],7,[(2,1),(3,1),(7,1),(17,1),(1213,1)]),
  (6,[(2,4),(3,1),(5,1),(7,1),(13,1)],11,[(2,1),(61,1),(179,1)],11,[(2,4),(3,1),(5,1)]),
  (18,[(2,1),(3,2),(11,1),(331,1)],3,[(2,16)],2,[(2,1),(3,2),(11,1),(331,1)]),
  (40,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (2100,[(2,2),(3,1),(5,2),(7,1),(3643,1)],2,[(2,1),(197,1),(19417,1)],2,[(2,2),(3,1),(5,2),(7,1),(3643,1)]),
  (273,[(2,2),(3,1),(7,1),(13,1),(911,1)],2,[(2,1),(5,1),(53,1),(1877,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (28,[(2,2),(3,6),(5,1),(7,1)],2,[(2,1),(11,1),(4639,1)],2,[(2,2),(3,6)]),
  (360,[(2,4),(3,2),(5,1),(1823,1)],17,[(2,1),(13,1),(19,1),(2657,1)],14,[(2,4),(3,2),(5,1),(1823,1)]),
  (84,[(2,2),(3,1),(7,2),(521,1)],2,[(2,1),(47,1),(3259,1)],2,[(2,2),(3,1),(7,2)]),
  (4,[(2,8),(3,1),(19,1)],11,[(2,1),(5,1),(1459,1)],5,[(2,8)]),
  (240,[(2,4),(3,1),(5,1),(41,1),(89,1)],11,[(2,1),(13,2),(2591,1)],11,[(2,4),(3,1),(5,1),(41,1)]),
  (18,[(2,2),(3,2),(5,2),(73,1)],2,[(2,1),(107,1),(307,1)],6,[(2,2),(3,2),(5,2)]),
  (238,[(2,1),(3,1),(7,1),(17,1),(1217,1)],3,[(2,3),(47,1),(2311,1)],3,[(2,1),(3,1),(7,1),(17,1),(1217,1)]),
  (156,[(2,4),(3,1),(11,1),(13,1),(83,1)],7,[(2,1),(5,1),(23,1),(2477,1)],15,[(2,4),(3,1),(11,1),(13,1)]),
  (114,[(2,1),(3,1),(13,1),(19,1),(281,1)],3,[(2,3),(5,1),(29,1)],2,[(2,1),(3,1),(13,1),(19,1)]),
  (2,[(2,2),(3,2),(7,1),(29,1)],2,[(2,1),(13,1),(281,1)],6,[(2,2),(3,2),(7,1)]),
  (24,[(2,3),(3,1),(5,1),(17,1),(43,1)],7,[(2,1),(61,1),(719,1)],11,[(2,3),(3,1),(5,1),(17,1)]),
  (57,[(2,3),(3,1),(19,1),(457,1)],7,[(2,1),(5,1),(7,1),(13,1)],5,[(2,3),(3,1),(19,1),(457,1)]),
  (4,[(2,2),(3,1),(23,1),(53,1)],2,[(2,1),(71,1)],2,[(2,2),(3,1),(23,1)]),
  (1056,[(2,6),(3,1),(11,1),(31,1),(59,1)],5,[(2,1),(13,1),(101,1)],17,[(2,6),(3,1),(11,1)]),
  (2508,[(2,2),(3,1),(11,1),(19,1),(3659,1)],2,[(2,1),(5,1),(17,1),(23,1)],2,[(2,2),(3,1),(11,1),(19,1),(3659,1)]),
  (9,[(2,2),(3,3),(5,1),(61,1)],2,[(2,1),(43,1),(383,1)],2,[(2,2),(3,3),(5,1)]),
  (438,[(2,1),(3,1),(7,1),(73,1),(523,1)],2,[(2,2),(311,1),(1289,1)],3,[(2,1),(3,1),(7,1),(73,1)])
]

private lemma c54 (n : ℕ) (l0 : 3612 ≤ n) (r0 : n < 3662) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3612 ch54 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch54] using r0)

private def ch55 : List Row := [
  (609,[(2,1),(3,1),(7,1),(29,1),(1831,1)],2,[(2,2),(103,1),(5413,1)],3,[(2,1),(3,1),(7,1),(29,1),(1831,1)]),
  (34,[(2,1),(3,2),(11,1),(17,1),(37,1)],2,[(2,2),(5,1),(13,1),(479,1)],3,[(2,1),(3,2),(11,1),(17,1)]),
  (288,[(2,9),(3,2),(229,1)],11,[(2,1),(5,1),(11,1),(53,1)],5,[(2,9),(3,2)]),
  (174,[(2,1),(3,1),(5,1),(29,1),(733,1)],2,[(2,2),(131,1),(1217,1)],12,[(2,1),(3,1),(5,1),(29,1)]),
  (2,[(2,2),(3,1),(13,1),(47,1)],2,[(2,1),(5,1),(733,1)],6,[(2,2),(3,1),(13,1)]),
  (60,[(2,2),(3,1),(5,1),(19,1),(193,1)],2,[(2,1),(23,1),(4783,1)],6,[(2,2),(3,1),(5,1),(19,1)]),
  (36,[(2,4),(3,2),(7,1),(131,1)],5,[(2,1),(103,1),(641,1)],26,[(2,4),(3,2),(7,1)]),
  (168,[(2,3),(3,2),(7,1),(1223,1)],17,[(2,1),(5,1),(53,1),(1163,1)],10,[(2,3),(3,2),(7,1),(1223,1)]),
  (15,[(2,1),(3,1),(5,2),(367,1)],6,[(2,3),(7,1),(983,1)],2,[(2,1),(3,1),(5,2),(367,1)]),
  (2610,[(2,1),(3,2),(5,1),(29,1),(3671,1)],2,[(2,2),(11,1),(71,1)],6,[(2,1),(3,2),(5,1),(29,1),(3671,1)]),
  (1,[(2,3),(3,3),(17,1)],13,[(2,1),(5,1),(367,1)],5,[(2,3),(3,3)]),
  (1674,[(2,1),(3,3),(31,1),(3673,1)],6,[(2,3),(5,2),(71,1)],2,[(2,1),(3,3),(31,1),(3673,1)]),
  (12,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (2,[(2,1),(3,1),(5,2),(7,2)],2,[(2,2),(11,1),(167,1)],6,[(2,1),(3,1),(5,2)]),
  (117,[(2,2),(3,2),(13,1),(919,1)],2,[(2,1),(5,1),(41,1),(1049,1)],5,[(2,2),(3,2),(13,1),(919,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(3677,1)],2,[(2,1),(13,1),(73,1),(2441,1)],10,[(2,2),(3,2),(5,1),(7,1),(3677,1)]),
  (55,[(2,1),(3,1),(5,1),(11,1),(613,1)],3,[(2,4),(47,1)],3,[(2,1),(3,1),(5,1),(11,1),(613,1)]),
  (510,[(2,1),(3,1),(5,1),(13,1),(17,1),(283,1)],11,[(2,6),(19,1),(1543,1)],2,[(2,1),(3,1),(5,1),(13,1),(17,1)]),
  (63,[(2,5),(3,2),(5,1),(7,1),(23,1)],11,[(2,1),(19,1),(6101,1)],19,[(2,5),(3,2),(5,1)]),
  (28,[(2,2),(3,2),(7,1),(409,1)],2,[(2,1),(29,1),(1777,1)],2,[(2,2),(3,2),(7,1),(409,1)]),
  (54,[(2,2),(3,3),(7,1),(263,1)],2,[(2,1),(89,1),(1117,1)],6,[(2,2),(3,3),(7,1)]),
  (180,[(2,2),(3,2),(5,1),(29,1),(127,1)],2,[(2,1),(109,1),(3041,1)],13,[(2,2),(3,2),(5,1),(29,1)]),
  (20,[(2,4),(3,1),(5,1),(307,1)],14,[(2,1),(11,1),(17,1)],14,[(2,4),(3,1),(5,1),(307,1)]),
  (6,[(2,1),(3,1),(5,1),(11,1),(67,1)],2,[(2,2),(5527,1)],6,[(2,1),(3,1),(5,1),(11,1)]),
  (162,[(2,2),(3,4),(19,1),(97,1)],2,[(2,1),(5,1),(211,1)],2,[(2,2),(3,4),(19,1)]),
  (180,[(2,2),(3,3),(5,1),(1229,1)],2,[(2,1),(167,1),(1987,1)],2,[(2,2),(3,3),(5,1),(1229,1)]),
  (39,[(2,3),(3,1),(13,1),(461,1)],7,[(2,1),(5,1),(19,1),(757,1)],11,[(2,3),(3,1),(13,1),(461,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(17,1),(31,1)],3,[(2,3),(47,1),(883,1)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (3,[(2,1),(3,3),(5,1),(41,1)],2,[(2,2),(2767,1)],3,[(2,1),(3,3),(5,1)]),
  (2052,[(2,2),(3,3),(19,1),(3691,1)],2,[(2,1),(5,1),(7,2),(13,1)],2,[(2,2),(3,3),(19,1),(3691,1)]),
  (24,[(2,5),(3,1),(13,1),(71,1)],5,[(2,1),(7,1),(6329,1)],17,[(2,5),(3,1),(13,1)]),
  (190,[(2,1),(3,1),(5,1),(19,1),(1231,1)],2,[(2,2),(11,1),(37,1)],3,[(2,1),(3,1),(5,1),(19,1),(1231,1)]),
  (405,[(2,1),(3,4),(5,1),(1847,1)],2,[(2,2),(7,2),(17,1)],3,[(2,1),(3,4),(5,1),(1847,1)]),
  (270,[(2,1),(3,3),(5,2),(739,1)],3,[(2,4),(23,1),(2711,1)],3,[(2,1),(3,3),(5,2)]),
  (15,[(2,4),(3,2),(5,1),(7,1),(11,1)],13,[(2,1),(53,1),(523,1)],31,[(2,4),(3,2),(5,1)]),
  (2184,[(2,3),(3,1),(7,1),(13,1),(3697,1)],5,[(2,1),(1223,1),(3301,1)],11,[(2,3),(3,1),(7,1),(13,1),(3697,1)]),
  (96,[(2,6),(3,1),(43,2)],5,[(2,1),(139,1),(1277,1)],11,[(2,6),(3,1),(43,2)]),
  (108,[(2,2),(3,6),(137,1)],2,[(2,1),(5,1),(7,1),(13,1)],7,[(2,2),(3,6)]),
  (24,[(2,5),(3,1),(5,2),(37,1)],7,[(2,1),(29,1),(1531,1)],7,[(2,5),(3,1),(5,2)]),
  (2130,[(2,1),(3,1),(5,1),(71,1),(3701,1)],3,[(2,3),(11,1),(29,1),(3089,1)],7,[(2,1),(3,1),(5,1),(71,1),(3701,1)]),
  (49,[(2,1),(3,1),(7,2),(617,1)],2,[(2,2),(101,1),(449,1)],3,[(2,1),(3,1),(7,2),(617,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (72,[(2,6),(3,2),(463,1)],7,[(2,1),(7,1),(43,1)],7,[(2,6),(3,2)]),
  (56,[(2,3),(3,1),(5,1),(7,1),(13,1),(19,1)],17,[(2,1),(227,1),(457,1)],31,[(2,3),(3,1),(5,1),(7,1)]),
  (48,[(2,5),(3,1),(17,1),(109,1)],5,[(2,1),(29,1),(3067,1)],7,[(2,5),(3,1),(17,1)]),
  (330,[(2,1),(3,1),(5,1),(11,2),(337,1)],2,[(2,2),(521,1)],3,[(2,1),(3,1),(5,1),(11,2)]),
  (5,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (1950,[(2,1),(3,1),(5,2),(13,1),(3709,1)],2,[(2,2),(17,1),(31,1),(47,1)],6,[(2,1),(3,1),(5,2),(13,1),(3709,1)]),
  (66,[(2,2),(3,1),(5,1),(7,1),(11,1),(53,1)],2,[(2,1),(23,1),(5323,1)],17,[(2,2),(3,1),(5,1),(7,1),(11,1)]),
  (222,[(2,1),(3,2),(37,1),(1237,1)],3,[(2,5),(5,1),(19,1)],2,[(2,1),(3,2),(37,1),(1237,1)])
]

private lemma c55 (n : ℕ) (l0 : 3662 ≤ n) (r0 : n < 3712) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3662 ch55 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch55] using r0)

private def ch56 : List Row := [
  (6,[(2,8),(3,1),(29,1)],7,[(2,1),(5,1),(17,1)],5,[(2,8)]),
  (540,[(2,2),(3,3),(5,1),(47,1),(79,1)],2,[(2,1),(31,1),(73,1)],10,[(2,2),(3,3),(5,1),(47,1)]),
  (60,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (156,[(2,2),(3,1),(5,1),(13,1),(743,1)],2,[(2,1),(19,1),(101,1)],2,[(2,2),(3,1),(5,1),(13,1)]),
  (285,[(2,2),(3,1),(5,1),(19,1),(929,1)],2,[(2,1),(7,1),(11,1),(13,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (16,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (45,[(2,1),(3,2),(5,1),(11,1),(13,2)],2,[(2,2),(151,1)],11,[(2,1),(3,2),(5,1),(11,1)]),
  (1380,[(2,2),(3,1),(5,1),(23,1),(3719,1)],2,[(2,1),(7,1),(13,1),(163,1)],6,[(2,2),(3,1),(5,1),(23,1),(3719,1)]),
  (3,[(2,3),(3,2),(5,1),(31,1)],7,[(2,1),(7,1),(797,1)],7,[(2,3),(3,2),(5,1)]),
  (90,[(2,1),(3,2),(5,1),(61,2)],3,[(2,3),(41,1),(1021,1)],2,[(2,1),(3,2),(5,1),(61,2)]),
  (429,[(2,1),(3,1),(11,1),(13,1),(1861,1)],3,[(2,6),(61,1)],2,[(2,1),(3,1),(11,1),(13,1),(1861,1)]),
  (26,[(2,1),(3,1),(13,1),(17,1),(73,1)],2,[(2,2),(7,1),(3457,1)],6,[(2,1),(3,1),(13,1),(17,1)]),
  (3,[(2,2),(3,1),(7,2),(19,1)],2,[(2,1),(5,1),(1117,1)],5,[(2,2),(3,1),(7,2)]),
  (66,[(2,1),(3,1),(5,2),(11,1),(149,1)],3,[(2,3),(79,1)],10,[(2,1),(3,1),(5,2),(11,1)]),
  (22,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (2100,[(2,2),(3,1),(5,2),(7,1),(3727,1)],2,[(2,1),(11,1),(17,2)],14,[(2,2),(3,1),(5,2),(7,1),(3727,1)]),
  (6,[(2,5),(3,1),(233,1)],5,[(2,1),(53,1),(211,1)],11,[(2,5),(3,1),(233,1)]),
  (2,[(2,1),(3,1),(11,1),(113,1)],3,[(2,5),(233,1)],2,[(2,1),(3,1),(11,1),(113,1)]),
  (24,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (12,[(2,2),(3,1),(7,1),(13,1),(41,1)],6,[(2,1),(5,1),(11,2)],5,[(2,2),(3,1),(7,1),(13,1)]),
  (39,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (1380,[(2,2),(3,1),(5,1),(23,1),(3733,1)],2,[(2,1),(7,1),(227,1)],7,[(2,2),(3,1),(5,1),(23,1),(3733,1)]),
  (375,[(2,1),(3,1),(5,3),(1867,1)],3,[(2,3),(383,1)],2,[(2,1),(3,1),(5,3),(1867,1)]),
  (14,[(2,1),(3,2),(5,1),(7,1),(83,1)],3,[(2,6),(19,1)],7,[(2,1),(3,2),(5,1),(7,1)]),
  (363,[(2,3),(3,1),(11,2),(467,1)],5,[(2,1),(7,1),(157,1)],7,[(2,3),(3,1),(11,2)]),
  (66,[(2,1),(3,1),(11,1),(37,1),(101,1)],3,[(2,4),(5,1),(3083,1)],2,[(2,1),(3,1),(11,1),(37,1)]),
  (31,[(2,1),(3,1),(7,1),(31,1),(89,1)],2,[(2,2),(59,1),(491,1)],7,[(2,1),(3,1),(7,1),(31,1)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(3739,1)],2,[(2,1),(37,1),(87917,1)],7,[(2,2),(3,1),(5,1),(29,1),(3739,1)]),
  (15,[(2,2),(3,1),(5,2),(11,1),(17,1)],2,[(2,1),(7,1),(4007,1)],7,[(2,2),(3,1),(5,2)]),
  (88,[(2,3),(3,1),(11,1),(29,1),(43,1)],5,[(2,1),(241,1),(683,1)],14,[(2,3),(3,1),(11,1),(29,1)]),
  (375,[(2,1),(3,1),(5,3),(1871,1)],3,[(2,4),(7,1),(11,1)],2,[(2,1),(3,1),(5,3),(1871,1)]),
  (30,[(2,1),(3,1),(5,1),(19,1),(197,1)],3,[(2,5),(11,2)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (2,[(2,6),(3,2),(13,1)],5,[(2,1),(19,1),(197,1)],7,[(2,6),(3,2)]),
  (18,[(2,1),(3,2),(5,1),(7,1),(107,1)],3,[(2,4),(11,1),(383,1)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (495,[(2,1),(3,2),(5,1),(11,1),(1873,1)],2,[(2,2),(13,3)],19,[(2,1),(3,2),(5,1),(11,1),(1873,1)]),
  (286,[(2,1),(3,1),(11,1),(13,1),(1249,1)],3,[(2,3),(5,1),(73,1)],2,[(2,1),(3,1),(11,1),(13,1),(1249,1)]),
  (126,[(2,3),(3,2),(7,1),(937,1)],5,[(2,1),(389,1)],11,[(2,3),(3,2),(7,1),(937,1)]),
  (48,[(2,4),(3,1),(23,1),(163,1)],7,[(2,1),(5,2),(59,1)],5,[(2,4),(3,1),(23,1)]),
  (7,[(2,1),(3,1),(5,4),(7,1)],3,[(2,3),(17,1),(193,1)],2,[(2,1),(3,1),(5,4)]),
  (72,[(2,3),(3,2),(11,2),(31,1)],7,[(2,1),(5,1),(113,1)],5,[(2,3),(3,2),(11,2)]),
  (339,[(2,3),(3,1),(7,1),(67,1),(113,1)],5,[(2,1),(769,1)],11,[(2,3),(3,1),(7,1),(67,1)]),
  (14,[(2,1),(3,3),(7,1),(139,1)],2,[(2,2),(5,1),(37,1)],3,[(2,1),(3,3),(7,1)]),
  (408,[(2,4),(3,1),(17,1),(1877,1)],31,[(2,1),(5,1),(97,1),(1579,1)],5,[(2,4),(3,1),(17,1),(1877,1)]),
  (546,[(2,1),(3,1),(5,1),(7,1),(13,1),(751,1)],2,[(2,2),(503,1)],15,[(2,1),(3,1),(5,1),(7,1),(13,1)]),
  (48,[(2,6),(3,2),(313,1)],5,[(2,1),(109,1),(827,1)],11,[(2,6),(3,2)]),
  (6,[(2,1),(3,1),(13,1),(17,2)],3,[(2,2),(5,1),(7,2)],3,[(2,1),(3,1),(13,1),(17,2)]),
  (429,[(2,1),(3,1),(11,1),(13,1),(1879,1)],2,[(2,2),(5,1),(149,1)],3,[(2,1),(3,1),(11,1),(13,1),(1879,1)]),
  (28,[(2,2),(3,1),(7,2),(179,1)],2,[(2,1),(5,3),(421,1)],6,[(2,2),(3,1),(7,2)]),
  (12,[(2,6),(3,1),(5,1),(47,1)],7,[(2,1),(17,1),(1327,1)],7,[(2,6),(3,1),(5,1)]),
  (1512,[(2,3),(3,3),(7,1),(3761,1)],11,[(2,1),(5,1),(103,1),(5521,1)],5,[(2,3),(3,3),(7,1),(3761,1)])
]

private lemma c56 (n : ℕ) (l0 : 3712 ≤ n) (r0 : n < 3762) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3712 ch56 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch56] using r0)

private def ch57 : List Row := [
  (6,[(2,2),(3,3),(11,1),(19,1)],6,[(2,1),(5,1),(37,1)],2,[(2,2),(3,3),(11,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(53,1),(71,1)],2,[(2,1),(11,1),(19,2)],6,[(2,2),(3,1),(5,1),(7,1),(53,1)]),
  (540,[(2,4),(3,3),(5,1),(941,1)],7,[(2,1),(11,2),(37,1)],14,[(2,4),(3,3),(5,1)]),
  (12,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (105,[(2,1),(3,1),(5,1),(7,2),(269,1)],2,[(2,2),(11,2),(19,1)],3,[(2,1),(3,1),(5,1),(7,2)]),
  (1710,[(2,1),(3,2),(5,1),(19,1),(3767,1)],3,[(2,5),(7,1),(149,1)],2,[(2,1),(3,2),(5,1),(19,1),(3767,1)]),
  (34,[(2,4),(3,1),(17,1),(157,1)],7,[(2,1),(5,1),(23,1),(557,1)],10,[(2,4),(3,1),(17,1)]),
  (1320,[(2,3),(3,1),(5,1),(11,1),(3769,1)],7,[(2,1),(601,1),(4139,1)],7,[(2,3),(3,1),(5,1),(11,1),(3769,1)]),
  (6,[(2,2),(3,1),(5,1),(13,1),(29,1)],2,[(2,1),(43,1),(263,1)],2,[(2,2),(3,1),(5,1),(13,1)]),
  (120,[(2,3),(3,3),(5,1),(419,1)],11,[(2,1),(11,1),(67,1)],14,[(2,3),(3,3),(5,1)]),
  (30,[(2,3),(3,1),(5,1),(23,1),(41,1)],7,[(2,1),(29,1),(1951,1)],7,[(2,3),(3,1),(5,1),(23,1)]),
  (6,[(2,1),(3,1),(7,3),(11,1)],2,[(2,2),(5659,1)],6,[(2,1),(3,1),(7,3)]),
  (2,[(2,2),(3,1),(17,1),(37,1)],2,[(2,1),(7,3)],2,[(2,2),(3,1),(17,1)]),
  (90,[(2,1),(3,2),(5,3),(151,1)],2,[(2,2),(157,1)],3,[(2,1),(3,2),(5,3)]),
  (87,[(2,6),(3,1),(29,1),(59,1)],17,[(2,1),(5,1),(7,1),(13,1)],5,[(2,6),(3,1),(29,1)]),
  (200,[(2,3),(3,1),(5,2),(1259,1)],7,[(2,1),(7,1),(79,1)],14,[(2,3),(3,1),(5,2),(1259,1)]),
  (390,[(2,2),(3,1),(5,1),(13,1),(1889,1)],2,[(2,1),(443,1),(1663,1)],2,[(2,2),(3,1),(5,1),(13,1),(1889,1)]),
  (2250,[(2,1),(3,2),(5,3),(3779,1)],2,[(2,2),(37,1),(73,1)],3,[(2,1),(3,2),(5,3),(3779,1)]),
  (2,[(2,3),(3,3),(5,1),(7,1)],13,[(2,1),(3779,1)],13,[(2,3),(3,3)]),
  (252,[(2,2),(3,2),(7,1),(19,1),(199,1)],2,[(2,1),(5,1),(151,1)],5,[(2,2),(3,2),(7,1),(19,1)]),
  (330,[(2,2),(3,1),(5,1),(11,1),(31,1),(61,1)],2,[(2,1),(7,1),(239,1)],18,[(2,2),(3,1),(5,1),(11,1),(31,1)]),
  (6,[(2,1),(3,2),(13,1),(97,1)],3,[(2,3),(2837,1)],12,[(2,1),(3,2),(13,1)]),
  (3,[(2,3),(3,1),(11,1),(43,1)],7,[(2,1),(5,2),(227,1)],7,[(2,3),(3,1),(11,1)]),
  (174,[(2,1),(3,1),(5,1),(29,1),(757,1)],3,[(2,2),(7,1),(43,1)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (45,[(2,1),(3,3),(5,1),(631,1)],3,[(2,7),(11,3)],11,[(2,1),(3,3),(5,1),(631,1)]),
  (240,[(2,4),(3,1),(5,1),(7,1),(541,1)],11,[(2,1),(131,1),(3469,1)],17,[(2,4),(3,1),(5,1),(7,1)]),
  (114,[(2,3),(3,1),(19,1),(947,1)],17,[(2,1),(5,1),(7,1),(31,1)],5,[(2,3),(3,1),(19,1),(947,1)]),
  (48,[(2,4),(3,3),(421,1)],7,[(2,1),(5,1),(13,1),(1399,1)],5,[(2,4),(3,3)]),
  (168,[(2,4),(3,1),(5,1),(7,1),(379,1)],26,[(2,1),(17,1),(61,1)],13,[(2,4),(3,1),(5,1),(7,1)]),
  (288,[(2,5),(3,2),(17,1),(223,1)],5,[(2,1),(113,1),(4831,1)],7,[(2,5),(3,2),(17,1)]),
  (9,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (2664,[(2,3),(3,2),(37,1),(3793,1)],7,[(2,1),(5,2),(179,1)],5,[(2,3),(3,2),(37,1),(3793,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(271,1)],2,[(2,2),(41,1),(347,1)],3,[(2,1),(3,1),(5,1),(7,1),(271,1)]),
  (2,[(2,1),(3,1),(5,1),(11,1),(23,1)],2,[(2,2),(7,1),(271,1)],6,[(2,1),(3,1),(5,1),(11,1)]),
  (57,[(2,2),(3,1),(13,1),(19,1),(73,1)],2,[(2,1),(5,1),(7,1),(11,1)],5,[(2,2),(3,1),(13,1),(19,1)]),
  (2310,[(2,1),(3,1),(5,1),(7,1),(11,1),(3797,1)],2,[(2,2),(61,1),(103,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1),(3797,1)]),
  (14,[(2,2),(3,2),(7,1),(211,1)],2,[(2,1),(5,1),(13,1),(409,1)],18,[(2,2),(3,2),(7,1)]),
  (12,[(2,2),(3,1),(29,1),(131,1)],2,[(2,1),(23,1),(991,1)],2,[(2,2),(3,1),(29,1)]),
  (171,[(2,3),(3,2),(5,2),(19,2)],13,[(2,1),(569,1)],7,[(2,3),(3,2),(5,2)]),
  (40,[(2,3),(3,1),(5,1),(7,1),(181,1)],19,[(2,1),(19,1),(4001,1)],11,[(2,3),(3,1),(5,1),(7,1)]),
  (621,[(2,1),(3,3),(23,1),(1901,1)],13,[(2,4),(5,1),(11,1),(2683,1)],2,[(2,1),(3,3),(23,1),(1901,1)]),
  (1980,[(2,2),(3,2),(5,1),(11,1),(3803,1)],2,[(2,1),(13,1),(109,1)],7,[(2,2),(3,2),(5,1),(11,1),(3803,1)]),
  (85,[(2,2),(3,1),(5,1),(17,1),(317,1)],2,[(2,1),(269,1),(601,1)],2,[(2,2),(3,1),(5,1),(17,1)]),
  (60,[(2,2),(3,1),(5,2),(761,1)],2,[(2,1),(7,1),(23,1),(709,1)],6,[(2,2),(3,1),(5,2),(761,1)]),
  (27,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (24,[(2,3),(3,5),(47,1)],11,[(2,1),(11,1),(4153,1)],7,[(2,3),(3,5)]),
  (96,[(2,10),(3,1),(7,1),(17,1)],5,[(2,1),(47,1),(3889,1)],11,[(2,10)]),
  (198,[(2,1),(3,2),(11,1),(13,1),(293,1)],2,[(2,2),(5,1),(7,1),(5387,1)],5,[(2,1),(3,2),(11,1),(13,1)]),
  (6,[(2,2),(3,2),(5,1),(127,1)],2,[(2,1),(11,1),(1039,1)],2,[(2,2),(3,2),(5,1)]),
  (168,[(2,3),(3,1),(7,1),(37,1),(103,1)],5,[(2,1),(157,1),(2039,1)],23,[(2,3),(3,1),(7,1),(37,1)])
]

private lemma c57 (n : ℕ) (l0 : 3762 ≤ n) (r0 : n < 3812) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3762 ch57 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch57] using r0)

private def ch58 : List Row := [
  (210,[(2,3),(3,1),(5,1),(7,1),(953,1)],11,[(2,1),(73,1),(5483,1)],11,[(2,3),(3,1),(5,1),(7,1),(953,1)]),
  (20,[(2,2),(3,1),(5,1),(31,1),(41,1)],2,[(2,1),(7,1),(13,1),(419,1)],2,[(2,2),(3,1),(5,1),(31,1)]),
  (390,[(2,2),(3,1),(5,1),(13,1),(1907,1)],2,[(2,1),(7,1),(181,1)],2,[(2,2),(3,1),(5,1),(13,1),(1907,1)]),
  (66,[(2,1),(3,1),(5,1),(7,1),(11,1),(109,1)],2,[(2,2),(19,1),(3313,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (7,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (90,[(2,1),(3,2),(5,1),(11,1),(347,1)],3,[(2,3),(23,1),(1867,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (15,[(2,1),(3,1),(5,1),(23,1),(83,1)],2,[(2,2),(103,1)],3,[(2,1),(3,1),(5,1),(23,1)]),
  (32,[(2,5),(3,1),(19,1),(67,1)],7,[(2,1),(7,2),(29,1)],7,[(2,5),(3,1),(19,1)]),
  (30,[(2,3),(3,1),(5,2),(191,1)],7,[(2,1),(11,1),(5209,1)],19,[(2,3),(3,1),(5,2)]),
  (1692,[(2,2),(3,2),(47,1),(3821,1)],2,[(2,1),(5,1),(7,1),(19,1),(4861,1)],2,[(2,2),(3,2),(47,1),(3821,1)]),
  (1,[(2,1),(3,1),(7,2),(13,1)],3,[(2,2),(5,1),(191,1)],3,[(2,1),(3,1),(7,2)]),
  (2160,[(2,4),(3,3),(5,1),(3823,1)],11,[(2,1),(11,1),(13,2)],7,[(2,4),(3,3),(5,1),(3823,1)]),
  (153,[(2,4),(3,2),(17,1),(239,1)],7,[(2,1),(5,1),(41,1),(1427,1)],5,[(2,4),(3,2),(17,1)]),
  (14,[(2,1),(3,2),(5,2),(7,1),(17,1)],2,[(2,2),(11,1),(1217,1)],3,[(2,1),(3,2),(5,2)]),
  (585,[(2,1),(3,2),(5,1),(13,1),(1913,1)],3,[(2,8),(7,1)],2,[(2,1),(3,2),(5,1),(13,1),(1913,1)]),
  (84,[(2,2),(3,1),(7,1),(43,1),(89,1)],2,[(2,1),(67,1),(2399,1)],13,[(2,2),(3,1),(7,1),(43,1)]),
  (5,[(2,2),(3,1),(5,1),(11,1),(29,1)],2,[(2,1),(7,1),(1367,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (138,[(2,1),(3,1),(7,1),(23,1),(547,1)],3,[(2,4),(5,2),(1321,1)],5,[(2,1),(3,1),(7,1),(23,1)]),
  (147,[(2,1),(3,1),(5,1),(7,2),(383,1)],3,[(2,6),(19,1)],2,[(2,1),(3,1),(5,1),(7,2)]),
  (460,[(2,2),(3,1),(5,1),(23,1),(1277,1)],2,[(2,1),(599,1),(1471,1)],2,[(2,2),(3,1),(5,1),(23,1)]),
  (21,[(2,3),(3,1),(7,1),(479,1)],17,[(2,1),(5,1),(13,1),(619,1)],5,[(2,3),(3,1),(7,1),(479,1)]),
  (2460,[(2,2),(3,1),(5,1),(41,1),(3833,1)],2,[(2,1),(11,1),(67,1),(6397,1)],2,[(2,2),(3,1),(5,1),(41,1),(3833,1)]),
  (22,[(2,2),(3,3),(11,1),(71,1)],2,[(2,1),(181,1)],2,[(2,2),(3,3),(11,1)]),
  (126,[(2,1),(3,2),(5,1),(7,1),(13,1),(59,1)],3,[(2,3),(11,1),(17,2)],7,[(2,1),(3,2),(5,1),(7,1),(13,1)]),
  (255,[(2,2),(3,1),(5,1),(7,1),(17,1),(137,1)],2,[(2,1),(41,1),(79,1)],18,[(2,2),(3,1),(5,1),(7,1),(17,1)]),
  (310,[(2,1),(3,1),(5,1),(31,1),(1279,1)],2,[(2,2),(7,1),(23,1),(1847,1)],30,[(2,1),(3,1),(5,1),(31,1),(1279,1)]),
  (6,[(2,2),(3,1),(19,1),(101,1)],2,[(2,1),(29,1),(397,1)],2,[(2,2),(3,1),(19,1)]),
  (60,[(2,2),(3,1),(5,1),(11,1),(349,1)],2,[(2,1),(41,1),(53,2)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (4,[(2,10),(3,1),(5,1)],11,[(2,1),(7,1),(1097,1)],7,[(2,10)]),
  (12,[(2,2),(3,1),(23,1),(167,1)],2,[(2,1),(5,1),(11,1),(419,1)],2,[(2,2),(3,1),(23,1)]),
  (21,[(2,1),(3,1),(7,1),(17,1),(113,1)],3,[(2,3),(5,1),(2017,1)],3,[(2,1),(3,1),(7,1),(17,1)]),
  (6,[(2,1),(3,3),(7,1),(61,1)],5,[(2,4),(11,1)],3,[(2,1),(3,3),(7,1)]),
  (18,[(2,3),(3,2),(31,2)],11,[(2,1),(5,1),(11,1),(17,1)],10,[(2,3),(3,2),(31,2)]),
  (744,[(2,3),(3,1),(5,1),(31,1),(769,1)],19,[(2,1),(19,1),(83,1)],7,[(2,3),(3,1),(5,1),(31,1)]),
  (48,[(2,5),(3,2),(641,1)],5,[(2,1),(241,1)],11,[(2,5),(3,2),(641,1)]),
  (1770,[(2,1),(3,1),(5,1),(59,1),(3847,1)],2,[(2,2),(491,1),(3467,1)],7,[(2,1),(3,1),(5,1),(59,1),(3847,1)]),
  (69,[(2,3),(3,1),(13,1),(23,1),(37,1)],14,[(2,1),(5,1),(7,1),(3793,1)],5,[(2,3),(3,1),(13,1),(23,1)]),
  (280,[(2,3),(3,1),(5,1),(7,1),(1283,1)],11,[(2,1),(19,1),(79,1)],11,[(2,3),(3,1),(5,1),(7,1),(1283,1)]),
  (3,[(2,1),(3,1),(5,2),(7,1),(11,1)],2,[(2,2),(2887,1)],7,[(2,1),(3,1),(5,2)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(3851,1)],2,[(2,1),(11,2),(27689,1)],2,[(2,2),(3,1),(5,1),(29,1),(3851,1)]),
  (26,[(2,3),(3,2),(13,1),(107,1)],7,[(2,1),(5,2),(2003,1)],5,[(2,3),(3,2),(13,1)]),
  (2250,[(2,1),(3,2),(5,3),(3853,1)],3,[(2,6),(7,1),(37,1)],3,[(2,1),(3,2),(5,3),(3853,1)]),
  (45,[(2,1),(3,2),(5,1),(41,1),(47,1)],2,[(2,2),(191,1)],13,[(2,1),(3,2),(5,1),(41,1)]),
  (8,[(2,3),(3,1),(5,1),(257,1)],7,[(2,1),(17,1),(907,1)],7,[(2,3),(3,1),(5,1),(257,1)]),
  (12,[(2,6),(3,1),(241,1)],7,[(2,1),(5,1),(7,1),(661,1)],5,[(2,6),(3,1),(241,1)]),
  (24,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (44,[(2,3),(3,1),(11,1),(643,1)],17,[(2,1),(5,3),(7,1)],5,[(2,3),(3,1),(11,1),(643,1)]),
  (12,[(2,2),(3,1),(17,1),(227,1)],2,[(2,1),(13,2)],2,[(2,2),(3,1),(17,1),(227,1)]),
  (24,[(2,5),(3,1),(5,1),(193,1)],7,[(2,1),(7,1),(13,1),(509,1)],11,[(2,5),(3,1),(5,1)]),
  (10,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)])
]

private lemma c58 (n : ℕ) (l0 : 3812 ≤ n) (r0 : n < 3862) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3812 ch58 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch58] using r0)

private def ch59 : List Row := [
  (420,[(2,3),(3,1),(5,1),(7,1),(1931,1)],11,[(2,1),(11,1),(17,1),(4337,1)],37,[(2,3),(3,1),(5,1),(7,1),(1931,1)]),
  (1914,[(2,1),(3,1),(11,1),(29,1),(3863,1)],2,[(2,2),(5,1),(337,1)],3,[(2,1),(3,1),(11,1),(29,1),(3863,1)]),
  (28,[(2,5),(3,1),(7,2),(23,1)],13,[(2,1),(5,1),(31,1),(349,1)],13,[(2,5),(3,1),(7,2)]),
  (210,[(2,1),(3,1),(5,2),(7,1),(773,1)],3,[(2,7),(17,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (708,[(2,3),(3,1),(59,1),(1933,1)],5,[(2,1),(7,1),(193,1)],7,[(2,3),(3,1),(59,1),(1933,1)]),
  (286,[(2,1),(3,1),(11,1),(13,1),(1289,1)],6,[(2,3),(5,1),(43,1)],3,[(2,1),(3,1),(11,1),(13,1),(1289,1)]),
  (276,[(2,4),(3,1),(23,1),(967,1)],5,[(2,1),(17,2),(1847,1)],7,[(2,4),(3,1),(23,1)]),
  (342,[(2,1),(3,2),(19,1),(53,1),(73,1)],2,[(2,2),(7,2),(43,1)],3,[(2,1),(3,2),(19,1),(53,1)]),
  (11,[(2,1),(3,2),(5,1),(11,1),(43,1)],3,[(2,3),(17,1),(313,1)],2,[(2,1),(3,2),(5,1),(11,1)]),
  (222,[(2,1),(3,1),(7,2),(37,1),(79,1)],3,[(2,5),(5,1),(41,1)],7,[(2,1),(3,1),(7,2),(37,1)]),
  (9,[(2,5),(3,2),(11,2)],7,[(2,1),(7,1),(19,1)],7,[(2,5),(3,2)]),
  (216,[(2,3),(3,4),(1291,1)],5,[(2,1),(31,1),(103,1)],13,[(2,3),(3,4),(1291,1)]),
  (15,[(2,1),(3,1),(5,1),(13,1),(149,1)],2,[(2,2),(73,1)],12,[(2,1),(3,1),(5,1),(13,1)]),
  (42,[(2,1),(3,1),(5,3),(7,1),(31,1)],2,[(2,2),(23,1),(29,1)],3,[(2,1),(3,1),(5,3)]),
  (43,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (1536,[(2,9),(3,1),(3877,1)],11,[(2,1),(5,1),(11,1),(43,1)],5,[(2,9),(3,1),(3877,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (238,[(2,1),(3,2),(7,1),(17,1),(431,1)],3,[(2,6),(5,2)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (69,[(2,3),(3,1),(5,1),(23,1),(97,1)],7,[(2,1),(11,1),(43,1)],7,[(2,3),(3,1),(5,1),(23,1)]),
  (1470,[(2,1),(3,1),(5,1),(7,2),(3881,1)],2,[(2,2),(41,1),(43,1)],12,[(2,1),(3,1),(5,1),(7,2),(3881,1)]),
  (90,[(2,2),(3,3),(5,1),(647,1)],2,[(2,1),(73,1),(2393,1)],2,[(2,2),(3,3),(5,1),(647,1)]),
  (264,[(2,3),(3,1),(11,2),(353,1)],17,[(2,1),(5,1),(23,1),(4457,1)],5,[(2,3),(3,1),(11,2)]),
  (228,[(2,4),(3,1),(19,1),(971,1)],7,[(2,1),(5,2),(89,1)],10,[(2,4),(3,1),(19,1),(971,1)]),
  (8,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (387,[(2,1),(3,2),(29,1),(43,1),(67,1)],3,[(2,3),(5,1),(7,1),(41,1)],3,[(2,1),(3,2),(29,1),(43,1)]),
  (90,[(2,1),(3,2),(5,1),(13,2),(23,1)],2,[(2,2),(19,1),(4603,1)],6,[(2,1),(3,2),(5,1),(13,2)]),
  (36,[(2,6),(3,7)],5,[(2,1),(47,1),(1489,1)],13,[(2,6),(3,7)]),
  (1638,[(2,1),(3,2),(7,1),(13,1),(3889,1)],2,[(2,2),(5,1),(431,1)],3,[(2,1),(3,2),(7,1),(13,1),(3889,1)]),
  (174,[(2,2),(3,1),(5,1),(29,1),(389,1)],2,[(2,1),(7,1),(13,1),(3719,1)],2,[(2,2),(3,1),(5,1),(29,1)]),
  (182,[(2,1),(3,1),(7,1),(13,1),(1297,1)],6,[(2,6),(5,1),(2213,1)],2,[(2,1),(3,1),(7,1),(13,1),(1297,1)]),
  (114,[(2,3),(3,1),(7,1),(19,1),(139,1)],5,[(2,1),(163,1),(1361,1)],17,[(2,3),(3,1),(7,1),(19,1)]),
  (30,[(2,1),(3,1),(5,1),(17,1),(229,1)],2,[(2,2),(7,1),(43,1)],6,[(2,1),(3,1),(5,1),(17,1)]),
  (5,[(2,1),(3,1),(5,1),(11,1),(59,1)],2,[(2,2),(31,1),(157,1)],11,[(2,1),(3,1),(5,1),(11,1)]),
  (6,[(2,1),(3,1),(5,1),(19,1),(41,1)],3,[(2,3),(23,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (162,[(2,4),(3,4),(487,1)],11,[(2,1),(5,2),(13,1),(971,1)],5,[(2,4),(3,4)]),
  (90,[(2,1),(3,4),(5,1),(433,1)],6,[(2,3),(7,1),(6263,1)],2,[(2,1),(3,4),(5,1)]),
  (660,[(2,3),(3,1),(5,1),(11,1),(1949,1)],7,[(2,1),(17,2),(4451,1)],14,[(2,3),(3,1),(5,1),(11,1),(1949,1)]),
  (198,[(2,1),(3,2),(7,1),(11,1),(557,1)],3,[(2,5),(5,3)],2,[(2,1),(3,2),(7,1),(11,1)]),
  (3,[(2,2),(3,2),(5,2),(13,1)],2,[(2,1),(5849,1)],6,[(2,2),(3,2),(5,2)]),
  (1008,[(2,4),(3,2),(7,1),(47,1),(83,1)],5,[(2,1),(401,1),(4903,1)],11,[(2,4),(3,2),(7,1),(47,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(1951,1)],2,[(2,2),(7,1),(11,1),(43,1)],3,[(2,1),(3,1),(5,1),(31,1),(1951,1)]),
  (370,[(2,1),(3,1),(5,1),(37,1),(1301,1)],2,[(2,2),(149,1),(2423,1)],13,[(2,1),(3,1),(5,1),(37,1),(1301,1)]),
  (33,[(2,6),(3,1),(11,1),(61,1)],17,[(2,1),(5,1),(13,1),(991,1)],5,[(2,6),(3,1),(11,1)]),
  (1122,[(2,1),(3,1),(5,1),(11,2),(17,1),(71,1)],3,[(2,5),(23,1),(5953,1)],3,[(2,1),(3,1),(5,1),(11,2)]),
  (3,[(2,1),(3,3),(7,1),(31,1)],2,[(2,2),(29,1)],6,[(2,1),(3,3),(7,1)]),
  (2886,[(2,1),(3,1),(13,1),(37,1),(3907,1)],3,[(2,4),(5,2),(7,1),(4027,1)],3,[(2,1),(3,1),(13,1),(37,1),(3907,1)]),
  (105,[(2,2),(3,1),(5,1),(7,1),(977,1)],2,[(2,1),(199,1),(1031,1)],2,[(2,2),(3,1),(5,1),(7,1),(977,1)]),
  (248,[(2,3),(3,1),(31,1),(1303,1)],11,[(2,1),(5,1),(7,1),(11,1),(1259,1)],5,[(2,3),(3,1),(31,1),(1303,1)]),
  (18,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (1728,[(2,6),(3,3),(3911,1)],5,[(2,1),(7,1),(13,1),(71,1)],7,[(2,6),(3,3),(3911,1)])
]

private lemma c59 (n : ℕ) (l0 : 3862 ≤ n) (r0 : n < 3912) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3862 ch59 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch59] using r0)

private def ch60 : List Row := [
  (24,[(2,6),(3,2),(163,1)],5,[(2,1),(13,1),(23,1)],14,[(2,6),(3,2)]),
  (36,[(2,2),(3,2),(7,1),(13,1),(43,1)],5,[(2,1),(11,1),(19,1)],10,[(2,2),(3,2),(7,1),(13,1)]),
  (210,[(2,2),(3,1),(5,1),(7,1),(19,1),(103,1)],2,[(2,1),(13,1),(101,1)],10,[(2,2),(3,1),(5,1),(7,1),(19,1)]),
  (8,[(2,3),(3,3),(5,1),(29,1)],7,[(2,1),(7,1),(2237,1)],7,[(2,3),(3,3)]),
  (18,[(2,3),(3,2),(11,1),(89,1)],5,[(2,1),(13,1),(2711,1)],17,[(2,3),(3,2),(11,1)]),
  (2904,[(2,3),(3,1),(11,2),(3917,1)],5,[(2,1),(53,1),(239,1)],17,[(2,3),(3,1),(11,2),(3917,1)]),
  (64,[(2,7),(3,1),(653,1)],7,[(2,1),(5,3),(17,1)],5,[(2,7),(3,1),(653,1)]),
  (1908,[(2,2),(3,2),(53,1),(3919,1)],6,[(2,1),(5,2),(17,1),(19,1)],2,[(2,2),(3,2),(53,1),(3919,1)]),
  (9,[(2,4),(3,2),(5,1),(7,2)],29,[(2,1),(31,1),(569,1)],23,[(2,4),(3,2),(5,1)]),
  (180,[(2,2),(3,3),(5,1),(1307,1)],2,[(2,1),(23,1),(67,1)],2,[(2,2),(3,3),(5,1),(1307,1)]),
  (345,[(2,1),(3,1),(5,1),(23,1),(37,1),(53,1)],3,[(2,7),(11,1)],11,[(2,1),(3,1),(5,1),(23,1),(37,1)]),
  (3654,[(2,1),(3,2),(7,1),(29,1),(3923,1)],3,[(2,4),(5,1),(59,1)],2,[(2,1),(3,2),(7,1),(29,1),(3923,1)]),
  (8,[(2,5),(3,2),(109,1)],31,[(2,1),(5,1),(43,1)],5,[(2,5),(3,2)]),
  (132,[(2,2),(3,1),(5,2),(11,1),(157,1)],2,[(2,1),(7,1),(23,1),(1609,1)],10,[(2,2),(3,1),(5,2),(11,1)]),
  (3,[(2,1),(3,1),(13,1),(151,1)],3,[(2,9)],2,[(2,1),(3,1),(13,1),(151,1)]),
  (6,[(2,1),(3,2),(7,1),(11,1),(17,1)],3,[(2,3),(5,1),(19,1)],2,[(2,1),(3,2),(7,1),(11,1)]),
  (30,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (2268,[(2,2),(3,4),(7,1),(3929,1)],6,[(2,1),(5,1),(373,1)],6,[(2,2),(3,4),(7,1),(3929,1)]),
  (21,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(3931,1)],6,[(2,1),(11,1),(149,1)],6,[(2,2),(3,2),(5,1),(7,1),(3931,1)]),
  (261,[(2,2),(3,2),(29,1),(983,1)],2,[(2,1),(5,4)],2,[(2,2),(3,2),(29,1)]),
  (4,[(2,2),(3,2),(19,1),(23,1)],2,[(2,1),(5,1),(11,2)],6,[(2,2),(3,2),(19,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (186,[(2,1),(3,1),(5,1),(31,1),(787,1)],2,[(2,2),(67,1),(2731,1)],3,[(2,1),(3,1),(5,1),(31,1)]),
  (42,[(2,6),(3,2),(7,1),(41,1)],19,[(2,1),(5,1),(61,1)],5,[(2,6),(3,2)]),
  (330,[(2,1),(3,1),(5,1),(11,1),(31,1),(127,1)],3,[(2,3),(17,1),(41,1)],7,[(2,1),(3,1),(5,1),(11,1),(31,1)]),
  (36,[(2,3),(3,2),(11,1),(179,1)],5,[(2,1),(73,1),(971,1)],14,[(2,3),(3,2),(11,1)]),
  (2,[(2,1),(3,1),(13,1),(101,1)],2,[(2,2),(11,1),(179,1)],3,[(2,1),(3,1),(13,1),(101,1)]),
  (18,[(2,3),(3,2),(5,1),(197,1)],7,[(2,1),(59,1),(601,1)],13,[(2,3),(3,2),(5,1)]),
  (78,[(2,1),(3,1),(7,1),(13,1),(563,1)],3,[(2,2),(31,1),(37,1)],3,[(2,1),(3,1),(7,1),(13,1),(563,1)]),
  (31,[(2,1),(3,3),(31,1),(73,1)],3,[(2,3),(5,2),(13,1)],2,[(2,1),(3,3),(31,1)]),
  (1800,[(2,3),(3,2),(5,2),(3943,1)],7,[(2,1),(7,1),(11,1),(17,1),(2711,1)],7,[(2,3),(3,2),(5,2),(3943,1)]),
  (3,[(2,3),(3,1),(17,1),(29,1)],7,[(2,1),(5,1),(7,1),(13,2)],5,[(2,3),(3,1),(17,1)]),
  (38,[(2,1),(3,1),(5,1),(19,1),(263,1)],2,[(2,2),(11,1),(3407,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (462,[(2,2),(3,1),(7,1),(11,1),(1973,1)],2,[(2,1),(5,2),(19,2)],13,[(2,2),(3,1),(7,1),(11,1),(1973,1)]),
  (1836,[(2,2),(3,3),(17,1),(3947,1)],6,[(2,1),(5,1),(11,2),(53,1)],5,[(2,2),(3,3),(17,1),(3947,1)]),
  (6,[(2,3),(3,2),(7,1),(47,1)],5,[(2,1),(13,1),(911,1)],11,[(2,3),(3,2),(7,1)]),
  (138,[(2,1),(3,1),(11,1),(23,1),(359,1)],6,[(2,6),(5,1),(13,1)],3,[(2,1),(3,1),(11,1),(23,1)]),
  (51,[(2,1),(3,1),(5,2),(17,1),(79,1)],3,[(2,3),(13,2)],2,[(2,1),(3,1),(5,2),(17,1)]),
  (102,[(2,1),(3,3),(17,1),(439,1)],3,[(2,3),(5,3)],2,[(2,1),(3,3),(17,1)]),
  (24,[(2,7),(3,1),(13,1),(19,1)],5,[(2,1),(47,1),(1009,1)],7,[(2,7),(3,1)]),
  (264,[(2,3),(3,1),(11,1),(59,1),(67,1)],19,[(2,1),(5,1),(79,1),(1321,1)],7,[(2,3),(3,1),(11,1),(59,1)]),
  (77,[(2,1),(3,1),(7,1),(11,1),(659,1)],3,[(2,3),(19,1),(2003,1)],3,[(2,1),(3,1),(7,1),(11,1),(659,1)]),
  (84,[(2,2),(3,1),(5,1),(7,2),(113,1)],2,[(2,1),(43,1),(3863,1)],6,[(2,2),(3,1),(5,1),(7,2)]),
  (72,[(2,5),(3,2),(23,1),(43,1)],7,[(2,1),(5,1),(7,1),(13,1)],7,[(2,5),(3,2),(23,1)]),
  (250,[(2,1),(3,1),(5,3),(1319,1)],3,[(2,6),(13,1),(29,1)],2,[(2,1),(3,1),(5,3),(1319,1)]),
  (945,[(2,1),(3,3),(5,1),(7,1),(1979,1)],2,[(2,2),(11,1),(13,2)],7,[(2,1),(3,3),(5,1),(7,1),(1979,1)]),
  (18,[(2,1),(3,2),(37,1),(107,1)],3,[(2,2),(5,1),(7,1),(509,1)],5,[(2,1),(3,2),(37,1)]),
  (13,[(2,3),(3,2),(5,1),(11,1),(13,1)],7,[(2,1),(7,1),(3677,1)],17,[(2,3),(3,2),(5,1)]),
  (108,[(2,2),(3,3),(17,1),(233,1)],2,[(2,1),(107,1),(1999,1)],6,[(2,2),(3,3),(17,1)])
]

private lemma c60 (n : ℕ) (l0 : 3912 ≤ n) (r0 : n < 3962) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3912 ch60 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch60] using r0)

private def ch61 : List Row := [
  (54,[(2,2),(3,3),(7,1),(283,1)],2,[(2,1),(23,1),(4651,1)],2,[(2,2),(3,3),(7,1)]),
  (270,[(2,1),(3,4),(5,1),(1321,1)],3,[(2,3),(131,1)],3,[(2,1),(3,4),(5,1),(1321,1)]),
  (120,[(2,5),(3,1),(5,1),(991,1)],7,[(2,1),(7,1),(61,1)],7,[(2,5),(3,1),(5,1),(991,1)]),
  (150,[(2,1),(3,1),(5,3),(13,1),(61,1)],2,[(2,2),(7,1),(11,1),(1931,1)],3,[(2,1),(3,1),(5,3),(13,1)]),
  (48,[(2,5),(3,2),(661,1)],5,[(2,1),(11,1),(17,1),(509,1)],17,[(2,5),(3,2),(661,1)]),
  (1776,[(2,4),(3,1),(37,1),(3967,1)],11,[(2,1),(5,1),(11,1),(19,1),(3371,1)],15,[(2,4),(3,1),(37,1),(3967,1)]),
  (24,[(2,10),(3,1),(31,1)],11,[(2,1),(5,1),(89,1)],5,[(2,10)]),
  (98,[(2,1),(3,4),(7,4)],3,[(2,5),(5,1),(11,1)],3,[(2,1),(3,4),(7,4)]),
  (30,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (42,[(2,1),(3,1),(7,1),(11,1),(19,2)],2,[(2,2),(5,1),(31,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (46,[(2,3),(3,1),(23,1),(331,1)],7,[(2,1),(5,1),(11,2)],13,[(2,3),(3,1),(23,1)]),
  (90,[(2,1),(3,2),(5,1),(29,1),(137,1)],3,[(2,6),(37,1)],2,[(2,1),(3,2),(5,1),(29,1)]),
  (558,[(2,2),(3,2),(31,1),(1987,1)],6,[(2,1),(5,1),(11,1),(19,1)],2,[(2,2),(3,2),(31,1),(1987,1)]),
  (2,[(2,1),(3,1),(5,2),(53,1)],2,[(2,2),(1987,1)],6,[(2,1),(3,1),(5,2)]),
  (12,[(2,5),(3,1),(7,1),(71,1)],11,[(2,1),(5,1),(13,1),(367,1)],10,[(2,5),(3,1),(7,1)]),
  (96,[(2,5),(3,1),(41,1),(97,1)],7,[(2,1),(5,1),(73,1)],5,[(2,5),(3,1),(41,1)]),
  (5,[(2,1),(3,2),(5,1),(13,1),(17,1)],3,[(2,4),(11,1)],2,[(2,1),(3,2),(5,1),(13,1)]),
  (42,[(2,1),(3,1),(7,1),(23,1),(173,1)],2,[(2,2),(41,1),(1019,1)],3,[(2,1),(3,1),(7,1),(23,1)]),
  (63,[(2,2),(3,2),(5,1),(7,1),(199,1)],2,[(2,1),(283,1)],26,[(2,2),(3,2),(5,1),(7,1)]),
  (240,[(2,4),(3,2),(5,1),(1327,1)],11,[(2,1),(11,1),(137,1)],23,[(2,4),(3,2),(5,1),(1327,1)]),
  (9,[(2,1),(3,2),(11,1),(181,1)],2,[(2,2),(17,2)],6,[(2,1),(3,2),(11,1)]),
  (114,[(2,1),(3,1),(7,1),(19,1),(569,1)],2,[(2,2),(5,1),(73,1)],3,[(2,1),(3,1),(7,1),(19,1)]),
  (12,[(2,6),(3,2),(83,1)],5,[(2,1),(11,1),(41,1)],7,[(2,6),(3,2)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(797,1)],2,[(2,2),(7,1),(17,1),(653,1)],3,[(2,1),(3,1),(5,1),(13,1),(797,1)]),
  (435,[(2,1),(3,1),(5,1),(29,1),(1993,1)],2,[(2,2),(11,1),(157,1)],3,[(2,1),(3,1),(5,1),(29,1),(1993,1)]),
  (74,[(2,1),(3,2),(37,1),(443,1)],2,[(2,2),(7,1),(41,1)],3,[(2,1),(3,2),(37,1)]),
  (99,[(2,2),(3,2),(11,1),(997,1)],2,[(2,1),(5,1),(13,1),(3037,1)],2,[(2,2),(3,2),(11,1),(997,1)]),
  (1638,[(2,1),(3,2),(7,1),(13,1),(3989,1)],2,[(2,2),(5,1),(383,1)],3,[(2,1),(3,2),(7,1),(13,1),(3989,1)]),
  (3,[(2,1),(3,2),(5,1),(7,1),(19,1)],3,[(2,6),(11,1)],10,[(2,1),(3,2),(5,1),(7,1)]),
  (42,[(2,1),(3,1),(7,1),(13,1),(307,1)],3,[(2,2),(5,1),(17,2)],10,[(2,1),(3,1),(7,1),(13,1)]),
  (330,[(2,4),(3,1),(5,1),(11,1),(499,1)],7,[(2,1),(7,1),(73,1),(1289,1)],7,[(2,4),(3,1),(5,1),(11,1)]),
  (4,[(2,2),(3,1),(11,3)],2,[(2,1),(5,1),(1597,1)],7,[(2,2),(3,1),(11,3)]),
  (468,[(2,3),(3,2),(13,1),(1997,1)],7,[(2,1),(5,1),(41,1),(47,1)],11,[(2,3),(3,2),(13,1),(1997,1)]),
  (30,[(2,1),(3,1),(5,2),(17,1),(47,1)],3,[(2,3),(71,1)],3,[(2,1),(3,1),(5,2),(17,1)]),
  (38,[(2,3),(3,3),(19,1),(37,1)],5,[(2,1),(23,1),(3301,1)],7,[(2,3),(3,3),(19,1)]),
  (126,[(2,1),(3,2),(7,2),(571,1)],2,[(2,2),(5,1),(13,2)],5,[(2,1),(3,2),(7,2)]),
  (459,[(2,1),(3,3),(17,1),(1999,1)],3,[(2,3),(5,1),(13,1),(3529,1)],2,[(2,1),(3,3),(17,1),(1999,1)]),
  (120,[(2,3),(3,2),(5,1),(31,1),(43,1)],7,[(2,1),(7,1),(151,1)],7,[(2,3),(3,2),(5,1),(31,1)]),
  (45,[(2,5),(3,2),(5,4)],7,[(2,1),(7,1),(13,1),(23,1)],7,[(2,5),(3,2),(5,4)]),
  (2250,[(2,1),(3,2),(5,3),(4001,1)],3,[(2,3),(17,1),(37,1)],3,[(2,1),(3,2),(5,3),(4001,1)]),
  (35,[(2,1),(3,1),(5,1),(7,1),(23,1),(29,1)],2,[(2,2),(19,2)],30,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (2070,[(2,1),(3,2),(5,1),(23,1),(4003,1)],3,[(2,12)],2,[(2,1),(3,2),(5,1),(23,1),(4003,1)]),
  (27,[(2,2),(3,3),(7,1),(11,1),(13,1)],2,[(2,1),(191,1)],2,[(2,2),(3,3),(7,1)]),
  (2,[(2,1),(3,2),(5,1),(89,1)],3,[(2,3),(7,1),(11,1)],14,[(2,1),(3,2),(5,1)]),
  (855,[(2,1),(3,2),(5,1),(19,1),(2003,1)],3,[(2,3),(7,1),(31,1),(1973,1)],12,[(2,1),(3,2),(5,1),(19,1),(2003,1)]),
  (2664,[(2,3),(3,2),(37,1),(4007,1)],5,[(2,1),(1063,1),(5021,1)],11,[(2,3),(3,2),(37,1),(4007,1)]),
  (11,[(2,3),(3,1),(11,1),(167,1)],5,[(2,1),(7,1),(47,1)],13,[(2,3),(3,1),(11,1)]),
  (78,[(2,1),(3,1),(13,1),(19,1),(211,1)],2,[(2,2),(5,2),(53,1)],6,[(2,1),(3,1),(13,1),(19,1)]),
  (33,[(2,1),(3,1),(5,1),(11,1),(401,1)],3,[(2,3),(7,1),(17,1)],11,[(2,1),(3,1),(5,1),(11,1),(401,1)]),
  (38,[(2,1),(3,1),(7,1),(19,1),(191,1)],3,[(2,5),(11,1),(433,1)],2,[(2,1),(3,1),(7,1),(19,1)])
]

private lemma c61 (n : ℕ) (l0 : 3962 ≤ n) (r0 : n < 4012) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 3962 ch61 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch61] using r0)

private def ch62 : List Row := [
  (9,[(2,2),(3,2),(17,1),(59,1)],2,[(2,1),(7,1),(2579,1)],2,[(2,2),(3,2),(17,1)]),
  (1764,[(2,2),(3,2),(7,2),(4013,1)],2,[(2,1),(5,1),(457,1)],2,[(2,2),(3,2),(7,2),(4013,1)]),
  (7,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)]),
  (18,[(2,1),(3,2),(5,1),(11,1),(73,1)],3,[(2,2),(7,1),(29,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (33,[(2,4),(3,1),(11,1),(251,1)],5,[(2,1),(23,1),(43,1)],13,[(2,4),(3,1),(11,1)]),
  (4,[(2,2),(3,1),(13,1),(103,1)],2,[(2,1),(29,1),(277,1)],2,[(2,2),(3,1),(13,1)]),
  (6,[(2,2),(3,1),(7,2),(41,1)],2,[(2,1),(17,1),(709,1)],2,[(2,2),(3,1),(7,2)]),
  (1428,[(2,2),(3,1),(7,1),(17,1),(4019,1)],2,[(2,1),(5,1),(127,1),(4519,1)],5,[(2,2),(3,1),(7,1),(17,1),(4019,1)]),
  (1,[(2,2),(3,1),(5,1),(67,1)],2,[(2,1),(7,2)],2,[(2,2),(3,1),(5,1),(67,1)]),
  (1782,[(2,1),(3,4),(11,1),(4021,1)],2,[(2,2),(5,1),(23,1),(37,1)],3,[(2,1),(3,4),(11,1),(4021,1)]),
  (414,[(2,2),(3,2),(23,1),(2011,1)],2,[(2,1),(419,1),(1987,1)],2,[(2,2),(3,2),(23,1),(2011,1)]),
  (30,[(2,1),(3,4),(5,1),(149,1)],3,[(2,4),(19,1),(397,1)],3,[(2,1),(3,4),(5,1)]),
  (495,[(2,3),(3,2),(5,1),(11,1),(503,1)],14,[(2,1),(7,1),(73,1),(1949,1)],14,[(2,3),(3,2),(5,1),(11,1)]),
  (204,[(2,2),(3,1),(5,2),(7,1),(17,1),(23,1)],2,[(2,1),(571,1)],2,[(2,2),(3,1),(5,2),(7,1)]),
  (7,[(2,1),(3,1),(7,1),(11,1),(61,1)],2,[(2,2),(5,1),(1409,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (3900,[(2,2),(3,1),(5,2),(13,1),(4027,1)],2,[(2,1),(7,1),(29,1),(101,1)],10,[(2,2),(3,1),(5,2),(13,1),(4027,1)]),
  (141,[(2,2),(3,1),(19,1),(47,1),(53,1)],2,[(2,1),(199,1),(1427,1)],2,[(2,2),(3,1),(19,1),(47,1)]),
  (42,[(2,1),(3,2),(7,1),(17,1),(79,1)],3,[(2,8),(661,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (6,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (192,[(2,6),(3,1),(29,1),(139,1)],19,[(2,1),(5,2),(23,1)],5,[(2,6),(3,1),(29,1)]),
  (25,[(2,6),(3,2),(5,2),(7,1)],17,[(2,1),(101,1),(499,1)],11,[(2,6),(3,2)]),
  (60,[(2,2),(3,1),(5,1),(37,1),(109,1)],2,[(2,1),(11,1),(17,1),(647,1)],17,[(2,2),(3,1),(5,1),(37,1)]),
  (693,[(2,1),(3,2),(7,1),(11,1),(2017,1)],3,[(2,3),(5,1),(47,1)],5,[(2,1),(3,2),(7,1),(11,1),(2017,1)]),
  (32,[(2,5),(3,1),(5,1),(269,1)],7,[(2,1),(11,1),(5869,1)],7,[(2,5),(3,1),(5,1)]),
  (147,[(2,2),(3,1),(7,2),(1009,1)],6,[(2,1),(5,1),(79,1)],11,[(2,2),(3,1),(7,2),(1009,1)]),
  (510,[(2,1),(3,1),(5,1),(11,1),(17,1),(367,1)],2,[(2,2),(7,1),(23,2)],11,[(2,1),(3,1),(5,1),(11,1),(17,1)]),
  (156,[(2,3),(3,2),(13,1),(673,1)],5,[(2,1),(11,2),(19,1)],7,[(2,3),(3,2),(13,1)]),
  (180,[(2,2),(3,2),(5,1),(7,1),(577,1)],2,[(2,1),(593,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (33,[(2,3),(3,1),(5,1),(11,1),(101,1)],7,[(2,1),(191,1)],28,[(2,3),(3,1),(5,1),(11,1)]),
  (28,[(2,2),(3,2),(7,1),(449,1)],2,[(2,1),(11,1),(37,1)],10,[(2,2),(3,2),(7,1),(449,1)]),
  (45,[(2,1),(3,2),(5,1),(43,1),(47,1)],3,[(2,7),(7,2)],2,[(2,1),(3,2),(5,1),(43,1)]),
  (36,[(2,2),(3,2),(13,1),(311,1)],2,[(2,1),(61,1),(1193,1)],2,[(2,2),(3,2),(13,1)]),
  (15,[(2,2),(3,2),(5,1),(337,1)],2,[(2,1),(13,1),(2333,1)],2,[(2,2),(3,2),(5,1),(337,1)]),
  (402,[(2,1),(3,1),(5,1),(67,1),(809,1)],3,[(2,3),(29,1),(43,1)],2,[(2,1),(3,1),(5,1),(67,1)]),
  (228,[(2,3),(3,1),(7,1),(17,2),(19,1)],5,[(2,1),(379,1),(1217,1)],11,[(2,3),(3,1),(7,1),(17,2)]),
  (40,[(2,3),(3,1),(5,1),(19,1),(71,1)],7,[(2,1),(29,1),(2791,1)],21,[(2,3),(3,1),(5,1),(19,1)]),
  (345,[(2,4),(3,1),(5,1),(11,1),(23,2)],13,[(2,1),(47,1),(83,1)],7,[(2,4),(3,1),(5,1),(11,1)]),
  (2730,[(2,1),(3,1),(5,1),(7,1),(13,1),(4049,1)],3,[(2,3),(11,1),(59,1)],7,[(2,1),(3,1),(5,1),(7,1),(13,1),(4049,1)]),
  (1,[(2,1),(3,4),(5,2)],3,[(2,4),(11,1)],3,[(2,1),(3,4)]),
  (1680,[(2,4),(3,1),(5,1),(7,1),(4051,1)],11,[(2,1),(11,1),(17,1),(31,1)],17,[(2,4),(3,1),(5,1),(7,1),(4051,1)]),
  (639,[(2,2),(3,2),(71,1),(1013,1)],2,[(2,1),(541,1),(2393,1)],2,[(2,2),(3,2),(71,1)]),
  (10,[(2,1),(3,1),(5,1),(7,1),(193,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(5,1),(7,1)]),
  (588,[(2,3),(3,1),(7,2),(2027,1)],13,[(2,1),(5,4),(1907,1)],5,[(2,3),(3,1),(7,2),(2027,1)]),
  (258,[(2,1),(3,1),(5,1),(43,1),(811,1)],3,[(2,2),(11,1),(13,1),(31,1)],6,[(2,1),(3,1),(5,1),(43,1)]),
  (42,[(2,4),(3,2),(7,1),(13,2)],11,[(2,1),(5,2),(3407,1)],5,[(2,4),(3,2),(7,1)]),
  (1530,[(2,1),(3,2),(5,1),(17,1),(4057,1)],3,[(2,3),(7,1),(199,1)],3,[(2,1),(3,2),(5,1),(17,1),(4057,1)]),
  (546,[(2,2),(3,1),(7,1),(13,1),(2029,1)],2,[(2,1),(19,1),(199,1)],2,[(2,2),(3,1),(7,1),(13,1),(2029,1)]),
  (18,[(2,1),(3,4),(11,1),(41,1)],2,[(2,2),(5,1),(13,1),(281,1)],3,[(2,1),(3,4),(11,1)]),
  (27,[(2,2),(3,3),(5,1),(7,1),(29,1)],2,[(2,1),(23,1),(2383,1)],10,[(2,2),(3,3),(5,1)]),
  (558,[(2,1),(3,2),(31,2),(131,1)],2,[(2,2),(71,1),(79,1)],3,[(2,1),(3,2),(31,2)])
]

private lemma c62 (n : ℕ) (l0 : 4012 ≤ n) (r0 : n < 4062) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4012 ch62 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch62] using r0)

private def ch63 : List Row := [
  (49,[(2,1),(3,1),(7,2),(677,1)],2,[(2,2),(17,1),(2927,1)],6,[(2,1),(3,1),(7,2),(677,1)]),
  (144,[(2,4),(3,2),(17,1),(239,1)],7,[(2,1),(5,1),(41,1),(1427,1)],5,[(2,4),(3,2),(17,1)]),
  (132,[(2,7),(3,1),(11,1),(127,1)],5,[(2,1),(19,2),(743,1)],17,[(2,7),(3,1),(11,1)]),
  (12,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (255,[(2,1),(3,1),(5,1),(17,1),(19,1),(107,1)],2,[(2,2),(13,1),(127,1)],11,[(2,1),(3,1),(5,1),(17,1),(19,1)]),
  (24,[(2,3),(3,1),(7,2),(83,1)],5,[(2,1),(37,1),(1319,1)],17,[(2,3),(3,1),(7,2)]),
  (21,[(2,2),(3,3),(7,1),(113,1)],2,[(2,1),(11,2),(353,1)],6,[(2,2),(3,3),(7,1)]),
  (588,[(2,2),(3,1),(7,2),(13,1),(313,1)],2,[(2,1),(5,1),(67,1),(3571,1)],5,[(2,2),(3,1),(7,2),(13,1)]),
  (6,[(2,2),(3,1),(5,1),(11,1),(37,1)],2,[(2,1),(29,1),(421,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (22,[(2,1),(3,1),(11,1),(23,1),(59,1)],3,[(2,3),(5,1),(2239,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (51,[(2,3),(3,1),(17,1),(509,1)],14,[(2,1),(5,1),(19,1),(1093,1)],5,[(2,3),(3,1),(17,1),(509,1)]),
  (1860,[(2,2),(3,1),(5,1),(31,1),(4073,1)],6,[(2,1),(7,1),(17,1),(139,1)],7,[(2,2),(3,1),(5,1),(31,1),(4073,1)]),
  (17,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (294,[(2,1),(3,1),(5,2),(7,2),(163,1)],3,[(2,5),(29,1),(1291,1)],2,[(2,1),(3,1),(5,2),(7,2)]),
  (168,[(2,5),(3,1),(7,1),(1019,1)],5,[(2,1),(89,1),(3847,1)],11,[(2,5),(3,1),(7,1),(1019,1)]),
  (24,[(2,3),(3,4),(151,1)],5,[(2,1),(7,1),(29,1)],13,[(2,3),(3,4)]),
  (405,[(2,1),(3,4),(5,1),(2039,1)],2,[(2,2),(283,1),(1459,1)],3,[(2,1),(3,4),(5,1),(2039,1)]),
  (2850,[(2,1),(3,1),(5,2),(19,1),(4079,1)],2,[(2,2),(1093,1)],15,[(2,1),(3,1),(5,2),(19,1),(4079,1)]),
  (3,[(2,4),(3,2),(5,1),(17,1)],13,[(2,1),(29,1),(211,1)],7,[(2,4),(3,2)]),
  (42,[(2,1),(3,1),(7,2),(11,1),(53,1)],3,[(2,3),(5,2),(857,1)],12,[(2,1),(3,1),(7,2),(11,1)]),
  (81,[(2,1),(3,4),(13,1),(157,1)],7,[(2,4),(5,1),(4133,1)],5,[(2,1),(3,4),(13,1)]),
  (420,[(2,2),(3,2),(5,1),(7,1),(1361,1)],2,[(2,1),(17,1),(31,1),(1627,1)],2,[(2,2),(3,2),(5,1),(7,1),(1361,1)]),
  (90,[(2,3),(3,2),(5,1),(1021,1)],11,[(2,1),(37,1),(4967,1)],7,[(2,3),(3,2),(5,1),(1021,1)]),
  (354,[(2,1),(3,1),(5,1),(19,1),(43,1),(59,1)],3,[(2,3),(7,3)],2,[(2,1),(3,1),(5,1),(19,1),(43,1)]),
  (12,[(2,3),(3,3),(227,1)],13,[(2,1),(5,1),(4903,1)],10,[(2,3),(3,3),(227,1)]),
  (30,[(2,1),(3,1),(5,1),(61,1),(67,1)],3,[(2,4),(79,1)],12,[(2,1),(3,1),(5,1),(61,1)]),
  (9,[(2,3),(3,2),(7,1),(73,1)],17,[(2,1),(5,1),(13,1),(283,1)],15,[(2,3),(3,2),(7,1)]),
  (98,[(2,1),(3,1),(7,2),(29,1),(47,1)],3,[(2,4),(5,1),(5009,1)],2,[(2,1),(3,1),(7,2),(29,1)]),
  (240,[(2,5),(3,1),(5,2),(409,1)],11,[(2,1),(193,1),(2543,1)],7,[(2,5),(3,1),(5,2)]),
  (1932,[(2,2),(3,1),(7,1),(23,1),(4091,1)],6,[(2,1),(5,1),(17,1),(19,1)],2,[(2,2),(3,1),(7,1),(23,1),(4091,1)]),
  (1,[(2,2),(3,1),(11,1),(31,1)],2,[(2,1),(5,1),(409,1)],2,[(2,2),(3,1),(11,1)]),
  (3366,[(2,1),(3,2),(11,1),(17,1),(4093,1)],2,[(2,2),(7,2),(13,1),(5407,1)],3,[(2,1),(3,2),(11,1),(17,1),(4093,1)]),
  (297,[(2,1),(3,3),(11,1),(23,1),(89,1)],2,[(2,2),(13,1),(67,1)],3,[(2,1),(3,3),(11,1),(23,1)]),
  (14,[(2,1),(3,2),(5,1),(7,2),(13,1)],3,[(2,4),(3583,1)],2,[(2,1),(3,2),(5,1),(7,2)]),
  (252,[(2,14),(3,2),(7,1)],19,[(2,1),(5,1),(233,1)],5,[(2,14)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(17,1),(241,1)],2,[(2,1),(23,1),(29,1),(2027,1)],2,[(2,2),(3,1),(5,1),(11,1),(17,1)]),
  (99,[(2,1),(3,3),(11,1),(683,1)],2,[(2,2),(5,2),(4057,1)],7,[(2,1),(3,3),(11,1),(683,1)]),
  (3588,[(2,2),(3,1),(13,1),(23,1),(4099,1)],2,[(2,1),(5,1),(7,1),(17,2)],5,[(2,2),(3,1),(13,1),(23,1),(4099,1)]),
  (9,[(2,2),(3,2),(5,2),(41,1)],2,[(2,1),(19,1),(971,1)],2,[(2,2),(3,2),(5,2)]),
  (308,[(2,2),(3,1),(7,1),(11,1),(1367,1)],2,[(2,1),(13,2),(37,1)],2,[(2,2),(3,1),(7,1),(11,1),(1367,1)]),
  (51,[(2,1),(3,1),(7,1),(17,1),(293,1)],6,[(2,4),(5,2),(523,1)],5,[(2,1),(3,1),(7,1),(17,1)]),
  (126,[(2,1),(3,2),(7,1),(11,1),(373,1)],3,[(2,4),(79,1)],2,[(2,1),(3,2),(7,1),(11,1)]),
  (8,[(2,6),(3,3),(19,1)],13,[(2,1),(5,1),(7,2)],5,[(2,6),(3,3)]),
  (84,[(2,2),(3,1),(5,1),(7,1),(821,1)],2,[(2,1),(53,1),(3253,1)],17,[(2,2),(3,1),(5,1),(7,1),(821,1)]),
  (615,[(2,1),(3,1),(5,1),(41,1),(2053,1)],2,[(2,2),(157,1),(4021,1)],3,[(2,1),(3,1),(5,1),(41,1),(2053,1)]),
  (20,[(2,2),(3,1),(5,1),(37,2)],6,[(2,1),(7,1),(5867,1)],6,[(2,2),(3,1),(5,1),(37,2)]),
  (66,[(2,3),(3,1),(11,1),(13,1),(79,1)],10,[(2,1),(31,1),(4373,1)],7,[(2,3),(3,1),(11,1),(13,1)]),
  (312,[(2,3),(3,1),(7,1),(13,1),(587,1)],5,[(2,1),(11,1),(19,1),(3067,1)],19,[(2,3),(3,1),(7,1),(13,1)]),
  (2,[(2,2),(3,1),(5,1),(137,1)],2,[(2,1),(7,1),(587,1)],2,[(2,2),(3,1),(5,1),(137,1)]),
  (1650,[(2,1),(3,1),(5,2),(11,1),(4111,1)],2,[(2,2),(647,1),(2621,1)],7,[(2,1),(3,1),(5,2),(11,1),(4111,1)])
]

private lemma c63 (n : ℕ) (l0 : 4062 ≤ n) (r0 : n < 4112) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4062 ch63 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch63] using r0)

private def ch64 : List Row := [
  (21,[(2,4),(3,1),(7,1),(257,1)],13,[(2,1),(5,2),(11,1)],10,[(2,4),(3,1),(7,1)]),
  (126,[(2,1),(3,4),(7,1),(457,1)],2,[(2,2),(23,1),(43,1)],3,[(2,1),(3,4),(7,1)]),
  (168,[(2,4),(3,1),(7,1),(11,2),(17,1)],26,[(2,1),(5,2),(23,1)],5,[(2,4),(3,1),(7,1),(11,2)]),
  (294,[(2,1),(3,1),(5,1),(7,2),(823,1)],3,[(2,4),(83,1)],3,[(2,1),(3,1),(5,1),(7,2)]),
  (2,[(2,3),(3,1),(7,3)],11,[(2,1),(5,1),(823,1)],10,[(2,3),(3,1),(7,3)]),
  (24,[(2,3),(3,1),(23,1),(179,1)],5,[(2,1),(127,1),(389,1)],17,[(2,3),(3,1),(23,1)]),
  (75,[(2,1),(3,1),(5,2),(29,1),(71,1)],3,[(2,4),(97,1)],10,[(2,1),(3,1),(5,2),(29,1)]),
  (392,[(2,3),(3,1),(7,2),(1373,1)],5,[(2,1),(11,1),(23,1),(3191,1)],19,[(2,3),(3,1),(7,2),(1373,1)]),
  (18,[(2,4),(3,2),(5,1),(103,1)],13,[(2,1),(7,1),(5297,1)],7,[(2,4),(3,2),(5,1)]),
  (348,[(2,2),(3,1),(13,1),(29,1),(317,1)],2,[(2,1),(449,1),(1597,1)],6,[(2,2),(3,1),(13,1),(29,1)]),
  (11,[(2,1),(3,2),(11,1),(229,1)],2,[(2,2),(5,1),(2267,1)],6,[(2,1),(3,2),(11,1),(229,1)]),
  (120,[(2,3),(3,1),(5,1),(7,1),(19,1),(31,1)],11,[(2,1),(11,1),(43,1)],29,[(2,3),(3,1),(5,1),(7,1)]),
  (432,[(2,6),(3,3),(1031,1)],5,[(2,1),(17,1),(61,1)],7,[(2,6),(3,3)]),
  (50,[(2,1),(3,1),(5,5),(11,1)],3,[(2,3),(7,1),(29,1)],2,[(2,1),(3,1),(5,5)]),
  (552,[(2,4),(3,1),(23,1),(2063,1)],33,[(2,1),(5,2),(11,1),(41,1)],5,[(2,4),(3,1),(23,1),(2063,1)]),
  (1716,[(2,2),(3,1),(11,1),(13,1),(4127,1)],10,[(2,1),(5,1),(23,1),(41,1)],5,[(2,2),(3,1),(11,1),(13,1),(4127,1)]),
  (1,[(2,5),(3,1),(43,1)],5,[(2,1),(2063,1)],13,[(2,5),(3,1)]),
  (2070,[(2,1),(3,2),(5,1),(23,1),(4129,1)],2,[(2,2),(7,1),(383,1)],3,[(2,1),(3,2),(5,1),(23,1),(4129,1)]),
  (63,[(2,1),(3,2),(5,1),(7,2),(59,1)],2,[(2,2),(29,1),(2243,1)],6,[(2,1),(3,2),(5,1),(7,2)]),
  (70,[(2,1),(3,5),(5,1),(7,1),(17,1)],6,[(2,4),(11,1),(31,1)],2,[(2,1),(3,5),(5,1)]),
  (105,[(2,2),(3,1),(5,1),(7,1),(1033,1)],2,[(2,1),(53,1),(4093,1)],2,[(2,2),(3,1),(5,1),(7,1),(1033,1)]),
  (2940,[(2,2),(3,1),(5,1),(7,2),(4133,1)],2,[(2,1),(11,1),(601,1)],6,[(2,2),(3,1),(5,1),(7,2),(4133,1)]),
  (8,[(2,4),(3,1),(13,1),(53,1)],11,[(2,1),(5,1),(3307,1)],5,[(2,4),(3,1),(13,1)]),
  (114,[(2,1),(3,1),(5,1),(19,1),(827,1)],2,[(2,2),(191,1)],12,[(2,1),(3,1),(5,1),(19,1),(827,1)]),
  (147,[(2,3),(3,1),(7,2),(11,1),(47,1)],13,[(2,1),(5,1),(163,1)],5,[(2,3),(3,1),(7,2)]),
  (36,[(2,2),(3,3),(7,1),(197,1)],2,[(2,1),(5,1),(53,1)],6,[(2,2),(3,3),(7,1)]),
  (441,[(2,1),(3,2),(7,2),(2069,1)],3,[(2,3),(11,1),(89,1)],2,[(2,1),(3,2),(7,2),(2069,1)]),
  (2520,[(2,3),(3,2),(5,1),(7,1),(4139,1)],13,[(2,1),(19,1),(83,1),(3307,1)],31,[(2,3),(3,2),(5,1),(7,1),(4139,1)]),
  (17,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (168,[(2,3),(3,1),(7,1),(41,1),(101,1)],5,[(2,1),(137,1),(2539,1)],13,[(2,3),(3,1),(7,1),(41,1)]),
  (15,[(2,1),(3,1),(5,1),(19,1),(109,1)],3,[(2,4),(11,1),(353,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (240,[(2,4),(3,2),(5,1),(1381,1)],7,[(2,1),(13,1),(167,1)],19,[(2,4),(3,2),(5,1),(1381,1)]),
  (33,[(2,4),(3,1),(7,1),(11,1),(37,1)],31,[(2,1),(5,3),(547,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (570,[(2,1),(3,1),(5,2),(19,1),(829,1)],3,[(2,3),(281,1)],3,[(2,1),(3,1),(5,2),(19,1)]),
  (85,[(2,1),(3,1),(5,1),(17,1),(691,1)],11,[(2,3),(7,2),(29,1)],2,[(2,1),(3,1),(5,1),(17,1),(691,1)]),
  (150,[(2,1),(3,1),(5,2),(11,1),(13,1),(29,1)],6,[(2,5),(7,1),(2777,1)],10,[(2,1),(3,1),(5,2),(11,1)]),
  (39,[(2,2),(3,1),(13,1),(17,1),(61,1)],6,[(2,1),(5,1),(7,1),(2311,1)],5,[(2,2),(3,1),(13,1),(17,1)]),
  (48,[(2,4),(3,3),(461,1)],7,[(2,1),(5,2),(7,1),(569,1)],5,[(2,4),(3,3),(461,1)]),
  (33,[(2,1),(3,1),(5,2),(11,1),(83,1)],3,[(2,2),(7,1),(67,1)],3,[(2,1),(3,1),(5,2),(11,1)]),
  (282,[(2,1),(3,1),(7,1),(47,1),(593,1)],2,[(2,2),(5,1),(107,1)],5,[(2,1),(3,1),(7,1),(47,1)]),
  (219,[(2,3),(3,2),(73,1),(173,1)],7,[(2,1),(7,1),(107,1)],7,[(2,3),(3,2),(73,1)]),
  (2196,[(2,2),(3,2),(61,1),(4153,1)],2,[(2,1),(733,1),(6221,1)],2,[(2,2),(3,2),(61,1),(4153,1)]),
  (42,[(2,2),(3,1),(7,1),(31,1),(67,1)],2,[(2,1),(83,1),(1051,1)],10,[(2,2),(3,1),(7,1),(31,1)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(277,1)],6,[(2,3),(11,1),(661,1)],2,[(2,1),(3,1),(5,1),(7,1),(277,1)]),
  (135,[(2,2),(3,3),(5,1),(1039,1)],2,[(2,1),(53,1),(67,1)],2,[(2,2),(3,3),(5,1),(1039,1)]),
  (2844,[(2,2),(3,2),(79,1),(4157,1)],2,[(2,1),(23,1),(43,2)],2,[(2,2),(3,2),(79,1),(4157,1)]),
  (1,[(2,1),(3,3),(7,1),(11,1)],2,[(2,2),(1039,1)],3,[(2,1),(3,3),(7,1)]),
  (2550,[(2,1),(3,1),(5,2),(17,1),(4159,1)],3,[(2,3),(7,1),(229,1)],2,[(2,1),(3,1),(5,2),(17,1),(4159,1)]),
  (12,[(2,8),(3,1),(5,1),(13,1)],7,[(2,1),(11,1),(2269,1)],19,[(2,8)]),
  (8,[(2,3),(3,1),(19,1),(73,1)],5,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(19,1)])
]

private lemma c64 (n : ℕ) (l0 : 4112 ≤ n) (r0 : n < 4162) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4112 ch64 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch64] using r0)

private def ch65 : List Row := [
  (420,[(2,3),(3,1),(5,1),(7,1),(2081,1)],13,[(2,1),(19,1),(157,1)],19,[(2,3),(3,1),(5,1),(7,1),(2081,1)]),
  (744,[(2,3),(3,1),(23,1),(31,1),(181,1)],7,[(2,1),(5,1),(11,1),(37,1)],5,[(2,3),(3,1),(23,1),(31,1)]),
  (100,[(2,4),(3,1),(5,2),(347,1)],7,[(2,1),(17,1),(37,1)],17,[(2,4),(3,1),(5,2)]),
  (42,[(2,1),(3,1),(5,1),(7,3),(17,1)],3,[(2,4),(13,1),(29,2)],2,[(2,1),(3,1),(5,1),(7,3)]),
  (915,[(2,1),(3,1),(5,1),(61,1),(2083,1)],3,[(2,4),(37,1),(47,1)],2,[(2,1),(3,1),(5,1),(61,1),(2083,1)]),
  (64,[(2,6),(3,2),(463,1)],7,[(2,1),(7,1),(43,1)],7,[(2,6),(3,2)]),
  (456,[(2,6),(3,1),(19,1),(521,1)],5,[(2,1),(509,1),(1867,1)],22,[(2,6),(3,1),(19,1)]),
  (420,[(2,2),(3,1),(5,1),(7,1),(11,1),(379,1)],2,[(2,1),(67,1),(73,1)],6,[(2,2),(3,1),(5,1),(7,1),(11,1)]),
  (19,[(2,1),(3,1),(5,1),(19,1),(139,1)],2,[(2,2),(29,1),(683,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (612,[(2,2),(3,2),(17,1),(43,1),(97,1)],2,[(2,1),(5,2),(19,1),(2687,1)],2,[(2,2),(3,2),(17,1),(43,1)]),
  (6,[(2,3),(3,1),(7,1),(149,1)],13,[(2,1),(5,1),(2503,1)],5,[(2,3),(3,1),(7,1)]),
  (4,[(2,2),(3,1),(13,1),(107,1)],6,[(2,1),(5,1),(1669,1)],2,[(2,2),(3,1),(13,1)]),
  (390,[(2,2),(3,1),(5,1),(13,1),(2087,1)],2,[(2,1),(331,1),(2459,1)],6,[(2,2),(3,1),(5,1),(13,1),(2087,1)]),
  (60,[(2,2),(3,1),(5,3),(167,1)],2,[(2,1),(251,1)],2,[(2,2),(3,1),(5,3)]),
  (18,[(2,5),(3,4),(29,1)],5,[(2,1),(7,2),(13,1)],7,[(2,5),(3,4)]),
  (2106,[(2,1),(3,4),(13,1),(4177,1)],3,[(2,3),(5,1),(7,1),(89,1)],2,[(2,1),(3,4),(13,1),(4177,1)]),
  (444,[(2,3),(3,1),(37,1),(2089,1)],23,[(2,1),(5,1),(103,1),(1801,1)],7,[(2,3),(3,1),(37,1),(2089,1)]),
  (52,[(2,2),(3,1),(7,1),(13,1),(199,1)],2,[(2,1),(179,1),(607,1)],14,[(2,2),(3,1),(7,1),(13,1)]),
  (3,[(2,2),(3,1),(5,1),(11,1),(19,1)],2,[(2,1),(6269,1)],14,[(2,2),(3,1),(5,1),(11,1)]),
  (162,[(2,1),(3,4),(37,1),(113,1)],3,[(2,3),(5,1),(7,1),(41,1)],2,[(2,1),(3,4),(37,1)]),
  (20,[(2,3),(3,1),(5,1),(17,1),(41,1)],19,[(2,1),(19,1),(31,1)],7,[(2,3),(3,1),(5,1),(17,1)]),
  (36,[(2,2),(3,2),(47,1),(89,1)],2,[(2,1),(17,1),(43,1)],2,[(2,2),(3,2),(47,1)]),
  (78,[(2,4),(3,1),(13,1),(523,1)],7,[(2,1),(5,2),(61,1)],7,[(2,4),(3,1),(13,1)]),
  (10,[(2,1),(3,3),(5,2),(31,1)],3,[(2,3),(5231,1)],15,[(2,1),(3,3),(5,2)]),
  (27,[(2,1),(3,3),(7,1),(13,1),(23,1)],2,[(2,2),(5,1),(5651,1)],3,[(2,1),(3,3),(7,1)]),
  (60,[(2,2),(3,1),(5,1),(53,1),(79,1)],2,[(2,1),(11,1),(19,1),(601,1)],6,[(2,2),(3,1),(5,1),(53,1)]),
  (36,[(2,4),(3,3),(349,1)],5,[(2,1),(7,1),(11,2)],13,[(2,4),(3,3)]),
  (42,[(2,1),(3,1),(7,1),(59,1),(71,1)],3,[(2,6),(2749,1)],2,[(2,1),(3,1),(7,1),(59,1)]),
  (39,[(2,1),(3,1),(5,1),(13,1),(419,1)],3,[(2,4),(7,1),(1459,1)],3,[(2,1),(3,1),(5,1),(13,1),(419,1)]),
  (42,[(2,1),(3,2),(7,1),(11,1),(127,1)],2,[(2,2),(5,1),(13,1),(677,1)],10,[(2,1),(3,2),(7,1),(11,1)]),
  (66,[(2,6),(3,1),(11,1),(131,1)],23,[(2,1),(5,1),(73,1)],15,[(2,6),(3,1),(11,1)]),
  (90,[(2,1),(3,2),(5,1),(7,1),(599,1)],6,[(2,3),(43,1),(1097,1)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (33,[(2,1),(3,3),(11,1),(233,1)],3,[(2,5),(5,2)],2,[(2,1),(3,3),(11,1)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(839,1)],3,[(2,3),(7,1),(5843,1)],3,[(2,1),(3,1),(5,1),(13,1),(839,1)]),
  (102,[(2,3),(3,1),(17,1),(1049,1)],7,[(2,1),(5,1),(127,1)],5,[(2,3),(3,1),(17,1),(1049,1)]),
  (456,[(2,3),(3,2),(19,1),(1399,1)],17,[(2,1),(5,1),(23,1),(53,1)],5,[(2,3),(3,2),(19,1),(1399,1)]),
  (450,[(2,2),(3,2),(5,2),(2099,1)],2,[(2,1),(577,1),(1637,1)],6,[(2,2),(3,2),(5,2),(2099,1)]),
  (60,[(2,2),(3,1),(5,1),(13,1),(17,1),(19,1)],2,[(2,1),(103,1),(1223,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (8,[(2,6),(3,1),(5,2),(7,1)],11,[(2,1),(107,1)],29,[(2,6),(3,1)]),
  (1620,[(2,2),(3,4),(5,1),(4201,1)],2,[(2,1),(863,1),(3943,1)],6,[(2,2),(3,4),(5,1),(4201,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(191,1)],2,[(2,2),(7,1),(2251,1)],3,[(2,1),(3,1),(5,1),(11,1)]),
  (20,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (102,[(2,3),(3,1),(17,1),(1051,1)],5,[(2,1),(7,1),(109,1)],14,[(2,3),(3,1),(17,1),(1051,1)]),
  (42,[(2,1),(3,1),(5,1),(7,1),(29,2)],3,[(2,5),(5519,1)],7,[(2,1),(3,1),(5,1),(7,1),(29,2)]),
  (72,[(2,4),(3,3),(701,1)],7,[(2,1),(5,1),(11,1),(2753,1)],5,[(2,4),(3,3),(701,1)]),
  (414,[(2,1),(3,2),(7,1),(23,1),(601,1)],3,[(2,7),(11,1)],7,[(2,1),(3,2),(7,1),(23,1)]),
  (54,[(2,5),(3,3),(263,1)],7,[(2,1),(5,1),(31,1),(733,1)],5,[(2,5),(3,3)]),
  (42,[(2,1),(3,2),(7,1),(23,1),(61,1)],3,[(2,3),(19,1),(1163,1)],2,[(2,1),(3,2),(7,1),(23,1)]),
  (78,[(2,2),(3,1),(5,1),(13,1),(421,1)],2,[(2,1),(113,1),(1453,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (2262,[(2,1),(3,1),(13,1),(29,1),(4211,1)],3,[(2,5),(5,1),(37,1)],2,[(2,1),(3,1),(13,1),(29,1),(4211,1)])
]

private lemma c65 (n : ℕ) (l0 : 4162 ≤ n) (r0 : n < 4212) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4162 ch65 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch65] using r0)

private def ch66 : List Row := [
  (29,[(2,2),(3,4),(13,1),(29,1)],2,[(2,1),(157,1),(389,1)],2,[(2,2),(3,4),(13,1)]),
  (336,[(2,4),(3,1),(7,1),(11,1),(383,1)],5,[(2,1),(41,1),(61,1)],19,[(2,4),(3,1),(7,1),(11,1)]),
  (27,[(2,1),(3,3),(7,2),(43,1)],3,[(2,4),(13,1),(547,1)],2,[(2,1),(3,3),(7,2)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(281,1)],3,[(2,7),(461,1)],2,[(2,1),(3,1),(5,1),(7,1),(281,1)]),
  (12,[(2,5),(3,1),(17,1),(31,1)],7,[(2,1),(5,1),(5059,1)],5,[(2,5),(3,1),(17,1)]),
  (1596,[(2,2),(3,1),(7,1),(19,1),(4217,1)],2,[(2,1),(5,1),(149,1),(4517,1)],14,[(2,2),(3,1),(7,1),(19,1),(4217,1)]),
  (14,[(2,2),(3,1),(7,1),(19,1),(37,1)],10,[(2,1),(5,2),(1181,1)],15,[(2,2),(3,1),(7,1),(19,1)]),
  (2562,[(2,1),(3,1),(7,1),(61,1),(4219,1)],2,[(2,2),(17,1),(41,1),(3877,1)],6,[(2,1),(3,1),(7,1),(61,1),(4219,1)]),
  (24,[(2,5),(3,1),(5,1),(211,1)],17,[(2,1),(79,1),(641,1)],14,[(2,5),(3,1),(5,1)]),
  (22,[(2,1),(3,2),(7,1),(11,1),(67,1)],2,[(2,2),(5,1),(4643,1)],5,[(2,1),(3,2),(7,1),(11,1)]),
  (630,[(2,2),(3,2),(5,1),(7,1),(2111,1)],2,[(2,1),(23,1),(53,1)],2,[(2,2),(3,2),(5,1),(7,1),(2111,1)]),
  (204,[(2,2),(3,1),(17,1),(41,1),(103,1)],7,[(2,1),(5,1),(7,1),(31,1)],7,[(2,2),(3,1),(17,1),(41,1)]),
  (17,[(2,7),(3,1),(11,1),(17,1)],5,[(2,1),(7,1),(23,1)],7,[(2,7),(3,1)]),
  (228,[(2,2),(3,1),(5,2),(13,2),(19,1)],2,[(2,1),(7,1),(83,1)],2,[(2,2),(3,1),(5,2),(13,2)]),
  (492,[(2,3),(3,1),(41,1),(2113,1)],7,[(2,1),(5,1),(53,1),(3923,1)],5,[(2,3),(3,1),(41,1),(2113,1)]),
  (210,[(2,1),(3,2),(5,1),(7,1),(1409,1)],2,[(2,2),(313,1)],11,[(2,1),(3,2),(5,1),(7,1),(1409,1)]),
  (15,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (1512,[(2,3),(3,3),(7,1),(4229,1)],5,[(2,1),(31,1),(151,1)],17,[(2,3),(3,3),(7,1),(4229,1)]),
  (1,[(2,1),(3,2),(5,1),(47,1)],2,[(2,2),(7,1),(151,1)],3,[(2,1),(3,2),(5,1)]),
  (1890,[(2,1),(3,3),(5,1),(7,1),(4231,1)],3,[(2,2),(37,1),(71,1)],6,[(2,1),(3,3),(5,1),(7,1),(4231,1)]),
  (90,[(2,4),(3,2),(5,1),(23,2)],7,[(2,1),(37,1),(5147,1)],44,[(2,4),(3,2),(5,1)]),
  (76,[(2,2),(3,1),(17,1),(19,1),(83,1)],2,[(2,1),(7,1),(11,1),(2089,1)],2,[(2,2),(3,1),(17,1),(19,1)]),
  (60,[(2,3),(3,1),(5,1),(29,1),(73,1)],7,[(2,1),(71,1),(1789,1)],11,[(2,3),(3,1),(5,1),(29,1)]),
  (6,[(2,1),(3,1),(5,1),(7,1),(11,2)],3,[(2,6),(397,1)],7,[(2,1),(3,1),(5,1),(7,1)]),
  (30,[(2,3),(3,2),(5,1),(353,1)],7,[(2,1),(7,1),(29,1)],7,[(2,3),(3,2),(5,1)]),
  (36,[(2,2),(3,2),(19,1),(223,1)],2,[(2,1),(5,1),(7,1),(2179,1)],2,[(2,2),(3,2),(19,1)]),
  (45,[(2,1),(3,2),(5,1),(13,1),(163,1)],2,[(2,2),(7,3)],3,[(2,1),(3,2),(5,1),(13,1)]),
  (42,[(2,1),(3,4),(7,1),(157,1)],2,[(2,2),(47,1),(947,1)],3,[(2,1),(3,4),(7,1)]),
  (36,[(2,6),(3,2),(5,1),(53,1)],7,[(2,1),(167,1),(457,1)],13,[(2,6),(3,2)]),
  (1650,[(2,1),(3,1),(5,2),(11,1),(4241,1)],3,[(2,4),(7,1),(43,1)],10,[(2,1),(3,1),(5,2),(11,1),(4241,1)]),
  (45,[(2,1),(3,3),(5,1),(7,1),(101,1)],3,[(2,3),(107,1)],7,[(2,1),(3,3),(5,1),(7,1)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(4243,1)],2,[(2,1),(653,1),(5653,1)],18,[(2,2),(3,1),(5,1),(29,1),(4243,1)]),
  (147,[(2,2),(3,1),(7,2),(1061,1)],2,[(2,1),(17,1),(59,1)],2,[(2,2),(3,1),(7,2),(1061,1)]),
  (36,[(2,2),(3,3),(5,1),(283,1)],2,[(2,1),(109,1),(701,1)],2,[(2,2),(3,3),(5,1)]),
  (15,[(2,1),(3,1),(5,1),(11,1),(193,1)],3,[(2,3),(19,1),(419,1)],15,[(2,1),(3,1),(5,1),(11,1)]),
  (90,[(2,1),(3,2),(5,1),(31,1),(137,1)],3,[(2,2),(7,1),(11,1),(17,1)],11,[(2,1),(3,2),(5,1),(31,1)]),
  (14,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (138,[(2,1),(3,1),(7,1),(23,1),(607,1)],6,[(2,3),(5,1),(107,1)],2,[(2,1),(3,1),(7,1),(23,1)]),
  (24,[(2,4),(3,1),(5,3),(17,1)],7,[(2,1),(13,1),(3923,1)],31,[(2,4),(3,1),(5,3)]),
  (78,[(2,1),(3,2),(13,2),(109,1)],3,[(2,3),(7,1),(31,1)],2,[(2,1),(3,2),(13,2)]),
  (216,[(2,5),(3,3),(1063,1)],13,[(2,1),(5,1),(29,1),(3167,1)],5,[(2,5),(3,3),(1063,1)]),
  (2304,[(2,8),(3,2),(4253,1)],11,[(2,1),(5,1),(11,1),(229,1)],5,[(2,8),(3,2),(4253,1)]),
  (77,[(2,1),(3,1),(7,1),(11,1),(709,1)],2,[(2,2),(17,1),(4817,1)],12,[(2,1),(3,1),(7,1),(11,1),(709,1)]),
  (12,[(2,2),(3,1),(5,1),(23,1),(37,1)],2,[(2,1),(7,2),(521,1)],2,[(2,2),(3,1),(5,1),(23,1)]),
  (15,[(2,5),(3,1),(5,1),(7,1),(19,1)],29,[(2,1),(59,1),(541,1)],17,[(2,5),(3,1),(5,1)]),
  (10,[(2,1),(3,2),(5,1),(11,1),(43,1)],3,[(2,3),(17,1),(313,1)],2,[(2,1),(3,2),(5,1),(11,1)]),
  (594,[(2,2),(3,3),(11,1),(2129,1)],2,[(2,1),(5,3),(67,1)],2,[(2,2),(3,3),(11,1),(2129,1)]),
  (2190,[(2,1),(3,1),(5,1),(73,1),(4259,1)],3,[(2,3),(11,1),(83,1)],2,[(2,1),(3,1),(5,1),(73,1),(4259,1)]),
  (1,[(2,2),(3,1),(5,1),(71,1)],2,[(2,1),(2129,1)],2,[(2,2),(3,1),(5,1),(71,1)]),
  (1500,[(2,2),(3,1),(5,3),(4261,1)],2,[(2,1),(83,1),(139,1)],2,[(2,2),(3,1),(5,3),(4261,1)])
]

private lemma c66 (n : ℕ) (l0 : 4212 ≤ n) (r0 : n < 4262) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4212 ch66 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch66] using r0)

private def ch67 : List Row := [
  (480,[(2,6),(3,1),(5,1),(2131,1)],11,[(2,1),(11,1),(13,1),(23,1)],19,[(2,6),(3,1),(5,1),(2131,1)]),
  (6,[(2,1),(3,2),(7,2),(29,1)],3,[(2,3),(23,1)],2,[(2,1),(3,2),(7,2)]),
  (60,[(2,5),(3,1),(5,1),(13,1),(41,1)],11,[(2,1),(11,1),(29,1)],7,[(2,5),(3,1),(5,1),(13,1)]),
  (210,[(2,1),(3,1),(5,2),(7,1),(853,1)],3,[(2,5),(13,1),(2153,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (8,[(2,4),(3,3),(79,1)],5,[(2,1),(113,1)],11,[(2,4),(3,3)]),
  (414,[(2,1),(3,2),(17,1),(23,1),(251,1)],3,[(2,3),(439,1)],2,[(2,1),(3,2),(17,1),(23,1)]),
  (216,[(2,5),(3,3),(11,1),(97,1)],7,[(2,1),(7,2),(23,1)],26,[(2,5),(3,3),(11,1)]),
  (228,[(2,2),(3,2),(19,1),(1423,1)],2,[(2,1),(5,1),(131,1)],6,[(2,2),(3,2),(19,1),(1423,1)]),
  (12,[(2,3),(3,1),(5,1),(7,1),(61,1)],23,[(2,1),(11,1),(17,1)],17,[(2,3),(3,1),(5,1),(7,1)]),
  (1782,[(2,1),(3,4),(11,1),(4271,1)],3,[(2,3),(5,1),(149,1)],2,[(2,1),(3,4),(11,1),(4271,1)]),
  (1,[(2,4),(3,1),(89,1)],7,[(2,1),(5,1),(7,1)],5,[(2,4),(3,1),(89,1)]),
  (2856,[(2,3),(3,1),(7,1),(17,1),(4273,1)],5,[(2,1),(11,1),(137,1),(4049,1)],31,[(2,3),(3,1),(7,1),(17,1),(4273,1)]),
  (507,[(2,1),(3,1),(13,2),(2137,1)],2,[(2,2),(271,1),(1999,1)],6,[(2,1),(3,1),(13,2),(2137,1)]),
  (28,[(2,2),(3,2),(5,2),(7,1),(19,1)],2,[(2,1),(97,1),(617,1)],2,[(2,2),(3,2),(5,2)]),
  (390,[(2,3),(3,1),(5,1),(13,1),(1069,1)],7,[(2,1),(7,1),(23,1),(5179,1)],11,[(2,3),(3,1),(5,1),(13,1)]),
  (366,[(2,1),(3,1),(7,1),(13,1),(47,1),(61,1)],2,[(2,2),(5,1),(23,1),(41,1)],3,[(2,1),(3,1),(7,1),(13,1),(47,1)]),
  (11,[(2,1),(3,1),(11,1),(23,1),(31,1)],3,[(2,4),(17,1)],2,[(2,1),(3,1),(11,1),(23,1)]),
  (42,[(2,1),(3,1),(7,1),(11,1),(389,1)],2,[(2,2),(179,1)],6,[(2,1),(3,1),(7,1),(11,1)]),
  (36,[(2,5),(3,2),(5,1),(107,1)],7,[(2,1),(41,1),(1879,1)],19,[(2,5),(3,2),(5,1)]),
  (242,[(2,1),(3,1),(11,2),(1427,1)],3,[(2,5),(5,3)],2,[(2,1),(3,1),(11,2),(1427,1)]),
  (636,[(2,3),(3,1),(53,1),(2141,1)],7,[(2,1),(5,2),(7,1),(31,1)],5,[(2,3),(3,1),(53,1),(2141,1)]),
  (1860,[(2,2),(3,1),(5,1),(31,1),(4283,1)],6,[(2,1),(7,1),(463,1)],6,[(2,2),(3,1),(5,1),(31,1),(4283,1)]),
  (30,[(2,3),(3,3),(5,1),(7,1),(17,1)],23,[(2,1),(13,1),(4943,1)],22,[(2,3),(3,3),(5,1)]),
  (780,[(2,2),(3,1),(5,2),(13,1),(857,1)],2,[(2,1),(541,1),(3089,1)],6,[(2,2),(3,1),(5,2),(13,1)]),
  (405,[(2,1),(3,4),(5,1),(2143,1)],2,[(2,2),(641,1)],12,[(2,1),(3,4),(5,1),(2143,1)]),
  (270,[(2,1),(3,4),(5,1),(1429,1)],3,[(2,4),(73,1)],2,[(2,1),(3,4),(5,1),(1429,1)]),
  (24,[(2,9),(3,1),(67,1)],7,[(2,1),(5,1),(41,1)],5,[(2,9)]),
  (2142,[(2,1),(3,2),(7,1),(17,1),(4289,1)],2,[(2,2),(31,1),(43,1)],3,[(2,1),(3,2),(7,1),(17,1),(4289,1)]),
  (9,[(2,1),(3,3),(5,1),(11,1),(13,1)],3,[(2,4),(19,1)],3,[(2,1),(3,3),(5,1)]),
  (150,[(2,1),(3,1),(5,2),(7,1),(613,1)],3,[(2,6),(89,1)],3,[(2,1),(3,1),(5,2),(7,1)]),
  (339,[(2,2),(3,1),(29,1),(37,1),(113,1)],2,[(2,1),(13,1),(107,1)],2,[(2,2),(3,1),(29,1),(37,1)]),
  (14,[(2,1),(3,4),(7,1),(53,1)],3,[(2,2),(5,2),(601,1)],5,[(2,1),(3,4),(7,1)]),
  (570,[(2,2),(3,1),(5,1),(19,2),(113,1)],2,[(2,1),(7,1),(79,1),(2213,1)],2,[(2,2),(3,1),(5,1),(19,2)]),
  (84,[(2,2),(3,1),(5,1),(7,1),(859,1)],2,[(2,1),(11,1),(23,2)],6,[(2,2),(3,1),(5,1),(7,1),(859,1)]),
  (23,[(2,3),(3,1),(23,1),(179,1)],5,[(2,1),(127,1),(389,1)],17,[(2,3),(3,1),(23,1)]),
  (1836,[(2,2),(3,3),(17,1),(4297,1)],2,[(2,1),(5,1),(211,1),(3739,1)],5,[(2,2),(3,3),(17,1),(4297,1)]),
  (30,[(2,2),(3,1),(5,1),(7,1),(307,1)],2,[(2,1),(23,1),(2803,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (208,[(2,4),(3,1),(13,1),(1433,1)],7,[(2,1),(5,1),(11,2)],7,[(2,4),(3,1),(13,1),(1433,1)]),
  (138,[(2,3),(3,1),(5,2),(23,1),(43,1)],7,[(2,1),(13,1),(29,1),(787,1)],11,[(2,3),(3,1),(5,2),(23,1)]),
  (582,[(2,1),(3,1),(11,1),(17,1),(23,1),(97,1)],2,[(2,2),(5,1),(257,1)],5,[(2,1),(3,1),(11,1),(17,1),(23,1)]),
  (36,[(2,3),(3,4),(239,1)],13,[(2,1),(5,1),(17,1),(911,1)],7,[(2,3),(3,4)]),
  (384,[(2,7),(3,1),(13,1),(331,1)],14,[(2,1),(5,2),(7,1),(4721,1)],5,[(2,7),(3,1),(13,1)]),
  (30,[(2,5),(3,1),(5,1),(269,1)],7,[(2,1),(11,1),(5869,1)],7,[(2,5),(3,1),(5,1)]),
  (10,[(2,1),(3,1),(5,2),(7,1),(41,1)],3,[(2,3),(5381,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (1677,[(2,1),(3,1),(13,1),(43,1),(2153,1)],3,[(2,3),(5,1),(73,1)],14,[(2,1),(3,1),(13,1),(43,1)]),
  (84,[(2,2),(3,1),(7,1),(59,1),(73,1)],2,[(2,1),(37,1),(4889,1)],2,[(2,2),(3,1),(7,1),(59,1)]),
  (24,[(2,5),(3,2),(359,1)],7,[(2,1),(5,1),(7,2)],5,[(2,5),(3,2),(359,1)]),
  (78,[(2,1),(3,1),(13,1),(31,1),(139,1)],2,[(2,2),(5,2),(3361,1)],5,[(2,1),(3,1),(13,1),(31,1)]),
  (75,[(2,1),(3,1),(5,3),(431,1)],3,[(2,4),(89,1)],10,[(2,1),(3,1),(5,3)]),
  (40,[(2,3),(3,2),(5,1),(479,1)],7,[(2,1),(7,1),(109,1)],17,[(2,3),(3,2),(5,1),(479,1)])
]

private lemma c67 (n : ℕ) (l0 : 4262 ≤ n) (r0 : n < 4312) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4262 ch67 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch67] using r0)

private def ch68 : List Row := [
  (66,[(2,4),(3,1),(7,2),(11,2)],13,[(2,1),(5,1),(149,1)],5,[(2,4),(3,1),(7,2)]),
  (480,[(2,5),(3,1),(5,1),(19,1),(227,1)],13,[(2,1),(479,1),(2161,1)],22,[(2,5),(3,1),(5,1),(19,1)]),
  (57,[(2,1),(3,2),(19,1),(719,1)],3,[(2,3),(7,1),(4391,1)],2,[(2,1),(3,2),(19,1),(719,1)]),
  (132,[(2,2),(3,1),(5,1),(11,1),(863,1)],2,[(2,1),(37,1),(43,1)],2,[(2,2),(3,1),(5,1),(11,1),(863,1)]),
  (18,[(2,3),(3,2),(13,1),(83,1)],5,[(2,1),(7,1),(31,1)],14,[(2,3),(3,2),(13,1)]),
  (160,[(2,5),(3,1),(5,1),(1439,1)],7,[(2,1),(7,1),(103,1)],7,[(2,5),(3,1),(5,1),(1439,1)]),
  (114,[(2,2),(3,1),(17,1),(19,1),(127,1)],2,[(2,1),(5,3),(11,1)],5,[(2,2),(3,1),(17,1),(19,1)]),
  (42,[(2,1),(3,1),(7,2),(617,1)],2,[(2,2),(101,1),(449,1)],3,[(2,1),(3,1),(7,2),(617,1)]),
  (56,[(2,8),(3,3),(5,1),(7,1)],13,[(2,1),(29,1),(43,1)],17,[(2,8),(3,3)]),
  (30,[(2,1),(3,1),(5,1),(29,1),(149,1)],3,[(2,2),(23,1),(1409,1)],6,[(2,1),(3,1),(5,1),(29,1)]),
  (624,[(2,5),(3,1),(13,1),(2161,1)],5,[(2,1),(421,1),(3203,1)],19,[(2,5),(3,1),(13,1),(2161,1)]),
  (4,[(2,2),(3,1),(11,1),(131,1)],6,[(2,1),(5,1),(7,1),(13,1)],7,[(2,2),(3,1),(11,1)]),
  (195,[(2,2),(3,1),(5,1),(13,1),(23,1),(47,1)],2,[(2,1),(7,1),(229,1)],2,[(2,2),(3,1),(5,1),(13,1),(23,1)]),
  (54,[(2,1),(3,3),(5,2),(173,1)],2,[(2,2),(7,1),(19,1)],3,[(2,1),(3,3),(5,2)]),
  (13,[(2,1),(3,1),(7,1),(13,1),(103,1)],2,[(2,2),(17,1),(827,1)],3,[(2,1),(3,1),(7,1),(13,1)]),
  (2040,[(2,3),(3,1),(5,1),(17,1),(4327,1)],7,[(2,1),(13,1),(23,1),(29,1)],22,[(2,3),(3,1),(5,1),(17,1),(4327,1)]),
  (99,[(2,3),(3,2),(11,1),(541,1)],7,[(2,1),(5,1),(7,1),(6121,1)],5,[(2,3),(3,2),(11,1)]),
  (202,[(2,1),(3,2),(13,1),(37,1),(101,1)],3,[(2,3),(11,1),(19,1)],3,[(2,1),(3,2),(13,1),(37,1)]),
  (81,[(2,1),(3,4),(5,1),(433,1)],6,[(2,3),(7,1),(6263,1)],2,[(2,1),(3,4),(5,1)]),
  (288,[(2,5),(3,2),(61,1),(71,1)],5,[(2,1),(349,1),(1787,1)],7,[(2,5),(3,2),(61,1)]),
  (10,[(2,3),(3,1),(5,1),(19,2)],11,[(2,1),(11,2)],13,[(2,3),(3,1),(5,1),(19,2)]),
  (234,[(2,1),(3,2),(7,1),(13,1),(619,1)],3,[(2,5),(5,1),(6337,1)],5,[(2,1),(3,2),(7,1),(13,1)]),
  (93,[(2,1),(3,1),(11,1),(31,1),(197,1)],3,[(2,2),(5,1),(7,1),(2879,1)],3,[(2,1),(3,1),(11,1),(31,1)]),
  (36,[(2,2),(3,3),(5,1),(17,2)],2,[(2,1),(7,1),(71,1)],2,[(2,2),(3,3),(5,1)]),
  (153,[(2,4),(3,2),(17,1),(271,1)],5,[(2,1),(89,1),(3727,1)],7,[(2,4),(3,2),(17,1)]),
  (1260,[(2,2),(3,2),(5,1),(7,1),(4337,1)],2,[(2,1),(31,1),(53,1)],6,[(2,2),(3,2),(5,1),(7,1),(4337,1)]),
  (9,[(2,1),(3,4),(241,1)],3,[(2,7),(5,1)],2,[(2,1),(3,4),(241,1)]),
  (2460,[(2,2),(3,1),(5,1),(41,1),(4339,1)],2,[(2,1),(11,1),(653,1)],13,[(2,2),(3,1),(5,1),(41,1),(4339,1)]),
  (15,[(2,2),(3,1),(5,2),(7,1),(31,1)],2,[(2,1),(11,2),(269,1)],2,[(2,2),(3,1),(5,2)]),
  (312,[(2,3),(3,2),(13,1),(1447,1)],11,[(2,1),(5,1),(17,1),(31,1)],7,[(2,3),(3,2),(13,1),(1447,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(13,1),(167,1)],3,[(2,3),(5,3),(17,1)],7,[(2,1),(3,1),(7,1),(11,1),(13,1)]),
  (24,[(2,3),(3,1),(43,1),(101,1)],7,[(2,1),(5,1),(7,1),(1489,1)],7,[(2,3),(3,1),(43,1)]),
  (18,[(2,4),(3,3),(181,1)],11,[(2,1),(5,1),(7,1),(1117,1)],5,[(2,4),(3,3)]),
  (36,[(2,2),(3,2),(5,1),(11,1),(79,1)],2,[(2,1),(197,1),(397,1)],7,[(2,2),(3,2),(5,1),(11,1)]),
  (102,[(2,2),(3,1),(17,1),(41,1),(53,1)],2,[(2,1),(5,1),(97,1)],5,[(2,2),(3,1),(17,1),(41,1)]),
  (26,[(2,1),(3,3),(7,1),(13,1),(23,1)],2,[(2,2),(5,1),(5651,1)],3,[(2,1),(3,3),(7,1)]),
  (924,[(2,4),(3,1),(7,1),(11,1),(1087,1)],19,[(2,1),(5,2),(19,1),(4229,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (2652,[(2,2),(3,1),(13,1),(17,1),(4349,1)],2,[(2,1),(41,1),(43,1)],2,[(2,2),(3,1),(13,1),(17,1),(4349,1)]),
  (32,[(2,6),(3,1),(5,2),(29,1)],7,[(2,1),(79,1),(881,1)],21,[(2,6),(3,1),(5,2)]),
  (60,[(2,2),(3,1),(5,1),(19,1),(229,1)],2,[(2,1),(7,1),(29,1),(643,1)],10,[(2,2),(3,1),(5,1),(19,1)]),
  (6,[(2,9),(3,1),(17,1)],7,[(2,1),(5,1),(7,1),(373,1)],5,[(2,9)]),
  (196,[(2,2),(3,1),(7,2),(1451,1)],2,[(2,1),(127,1),(3359,1)],2,[(2,2),(3,1),(7,2),(1451,1)]),
  (45,[(2,1),(3,2),(5,1),(7,1),(311,1)],3,[(2,3),(19,1),(1289,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (30,[(2,1),(3,1),(5,2),(13,1),(67,1)],3,[(2,3),(7,1),(2333,1)],3,[(2,1),(3,1),(5,2),(13,1)]),
  (7,[(2,2),(3,2),(7,1),(11,2)],2,[(2,1),(5,1),(3049,1)],2,[(2,2),(3,2),(7,1)]),
  (1974,[(2,1),(3,1),(7,1),(47,1),(4357,1)],2,[(2,2),(1009,1)],3,[(2,1),(3,1),(7,1),(47,1),(4357,1)]),
  (465,[(2,1),(3,1),(5,1),(31,1),(2179,1)],2,[(2,2),(17,2),(1753,1)],3,[(2,1),(3,1),(5,1),(31,1),(2179,1)]),
  (310,[(2,1),(3,1),(5,1),(31,1),(1453,1)],3,[(2,3),(53,1),(3187,1)],2,[(2,1),(3,1),(5,1),(31,1),(1453,1)]),
  (9,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (72,[(2,3),(3,2),(7,2),(89,1)],13,[(2,1),(5,1),(17,1),(1847,1)],5,[(2,3),(3,2),(7,2)])
]

private lemma c68 (n : ℕ) (l0 : 4312 ≤ n) (r0 : n < 4362) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4312 ch68 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch68] using r0)

private def ch69 : List Row := [
  (136,[(2,4),(3,1),(17,1),(727,1)],7,[(2,1),(5,1),(11,1),(5393,1)],5,[(2,4),(3,1),(17,1)]),
  (3744,[(2,5),(3,2),(13,1),(4363,1)],7,[(2,1),(5,1),(907,1)],7,[(2,5),(3,2),(13,1),(4363,1)]),
  (258,[(2,3),(3,1),(43,1),(1091,1)],13,[(2,1),(5,1),(17,1),(37,1)],10,[(2,3),(3,1),(43,1),(1091,1)]),
  (10,[(2,1),(3,2),(5,2),(97,1)],3,[(2,7),(11,1)],2,[(2,1),(3,2),(5,2)]),
  (27,[(2,1),(3,3),(37,1),(59,1)],3,[(2,3),(5,1),(7,1),(421,1)],2,[(2,1),(3,3),(37,1)]),
  (30,[(2,1),(3,1),(5,1),(11,1),(397,1)],6,[(2,6),(23,1)],2,[(2,1),(3,1),(5,1),(11,1),(397,1)]),
  (5,[(2,4),(3,1),(5,1),(7,1),(13,1)],11,[(2,1),(61,1),(179,1)],11,[(2,4),(3,1),(5,1)]),
  (408,[(2,3),(3,1),(17,2),(257,1)],7,[(2,1),(5,2),(7,1),(11,1)],5,[(2,3),(3,1),(17,2)]),
  (27,[(2,1),(3,3),(5,1),(19,1),(23,1)],2,[(2,2),(13,1),(2269,1)],3,[(2,1),(3,3),(5,1),(19,1)]),
  (28,[(2,2),(3,1),(7,1),(31,1),(47,1)],2,[(2,1),(11,1),(5563,1)],2,[(2,2),(3,1),(7,1),(31,1)]),
  (144,[(2,6),(3,2),(1093,1)],5,[(2,1),(7,1),(193,1)],11,[(2,6),(3,2),(1093,1)]),
  (2394,[(2,1),(3,2),(7,1),(19,1),(4373,1)],3,[(2,5),(5,1),(59,1)],3,[(2,1),(3,2),(7,1),(19,1),(4373,1)]),
  (32,[(2,6),(3,7)],5,[(2,1),(47,1),(1489,1)],13,[(2,6),(3,7)]),
  (6,[(2,1),(3,1),(5,4),(7,1)],3,[(2,3),(17,1),(193,1)],2,[(2,1),(3,1),(5,4)]),
  (33,[(2,3),(3,1),(11,1),(547,1)],5,[(2,1),(103,1),(701,1)],13,[(2,3),(3,1),(11,1),(547,1)]),
  (310,[(2,1),(3,1),(5,1),(31,1),(1459,1)],2,[(2,2),(127,1),(2671,1)],3,[(2,1),(3,1),(5,1),(31,1),(1459,1)]),
  (120,[(2,4),(3,1),(5,1),(11,1),(199,1)],7,[(2,1),(347,1),(757,1)],13,[(2,4),(3,1),(5,1),(11,1)]),
  (60,[(2,2),(3,1),(5,1),(29,1),(151,1)],2,[(2,1),(7,3)],2,[(2,2),(3,1),(5,1),(29,1)]),
  (15,[(2,2),(3,2),(5,2),(73,1)],2,[(2,1),(107,1),(307,1)],6,[(2,2),(3,2),(5,2)]),
  (618,[(2,1),(3,1),(13,1),(103,1),(337,1)],3,[(2,12)],2,[(2,1),(3,1),(13,1),(103,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (114,[(2,1),(3,3),(19,1),(487,1)],3,[(2,2),(5,1),(7,1),(43,1)],3,[(2,1),(3,3),(19,1)]),
  (78,[(2,6),(3,1),(13,1),(137,1)],7,[(2,1),(5,2),(7,1),(977,1)],7,[(2,6),(3,1),(13,1)]),
  (258,[(2,1),(3,1),(5,1),(43,1),(877,1)],3,[(2,6),(11,1),(1607,1)],11,[(2,1),(3,1),(5,1),(43,1)]),
  (20,[(2,3),(3,1),(5,1),(17,1),(43,1)],7,[(2,1),(61,1),(719,1)],11,[(2,3),(3,1),(5,1),(17,1)]),
  (36,[(2,2),(3,2),(41,1),(107,1)],2,[(2,1),(5,1),(17,1),(929,1)],2,[(2,2),(3,2),(41,1)]),
  (231,[(2,2),(3,1),(7,1),(11,1),(1097,1)],2,[(2,1),(457,1),(1109,1)],2,[(2,2),(3,1),(7,1),(11,1),(1097,1)]),
  (10,[(2,1),(3,1),(5,1),(7,1),(11,1),(19,1)],3,[(2,4),(13,1),(211,1)],3,[(2,1),(3,1),(5,1),(7,1)]),
  (24,[(2,4),(3,1),(5,1),(439,1)],7,[(2,1),(11,1),(4789,1)],17,[(2,4),(3,1),(5,1),(439,1)]),
  (3312,[(2,4),(3,2),(23,1),(4391,1)],7,[(2,1),(5,1),(7,1),(11,2)],7,[(2,4),(3,2),(23,1),(4391,1)]),
  (11,[(2,3),(3,2),(11,1),(61,1)],7,[(2,1),(5,1),(4831,1)],5,[(2,3),(3,2),(11,1)]),
  (120,[(2,3),(3,1),(5,1),(23,1),(191,1)],17,[(2,1),(229,1),(1151,1)],7,[(2,3),(3,1),(5,1),(23,1)]),
  (48,[(2,5),(3,1),(13,3)],7,[(2,1),(5,1),(7,1),(23,1)],17,[(2,5),(3,1),(13,3)]),
  (44,[(2,2),(3,1),(5,1),(11,1),(293,1)],2,[(2,1),(31,1),(3119,1)],7,[(2,2),(3,1),(5,1),(11,1)]),
  (42,[(2,3),(3,1),(7,2),(157,1)],13,[(2,1),(5,1),(37,1),(499,1)],10,[(2,3),(3,1),(7,2)]),
  (1596,[(2,2),(3,1),(7,1),(19,1),(4397,1)],2,[(2,1),(5,1),(701761,1)],2,[(2,2),(3,1),(7,1),(19,1),(4397,1)]),
  (99,[(2,1),(3,3),(11,1),(733,1)],3,[(2,3),(5,2),(7,1)],2,[(2,1),(3,3),(11,1),(733,1)]),
  (48,[(2,4),(3,1),(53,1),(83,1)],13,[(2,1),(5,2),(41,1)],5,[(2,4),(3,1),(53,1)]),
  (168,[(2,7),(3,1),(5,2),(7,1),(11,1)],13,[(2,1),(61,1),(73,1)],26,[(2,7),(3,1),(5,2)]),
  (22,[(2,1),(3,3),(11,1),(163,1)],2,[(2,2),(5,1),(47,1)],5,[(2,1),(3,3),(11,1)]),
  (66,[(2,2),(3,1),(11,1),(31,1),(71,1)],2,[(2,1),(5,1),(17,1),(1709,1)],2,[(2,2),(3,1),(11,1),(31,1)]),
  (240,[(2,4),(3,1),(5,1),(7,1),(17,1),(37,1)],11,[(2,1),(13,1),(97,1)],22,[(2,4),(3,1),(5,1),(7,1)]),
  (42,[(2,3),(3,2),(7,1),(367,1)],5,[(2,1),(23,1),(4021,1)],13,[(2,3),(3,2),(7,1)]),
  (78,[(2,1),(3,1),(5,1),(13,1),(881,1)],3,[(2,2),(7,2),(1753,1)],3,[(2,1),(3,1),(5,1),(13,1),(881,1)]),
  (540,[(2,3),(3,3),(5,1),(2203,1)],7,[(2,1),(563,1),(2113,1)],17,[(2,3),(3,3),(5,1),(2203,1)]),
  (34,[(2,1),(3,1),(13,1),(17,1),(113,1)],2,[(2,2),(47,1),(797,1)],3,[(2,1),(3,1),(13,1),(17,1)]),
  (21,[(2,3),(3,1),(7,1),(19,1),(29,1)],5,[(2,1),(31,1),(1493,1)],31,[(2,3),(3,1),(7,1),(19,1)]),
  (1860,[(2,2),(3,1),(5,1),(31,1),(4409,1)],2,[(2,1),(7,2),(13,1),(41,1)],2,[(2,2),(3,1),(5,1),(31,1),(4409,1)]),
  (2,[(2,2),(3,2),(5,1),(7,2)],2,[(2,1),(4409,1)],2,[(2,2),(3,2),(5,1)]),
  (18,[(2,1),(3,2),(11,1),(401,1)],2,[(2,2),(23,1),(863,1)],3,[(2,1),(3,2),(11,1),(401,1)])
]

private lemma c69 (n : ℕ) (l0 : 4362 ≤ n) (r0 : n < 4412) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4362 ch69 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch69] using r0)

private def ch70 : List Row := [
  (246,[(2,3),(3,1),(41,1),(1103,1)],7,[(2,1),(5,2),(7,2)],5,[(2,3),(3,1),(41,1),(1103,1)]),
  (220,[(2,2),(3,1),(5,1),(11,1),(1471,1)],2,[(2,1),(7,1),(31,1),(2237,1)],6,[(2,2),(3,1),(5,1),(11,1),(1471,1)]),
  (825,[(2,1),(3,1),(5,2),(11,1),(2207,1)],2,[(2,2),(353,1),(2579,1)],3,[(2,1),(3,1),(5,2),(11,1),(2207,1)]),
  (246,[(2,1),(3,1),(5,1),(41,1),(883,1)],3,[(2,3),(349,1)],10,[(2,1),(3,1),(5,1),(41,1)]),
  (60,[(2,8),(3,2),(5,1),(23,1)],7,[(2,1),(137,1),(967,1)],13,[(2,8),(3,2)]),
  (84,[(2,2),(3,1),(7,2),(631,1)],2,[(2,1),(29,1),(6397,1)],18,[(2,2),(3,1),(7,2),(631,1)]),
  (24,[(2,4),(3,1),(47,2)],19,[(2,1),(5,1),(23,1),(461,1)],5,[(2,4),(3,1),(47,2)]),
  (68,[(2,2),(3,2),(17,1),(491,1)],2,[(2,1),(5,1),(151,1)],2,[(2,2),(3,2),(17,1)]),
  (57,[(2,2),(3,1),(5,1),(13,1),(17,1),(19,1)],2,[(2,1),(103,1),(1223,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(4421,1)],2,[(2,1),(7,1),(59,1),(67,1)],6,[(2,2),(3,1),(5,1),(29,1),(4421,1)]),
  (1,[(2,1),(3,1),(11,1),(67,1)],3,[(2,2),(5,1),(13,1)],3,[(2,1),(3,1),(11,1),(67,1)]),
  (2070,[(2,1),(3,2),(5,1),(23,1),(4423,1)],3,[(2,3),(7,1),(11,1),(89,1)],3,[(2,1),(3,2),(5,1),(23,1),(4423,1)]),
  (12,[(2,5),(3,1),(7,1),(79,1)],5,[(2,1),(11,1),(19,1)],31,[(2,5),(3,1),(7,1)]),
  (30,[(2,1),(3,2),(5,3),(59,1)],10,[(2,2),(7,1),(11,1),(431,1)],3,[(2,1),(3,2),(5,3)]),
  (555,[(2,1),(3,1),(5,1),(37,1),(2213,1)],2,[(2,2),(13,1),(97,1)],6,[(2,1),(3,1),(5,1),(37,1),(2213,1)]),
  (60,[(2,2),(3,1),(5,1),(19,1),(233,1)],2,[(2,1),(59,1),(2251,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (10,[(2,3),(3,3),(5,1),(41,1)],7,[(2,1),(13,2)],7,[(2,3),(3,3)]),
  (78,[(2,1),(3,1),(13,1),(43,1),(103,1)],2,[(2,2),(5,1),(23,1),(751,1)],3,[(2,1),(3,1),(13,1),(43,1)]),
  (24,[(2,4),(3,1),(5,1),(443,1)],11,[(2,1),(17,1),(53,1)],13,[(2,4),(3,1),(5,1),(443,1)]),
  (8,[(2,3),(3,1),(7,1),(211,1)],5,[(2,1),(37,1),(479,1)],13,[(2,3),(3,1),(7,1),(211,1)]),
  (96,[(2,9),(3,1),(277,1)],13,[(2,1),(5,1),(157,1)],5,[(2,9),(3,1)]),
  (240,[(2,4),(3,1),(5,1),(11,1),(13,1),(31,1)],23,[(2,1),(181,1),(2939,1)],7,[(2,4),(3,1),(5,1),(11,1)]),
  (225,[(2,1),(3,3),(5,2),(739,1)],3,[(2,4),(23,1),(2711,1)],3,[(2,1),(3,3),(5,2)]),
  (300,[(2,2),(3,1),(5,3),(887,1)],2,[(2,1),(13,1),(73,1)],6,[(2,2),(3,1),(5,3)]),
  (168,[(2,5),(3,1),(7,1),(1109,1)],5,[(2,1),(17,1),(23,1),(953,1)],11,[(2,5),(3,1),(7,1),(1109,1)]),
  (4,[(2,2),(3,2),(17,1),(29,1)],2,[(2,1),(19,1),(467,1)],2,[(2,2),(3,2),(17,1)]),
  (15,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (18,[(2,1),(3,2),(23,1),(193,1)],2,[(2,2),(5,2),(17,1)],3,[(2,1),(3,2),(23,1)]),
  (7,[(2,3),(3,1),(5,1),(7,1),(37,1)],11,[(2,1),(41,1),(379,1)],13,[(2,3),(3,1),(5,1),(7,1)]),
  (1680,[(2,4),(3,1),(5,1),(7,1),(4441,1)],19,[(2,1),(23,1),(241,1)],11,[(2,4),(3,1),(5,1),(7,1),(4441,1)]),
  (444,[(2,3),(3,1),(37,1),(2221,1)],5,[(2,1),(83,1),(109,2)],13,[(2,3),(3,1),(37,1),(2221,1)]),
  (176,[(2,4),(3,1),(11,1),(1481,1)],5,[(2,1),(17,1),(109,1)],7,[(2,4),(3,1),(11,1),(1481,1)]),
  (30,[(2,3),(3,1),(5,1),(11,1),(101,1)],7,[(2,1),(191,1)],28,[(2,3),(3,1),(5,1),(11,1)]),
  (30,[(2,1),(3,1),(5,2),(7,1),(127,1)],2,[(2,2),(17,1),(37,1)],3,[(2,1),(3,1),(5,2),(7,1)]),
  (3,[(2,1),(3,3),(13,1),(19,1)],3,[(2,3),(1667,1)],2,[(2,1),(3,3),(13,1)]),
  (2784,[(2,5),(3,1),(29,1),(4447,1)],5,[(2,1),(13,1),(83,1),(5737,1)],17,[(2,5),(3,1),(29,1),(4447,1)]),
  (24,[(2,8),(3,1),(139,1)],13,[(2,1),(5,3),(7,1)],5,[(2,8),(3,1)]),
  (280,[(2,3),(3,1),(5,1),(7,1),(1483,1)],13,[(2,1),(139,1),(4481,1)],31,[(2,3),(3,1),(5,1),(7,1),(1483,1)]),
  (6,[(2,2),(3,1),(5,2),(89,1)],2,[(2,1),(7,1),(1907,1)],22,[(2,2),(3,1),(5,2)]),
  (3042,[(2,1),(3,2),(13,2),(4451,1)],2,[(2,2),(5,1),(347,1)],5,[(2,1),(3,2),(13,2),(4451,1)]),
  (6,[(2,3),(3,2),(7,1),(53,1)],11,[(2,1),(5,1),(2671,1)],10,[(2,3),(3,2),(7,1)]),
  (240,[(2,4),(3,1),(5,1),(61,1),(73,1)],7,[(2,1),(7,1),(23,1),(3319,1)],28,[(2,4),(3,1),(5,1),(61,1)]),
  (42,[(2,2),(3,1),(7,1),(17,1),(131,1)],2,[(2,1),(11,2),(773,1)],10,[(2,2),(3,1),(7,1),(17,1)]),
  (6,[(2,1),(3,5),(5,1),(11,1)],3,[(2,3),(13,1),(257,1)],3,[(2,1),(3,5)]),
  (423,[(2,3),(3,2),(47,1),(557,1)],5,[(2,1),(313,1),(3011,1)],7,[(2,3),(3,2),(47,1)]),
  (2016,[(2,5),(3,2),(7,1),(4457,1)],11,[(2,1),(5,1),(887,1)],10,[(2,5),(3,2),(7,1),(4457,1)]),
  (96,[(2,6),(3,2),(743,1)],5,[(2,1),(7,2),(11,1)],7,[(2,6),(3,2),(743,1)]),
  (48,[(2,4),(3,1),(7,3),(13,1)],11,[(2,1),(5,1),(17,1),(1259,1)],5,[(2,4),(3,1),(7,3)]),
  (249,[(2,2),(3,1),(5,1),(83,1),(223,1)],2,[(2,1),(11,2),(13,1)],2,[(2,2),(3,1),(5,1),(83,1)]),
  (230,[(2,1),(3,1),(5,1),(23,1),(1487,1)],2,[(2,2),(179,1),(1433,1)],6,[(2,1),(3,1),(5,1),(23,1),(1487,1)])
]

private lemma c70 (n : ℕ) (l0 : 4412 ≤ n) (r0 : n < 4462) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4412 ch70 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch70] using r0)

private def ch71 : List Row := [
  (21,[(2,1),(3,1),(7,1),(23,1),(97,1)],2,[(2,2),(5,2),(937,1)],5,[(2,1),(3,1),(7,1),(23,1)]),
  (2124,[(2,2),(3,2),(59,1),(4463,1)],2,[(2,1),(5,1),(479,1)],5,[(2,2),(3,2),(59,1),(4463,1)]),
  (7,[(2,4),(3,2),(7,1),(31,1)],5,[(2,1),(17,1),(919,1)],23,[(2,4),(3,2),(7,1)]),
  (126,[(2,1),(3,2),(5,1),(7,1),(19,1),(47,1)],2,[(2,2),(13,1),(31,1)],7,[(2,1),(3,2),(5,1),(7,1),(19,1)]),
  (3,[(2,1),(3,1),(7,1),(11,1),(29,1)],2,[(2,2),(17,1),(197,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (374,[(2,1),(3,1),(11,1),(17,1),(1489,1)],3,[(2,9),(13,1)],2,[(2,1),(3,1),(11,1),(17,1),(1489,1)]),
  (216,[(2,5),(3,3),(1117,1)],5,[(2,1),(19,1),(109,1)],13,[(2,5),(3,3),(1117,1)]),
  (540,[(2,2),(3,3),(5,1),(41,1),(109,1)],2,[(2,1),(659,1),(1831,1)],6,[(2,2),(3,3),(5,1),(41,1)]),
  (11,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (1632,[(2,5),(3,1),(17,2),(263,1)],7,[(2,1),(5,1),(43,1),(71,1)],5,[(2,5),(3,1),(17,2)]),
  (210,[(2,4),(3,1),(5,1),(7,1),(13,1),(43,1)],11,[(2,1),(499,1)],11,[(2,4),(3,1),(5,1),(7,1)]),
  (34,[(2,1),(3,2),(7,1),(17,1),(71,1)],3,[(2,4),(5,1),(1901,1)],3,[(2,1),(3,2),(7,1),(17,1)]),
  (558,[(2,2),(3,2),(31,1),(2237,1)],6,[(2,1),(5,1),(41,1),(6089,1)],5,[(2,2),(3,2),(31,1),(2237,1)]),
  (120,[(2,3),(3,1),(5,3),(179,1)],7,[(2,1),(7,1),(11,2)],14,[(2,3),(3,1),(5,3)]),
  (20,[(2,4),(3,1),(5,1),(373,1)],11,[(2,1),(11,1),(13,1),(313,1)],14,[(2,4),(3,1),(5,1),(373,1)]),
  (6,[(2,1),(3,1),(11,2),(37,1)],2,[(2,2),(5,1),(17,1)],5,[(2,1),(3,1),(11,2)]),
  (495,[(2,1),(3,2),(5,1),(11,1),(2239,1)],3,[(2,5),(113,1)],2,[(2,1),(3,2),(5,1),(11,1),(2239,1)]),
  (472,[(2,3),(3,1),(59,1),(1493,1)],5,[(2,1),(13,1),(17,1),(4783,1)],7,[(2,3),(3,1),(59,1),(1493,1)]),
  (6,[(2,8),(3,1),(5,1),(7,1)],13,[(2,1),(89,1)],11,[(2,8)]),
  (2418,[(2,1),(3,1),(13,1),(31,1),(4481,1)],3,[(2,4),(137,1),(4943,1)],7,[(2,1),(3,1),(13,1),(31,1),(4481,1)]),
  (1,[(2,1),(3,3),(83,1)],3,[(2,7)],2,[(2,1),(3,3),(83,1)]),
  (2040,[(2,3),(3,1),(5,1),(17,1),(4483,1)],7,[(2,1),(7,1),(13,1),(109,1)],7,[(2,3),(3,1),(5,1),(17,1),(4483,1)]),
  (57,[(2,2),(3,1),(19,2),(59,1)],2,[(2,1),(47,1),(2719,1)],2,[(2,2),(3,1),(19,2)]),
  (2,[(2,1),(3,1),(5,1),(13,1),(23,1)],3,[(2,3),(19,1)],2,[(2,1),(3,1),(5,1),(13,1)]),
  (945,[(2,1),(3,3),(5,1),(7,1),(2243,1)],2,[(2,2),(11,1),(23,1),(59,1)],6,[(2,1),(3,3),(5,1),(7,1),(2243,1)]),
  (96,[(2,5),(3,1),(7,1),(641,1)],17,[(2,1),(5,3),(1723,1)],15,[(2,5),(3,1),(7,1)]),
  (16,[(2,7),(3,1),(11,1),(17,1)],5,[(2,1),(7,1),(23,1)],7,[(2,7),(3,1)]),
  (90,[(2,1),(3,2),(5,1),(67,2)],3,[(2,3),(11,1),(4591,1)],2,[(2,1),(3,2),(5,1),(67,2)]),
  (120,[(2,4),(3,1),(5,2),(449,1)],7,[(2,1),(13,1),(17,1),(23,1)],22,[(2,4),(3,1),(5,2)]),
  (90,[(2,1),(3,4),(5,1),(499,1)],2,[(2,2),(37,1),(2731,1)],3,[(2,1),(3,4),(5,1)]),
  (594,[(2,3),(3,3),(11,1),(1123,1)],5,[(2,1),(7,2),(19,1)],14,[(2,3),(3,3),(11,1)]),
  (1440,[(2,5),(3,2),(5,1),(4493,1)],7,[(2,1),(7,1),(13,1),(19,1)],14,[(2,5),(3,2),(5,1),(4493,1)]),
  (15,[(2,1),(3,2),(5,1),(7,1),(107,1)],3,[(2,4),(11,1),(383,1)],2,[(2,1),(3,2),(5,1),(7,1)]),
  (18,[(2,1),(3,2),(5,1),(29,1),(31,1)],2,[(2,2),(113,1)],3,[(2,1),(3,2),(5,1),(29,1)]),
  (42,[(2,5),(3,1),(7,1),(281,1)],11,[(2,1),(5,1),(23,1),(821,1)],5,[(2,5),(3,1),(7,1)]),
  (290,[(2,1),(3,1),(5,1),(29,1),(1499,1)],3,[(2,6),(7,1),(41,1)],10,[(2,1),(3,1),(5,1),(29,1),(1499,1)]),
  (204,[(2,3),(3,1),(13,1),(17,1),(173,1)],11,[(2,1),(5,1),(89,1),(1031,1)],5,[(2,3),(3,1),(13,1),(17,1)]),
  (372,[(2,2),(3,1),(11,1),(31,1),(409,1)],2,[(2,1),(479,1),(1747,1)],6,[(2,2),(3,1),(11,1),(31,1)]),
  (2,[(2,3),(3,2),(5,3)],7,[(2,1),(11,1),(409,1)],7,[(2,3),(3,2),(5,3)]),
  (42,[(2,1),(3,1),(7,2),(643,1)],6,[(2,4),(5,1),(17,1)],2,[(2,1),(3,1),(7,2),(643,1)]),
  (450,[(2,2),(3,2),(5,2),(2251,1)],2,[(2,1),(7,1),(37,1),(3911,1)],7,[(2,2),(3,2),(5,2),(2251,1)]),
  (260,[(2,2),(3,1),(5,1),(13,1),(19,1),(79,1)],2,[(2,1),(7,1),(241,1)],2,[(2,2),(3,1),(5,1),(13,1),(19,1)]),
  (27,[(2,3),(3,3),(563,1)],5,[(2,1),(41,1),(1483,1)],7,[(2,3),(3,3),(563,1)]),
  (186,[(2,1),(3,1),(5,1),(17,1),(31,1),(53,1)],3,[(2,3),(7,1),(13,1),(1151,1)],10,[(2,1),(3,1),(5,1),(17,1),(31,1)]),
  (77,[(2,1),(3,1),(7,1),(11,1),(751,1)],6,[(2,4),(5,1),(4337,1)],2,[(2,1),(3,1),(7,1),(11,1),(751,1)]),
  (1860,[(2,2),(3,1),(5,1),(31,1),(4507,1)],6,[(2,1),(7,2),(113,1)],6,[(2,2),(3,1),(5,1),(31,1),(4507,1)]),
  (24,[(2,5),(3,1),(7,2),(23,1)],13,[(2,1),(5,1),(31,1),(349,1)],13,[(2,5),(3,1),(7,2)]),
  (128,[(2,7),(3,3),(167,1)],7,[(2,1),(5,2),(7,1),(17,1)],5,[(2,7),(3,3)]),
  (6,[(2,2),(3,1),(5,1),(11,1),(41,1)],2,[(2,1),(83,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (18,[(2,1),(3,2),(13,1),(347,1)],2,[(2,2),(53,1),(383,1)],6,[(2,1),(3,2),(13,1),(347,1)])
]

private lemma c71 (n : ℕ) (l0 : 4462 ≤ n) (r0 : n < 4512) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4462 ch71 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch71] using r0)

private def ch72 : List Row := [
  (4,[(2,7),(3,1),(47,1)],5,[(2,1),(7,1),(1289,1)],13,[(2,7),(3,1)]),
  (2604,[(2,2),(3,1),(7,1),(31,1),(4513,1)],2,[(2,1),(5,2),(11,1),(23,1)],6,[(2,2),(3,1),(7,1),(31,1),(4513,1)]),
  (252,[(2,3),(3,2),(7,1),(37,1),(61,1)],5,[(2,1),(13,1),(67,1)],31,[(2,3),(3,2),(7,1),(37,1)]),
  (32,[(2,5),(3,1),(5,1),(7,1),(43,1)],11,[(2,1),(29,1),(47,1)],11,[(2,5),(3,1),(5,1)]),
  (423,[(2,2),(3,2),(47,1),(1129,1)],2,[(2,1),(173,1),(5521,1)],6,[(2,2),(3,2),(47,1)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(4517,1)],7,[(2,1),(1669,1)],7,[(2,3),(3,1),(5,1),(13,1),(4517,1)]),
  (10,[(2,2),(3,2),(5,1),(251,1)],6,[(2,1),(7,2),(461,1)],2,[(2,2),(3,2),(5,1),(251,1)]),
  (1848,[(2,3),(3,1),(7,1),(11,1),(4519,1)],13,[(2,1),(5,1),(193,1),(4327,1)],10,[(2,3),(3,1),(7,1),(11,1),(4519,1)]),
  (27,[(2,3),(3,3),(5,1),(113,1)],7,[(2,1),(7,1),(23,1),(379,1)],7,[(2,3),(3,3),(5,1)]),
  (2,[(2,1),(3,1),(11,1),(137,1)],3,[(2,4),(5,1),(113,1)],3,[(2,1),(3,1),(11,1),(137,1)]),
  (9,[(2,1),(3,2),(7,1),(17,1),(19,1)],3,[(2,3),(5087,1)],2,[(2,1),(3,2),(7,1),(17,1)]),
  (2046,[(2,1),(3,1),(11,1),(31,1),(4523,1)],3,[(2,3),(7,1),(257,1)],12,[(2,1),(3,1),(11,1),(31,1),(4523,1)]),
  (5,[(2,2),(3,1),(5,1),(13,1),(29,1)],2,[(2,1),(43,1),(263,1)],2,[(2,2),(3,1),(5,1),(13,1)]),
  (48,[(2,4),(3,1),(5,2),(181,1)],11,[(2,1),(131,1),(829,1)],7,[(2,4),(3,1),(5,2)]),
  (27,[(2,1),(3,3),(31,1),(73,1)],3,[(2,3),(5,2),(13,1)],2,[(2,1),(3,3),(31,1)]),
  (26,[(2,1),(3,2),(13,1),(503,1)],2,[(2,2),(5,2),(11,1)],3,[(2,1),(3,2),(13,1),(503,1)]),
  (576,[(2,10),(3,2),(283,1)],5,[(2,1),(521,1),(2503,1)],7,[(2,10),(3,2)]),
  (270,[(2,1),(3,3),(5,1),(7,1),(647,1)],2,[(2,2),(347,1)],28,[(2,1),(3,3),(5,1),(7,1)]),
  (14,[(2,2),(3,1),(5,1),(7,1),(151,1)],2,[(2,1),(37,1),(857,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (90,[(2,1),(3,2),(5,1),(23,1),(197,1)],2,[(2,2),(97,1),(1051,1)],3,[(2,1),(3,2),(5,1),(23,1)]),
  (381,[(2,2),(3,1),(11,1),(103,1),(127,1)],2,[(2,1),(5,1),(7,1),(17,1),(1451,1)],5,[(2,2),(3,1),(11,1),(103,1)]),
  (280,[(2,3),(3,1),(5,1),(7,1),(1511,1)],11,[(2,1),(19,1),(127,1)],11,[(2,3),(3,1),(5,1),(7,1),(1511,1)]),
  (1575,[(2,1),(3,2),(5,2),(7,1),(2267,1)],3,[(2,3),(709,1)],2,[(2,1),(3,2),(5,2),(7,1)]),
  (102,[(2,1),(3,1),(5,1),(17,1),(907,1)],3,[(2,3),(67,1),(863,1)],2,[(2,1),(3,1),(5,1),(17,1),(907,1)]),
  (87,[(2,3),(3,5),(7,1),(29,1)],17,[(2,1),(5,1),(19,1),(31,1)],5,[(2,3),(3,5)]),
  (186,[(2,1),(3,1),(13,1),(31,1),(349,1)],6,[(2,3),(5,1),(17,2)],5,[(2,1),(3,1),(13,1),(31,1)]),
  (525,[(2,1),(3,1),(5,2),(7,1),(2269,1)],3,[(2,4),(17,1),(19,1)],13,[(2,1),(3,1),(5,2),(7,1),(2269,1)]),
  (18,[(2,1),(3,3),(17,1),(89,1)],2,[(2,2),(5,2),(19,1)],3,[(2,1),(3,3),(17,1)]),
  (24,[(2,5),(3,1),(5,1),(227,1)],11,[(2,1),(157,1),(347,1)],7,[(2,5),(3,1),(5,1)]),
  (90,[(2,1),(3,2),(5,1),(19,1),(239,1)],3,[(2,4),(7,1),(41,1)],2,[(2,1),(3,2),(5,1),(19,1)]),
  (145,[(2,1),(3,1),(5,1),(29,1),(757,1)],3,[(2,2),(7,1),(43,1)],3,[(2,1),(3,1),(5,1),(29,1)]),
  (126,[(2,1),(3,2),(7,2),(11,1),(59,1)],3,[(2,10)],3,[(2,1),(3,2),(7,2)]),
  (135,[(2,6),(3,3),(5,1),(71,1)],7,[(2,1),(7,1),(43,1),(1019,1)],14,[(2,6),(3,3)]),
  (12,[(2,2),(3,3),(5,1),(101,1)],2,[(2,1),(11,1),(37,1)],2,[(2,2),(3,3),(5,1)]),
  (945,[(2,1),(3,3),(5,1),(7,1),(2273,1)],3,[(2,5),(17,1),(53,1)],3,[(2,1),(3,3),(5,1),(7,1),(2273,1)]),
  (2376,[(2,3),(3,3),(11,1),(4547,1)],13,[(2,1),(5,1),(17,1),(103,1)],5,[(2,3),(3,3),(11,1),(4547,1)]),
  (29,[(2,2),(3,1),(29,1),(379,1)],6,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(29,1),(379,1)]),
  (2280,[(2,3),(3,1),(5,1),(19,1),(4549,1)],7,[(2,1),(7,1),(839,1)],11,[(2,3),(3,1),(5,1),(19,1),(4549,1)]),
  (24,[(2,4),(3,1),(5,2),(7,1),(13,1)],19,[(2,1),(71,1),(769,1)],17,[(2,4),(3,1),(5,2)]),
  (42,[(2,1),(3,2),(7,1),(37,1),(41,1)],2,[(2,2),(5,1),(19,1),(503,1)],3,[(2,1),(3,2),(7,1),(37,1)]),
  (120,[(2,6),(3,1),(5,1),(569,1)],7,[(2,1),(7,1),(11,1),(3547,1)],14,[(2,6),(3,1),(5,1)]),
  (66,[(2,1),(3,1),(11,1),(29,1),(157,1)],3,[(2,4),(7,1),(2683,1)],3,[(2,1),(3,1),(11,1),(29,1)]),
  (18,[(2,2),(3,4),(11,1),(23,1)],2,[(2,1),(5,1),(7,1),(1171,1)],2,[(2,2),(3,4)]),
  (504,[(2,3),(3,2),(5,1),(7,1),(911,1)],17,[(2,1),(487,1),(2357,1)],19,[(2,3),(3,2),(5,1),(7,1)]),
  (18,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (30,[(2,1),(3,2),(5,1),(7,2),(31,1)],3,[(2,2),(11,1),(13,1)],7,[(2,1),(3,2),(5,1),(7,2)]),
  (39,[(2,1),(3,1),(13,1),(43,1),(53,1)],6,[(2,5),(5,1),(11,1)],2,[(2,1),(3,1),(13,1),(43,1)]),
  (390,[(2,1),(3,1),(5,1),(13,1),(47,1),(97,1)],3,[(2,3),(109,1),(2039,1)],2,[(2,1),(3,1),(5,1),(13,1),(47,1)]),
  (3,[(2,4),(3,2),(5,1),(19,1)],7,[(2,1),(7,1),(977,1)],14,[(2,4),(3,2)]),
  (1560,[(2,3),(3,1),(5,1),(13,1),(4561,1)],7,[(2,1),(19,1),(113,1)],23,[(2,3),(3,1),(5,1),(13,1),(4561,1)])
]

private lemma c72 (n : ℕ) (l0 : 4512 ≤ n) (r0 : n < 4562) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4512 ch72 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch72] using r0)

private def ch73 : List Row := [
  (516,[(2,3),(3,1),(43,1),(2281,1)],29,[(2,1),(5,1),(17,1),(61,1)],5,[(2,3),(3,1),(43,1),(2281,1)]),
  (4,[(2,2),(3,3),(13,2)],2,[(2,1),(5,3)],5,[(2,2),(3,3),(13,2)]),
  (3,[(2,2),(3,1),(7,1),(163,1)],2,[(2,1),(5,1),(37,2)],6,[(2,2),(3,1),(7,1),(163,1)]),
  (30,[(2,1),(3,1),(5,2),(11,1),(83,1)],3,[(2,2),(7,1),(67,1)],3,[(2,1),(3,1),(5,2),(11,1)]),
  (50,[(2,2),(3,1),(5,2),(761,1)],2,[(2,1),(7,1),(23,1),(709,1)],6,[(2,2),(3,1),(5,2),(761,1)]),
  (2160,[(2,4),(3,3),(5,1),(4567,1)],7,[(2,1),(37,1),(109,1)],14,[(2,4),(3,3),(5,1),(4567,1)]),
  (714,[(2,4),(3,1),(7,1),(17,1),(571,1)],13,[(2,1),(5,2),(37,1)],15,[(2,4),(3,1),(7,1),(17,1)]),
  (240,[(2,4),(3,2),(5,1),(1523,1)],7,[(2,1),(349,1),(1571,1)],13,[(2,4),(3,2),(5,1),(1523,1)]),
  (51,[(2,1),(3,1),(5,1),(17,1),(457,1)],2,[(2,2),(11,1),(5297,1)],6,[(2,1),(3,1),(5,1),(17,1)]),
  (312,[(2,3),(3,1),(7,1),(13,1),(653,1)],22,[(2,1),(5,2),(11,1),(2593,1)],5,[(2,3),(3,1),(7,1),(13,1)]),
  (4,[(2,4),(3,2),(127,1)],5,[(2,1),(41,1),(223,1)],13,[(2,4),(3,2)]),
  (294,[(2,1),(3,1),(7,2),(17,1),(269,1)],2,[(2,2),(5,1),(13,1),(5171,1)],10,[(2,1),(3,1),(7,2),(17,1)]),
  (648,[(2,4),(3,4),(2287,1)],7,[(2,1),(5,2),(11,1),(17,1)],5,[(2,4),(3,4),(2287,1)]),
  (18,[(2,1),(3,3),(5,2),(61,1)],3,[(2,2),(7,1),(17,1)],3,[(2,1),(3,3),(5,2)]),
  (27,[(2,5),(3,3),(11,1),(13,1)],7,[(2,1),(5,2),(7,1),(353,1)],5,[(2,5),(3,3)]),
  (24,[(2,3),(3,1),(23,1),(199,1)],5,[(2,1),(11,1),(4993,1)],7,[(2,3),(3,1),(23,1)]),
  (4,[(2,3),(3,1),(7,1),(109,1)],13,[(2,1),(5,1),(1831,1)],10,[(2,3),(3,1),(7,1)]),
  (1740,[(2,2),(3,1),(5,1),(19,1),(29,1),(241,1)],2,[(2,1),(17,1),(89,1)],6,[(2,2),(3,1),(5,1),(19,1),(29,1)]),
  (6,[(2,3),(3,1),(5,1),(229,1)],7,[(2,1),(11,1),(1249,1)],7,[(2,3),(3,1),(5,1),(229,1)]),
  (38,[(2,1),(3,2),(19,1),(509,1)],2,[(2,2),(7,1),(6217,1)],6,[(2,1),(3,2),(19,1),(509,1)]),
  (21,[(2,1),(3,1),(7,1),(29,1),(79,1)],2,[(2,2),(5,1),(17,1)],5,[(2,1),(3,1),(7,1),(29,1)]),
  (1776,[(2,4),(3,1),(37,1),(4583,1)],5,[(2,1),(11,1),(89,1),(4157,1)],7,[(2,4),(3,1),(37,1),(4583,1)]),
  (25,[(2,3),(3,1),(5,2),(191,1)],7,[(2,1),(11,1),(5209,1)],19,[(2,3),(3,1),(5,2)]),
  (18,[(2,1),(3,2),(5,1),(7,1),(131,1)],3,[(2,5),(2579,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (627,[(2,1),(3,1),(11,1),(19,1),(2293,1)],2,[(2,2),(5,1),(109,1)],5,[(2,1),(3,1),(11,1),(19,1),(2293,1)]),
  (106,[(2,1),(3,1),(11,1),(53,1),(139,1)],3,[(2,2),(5,1),(7,1),(23,1)],11,[(2,1),(3,1),(11,1),(53,1)]),
  (15,[(2,2),(3,1),(5,1),(31,1),(37,1)],2,[(2,1),(19,1),(1811,1)],14,[(2,2),(3,1),(5,1),(31,1)]),
  (108,[(2,2),(3,3),(13,1),(353,1)],2,[(2,1),(5,1),(29,1),(1709,1)],2,[(2,2),(3,3),(13,1)]),
  (6,[(2,2),(3,4),(5,1),(17,1)],2,[(2,1),(7,2),(281,1)],7,[(2,2),(3,4)]),
  (1440,[(2,5),(3,2),(5,1),(4591,1)],7,[(2,1),(7,1),(571,1)],7,[(2,5),(3,2),(5,1),(4591,1)]),
  (36,[(2,6),(3,2),(7,1),(41,1)],19,[(2,1),(5,1),(61,1)],5,[(2,6),(3,2)]),
  (234,[(2,1),(3,3),(13,1),(1531,1)],3,[(2,3),(5,1),(97,1)],12,[(2,1),(3,3),(13,1),(1531,1)]),
  (705,[(2,1),(3,1),(5,1),(47,1),(2297,1)],3,[(2,4),(13,1),(23,1)],2,[(2,1),(3,1),(5,1),(47,1),(2297,1)]),
  (192,[(2,6),(3,1),(5,1),(919,1)],13,[(2,1),(7,1),(29,1),(41,1)],11,[(2,6),(3,1),(5,1)]),
  (18,[(2,3),(3,3),(383,1)],5,[(2,1),(7,1),(19,1),(311,1)],7,[(2,3),(3,3),(383,1)]),
  (1764,[(2,2),(3,2),(7,2),(4597,1)],2,[(2,1),(53,1),(113,1)],18,[(2,2),(3,2),(7,2),(4597,1)]),
  (45,[(2,1),(3,2),(5,1),(11,2),(19,1)],2,[(2,2),(13,1),(23,1)],3,[(2,1),(3,2),(5,1),(11,2)]),
  (8,[(2,3),(3,2),(7,1),(73,1)],17,[(2,1),(5,1),(13,1),(283,1)],15,[(2,3),(3,2),(7,1)]),
  (117,[(2,3),(3,2),(5,2),(13,1),(23,1)],14,[(2,1),(59,1),(4561,1)],7,[(2,3),(3,2),(5,2)]),
  (78,[(2,1),(3,1),(13,1),(43,1),(107,1)],2,[(2,2),(7,2),(1831,1)],15,[(2,1),(3,1),(13,1),(43,1)]),
  (94,[(2,2),(3,1),(13,1),(47,1),(59,1)],2,[(2,1),(7,1),(11,1),(53,2)],2,[(2,2),(3,1),(13,1),(47,1)]),
  (3450,[(2,1),(3,1),(5,2),(23,1),(4603,1)],2,[(2,2),(11,1),(233,1)],11,[(2,1),(3,1),(5,2),(23,1),(4603,1)]),
  (138,[(2,3),(3,1),(23,1),(1151,1)],17,[(2,1),(5,2),(97,1)],7,[(2,3),(3,1),(23,1),(1151,1)]),
  (10,[(2,1),(3,1),(5,2),(307,1)],3,[(2,5),(1439,1)],3,[(2,1),(3,1),(5,2),(307,1)]),
  (30,[(2,2),(3,1),(5,1),(7,2),(47,1)],2,[(2,1),(59,1),(1171,1)],2,[(2,2),(3,1),(5,1),(7,2)]),
  (24,[(2,3),(3,1),(17,1),(271,1)],5,[(2,1),(59,1),(937,1)],29,[(2,3),(3,1),(17,1)]),
  (29,[(2,9),(3,2),(29,1)],7,[(2,1),(5,1),(7,1),(23,1)],5,[(2,9)]),
  (108,[(2,2),(3,3),(11,1),(419,1)],2,[(2,1),(5,1),(7,1),(13,1)],2,[(2,2),(3,3),(11,1)]),
  (228,[(2,3),(3,1),(5,1),(19,1),(461,1)],7,[(2,1),(7,1),(193,1)],7,[(2,3),(3,1),(5,1),(19,1)]),
  (12,[(2,2),(3,2),(29,1),(53,1)],2,[(2,1),(5,1),(11,1),(503,1)],6,[(2,2),(3,2),(29,1)])
]

private lemma c73 (n : ℕ) (l0 : 4562 ≤ n) (r0 : n < 4612) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4562 ch73 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch73] using r0)

private def ch74 : List Row := [
  (135,[(2,2),(3,3),(5,1),(1153,1)],2,[(2,1),(193,1),(1613,1)],10,[(2,2),(3,3),(5,1),(1153,1)]),
  (66,[(2,1),(3,1),(7,1),(11,1),(659,1)],3,[(2,3),(19,1),(2003,1)],3,[(2,1),(3,1),(7,1),(11,1),(659,1)]),
  (58,[(2,2),(3,1),(29,1),(769,1)],2,[(2,1),(5,1),(7,1),(3823,1)],2,[(2,2),(3,1),(29,1),(769,1)]),
  (6,[(2,1),(3,1),(5,1),(13,1),(71,1)],3,[(2,3),(3461,1)],3,[(2,1),(3,1),(5,1),(13,1)]),
  (45,[(2,3),(3,2),(5,1),(577,1)],7,[(2,1),(7,1),(37,1)],7,[(2,3),(3,2),(5,1),(577,1)]),
  (104,[(2,3),(3,5),(13,1),(19,1)],5,[(2,1),(409,1)],11,[(2,3),(3,5)]),
  (540,[(2,3),(3,3),(5,1),(2309,1)],7,[(2,1),(463,1),(2693,1)],7,[(2,3),(3,3),(5,1),(2309,1)]),
  (240,[(2,4),(3,1),(5,1),(31,1),(149,1)],7,[(2,1),(11,1),(41,1),(1229,1)],14,[(2,4),(3,1),(5,1),(31,1)]),
  (2,[(2,3),(3,1),(5,1),(7,1),(11,1)],19,[(2,1),(31,1),(149,1)],13,[(2,3),(3,1),(5,1)]),
  (2112,[(2,6),(3,1),(11,1),(4621,1)],7,[(2,1),(5,2),(47,1),(4153,1)],7,[(2,6),(3,1),(11,1),(4621,1)]),
  (741,[(2,1),(3,1),(13,1),(19,1),(2311,1)],3,[(2,2),(5,2),(29,1)],3,[(2,1),(3,1),(13,1),(19,1),(2311,1)]),
  (6,[(2,1),(3,2),(23,1),(67,1)],3,[(2,3),(3467,1)],3,[(2,1),(3,2),(23,1)]),
  (18,[(2,5),(3,2),(17,2)],7,[(2,1),(5,1),(7,1),(29,1)],7,[(2,5),(3,2),(17,2)]),
  (6,[(2,1),(3,1),(5,3),(37,1)],3,[(2,2),(7,1),(991,1)],3,[(2,1),(3,1),(5,3)]),
  (18,[(2,2),(3,4),(257,1)],2,[(2,1),(17,1),(31,1)],2,[(2,2),(3,4)]),
  (54,[(2,1),(3,3),(7,1),(661,1)],3,[(2,12)],2,[(2,1),(3,3),(7,1),(661,1)]),
  (96,[(2,7),(3,1),(13,1),(89,1)],5,[(2,1),(193,1),(1151,1)],7,[(2,7),(3,1),(13,1)]),
  (288,[(2,5),(3,3),(1543,1)],7,[(2,1),(5,2),(7,1),(13,1)],5,[(2,5),(3,3),(1543,1)]),
  (57,[(2,1),(3,1),(5,1),(19,1),(463,1)],2,[(2,2),(17,1),(3881,1)],17,[(2,1),(3,1),(5,1),(19,1)]),
  (78,[(2,1),(3,1),(11,1),(13,1),(421,1)],5,[(2,8),(17,1)],2,[(2,1),(3,1),(11,1),(13,1)]),
  (6,[(2,4),(3,2),(193,1)],7,[(2,1),(5,1),(7,1),(397,1)],5,[(2,4),(3,2),(193,1)]),
  (810,[(2,1),(3,4),(5,1),(41,1),(113,1)],3,[(2,3),(7,1),(19,1),(3527,1)],3,[(2,1),(3,4),(5,1),(41,1)]),
  (27,[(2,1),(3,3),(7,1),(331,1)],2,[(2,2),(31,1),(1009,1)],11,[(2,1),(3,3),(7,1)]),
  (4,[(2,2),(3,2),(5,1),(103,1)],6,[(2,1),(13,1),(23,1)],6,[(2,2),(3,2),(5,1)]),
  (12,[(2,4),(3,1),(19,1),(61,1)],7,[(2,1),(5,1),(5563,1)],5,[(2,4),(3,1),(19,1)]),
  (2646,[(2,1),(3,3),(7,2),(4637,1)],2,[(2,2),(5,3),(53,1)],3,[(2,1),(3,3),(7,2),(4637,1)]),
  (175,[(2,1),(3,1),(5,2),(7,1),(773,1)],3,[(2,7),(17,1)],2,[(2,1),(3,1),(5,2),(7,1)]),
  (2142,[(2,1),(3,2),(7,1),(17,1),(4639,1)],3,[(2,5),(23,2)],2,[(2,1),(3,2),(7,1),(17,1),(4639,1)]),
  (30,[(2,6),(3,1),(5,2),(29,1)],7,[(2,1),(79,1),(881,1)],21,[(2,6),(3,1),(5,2)]),
  (2,[(2,1),(3,1),(7,1),(13,1),(17,1)],3,[(2,6),(5,1)],2,[(2,1),(3,1),(7,1),(13,1)]),
  (81,[(2,1),(3,4),(11,1),(211,1)],3,[(2,6),(5,3)],14,[(2,1),(3,4),(11,1)]),
  (3234,[(2,1),(3,1),(7,2),(11,1),(4643,1)],2,[(2,2),(5,1),(587,1)],6,[(2,1),(3,1),(7,2),(11,1),(4643,1)]),
  (3,[(2,2),(3,4),(43,1)],2,[(2,1),(5,1),(7,1),(199,1)],2,[(2,2),(3,4)]),
  (228,[(2,2),(3,1),(5,1),(19,1),(929,1)],2,[(2,1),(7,1),(11,1),(13,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (48,[(2,5),(3,1),(23,1),(101,1)],5,[(2,1),(7,1),(17,1),(937,1)],7,[(2,5),(3,1),(23,1)]),
  (516,[(2,2),(3,2),(43,1),(1549,1)],6,[(2,1),(5,2),(7,1),(13,1)],7,[(2,2),(3,2),(43,1),(1549,1)]),
  (21,[(2,3),(3,1),(7,2),(83,1)],5,[(2,1),(37,1),(1319,1)],17,[(2,3),(3,1),(7,2)]),
  (1920,[(2,7),(3,1),(5,1),(4649,1)],7,[(2,1),(7,1),(31,1),(131,1)],7,[(2,7),(3,1),(5,1),(4649,1)]),
  (1,[(2,1),(3,1),(5,2),(31,1)],3,[(2,3),(7,1),(83,1)],3,[(2,1),(3,1),(5,2)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(4651,1)],2,[(2,1),(797,1),(5077,1)],2,[(2,2),(3,1),(5,1),(29,1),(4651,1)]),
  (1026,[(2,3),(3,3),(19,1),(1163,1)],17,[(2,1),(5,2),(7,1),(13,1)],5,[(2,3),(3,3),(19,1)]),
  (6,[(2,1),(3,3),(11,1),(47,1)],2,[(2,2),(7,1),(997,1)],3,[(2,1),(3,3),(11,1)]),
  (102,[(2,2),(3,1),(13,1),(17,1),(179,1)],2,[(2,1),(71,1),(3343,1)],2,[(2,2),(3,1),(13,1),(17,1)]),
  (48,[(2,4),(3,1),(5,1),(7,2),(19,1)],13,[(2,1),(47,1),(2377,1)],17,[(2,4),(3,1),(5,1),(7,2)]),
  (17,[(2,4),(3,1),(17,1),(97,1)],13,[(2,1),(5,2),(1583,1)],10,[(2,4),(3,1),(17,1)]),
  (1836,[(2,2),(3,3),(17,1),(4657,1)],2,[(2,1),(5,3),(23,1)],2,[(2,2),(3,3),(17,1),(4657,1)]),
  (204,[(2,3),(3,1),(17,2),(137,1)],7,[(2,1),(5,1),(167,1)],5,[(2,3),(3,1),(17,2)]),
  (228,[(2,2),(3,2),(19,1),(1553,1)],2,[(2,1),(5,3),(7,1)],2,[(2,2),(3,2),(19,1),(1553,1)]),
  (21,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(59,1),(79,1)],2,[(2,1),(97,1),(101,1)],2,[(2,2),(3,1),(5,1),(11,1),(59,1)])
]

private lemma c74 (n : ℕ) (l0 : 4612 ≤ n) (r0 : n < 4662) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4612 ch74 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch74] using r0)

private def ch75 : List Row := [
  (9,[(2,1),(3,4),(7,1),(37,1)],2,[(2,2),(17,1),(617,1)],6,[(2,1),(3,4),(7,1)]),
  (2436,[(2,2),(3,1),(7,1),(29,1),(4663,1)],2,[(2,1),(53,1),(101,1)],2,[(2,2),(3,1),(7,1),(29,1),(4663,1)]),
  (27,[(2,3),(3,3),(11,1),(53,1)],5,[(2,1),(79,1),(797,1)],7,[(2,3),(3,3),(11,1)]),
  (42,[(2,1),(3,2),(5,1),(7,1),(311,1)],3,[(2,3),(19,1),(1289,1)],3,[(2,1),(3,2),(5,1),(7,1)]),
  (837,[(2,1),(3,3),(31,1),(2333,1)],3,[(2,5),(5,1),(7,1),(11,1)],2,[(2,1),(3,3),(31,1),(2333,1)]),
  (210,[(2,1),(3,1),(5,1),(7,1),(13,1),(359,1)],2,[(2,2),(89,1),(2753,1)],3,[(2,1),(3,1),(5,1),(7,1),(13,1)]),
  (49,[(2,2),(3,1),(7,2),(389,1)],2,[(2,1),(5,1),(89,1)],2,[(2,2),(3,1),(7,2)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(23,1),(29,1)],2,[(2,2),(19,2)],30,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (18,[(2,2),(3,2),(5,1),(467,1)],2,[(2,1),(13,1),(53,1)],7,[(2,2),(3,2),(5,1),(467,1)]),
  (22,[(2,1),(3,3),(11,1),(173,1)],6,[(2,3),(5,1),(7,1),(367,1)],2,[(2,1),(3,3),(11,1)]),
  (90,[(2,7),(3,2),(5,1),(73,1)],11,[(2,1),(17,1),(83,1)],7,[(2,7),(3,2)]),
  (3366,[(2,1),(3,2),(11,1),(17,1),(4673,1)],2,[(2,2),(1607,1)],3,[(2,1),(3,2),(11,1),(17,1),(4673,1)]),
  (5,[(2,1),(3,1),(5,1),(19,1),(41,1)],3,[(2,3),(23,1)],2,[(2,1),(3,1),(5,1),(19,1)]),
  (12,[(2,2),(3,1),(5,2),(11,1),(17,1)],2,[(2,1),(7,1),(4007,1)],7,[(2,2),(3,1),(5,2)]),
  (372,[(2,4),(3,1),(7,1),(31,1),(167,1)],23,[(2,1),(5,1),(47,1),(3701,1)],15,[(2,4),(3,1),(7,1),(31,1)]),
  (220,[(2,2),(3,1),(5,1),(11,1),(1559,1)],2,[(2,1),(499,1),(1031,1)],6,[(2,2),(3,1),(5,1),(11,1),(1559,1)]),
  (726,[(2,2),(3,1),(11,2),(2339,1)],2,[(2,1),(17,1),(23,1),(43,1)],2,[(2,2),(3,1),(11,2),(2339,1)]),
  (1872,[(2,4),(3,2),(13,1),(4679,1)],5,[(2,1),(7,1),(647,1)],7,[(2,4),(3,2),(13,1),(4679,1)]),
  (11,[(2,3),(3,2),(5,1),(11,1),(13,1)],7,[(2,1),(7,1),(3677,1)],17,[(2,3),(3,2),(5,1)]),
  (930,[(2,1),(3,1),(5,1),(31,2),(151,1)],6,[(2,4),(7,1),(47,1)],3,[(2,1),(3,1),(5,1),(31,2)]),
  (555,[(2,1),(3,1),(5,1),(37,1),(2341,1)],2,[(2,2),(11,1),(73,1)],3,[(2,1),(3,1),(5,1),(37,1),(2341,1)]),
  (6,[(2,1),(3,2),(7,1),(223,1)],3,[(2,6),(439,1)],2,[(2,1),(3,2),(7,1),(223,1)]),
  (318,[(2,3),(3,1),(53,1),(1171,1)],7,[(2,1),(5,1),(11,2),(1231,1)],5,[(2,3),(3,1),(53,1)]),
  (180,[(2,2),(3,2),(5,2),(937,1)],2,[(2,1),(557,1)],6,[(2,2),(3,2),(5,2),(937,1)]),
  (7,[(2,1),(3,1),(7,1),(11,1),(71,1)],3,[(2,5),(5,2)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (1476,[(2,2),(3,2),(41,1),(43,1),(109,1)],7,[(2,1),(5,1),(11,1),(61,1)],6,[(2,2),(3,2),(41,1),(43,1)]),
  (69,[(2,4),(3,1),(23,1),(293,1)],13,[(2,1),(5,1),(7,1),(4621,1)],5,[(2,4),(3,1),(23,1)]),
  (98,[(2,1),(3,2),(7,2),(521,1)],3,[(2,8),(5,1)],3,[(2,1),(3,2),(7,2)]),
  (45,[(2,1),(3,2),(5,2),(7,1),(67,1)],3,[(2,3),(23,1),(31,1)],3,[(2,1),(3,2),(5,2),(7,1)]),
  (4032,[(2,6),(3,2),(7,1),(4691,1)],13,[(2,1),(5,1),(53,1),(127,1)],19,[(2,6),(3,2),(7,1),(4691,1)]),
  (15,[(2,2),(3,2),(5,1),(17,1),(23,1)],6,[(2,1),(7,1),(11,1),(457,1)],2,[(2,2),(3,2),(5,1),(17,1)]),
  (126,[(2,1),(3,2),(7,1),(13,1),(19,2)],2,[(2,2),(11,1),(89,1)],3,[(2,1),(3,2),(7,1),(13,1)]),
  (420,[(2,3),(3,1),(5,1),(7,1),(2347,1)],11,[(2,1),(19,1),(29,1),(1789,1)],11,[(2,3),(3,1),(5,1),(7,1),(2347,1)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(313,1)],3,[(2,6),(13,1)],10,[(2,1),(3,1),(5,1),(7,1),(313,1)]),
  (198,[(2,4),(3,2),(11,1),(587,1)],5,[(2,1),(101,1),(4603,1)],7,[(2,4),(3,2),(11,1)]),
  (6,[(2,1),(3,1),(7,1),(11,1),(61,1)],2,[(2,2),(5,1),(1409,1)],3,[(2,1),(3,1),(7,1),(11,1)]),
  (9,[(2,1),(3,6),(29,1)],11,[(2,3),(5,1),(7,1)],2,[(2,1),(3,6)]),
  (1608,[(2,3),(3,1),(37,1),(67,1),(127,1)],7,[(2,1),(5,1),(13,2),(17,1)],10,[(2,3),(3,1),(37,1),(67,1)]),
  (39,[(2,2),(3,1),(5,2),(13,1),(47,1)],2,[(2,1),(37,1),(2477,1)],10,[(2,2),(3,1),(5,2),(13,1)]),
  (312,[(2,3),(3,2),(13,1),(1567,1)],7,[(2,1),(5,1),(7,1),(23,1)],7,[(2,3),(3,2),(13,1),(1567,1)]),
  (756,[(2,3),(3,3),(7,1),(2351,1)],17,[(2,1),(5,1),(19,1),(53,1)],10,[(2,3),(3,3),(7,1),(2351,1)]),
  (2646,[(2,1),(3,3),(7,2),(4703,1)],3,[(2,3),(17,1),(37,1)],3,[(2,1),(3,3),(7,2),(4703,1)]),
  (13,[(2,5),(3,1),(7,2),(13,1)],31,[(2,1),(5,2),(1223,1)],10,[(2,5),(3,1),(7,2)]),
  (354,[(2,1),(3,1),(5,1),(59,1),(941,1)],3,[(2,5),(23,1),(31,1)],3,[(2,1),(3,1),(5,1),(59,1)]),
  (63,[(2,1),(3,2),(7,1),(13,1),(181,1)],2,[(2,2),(19,1),(47,1)],3,[(2,1),(3,2),(7,1),(13,1)]),
  (136,[(2,3),(3,2),(17,1),(523,1)],7,[(2,1),(5,2),(7,1),(31,1)],5,[(2,3),(3,2),(17,1)]),
  (15,[(2,2),(3,1),(5,1),(11,1),(107,1)],2,[(2,1),(17,1),(31,1)],6,[(2,2),(3,1),(5,1),(11,1)]),
  (378,[(2,1),(3,3),(7,1),(17,1),(277,1)],3,[(2,5),(5,4)],2,[(2,1),(3,3),(7,1),(17,1)]),
  (2,[(2,2),(3,1),(5,1),(157,1)],2,[(2,1),(17,1),(277,1)],2,[(2,2),(3,1),(5,1),(157,1)]),
  (192,[(2,6),(3,1),(7,1),(673,1)],11,[(2,1),(5,1),(29,1),(3119,1)],10,[(2,6),(3,1),(7,1)])
]

private lemma c75 (n : ℕ) (l0 : 4662 ≤ n) (r0 : n < 4712) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4662 ch75 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch75] using r0)

private def ch76 : List Row := [
  (9,[(2,3),(3,2),(19,1),(31,1)],5,[(2,1),(7,1),(13,1),(233,1)],14,[(2,3),(3,2),(19,1)]),
  (204,[(2,2),(3,2),(17,1),(1571,1)],2,[(2,1),(5,2),(7,1),(41,1)],2,[(2,2),(3,2),(17,1),(1571,1)]),
  (360,[(2,4),(3,2),(5,1),(2357,1)],7,[(2,1),(7,1),(43,1),(2819,1)],21,[(2,4),(3,2),(5,1),(2357,1)]),
  (18,[(2,1),(3,2),(5,1),(23,1),(41,1)],3,[(2,2),(7,2),(433,1)],3,[(2,1),(3,2),(5,1),(23,1)]),
  (2,[(2,3),(3,2),(131,1)],7,[(2,1),(5,1),(23,1)],5,[(2,3),(3,2),(131,1)]),
  (30,[(2,1),(3,1),(5,1),(53,1),(89,1)],2,[(2,2),(17,1),(2081,1)],3,[(2,1),(3,1),(5,1),(53,1)]),
  (69,[(2,1),(3,1),(7,1),(23,1),(337,1)],2,[(2,2),(5,1),(41,1)],6,[(2,1),(3,1),(7,1),(23,1)]),
  (2,[(2,1),(3,1),(11,2),(13,1)],2,[(2,2),(7,1),(337,1)],22,[(2,1),(3,1),(11,2)]),
  (57,[(2,4),(3,1),(5,1),(19,1),(59,1)],7,[(2,1),(7,1),(11,1),(1747,1)],13,[(2,4),(3,1),(5,1),(19,1)]),
  (2310,[(2,1),(3,1),(5,1),(7,1),(11,1),(4721,1)],2,[(2,2),(29,1),(41,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1),(4721,1)]),
  (99,[(2,1),(3,3),(11,1),(787,1)],2,[(2,2),(19,1),(6151,1)],6,[(2,1),(3,3),(11,1),(787,1)]),
  (2904,[(2,3),(3,1),(11,2),(4723,1)],7,[(2,1),(5,1),(7,2),(23,1)],5,[(2,3),(3,1),(11,2),(4723,1)]),
  (117,[(2,2),(3,2),(13,1),(1181,1)],2,[(2,1),(7,1),(11,1),(37,1)],6,[(2,2),(3,2),(13,1),(1181,1)]),
  (6,[(2,1),(3,4),(5,2),(7,1)],2,[(2,2),(19,1),(373,1)],6,[(2,1),(3,4),(5,2)]),
  (12,[(2,3),(3,1),(17,1),(139,1)],7,[(2,1),(5,1),(53,1)],5,[(2,3),(3,1),(17,1)]),
  (156,[(2,2),(3,1),(13,1),(29,1),(163,1)],6,[(2,1),(5,1),(37,1),(1993,1)],2,[(2,2),(3,1),(13,1),(29,1)]),
  (4,[(2,5),(3,1),(197,1)],14,[(2,1),(5,1),(31,1)],7,[(2,5),(3,1),(197,1)]),
  (2208,[(2,5),(3,1),(23,1),(4729,1)],7,[(2,1),(5,1),(271,1),(3853,1)],5,[(2,5),(3,1),(23,1),(4729,1)]),
  (9,[(2,1),(3,2),(5,1),(11,1),(43,1)],3,[(2,3),(17,1),(313,1)],2,[(2,1),(3,2),(5,1),(11,1)]),
  (60,[(2,2),(3,2),(5,1),(19,1),(83,1)],2,[(2,1),(71,1),(1999,1)],6,[(2,2),(3,2),(5,1),(19,1)]),
  (15,[(2,2),(3,1),(5,1),(7,1),(13,2)],2,[(2,1),(23,1),(1543,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (2604,[(2,2),(3,1),(7,1),(31,1),(4733,1)],2,[(2,1),(5,1),(11,1),(19,1),(5897,1)],5,[(2,2),(3,1),(7,1),(31,1),(4733,1)]),
  (22,[(2,2),(3,2),(11,1),(263,1)],2,[(2,1),(7,1),(43,1)],6,[(2,2),(3,2),(11,1)]),
  (414,[(2,1),(3,2),(5,1),(23,1),(947,1)],3,[(2,5),(11,1),(5569,1)],2,[(2,1),(3,2),(5,1),(23,1)]),
  (168,[(2,10),(3,1),(7,1),(37,1)],5,[(2,1),(31,1),(41,1)],11,[(2,10)]),
  (504,[(2,3),(3,3),(7,1),(1579,1)],5,[(2,1),(17,1),(23,1),(43,1)],17,[(2,3),(3,3),(7,1),(1579,1)]),
  (9,[(2,1),(3,2),(23,1),(103,1)],3,[(2,4),(5,1),(13,1)],2,[(2,1),(3,2),(23,1)]),
  (42,[(2,1),(3,1),(7,2),(677,1)],2,[(2,2),(17,1),(2927,1)],6,[(2,1),(3,1),(7,2),(677,1)]),
  (7,[(2,2),(3,1),(5,1),(7,1),(79,1)],2,[(2,1),(53,1),(313,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (252,[(2,2),(3,2),(7,1),(11,1),(431,1)],2,[(2,1),(5,1),(37,1),(3229,1)],6,[(2,2),(3,2),(7,1),(11,1)]),
  (456,[(2,4),(3,1),(19,1),(2371,1)],7,[(2,1),(5,2),(59,1)],10,[(2,4),(3,1),(19,1),(2371,1)]),
  (64,[(2,6),(3,2),(17,1),(31,1)],19,[(2,1),(5,2),(13,1)],5,[(2,6),(3,2)]),
  (195,[(2,3),(3,1),(5,1),(13,1),(593,1)],7,[(2,1),(7,1),(11,1),(6007,1)],7,[(2,3),(3,1),(5,1),(13,1)]),
  (150,[(2,1),(3,1),(5,3),(13,1),(73,1)],2,[(2,2),(61,1),(2917,1)],3,[(2,1),(3,1),(5,3),(13,1)]),
  (17,[(2,1),(3,1),(7,1),(17,1),(113,1)],3,[(2,3),(5,1),(2017,1)],3,[(2,1),(3,1),(7,1),(17,1)]),
  (600,[(2,3),(3,1),(5,2),(47,1),(101,1)],7,[(2,1),(659,1),(2161,1)],7,[(2,3),(3,1),(5,2),(47,1)]),
  (174,[(2,3),(3,1),(29,1),(1187,1)],7,[(2,1),(5,2),(13,1),(31,1)],7,[(2,3),(3,1),(29,1),(1187,1)]),
  (220,[(2,2),(3,1),(5,1),(11,1),(1583,1)],2,[(2,1),(7,3),(1523,1)],10,[(2,2),(3,1),(5,1),(11,1),(1583,1)]),
  (3,[(2,1),(3,1),(5,3),(19,1)],3,[(2,3),(13,1),(137,1)],3,[(2,1),(3,1),(5,3)]),
  (3240,[(2,3),(3,4),(5,1),(4751,1)],7,[(2,1),(7,1),(853,1)],7,[(2,3),(3,4),(5,1),(4751,1)]),
  (26,[(2,5),(3,3),(11,1),(13,1)],7,[(2,1),(5,2),(7,1),(353,1)],5,[(2,5),(3,3)]),
  (30,[(2,1),(3,1),(5,1),(7,2),(97,1)],2,[(2,2),(43,1),(829,1)],3,[(2,1),(3,1),(5,1),(7,2)]),
  (702,[(2,2),(3,3),(13,1),(2377,1)],2,[(2,1),(7,1),(127,1),(1877,1)],7,[(2,2),(3,3),(13,1),(2377,1)]),
  (14,[(2,1),(3,1),(5,1),(7,1),(317,1)],3,[(2,3),(53,1)],7,[(2,1),(3,1),(5,1),(7,1),(317,1)]),
  (15,[(2,2),(3,1),(5,1),(29,1),(41,1)],2,[(2,1),(53,1),(673,1)],6,[(2,2),(3,1),(5,1),(29,1)]),
  (36,[(2,2),(3,2),(67,1),(71,1)],2,[(2,1),(5,4)],2,[(2,2),(3,2),(67,1)]),
  (6,[(2,2),(3,2),(13,1),(61,1)],2,[(2,1),(7,1),(2039,1)],2,[(2,2),(3,2),(13,1)]),
  (4350,[(2,1),(3,1),(5,2),(29,1),(4759,1)],3,[(2,4),(11,2),(17,2)],3,[(2,1),(3,1),(5,2),(29,1),(4759,1)]),
  (27,[(2,3),(3,3),(5,1),(7,1),(17,1)],23,[(2,1),(13,1),(4943,1)],22,[(2,3),(3,3),(5,1)]),
  (70,[(2,1),(3,2),(5,1),(7,1),(23,2)],2,[(2,2),(13,2)],7,[(2,1),(3,2),(5,1),(7,1)])
]

private lemma c76 (n : ℕ) (l0 : 4712 ≤ n) (r0 : n < 4762) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4712 ch76 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch76] using r0)

private def ch77 : List Row := [
  (594,[(2,2),(3,3),(11,1),(2381,1)],2,[(2,1),(31,1),(43,1)],2,[(2,2),(3,3),(11,1),(2381,1)]),
  (66,[(2,1),(3,1),(11,2),(433,1)],2,[(2,2),(7,1),(103,1)],3,[(2,1),(3,1),(11,2)]),
  (25,[(2,2),(3,1),(5,2),(397,1)],2,[(2,1),(7,1),(47,1)],10,[(2,2),(3,1),(5,2),(397,1)]),
  (168,[(2,3),(3,1),(5,1),(7,1),(953,1)],11,[(2,1),(73,1),(5483,1)],11,[(2,3),(3,1),(5,1),(7,1),(953,1)]),
  (828,[(2,3),(3,2),(23,1),(2383,1)],5,[(2,1),(859,1),(2297,1)],7,[(2,3),(3,2),(23,1),(2383,1)]),
  (176,[(2,4),(3,1),(7,1),(11,1),(227,1)],17,[(2,1),(5,1),(53,1),(1583,1)],5,[(2,4),(3,1),(7,1),(11,1)]),
  (114,[(2,6),(3,1),(19,1),(149,1)],14,[(2,1),(5,2),(7,1),(1553,1)],5,[(2,6),(3,1),(19,1)]),
  (48,[(2,4),(3,1),(19,1),(251,1)],11,[(2,1),(5,1),(11,1),(2081,1)],5,[(2,4),(3,1),(19,1)]),
  (6,[(2,2),(3,3),(5,1),(53,1)],2,[(2,1),(41,1),(349,1)],13,[(2,2),(3,3),(5,1)]),
  (42,[(2,1),(3,1),(7,1),(13,1),(367,1)],2,[(2,2),(5,1),(43,1)],5,[(2,1),(3,1),(7,1),(13,1)]),
  (174,[(2,3),(3,1),(29,1),(1193,1)],5,[(2,1),(7,1),(127,1)],7,[(2,3),(3,1),(29,1),(1193,1)]),
  (270,[(2,1),(3,4),(5,1),(37,1),(43,1)],2,[(2,2),(107,1),(3011,1)],6,[(2,1),(3,4),(5,1),(37,1)]),
  (3,[(2,1),(3,1),(7,1),(11,1),(31,1)],3,[(2,4),(5,1),(179,1)],2,[(2,1),(3,1),(7,1),(11,1)]),
  (24,[(2,3),(3,1),(5,2),(191,1)],7,[(2,1),(11,1),(5209,1)],19,[(2,3),(3,1),(5,2)]),
  (23,[(2,3),(3,1),(23,1),(199,1)],5,[(2,1),(11,1),(4993,1)],7,[(2,3),(3,1),(23,1)]),
  (90,[(2,1),(3,2),(5,1),(17,1),(281,1)],3,[(2,3),(61,1),(881,1)],2,[(2,1),(3,2),(5,1),(17,1)]),
  (780,[(2,3),(3,1),(5,1),(13,1),(2389,1)],7,[(2,1),(839,1),(2221,1)],11,[(2,3),(3,1),(5,1),(13,1),(2389,1)]),
  (12,[(2,2),(3,5),(59,1)],2,[(2,1),(53,1),(541,1)],2,[(2,2),(3,5)]),
  (177,[(2,2),(3,1),(5,1),(59,1),(239,1)],2,[(2,1),(109,1),(3881,1)],2,[(2,2),(3,1),(5,1),(59,1)]),
  (390,[(2,1),(3,1),(5,1),(7,1),(13,1),(683,1)],2,[(2,2),(11,1),(31,1),(1367,1)],3,[(2,1),(3,1),(5,1),(7,1),(13,1)]),
  (65,[(2,1),(3,1),(5,1),(13,1),(797,1)],2,[(2,2),(7,1),(17,1),(653,1)],3,[(2,1),(3,1),(5,1),(13,1),(797,1)]),
  (1764,[(2,2),(3,2),(7,2),(4783,1)],10,[(2,1),(5,1),(173,1),(4877,1)],2,[(2,2),(3,2),(7,2),(4783,1)]),
  (18,[(2,5),(3,2),(13,1),(23,1)],11,[(2,1),(5,1),(79,1)],5,[(2,5),(3,2),(13,1)]),
  (4,[(2,2),(3,1),(5,1),(11,1),(29,1)],2,[(2,1),(7,1),(1367,1)],2,[(2,2),(3,1),(5,1),(11,1)]),
  (588,[(2,3),(3,1),(7,2),(2393,1)],5,[(2,1),(19,1),(103,1)],11,[(2,3),(3,1),(7,2),(2393,1)]),
  (2550,[(2,1),(3,1),(5,2),(17,1),(4787,1)],3,[(2,8),(41,1)],2,[(2,1),(3,1),(5,2),(17,1),(4787,1)]),
  (1,[(2,2),(3,2),(7,1),(19,1)],2,[(2,1),(2393,1)],2,[(2,2),(3,2),(7,1)]),
  (2688,[(2,7),(3,1),(7,1),(4789,1)],11,[(2,1),(5,1),(47,1),(61,1)],5,[(2,7),(3,1),(7,1),(4789,1)]),
  (36,[(2,3),(3,2),(5,1),(479,1)],7,[(2,1),(7,1),(109,1)],17,[(2,3),(3,2),(5,1),(479,1)]),
  (230,[(2,1),(3,1),(5,1),(23,1),(1597,1)],3,[(2,3),(181,1)],2,[(2,1),(3,1),(5,1),(23,1),(1597,1)]),
  (126,[(2,4),(3,2),(7,1),(599,1)],11,[(2,1),(5,1),(11,2)],5,[(2,4),(3,2),(7,1)]),
  (1944,[(2,3),(3,5),(4793,1)],17,[(2,1),(5,1),(397,1)],5,[(2,3),(3,5),(4793,1)]),
  (12,[(2,3),(3,2),(17,1),(47,1)],5,[(2,1),(7,2),(587,1)],7,[(2,3),(3,2),(17,1)]),
  (66,[(2,1),(3,1),(5,1),(7,1),(11,1),(137,1)],2,[(2,2),(61,1),(1297,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (30,[(2,3),(3,1),(5,1),(11,1),(109,1)],7,[(2,1),(7,1),(43,1)],7,[(2,3),(3,1),(5,1),(11,1)]),
  (50,[(2,1),(3,2),(5,2),(13,1),(41,1)],3,[(2,3),(7,1),(4283,1)],3,[(2,1),(3,2),(5,2),(13,1)]),
  (840,[(2,4),(3,1),(5,1),(7,1),(2399,1)],13,[(2,1),(19,1),(67,1)],17,[(2,4),(3,1),(5,1),(7,1),(2399,1)]),
  (1512,[(2,3),(3,3),(7,1),(4799,1)],5,[(2,1),(23,1),(233,1)],19,[(2,3),(3,3),(7,1),(4799,1)]),
  (1,[(2,6),(3,1),(5,2)],7,[(2,1),(2399,1)],7,[(2,6),(3,1)]),
  (2412,[(2,2),(3,2),(67,1),(4801,1)],2,[(2,1),(5,1),(13,1),(281,1)],5,[(2,2),(3,2),(67,1),(4801,1)]),
  (69,[(2,1),(3,1),(7,4),(23,1)],3,[(2,3),(83,1)],2,[(2,1),(3,1),(7,4)]),
  (434,[(2,1),(3,1),(7,1),(31,1),(1601,1)],2,[(2,2),(5,3),(11,1)],6,[(2,1),(3,1),(7,1),(31,1),(1601,1)]),
  (225,[(2,2),(3,2),(5,2),(1201,1)],2,[(2,1),(7,1),(13,1),(5939,1)],2,[(2,2),(3,2),(5,2),(1201,1)]),
  (144,[(2,4),(3,2),(5,1),(31,2)],7,[(2,1),(347,1),(997,1)],21,[(2,4),(3,2),(5,1),(31,2)]),
  (8,[(2,4),(3,3),(89,1)],5,[(2,1),(47,1),(409,1)],13,[(2,4),(3,3)]),
  (156,[(2,2),(3,1),(11,1),(13,1),(19,1),(23,1)],6,[(2,1),(5,1),(31,1),(41,1)],5,[(2,2),(3,1),(11,1),(13,1)]),
  (135,[(2,3),(3,3),(5,1),(601,1)],7,[(2,1),(19,2),(29,1)],14,[(2,3),(3,3),(5,1)]),
  (20,[(2,2),(3,1),(5,1),(7,1),(229,1)],2,[(2,1),(19,1),(2531,1)],6,[(2,2),(3,1),(5,1),(7,1)]),
  (198,[(2,2),(3,2),(5,1),(11,1),(13,1),(37,1)],2,[(2,1),(7,1),(59,1),(1153,1)],6,[(2,2),(3,2),(5,1),(11,1)]),
  (72,[(2,3),(3,2),(17,1),(283,1)],13,[(2,1),(5,1),(11,1),(47,1)],5,[(2,3),(3,2),(17,1)])
]

private lemma c77 (n : ℕ) (l0 : 4762 ≤ n) (r0 : n < 4812) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4762 ch77 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch77] using r0)

private def ch78 : List Row := [
  (49,[(2,2),(3,1),(7,2),(401,1)],2,[(2,1),(31,1),(3803,1)],2,[(2,2),(3,1),(7,2)]),
  (2160,[(2,4),(3,3),(5,1),(4813,1)],11,[(2,1),(7,1),(11,2),(17,1)],7,[(2,4),(3,3),(5,1),(4813,1)]),
  (90,[(2,2),(3,2),(5,1),(29,1),(83,1)],2,[(2,1),(7,2),(4421,1)],10,[(2,2),(3,2),(5,1),(29,1)]),
  (2,[(2,1),(3,2),(5,1),(107,1)],2,[(2,2),(29,1)],3,[(2,1),(3,2),(5,1),(107,1)]),
  (3,[(2,4),(3,1),(7,1),(43,1)],5,[(2,1),(31,1),(233,1)],22,[(2,4),(3,1),(7,1)]),
  (3234,[(2,1),(3,1),(7,2),(11,1),(4817,1)],5,[(2,6),(19,1),(23,1)],29,[(2,1),(3,1),(7,2),(11,1),(4817,1)]),
  (15,[(2,1),(3,2),(5,1),(11,1),(73,1)],3,[(2,2),(7,1),(29,1)],3,[(2,1),(3,2),(5,1),(11,1)]),
  (132,[(2,2),(3,1),(11,1),(61,1),(79,1)],2,[(2,1),(17,1),(53,1)],2,[(2,2),(3,1),(11,1),(61,1)]),
  (81,[(2,2),(3,4),(5,1),(241,1)],2,[(2,1),(7,1),(79,1)],2,[(2,2),(3,4),(5,1)]),
  (740,[(2,2),(3,1),(5,1),(37,1),(1607,1)],2,[(2,1),(13,1),(43,1),(3191,1)],2,[(2,2),(3,1),(5,1),(37,1)]),
  (726,[(2,2),(3,1),(11,2),(2411,1)],2,[(2,1),(5,1),(7,1),(13,1),(3847,1)],2,[(2,2),(3,1),(11,2),(2411,1)]),
  (144,[(2,4),(3,2),(7,1),(13,1),(53,1)],22,[(2,1),(5,1),(199,1)],5,[(2,4),(3,2),(7,1)]),
  (17,[(2,3),(3,2),(17,1),(67,1)],5,[(2,1),(131,1),(313,1)],13,[(2,3),(3,2),(17,1)]),
  (54,[(2,1),(3,3),(5,2),(193,1)],2,[(2,2),(53,1),(1229,1)],7,[(2,1),(3,3),(5,2)]),
  (102,[(2,2),(3,1),(17,1),(19,1),(127,1)],2,[(2,1),(5,3),(11,1)],5,[(2,2),(3,1),(17,1),(19,1)]),
  (216,[(2,3),(3,4),(1609,1)],7,[(2,1),(5,1),(41,1),(2543,1)],5,[(2,3),(3,4),(1609,1)]),
  (336,[(2,6),(3,1),(7,1),(17,1),(71,1)],5,[(2,1),(41,1),(73,1)],37,[(2,6),(3,1),(7,1)]),
  (402,[(2,1),(3,1),(11,1),(67,1),(439,1)],3,[(2,3),(151,1),(1607,1)],3,[(2,1),(3,1),(11,1),(67,1)]),
  (7,[(2,1),(3,1),(5,1),(7,2),(23,1)],3,[(2,4),(2113,1)],15,[(2,1),(3,1),(5,1),(7,2)]),
  (1848,[(2,3),(3,1),(7,1),(11,1),(4831,1)],5,[(2,1),(17,1),(97,1)],17,[(2,3),(3,1),(7,1),(11,1),(4831,1)]),
  (714,[(2,6),(3,1),(7,1),(17,1),(151,1)],5,[(2,1),(23,1),(179,1)],19,[(2,6),(3,1),(7,1),(17,1)]),
  (76,[(2,2),(3,3),(19,1),(179,1)],2,[(2,1),(43,1),(4271,1)],6,[(2,2),(3,3),(19,1)]),
  (885,[(2,1),(3,1),(5,1),(59,1),(2417,1)],3,[(2,3),(37,1),(97,1)],2,[(2,1),(3,1),(5,1),(59,1),(2417,1)]),
  (432,[(2,4),(3,3),(5,1),(967,1)],17,[(2,1),(31,1),(59,1)],14,[(2,4),(3,3),(5,1)]),
  (5,[(2,2),(3,1),(5,1),(13,1),(31,1)],2,[(2,1),(7,1),(11,1),(157,1)],17,[(2,2),(3,1),(5,1),(13,1)]),
  (264,[(2,3),(3,1),(7,1),(11,1),(691,1)],5,[(2,1),(311,1),(2053,1)],26,[(2,3),(3,1),(7,1),(11,1)]),
  (609,[(2,1),(3,1),(7,1),(29,1),(41,1),(59,1)],2,[(2,2),(5,1),(179,1)],7,[(2,1),(3,1),(7,1),(29,1),(41,1)]),
  (330,[(2,1),(3,2),(5,1),(11,1),(1613,1)],2,[(2,2),(7,1),(13,1),(41,1)],3,[(2,1),(3,2),(5,1),(11,1),(1613,1)]),
  (18,[(2,4),(3,2),(5,1),(11,2)],7,[(2,1),(43,1),(1013,1)],7,[(2,4),(3,2),(5,1)]),
  (42,[(2,1),(3,1),(7,1),(47,1),(103,1)],3,[(2,3),(5,1),(13,1)],7,[(2,1),(3,1),(7,1),(47,1)]),
  (9,[(2,1),(3,4),(269,1)],3,[(2,3),(13,1),(419,1)],2,[(2,1),(3,4),(269,1)]),
  (126,[(2,1),(3,2),(7,1),(29,1),(167,1)],3,[(2,3),(83,1),(919,1)],2,[(2,1),(3,2),(7,1),(29,1)]),
  (45,[(2,2),(3,2),(5,1),(7,1),(173,1)],2,[(2,1),(73,1),(1493,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (52,[(2,2),(3,1),(5,1),(13,1),(17,1),(19,1)],2,[(2,1),(103,1),(1223,1)],6,[(2,2),(3,1),(5,1),(13,1)]),
  (855,[(2,1),(3,2),(5,1),(19,1),(2423,1)],3,[(2,5),(7,1),(53,1)],2,[(2,1),(3,2),(5,1),(19,1),(2423,1)]),
  (330,[(2,1),(3,1),(5,1),(11,1),(37,1),(131,1)],2,[(2,2),(89,1),(4493,1)],3,[(2,1),(3,1),(5,1),(11,1),(37,1)]),
  (46,[(2,5),(3,1),(23,1),(101,1)],5,[(2,1),(7,1),(17,1),(937,1)],7,[(2,5),(3,1),(23,1)]),
  (48,[(2,4),(3,1),(13,1),(373,1)],14,[(2,1),(5,3),(7,2)],7,[(2,4),(3,1),(13,1)]),
  (3,[(2,1),(3,1),(5,2),(97,1)],2,[(2,2),(3637,1)],3,[(2,1),(3,1),(5,2)]),
  (118,[(2,1),(3,2),(7,2),(11,1),(59,1)],3,[(2,10)],3,[(2,1),(3,2),(7,2)]),
  (261,[(2,2),(3,2),(29,1),(1213,1)],2,[(2,1),(5,1),(7,1),(79,1)],2,[(2,2),(3,2),(29,1),(1213,1)]),
  (306,[(2,1),(3,2),(17,1),(23,1),(211,1)],3,[(2,3),(13,1),(109,1)],2,[(2,1),(3,2),(17,1),(23,1)]),
  (133,[(2,1),(3,1),(7,1),(19,1),(809,1)],2,[(2,2),(5,1),(13,2)],3,[(2,1),(3,1),(7,1),(19,1),(809,1)]),
  (714,[(2,1),(3,1),(5,1),(7,1),(17,1),(971,1)],2,[(2,2),(23,1),(41,1)],3,[(2,1),(3,1),(5,1),(7,1),(17,1)]),
  (30,[(2,4),(3,1),(5,1),(607,1)],7,[(2,1),(13,2),(431,1)],11,[(2,4),(3,1),(5,1),(607,1)]),
  (490,[(2,1),(3,1),(5,1),(7,2),(1619,1)],3,[(2,3),(521,1)],7,[(2,1),(3,1),(5,1),(7,2),(1619,1)]),
  (165,[(2,1),(3,1),(5,1),(7,1),(11,1),(347,1)],3,[(2,5),(37,1)],3,[(2,1),(3,1),(5,1),(7,1),(11,1)]),
  (660,[(2,2),(3,1),(5,1),(11,1),(43,1),(113,1)],2,[(2,1),(7,1),(37,1),(41,1)],10,[(2,2),(3,1),(5,1),(11,1),(43,1)]),
  (2,[(2,3),(3,5),(5,1)],17,[(2,1),(43,1),(113,1)],7,[(2,3),(3,5)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(4861,1)],2,[(2,1),(13,1),(61,1),(5333,1)],7,[(2,2),(3,1),(5,1),(29,1),(4861,1)])
]

private lemma c78 (n : ℕ) (l0 : 4812 ≤ n) (r0 : n < 4862) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4812 ch78 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch78] using r0)

private def ch79 : List Row := [
  (21,[(2,1),(3,1),(7,1),(11,1),(13,1),(17,1)],2,[(2,2),(5,2),(1021,1)],5,[(2,1),(3,1),(7,1),(11,1)]),
  (180,[(2,2),(3,3),(5,1),(1621,1)],2,[(2,1),(541,1)],2,[(2,2),(3,3),(5,1),(1621,1)]),
  (3,[(2,8),(3,1),(19,1)],11,[(2,1),(5,1),(1459,1)],5,[(2,8)]),
  (102,[(2,1),(3,1),(5,1),(7,1),(17,1),(139,1)],2,[(2,2),(131,1),(947,1)],3,[(2,1),(3,1),(5,1),(7,1),(17,1)]),
  (77,[(2,1),(3,1),(7,1),(11,1),(811,1)],3,[(2,3),(5,1),(17,1)],2,[(2,1),(3,1),(7,1),(11,1),(811,1)]),
  (456,[(2,3),(3,1),(19,1),(31,1),(157,1)],14,[(2,1),(5,2),(7,1),(17,1)],5,[(2,3),(3,1),(19,1),(31,1)]),
  (276,[(2,4),(3,1),(23,1),(1217,1)],5,[(2,1),(7,1),(19,1),(5051,1)],7,[(2,4),(3,1),(23,1),(1217,1)]),
  (20,[(2,2),(3,2),(5,1),(541,1)],2,[(2,1),(181,1)],2,[(2,2),(3,2),(5,1),(541,1)]),
  (69,[(2,1),(3,1),(5,1),(23,1),(487,1)],3,[(2,2),(7,1),(11,1),(1091,1)],15,[(2,1),(3,1),(5,1),(23,1)]),
  (2112,[(2,6),(3,1),(11,1),(4871,1)],7,[(2,1),(5,2),(7,2),(13,1)],5,[(2,6),(3,1),(11,1),(4871,1)]),
  (11,[(2,3),(3,1),(7,1),(11,1),(29,1)],13,[(2,1),(5,1),(23,1),(233,1)],5,[(2,3),(3,1),(7,1),(11,1)]),
  (114,[(2,1),(3,1),(11,1),(19,1),(443,1)],3,[(2,9),(5,1)],5,[(2,1),(3,1),(11,1),(19,1)]),
  (750,[(2,2),(3,1),(5,3),(2437,1)],2,[(2,1),(7,2),(11,1),(3391,1)],10,[(2,2),(3,1),(5,3),(2437,1)]),
  (20,[(2,2),(3,1),(5,4),(13,1)],2,[(2,1),(29,1),(41,2)],7,[(2,2),(3,1),(5,4)]),
  (3,[(2,2),(3,1),(23,1),(53,1)],2,[(2,1),(71,1)],2,[(2,2),(3,1),(23,1)]),
  (1860,[(2,2),(3,1),(5,1),(31,1),(4877,1)],2,[(2,1),(13,1),(269,1)],2,[(2,2),(3,1),(5,1),(31,1),(4877,1)]),
  (10,[(2,2),(3,2),(5,1),(271,1)],2,[(2,1),(29,3)],6,[(2,2),(3,2),(5,1),(271,1)]),
  (48,[(2,4),(3,1),(7,1),(17,1),(41,1)],22,[(2,1),(5,1),(11,1),(2129,1)],5,[(2,4),(3,1),(7,1),(17,1)]),
  (219,[(2,4),(3,1),(5,1),(61,1),(73,1)],7,[(2,1),(7,1),(23,1),(3319,1)],28,[(2,4),(3,1),(5,1),(61,1)]),
  (322,[(2,1),(3,1),(7,1),(23,1),(1627,1)],6,[(2,5),(5,1),(11,1)],2,[(2,1),(3,1),(7,1),(23,1),(1627,1)]),
  (615,[(2,1),(3,1),(5,1),(41,1),(2441,1)],2,[(2,2),(11,1),(13,1),(29,1)],3,[(2,1),(3,1),(5,1),(41,1),(2441,1)]),
  (270,[(2,1),(3,3),(5,1),(19,1),(257,1)],3,[(2,3),(7,1),(13,1),(1811,1)],2,[(2,1),(3,3),(5,1),(19,1)]),
  (2,[(2,3),(3,1),(11,1),(37,1)],5,[(2,1),(19,1),(257,1)],13,[(2,3),(3,1),(11,1)]),
  (84,[(2,2),(3,1),(5,1),(7,1),(977,1)],2,[(2,1),(199,1),(1031,1)],2,[(2,2),(3,1),(5,1),(7,1),(977,1)]),
  (48,[(2,5),(3,1),(7,1),(349,1)],5,[(2,1),(149,1),(787,1)],17,[(2,5),(3,1),(7,1)]),
  (10,[(2,1),(3,3),(5,1),(181,1)],2,[(2,2),(19,1),(643,1)],3,[(2,1),(3,3),(5,1)]),
  (54,[(2,4),(3,3),(13,1),(47,1)],7,[(2,1),(5,2),(5279,1)],5,[(2,4),(3,3),(13,1)]),
  (2838,[(2,1),(3,1),(11,1),(43,1),(4889,1)],2,[(2,2),(5,1),(7,1),(23,1),(31,1)],3,[(2,1),(3,1),(11,1),(43,1),(4889,1)]),
  (38,[(2,2),(3,1),(5,1),(19,1),(163,1)],2,[(2,1),(53,1),(1753,1)],2,[(2,2),(3,1),(5,1),(19,1)]),
  (408,[(2,3),(3,1),(17,1),(67,1),(73,1)],5,[(2,1),(13,1),(23,1),(47,1)],22,[(2,3),(3,1),(17,1),(67,1)]),
  (126,[(2,3),(3,2),(7,1),(1223,1)],17,[(2,1),(5,1),(53,1),(1163,1)],10,[(2,3),(3,2),(7,1),(1223,1)]),
  (20,[(2,2),(3,1),(5,1),(7,1),(233,1)],2,[(2,1),(113,1),(433,1)],2,[(2,2),(3,1),(5,1),(7,1)]),
  (1020,[(2,3),(3,1),(5,1),(17,1),(2447,1)],7,[(2,1),(397,1),(6287,1)],21,[(2,3),(3,1),(5,1),(17,1),(2447,1)]),
  (48,[(2,4),(3,1),(5,1),(11,1),(89,1)],7,[(2,1),(29,1),(4051,1)],7,[(2,4),(3,1),(5,1),(11,1)]),
  (13,[(2,5),(3,2),(13,1),(17,1)],5,[(2,1),(11,2),(263,1)],7,[(2,5),(3,2)]),
  (144,[(2,4),(3,2),(59,1),(83,1)],5,[(2,1),(7,1),(11,1),(19,1)],7,[(2,4),(3,2),(59,1)]),
  (36,[(2,3),(3,2),(31,1),(79,1)],5,[(2,1),(131,1),(673,1)],14,[(2,3),(3,2),(31,1)]),
  (10,[(2,1),(3,1),(5,1),(23,1),(71,1)],2,[(2,2),(37,1),(331,1)],6,[(2,1),(3,1),(5,1),(23,1)]),
  (147,[(2,2),(3,1),(5,2),(7,4)],2,[(2,1),(139,1),(2591,1)],2,[(2,2),(3,1),(5,2),(7,4)]),
  (30,[(2,1),(3,1),(5,1),(13,2),(29,1)],2,[(2,2),(7,1),(59,1)],3,[(2,1),(3,1),(5,1),(13,2)]),
  (34,[(2,2),(3,1),(17,1),(19,1),(43,1)],2,[(2,1),(167,1),(499,1)],10,[(2,2),(3,1),(17,1),(19,1)]),
  (1740,[(2,2),(3,1),(5,1),(29,1),(4903,1)],2,[(2,1),(71,1),(73,1)],2,[(2,2),(3,1),(5,1),(29,1),(4903,1)]),
  (90,[(2,4),(3,2),(5,1),(613,1)],7,[(2,1),(73,1),(3023,1)],11,[(2,4),(3,2),(5,1)]),
  (8,[(2,3),(3,2),(5,1),(109,1)],7,[(2,1),(23,1),(853,1)],7,[(2,3),(3,2),(5,1)]),
  (228,[(2,3),(3,1),(11,1),(19,1),(223,1)],5,[(2,1),(17,1),(167,1)],41,[(2,3),(3,1),(11,1),(19,1)]),
  (246,[(2,1),(3,1),(7,1),(41,1),(701,1)],3,[(2,4),(5,1),(79,1)],3,[(2,1),(3,1),(7,1),(41,1)]),
  (19,[(2,2),(3,1),(19,1),(409,1)],2,[(2,1),(5,3),(373,1)],2,[(2,2),(3,1),(19,1),(409,1)]),
  (2610,[(2,1),(3,2),(5,1),(29,1),(4909,1)],3,[(2,3),(13,1),(349,1)],12,[(2,1),(3,2),(5,1),(29,1),(4909,1)]),
  (24,[(2,4),(3,1),(5,1),(491,1)],7,[(2,1),(7,1),(19,1),(443,1)],7,[(2,4),(3,1),(5,1),(491,1)]),
  (430,[(2,1),(3,1),(5,1),(43,1),(1637,1)],3,[(2,4),(59,1),(2237,1)],14,[(2,1),(3,1),(5,1),(43,1),(1637,1)])
]

private lemma c79 (n : ℕ) (l0 : 4862 ≤ n) (r0 : n < 4912) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4862 ch79 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch79] using r0)

private def ch80 : List Row := [
  (15,[(2,4),(3,1),(5,1),(307,1)],14,[(2,1),(11,1),(17,1)],14,[(2,4),(3,1),(5,1),(307,1)]),
  (276,[(2,2),(3,1),(17,3),(23,1)],2,[(2,1),(199,1),(3407,1)],2,[(2,2),(3,1),(17,3)]),
  (22,[(2,2),(3,3),(7,1),(11,1),(13,1)],2,[(2,1),(191,1)],2,[(2,2),(3,3),(7,1)]),
  (186,[(2,1),(3,1),(5,1),(31,1),(983,1)],2,[(2,2),(11,1),(79,1)],3,[(2,1),(3,1),(5,1),(31,1),(983,1)]),
  (135,[(2,2),(3,3),(5,1),(1229,1)],2,[(2,1),(167,1),(1987,1)],2,[(2,2),(3,3),(5,1),(1229,1)]),
  (10,[(2,1),(3,1),(5,1),(11,1),(149,1)],3,[(2,4),(7,1),(439,1)],2,[(2,1),(3,1),(5,1),(11,1)]),
  (1170,[(2,2),(3,2),(5,1),(13,1),(2459,1)],2,[(2,1),(17,1),(83,1)],2,[(2,2),(3,2),(5,1),(13,1),(2459,1)]),
  (2760,[(2,3),(3,1),(5,1),(23,1),(4919,1)],7,[(2,1),(17,1),(419,1)],17,[(2,3),(3,1),(5,1),(23,1),(4919,1)]),
  (9,[(2,3),(3,3),(5,1),(41,1)],7,[(2,1),(13,2)],7,[(2,3),(3,3)]),
  (12,[(2,2),(3,1),(7,1),(19,1),(37,1)],10,[(2,1),(5,2),(1181,1)],15,[(2,2),(3,1),(7,1),(19,1)]),
  (231,[(2,1),(3,1),(7,1),(11,1),(23,1),(107,1)],3,[(2,2),(5,1),(13,1),(4373,1)],5,[(2,1),(3,1),(7,1),(11,1),(23,1)]),
  (110,[(2,1),(3,2),(5,1),(11,1),(547,1)],3,[(2,3),(13,1),(41,1)],7,[(2,1),(3,2),(5,1),(11,1)]),
  (423,[(2,2),(3,2),(47,1),(1231,1)],6,[(2,1),(5,2),(7,1),(11,1)],2,[(2,2),(3,2),(47,1)]),
  (300,[(2,2),(3,1),(5,4),(197,1)],2,[(2,1),(11,1),(239,1)],6,[(2,2),(3,1),(5,4)]),
  (58,[(2,2),(3,1),(29,1),(821,1)],2,[(2,1),(23,1),(6211,1)],2,[(2,2),(3,1),(29,1),(821,1)]),
  (576,[(2,6),(3,2),(13,1),(379,1)],7,[(2,1),(5,2),(211,1)],5,[(2,6),(3,2),(13,1)]),
  (150,[(2,7),(3,1),(5,2),(7,1),(11,1)],13,[(2,1),(61,1),(73,1)],26,[(2,7),(3,1),(5,2)]),
  (68,[(2,2),(3,1),(17,1),(31,1),(53,1)],2,[(2,1),(5,1),(11,2)],2,[(2,2),(3,1),(17,1),(31,1)]),
  (51,[(2,1),(3,1),(5,1),(17,2),(29,1)],2,[(2,2),(239,1)],3,[(2,1),(3,1),(5,1),(17,2)]),
  (2208,[(2,5),(3,1),(23,1),(4931,1)],7,[(2,1),(7,1),(11,1),(19,1),(61,2)],7,[(2,5),(3,1),(23,1),(4931,1)]),
  (20,[(2,4),(3,2),(5,1),(137,1)],7,[(2,1),(149,1),(331,1)],17,[(2,4),(3,2),(5,1)]),
  (1764,[(2,2),(3,2),(7,2),(4933,1)],2,[(2,1),(5,1),(13,2),(19,1)],5,[(2,2),(3,2),(7,2),(4933,1)]),
  (2952,[(2,4),(3,2),(41,1),(2467,1)],5,[(2,1),(7,1),(11,1),(271,1)],7,[(2,4),(3,2),(41,1)]),
  (12,[(2,2),(3,2),(5,1),(7,1),(47,1)],2,[(2,1),(29,1),(1021,1)],2,[(2,2),(3,2),(5,1),(7,1)]),
  (123,[(2,3),(3,1),(41,1),(617,1)],5,[(2,1),(13,1),(19,1),(1229,1)],11,[(2,3),(3,1),(41,1)]),
  (2064,[(2,4),(3,1),(43,1),(4937,1)],5,[(2,1),(19,1),(23,1),(89,1)],14,[(2,4),(3,1),(43,1),(4937,1)]),
  (64,[(2,7),(3,1),(823,1)],14,[(2,1),(5,1),(11,1),(13,2)],5,[(2,7),(3,1),(823,1)]),
  (48,[(2,4),(3,1),(11,1),(449,1)],7,[(2,1),(5,1),(151,1)],15,[(2,4),(3,1),(11,1)]),
  (42,[(2,3),(3,1),(5,1),(7,1),(13,1),(19,1)],17,[(2,1),(227,1),(457,1)],31,[(2,3),(3,1),(5,1),(7,1)]),
  (10,[(2,1),(3,4),(5,1),(61,1)],3,[(2,8)],2,[(2,1),(3,4),(5,1)]),
  (159,[(2,1),(3,1),(7,1),(53,1),(353,1)],3,[(2,4),(67,1)],2,[(2,1),(3,1),(7,1),(53,1)]),
  (2100,[(2,2),(3,1),(5,2),(7,1),(4943,1)],2,[(2,1),(41,1),(277,1)],6,[(2,2),(3,1),(5,2),(7,1),(4943,1)]),
  (15,[(2,4),(3,2),(5,1),(103,1)],13,[(2,1),(7,1),(5297,1)],7,[(2,4),(3,2),(5,1)]),
  (84,[(2,2),(3,1),(5,1),(7,1),(23,1),(43,1)],2,[(2,1),(17,1),(19,1)],10,[(2,2),(3,1),(5,1),(7,1),(23,1)]),
  (627,[(2,1),(3,1),(11,1),(19,1),(2473,1)],2,[(2,2),(5,1),(7,1),(17,1)],3,[(2,1),(3,1),(11,1),(19,1),(2473,1)]),
  (14,[(2,1),(3,1),(7,1),(17,1),(97,1)],3,[(2,3),(11,1),(787,1)],2,[(2,1),(3,1),(7,1),(17,1)]),
  (420,[(2,4),(3,1),(5,1),(7,1),(1237,1)],13,[(2,1),(383,1),(2713,1)],13,[(2,4),(3,1),(5,1),(7,1)]),
  (168,[(2,3),(3,1),(7,3),(101,1)],17,[(2,1),(5,1),(29,1),(47,1)],10,[(2,3),(3,1),(7,3)]),
  (7,[(2,1),(3,2),(5,2),(7,1),(11,1)],3,[(2,3),(61,1)],2,[(2,1),(3,2),(5,2)]),
  (3108,[(2,2),(3,1),(7,1),(37,1),(4951,1)],2,[(2,1),(47,1),(313,1)],2,[(2,2),(3,1),(7,1),(37,1),(4951,1)]),
  (45,[(2,3),(3,2),(5,1),(619,1)],7,[(2,1),(7,1),(11,1),(1447,1)],13,[(2,3),(3,2),(5,1),(619,1)]),
  (10,[(2,1),(3,1),(5,1),(13,1),(127,1)],3,[(2,3),(41,1)],10,[(2,1),(3,1),(5,1),(13,1)]),
  (462,[(2,2),(3,1),(7,1),(11,1),(2477,1)],2,[(2,1),(37,1),(157,1)],2,[(2,2),(3,1),(7,1),(11,1),(2477,1)]),
  (96,[(2,5),(3,1),(5,1),(991,1)],7,[(2,1),(7,1),(61,1)],7,[(2,5),(3,1),(5,1),(991,1)]),
  (12,[(2,4),(3,2),(7,1),(59,1)],11,[(2,1),(5,1),(19,1),(313,1)],10,[(2,4),(3,2),(7,1)]),
  (2196,[(2,2),(3,2),(61,1),(4957,1)],2,[(2,1),(5,1),(263,1),(4139,1)],5,[(2,2),(3,2),(61,1),(4957,1)]),
  (9,[(2,1),(3,2),(37,1),(67,1)],2,[(2,2),(5,1),(23,1)],5,[(2,1),(3,2),(37,1)]),
  (52,[(2,2),(3,2),(13,1),(19,1),(29,1)],2,[(2,1),(7,1),(113,1)],2,[(2,2),(3,2),(13,1),(19,1)]),
  (36,[(2,7),(3,2),(5,1),(31,1)],19,[(2,1),(73,1),(1223,1)],7,[(2,7),(3,2)]),
  (288,[(2,5),(3,2),(11,2),(41,1)],5,[(2,1),(277,1),(2579,1)],35,[(2,5),(3,2),(11,2)])
]

private lemma c80 (n : ℕ) (l0 : 4912 ≤ n) (r0 : n < 4962) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4912 ch80 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch80] using r0)

private def ch81 : List Row := [
  (95,[(2,1),(3,1),(5,1),(19,1),(827,1)],2,[(2,2),(191,1)],12,[(2,1),(3,1),(5,1),(19,1),(827,1)]),
  (66,[(2,1),(3,1),(7,1),(11,1),(709,1)],2,[(2,2),(17,1),(4817,1)],12,[(2,1),(3,1),(7,1),(11,1),(709,1)]),
  (87,[(2,2),(3,1),(17,1),(29,1),(73,1)],2,[(2,1),(181,1),(1193,1)],2,[(2,2),(3,1),(17,1),(29,1)]),
  (106,[(2,1),(3,1),(5,1),(53,1),(331,1)],6,[(2,4),(7,1),(37,1)],3,[(2,1),(3,1),(5,1),(53,1)]),
  (102,[(2,2),(3,1),(13,1),(17,1),(191,1)],2,[(2,1),(5,1),(37,3)],7,[(2,2),(3,1),(13,1),(17,1)]),
  (3234,[(2,1),(3,1),(7,2),(11,1),(4967,1)],2,[(2,2),(4015819,1)],13,[(2,1),(3,1),(7,2),(11,1),(4967,1)]),
  (1,[(2,3),(3,3),(23,1)],5,[(2,1),(13,1),(191,1)],11,[(2,3),(3,3)]),
  (1848,[(2,3),(3,1),(7,1),(11,1),(4969,1)],13,[(2,1),(5,1),(859,1)],13,[(2,3),(3,1),(7,1),(11,1),(4969,1)]),
  (30,[(2,2),(3,1),(5,2),(7,1),(71,1)],2,[(2,1),(127,1),(587,1)],6,[(2,2),(3,1),(5,2),(7,1)]),
  (290,[(2,1),(3,1),(5,1),(29,1),(1657,1)],2,[(2,2),(103,1),(3499,1)],6,[(2,1),(3,1),(5,1),(29,1),(1657,1)]),
  (30,[(2,3),(3,1),(5,1),(11,1),(113,1)],19,[(2,1),(17,1),(41,1)],17,[(2,3),(3,1),(5,1),(11,1)]),
  (1824,[(2,5),(3,1),(19,1),(4973,1)],14,[(2,1),(5,3),(13,1)],5,[(2,5),(3,1),(19,1),(4973,1)]),
  (78,[(2,2),(3,2),(13,1),(829,1)],6,[(2,1),(5,1),(11,1),(3527,1)],15,[(2,2),(3,2),(13,1),(829,1)]),
  (30,[(2,1),(3,1),(5,3),(199,1)],3,[(2,8),(11,1)],2,[(2,1),(3,1),(5,3)]),
  (207,[(2,4),(3,2),(23,1),(311,1)],7,[(2,1),(5,1),(17,1),(73,1)],10,[(2,4),(3,2),(23,1)]),
  (26,[(2,1),(3,2),(7,1),(13,1),(79,1)],3,[(2,3),(5,2),(647,1)],2,[(2,1),(3,2),(7,1),(13,1)]),
  (60,[(2,3),(3,1),(5,1),(19,1),(131,1)],17,[(2,1),(23,1),(43,1)],28,[(2,3),(3,1),(5,1),(19,1)]),
  (222,[(2,1),(3,1),(13,1),(37,1),(383,1)],3,[(2,3),(31,1),(4457,1)],2,[(2,1),(3,1),(13,1),(37,1)]),
  (57,[(2,2),(3,2),(5,1),(19,1),(83,1)],2,[(2,1),(71,1),(1999,1)],6,[(2,2),(3,2),(5,1),(19,1)]),
  (18,[(2,1),(3,2),(17,1),(293,1)],3,[(2,3),(7,1),(1601,1)],10,[(2,1),(3,2),(17,1)]),
  (96,[(2,6),(3,1),(47,1),(53,1)],17,[(2,1),(5,1),(13,2)],5,[(2,6),(3,1),(47,1)]),
  (14,[(2,1),(3,1),(7,1),(11,1),(151,1)],3,[(2,7),(5,1)],2,[(2,1),(3,1),(7,1),(11,1)]),
  (48,[(2,7),(3,1),(7,1),(89,1)],11,[(2,1),(5,1),(47,1),(509,1)],5,[(2,7),(3,1),(7,1)]),
  (240,[(2,4),(3,1),(5,2),(997,1)],7,[(2,1),(7,1),(97,1)],14,[(2,4),(3,1),(5,2)]),
  (20,[(2,3),(3,2),(5,1),(277,1)],7,[(2,1),(73,1),(683,1)],11,[(2,3),(3,2),(5,1)]),
  (2664,[(2,3),(3,2),(37,1),(4987,1)],5,[(2,1),(43,1),(241,1)],7,[(2,3),(3,2),(37,1),(4987,1)]),
  (66,[(2,3),(3,1),(11,1),(29,1),(43,1)],5,[(2,1),(241,1),(683,1)],14,[(2,3),(3,1),(11,1),(29,1)]),
  (210,[(2,1),(3,2),(5,1),(7,1),(1663,1)],3,[(2,3),(173,1)],3,[(2,1),(3,2),(5,1),(7,1),(1663,1)]),
  (51,[(2,1),(3,1),(5,1),(17,1),(499,1)],3,[(2,3),(13,1),(2447,1)],12,[(2,1),(3,1),(5,1),(17,1)]),
  (30,[(2,1),(3,1),(5,1),(7,1),(23,1),(31,1)],3,[(2,5),(4679,1)],3,[(2,1),(3,1),(5,1),(7,1),(23,1)]),
  (10,[(2,8),(3,1),(5,1),(13,1)],7,[(2,1),(11,1),(2269,1)],19,[(2,8)]),
  (2814,[(2,1),(3,1),(7,1),(67,1),(4993,1)],2,[(2,2),(5,2),(11,1),(53,1)],5,[(2,1),(3,1),(7,1),(67,1),(4993,1)]),
  (27,[(2,1),(3,3),(11,1),(227,1)],2,[(2,2),(13,1),(2593,1)],3,[(2,1),(3,3),(11,1)]),
  (46,[(2,1),(3,3),(5,1),(23,1),(37,1)],3,[(2,3),(7,1),(11,1)],12,[(2,1),(3,3),(5,1),(23,1)]),
  (282,[(2,3),(3,1),(47,1),(1249,1)],7,[(2,1),(5,1),(89,1),(1583,1)],5,[(2,3),(3,1),(47,1),(1249,1)]),
  (30,[(2,1),(3,1),(5,1),(19,1),(263,1)],2,[(2,2),(11,1),(3407,1)],3,[(2,1),(3,1),(5,1),(19,1)]),
  (4,[(2,3),(3,1),(7,2),(17,1)],11,[(2,1),(5,1),(1999,1)],10,[(2,3),(3,1),(7,2)]),
  (2760,[(2,3),(3,1),(5,1),(23,1),(4999,1)],7,[(2,1),(7,1),(13,1),(41,1)],7,[(2,3),(3,1),(5,1),(23,1),(4999,1)]),
  (36,[(2,5),(3,2),(5,4)],7,[(2,1),(7,1),(13,1),(23,1)],7,[(2,5),(3,2),(5,4)])
]

private lemma c81 (n : ℕ) (l0 : 4962 ≤ n) (r0 : n < 5001) : ∃ k : ℕ, 0 < k ∧ k < n ∧ Practical (k * n) ∧ (k * n - 1).Prime ∧ (k * n + 1).Prime := by
  have hok : checkChunk 4962 ch81 = true := by decide +kernel
  exact checkChunk_sound hok l0 (by simpa [ch81] using r0)
theorem OMA.solution : OMA.R_oeis_a210444_R1.H1 := by
  intro n hn1 hn2
  have l0 : 912 ≤ n := hn1
  have r0 : n < 5001 := Nat.lt_succ_of_le hn2
  rcases Nat.lt_or_ge n 2962 with r1 | l1
  · rcases Nat.lt_or_ge n 1912 with r2 | l2
    · rcases Nat.lt_or_ge n 1412 with r3 | l3
      · rcases Nat.lt_or_ge n 1162 with r4 | l4
        · rcases Nat.lt_or_ge n 1012 with r5 | l5
          · rcases Nat.lt_or_ge n 962 with r6 | l6
            · exact c0 n l0 r6
            · exact c1 n l6 r5
          · rcases Nat.lt_or_ge n 1062 with r6 | l6
            · exact c2 n l5 r6
            · rcases Nat.lt_or_ge n 1112 with r7 | l7
              · exact c3 n l6 r7
              · exact c4 n l7 r4
        · rcases Nat.lt_or_ge n 1262 with r5 | l5
          · rcases Nat.lt_or_ge n 1212 with r6 | l6
            · exact c5 n l4 r6
            · exact c6 n l6 r5
          · rcases Nat.lt_or_ge n 1312 with r6 | l6
            · exact c7 n l5 r6
            · rcases Nat.lt_or_ge n 1362 with r7 | l7
              · exact c8 n l6 r7
              · exact c9 n l7 r3
      · rcases Nat.lt_or_ge n 1662 with r4 | l4
        · rcases Nat.lt_or_ge n 1512 with r5 | l5
          · rcases Nat.lt_or_ge n 1462 with r6 | l6
            · exact c10 n l3 r6
            · exact c11 n l6 r5
          · rcases Nat.lt_or_ge n 1562 with r6 | l6
            · exact c12 n l5 r6
            · rcases Nat.lt_or_ge n 1612 with r7 | l7
              · exact c13 n l6 r7
              · exact c14 n l7 r4
        · rcases Nat.lt_or_ge n 1762 with r5 | l5
          · rcases Nat.lt_or_ge n 1712 with r6 | l6
            · exact c15 n l4 r6
            · exact c16 n l6 r5
          · rcases Nat.lt_or_ge n 1812 with r6 | l6
            · exact c17 n l5 r6
            · rcases Nat.lt_or_ge n 1862 with r7 | l7
              · exact c18 n l6 r7
              · exact c19 n l7 r2
    · rcases Nat.lt_or_ge n 2412 with r3 | l3
      · rcases Nat.lt_or_ge n 2162 with r4 | l4
        · rcases Nat.lt_or_ge n 2012 with r5 | l5
          · rcases Nat.lt_or_ge n 1962 with r6 | l6
            · exact c20 n l2 r6
            · exact c21 n l6 r5
          · rcases Nat.lt_or_ge n 2062 with r6 | l6
            · exact c22 n l5 r6
            · rcases Nat.lt_or_ge n 2112 with r7 | l7
              · exact c23 n l6 r7
              · exact c24 n l7 r4
        · rcases Nat.lt_or_ge n 2262 with r5 | l5
          · rcases Nat.lt_or_ge n 2212 with r6 | l6
            · exact c25 n l4 r6
            · exact c26 n l6 r5
          · rcases Nat.lt_or_ge n 2312 with r6 | l6
            · exact c27 n l5 r6
            · rcases Nat.lt_or_ge n 2362 with r7 | l7
              · exact c28 n l6 r7
              · exact c29 n l7 r3
      · rcases Nat.lt_or_ge n 2662 with r4 | l4
        · rcases Nat.lt_or_ge n 2512 with r5 | l5
          · rcases Nat.lt_or_ge n 2462 with r6 | l6
            · exact c30 n l3 r6
            · exact c31 n l6 r5
          · rcases Nat.lt_or_ge n 2562 with r6 | l6
            · exact c32 n l5 r6
            · rcases Nat.lt_or_ge n 2612 with r7 | l7
              · exact c33 n l6 r7
              · exact c34 n l7 r4
        · rcases Nat.lt_or_ge n 2812 with r5 | l5
          · rcases Nat.lt_or_ge n 2712 with r6 | l6
            · exact c35 n l4 r6
            · rcases Nat.lt_or_ge n 2762 with r7 | l7
              · exact c36 n l6 r7
              · exact c37 n l7 r5
          · rcases Nat.lt_or_ge n 2862 with r6 | l6
            · exact c38 n l5 r6
            · rcases Nat.lt_or_ge n 2912 with r7 | l7
              · exact c39 n l6 r7
              · exact c40 n l7 r1
  · rcases Nat.lt_or_ge n 3962 with r2 | l2
    · rcases Nat.lt_or_ge n 3462 with r3 | l3
      · rcases Nat.lt_or_ge n 3212 with r4 | l4
        · rcases Nat.lt_or_ge n 3062 with r5 | l5
          · rcases Nat.lt_or_ge n 3012 with r6 | l6
            · exact c41 n l1 r6
            · exact c42 n l6 r5
          · rcases Nat.lt_or_ge n 3112 with r6 | l6
            · exact c43 n l5 r6
            · rcases Nat.lt_or_ge n 3162 with r7 | l7
              · exact c44 n l6 r7
              · exact c45 n l7 r4
        · rcases Nat.lt_or_ge n 3312 with r5 | l5
          · rcases Nat.lt_or_ge n 3262 with r6 | l6
            · exact c46 n l4 r6
            · exact c47 n l6 r5
          · rcases Nat.lt_or_ge n 3362 with r6 | l6
            · exact c48 n l5 r6
            · rcases Nat.lt_or_ge n 3412 with r7 | l7
              · exact c49 n l6 r7
              · exact c50 n l7 r3
      · rcases Nat.lt_or_ge n 3712 with r4 | l4
        · rcases Nat.lt_or_ge n 3562 with r5 | l5
          · rcases Nat.lt_or_ge n 3512 with r6 | l6
            · exact c51 n l3 r6
            · exact c52 n l6 r5
          · rcases Nat.lt_or_ge n 3612 with r6 | l6
            · exact c53 n l5 r6
            · rcases Nat.lt_or_ge n 3662 with r7 | l7
              · exact c54 n l6 r7
              · exact c55 n l7 r4
        · rcases Nat.lt_or_ge n 3812 with r5 | l5
          · rcases Nat.lt_or_ge n 3762 with r6 | l6
            · exact c56 n l4 r6
            · exact c57 n l6 r5
          · rcases Nat.lt_or_ge n 3862 with r6 | l6
            · exact c58 n l5 r6
            · rcases Nat.lt_or_ge n 3912 with r7 | l7
              · exact c59 n l6 r7
              · exact c60 n l7 r2
    · rcases Nat.lt_or_ge n 4462 with r3 | l3
      · rcases Nat.lt_or_ge n 4212 with r4 | l4
        · rcases Nat.lt_or_ge n 4062 with r5 | l5
          · rcases Nat.lt_or_ge n 4012 with r6 | l6
            · exact c61 n l2 r6
            · exact c62 n l6 r5
          · rcases Nat.lt_or_ge n 4112 with r6 | l6
            · exact c63 n l5 r6
            · rcases Nat.lt_or_ge n 4162 with r7 | l7
              · exact c64 n l6 r7
              · exact c65 n l7 r4
        · rcases Nat.lt_or_ge n 4312 with r5 | l5
          · rcases Nat.lt_or_ge n 4262 with r6 | l6
            · exact c66 n l4 r6
            · exact c67 n l6 r5
          · rcases Nat.lt_or_ge n 4362 with r6 | l6
            · exact c68 n l5 r6
            · rcases Nat.lt_or_ge n 4412 with r7 | l7
              · exact c69 n l6 r7
              · exact c70 n l7 r3
      · rcases Nat.lt_or_ge n 4712 with r4 | l4
        · rcases Nat.lt_or_ge n 4562 with r5 | l5
          · rcases Nat.lt_or_ge n 4512 with r6 | l6
            · exact c71 n l3 r6
            · exact c72 n l6 r5
          · rcases Nat.lt_or_ge n 4612 with r6 | l6
            · exact c73 n l5 r6
            · rcases Nat.lt_or_ge n 4662 with r7 | l7
              · exact c74 n l6 r7
              · exact c75 n l7 r4
        · rcases Nat.lt_or_ge n 4862 with r5 | l5
          · rcases Nat.lt_or_ge n 4762 with r6 | l6
            · exact c76 n l4 r6
            · rcases Nat.lt_or_ge n 4812 with r7 | l7
              · exact c77 n l6 r7
              · exact c78 n l7 r5
          · rcases Nat.lt_or_ge n 4912 with r6 | l6
            · exact c79 n l5 r6
            · rcases Nat.lt_or_ge n 4962 with r7 | l7
              · exact c80 n l6 r7
              · exact c81 n l7 r0
