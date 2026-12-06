import OMAReductions.R_oeis_a270921_R1
import Mathlib

open OMA.S_oeis_a270921 OMA.R_oeis_a270921_R1 Finset

namespace OMA.P_oeis_a270921_R1_H2

/-- Sum of Jacobi symbols `jacobiSym (-120) d` over all positive divisors `d` of `N`. -/
def R (N : ℕ) : ℤ :=
  ∑ d ∈ N.divisors, jacobiSym (-120) d

private noncomputable def chiFun : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else jacobiSym (-120) d
  map_zero' := rfl

private lemma chiFun_mult : chiFun.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [chiFun]
  · intro m n hm hn _
    simp [chiFun, hm, hn, mul_ne_zero hm hn, jacobiSym.mul_right' (-120) hm hn]

private noncomputable def R_arith : ArithmeticFunction ℤ :=
  chiFun * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

private lemma R_arith_eq (N : ℕ) : R_arith N = R N := by
  rw [show R_arith N = (chiFun * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) N from rfl,
    ArithmeticFunction.coe_mul_zeta_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [chiFun, hd0]

private lemma R_arith_mult : R_arith.IsMultiplicative :=
  chiFun_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private lemma R_one : R 1 = 1 := by
  rw [← R_arith_eq, R_arith_mult.1]

private lemma R_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : R (m * n) = R m * R n := by
  rw [← R_arith_eq, ← R_arith_eq, ← R_arith_eq, R_arith_mult.map_mul_of_coprime h]

private lemma geom_sum_neg_one (e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases he : e % 2 = 0
      · have hne : ¬ (e + 1) % 2 = 0 := by omega
        have hodd : Odd (e + 1) := Nat.odd_iff.mpr (by omega)
        rw [if_pos he, if_neg hne, hodd.neg_one_pow]
        ring
      · have he2 : (e + 1) % 2 = 0 := by omega
        have hev : Even (e + 1) := Nat.even_iff.mpr he2
        rw [if_neg he, if_pos he2, hev.neg_one_pow]
        ring

private lemma geom_sum_nonneg (x : ℤ) (e : ℕ) (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    0 ≤ ∑ i ∈ Finset.range (e + 1), x ^ i := by
  rcases hx with rfl | rfl | rfl
  · rw [Finset.sum_range_succ']
    simp
  · simp
    positivity
  · rw [geom_sum_neg_one]
    split_ifs <;> omega

private lemma R_prime_pow {p e : ℕ} (hp : p.Prime) :
    R (p ^ e) = ∑ i ∈ Finset.range (e + 1), jacobiSym (-120) p ^ i := by
  unfold R
  rw [Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jacobiSym.pow_right]

private lemma R_nonneg : ∀ N : ℕ, 0 ≤ R N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [R]
      rcases eq_or_ne N 1 with rfl | hN1
      · simp [R]
      set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ N := Nat.minFac_dvd N
      obtain ⟨e, M, hnd, hNM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.ne_one
      have he0 : e ≠ 0 := by
        intro he
        rw [hNM, he, pow_zero, one_mul] at hpd
        exact hnd hpd
      have hpe1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he0
      have hM0 : M ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNM
        exact hN0 hNM
      have hM_lt : M < N := by
        rw [hNM]
        have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        nlinarith
      have hcop : Nat.Coprime (p ^ e) M := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
      rw [hNM, R_mul_of_coprime hcop, R_prime_pow hp]
      exact mul_nonneg (geom_sum_nonneg _ e (jacobiSym.trichotomy (-120) p)) (ih M hM_lt)

/-- Fast computable `jacobiSym (-120) p` for odd `p`. -/
def jNeg120 (p : ℕ) : ℤ :=
  (if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0) *
  (if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) *
  (if p % 5 = 1 ∨ p % 5 = 4 then 1 else if p % 5 = 2 ∨ p % 5 = 3 then -1 else 0)

private lemma jacobi_neg3 {p : ℕ} (hp : Odd p) :
    jacobiSym (-3) p = if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  rw [jacobiSym.neg (3 : ℤ) hp]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl]
  rw [jacobiSym.quadratic_reciprocity (by decide : Odd 3) hp]
  rw [show (3 / 2 : ℕ) * (p / 2) = p / 2 by simp]
  rw [← ZMod.χ₄_eq_neg_one_pow hp2, ← mul_assoc]
  have hsq : ZMod.χ₄ p * ZMod.χ₄ p = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp only [hp2, Nat.one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  rw [hsq, one_mul, jacobiSym.mod_left, ← Int.natCast_mod]
  have hp3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp3 with h0 | h1 | h2
  · rw [h0]
    simp [jacobiSym.zero_left (by decide : 1 < 3)]
  · rw [h1]
    simp [jacobiSym.one_left]
  · rw [h2, show ((2 : ℕ) : ℤ) = 2 by rfl,
      jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num

private lemma jacobi_5 {p : ℕ} (hp : Odd p) :
    jacobiSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else if p % 5 = 2 ∨ p % 5 = 3 then -1 else 0 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hp]
  rw [jacobiSym.mod_left, ← Int.natCast_mod]
  have hp5 : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases hp5 with h0 | h1 | h2 | h3 | h4
  · rw [h0]
    simp [jacobiSym.zero_left (by decide : 1 < 5)]
  · rw [h1]
    simp [jacobiSym.one_left]
  · rw [h2, show ((2 : ℕ) : ℤ) = 2 by rfl,
      jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  · rw [h3, jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by decide : 5 % 4 = 1)]
    rw [jacobiSym.mod_left, show ((5 : ℕ) : ℤ) % (3 : ℕ) = 2 by decide]
    rw [jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  · rw [h4, show ((4 : ℕ) : ℤ) = 4 by rfl, jacobiSym.at_four (by decide : Odd 5)]
    norm_num

private lemma jacobi_neg120_eq {p : ℕ} (hp2 : p % 2 = 1) :
    jacobiSym (-120) p = jNeg120 p := by
  have hp : Odd p := Nat.odd_iff.mpr hp2
  rw [show (-120 : ℤ) = 4 * (-3 * 2 * 5) by norm_num]
  rw [jacobiSym.mul_left, jacobiSym.at_four hp, one_mul]
  rw [jacobiSym.mul_left, jacobiSym.mul_left]
  rw [jacobi_neg3 hp, jacobiSym.at_two hp, jacobi_5 hp]
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [hp2, Nat.one_ne_zero, ↓reduceIte]
  rfl

def factorScore (p e : ℕ) : ℤ :=
  let j := jNeg120 p
  if j = 1 then (e + 1 : ℤ)
  else if j = -1 then (if e % 2 = 0 then 1 else 0)
  else 1

private lemma factorScore_eq {p e : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) :
    R (p ^ e) = factorScore p e := by
  rw [R_prime_pow hp, jacobi_neg120_eq hp2]
  dsimp [factorScore]
  have htri : jNeg120 p = 0 ∨ jNeg120 p = 1 ∨ jNeg120 p = -1 := by
    rw [← jacobi_neg120_eq hp2]
    exact jacobiSym.trichotomy (-120) p
  rcases htri with h0 | h1 | hn1
  · rw [h0]
    simp [Finset.sum_range_succ']
  · rw [h1]
    simp
  · rw [hn1]
    rw [geom_sum_neg_one]
    simp

/-- Mod-6 trial division for `n < 27889 = 167^2`. -/
def noDiv6 (n k fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    let d := 6 * k - 1
    if d * d > n then true
    else if n % d == 0 then false
    else if (d + 2) * (d + 2) ≤ n && n % (d + 2) == 0 then false
    else noDiv6 n (k + 1) fuel

/-- Sound primality checker for `n < 27889`. -/
def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else noDiv6 n 1 27

private lemma noDiv6_sound (n : ℕ) : ∀ fuel k d : ℕ, 1 ≤ k →
    6 * k - 1 ≤ d → d * d ≤ n → d ∣ n → ¬ 2 ∣ d → ¬ 3 ∣ d →
    noDiv6 n k fuel = true → 6 * (k + fuel) - 1 ≤ d := by
  intro fuel
  induction fuel with
  | zero =>
      intro k d _ hkd _ _ _ _ _
      simpa using hkd
  | succ fuel ih =>
      intro k d hk1 hkd hd2 hdvd h2 h3 hres
      dsimp only [noDiv6] at hres
      split_ifs at hres with hgt hm0 hm2
      · have hlt : d < 6 * k - 1 := by nlinarith
        omega
      · have hne0 : n % (6 * k - 1) ≠ 0 := fun he => hm0 (by simp [he])
        have hne2 : ¬ ((6 * k - 1 + 2) * (6 * k - 1 + 2) ≤ n ∧ n % (6 * k - 1 + 2) = 0) :=
          fun ⟨ha, hb⟩ => hm2 (by simp [ha, hb])
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hne_lo : d ≠ 6 * k - 1 := fun he => hne0 (he ▸ hmod)
        have hne_hi : d ≠ 6 * k + 1 := by
          intro he
          apply hne2
          have hsq : (6 * k - 1 + 2) * (6 * k - 1 + 2) ≤ n := by
            rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega, ← he]; exact hd2
          have hmd : n % (6 * k - 1 + 2) = 0 := by
            rw [show 6 * k - 1 + 2 = 6 * k + 1 by omega, ← he]; exact hmod
          exact ⟨hsq, hmd⟩
        have hstep : 6 * (k + 1) - 1 ≤ d := by
          rcases (by omega : d = 6 * k - 1 ∨ d = 6 * k ∨ d = 6 * k + 1 ∨
            d = 6 * k + 2 ∨ d = 6 * k + 3 ∨ d = 6 * k + 4 ∨ 6 * (k + 1) - 1 ≤ d) with
            h | h | h | h | h | h | h
          · exact absurd h hne_lo
          · exact absurd ⟨3 * k, by omega⟩ h2
          · exact absurd h hne_hi
          · exact absurd ⟨3 * k + 1, by omega⟩ h2
          · exact absurd ⟨2 * k + 1, by omega⟩ h3
          · exact absurd ⟨3 * k + 2, by omega⟩ h2
          · exact h
        have hrec := ih (k + 1) d (by omega) hstep hd2 hdvd h2 h3 hres
        omega

private lemma isPrimeSmall_sound {n : ℕ} (hn : n < 27889) (hp : isPrimeSmall n = true) :
    n.Prime := by
  dsimp only [isPrimeSmall] at hp
  split_ifs at hp with hlt2 hsm hdiv
  · simp only [Bool.or_eq_true, beq_iff_eq] at hsm
    rcases hsm with rfl | rfl <;> decide
  · have hn2 : 2 ≤ n := by omega
    by_contra hnp
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm2 : ¬ 2 ∣ n.minFac := fun hd => hdiv (by
      have : 2 ∣ n := hd.trans hm_dvd
      simp [Nat.dvd_iff_mod_eq_zero.mp this])
    have hm3 : ¬ 3 ∣ n.minFac := fun hd => hdiv (by
      have : 3 ∣ n := hd.trans hm_dvd
      simp [Nat.dvd_iff_mod_eq_zero.mp this])
    have hm_ge2 := hm_pr.two_le
    have hm2mod : n.minFac % 2 ≠ 0 := fun h => hm2 (Nat.dvd_of_mod_eq_zero h)
    have hm3mod : n.minFac % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
    have hm_ge5 : 5 ≤ n.minFac := by omega
    have hbig := noDiv6_sound n 27 1 n.minFac le_rfl (by omega) hm_sq hm_dvd hm2 hm3 hp
    nlinarith

/-- Structural-recursion binary modular exponentiation for `e < 2^22 = 4194304`. -/
def modPowAux (fuel base acc e m : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % m
  | fuel + 1 =>
    if e == 0 then acc % m
    else
      let acc' := if e % 2 == 1 then (acc * base) % m else acc
      modPowAux fuel ((base * base) % m) acc' (e / 2) m

def modPow (a e m : ℕ) : ℕ := modPowAux 22 (a % m) 1 e m

private lemma modPowAux_eq : ∀ fuel base acc e m : ℕ, e < 2 ^ fuel →
    modPowAux fuel base acc e m = (acc * base ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro base acc e m he
      have : e = 0 := by omega
      subst this
      simp [modPowAux]
  | succ fuel ih =>
      intro base acc e m he
      dsimp only [modPowAux]
      by_cases he0 : e = 0
      · subst he0
        simp
      · have hne : (e == 0) = false := by simp [he0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have he2 : e / 2 < 2 ^ fuel := by
          rw [pow_succ'] at he
          omega
        rw [ih ((base * base) % m) (if e % 2 == 1 then (acc * base) % m else acc) (e / 2) m he2]
        by_cases hodd : e % 2 = 1
        · have hodd_b : (e % 2 == 1) = true := by simp [hodd]
          simp only [hodd_b, ↓reduceIte]
          calc
            ((acc * base) % m * ((base * base) % m) ^ (e / 2)) % m
                = (((acc * base) % m) * ((((base * base) % m) ^ (e / 2)) % m)) % m := by
                    rw [Nat.mul_mod, Nat.mod_mod]
            _ = (((acc * base) % m) * ((base * base) ^ (e / 2) % m)) % m := by
                    rw [← Nat.pow_mod]
            _ = ((acc * base) * (base * base) ^ (e / 2)) % m := by
                    rw [← Nat.mul_mod]
            _ = (acc * (base * (base ^ 2) ^ (e / 2))) % m := by
                    rw [show base * base = base ^ 2 by ring, mul_assoc]
            _ = (acc * base ^ e) % m := by
                    rw [← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        · have hodd_b : (e % 2 == 1) = false := by simp [hodd]
          simp only [hodd_b, Bool.false_eq_true, ↓reduceIte]
          have hexp : e = 2 * (e / 2) := by omega
          calc
            (acc * ((base * base) % m) ^ (e / 2)) % m
                = (acc % m * (((base * base) % m) ^ (e / 2) % m)) % m := by
                    rw [Nat.mul_mod]
            _ = (acc % m * ((base * base) ^ (e / 2) % m)) % m := by
                    rw [← Nat.pow_mod]
            _ = (acc * (base * base) ^ (e / 2)) % m := by
                    rw [← Nat.mul_mod]
            _ = (acc * (base ^ 2) ^ (e / 2)) % m := by
                    rw [show base * base = base ^ 2 by ring]
            _ = (acc * base ^ e) % m := by
                    rw [← pow_mul, ← hexp]

private lemma modPow_eq {a e m : ℕ} (he : e < 2 ^ 22) :
    modPow a e m = (a ^ e) % m := by
  dsimp only [modPow]
  rw [modPowAux_eq 22 (a % m) 1 e m he, one_mul, ← Nat.pow_mod]

inductive PockCert
  | sm : ℕ → PockCert
  | pk : ℕ → ℕ → ℕ → List (PockCert × ℕ × ℕ) → PockCert

def PockCert.val : PockCert → ℕ
  | .sm q => q
  | .pk q _ _ _ => q

def facProd : List (PockCert × ℕ × ℕ) → ℕ
  | [] => 1
  | (c, e, _) :: rest => c.val ^ e * facProd rest

def checkPockList (checkSub : PockCert → Bool) (p a prevQ : ℕ) :
    List (PockCert × ℕ × ℕ) → Bool
  | [] => true
  | (c, e, inv) :: rest =>
    prevQ < c.val && checkSub c && 0 < e &&
    (((modPow a ((p - 1) / c.val) p - 1) * inv) % p == 1) &&
    checkPockList checkSub p a c.val rest

def checkPockCert : ℕ → PockCert → Bool
  | 0, _ => false
  | _ + 1, .sm q => decide (q < 27889) && isPrimeSmall q
  | fuel + 1, .pk q k a facs =>
    let F := facProd facs
    1 < q && q < 4194304 && 1 < F && F * k + 1 == q && q < F * F &&
    modPow a (q - 1) q == 1 &&
    checkPockList (checkPockCert fuel) q a 0 facs

private lemma coprime_facProd {checkSub : PockCert → Bool}
    (hsub : ∀ c, checkSub c = true → c.val.Prime) (p a : ℕ) :
    ∀ (facs : List (PockCert × ℕ × ℕ)) (prevQ r : ℕ),
      checkPockList checkSub p a prevQ facs = true → r ≤ prevQ → r.Prime →
      Nat.Coprime r (facProd facs) := by
  intro facs
  induction facs with
  | nil =>
      intro _ r _ _ _
      simp [facProd]
  | cons hd rest ih =>
      rcases hd with ⟨c, e, inv⟩
      intro prevQ r hc hr hrp
      dsimp only [checkPockList] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨hlt, hsub_c⟩, _⟩, _⟩, hrest⟩
      have hqp_pr : c.val.Prime := hsub c hsub_c
      have hne : r ≠ c.val := by omega
      have hcop_rq : Nat.Coprime r c.val := (hrp.coprime_iff_not_dvd).mpr fun hd => by
        rcases (Nat.dvd_prime hqp_pr).mp hd with h1 | heq
        · exact hrp.one_lt.ne' h1
        · exact hne heq
      have hcop_qe : Nat.Coprime r (c.val ^ e) := hcop_rq.pow_right e
      have hcop_rest : Nat.Coprime r (facProd rest) := ih c.val r hrest (by omega) hrp
      simpa [facProd] using hcop_qe.mul_right hcop_rest

private lemma single_pock {p r q e a inv : ℕ}
    (hp1 : 1 < p) (hp22 : p < 2 ^ 22) (hrp : r.Prime) (hrd : r ∣ p)
    (hqp : q.Prime) (he : 0 < e) (hqe : q ^ e ∣ p - 1)
    (h1 : modPow a (p - 1) p = 1)
    (h2 : ((modPow a ((p - 1) / q) p - 1) * inv) % p = 1) :
    q ^ e ∣ r - 1 := by
  have hp_sub : p - 1 < 2 ^ 22 := by omega
  have hdiv_lt : (p - 1) / q < 2 ^ 22 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp_sub
  rw [modPow_eq hp_sub] at h1
  rw [modPow_eq hdiv_lt] at h2
  have hr2 := hrp.two_le
  have har_mod : a ^ (p - 1) % r = 1 := by
    calc
      a ^ (p - 1) % r = (a ^ (p - 1) % p) % r := (Nat.mod_mod_of_dvd _ hrd).symm
      _ = 1 % r := by rw [h1]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  have hndvd_a : ¬ r ∣ a := by
    intro hda
    have hp_pos : p - 1 ≠ 0 := by omega
    have : r ∣ a ^ (p - 1) := dvd_pow hda hp_pos
    have h0 : a ^ (p - 1) % r = 0 := Nat.mod_eq_zero_of_dvd this
    omega
  have hcop : Nat.Coprime a r := (hrp.coprime_iff_not_dvd.mpr hndvd_a).symm
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime a hcop
  have : Fact r.Prime := ⟨hrp⟩
  have hu_pow : u ^ (p - 1) = 1 := by
    ext
    dsimp only [u]
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      har_mod, Nat.mod_eq_of_lt (show 1 < r by omega)]
  have hudvd : orderOf u ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  have hu_n1 : u ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      have hv := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) heq
      simpa [u, ZMod.coe_unitOfCoprime] using hv
    have hmod_r : a ^ ((p - 1) / q) % r = 1 := by
      have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      change a ^ ((p - 1) / q) % r = 1 % r at hm
      rwa [Nat.mod_eq_of_lt (show 1 < r by omega)] at hm
    set t := a ^ ((p - 1) / q) % p
    have ht_pos : 1 ≤ t := by
      by_contra hlt
      have ht0 : t = 0 := by omega
      rw [ht0] at h2
      simp at h2
    have ht_mod_r : t % r = 1 := by
      dsimp [t]
      rw [Nat.mod_mod_of_dvd _ hrd, hmod_r]
    have hdvd_t1 : r ∣ t - 1 :=
      ⟨t / r, by have hmd := Nat.mod_add_div t r; rw [ht_mod_r] at hmd; omega⟩
    have hdvd_mul : r ∣ (t - 1) * inv := hdvd_t1.mul_right inv
    have h0 : ((t - 1) * inv) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd_mul
    have h1r : ((t - 1) * inv) % r = 1 := by
      rw [← Nat.mod_mod_of_dvd _ hrd, h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have hundvd : ¬ orderOf u ∣ (p - 1) / q := by
    intro hdv
    exact hu_n1 (orderOf_dvd_iff_pow_eq_one.mp hdv)
  obtain ⟨m, hm⟩ := hqe
  have hdiv_eq : (p - 1) / q = q ^ (e - 1) * m := by
    have hqe_split : q ^ e = q * q ^ (e - 1) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hm, hqe_split, mul_assoc]
    exact Nat.mul_div_cancel_left _ hqp.pos
  set d := orderOf u
  set g := Nat.gcd d (q ^ e)
  have hg_dvd : g ∣ q ^ e := Nat.gcd_dvd_right d (q ^ e)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hqp).mp hg_dvd
  have hje : j = e := by
    by_contra hne
    have hj_sub : j ≤ e - 1 := by omega
    have hg_le : g ∣ q ^ (e - 1) := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow q hj_sub
    have hd_dvd_mul : d ∣ q ^ e * m := by rwa [← hm]
    have hg_pos : 0 < g := by
      rw [hj_eq]
      exact pow_pos hqp.pos j
    have hdg_dvd : d / g ∣ (q ^ e / g) * m := by
      have h1 : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (q ^ e))
      have h2 : g * (q ^ e / g) = q ^ e := Nat.mul_div_cancel' hg_dvd
      have h3 : g * (d / g) ∣ g * ((q ^ e / g) * m) := by
        rw [h1, ← mul_assoc, h2]
        exact hd_dvd_mul
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h3
    have hcop_g : Nat.Coprime (d / g) (q ^ e / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hdgm : d / g ∣ m := hcop_g.dvd_of_dvd_mul_left hdg_dvd
    have hd_div : d ∣ q ^ (e - 1) * m := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d (q ^ e))]
      exact mul_dvd_mul hg_le hdgm
    exact hundvd (hdiv_eq ▸ hd_div)
  have hqe_dvd_d : q ^ e ∣ d := by
    rw [← hje, ← hj_eq]
    exact Nat.gcd_dvd_left d (q ^ e)
  have hd_card : d ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hrp] at hd_card
  exact hqe_dvd_d.trans hd_card

private lemma checkPockList_dvd {checkSub : PockCert → Bool}
    (hsub : ∀ c, checkSub c = true → c.val.Prime)
    {p a r : ℕ} (hp1 : 1 < p) (hp22 : p < 2 ^ 22) (hrp : r.Prime) (hrd : r ∣ p)
    (h1 : modPow a (p - 1) p = 1) :
    ∀ (facs : List (PockCert × ℕ × ℕ)) (prevQ : ℕ),
      facProd facs ∣ p - 1 → checkPockList checkSub p a prevQ facs = true → facProd facs ∣ r - 1 := by
  intro facs
  induction facs with
  | nil =>
      intro _ _ _
      simp [facProd]
  | cons hd rest ih =>
      rcases hd with ⟨c, e, inv⟩
      intro prevQ hF hc
      dsimp only [checkPockList] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨_, hsub_c⟩, he⟩, h2⟩, hrest⟩
      have hqp : c.val.Prime := hsub c hsub_c
      change c.val ^ e * facProd rest ∣ p - 1 at hF
      have hqe_dvd : c.val ^ e ∣ p - 1 := (dvd_mul_right (c.val ^ e) (facProd rest)).trans hF
      have hrest_dvd : facProd rest ∣ p - 1 := (dvd_mul_left (facProd rest) (c.val ^ e)).trans hF
      have h1r : c.val ^ e ∣ r - 1 := single_pock hp1 hp22 hrp hrd hqp he hqe_dvd h1 h2
      have h2r : facProd rest ∣ r - 1 := ih c.val hrest_dvd hrest
      have hcop_q_rest : Nat.Coprime c.val (facProd rest) :=
        coprime_facProd hsub p a rest c.val c.val hrest le_rfl hqp
      have hcop_qe_rest : Nat.Coprime (c.val ^ e) (facProd rest) := hcop_q_rest.pow_left e
      simpa [facProd] using hcop_qe_rest.mul_dvd_of_dvd_of_dvd h1r h2r

private lemma checkPockCert_sound : ∀ (fuel : ℕ) (c : PockCert),
    checkPockCert fuel c = true → c.val.Prime := by
  intro fuel
  induction fuel with
  | zero => intro c hc; simp [checkPockCert] at hc
  | succ fuel ih =>
      intro c hc
      cases c with
      | sm q =>
          dsimp only [checkPockCert] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact isPrimeSmall_sound hc.1 hc.2
      | pk p k a facs =>
          dsimp only [checkPockCert] at hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨hp1, hp22⟩, hF1⟩, hFk⟩, hpF2⟩, hpow1⟩, hlist⟩
          have hp22' : p < 2 ^ 22 := lt_of_lt_of_eq hp22 (by norm_num)
          have hF_dvd : facProd facs ∣ p - 1 := ⟨k, by omega⟩
          by_contra hnp
          set r := p.minFac
          have hrp : r.Prime := Nat.minFac_prime (by omega)
          have hrd : r ∣ p := Nat.minFac_dvd p
          have hr_sq : r * r ≤ p := by
            simpa [sq] using Nat.minFac_sq_le_self (lt_trans zero_lt_one hp1) hnp
          have hF_r : facProd facs ∣ r - 1 :=
            checkPockList_dvd ih hp1 hp22' hrp hrd hpow1 facs 0 hF_dvd hlist
          have hr2 := hrp.two_le
          have hF_lt_r : facProd facs < r := by
            have : facProd facs ≤ r - 1 := Nat.le_of_dvd (by omega) hF_r
            omega
          nlinarith

def getPrime (primeBlocks : List (List ℕ)) (b j : ℕ) : ℕ :=
  (primeBlocks.getD b []).getD j 2

private lemma list_getD_prop {α : Type*} (l : List α) (d : α) (P : α → Prop)
    (hd : P d) (hl : ∀ x ∈ l, P x) (i : ℕ) : P (l.getD i d) := by
  dsimp only [List.getD]
  cases h : l[i]? with
  | none => exact hd
  | some x => exact hl x (List.mem_of_getElem? h)

private lemma getPrime_prime (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime) (b j : ℕ) :
    (getPrime primeBlocks b j).Prime := by
  dsimp only [getPrime]
  refine list_getD_prop _ 2 Nat.Prime Nat.prime_two ?_ j
  exact list_getD_prop primeBlocks [] (fun blk => ∀ p ∈ blk, p.Prime) (fun _ hx => False.elim (by cases hx)) hblks b

abbrev SEntry := Option (ℤ × List ℕ)

def Z : SEntry := none
def S (sc : ℤ) (fs : List ℕ) : SEntry := some (sc, fs)

def facsProd (primeBlocks : List (List ℕ)) : List ℕ → ℕ
  | [] => 1
  | code :: rest =>
      getPrime primeBlocks (code / 512) ((code / 8) % 64) ^ (code % 8) * facsProd primeBlocks rest

def facsScore (primeBlocks : List (List ℕ)) : List ℕ → ℤ
  | [] => 1
  | code :: rest =>
      factorScore (getPrime primeBlocks (code / 512) ((code / 8) % 64)) (code % 8) *
      facsScore primeBlocks rest

def facsValid (primeBlocks : List (List ℕ)) (prevP : ℕ) : List ℕ → Bool
  | [] => true
  | code :: rest =>
      let p := getPrime primeBlocks (code / 512) ((code / 8) % 64)
      let e := code % 8
      decide (prevP < p) && decide (0 < e) && (p % 2 == 1) && facsValid primeBlocks p rest

private lemma coprime_facsProd (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime) :
    ∀ (facs : List ℕ) (prevP r : ℕ),
      facsValid primeBlocks prevP facs = true → r ≤ prevP → r.Prime →
      Nat.Coprime r (facsProd primeBlocks facs) := by
  intro facs
  induction facs with
  | nil =>
      intro _ r _ _ _
      simp [facsProd]
  | cons code rest ih =>
      intro prevP r hv hr hrp
      dsimp only [facsValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨hlt, _⟩, _⟩, hrest⟩
      set p := getPrime primeBlocks (code / 512) ((code / 8) % 64)
      have hp : p.Prime := getPrime_prime primeBlocks hblks _ _
      have hne : r ≠ p := by omega
      have hcop_rp : Nat.Coprime r p := (hrp.coprime_iff_not_dvd).mpr fun hd => by
        rcases (Nat.dvd_prime hp).mp hd with h1 | heq
        · exact hrp.one_lt.ne' h1
        · exact hne heq
      have hcop_pe : Nat.Coprime r (p ^ (code % 8)) := hcop_rp.pow_right (code % 8)
      have hcop_rest : Nat.Coprime r (facsProd primeBlocks rest) := ih p r hrest (by omega) hrp
      simpa [facsProd, p] using hcop_pe.mul_right hcop_rest

private lemma facsScore_eq (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime) :
    ∀ (facs : List ℕ) (prevP : ℕ),
      facsValid primeBlocks prevP facs = true →
      R (facsProd primeBlocks facs) = facsScore primeBlocks facs := by
  intro facs
  induction facs with
  | nil =>
      intro _ _
      simp [facsProd, facsScore, R_one]
  | cons code rest ih =>
      intro prevP hv
      dsimp only [facsValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨_, _⟩, hp2⟩, hrest⟩
      set p := getPrime primeBlocks (code / 512) ((code / 8) % 64)
      have hp : p.Prime := getPrime_prime primeBlocks hblks _ _
      have hcop_p_rest : Nat.Coprime p (facsProd primeBlocks rest) :=
        coprime_facsProd primeBlocks hblks rest p p hrest le_rfl hp
      have hcop_pe_rest : Nat.Coprime (p ^ (code % 8)) (facsProd primeBlocks rest) :=
        hcop_p_rest.pow_left (code % 8)
      dsimp only [facsProd, facsScore]
      rw [R_mul_of_coprime hcop_pe_rest, factorScore_eq hp hp2, ih p hrest]

def checkSEntry (primeBlocks : List (List ℕ)) (s : ℕ) : SEntry → Bool
  | none => true
  | some (sc, facs) =>
      (facsProd primeBlocks facs == 120 * s + 43) &&
      facsValid primeBlocks 0 facs &&
      decide (facsScore primeBlocks facs = sc)

def slotScore : SEntry → ℤ
  | none => 0
  | some (sc, _) => sc

private lemma checkSEntry_sound (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime)
    {s : ℕ} {e : SEntry} (hc : checkSEntry primeBlocks s e = true) :
    slotScore e ≤ R (120 * s + 43) := by
  cases e with
  | none => exact R_nonneg _
  | some p =>
      rcases p with ⟨sc, facs⟩
      dsimp only [checkSEntry, slotScore] at hc ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hprod, hval⟩, hsc⟩
      rw [← hprod, facsScore_eq primeBlocks hblks facs 0 hval, hsc]

def checkSRow (primeBlocks : List (List ℕ)) (s0 : ℕ) : List SEntry → Bool
  | [] => true
  | e :: rest => checkSEntry primeBlocks s0 e && checkSRow primeBlocks (s0 + 1) rest

def checkSGrid (primeBlocks : List (List ℕ)) (s0 : ℕ) : List (List SEntry) → Bool
  | [] => true
  | row :: rest => checkSRow primeBlocks s0 row && checkSGrid primeBlocks (s0 + 32) rest

private lemma checkSRow_sound (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime) :
    ∀ (row : List SEntry) (s0 c : ℕ),
      checkSRow primeBlocks s0 row = true →
      slotScore (row.getD c none) ≤ R (120 * (s0 + c) + 43) := by
  intro row
  induction row with
  | nil =>
      intro s0 c _
      simpa [List.getD, slotScore] using R_nonneg _
  | cons e rest ih =>
      intro s0 c hc
      dsimp only [checkSRow] at hc
      rw [Bool.and_eq_true] at hc
      cases c with
      | zero =>
          simpa [List.getD] using checkSEntry_sound primeBlocks hblks hc.1
      | succ c =>
          simpa [List.getD, Nat.add_assoc, Nat.add_comm 1 c] using ih (s0 + 1) c hc.2

private lemma checkSGrid_sound (primeBlocks : List (List ℕ))
    (hblks : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime) :
    ∀ (grid : List (List SEntry)) (s0 b c : ℕ),
      checkSGrid primeBlocks s0 grid = true →
      slotScore ((grid.getD b []).getD c none) ≤ R (120 * (s0 + 32 * b + c) + 43) := by
  intro grid
  induction grid with
  | nil =>
      intro s0 b c _
      simpa [List.getD, slotScore] using R_nonneg _
  | cons row rest ih =>
      intro s0 b c hc
      dsimp only [checkSGrid] at hc
      rw [Bool.and_eq_true] at hc
      cases b with
      | zero =>
          simpa [List.getD] using checkSRow_sound primeBlocks hblks row s0 c hc.1
      | succ b =>
          have h := ih (s0 + 32) b c hc.2
          have hidx : s0 + 32 + 32 * b + c = s0 + 32 * (b + 1) + c := by ring
          rw [hidx] at h
          simpa [List.getD] using h

def getSEntry (sGrids : List (List (List SEntry))) (s : ℕ) : SEntry :=
  ((sGrids.getD (s / 1024) []).getD ((s / 32) % 32) []).getD (s % 32) none

private lemma getSEntry_sound (sGrids : List (List (List SEntry)))
    (hGridsLen : sGrids.length ≤ 34)
    (hsGrids : ∀ a < 34, ∀ b c,
      slotScore (((sGrids.getD a []).getD b []).getD c none) ≤ R (120 * (1024 * a + 32 * b + c) + 43))
    (s : ℕ) :
    slotScore (getSEntry sGrids s) ≤ R (120 * s + 43) := by
  dsimp only [getSEntry]
  by_cases ha : s / 1024 < 34
  · have h := hsGrids (s / 1024) ha ((s / 32) % 32) (s % 32)
    have hdec : 1024 * (s / 1024) + 32 * ((s / 32) % 32) + s % 32 = s := by omega
    rwa [hdec] at h
  · have hge : sGrids.length ≤ s / 1024 := by omega
    have hnone : sGrids.getD (s / 1024) [] = [] := by
      simp [List.getD, List.getElem?_eq_none hge]
    rw [hnone]
    simpa [List.getD, slotScore] using R_nonneg _

def excList : List ℕ :=
  [0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528, 550, 551,
   613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132, 12434, 20087]

def targetVal (n : ℕ) : ℤ :=
  if excList.elem n then 2 else 4

private lemma targetVal_eq (n : ℕ) :
    targetVal n =
      (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
          550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
          12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) := by
  have hmem : excList.elem n = true ↔
      n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
          550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
          12434, 20087} : Finset ℕ) := by
    simp [excList, Finset.mem_insert, Finset.mem_singleton]
  dsimp only [targetVal]
  by_cases h : excList.elem n = true
  · simp only [h, hmem.mp h, ↓reduceIte]
  · simp only [h, mt hmem.mpr h, Bool.false_eq_true, ↓reduceIte]

def checkW (sGrids : List (List (List SEntry))) (n w : ℕ) : Bool :=
  if w < 16 then
    decide (w ^ 4 ≤ n) && decide (targetVal n ≤ slotScore (getSEntry sGrids (n + w ^ 4)))
  else
    let z1 := (w - 16) % 16
    let z2 := (w - 16) / 16
    decide (z1 < z2) && decide (z2 ^ 4 ≤ n) &&
    decide (targetVal n ≤ slotScore (getSEntry sGrids (n + z1 ^ 4)) +
      slotScore (getSEntry sGrids (n + z2 ^ 4)))

def checkNBlk (sGrids : List (List (List SEntry))) (n0 : ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest => checkW sGrids n0 w && checkNBlk sGrids (n0 + 1) rest

private lemma checkW_sound (sGrids : List (List (List SEntry)))
    (hsGrids : ∀ s, slotScore (getSEntry sGrids s) ≤ R (120 * s + 43))
    {n w : ℕ} (hc : checkW sGrids n w = true) :
    targetVal n ≤ ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n), R (120 * (n + z ^ 4) + 43) := by
  dsimp only [checkW] at hc
  by_cases hw : w < 16
  · simp only [hw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hw4 : w ≤ w ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) w
    have hmem : w ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc.1⟩
    have hsingle := Finset.single_le_sum (f := fun z => R (120 * (n + z ^ 4) + 43))
      (fun z _ => R_nonneg _) hmem
    have hsc := hsGrids (n + w ^ 4)
    linarith
  · simp only [hw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hz12, hz2n⟩, hsum⟩
    set z1 := (w - 16) % 16
    set z2 := (w - 16) / 16
    have hz1_pow : z1 ^ 4 ≤ n := (Nat.pow_le_pow_left hz12.le 4).trans hz2n
    have hz1_le : z1 ≤ z1 ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) z1
    have hz2_le : z2 ≤ z2 ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) z2
    have hsub : ({z1, z2} : Finset ℕ) ⊆ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz1_pow⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz2n⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun z : ℕ => R (120 * (n + z ^ 4) + 43)) hsub fun _ _ _ => R_nonneg _
    rw [Finset.sum_pair (by omega : z1 ≠ z2)] at hle
    have h1 := hsGrids (n + z1 ^ 4)
    have h2 := hsGrids (n + z2 ^ 4)
    linarith

private lemma checkNBlk_sound (sGrids : List (List (List SEntry)))
    (hsGrids : ∀ s, slotScore (getSEntry sGrids s) ≤ R (120 * s + 43)) :
    ∀ (blk : List ℕ) (n0 n : ℕ),
      n0 ≤ n → n < n0 + blk.length → checkNBlk sGrids n0 blk = true →
      (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
          550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
          12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
        ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
          ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  intro blk
  induction blk with
  | nil =>
      intro n0 n _ hn _
      simp at hn
      omega
  | cons w rest ih =>
      intro n0 n hn_lo hn_hi hc
      dsimp only [checkNBlk] at hc
      rw [Bool.and_eq_true] at hc
      rcases eq_or_lt_of_le hn_lo with rfl | hlt
      · rw [← targetVal_eq n0]
        exact checkW_sound sGrids hsGrids hc.1
      · exact ih (n0 + 1) n (by omega) (by simp [List.length_cons] at hn_hi; omega) hc.2

def checkPockMatch : List PockCert → List ℕ → Bool
  | [], [] => true
  | c :: cs, p :: ps => (c.val == p) && checkPockCert 6 c && checkPockMatch cs ps
  | _, _ => false

private lemma checkPockMatch_prime : ∀ (cs : List PockCert) (ps : List ℕ),
    checkPockMatch cs ps = true → ∀ p ∈ ps, p.Prime := by
  intro cs
  induction cs with
  | nil =>
      intro ps hc
      cases ps with
      | nil => intro p hp; simp at hp
      | cons _ _ => simp [checkPockMatch] at hc
  | cons c cs ih =>
      intro ps hc
      cases ps with
      | nil => simp [checkPockMatch] at hc
      | cons q ps =>
          dsimp only [checkPockMatch] at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨hval, hcok⟩, hrest⟩
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · rw [← hval]
            exact checkPockCert_sound 6 c hcok
          · exact ih ps hrest p hp

private def smBlk_0 : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,131,137,149,151,157,163,167,173,179,181,191,199,211,227,229,233,239,241,251,257,263,269,271]
private lemma smOK_0 : smBlk_0.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_0 : ∀ p ∈ smBlk_0, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_0 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_1 : List ℕ := [277,283,307,353,373,383,389,397,409,419,439,461,491,503,509,523,547,593,601,613,617,631,643,647,659,701,733,743,751,757,769,787,821,853,857,863,877,883,887,907,919,941,953,971,977,983,991,997,1009,1019]
private lemma smOK_1 : smBlk_1.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_1 : ∀ p ∈ smBlk_1, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_2 : List ℕ := [1039,1061,1091,1093,1097,1103,1109,1117,1123,1129,1181,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1279,1301,1321,1367,1399,1433,1451,1453,1471,1483,1487,1489,1499,1553,1571,1583,1597,1607,1609,1619,1627,1693,1697,1709,1723,1747,1759,1801,1811]
private lemma smOK_2 : smBlk_2.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_2 : ∀ p ∈ smBlk_2, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_2 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_3 : List ℕ := [1823,1831,1847,1867,1879,1901,1913,1931,1933,1949,1951,1979,1987,1999,2053,2063,2069,2083,2087,2089,2099,2141,2153,2161,2203,2207,2239,2273,2281,2293,2297,2309,2311,2339,2347,2381,2393,2411,2417,2423,2437,2447,2459,2467,2521,2531,2543,2549,2551,2557]
private lemma smOK_3 : smBlk_3.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_3 : ∀ p ∈ smBlk_3, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_3 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_4 : List ℕ := [2579,2621,2633,2657,2663,2671,2677,2683,2687,2689,2699,2707,2719,2741,2753,2777,2789,2791,2797,2803,2819,2861,2897,2903,2909,2917,2927,2939,3001,3011,3023,3037,3049,3067,3079,3121,3137,3163,3167,3169,3187,3221,3251,3253,3257,3271,3299,3307,3319,3361]
private lemma smOK_4 : smBlk_4.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_4 : ∀ p ∈ smBlk_4, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_4 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_5 : List ℕ := [3371,3373,3389,3391,3407,3461,3491,3511,3517,3527,3529,3539,3547,3559,3581,3593,3613,3617,3623,3631,3637,3643,3659,3701,3733,3767,3769,3779,3821,3833,3851,3853,3863,3877,3889,3907,3919,3989,4003,4007,4019,4027,4073,4091,4093,4111,4127,4129,4139,4159]
private lemma smOK_5 : smBlk_5.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_5 : ∀ p ∈ smBlk_5, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_5 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_6 : List ℕ := [4201,4211,4217,4229,4231,4243,4259,4337,4349,4357,4363,4421,4441,4451,4457,4463,4483,4507,4519,4561,4583,4591,4597,4603,4639,4673,4691,4703,4723,4729,4759,4793,4801,4813,4817,4831,4931,4933,4937,4943,4951,4957,4967,4969,4987,4999,5021,5051,5077,5087]
private lemma smOK_6 : smBlk_6.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_6 : ∀ p ∈ smBlk_6, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_6 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_7 : List ℕ := [5099,5107,5119,5153,5171,5189,5197,5209,5227,5261,5273,5281,5297,5303,5309,5323,5347,5381,5393,5413,5417,5431,5437,5443,5449,5479,5501,5521,5531,5557,5563,5569,5641,5651,5653,5657,5669,5683,5689,5741,5783,5791,5807,5827,5839,5861,5881,5897,5903,5923]
private lemma smOK_7 : smBlk_7.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_7 : ∀ p ∈ smBlk_7, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_7 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_8 : List ℕ := [5927,5939,5981,6011,6029,6037,6043,6047,6067,6079,6101,6113,6121,6131,6133,6143,6151,6163,6199,6221,6257,6263,6269,6271,6277,6287,6299,6353,6361,6373,6389,6397,6427,6473,6481,6491,6529,6547,6581,6637,6659,6679,6701,6733,6737,6763,6779,6833,6841,6857]
private lemma smOK_8 : smBlk_8.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_8 : ∀ p ∈ smBlk_8, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_8 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_9 : List ℕ := [6863,6869,6871,6883,6899,6907,6961,6971,6977,6983,6991,6997,7019,7027,7039,7103,7109,7127,7129,7159,7193,7211,7213,7229,7237,7243,7247,7321,7331,7333,7349,7351,7369,7433,7451,7457,7477,7487,7489,7499,7507,7541,7561,7573,7577,7583,7589,7591,7603,7607]
private lemma smOK_9 : smBlk_9.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_9 : ∀ p ∈ smBlk_9, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_9 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_10 : List ℕ := [7639,7673,7681,7691,7703,7717,7723,7727,7759,7793,7817,7823,7829,7867,7879,7901,7933,7937,7949,7951,7963,8053,8069,8087,8089,8161,8171,8191,8209,8219,8273,8291,8293,8297,8311,8317,8329,8423,8429,8431,8443,8447,8467,8501,8513,8521,8537,8543,8563,8599]
private lemma smOK_10 : smBlk_10.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_10 : ∀ p ∈ smBlk_10, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_10 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_11 : List ℕ := [8641,8663,8669,8677,8689,8699,8707,8719,8741,8753,8761,8783,8803,8807,8819,8839,8861,8893,8923,8929,9001,9011,9013,9029,9043,9049,9059,9067,9133,9137,9151,9157,9187,9199,9221,9241,9257,9277,9283,9319,9341,9371,9377,9391,9397,9403,9419,9439,9461,9473]
private lemma smOK_11 : smBlk_11.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_11 : ∀ p ∈ smBlk_11, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_11 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_12 : List ℕ := [9491,9497,9511,9539,9547,9601,9613,9623,9629,9631,9643,9649,9679,9721,9733,9743,9749,9767,9769,9787,9833,9851,9857,9871,9883,9887,9907,9941,9973,10007,10009,10039,10061,10091,10093,10103,10111,10139,10159,10181,10193,10211,10223,10243,10247,10259,10267,10301,10313,10321]
private lemma smOK_12 : smBlk_12.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_12 : ∀ p ∈ smBlk_12, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_12 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_13 : List ℕ := [10331,10333,10337,10343,10357,10369,10399,10433,10453,10457,10463,10477,10487,10499,10589,10597,10607,10627,10639,10691,10709,10711,10723,10729,10739,10781,10831,10837,10847,10859,10867,10937,10949,10957,10979,10987,11057,11069,11083,11087,11119,11161,11171,11173,11177,11197,11239,11261,11273,11311]
private lemma smOK_13 : smBlk_13.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_13 : ∀ p ∈ smBlk_13, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_13 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_14 : List ℕ := [11317,11329,11393,11411,11423,11437,11443,11447,11467,11549,11551,11579,11587,11621,11633,11657,11677,11689,11699,11719,11777,11783,11789,11807,11839,11897,11903,11909,11923,11927,11939,11959,11981,12011,12037,12043,12049,12101,12113,12143,12149,12157,12163,12241,12251,12253,12263,12269,12277,12289]
private lemma smOK_14 : smBlk_14.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_14 : ∀ p ∈ smBlk_14, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_14 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_15 : List ℕ := [12373,12377,12391,12409,12473,12491,12497,12503,12511,12517,12527,12539,12547,12601,12611,12613,12637,12647,12659,12713,12721,12743,12757,12763,12799,12821,12841,12853,12889,12899,12907,12919,12941,12953,12973,12983,13003,13007,13009,13093,13103,13109,13127,13147,13159,13217,13229,13249,13259,13267]
private lemma smOK_15 : smBlk_15.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_15 : ∀ p ∈ smBlk_15, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_15 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_16 : List ℕ := [13313,13331,13337,13367,13399,13421,13441,13451,13457,13469,13477,13487,13499,13553,13577,13597,13627,13681,13691,13693,13697,13709,13711,13723,13729,13759,13781,13829,13831,13859,13879,13901,13913,13921,13931,13933,13967,13999,14033,14051,14057,14071,14083,14087,14107,14153,14173,14177,14197,14207]
private lemma smOK_16 : smBlk_16.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_16 : ∀ p ∈ smBlk_16, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_16 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_17 : List ℕ := [14281,14293,14323,14327,14347,14401,14411,14423,14437,14447,14449,14479,14533,14537,14543,14549,14557,14563,14621,14633,14653,14657,14669,14683,14699,14741,14753,14783,14797,14827,14891,14897,14923,14929,14939,14947,15013,15017,15031,15101,15121,15131,15137,15149,15199,15233,15241,15263,15269,15277]
private lemma smOK_17 : smBlk_17.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_17 : ∀ p ∈ smBlk_17, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_17 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_18 : List ℕ := [15287,15289,15299,15307,15319,15361,15373,15377,15383,15391,15427,15439,15461,15473,15493,15497,15527,15559,15581,15601,15629,15643,15647,15649,15679,15731,15733,15737,15749,15767,15787,15877,15887,15889,15907,15919,15973,16007,16061,16073,16103,16111,16127,16139,16193,16217,16223,16229,16249,16301]
private lemma smOK_18 : smBlk_18.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_18 : ∀ p ∈ smBlk_18, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_18 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_19 : List ℕ := [16333,16349,16363,16369,16421,16433,16451,16453,16477,16487,16519,16553,16573,16603,16619,16661,16673,16691,16693,16703,16729,16747,16759,16811,16823,16829,16831,16843,16879,16921,16931,16937,16943,16963,16979,17021,17033,17041,17053,17077,17099,17183,17189,17191,17203,17207,17209,17239,17291,17293]
private lemma smOK_19 : smBlk_19.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_19 : ∀ p ∈ smBlk_19, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_19 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_20 : List ℕ := [17317,17327,17393,17401,17417,17431,17449,17569,17579,17599,17657,17669,17683,17761,17783,17789,17791,17827,17839,17881,17891,17903,17911,17923,17929,17939,17959,17981,18013,18043,18047,18049,18059,18131,18133,18143,18149,18169,18199,18233,18253,18257,18269,18287,18289,18307,18341,18353,18371,18397]
private lemma smOK_20 : smBlk_20.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_20 : ∀ p ∈ smBlk_20, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_20 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_21 : List ℕ := [18439,18461,18481,18493,18503,18517,18523,18539,18593,18637,18701,18713,18731,18743,18757,18787,18869,18899,18919,18973,19009,19073,19081,19139,19181,19211,19231,19237,19249,19259,19301,19333,19379,19387,19421,19433,19463,19469,19471,19477,19483,19489,19553,19571,19577,19583,19597,19603,19609,19661]
private lemma smOK_21 : smBlk_21.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_21 : ∀ p ∈ smBlk_21, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_21 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_22 : List ℕ := [19681,19697,19709,19717,19739,19759,19793,19801,19813,19843,19913,19937,19949,19963,19979,20021,20051,20063,20071,20089,20107,20161,20173,20177,20183,20219,20261,20323,20327,20347,20359,20393,20411,20431,20443,20479,20521,20533,20543,20549,20563,20599,20641,20707,20719,20753,20771,20773,20789,20807]
private lemma smOK_22 : smBlk_22.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_22 : ∀ p ∈ smBlk_22, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_22 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_23 : List ℕ := [20809,20873,20897,20903,20929,20959,20981,21001,21011,21013,21017,21023,21031,21059,21101,21121,21143,21149,21157,21163,21169,21179,21187,21221,21269,21277,21283,21319,21341,21377,21383,21397,21407,21419,21481,21491,21503,21529,21559,21601,21617,21649,21701,21737,21751,21757,21787,21841,21863,21961]
private lemma smOK_23 : smBlk_23.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_23 : ∀ p ∈ smBlk_23, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_23 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_24 : List ℕ := [21977,21991,21997,22003,22027,22039,22073,22093,22109,22123,22129,22193,22229,22247,22259,22279,22343,22349,22369,22433,22441,22453,22469,22483,22541,22571,22573,22619,22639,22691,22697,22709,22717,22727,22739,22811,22817,22859,22901,22921,22937,22943,22963,23021,23041,23053,23063,23087,23099,23189]
private lemma smOK_24 : smBlk_24.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_24 : ∀ p ∈ smBlk_24, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_24 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_25 : List ℕ := [23197,23203,23209,23227,23291,23297,23311,23327,23417,23459,23531,23537,23549,23557,23567,23599,23633,23663,23669,23677,23687,23689,23719,23753,23761,23773,23789,23819,23827,23873,23893,23909,23981,23993,24001,24023,24029,24043,24049,24113,24137,24151,24169,24179,24251,24371,24391,24419,24439,24481]
private lemma smOK_25 : smBlk_25.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_25 : ∀ p ∈ smBlk_25, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_25 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_26 : List ℕ := [24509,24527,24547,24593,24659,24733,24749,24763,24851,24877,24907,24919,24953,24989,25073,25097,25111,25117,25127,25229,25237,25243,25301,25321,25343,25349,25357,25367,25457,25469,25471,25541,25561,25577,25583,25589,25603,25609,25639,25703,25717,25793,25801,25849,25913,25933,25943,25951,25969,25999]
private lemma smOK_26 : smBlk_26.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_26 : ∀ p ∈ smBlk_26, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_26 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_27 : List ℕ := [26021,26041,26053,26083,26099,26153,26161,26177,26189,26203,26209,26227,26261,26293,26297,26309,26317,26339,26417,26437,26449,26459,26479,26501,26513,26557,26633,26641,26669,26699,26777,26861,26881,26893,26927,26981,26993,27017,27031,27043,27067,27179,27253,27277,27283,27299,27361,27397,27407,27409]
private lemma smOK_27 : smBlk_27.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_27 : ∀ p ∈ smBlk_27, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_27 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def smBlk_28 : List ℕ := [27509,27527,27529,27581,27617,27631,27647,27701,27733,27737,27743,27749,27751,27763,27767,27779,27799,27883]
private lemma smOK_28 : smBlk_28.all (fun p => decide (p < 27889) && isPrimeSmall p) = true := by decide +kernel
private lemma smPr_28 : ∀ p ∈ smBlk_28, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp smOK_28 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrimeSmall_sound h.1 h.2
private def bgBlk_0 : List ℕ := [28019,28027,28111,28201,28279,28349,28351,28499,28591,28619,28627,28711,28723,28729,28759,28813,28837,28859,28879,28921,28949,29033,29173,29191,29207,29297,29339,29401,29429,29599,29741,29761,29803,29881,29927,29959,30013,30113,30133,30539,30637,30643,30763,30853,31123,31139,31159,31231,31259,31321]
private def bgCert_0 : List PockCert := [.pk 28019 2 2 [(.sm 14009,1,9340)],.pk 28027 162 2 [(.sm 173,1,6270)],.pk 28111 30 2 [(.sm 937,1,22000)],.pk 28201 24 2 [(.sm 5,2,4357),(.sm 47,1,4886)],.pk 28279 18 2 [(.sm 1571,1,6199)],.pk 28349 76 2 [(.sm 373,1,18706)],.pk 28351 14 5 [(.sm 3,4,12200),(.sm 5,2,15236)],.pk 28499 2 2 [(.sm 14249,1,9500)],.pk 28591 30 2 [(.sm 953,1,6026)],.pk 28619 82 2 [(.sm 349,1,27687)],.pk 28627 78 2 [(.sm 367,1,13590)],.pk 28711 90 2 [(.sm 11,1,8187),(.sm 29,1,22441)],.pk 28723 6 2 [(.sm 4787,1,17325)],.pk 28729 56 2 [(.sm 3,3,11884),(.sm 19,1,13267)],.pk 28759 6 2 [(.sm 4793,1,913)],.pk 28813 12 2 [(.sm 7,4,11798)],.pk 28837 4 2 [(.sm 3,4,25943),(.sm 89,1,25436)],.pk 28859 94 2 [(.sm 307,1,24695)],.pk 28879 6 2 [(.sm 4813,1,2292)],.pk 28921 120 2 [(.sm 241,1,10220)],.pk 28949 4 2 [(.sm 7237,1,1930)],.pk 29033 152 2 [(.sm 191,1,26028)],.pk 29173 132 2 [(.sm 13,1,13403),(.sm 17,1,3245)],.pk 29191 30 3 [(.sm 7,1,18896),(.sm 139,1,8494)],.pk 29207 34 2 [(.sm 859,1,846)],.pk 29297 16 2 [(.sm 1831,1,19302)],.pk 29339 2 2 [(.sm 14669,1,9780)],.pk 29401 24 2 [(.sm 5,2,15035),(.sm 7,2,7843)],.pk 29429 28 2 [(.sm 1051,1,19846)],.pk 29599 6 2 [(.sm 4933,1,10806)],.pk 29741 20 2 [(.sm 1487,1,17358)],.pk 29761 15 11 [(.sm 2,6,14880),(.sm 31,1,12213)],.pk 29803 6 2 [(.sm 4967,1,22234)],.pk 29881 40 2 [(.sm 3,2,5575),(.sm 83,1,24574)],.pk 29927 26 2 [(.sm 1151,1,22078)],.pk 29959 6 2 [(.sm 4993,1,23777)],.pk 30013 12 2 [(.sm 41,1,954),(.sm 61,1,13392)],.pk 30113 32 2 [(.sm 941,1,9205)],.pk 30133 124 3 [(.sm 3,5,10366)],.pk 30539 2 2 [(.sm 15269,1,10180)],.pk 30637 36 2 [(.sm 23,1,6031),(.sm 37,1,1159)],.pk 30643 6 2 [(.sm 5107,1,2432)],.pk 30763 18 2 [(.sm 1709,1,1544)],.pk 30853 36 2 [(.sm 857,1,29824)],.pk 31123 126 2 [(.sm 13,1,12339),(.sm 19,1,4095)],.pk 31139 2 2 [(.sm 15569,1,10380)],.pk 31159 54 2 [(.sm 577,1,8860)],.pk 31231 90 2 [(.sm 347,1,23074)],.pk 31259 2 2 [(.sm 15629,1,10420)],.pk 31321 40 2 [(.sm 3,3,18100),(.sm 29,1,15585)]]
private lemma bgOK_0 : checkPockMatch bgCert_0 bgBlk_0 = true := by decide +kernel
private lemma bgPr_0 : ∀ p ∈ bgBlk_0, p.Prime := checkPockMatch_prime _ _ bgOK_0
private def bgBlk_1 : List ℕ := [31357,31387,31541,31817,31859,31963,32083,32099,32189,32191,32203,32261,32309,32323,32381,32429,32533,32537,32621,32719,32789,32803,32909,32993,33013,33029,33049,33149,33151,33461,33493,33529,33617,33721,33767,33889,34061,34213,34217,34301,34313,34337,34369,34469,34589,34693,34729,34781,34849,34963]
private def bgCert_1 : List PockCert := [.pk 31357 36 2 [(.sm 13,1,17573),(.sm 67,1,26787)],.pk 31387 6 2 [(.sm 5231,1,14448)],.pk 31541 20 2 [(.sm 19,1,5169),(.sm 83,1,273)],.pk 31817 8 3 [(.sm 41,1,10425),(.sm 97,1,9599)],.pk 31859 34 2 [(.sm 937,1,23138)],.pk 31963 42 2 [(.sm 761,1,15195)],.pk 32083 6 2 [(.sm 5347,1,30046)],.pk 32099 22 2 [(.sm 1459,1,15255)],.pk 32189 52 2 [(.sm 619,1,14521)],.pk 32191 30 2 [(.sm 29,1,1510),(.sm 37,1,6951)],.pk 32203 18 2 [(.sm 1789,1,7853)],.pk 32261 20 2 [(.sm 1613,1,2267)],.pk 32309 164 2 [(.sm 197,1,13229)],.pk 32323 6 2 [(.sm 5387,1,24114)],.pk 32381 20 2 [(.sm 1619,1,8917)],.pk 32429 4 3 [(.sm 11,2,3535),(.sm 67,1,22949)],.pk 32533 12 2 [(.sm 2711,1,18058)],.pk 32537 8 2 [(.sm 7,2,18915),(.sm 83,1,16620)],.pk 32621 140 2 [(.sm 233,1,9993)],.pk 32719 42 2 [(.sm 19,1,6346),(.sm 41,1,7418)],.pk 32789 28 2 [(.sm 1171,1,14031)],.pk 32803 42 2 [(.sm 11,1,17708),(.sm 71,1,1859)],.pk 32909 76 2 [(.sm 433,1,31251)],.pk 32993 32 2 [(.sm 1031,1,25415)],.pk 33013 28 5 [(.sm 3,2,27203),(.sm 131,1,22138)],.pk 33029 92 2 [(.sm 359,1,15498)],.pk 33049 136 3 [(.sm 3,5,18950)],.pk 33149 4 2 [(.sm 8287,1,2210)],.pk 33151 78 2 [(.sm 5,2,7229),(.sm 17,1,30000)],.pk 33461 140 2 [(.sm 239,1,5608)],.pk 33493 12 2 [(.sm 2791,1,15033)],.pk 33529 24 2 [(.sm 11,1,18123),(.sm 127,1,4754)],.pk 33617 176 2 [(.sm 191,1,31902)],.pk 33721 120 2 [(.sm 281,1,23575)],.pk 33767 2 2 [(.sm 16883,1,11256)],.pk 33889 96 2 [(.sm 353,1,13197)],.pk 34061 20 2 [(.sm 13,1,13609),(.sm 131,1,30258)],.pk 34213 12 2 [(.sm 2851,1,17236)],.pk 34217 56 2 [(.sm 13,1,5144),(.sm 47,1,33166)],.pk 34301 100 2 [(.sm 7,3,26955)],.pk 34313 8 2 [(.sm 4289,1,19915)],.pk 34337 29 3 [(.sm 2,5,17168),(.sm 37,1,29934)],.pk 34369 3 7 [(.sm 2,6,17184),(.sm 179,1,31121)],.pk 34469 28 2 [(.sm 1231,1,15036)],.pk 34589 4 2 [(.sm 8647,1,2306)],.pk 34693 12 2 [(.sm 7,2,7939),(.sm 59,1,28053)],.pk 34729 24 2 [(.sm 1447,1,6291)],.pk 34781 20 2 [(.sm 37,1,34715),(.sm 47,1,12668)],.pk 34849 9 7 [(.sm 2,5,17424),(.sm 11,2,18308)],.pk 34963 6 2 [(.sm 5827,1,17759)]]
private lemma bgOK_1 : checkPockMatch bgCert_1 bgBlk_1 = true := by decide +kernel
private lemma bgPr_1 : ∀ p ∈ bgBlk_1, p.Prime := checkPockMatch_prime _ _ bgOK_1
private def bgBlk_2 : List ℕ := [35083,35089,35281,35327,35447,35569,35803,35923,35993,36241,36299,36341,36353,36373,36493,36629,36643,36713,36749,36821,36871,36899,36973,37123,37243,37337,37363,37589,37717,37781,37951,37963,37967,38083,38177,38219,38327,38393,38501,38653,38707,38791,38803,38839,38861,38923,38959,39047,39079,39133]
private def bgCert_2 : List PockCert := [.pk 35083 18 2 [(.sm 1949,1,28027)],.pk 35089 48 2 [(.sm 17,1,22221),(.sm 43,1,8728)],.pk 35281 45 17 [(.sm 2,4,17640),(.sm 7,2,23167)],.pk 35327 34 2 [(.sm 1039,1,8142)],.pk 35447 74 2 [(.sm 479,1,15047)],.pk 35569 117 11 [(.sm 2,4,17784),(.sm 19,1,15010)],.pk 35803 26 7 [(.sm 3,4,16334),(.sm 17,1,20146)],.pk 35923 6 2 [(.sm 5987,1,16536)],.pk 35993 88 2 [(.sm 409,1,3065)],.pk 36241 15 11 [(.sm 2,4,18120),(.sm 151,1,6305)],.pk 36299 2 2 [(.sm 18149,1,12100)],.pk 36341 20 2 [(.sm 23,1,18641),(.sm 79,1,15283)],.pk 36353 71 3 [(.sm 2,9,18176)],.pk 36373 84 2 [(.sm 433,1,14939)],.pk 36493 12 2 [(.sm 3041,1,19053)],.pk 36629 4 2 [(.sm 9157,1,2442)],.pk 36643 186 2 [(.sm 197,1,16781)],.pk 36713 104 2 [(.sm 353,1,24987)],.pk 36749 4 2 [(.sm 9187,1,2450)],.pk 36821 140 2 [(.sm 263,1,4332)],.pk 36871 30 2 [(.sm 1229,1,33721)],.pk 36899 38 2 [(.sm 971,1,35416)],.pk 36973 36 2 [(.sm 13,1,34098),(.sm 79,1,29467)],.pk 37123 138 2 [(.sm 269,1,13497)],.pk 37243 18 2 [(.sm 2069,1,13611)],.pk 37337 104 2 [(.sm 359,1,7797)],.pk 37363 78 2 [(.sm 479,1,27272)],.pk 37589 4 2 [(.sm 9397,1,2506)],.pk 37717 84 2 [(.sm 449,1,17006)],.pk 37781 20 2 [(.sm 1889,1,24629)],.pk 37951 66 2 [(.sm 5,2,30454),(.sm 23,1,26340)],.pk 37963 38 2 [(.sm 3,3,25480),(.sm 37,1,37418)],.pk 37967 82 2 [(.sm 463,1,30797)],.pk 38083 66 2 [(.sm 577,1,5978)],.pk 38177 32 2 [(.sm 1193,1,22098)],.pk 38219 194 2 [(.sm 197,1,9446)],.pk 38327 2 2 [(.sm 19163,1,12776)],.pk 38393 8 2 [(.sm 4799,1,22283)],.pk 38501 28 2 [(.sm 5,3,38233),(.sm 11,1,15826)],.pk 38653 12 2 [(.sm 3221,1,33773)],.pk 38707 6 2 [(.sm 6451,1,3072)],.pk 38791 90 2 [(.sm 431,1,2233)],.pk 38803 174 2 [(.sm 223,1,4841)],.pk 38839 6 2 [(.sm 6473,1,1233)],.pk 38861 20 2 [(.sm 29,1,30780),(.sm 67,1,5766)],.pk 38923 78 2 [(.sm 499,1,22)],.pk 38959 6 2 [(.sm 43,1,4242),(.sm 151,1,29559)],.pk 39047 14 2 [(.sm 2789,1,16841)],.pk 39079 18 2 [(.sm 13,1,19630),(.sm 167,1,15531)],.pk 39133 36 2 [(.sm 1087,1,6171)]]
private lemma bgOK_2 : checkPockMatch bgCert_2 bgBlk_2 = true := by decide +kernel
private lemma bgPr_2 : ∀ p ∈ bgBlk_2, p.Prime := checkPockMatch_prime _ _ bgOK_2
private def bgBlk_3 : List ℕ := [39241,39341,39373,39419,39509,39679,39733,39821,39869,39887,40123,40471,40577,40639,40693,40813,40949,41057,41227,41381,41443,41549,41579,41761,41897,42221,42283,42373,42407,42643,42701,42737,42767,42953,43093,43399,43541,43793,43867,44071,44203,44293,44417,44533,44563,44687,44773,44777,44819,44839]
private def bgCert_3 : List PockCert := [.pk 39241 40 3 [(.sm 3,2,29978),(.sm 109,1,32340)],.pk 39341 140 2 [(.sm 281,1,17674)],.pk 39373 12 2 [(.sm 17,1,27977),(.sm 193,1,19673)],.pk 39419 2 2 [(.sm 19709,1,13140)],.pk 39509 28 3 [(.sm 17,1,29831),(.sm 83,1,33601)],.pk 39679 102 2 [(.sm 389,1,28967)],.pk 39733 84 2 [(.sm 11,1,30558),(.sm 43,1,9523)],.pk 39821 20 2 [(.sm 11,1,27626),(.sm 181,1,20753)],.pk 39869 4 2 [(.sm 9967,1,2658)],.pk 39887 22 2 [(.sm 7,2,2494),(.sm 37,1,22171)],.pk 40123 54 2 [(.sm 743,1,16875)],.pk 40471 30 2 [(.sm 19,1,12792),(.sm 71,1,8007)],.pk 40577 128 2 [(.sm 317,1,21177)],.pk 40639 78 2 [(.sm 521,1,40574)],.pk 40693 12 2 [(.sm 3391,1,19159)],.pk 40813 12 2 [(.sm 19,1,24292),(.sm 179,1,30467)],.pk 40949 116 2 [(.sm 353,1,10654)],.pk 41057 32 2 [(.sm 1283,1,11196)],.pk 41227 6 2 [(.sm 6871,1,3272)],.pk 41381 20 2 [(.sm 2069,1,6565)],.pk 41443 6 2 [(.sm 6907,1,15130)],.pk 41549 52 2 [(.sm 17,1,15309),(.sm 47,1,6250)],.pk 41579 2 2 [(.sm 20789,1,13860)],.pk 41761 45 7 [(.sm 2,5,20880),(.sm 29,1,14771)],.pk 41897 8 2 [(.sm 5237,1,33189)],.pk 42221 20 2 [(.sm 2111,1,12642)],.pk 42283 58 2 [(.sm 3,6,30448)],.pk 42373 36 3 [(.sm 11,1,24162),(.sm 107,1,30709)],.pk 42407 182 2 [(.sm 233,1,11308)],.pk 42643 18 2 [(.sm 23,1,21490),(.sm 103,1,29400)],.pk 42701 28 3 [(.sm 5,2,17),(.sm 61,1,4203)],.pk 42737 16 2 [(.sm 2671,1,6353)],.pk 42767 2 2 [(.sm 21383,1,14256)],.pk 42953 56 2 [(.sm 13,1,29488),(.sm 59,1,8885)],.pk 43093 28 3 [(.sm 3,4,26686),(.sm 19,1,994)],.pk 43399 18 2 [(.sm 2411,1,8387)],.pk 43541 140 2 [(.sm 311,1,32054)],.pk 43793 112 2 [(.sm 17,1,13604),(.sm 23,1,18710)],.pk 43867 18 2 [(.sm 2437,1,42790)],.pk 44071 30 2 [(.sm 13,1,27123),(.sm 113,1,683)],.pk 44203 6 2 [(.sm 53,1,33163),(.sm 139,1,40742)],.pk 44293 12 2 [(.sm 3691,1,18907)],.pk 44417 128 2 [(.sm 347,1,35314)],.pk 44533 36 2 [(.sm 1237,1,8798)],.pk 44563 42 2 [(.sm 1061,1,41592)],.pk 44687 2 2 [(.sm 22343,1,14896)],.pk 44773 84 3 [(.sm 13,1,35136),(.sm 41,1,12085)],.pk 44777 8 2 [(.sm 29,1,22455),(.sm 193,1,25886)],.pk 44819 2 2 [(.sm 22409,1,14940)],.pk 44839 18 2 [(.sm 47,1,12505),(.sm 53,1,41717)]]
private lemma bgOK_3 : checkPockMatch bgCert_3 bgBlk_3 = true := by decide +kernel
private lemma bgPr_3 : ∀ p ∈ bgBlk_3, p.Prime := checkPockMatch_prime _ _ bgOK_3
private def bgBlk_4 : List ℕ := [45013,45121,45361,45389,45631,45659,45779,45833,45887,45989,46093,46279,46337,46349,46499,46589,46591,46619,46829,46831,47189,47339,47521,47563,47599,47653,47741,47911,48187,48473,48523,48647,48767,48779,48869,48871,48907,49003,49109,49333,49363,49433,49681,49697,49747,49801,50021,50789,51059,51283]
private def bgCert_4 : List PockCert := [.pk 45013 12 2 [(.sm 11,2,20952),(.sm 31,1,27096)],.pk 45121 15 7 [(.sm 2,6,22560),(.sm 47,1,15635)],.pk 45361 35 11 [(.sm 2,4,22680),(.sm 3,4,36782)],.pk 45389 28 2 [(.sm 1621,1,35958)],.pk 45631 10 2 [(.sm 3,3,27580),(.sm 13,2,19006)],.pk 45659 74 2 [(.sm 617,1,32074)],.pk 45779 94 2 [(.sm 487,1,26685)],.pk 45833 136 2 [(.sm 337,1,35561)],.pk 45887 2 2 [(.sm 22943,1,15296)],.pk 45989 4 2 [(.sm 11497,1,3066)],.pk 46093 12 2 [(.sm 23,1,21239),(.sm 167,1,4416)],.pk 46279 54 2 [(.sm 857,1,40812)],.pk 46337 181 3 [(.sm 2,8,23168)],.pk 46349 4 2 [(.sm 11587,1,3090)],.pk 46499 134 2 [(.sm 347,1,26546)],.pk 46589 76 2 [(.sm 613,1,30251)],.pk 46591 30 2 [(.sm 1553,1,26895)],.pk 46619 22 3 [(.sm 13,1,30147),(.sm 163,1,26590)],.pk 46829 92 2 [(.sm 509,1,18183)],.pk 46831 210 2 [(.sm 223,1,38229)],.pk 47189 188 2 [(.sm 251,1,43546)],.pk 47339 2 2 [(.sm 23669,1,15780)],.pk 47521 55 17 [(.sm 2,5,23760),(.sm 3,3,23103)],.pk 47563 6 2 [(.sm 7927,1,24159)],.pk 47599 6 2 [(.sm 7933,1,37777)],.pk 47653 132 2 [(.sm 19,2,29409)],.pk 47741 140 2 [(.sm 11,1,44953),(.sm 31,1,5028)],.pk 47911 30 2 [(.sm 1597,1,18333)],.pk 48187 18 2 [(.sm 2677,1,14153)],.pk 48473 8 2 [(.sm 73,1,31894),(.sm 83,1,25242)],.pk 48523 6 2 [(.sm 8087,1,22336)],.pk 48647 26 2 [(.sm 1871,1,16315)],.pk 48767 74 2 [(.sm 659,1,21334)],.pk 48779 2 2 [(.sm 29,3,40090)],.pk 48869 76 2 [(.sm 643,1,26996)],.pk 48871 10 2 [(.sm 3,3,21100),(.sm 181,1,12472)],.pk 48907 198 2 [(.sm 13,1,12625),(.sm 19,1,31459)],.pk 49003 6 2 [(.sm 8167,1,17890)],.pk 49109 4 2 [(.sm 12277,1,3274)],.pk 49333 12 2 [(.sm 4111,1,5879)],.pk 49363 114 2 [(.sm 433,1,34275)],.pk 49433 8 2 [(.sm 37,1,21824),(.sm 167,1,26824)],.pk 49681 80 3 [(.sm 3,3,35643),(.sm 23,1,41409)],.pk 49697 32 2 [(.sm 1553,1,8938)],.pk 49747 6 2 [(.sm 8291,1,8686)],.pk 49801 24 2 [(.sm 5,2,4986),(.sm 83,1,38639)],.pk 50021 20 2 [(.sm 41,1,12159),(.sm 61,1,42153)],.pk 50789 4 2 [(.sm 12697,1,3386)],.pk 51059 98 2 [(.sm 521,1,50084)],.pk 51283 126 2 [(.sm 11,1,34777),(.sm 37,1,25398)]]
private lemma bgOK_4 : checkPockMatch bgCert_4 bgBlk_4 = true := by decide +kernel
private lemma bgPr_4 : ∀ p ∈ bgBlk_4, p.Prime := checkPockMatch_prime _ _ bgOK_4
private def bgBlk_5 : List ℕ := [51341,51439,51511,51539,51899,51941,52081,52313,52561,52639,52879,52951,52967,53239,53327,53773,53923,53959,54013,54059,54101,54121,54151,54713,54751,54779,54941,54973,55061,55213,55333,55541,55673,55793,56239,56533,56633,56773,56873,56893,56923,57047,57179,57271,57283,57679,57713,57751,57899,57973]
private def bgCert_5 : List PockCert := [.pk 51341 20 2 [(.sm 17,1,5292),(.sm 151,1,29400)],.pk 51439 6 2 [(.sm 8573,1,1633)],.pk 51511 30 2 [(.sm 17,1,35642),(.sm 101,1,12434)],.pk 51539 146 2 [(.sm 353,1,31295)],.pk 51899 154 2 [(.sm 337,1,11400)],.pk 51941 20 3 [(.sm 7,2,26575),(.sm 53,1,38910)],.pk 52081 105 17 [(.sm 2,4,26040),(.sm 31,1,36282)],.pk 52313 104 2 [(.sm 503,1,22515)],.pk 52561 45 7 [(.sm 2,4,26280),(.sm 73,1,9717)],.pk 52639 186 2 [(.sm 283,1,11329)],.pk 52879 42 2 [(.sm 1259,1,23928)],.pk 52951 150 2 [(.sm 353,1,47017)],.pk 52967 142 2 [(.sm 373,1,23611)],.pk 53239 114 2 [(.sm 467,1,25812)],.pk 53327 182 2 [(.sm 293,1,30077)],.pk 53773 12 2 [(.sm 4481,1,13893)],.pk 53923 66 2 [(.sm 19,1,11629),(.sm 43,1,26399)],.pk 53959 102 2 [(.sm 23,2,50053)],.pk 54013 84 2 [(.sm 643,1,3352)],.pk 54059 2 2 [(.sm 151,1,34399),(.sm 179,1,9039)],.pk 54101 100 2 [(.sm 541,1,30459)],.pk 54121 120 2 [(.sm 11,1,13741),(.sm 41,1,29498)],.pk 54151 150 2 [(.sm 19,2,44438)],.pk 54713 56 2 [(.sm 977,1,5047)],.pk 54751 6 2 [(.sm 5,3,10212),(.sm 73,1,5304)],.pk 54779 122 2 [(.sm 449,1,4463)],.pk 54941 20 2 [(.sm 41,1,4226),(.sm 67,1,41638)],.pk 54973 108 2 [(.sm 509,1,7098)],.pk 55061 20 2 [(.sm 2753,1,10643)],.pk 55213 12 2 [(.sm 43,1,29985),(.sm 107,1,39375)],.pk 55333 36 2 [(.sm 29,1,45525),(.sm 53,1,45976)],.pk 55541 20 2 [(.sm 2777,1,46900)],.pk 55673 8 2 [(.sm 6959,1,9388)],.pk 55793 176 2 [(.sm 317,1,10882)],.pk 56239 42 2 [(.sm 13,1,49268),(.sm 103,1,35963)],.pk 56533 84 2 [(.sm 673,1,56250)],.pk 56633 8 2 [(.sm 7079,1,29538)],.pk 56773 36 2 [(.sm 19,1,13451),(.sm 83,1,28737)],.pk 56873 8 2 [(.sm 7109,1,49736)],.pk 56893 132 2 [(.sm 431,1,6500)],.pk 56923 6 2 [(.sm 53,1,27362),(.sm 179,1,5942)],.pk 57047 22 2 [(.sm 2593,1,48142)],.pk 57179 22 2 [(.sm 23,1,24259),(.sm 113,1,35236)],.pk 57271 30 2 [(.sm 23,1,5995),(.sm 83,1,23004)],.pk 57283 6 2 [(.sm 9547,1,53646)],.pk 57679 6 2 [(.sm 9613,1,45777)],.pk 57713 16 2 [(.sm 3607,1,9245)],.pk 57751 42 2 [(.sm 5,3,55115),(.sm 11,1,10276)],.pk 57899 1 2 [(.sm 2,1,28949),(.pk 28949 4 2 [(.sm 7237,1,1930)],1,19300)],.pk 57973 12 2 [(.sm 4831,1,29843)]]
private lemma bgOK_5 : checkPockMatch bgCert_5 bgBlk_5 = true := by decide +kernel
private lemma bgPr_5 : ∀ p ∈ bgBlk_5, p.Prime := checkPockMatch_prime _ _ bgOK_5
private def bgBlk_6 : List ℕ := [58243,58313,58453,58967,59083,59273,59393,59443,59753,60013,60133,60353,60631,60659,60763,60779,60919,61363,61487,61553,61603,61723,62099,62533,62563,62633,62753,62773,62861,63031,63419,63473,64279,64301,64453,64483,64553,64591,64693,65173,65323,65447,65761,65881,65993,66221,66733,66853,66883,67003]
private def bgCert_6 : List PockCert := [.pk 58243 102 2 [(.sm 571,1,51599)],.pk 58313 8 2 [(.sm 37,1,40615),(.sm 197,1,51308)],.pk 58453 12 2 [(.sm 4871,1,31803)],.pk 58967 1 5 [(.sm 2,1,29483),(.pk 29483 2 2 [(.sm 14741,1,9828)],1,2457)],.pk 59083 6 2 [(.sm 43,1,35908),(.sm 229,1,55625)],.pk 59273 8 2 [(.sm 31,1,55960),(.sm 239,1,49574)],.pk 59393 29 3 [(.sm 2,11,29696)],.pk 59443 6 2 [(.sm 9907,1,47177)],.pk 59753 56 3 [(.sm 11,1,18656),(.sm 97,1,41713)],.pk 60013 36 2 [(.sm 1667,1,8307)],.pk 60133 12 2 [(.sm 5011,1,57387)],.pk 60353 23 3 [(.sm 2,6,30176),(.sm 41,1,44372)],.pk 60631 30 2 [(.sm 43,1,22910),(.sm 47,1,11819)],.pk 60659 26 2 [(.sm 2333,1,9310)],.pk 60763 78 2 [(.sm 19,1,18681),(.sm 41,1,10690)],.pk 60779 1 2 [(.sm 2,1,30389),(.pk 30389 4 2 [(.sm 71,1,12019),(.sm 107,1,24531)],1,20260)],.pk 60919 66 2 [(.sm 13,1,48125),(.sm 71,1,29729)],.pk 61363 126 2 [(.sm 487,1,14615)],.pk 61487 142 2 [(.sm 433,1,28758)],.pk 61553 16 2 [(.sm 3847,1,52943)],.pk 61603 6 2 [(.sm 10267,1,22490)],.pk 61723 2 5 [(.sm 3,5,61343),(.sm 127,1,44579)],.pk 62099 122 2 [(.sm 509,1,56189)],.pk 62533 4 2 [(.sm 3,4,59119),(.sm 193,1,52782)],.pk 62563 6 2 [(.sm 10427,1,46674)],.pk 62633 8 2 [(.sm 7829,1,40036)],.pk 62753 32 2 [(.sm 37,1,32356),(.sm 53,1,22289)],.pk 62773 12 2 [(.sm 5231,1,54158)],.pk 62861 140 2 [(.sm 449,1,16663)],.pk 63031 30 2 [(.sm 11,1,35531),(.sm 191,1,13646)],.pk 63419 74 2 [(.sm 857,1,38974)],.pk 63473 16 2 [(.sm 3967,1,33645)],.pk 64279 18 2 [(.sm 3571,1,50188)],.pk 64301 100 2 [(.sm 643,1,46048)],.pk 64453 12 2 [(.sm 41,1,55245),(.sm 131,1,46890)],.pk 64483 66 2 [(.sm 977,1,13624)],.pk 64553 8 2 [(.sm 8069,1,52655)],.pk 64591 30 2 [(.sm 2153,1,9511)],.pk 64693 108 2 [(.sm 599,1,57794)],.pk 65173 12 2 [(.sm 5431,1,32117)],.pk 65323 18 2 [(.sm 19,1,18048),(.sm 191,1,32029)],.pk 65447 86 2 [(.sm 761,1,1304)],.pk 65761 15 7 [(.sm 2,5,32880),(.sm 137,1,8630)],.pk 65881 40 2 [(.sm 3,3,17731),(.sm 61,1,22676)],.pk 65993 8 3 [(.sm 73,1,48511),(.sm 113,1,47138)],.pk 66221 140 2 [(.sm 11,1,28813),(.sm 43,1,24862)],.pk 66733 12 2 [(.sm 67,1,17677),(.sm 83,1,42695)],.pk 66853 108 2 [(.sm 619,1,47444)],.pk 66883 6 2 [(.sm 71,1,28795),(.sm 157,1,10968)],.pk 67003 78 2 [(.sm 859,1,40731)]]
private lemma bgOK_6 : checkPockMatch bgCert_6 bgBlk_6 = true := by decide +kernel
private lemma bgPr_6 : ∀ p ∈ bgBlk_6, p.Prime := checkPockMatch_prime _ _ bgOK_6
private def bgBlk_7 : List ℕ := [67421,67453,67843,67967,68053,68261,68311,68447,68501,68521,68699,68993,69539,69763,69821,69899,69941,70003,70061,70573,70843,70951,70979,71443,71563,71699,72031,72101,72221,72353,72493,72613,72643,72647,72763,72953,73379,73453,73483,73553,73673,73951,74021,74203,74219,74311,74323,74861,74873,74923]
private def bgCert_7 : List PockCert := [.pk 67421 20 2 [(.sm 3371,1,60507)],.pk 67453 84 2 [(.sm 11,1,63402),(.sm 73,1,45220)],.pk 67843 18 2 [(.sm 3769,1,45459)],.pk 67967 34 2 [(.sm 1999,1,39177)],.pk 68053 12 2 [(.sm 53,1,45563),(.sm 107,1,61610)],.pk 68261 20 2 [(.sm 3413,1,6696)],.pk 68311 110 3 [(.sm 3,3,57725),(.sm 23,1,37089)],.pk 68447 14 2 [(.sm 4889,1,45013)],.pk 68501 4 3 [(.sm 5,3,35990),(.sm 137,1,14307)],.pk 68521 120 2 [(.sm 571,1,36400)],.pk 68699 98 2 [(.sm 701,1,25438)],.pk 68993 11 3 [(.sm 2,7,34496),(.sm 7,2,26197)],.pk 69539 14 2 [(.sm 4967,1,17042)],.pk 69763 42 2 [(.sm 11,1,41647),(.sm 151,1,30082)],.pk 69821 20 2 [(.sm 3491,1,50925)],.pk 69899 1 2 [(.sm 2,1,34949),(.pk 34949 4 2 [(.sm 8737,1,2330)],1,23300)],.pk 69941 260 2 [(.sm 269,1,12105)],.pk 70003 18 2 [(.sm 3889,1,31556)],.pk 70061 20 2 [(.sm 31,1,13375),(.sm 113,1,28452)],.pk 70573 12 2 [(.sm 5881,1,3757)],.pk 70843 6 2 [(.sm 11807,1,2249)],.pk 70951 66 2 [(.sm 5,2,59974),(.sm 43,1,26957)],.pk 70979 46 2 [(.sm 1543,1,29290)],.pk 71443 98 5 [(.sm 3,6,10394)],.pk 71563 6 2 [(.sm 11927,1,43165)],.pk 71699 22 2 [(.sm 3259,1,30786)],.pk 72031 30 2 [(.sm 7,4,61584)],.pk 72101 28 2 [(.sm 5,2,70963),(.sm 103,1,43124)],.pk 72221 20 2 [(.sm 23,1,49995),(.sm 157,1,27605)],.pk 72353 119 3 [(.sm 2,5,36176),(.sm 19,1,14618)],.pk 72493 84 2 [(.sm 863,1,36283)],.pk 72613 36 2 [(.sm 2017,1,69275)],.pk 72643 6 2 [(.sm 12107,1,54194)],.pk 72647 14 2 [(.sm 5189,1,68328)],.pk 72763 6 2 [(.sm 67,1,31300),(.sm 181,1,58403)],.pk 72953 88 2 [(.sm 829,1,9172)],.pk 73379 38 2 [(.sm 1931,1,65199)],.pk 73453 12 2 [(.sm 6121,1,34583)],.pk 73483 222 2 [(.sm 331,1,52799)],.pk 73553 16 2 [(.sm 4597,1,30722)],.pk 73673 8 2 [(.sm 9209,1,16757)],.pk 73951 102 2 [(.sm 5,2,70245),(.sm 29,1,33285)],.pk 74021 20 2 [(.sm 3701,1,42203)],.pk 74203 6 2 [(.sm 83,1,73340),(.sm 149,1,44575)],.pk 74219 86 2 [(.sm 863,1,69900)],.pk 74311 30 2 [(.sm 2477,1,57110)],.pk 74323 18 2 [(.sm 4129,1,1865)],.pk 74861 20 2 [(.sm 19,1,7740),(.sm 197,1,34860)],.pk 74873 8 2 [(.sm 7,2,39136),(.sm 191,1,16533)],.pk 74923 6 2 [(.sm 12487,1,70166)]]
private lemma bgOK_7 : checkPockMatch bgCert_7 bgBlk_7 = true := by decide +kernel
private lemma bgPr_7 : ∀ p ∈ bgBlk_7, p.Prime := checkPockMatch_prime _ _ bgOK_7
private def bgBlk_8 : List ℕ := [75133,75167,75539,75833,75883,76259,76333,77359,77687,77699,78059,78511,78539,79181,79301,79333,79367,79813,79847,79979,80021,80141,80621,80803,80923,81031,81047,81101,81163,81527,81701,81883,81899,81953,82003,82007,82193,82727,83311,83339,83443,83911,83939,84163,84523,85061,85363,85831,86323,86381]
private def bgCert_8 : List PockCert := [.pk 75133 36 2 [(.sm 2087,1,3178)],.pk 75167 26 3 [(.sm 7,2,61031),(.sm 59,1,53466)],.pk 75539 2 2 [(.sm 179,1,29806),(.sm 211,1,29685)],.pk 75833 8 2 [(.sm 9479,1,3866)],.pk 75883 6 2 [(.sm 12647,1,2409)],.pk 76259 182 2 [(.sm 419,1,18664)],.pk 76333 12 2 [(.sm 6361,1,16646)],.pk 77359 6 2 [(.sm 12893,1,46661)],.pk 77687 14 2 [(.sm 31,1,6666),(.sm 179,1,53992)],.pk 77699 106 2 [(.sm 733,1,30833)],.pk 78059 62 2 [(.sm 1259,1,28157)],.pk 78511 30 2 [(.sm 2617,1,29166)],.pk 78539 214 2 [(.sm 367,1,17507)],.pk 79181 20 2 [(.sm 37,1,45181),(.sm 107,1,64103)],.pk 79301 52 2 [(.sm 5,2,15882),(.sm 61,1,75974)],.pk 79333 132 2 [(.sm 601,1,30687)],.pk 79367 14 2 [(.sm 5669,1,3769)],.pk 79813 108 2 [(.sm 739,1,65015)],.pk 79847 26 2 [(.sm 37,1,35730),(.sm 83,1,57688)],.pk 79979 1 2 [(.sm 2,1,39989),(.pk 39989 52 2 [(.sm 769,1,17259)],1,26660)],.pk 80021 20 2 [(.sm 4001,1,35808)],.pk 80141 20 2 [(.sm 4007,1,30775)],.pk 80621 20 2 [(.sm 29,1,72390),(.sm 139,1,3051)],.pk 80803 18 2 [(.sm 67,2,5530)],.pk 80923 6 2 [(.sm 13487,1,2569)],.pk 81031 30 2 [(.sm 37,1,30761),(.sm 73,1,18062)],.pk 81047 98 2 [(.sm 827,1,31930)],.pk 81101 100 2 [(.sm 811,1,30690)],.pk 81163 2 2 [(.sm 3,5,73875),(.sm 167,1,72154)],.pk 81527 1 5 [(.sm 2,1,40763),(.pk 40763 178 2 [(.sm 229,1,20630)],1,3397)],.pk 81701 76 2 [(.sm 5,2,62039),(.sm 43,1,47346)],.pk 81883 18 2 [(.sm 4549,1,35292)],.pk 81899 1 2 [(.sm 2,1,40949),(.pk 40949 116 2 [(.sm 353,1,10654)],1,27300)],.pk 81953 13 3 [(.sm 2,5,40976),(.sm 197,1,11515)],.pk 82003 6 2 [(.sm 79,1,73155),(.sm 173,1,42008)],.pk 82007 262 2 [(.sm 313,1,29922)],.pk 82193 176 2 [(.sm 467,1,10426)],.pk 82727 266 2 [(.sm 311,1,39640)],.pk 83311 30 2 [(.sm 2777,1,48964)],.pk 83339 1 2 [(.sm 2,1,41669),(.pk 41669 44 2 [(.sm 947,1,22100)],1,27780)],.pk 83443 6 2 [(.sm 13907,1,2649)],.pk 83911 30 2 [(.sm 2797,1,68032)],.pk 83939 1 2 [(.sm 2,1,41969),(.pk 41969 16 2 [(.sm 43,1,18608),(.sm 61,1,21743)],1,27980)],.pk 84163 6 2 [(.sm 13,2,16770),(.sm 83,1,43046)],.pk 84523 6 2 [(.sm 14087,1,14758)],.pk 85061 20 2 [(.sm 4253,1,32814)],.pk 85363 246 2 [(.sm 347,1,69570)],.pk 85831 30 2 [(.sm 2861,1,38061)],.pk 86323 6 2 [(.sm 14387,1,39736)],.pk 86381 140 2 [(.sm 617,1,37938)]]
private lemma bgOK_8 : checkPockMatch bgCert_8 bgBlk_8 = true := by decide +kernel
private lemma bgPr_8 : ∀ p ∈ bgBlk_8, p.Prime := checkPockMatch_prime _ _ bgOK_8
private def bgBlk_9 : List ℕ := [86861,87179,87539,88019,88499,88591,89021,89443,90031,90473,90833,91433,91711,91781,92153,92381,92683,92753,92893,92993,93059,93199,93763,93871,94111,94483,94603,94727,95083,95153,95261,95327,95621,95633,95803,95911,95923,96001,96013,96167,96353,96461,96763,97073,97673,97847,98459,98621,98873,98939]
private def bgCert_9 : List PockCert := [.pk 86861 20 2 [(.sm 43,1,77836),(.sm 101,1,4279)],.pk 87179 182 2 [(.sm 479,1,86517)],.pk 87539 22 2 [(.sm 23,1,36863),(.sm 173,1,16599)],.pk 88019 14 2 [(.sm 6287,1,74969)],.pk 88499 1 2 [(.sm 2,1,44249),(.pk 44249 8 2 [(.sm 5531,1,34011)],1,29500)],.pk 88591 30 2 [(.sm 2953,1,14491)],.pk 89021 20 2 [(.sm 4451,1,33207)],.pk 89443 18 2 [(.sm 4969,1,30812)],.pk 90031 30 2 [(.sm 3001,1,27166)],.pk 90473 8 2 [(.sm 43,1,29173),(.sm 263,1,13852)],.pk 90833 112 2 [(.sm 811,1,29992)],.pk 91433 88 2 [(.sm 1039,1,80504)],.pk 91711 90 2 [(.sm 1019,1,25363)],.pk 91781 260 2 [(.sm 353,1,41979)],.pk 92153 8 2 [(.sm 11519,1,4698)],.pk 92381 20 2 [(.sm 31,1,4182),(.sm 149,1,75216)],.pk 92683 18 2 [(.sm 19,1,40299),(.sm 271,1,53459)],.pk 92753 176 2 [(.sm 17,1,15348),(.sm 31,1,43936)],.pk 92893 12 2 [(.sm 7741,1,88651)],.pk 92993 64 2 [(.sm 1453,1,19854)],.pk 93059 14 2 [(.sm 17,2,846),(.sm 23,1,5341)],.pk 93199 294 2 [(.sm 317,1,18430)],.pk 93763 18 2 [(.sm 5209,1,82132)],.pk 93871 70 2 [(.sm 3,2,28114),(.sm 149,1,5772)],.pk 94111 30 2 [(.sm 3137,1,822)],.pk 94483 18 2 [(.sm 29,1,17898),(.sm 181,1,28867)],.pk 94603 6 2 [(.sm 15767,1,16518)],.pk 94727 1 5 [(.sm 2,1,47363),(.pk 47363 14 2 [(.sm 17,1,2416),(.sm 199,1,39771)],1,3947)],.pk 95083 78 2 [(.sm 23,1,23313),(.sm 53,1,88646)],.pk 95153 304 2 [(.sm 313,1,12418)],.pk 95261 220 2 [(.sm 433,1,53014)],.pk 95327 154 2 [(.sm 619,1,58562)],.pk 95621 140 2 [(.sm 683,1,86462)],.pk 95633 16 2 [(.sm 43,1,62558),(.sm 139,1,47994)],.pk 95803 42 2 [(.sm 2281,1,54929)],.pk 95911 30 2 [(.sm 23,1,73561),(.sm 139,1,7593)],.pk 95923 18 2 [(.sm 73,2,39137)],.pk 96001 3 7 [(.sm 2,8,48000),(.sm 5,3,64739)],.pk 96013 28 2 [(.sm 3,3,13934),(.sm 127,1,84021)],.pk 96167 14 2 [(.sm 6869,1,6363)],.pk 96353 32 2 [(.sm 3011,1,78892)],.pk 96461 140 2 [(.sm 13,1,41540),(.sm 53,1,29506)],.pk 96763 6 2 [(.sm 16127,1,58365)],.pk 97073 16 2 [(.sm 6067,1,21949)],.pk 97673 232 2 [(.sm 421,1,29250)],.pk 97847 14 2 [(.sm 29,1,77114),(.sm 241,1,11501)],.pk 98459 38 2 [(.sm 2591,1,46519)],.pk 98621 20 2 [(.sm 4931,1,64905)],.pk 98873 136 2 [(.sm 727,1,83172)],.pk 98939 14 2 [(.sm 37,1,76211),(.sm 191,1,89824)]]
private lemma bgOK_9 : checkPockMatch bgCert_9 bgBlk_9 = true := by decide +kernel
private lemma bgPr_9 : ∀ p ∈ bgBlk_9, p.Prime := checkPockMatch_prime _ _ bgOK_9
private def bgBlk_10 : List ℕ := [100213,100313,100379,100913,101141,101513,101873,102043,102059,102233,102593,103483,103723,103913,103979,104021,104311,104323,104393,104513,104551,105871,105953,106181,106781,106859,107033,107563,108179,108631,108643,109433,110273,110501,110563,110923,111043,111341,111539,112363,112951,113021,113083,113153,113819,114113,114473,114643,114713,114833]
private def bgCert_10 : List PockCert := [.pk 100213 84 2 [(.sm 1193,1,8420)],.pk 100313 8 2 [(.sm 12539,1,5114)],.pk 100379 62 2 [(.sm 1619,1,34419)],.pk 100913 112 2 [(.sm 17,1,86039),(.sm 53,1,35508)],.pk 101141 260 2 [(.sm 389,1,68122)],.pk 101513 8 2 [(.sm 12689,1,52946)],.pk 101873 16 2 [(.sm 6367,1,5150)],.pk 102043 18 2 [(.sm 5669,1,64115)],.pk 102059 22 2 [(.sm 4639,1,69688)],.pk 102233 104 2 [(.sm 983,1,54515)],.pk 102593 7 3 [(.sm 2,6,51296),(.sm 229,1,16245)],.pk 103483 18 2 [(.sm 5749,1,3961)],.pk 103723 6 2 [(.sm 59,1,26402),(.sm 293,1,61488)],.pk 103913 248 2 [(.sm 419,1,55458)],.pk 103979 98 2 [(.sm 1061,1,90954)],.pk 104021 140 2 [(.sm 743,1,80386)],.pk 104311 90 2 [(.sm 19,1,61164),(.sm 61,1,43060)],.pk 104323 6 2 [(.sm 17387,1,62925)],.pk 104393 8 2 [(.sm 13049,1,5322)],.pk 104513 23 3 [(.sm 2,6,52256),(.sm 71,1,28305)],.pk 104551 102 3 [(.sm 5,2,81377),(.sm 41,1,854)],.pk 105871 30 2 [(.sm 3529,1,72498)],.pk 105953 77 3 [(.sm 2,5,52976),(.sm 43,1,77690)],.pk 106181 20 2 [(.sm 5309,1,23635)],.pk 106781 20 2 [(.sm 19,1,26212),(.sm 281,1,3615)],.pk 106859 202 2 [(.sm 23,2,66220)],.pk 107033 136 2 [(.sm 787,1,71494)],.pk 107563 42 2 [(.sm 13,1,68775),(.sm 197,1,4467)],.pk 108179 14 2 [(.sm 7727,1,106066)],.pk 108631 90 2 [(.sm 17,1,20944),(.sm 71,1,74674)],.pk 108643 114 2 [(.sm 953,1,30588)],.pk 109433 8 2 [(.sm 13679,1,89263)],.pk 110273 64 2 [(.sm 1723,1,91077)],.pk 110501 52 2 [(.sm 5,3,28915),(.sm 17,1,83126)],.pk 110563 6 2 [(.sm 18427,1,56159)],.pk 110923 42 2 [(.sm 19,1,79097),(.sm 139,1,71523)],.pk 111043 18 2 [(.sm 31,1,58824),(.sm 199,1,105552)],.pk 111341 20 2 [(.sm 19,1,16669),(.sm 293,1,91368)],.pk 111539 14 2 [(.sm 31,1,86538),(.sm 257,1,13552)],.pk 112363 6 2 [(.sm 61,1,106913),(.sm 307,1,14990)],.pk 112951 18 2 [(.sm 5,2,18865),(.sm 251,1,108851)],.pk 113021 20 2 [(.sm 5651,1,88545)],.pk 113083 282 2 [(.sm 401,1,78529)],.pk 113153 221 3 [(.sm 2,9,56576)],.pk 113819 1 2 [(.sm 2,1,56909),(.pk 56909 164 2 [(.sm 347,1,5415)],1,37940)],.pk 114113 64 2 [(.sm 1783,1,22052)],.pk 114473 328 2 [(.sm 349,1,67402)],.pk 114643 22 2 [(.sm 3,3,4233),(.sm 193,1,104698)],.pk 114713 104 2 [(.sm 1103,1,33672)],.pk 114833 16 2 [(.sm 7177,1,103291)]]
private lemma bgOK_10 : checkPockMatch bgCert_10 bgBlk_10 = true := by decide +kernel
private lemma bgPr_10 : ∀ p ∈ bgBlk_10, p.Prime := checkPockMatch_prime _ _ bgOK_10
private def bgBlk_11 : List ℕ := [114883,115019,115421,115471,116443,116803,117643,117751,117763,118259,118603,118739,118913,119033,119923,120163,120283,120511,120899,121379,121963,122033,122099,122579,122753,122819,123031,123407,124193,124363,124433,124781,125219,125683,125803,126151,126631,127859,127979,128033,128099,128203,128273,128551,128819,129113,130003,130259,130619,130843]
private def bgCert_11 : List PockCert := [.pk 114883 246 2 [(.sm 467,1,60520)],.pk 115019 262 2 [(.sm 439,1,74703)],.pk 115421 20 2 [(.sm 29,1,64592),(.sm 199,1,110837)],.pk 115471 90 2 [(.sm 1283,1,112428)],.pk 116443 18 2 [(.sm 6469,1,33241)],.pk 116803 14 2 [(.sm 3,4,4512),(.sm 103,1,70237)],.pk 117643 42 2 [(.sm 2801,1,36660)],.pk 117751 6 2 [(.sm 5,3,17304),(.sm 157,1,64145)],.pk 117763 114 2 [(.sm 1033,1,33927)],.pk 118259 14 2 [(.sm 8447,1,26210)],.pk 118603 198 2 [(.sm 599,1,97013)],.pk 118739 1 2 [(.sm 2,1,59369),(.pk 59369 8 2 [(.sm 41,1,22039),(.sm 181,1,8949)],1,39580)],.pk 118913 128 2 [(.sm 929,1,15602)],.pk 119033 8 2 [(.sm 14879,1,48080)],.pk 119923 66 2 [(.sm 23,1,116471),(.sm 79,1,331)],.pk 120163 42 2 [(.sm 2861,1,89307)],.pk 120283 6 2 [(.sm 20047,1,112646)],.pk 120511 90 2 [(.sm 13,1,107979),(.sm 103,1,101274)],.pk 120899 1 2 [(.sm 2,1,60449),(.pk 60449 32 2 [(.sm 1889,1,21901)],1,40300)],.pk 121379 1 2 [(.sm 2,1,60689),(.pk 60689 16 2 [(.sm 3793,1,46049)],1,40460)],.pk 121963 6 2 [(.sm 20327,1,73565)],.pk 122033 16 2 [(.sm 29,1,117294),(.sm 263,1,50718)],.pk 122099 82 2 [(.sm 1489,1,25407)],.pk 122579 334 2 [(.sm 367,1,101006)],.pk 122753 7 3 [(.sm 2,7,61376),(.sm 137,1,29063)],.pk 122819 1 2 [(.sm 2,1,61409),(.pk 61409 19 3 [(.sm 2,5,30704),(.sm 101,1,8780)],1,40940)],.pk 123031 90 2 [(.sm 1367,1,87292)],.pk 123407 1 5 [(.sm 2,1,61703),(.pk 61703 1 5 [(.sm 2,1,30851),(.pk 30851 50 2 [(.sm 617,1,12115)],1,2571)],1,5142)],.pk 124193 32 2 [(.sm 3881,1,7522)],.pk 124363 54 2 [(.sm 7,2,73353),(.sm 47,1,79585)],.pk 124433 77 3 [(.sm 2,4,62216),(.sm 101,1,92889)],.pk 124781 340 2 [(.sm 367,1,109881)],.pk 125219 274 2 [(.sm 457,1,84149)],.pk 125683 6 2 [(.sm 20947,1,63839)],.pk 125803 18 2 [(.sm 29,1,401),(.sm 241,1,124650)],.pk 126151 150 2 [(.sm 29,2,104751)],.pk 126631 70 2 [(.sm 3,3,32696),(.sm 67,1,45792)],.pk 127859 1 2 [(.sm 2,1,63929),(.pk 63929 8 2 [(.sm 61,1,17404),(.sm 131,1,59136)],1,42620)],.pk 127979 122 2 [(.sm 1049,1,27363)],.pk 128033 32 2 [(.sm 4001,1,34785)],.pk 128099 38 2 [(.sm 3371,1,18199)],.pk 128203 138 2 [(.sm 929,1,14545)],.pk 128273 16 2 [(.sm 8017,1,6925)],.pk 128551 150 2 [(.sm 857,1,85617)],.pk 128819 58 2 [(.sm 2221,1,118067)],.pk 129113 8 2 [(.sm 16139,1,21772)],.pk 130003 282 2 [(.sm 461,1,125447)],.pk 130259 1 2 [(.sm 2,1,65129),(.pk 65129 56 2 [(.sm 1163,1,58132)],1,43420)],.pk 130619 1 2 [(.sm 2,1,65309),(.pk 65309 116 2 [(.sm 563,1,49986)],1,43540)],.pk 130843 54 2 [(.sm 2423,1,17391)]]
private lemma bgOK_11 : checkPockMatch bgCert_11 bgBlk_11 = true := by decide +kernel
private lemma bgPr_11 : ∀ p ∈ bgBlk_11, p.Prime := checkPockMatch_prime _ _ bgOK_11
private def bgBlk_12 : List ℕ := [130859,131203,131431,132233,132631,132751,133379,133499,133673,133711,133843,134191,134923,135043,135151,136351,136483,136711,137273,137339,137393,137911,138101,138163,138283,139123,139831,140339,141403,142019,142193,142591,142673,143443,143873,144751,144763,145193,145963,146033,146683,147283,148073,148123,148193,148243,148723,149563,149873,149993]
private def bgCert_12 : List PockCert := [.pk 130859 182 2 [(.sm 719,1,109344)],.pk 131203 18 2 [(.sm 37,1,36795),(.sm 197,1,120546)],.pk 131431 30 2 [(.sm 13,1,12123),(.sm 337,1,85266)],.pk 132233 8 2 [(.sm 16529,1,76747)],.pk 132631 30 2 [(.sm 4421,1,27568)],.pk 132751 18 3 [(.sm 5,3,19450),(.sm 59,1,13666)],.pk 133379 98 2 [(.sm 1361,1,7194)],.pk 133499 1 2 [(.sm 2,1,66749),(.pk 66749 44 3 [(.sm 37,1,32029),(.sm 41,1,29907)],1,44500)],.pk 133673 88 2 [(.sm 7,2,100009),(.sm 31,1,73756)],.pk 133711 30 2 [(.sm 4457,1,63959)],.pk 133843 6 2 [(.sm 22307,1,4249)],.pk 134191 70 3 [(.sm 3,3,71823),(.sm 71,1,120422)],.pk 134923 6 2 [(.sm 113,1,98877),(.sm 199,1,50359)],.pk 135043 6 2 [(.sm 71,1,66263),(.sm 317,1,4016)],.pk 135151 102 2 [(.sm 5,2,86737),(.sm 53,1,100661)],.pk 136351 50 2 [(.sm 3,3,15754),(.sm 101,1,77894)],.pk 136483 258 2 [(.sm 23,2,67431)],.pk 136711 90 2 [(.sm 7,2,60165),(.sm 31,1,97935)],.pk 137273 8 2 [(.sm 17159,1,23148)],.pk 137339 1 2 [(.sm 2,1,68669),(.pk 68669 4 2 [(.sm 17167,1,4578)],1,45780)],.pk 137393 16 2 [(.sm 31,1,122036),(.sm 277,1,101737)],.pk 137911 30 2 [(.sm 4597,1,42673)],.pk 138101 100 2 [(.sm 1381,1,86124)],.pk 138163 6 2 [(.sm 23027,1,103074)],.pk 138283 114 2 [(.sm 1213,1,96132)],.pk 139123 18 2 [(.sm 59,1,85567),(.sm 131,1,3735)],.pk 139831 30 2 [(.sm 59,1,99409),(.sm 79,1,110518)],.pk 140339 22 2 [(.sm 6379,1,19308)],.pk 141403 6 2 [(.sm 23567,1,4489)],.pk 142019 34 2 [(.sm 4177,1,134941)],.pk 142193 16 2 [(.sm 8887,1,52362)],.pk 142591 30 2 [(.sm 7,2,53363),(.sm 97,1,99481)],.pk 142673 16 2 [(.sm 37,1,77755),(.sm 241,1,78687)],.pk 143443 234 2 [(.sm 613,1,80224)],.pk 143873 281 3 [(.sm 2,9,71936)],.pk 144751 6 2 [(.sm 5,3,35828),(.sm 193,1,37984)],.pk 144763 138 2 [(.sm 1049,1,103286)],.pk 145193 8 2 [(.sm 18149,1,7402)],.pk 145963 34 2 [(.sm 3,4,132529),(.sm 53,1,126312)],.pk 146033 16 2 [(.sm 9127,1,78477)],.pk 146683 18 2 [(.sm 29,1,90673),(.sm 281,1,19856)],.pk 147283 6 2 [(.sm 24547,1,53770)],.pk 148073 8 2 [(.sm 83,1,3092),(.sm 223,1,123871)],.pk 148123 26 2 [(.sm 3,3,61103),(.sm 211,1,62596)],.pk 148193 352 2 [(.sm 421,1,64441)],.pk 148243 186 2 [(.sm 797,1,140714)],.pk 148723 42 2 [(.sm 3541,1,106820)],.pk 149563 126 2 [(.sm 1187,1,11279)],.pk 149873 272 2 [(.sm 19,1,87828),(.sm 29,1,145293)],.pk 149993 8 2 [(.sm 18749,1,104701)]]
private lemma bgOK_12 : checkPockMatch bgCert_12 bgBlk_12 = true := by decide +kernel
private lemma bgPr_12 : ∀ p ∈ bgBlk_12, p.Prime := checkPockMatch_prime _ _ bgOK_12
private def bgBlk_13 : List ℕ := [150151,150883,151243,154111,154243,155083,155153,156593,157243,157363,157793,157831,158071,158393,158551,158633,158791,159833,160483,160553,160603,161753,161923,162391,162473,163243,163351,163363,163673,164513,164911,165511,165523,166363,166603,167033,167873,168631,168643,168713,169483,169951,170633,171271,172313,172603,173431,175843,175963,177283]
private def bgCert_13 : List PockCert := [.pk 150151 42 2 [(.sm 5,2,53774),(.sm 11,1,114561),(.sm 13,1,92892)],.pk 150883 6 2 [(.sm 25147,1,76639)],.pk 151243 42 2 [(.sm 13,1,88715),(.sm 277,1,126594)],.pk 154111 330 2 [(.sm 467,1,12691)],.pk 154243 198 2 [(.sm 19,1,91069),(.sm 41,1,76300)],.pk 155083 6 2 [(.sm 25847,1,27078)],.pk 155153 16 2 [(.sm 9697,1,19527)],.pk 156593 16 2 [(.sm 9787,1,86840)],.pk 157243 6 2 [(.sm 73,1,126017),(.sm 359,1,62445)],.pk 157363 6 2 [(.sm 26227,1,57450)],.pk 157793 32 2 [(.sm 4931,1,114103)],.pk 157831 30 2 [(.sm 5261,1,20699)],.pk 158071 330 2 [(.sm 479,1,84302)],.pk 158393 104 2 [(.sm 1523,1,157439)],.pk 158551 42 2 [(.sm 5,2,101501),(.sm 151,1,97746)],.pk 158633 8 2 [(.sm 79,1,13583),(.sm 251,1,135315)],.pk 158791 30 2 [(.sm 67,1,23621),(.sm 79,1,128256)],.pk 159833 8 2 [(.sm 19979,1,64560)],.pk 160483 42 2 [(.sm 3821,1,27770)],.pk 160553 56 2 [(.sm 47,1,146652),(.sm 61,1,109445)],.pk 160603 78 2 [(.sm 29,1,34609),(.sm 71,1,116841)],.pk 161753 8 2 [(.sm 20219,1,27276)],.pk 161923 6 2 [(.sm 26987,1,74536)],.pk 162391 30 2 [(.sm 5413,1,143678)],.pk 162473 184 2 [(.sm 883,1,135661)],.pk 163243 54 2 [(.sm 3023,1,155120)],.pk 163351 50 2 [(.sm 3,3,115093),(.sm 11,2,111234)],.pk 163363 114 2 [(.sm 1433,1,81301)],.pk 163673 328 2 [(.sm 499,1,92928)],.pk 164513 32 2 [(.sm 53,1,100785),(.sm 97,1,54615)],.pk 164911 30 2 [(.sm 23,1,10902),(.sm 239,1,1575)],.pk 165511 270 2 [(.sm 613,1,54556)],.pk 165523 294 2 [(.sm 563,1,137795)],.pk 166363 42 2 [(.sm 17,1,161749),(.sm 233,1,72280)],.pk 166603 6 2 [(.sm 27767,1,5289)],.pk 167033 8 2 [(.sm 20879,1,146072)],.pk 167873 43 3 [(.sm 2,6,83936),(.sm 61,1,51792)],.pk 168631 210 2 [(.sm 11,1,116328),(.sm 73,1,42015)],.pk 168643 2 2 [(.sm 3,5,89870),(.sm 347,1,106848)],.pk 168713 8 2 [(.sm 21089,1,107844)],.pk 169483 282 2 [(.sm 601,1,101900)],.pk 169951 66 2 [(.sm 5,2,124323),(.sm 103,1,87507)],.pk 170633 56 2 [(.sm 11,1,137357),(.sm 277,1,164569)],.pk 171271 90 2 [(.sm 11,1,65345),(.sm 173,1,111051)],.pk 172313 56 2 [(.sm 17,1,121153),(.sm 181,1,122944)],.pk 172603 18 2 [(.sm 43,1,52284),(.sm 223,1,85808)],.pk 173431 90 2 [(.sm 41,1,86343),(.sm 47,1,158407)],.pk 175843 18 2 [(.sm 9769,1,117554)],.pk 175963 1 2 [(.sm 2,1,87981),(.sm 3,1,16226),(.pk 29327 22 2 [(.sm 31,1,8484),(.sm 43,1,16068)],1,131274)],.pk 177283 54 2 [(.sm 7,2,62806),(.sm 67,1,44222)]]
private lemma bgOK_13 : checkPockMatch bgCert_13 bgBlk_13 = true := by decide +kernel
private lemma bgPr_13 : ∀ p ∈ bgBlk_13, p.Prime := checkPockMatch_prime _ _ bgOK_13
private def bgBlk_14 : List ℕ := [177473,177953,178603,179203,179671,180511,181193,183151,183763,184553,184711,186113,187073,188273,188443,189271,189473,190913,191033,191563,192391,193243,193603,193793,195163,195353,196073,197083,197683,198043,198593,198833,198953,199603,200033,200153,200273,200513,201233,201403,201953,202243,204163,206033,206923,206993,207763,208073,208843,208963]
private def bgCert_14 : List PockCert := [.pk 177473 47 3 [(.sm 2,6,88736),(.sm 59,1,40689)],.pk 177953 32 2 [(.sm 67,1,125169),(.sm 83,1,136423)],.pk 178603 6 2 [(.sm 17,2,114226),(.sm 103,1,8864)],.pk 179203 1 2 [(.sm 2,1,89601),(.sm 3,1,65870),(.pk 29867 2 2 [(.sm 109,1,10034),(.sm 137,1,5294)],1,5689)],.pk 179671 30 2 [(.sm 53,1,66735),(.sm 113,1,106455)],.pk 180511 330 2 [(.sm 547,1,140202)],.pk 181193 88 3 [(.sm 29,1,162756),(.sm 71,1,35714)],.pk 183151 198 2 [(.sm 5,2,79760),(.sm 37,1,41730)],.pk 183763 54 2 [(.sm 41,1,36157),(.sm 83,1,182642)],.pk 184553 136 2 [(.sm 23,1,154904),(.sm 59,1,166051)],.pk 184711 30 2 [(.sm 47,1,56820),(.sm 131,1,57878)],.pk 186113 256 2 [(.sm 727,1,6749)],.pk 187073 37 3 [(.sm 2,6,93536),(.sm 79,1,3510)],.pk 188273 112 2 [(.sm 41,2,183836)],.pk 188443 18 2 [(.sm 19,2,58515),(.sm 29,1,102415)],.pk 189271 270 2 [(.sm 701,1,182854)],.pk 189473 31 3 [(.sm 2,5,94736),(.sm 191,1,87862)],.pk 190913 19 3 [(.sm 2,6,95456),(.sm 157,1,39200)],.pk 191033 8 2 [(.sm 23879,1,155823)],.pk 191563 42 2 [(.sm 4561,1,62650)],.pk 192391 30 2 [(.sm 11,2,1780),(.sm 53,1,127192)],.pk 193243 42 2 [(.sm 43,1,19395),(.sm 107,1,5167)],.pk 193603 246 2 [(.sm 787,1,161039)],.pk 193793 256 2 [(.sm 757,1,158831)],.pk 195163 66 2 [(.sm 2957,1,78957)],.pk 195353 8 2 [(.sm 24419,1,101890)],.pk 196073 8 2 [(.sm 24509,1,44597)],.pk 197083 18 2 [(.sm 10949,1,10460)],.pk 197683 282 2 [(.sm 701,1,33168)],.pk 198043 78 2 [(.sm 2539,1,58899)],.pk 198593 29 3 [(.sm 2,6,99296),(.sm 107,1,24748)],.pk 198833 16 2 [(.sm 17,2,70287),(.sm 43,1,47337)],.pk 198953 104 2 [(.sm 1913,1,179979)],.pk 199603 234 2 [(.sm 853,1,24235)],.pk 200033 133 3 [(.sm 2,5,100016),(.sm 47,1,174832)],.pk 200153 8 2 [(.sm 127,1,174400),(.sm 197,1,102192)],.pk 200273 16 2 [(.sm 12517,1,819)],.pk 200513 13 3 [(.sm 2,6,100256),(.sm 241,1,173023)],.pk 201233 16 2 [(.sm 12577,1,31959)],.pk 201403 18 2 [(.sm 67,1,141186),(.sm 167,1,71653)],.pk 201953 32 2 [(.sm 6311,1,100171)],.pk 202243 222 2 [(.sm 911,1,187853)],.pk 204163 42 2 [(.sm 4861,1,85943)],.pk 206033 16 2 [(.sm 79,1,169793),(.sm 163,1,4261)],.pk 206923 1 3 [(.sm 2,1,103461),(.sm 3,1,180002),(.pk 34487 86 2 [(.sm 401,1,32072)],1,42351)],.pk 206993 272 2 [(.sm 761,1,33608)],.pk 207763 186 2 [(.sm 1117,1,76197)],.pk 208073 248 2 [(.sm 839,1,169953)],.pk 208843 1 2 [(.sm 2,1,104421),(.sm 3,1,55302),(.pk 34807 6 2 [(.sm 5801,1,1105)],1,106079)],.pk 208963 234 2 [(.sm 19,1,35537),(.sm 47,1,81936)]]
private lemma bgOK_14 : checkPockMatch bgCert_14 bgBlk_14 = true := by decide +kernel
private lemma bgPr_14 : ∀ p ∈ bgBlk_14, p.Prime := checkPockMatch_prime _ _ bgOK_14
private def bgBlk_15 : List ℕ := [209563,210233,210283,210403,211433,212633,213523,213833,214433,214483,214603,215153,215443,218873,218993,220793,221203,222043,222163,226913,228523,230563,232363,233323,233923,235243,236153,240043,240763,240883,241963,242083,243643,247363,248203,248323,256723,259123,261523,265003,265123,265483,267643,268003,268123,271363,272203,273283,274123,275083]
private def bgCert_15 : List PockCert := [.pk 209563 318 2 [(.sm 659,1,155694)],.pk 210233 88 2 [(.sm 2389,1,74738)],.pk 210283 6 2 [(.sm 101,1,121536),(.sm 347,1,181379)],.pk 210403 18 2 [(.sm 11689,1,73088)],.pk 211433 104 2 [(.sm 19,1,11409),(.sm 107,1,121281)],.pk 212633 56 2 [(.sm 3797,1,114465)],.pk 213523 114 2 [(.sm 1873,1,76000)],.pk 213833 8 2 [(.sm 26729,1,124107)],.pk 214433 32 2 [(.sm 6701,1,134281)],.pk 214483 1 2 [(.sm 2,1,107241),(.sm 3,1,171819),(.pk 35747 122 2 [(.sm 293,1,911)],1,6809)],.pk 214603 282 2 [(.sm 761,1,78574)],.pk 215153 112 2 [(.sm 17,1,43304),(.sm 113,1,194854)],.pk 215443 18 2 [(.sm 11969,1,189576)],.pk 218873 8 2 [(.sm 109,1,94926),(.sm 251,1,138833)],.pk 218993 16 2 [(.sm 13687,1,127309)],.pk 220793 88 2 [(.sm 13,1,141958),(.sm 193,1,45655)],.pk 221203 18 2 [(.sm 12289,1,189503)],.pk 222043 138 2 [(.sm 1609,1,176497)],.pk 222163 366 2 [(.sm 607,1,187525)],.pk 226913 224 2 [(.sm 1013,1,47240)],.pk 228523 42 2 [(.sm 5441,1,157635)],.pk 230563 18 2 [(.sm 12809,1,199556)],.pk 232363 26 3 [(.sm 3,3,7687),(.sm 331,1,49855)],.pk 233323 222 2 [(.sm 1051,1,103444)],.pk 233923 78 2 [(.sm 2999,1,34033)],.pk 235243 126 2 [(.sm 1867,1,120833)],.pk 236153 56 2 [(.sm 4217,1,213148)],.pk 240043 66 2 [(.sm 3637,1,203540)],.pk 240763 1 3 [(.sm 2,1,120381),(.sm 3,1,190115),(.pk 40127 2 2 [(.sm 20063,1,13376)],1,91609)],.pk 240883 114 2 [(.sm 2113,1,124230)],.pk 241963 294 2 [(.sm 823,1,157780)],.pk 242083 54 2 [(.sm 4483,1,155574)],.pk 243643 42 2 [(.sm 5801,1,102746)],.pk 247363 1 2 [(.sm 2,1,123681),(.sm 3,1,208721),(.pk 41227 6 2 [(.sm 6871,1,3272)],1,19632)],.pk 248203 18 2 [(.sm 13789,1,159409)],.pk 248323 1 2 [(.sm 2,1,124161),(.sm 3,1,147995),(.pk 41387 2 2 [(.sm 20693,1,13796)],1,43358)],.pk 256723 1 2 [(.sm 2,1,128361),(.sm 3,1,157057),(.pk 42787 18 2 [(.sm 2377,1,17159)],1,130399)],.pk 259123 114 2 [(.sm 2273,1,139775)],.pk 261523 54 2 [(.sm 29,1,101380),(.sm 167,1,242248)],.pk 265003 174 2 [(.sm 1523,1,81455)],.pk 265123 198 2 [(.sm 13,1,208818),(.sm 103,1,85060)],.pk 265483 18 2 [(.sm 7,3,18450),(.sm 43,1,247351)],.pk 267643 18 2 [(.sm 14869,1,49003)],.pk 268003 378 2 [(.sm 709,1,154770)],.pk 268123 1 2 [(.sm 2,1,134061),(.sm 3,1,70017),(.pk 44687 2 2 [(.sm 22343,1,14896)],1,161725)],.pk 271363 78 2 [(.sm 7,2,175644),(.sm 71,1,78643)],.pk 272203 42 2 [(.sm 6481,1,191470)],.pk 273283 222 2 [(.sm 1231,1,95540)],.pk 274123 18 2 [(.sm 97,1,192808),(.sm 157,1,216019)],.pk 275083 6 2 [(.sm 19,2,185408),(.sm 127,1,31315)]]
private lemma bgOK_15 : checkPockMatch bgCert_15 bgBlk_15 = true := by decide +kernel
private lemma bgPr_15 : ∀ p ∈ bgBlk_15, p.Prime := checkPockMatch_prime _ _ bgOK_15
private def bgBlk_16 : List ℕ := [279353,292483,294403,295123,296563,297403,299683,300163,301123,302443,305803,309403,311203,311323,312043,318883,323803,326083,326203,328243,329083,329683,332203,334363,334603,336643,338683,338803,340723,343963,347563,350563,354643,363403,372523,372763,373363,374083,374203,374443,376003,376603,378523,381523,382363,385843,386083,387763,388963,390763]
private def bgCert_16 : List PockCert := [.pk 279353 1 3 [(.sm 2,3,139676),(.pk 34919 26 2 [(.sm 17,1,4871),(.sm 79,1,11342)],1,246265)],.pk 292483 18 2 [(.sm 16249,1,277319)],.pk 294403 6 2 [(.sm 139,1,102163),(.sm 353,1,112242)],.pk 295123 6 2 [(.sm 101,1,114452),(.sm 487,1,230127)],.pk 296563 42 2 [(.sm 23,1,263399),(.sm 307,1,131818)],.pk 297403 42 2 [(.sm 73,1,216477),(.sm 97,1,207233)],.pk 299683 18 2 [(.sm 16649,1,111499)],.pk 300163 114 2 [(.sm 2633,1,61867)],.pk 301123 18 2 [(.sm 16729,1,51194)],.pk 302443 42 2 [(.sm 19,1,252909),(.sm 379,1,258271)],.pk 305803 378 2 [(.sm 809,1,244868)],.pk 309403 18 2 [(.sm 17189,1,286404)],.pk 311203 34 5 [(.sm 3,4,85685),(.sm 113,1,305109)],.pk 311323 66 2 [(.sm 53,1,262077),(.sm 89,1,96044)],.pk 312043 6 2 [(.sm 131,1,286820),(.sm 397,1,305390)],.pk 318883 1 3 [(.sm 2,1,159441),(.sm 3,1,163169),(.pk 53147 2 2 [(.sm 26573,1,17716)],1,268510)],.pk 323803 18 2 [(.sm 17989,1,280568)],.pk 326083 1 2 [(.sm 2,1,163041),(.sm 3,1,25424),(.pk 54347 58 2 [(.sm 937,1,31566)],1,196685)],.pk 326203 1 3 [(.sm 2,1,163101),(.sm 3,1,255500),(.pk 54367 78 2 [(.sm 17,1,40458),(.sm 41,1,50556)],1,16579)],.pk 328243 6 2 [(.sm 227,1,200167),(.sm 241,1,47891)],.pk 329083 78 2 [(.sm 4219,1,117363)],.pk 329683 138 2 [(.sm 2389,1,159897)],.pk 332203 78 2 [(.sm 4259,1,126947)],.pk 334363 42 2 [(.sm 19,1,103050),(.sm 419,1,325682)],.pk 334603 522 2 [(.sm 641,1,75894)],.pk 336643 114 2 [(.sm 2953,1,194623)],.pk 338683 282 2 [(.sm 1201,1,199954)],.pk 338803 1 2 [(.sm 2,1,169401),(.sm 3,1,116300),(.pk 56467 18 2 [(.sm 3137,1,30233)],1,123690)],.pk 340723 414 2 [(.sm 823,1,139998)],.pk 343963 18 2 [(.sm 97,1,57007),(.sm 197,1,194642)],.pk 347563 18 2 [(.sm 19309,1,335629)],.pk 350563 1 3 [(.sm 2,1,175281),(.sm 3,1,186862),(.pk 58427 2 2 [(.sm 131,1,7820),(.sm 223,1,18095)],1,152649)],.pk 354643 1 3 [(.sm 2,1,177321),(.sm 3,1,180213),(.pk 59107 6 2 [(.sm 9851,1,27208)],1,185603)],.pk 363403 234 2 [(.sm 1553,1,259613)],.pk 372523 282 2 [(.sm 1321,1,126759)],.pk 372763 26 2 [(.sm 3,5,371226),(.sm 59,1,124214)],.pk 373363 66 2 [(.sm 5657,1,370306)],.pk 374083 1 2 [(.sm 2,1,187041),(.sm 3,1,58461),(.pk 62347 6 2 [(.sm 10391,1,10886)],1,136570)],.pk 374203 18 2 [(.sm 20789,1,118836)],.pk 374443 102 2 [(.sm 3671,1,73758)],.pk 376003 22 7 [(.sm 3,4,86948),(.sm 211,1,321707)],.pk 376603 138 2 [(.sm 2729,1,97617)],.pk 378523 306 2 [(.sm 1237,1,245691)],.pk 381523 1 2 [(.sm 2,1,190761),(.sm 3,1,209451),(.pk 63587 1 2 [(.sm 2,1,31793),(.pk 31793 16 2 [(.sm 1987,1,261)],1,21196)],1,230125)],.pk 382363 1 3 [(.sm 2,1,191181),(.sm 3,1,143341),(.pk 63727 78 2 [(.sm 19,1,51770),(.sm 43,1,26067)],1,347173)],.pk 385843 6 2 [(.sm 107,1,124387),(.sm 601,1,143941)],.pk 386083 18 2 [(.sm 89,1,51620),(.sm 241,1,176615)],.pk 387763 1 3 [(.sm 2,1,193881),(.sm 3,1,59683),(.pk 64627 6 2 [(.sm 10771,1,23594)],1,28230)],.pk 388963 162 2 [(.sm 7,4,91410)],.pk 390763 306 2 [(.sm 1277,1,158962)]]
private lemma bgOK_16 : checkPockMatch bgCert_16 bgBlk_16 = true := by decide +kernel
private lemma bgPr_16 : ∀ p ∈ bgBlk_16, p.Prime := checkPockMatch_prime _ _ bgOK_16
private def bgBlk_17 : List ℕ := [397723,398683,399043,399163,402403,402763,403483,405763,410203,413683,416443,417523,419443,420163,422803,423403,423763,425083,426163,427723,429643,430723,432043,432163,434803,436483,438523,441403,442363,446323,447883,449083,455443,457363,458323,461803,463483,467083,471403,473443,476683,477523,481363,481843,483643,487603,489043,493243,499483,506083]
private def bgCert_17 : List PockCert := [.pk 397723 78 2 [(.sm 5099,1,317812)],.pk 398683 46 3 [(.sm 3,4,397718),(.sm 107,1,380787)],.pk 399043 126 2 [(.sm 3167,1,49043)],.pk 399163 426 2 [(.sm 937,1,248410)],.pk 402403 462 2 [(.sm 13,1,309104),(.sm 67,1,244033)],.pk 402763 114 2 [(.sm 3533,1,164294)],.pk 403483 1 2 [(.sm 2,1,201741),(.sm 3,1,369027),(.pk 67247 1 5 [(.sm 2,1,33623),(.pk 33623 2 2 [(.sm 16811,1,11208)],1,2802)],1,12809)],.pk 405763 42 2 [(.sm 9661,1,120835)],.pk 410203 234 2 [(.sm 1753,1,95488)],.pk 413683 1 3 [(.sm 2,1,206841),(.sm 3,1,292709),(.pk 68947 6 2 [(.sm 11491,1,5472)],1,34663)],.pk 416443 78 2 [(.sm 19,1,191569),(.sm 281,1,1117)],.pk 417523 42 2 [(.sm 9941,1,410584)],.pk 419443 318 2 [(.sm 1319,1,90576)],.pk 420163 6 2 [(.sm 239,1,351836),(.sm 293,1,142850)],.pk 422803 18 2 [(.sm 83,1,308386),(.sm 283,1,411630)],.pk 423403 42 2 [(.sm 17,1,119406),(.sm 593,1,381638)],.pk 423763 1 2 [(.sm 2,1,211881),(.sm 3,1,64292),(.pk 70627 6 2 [(.sm 79,1,28505),(.sm 149,1,33174)],1,33632)],.pk 425083 42 2 [(.sm 29,1,237450),(.sm 349,1,160928)],.pk 426163 6 2 [(.sm 11,2,84190),(.sm 587,1,290680)],.pk 427723 1 2 [(.sm 2,1,213861),(.sm 3,1,371378),(.pk 71287 6 2 [(.sm 109,2,22138)],1,400566)],.pk 429643 18 2 [(.sm 23869,1,198808)],.pk 430723 18 2 [(.sm 23929,1,201659)],.pk 432043 78 2 [(.sm 29,1,122566),(.sm 191,1,206267)],.pk 432163 54 2 [(.sm 53,1,49674),(.sm 151,1,177335)],.pk 434803 1 3 [(.sm 2,1,217401),(.sm 3,1,212354),(.pk 72467 38 2 [(.sm 1907,1,60449)],1,65101)],.pk 436483 54 2 [(.sm 59,1,129047),(.sm 137,1,28054)],.pk 438523 42 2 [(.sm 53,1,125520),(.sm 197,1,94431)],.pk 441403 78 2 [(.sm 5659,1,293732)],.pk 442363 1 2 [(.sm 2,1,221181),(.sm 3,1,180869),(.pk 73727 2 2 [(.sm 191,1,24566),(.sm 193,1,6732)],1,77238)],.pk 446323 438 2 [(.sm 1019,1,247197)],.pk 447883 102 2 [(.sm 4391,1,285674)],.pk 449083 18 2 [(.sm 61,1,234981),(.sm 409,1,253369)],.pk 455443 78 2 [(.sm 5839,1,222958)],.pk 457363 18 2 [(.sm 25409,1,53245)],.pk 458323 1 2 [(.sm 2,1,229161),(.sm 3,1,178465),(.pk 76387 174 2 [(.sm 439,1,54371)],1,232799)],.pk 461803 66 2 [(.sm 6997,1,302925)],.pk 463483 162 2 [(.sm 2861,1,243361)],.pk 467083 126 2 [(.sm 11,1,54437),(.sm 337,1,65957)],.pk 471403 18 2 [(.sm 26189,1,133827)],.pk 473443 114 2 [(.sm 4153,1,138969)],.pk 476683 318 2 [(.sm 1499,1,226381)],.pk 477523 54 2 [(.sm 37,1,31343),(.sm 239,1,345303)],.pk 481363 42 2 [(.sm 73,1,303653),(.sm 157,1,363016)],.pk 481843 54 2 [(.sm 8923,1,145782)],.pk 483643 18 2 [(.sm 97,1,387486),(.sm 277,1,186471)],.pk 487603 18 2 [(.sm 103,1,193584),(.sm 263,1,146107)],.pk 489043 18 2 [(.sm 101,1,84494),(.sm 269,1,117416)],.pk 493243 1 2 [(.sm 2,1,246621),(.sm 3,1,484805),(.pk 82207 18 2 [(.sm 4567,1,66345)],1,461926)],.pk 499483 18 2 [(.sm 27749,1,236098)],.pk 506083 1 2 [(.sm 2,1,253041),(.sm 3,1,398414),(.pk 84347 2 2 [(.sm 181,1,48173),(.sm 233,1,19933)],1,377554)]]
private lemma bgOK_17 : checkPockMatch bgCert_17 bgBlk_17 = true := by decide +kernel
private lemma bgPr_17 : ∀ p ∈ bgBlk_17, p.Prime := checkPockMatch_prime _ _ bgOK_17
private def bgBlk_18 : List ℕ := [507523,511243,515323,525043,534283,536803,537883,541483,543883,546523,552523,553123,554923,555043,556243,557803,560683,565603,575203,578803,581323,581443,584923,585043,586123,586723,588043,588403,590323,590923,591403,592483,592843,593083,610123,610243,615403,618883,619363,622123,623563,623683,629683,631483,632323,637603,639043,641803,643723,644563]
private def bgCert_18 : List PockCert := [.pk 507523 6 2 [(.sm 251,1,68827),(.sm 337,1,133215)],.pk 511243 6 2 [(.sm 139,1,273704),(.sm 613,1,422493)],.pk 515323 162 2 [(.sm 3181,1,111300)],.pk 525043 14 2 [(.sm 3,4,499298),(.sm 463,1,302907)],.pk 534283 42 2 [(.sm 12721,1,185378)],.pk 536803 42 2 [(.sm 12781,1,88471)],.pk 537883 6 2 [(.sm 157,1,172747),(.sm 571,1,158233)],.pk 541483 1 2 [(.sm 2,1,270741),(.sm 3,1,248695),(.pk 90247 6 2 [(.sm 13,2,35457),(.sm 89,1,15717)],1,275039)],.pk 543883 1 5 [(.sm 2,1,271941),(.sm 3,1,466660),(.pk 90647 122 2 [(.sm 743,1,89920)],1,199013)],.pk 546523 474 2 [(.sm 1153,1,222745)],.pk 552523 426 2 [(.sm 1297,1,329875)],.pk 553123 54 2 [(.sm 10243,1,62449)],.pk 554923 1 3 [(.sm 2,1,277461),(.sm 3,2,86944),(.pk 30829 84 2 [(.sm 367,1,15466)],1,255458)],.pk 555043 1 3 [(.sm 2,1,277521),(.sm 3,1,192086),(.pk 92507 46 2 [(.sm 2011,1,44594)],1,491762)],.pk 556243 1 2 [(.sm 2,1,278121),(.sm 3,1,87538),(.pk 92707 6 2 [(.sm 15451,1,73577)],1,520926)],.pk 557803 126 2 [(.sm 19,1,484618),(.sm 233,1,8307)],.pk 560683 162 2 [(.sm 3461,1,76902)],.pk 565603 642 2 [(.sm 881,1,530848)],.pk 575203 222 2 [(.sm 2591,1,48362)],.pk 578803 42 2 [(.sm 13781,1,243479)],.pk 581323 42 2 [(.sm 13841,1,460322)],.pk 581443 1 2 [(.sm 2,1,290721),(.sm 3,1,138402),(.pk 96907 186 2 [(.sm 521,1,52063)],1,544526)],.pk 584923 78 2 [(.sm 7499,1,190599)],.pk 585043 6 2 [(.sm 281,1,2354),(.sm 347,1,21543)],.pk 586123 1 2 [(.sm 2,1,293061),(.sm 3,1,262499),(.pk 97687 134 2 [(.sm 3,6,47425)],1,465177)],.pk 586723 1 2 [(.sm 2,1,293361),(.sm 3,1,138991),(.pk 97787 26 2 [(.sm 3761,1,62635)],1,437714)],.pk 588043 126 2 [(.sm 13,1,300768),(.sm 359,1,68330)],.pk 588403 18 2 [(.sm 97,1,56323),(.sm 337,1,149159)],.pk 590323 1 2 [(.sm 2,1,295161),(.sm 3,1,90016),(.pk 98387 1 2 [(.sm 2,1,49193),(.pk 49193 88 2 [(.sm 13,1,21429),(.sm 43,1,47830)],1,32796)],1,271736)],.pk 590923 54 2 [(.sm 31,1,14395),(.sm 353,1,426401)],.pk 591403 42 2 [(.sm 14081,1,44899)],.pk 592483 66 2 [(.sm 47,1,89032),(.sm 191,1,314153)],.pk 592843 1 2 [(.sm 2,1,296421),(.sm 3,1,514109),(.pk 98807 254 2 [(.sm 389,1,35695)],1,272896)],.pk 593083 14 3 [(.sm 3,4,208368),(.sm 523,1,145889)],.pk 610123 366 2 [(.sm 1667,1,263342)],.pk 610243 114 2 [(.sm 53,1,550644),(.sm 101,1,513517)],.pk 615403 18 3 [(.sm 179,1,467195),(.sm 191,1,564330)],.pk 618883 66 2 [(.sm 9377,1,574945)],.pk 619363 342 2 [(.sm 1811,1,616549)],.pk 622123 1 2 [(.sm 2,1,311061),(.sm 3,1,19581),(.pk 103687 66 2 [(.sm 1571,1,3017)],1,315999)],.pk 623563 618 2 [(.sm 1009,1,91886)],.pk 623683 1 2 [(.sm 2,1,311841),(.sm 3,2,105990),(.pk 34649 8 2 [(.sm 61,1,4843),(.sm 71,1,16560)],1,233587)],.pk 629683 1 2 [(.sm 2,1,314841),(.sm 3,1,477888),(.pk 104947 6 2 [(.sm 17491,1,38314)],1,319839)],.pk 631483 102 2 [(.sm 41,1,479765),(.sm 151,1,277083)],.pk 632323 1 2 [(.sm 2,1,316161),(.sm 3,2,528319),(.pk 35129 8 2 [(.sm 4391,1,6337)],1,18255)],.pk 637603 714 3 [(.sm 19,1,426570),(.sm 47,1,136413)],.pk 639043 438 2 [(.sm 1459,1,387110)],.pk 641803 222 2 [(.sm 7,2,140841),(.sm 59,1,377990)],.pk 643723 102 2 [(.sm 6311,1,602587)],.pk 644563 1 3 [(.sm 2,1,322281),(.sm 3,2,101921),(.pk 35809 96 2 [(.sm 373,1,17144)],1,150012)]]
private lemma bgOK_18 : checkPockMatch bgCert_18 bgBlk_18 = true := by decide +kernel
private lemma bgPr_18 : ∀ p ∈ bgBlk_18, p.Prime := checkPockMatch_prime _ _ bgOK_18
private def bgBlk_19 : List ℕ := [649123,651043,655003,660403,661483,661603,663163,666643,667243,667363,668203,669763,674563,676363,679123,682483,685963,688003,689803,693283,694483,695323,698923,702283,705043,705763,705883,708403,709123,721243,729403,730003,731803,733963,735283,735883,738163,738403,746563,755203,765043,767203,767323,769123,769243,769963,774283,775603,781003,789883]
private def bgCert_19 : List PockCert := [.pk 649123 1 2 [(.sm 2,1,324561),(.sm 3,1,457980),(.pk 108187 78 2 [(.sm 19,1,107161),(.sm 73,1,55261)],1,515177)],.pk 651043 126 2 [(.sm 5167,1,372189)],.pk 655003 1 2 [(.sm 2,1,327501),(.sm 3,2,485658),(.pk 36389 44 2 [(.sm 827,1,36267)],1,168139)],.pk 660403 342 2 [(.sm 1931,1,379432)],.pk 661483 1 2 [(.sm 2,1,330741),(.sm 3,2,190170),(.pk 36749 4 2 [(.sm 9187,1,2450)],1,391296)],.pk 661603 186 2 [(.sm 3557,1,478628)],.pk 663163 1 2 [(.sm 2,1,331581),(.sm 3,1,151285),(.pk 110527 6 2 [(.sm 13,2,60436),(.sm 109,1,20345)],1,52632)],.pk 666643 6 2 [(.sm 137,1,534986),(.sm 811,1,217857)],.pk 667243 342 2 [(.sm 1951,1,335631)],.pk 667363 1 2 [(.sm 2,1,333681),(.sm 3,1,360323),(.pk 111227 38 2 [(.sm 2927,1,45638)],1,497874)],.pk 668203 102 2 [(.sm 6551,1,56533)],.pk 669763 54 2 [(.sm 79,1,272194),(.sm 157,1,85233)],.pk 674563 42 2 [(.sm 16061,1,511192)],.pk 676363 102 2 [(.sm 19,1,284155),(.sm 349,1,81931)],.pk 679123 522 2 [(.sm 1301,1,98400)],.pk 682483 102 2 [(.sm 6691,1,130190)],.pk 685963 54 2 [(.sm 12703,1,332678)],.pk 688003 42 2 [(.sm 16381,1,119455)],.pk 689803 1 5 [(.sm 2,1,344901),(.sm 3,1,318407),(.pk 114967 54 2 [(.sm 2129,1,73031)],1,375321)],.pk 693283 1 2 [(.sm 2,1,346641),(.sm 3,1,685546),(.pk 115547 1 2 [(.sm 2,1,57773),(.pk 57773 44 2 [(.sm 13,1,47159),(.sm 101,1,6900)],1,38516)],1,22009)],.pk 694483 6 2 [(.sm 283,1,404236),(.sm 409,1,8883)],.pk 695323 1 5 [(.sm 2,1,347661),(.sm 3,2,442287),(.pk 38629 36 2 [(.sm 29,1,37556),(.sm 37,1,6560)],1,442782)],.pk 698923 378 2 [(.sm 43,2,342487)],.pk 702283 42 2 [(.sm 23,1,236582),(.sm 727,1,454738)],.pk 705043 234 2 [(.sm 23,1,106476),(.sm 131,1,410358)],.pk 705763 1 3 [(.sm 2,1,352881),(.sm 3,2,195268),(.pk 39209 8 2 [(.sm 13,2,7125),(.sm 29,1,148)],1,703096)],.pk 705883 426 2 [(.sm 1657,1,20788)],.pk 708403 222 2 [(.sm 3191,1,132865)],.pk 709123 438 2 [(.sm 1619,1,140031)],.pk 721243 306 2 [(.sm 2357,1,509478)],.pk 729403 102 2 [(.sm 7151,1,143221)],.pk 730003 78 2 [(.sm 7,2,87938),(.sm 191,1,431118)],.pk 731803 1 2 [(.sm 2,1,365901),(.sm 3,1,637538),(.pk 121967 26 2 [(.sm 4691,1,32843)],1,441405)],.pk 733963 1 3 [(.sm 2,1,366981),(.sm 3,1,280569),(.pk 122327 62 2 [(.sm 1973,1,59990)],1,311531)],.pk 735283 1 2 [(.sm 2,1,367641),(.sm 3,2,183374),(.pk 40849 48 2 [(.sm 23,1,37693),(.sm 37,1,20689)],1,79112)],.pk 735883 294 2 [(.sm 2503,1,262950)],.pk 738163 414 2 [(.sm 1783,1,504412)],.pk 738403 42 2 [(.sm 17581,1,630798)],.pk 746563 1 2 [(.sm 2,1,373281),(.sm 3,1,22963),(.pk 124427 1 2 [(.sm 2,1,62213),(.pk 62213 4 2 [(.sm 103,1,26976),(.sm 151,1,33145)],1,41476)],1,343656)],.pk 755203 42 2 [(.sm 17981,1,615500)],.pk 765043 1 2 [(.sm 2,1,382521),(.sm 3,1,447096),(.pk 127507 6 2 [(.sm 79,1,59204),(.sm 269,1,99582)],1,607177)],.pk 767203 1 2 [(.sm 2,1,383601),(.sm 3,1,349468),(.pk 127867 6 2 [(.sm 101,1,119276),(.sm 211,1,112834)],1,280090)],.pk 767323 846 2 [(.sm 907,1,320591)],.pk 769123 54 2 [(.sm 14243,1,296210)],.pk 769243 246 2 [(.sm 53,1,652007),(.sm 59,1,573064)],.pk 769963 1 2 [(.sm 2,1,384981),(.sm 3,1,183948),(.pk 128327 22 2 [(.sm 19,1,120139),(.sm 307,1,59337)],1,134438)],.pk 774283 102 2 [(.sm 7591,1,489482)],.pk 775603 54 2 [(.sm 53,1,492036),(.sm 271,1,112259)],.pk 781003 486 2 [(.sm 1607,1,130419)],.pk 789883 282 2 [(.sm 2801,1,609891)]]
private lemma bgOK_19 : checkPockMatch bgCert_19 bgBlk_19 = true := by decide +kernel
private lemma bgPr_19 : ∀ p ∈ bgBlk_19, p.Prime := checkPockMatch_prime _ _ bgOK_19
private def bgBlk_20 : List ℕ := [790843,792643,803323,804283,822763,822883,833923,834523,836683,840523,840643,842323,849883,854083,866443,870643,878443,885163,887203,890683,904483,905083,906403,909043,910603,912403,921523,922123,924043,927403,929083,929323,930043,931003,942763,947803,958843,962683,971563,972403,988963,994363,1003963,1004323,1005643,1009243,1015603,1026043,1038523,1038643]
private def bgCert_20 : List PockCert := [.pk 790843 78 2 [(.sm 10139,1,248555)],.pk 792643 102 2 [(.sm 19,1,201329),(.sm 409,1,555936)],.pk 803323 234 2 [(.sm 3433,1,388161)],.pk 804283 1 2 [(.sm 2,1,402141),(.sm 3,1,39156),(.pk 134047 198 2 [(.sm 677,1,32884)],1,63832)],.pk 822763 774 2 [(.sm 1063,1,478093)],.pk 822883 1 2 [(.sm 2,1,411441),(.sm 3,1,28140),(.pk 137147 94 2 [(.sm 1459,1,390)],1,143678)],.pk 833923 54 2 [(.sm 15443,1,508474)],.pk 834523 6 2 [(.sm 13,2,134709),(.sm 823,1,468588)],.pk 836683 462 2 [(.sm 1811,1,75020)],.pk 840523 114 2 [(.sm 73,1,495389),(.sm 101,1,150877)],.pk 840643 66 2 [(.sm 47,1,672336),(.sm 271,1,276414)],.pk 842323 78 2 [(.sm 10799,1,804915)],.pk 849883 66 2 [(.sm 79,1,630260),(.sm 163,1,474615)],.pk 854083 414 2 [(.sm 2063,1,492257)],.pk 866443 1 2 [(.sm 2,1,433221),(.sm 3,1,391827),(.pk 144407 206 2 [(.sm 701,1,11224)],1,646394)],.pk 870643 46 2 [(.sm 3,3,538077),(.sm 701,1,566455)],.pk 878443 1 2 [(.sm 2,1,439221),(.sm 3,1,285507),(.pk 146407 78 2 [(.sm 1877,1,24608)],1,697177)],.pk 885163 906 2 [(.sm 977,1,111067)],.pk 887203 414 2 [(.sm 2143,1,129506)],.pk 890683 78 2 [(.sm 19,1,758332),(.sm 601,1,119201)],.pk 904483 18 2 [(.sm 109,1,34171),(.sm 461,1,292611)],.pk 905083 1 2 [(.sm 2,1,452541),(.sm 3,1,23036),(.pk 150847 186 2 [(.sm 811,1,99629)],1,71832)],.pk 906403 294 2 [(.sm 3083,1,824097)],.pk 909043 1 3 [(.sm 2,1,454521),(.sm 3,1,635530),(.pk 151507 342 2 [(.sm 443,1,151334)],1,265970)],.pk 910603 154 7 [(.sm 3,4,552056),(.sm 73,1,867727)],.pk 912403 18 2 [(.sm 173,1,200535),(.sm 293,1,196114)],.pk 921523 42 2 [(.sm 37,1,644940),(.sm 593,1,574655)],.pk 922123 1 2 [(.sm 2,1,461061),(.sm 3,2,763505),(.pk 51229 36 2 [(.sm 1423,1,42496)],1,94656)],.pk 924043 6 2 [(.sm 7,3,289342),(.sm 449,1,433800)],.pk 927403 42 2 [(.sm 71,1,194388),(.sm 311,1,669047)],.pk 929083 462 2 [(.sm 2011,1,484092)],.pk 929323 306 2 [(.sm 3037,1,792447)],.pk 930043 162 2 [(.sm 5741,1,51710)],.pk 931003 1 2 [(.sm 2,1,465501),(.sm 3,1,727363),(.pk 155167 66 2 [(.sm 2351,1,46993)],1,339890)],.pk 942763 1 2 [(.sm 2,1,471381),(.sm 3,1,827851),(.pk 157127 2 2 [(.sm 251,1,142304),(.sm 313,1,148439)],1,29929)],.pk 947803 282 2 [(.sm 3361,1,269784)],.pk 958843 1 3 [(.sm 2,1,479421),(.sm 3,2,465974),(.pk 53269 12 2 [(.sm 23,1,4782),(.sm 193,1,5333)],1,896509)],.pk 962683 42 2 [(.sm 22921,1,80228)],.pk 971563 6 2 [(.sm 193,1,503270),(.sm 839,1,575394)],.pk 972403 258 2 [(.sm 3769,1,607364)],.pk 988963 78 2 [(.sm 31,1,248889),(.sm 409,1,860134)],.pk 994363 618 2 [(.sm 1609,1,48633)],.pk 1003963 894 2 [(.sm 1123,1,525086)],.pk 1004323 66 2 [(.sm 15217,1,333941)],.pk 1005643 594 2 [(.sm 1693,1,207477)],.pk 1009243 234 2 [(.sm 19,1,939780),(.sm 227,1,974729)],.pk 1015603 42 2 [(.sm 24181,1,125131)],.pk 1026043 1 3 [(.sm 2,1,513021),(.sm 3,1,980109),(.pk 171007 66 2 [(.sm 2591,1,7179)],1,7047)],.pk 1038523 1 2 [(.sm 2,1,519261),(.sm 3,1,29821),(.pk 173087 74 2 [(.sm 2339,1,25784)],1,32969)],.pk 1038643 66 2 [(.sm 15737,1,712734)]]
private lemma bgOK_20 : checkPockMatch bgCert_20 bgBlk_20 = true := by decide +kernel
private lemma bgPr_20 : ∀ p ∈ bgBlk_20, p.Prime := checkPockMatch_prime _ _ bgOK_20
private def bgBlk_21 : List ℕ := [1046203,1047283,1052563,1061323,1062643,1065643,1081723,1089523,1091443,1092163,1093243,1101283,1102483,1105603,1105963,1112323,1117243,1133683,1136203,1144483,1146763,1150603,1156483,1158643,1167763,1168243,1173163,1173283,1173883,1175803,1177843,1181203,1181443,1182403,1183003,1185403,1185523,1190923,1200643,1201483,1207123,1210123,1211923,1217443,1221523,1223083,1224163,1226083,1229443,1229563]
private def bgCert_21 : List PockCert := [.pk 1046203 1 2 [(.sm 2,1,523101),(.sm 3,1,955254),(.pk 174367 54 2 [(.sm 3229,1,73572)],1,83032)],.pk 1047283 138 2 [(.sm 7589,1,834080)],.pk 1052563 798 2 [(.sm 1319,1,679238)],.pk 1061323 1 3 [(.sm 2,1,530661),(.sm 3,1,799212),(.pk 176887 18 2 [(.sm 31,1,125436),(.sm 317,1,98693)],1,252210)],.pk 1062643 42 2 [(.sm 25301,1,326762)],.pk 1065643 582 2 [(.sm 1831,1,1042438)],.pk 1081723 1 2 [(.sm 2,1,540861),(.sm 3,1,758563),(.pk 180287 218 2 [(.sm 827,1,171047)],1,497936)],.pk 1089523 126 2 [(.sm 8647,1,691131)],.pk 1091443 66 2 [(.sm 23,1,583743),(.sm 719,1,1055031)],.pk 1092163 1 2 [(.sm 2,1,546081),(.sm 3,1,403896),(.pk 182027 26 2 [(.sm 7001,1,7278)],1,658765)],.pk 1093243 174 2 [(.sm 61,1,448015),(.sm 103,1,463630)],.pk 1101283 546 2 [(.sm 2017,1,790784)],.pk 1102483 414 2 [(.sm 2663,1,279084)],.pk 1105603 618 2 [(.sm 1789,1,127362)],.pk 1105963 858 2 [(.sm 1289,1,991764)],.pk 1112323 534 2 [(.sm 2083,1,839049)],.pk 1117243 126 2 [(.sm 8867,1,301332)],.pk 1133683 66 2 [(.sm 89,1,504314),(.sm 193,1,816680)],.pk 1136203 6 2 [(.sm 409,1,198457),(.sm 463,1,170681)],.pk 1144483 318 2 [(.sm 59,1,207759),(.sm 61,1,344571)],.pk 1146763 1 3 [(.sm 2,1,573381),(.sm 3,2,217168),(.pk 63709 12 2 [(.sm 5309,1,44044)],1,233916)],.pk 1150603 114 2 [(.sm 10093,1,585047)],.pk 1156483 846 2 [(.sm 1367,1,113640)],.pk 1158643 1062 2 [(.sm 1091,1,283113)],.pk 1167763 246 2 [(.sm 47,1,514486),(.sm 101,1,79764)],.pk 1168243 1 2 [(.sm 2,1,584121),(.sm 3,1,40475),(.pk 194707 18 2 [(.sm 29,1,181307),(.sm 373,1,185710)],1,927177)],.pk 1173163 1 5 [(.sm 2,1,586581),(.sm 3,1,533105),(.pk 195527 118 2 [(.sm 1657,1,71069)],1,1126684)],.pk 1173283 66 2 [(.sm 29,1,639175),(.sm 613,1,999024)],.pk 1173883 1074 2 [(.sm 1093,1,413721)],.pk 1175803 1 2 [(.sm 2,1,587901),(.sm 3,1,799980),(.pk 195967 38 5 [(.sm 3,3,37154),(.sm 191,1,56863)],1,933177)],.pk 1177843 1 2 [(.sm 2,1,588921),(.sm 3,1,45689),(.pk 196307 22 2 [(.sm 8923,1,57931)],1,710445)],.pk 1181203 726 2 [(.sm 1627,1,999378)],.pk 1181443 1 2 [(.sm 2,1,590721),(.sm 3,1,401760),(.pk 196907 1 2 [(.sm 2,1,98453),(.pk 98453 4 2 [(.sm 151,1,39942),(.sm 163,1,25831)],1,65636)],1,881394)],.pk 1182403 234 2 [(.sm 31,1,62401),(.sm 163,1,1126822)],.pk 1183003 426 2 [(.sm 2777,1,1040170)],.pk 1185403 1 2 [(.sm 2,1,592701),(.sm 3,1,507328),(.pk 197567 346 2 [(.sm 571,1,63207)],1,715005)],.pk 1185523 78 2 [(.sm 15199,1,1135336)],.pk 1190923 438 2 [(.sm 2719,1,245825)],.pk 1200643 102 2 [(.sm 79,1,1082704),(.sm 149,1,121337)],.pk 1201483 1 3 [(.sm 2,1,600741),(.sm 3,2,704222),(.pk 66749 44 3 [(.sm 37,1,32029),(.sm 41,1,29907)],1,891118)],.pk 1207123 42 2 [(.sm 41,1,316600),(.sm 701,1,1087981)],.pk 1210123 414 2 [(.sm 37,1,350166),(.sm 79,1,843787)],.pk 1211923 162 2 [(.sm 7481,1,569139)],.pk 1217443 1 3 [(.sm 2,1,608721),(.sm 3,1,436907),(.pk 202907 22 2 [(.sm 23,1,116154),(.sm 401,1,122065)],1,155525)],.pk 1221523 978 2 [(.sm 1249,1,696824)],.pk 1223083 126 2 [(.sm 17,1,247672),(.sm 571,1,1060316)],.pk 1224163 846 2 [(.sm 1447,1,1191785)],.pk 1226083 858 2 [(.sm 1429,1,546660)],.pk 1229443 138 2 [(.sm 59,1,64854),(.sm 151,1,109998)],.pk 1229563 18 2 [(.sm 83,1,1174663),(.sm 823,1,778507)]]
private lemma bgOK_21 : checkPockMatch bgCert_21 bgBlk_21 = true := by decide +kernel
private lemma bgPr_21 : ∀ p ∈ bgBlk_21, p.Prime := checkPockMatch_prime _ _ bgOK_21
private def bgBlk_22 : List ℕ := [1232683,1234843,1236643,1252843,1253323,1257163,1259563,1265923,1266163,1267723,1269283,1278163,1283563,1284043,1287883,1295563,1297243,1304803,1307923,1314163,1315723,1316923,1321363,1325803,1331443,1331683,1336003,1340083,1342723,1347763,1351243,1353043,1356763,1361443,1365163,1370683,1371763,1372243,1373563,1375243,1375723,1377043,1380283,1385563,1386643,1393123,1396723,1396963,1400803,1403443]
private def bgCert_22 : List PockCert := [.pk 1232683 66 2 [(.sm 19,1,931111),(.sm 983,1,888475)],.pk 1234843 1 2 [(.sm 2,1,617421),(.sm 3,1,540524),(.sm 7,1,926366),(.pk 29401 24 2 [(.sm 5,2,15035),(.sm 7,2,7843)],1,1203135)],.pk 1236643 66 2 [(.sm 41,1,531976),(.sm 457,1,71724)],.pk 1252843 1 2 [(.sm 2,1,626421),(.sm 3,1,860804),(.pk 208807 78 2 [(.sm 2677,1,176781)],1,99432)],.pk 1253323 522 2 [(.sm 7,4,653787)],.pk 1257163 6 2 [(.sm 191,1,930138),(.sm 1097,1,1114122)],.pk 1259563 1 3 [(.sm 2,1,629781),(.sm 3,1,265614),(.pk 209927 86 2 [(.sm 2441,1,66117)],1,880656)],.pk 1265923 238 2 [(.sm 3,3,388938),(.sm 197,1,776473)],.pk 1266163 246 2 [(.sm 5147,1,84594)],.pk 1267723 1 2 [(.sm 2,1,633861),(.sm 3,2,610014),(.pk 70429 12 2 [(.sm 5869,1,45078)],1,453428)],.pk 1269283 42 2 [(.sm 47,1,712594),(.sm 643,1,1031757)],.pk 1278163 306 2 [(.sm 4177,1,811470)],.pk 1283563 126 2 [(.sm 61,1,785047),(.sm 167,1,604682)],.pk 1284043 1 2 [(.sm 2,1,642021),(.sm 3,1,1008156),(.pk 214007 26 2 [(.sm 8231,1,64256)],1,224198)],.pk 1287883 1 2 [(.sm 2,1,643941),(.sm 3,2,623717),(.pk 71549 124 2 [(.sm 577,1,32976)],1,589396)],.pk 1295563 1 2 [(.sm 2,1,647781),(.sm 3,1,339978),(.pk 215927 214 2 [(.sm 1009,1,45511)],1,41129)],.pk 1297243 54 2 [(.sm 24023,1,578848)],.pk 1304803 54 2 [(.sm 73,1,889205),(.sm 331,1,55389)],.pk 1307923 462 3 [(.sm 19,1,580278),(.sm 149,1,310378)],.pk 1314163 1 2 [(.sm 2,1,657081),(.sm 3,2,601113),(.pk 73009 16 3 [(.sm 3,3,36582),(.sm 13,2,24724)],1,1079001)],.pk 1315723 618 2 [(.sm 2129,1,377322)],.pk 1316923 102 2 [(.sm 12911,1,981807)],.pk 1321363 126 2 [(.sm 10487,1,1256347)],.pk 1325803 894 2 [(.sm 1483,1,891164)],.pk 1331443 126 2 [(.sm 10567,1,645377)],.pk 1331683 66 2 [(.sm 20177,1,960056)],.pk 1336003 642 2 [(.sm 2081,1,1081666)],.pk 1340083 1 2 [(.sm 2,1,670041),(.sm 3,2,815416),(.pk 74449 99 13 [(.sm 2,4,37224),(.sm 47,1,9273)],1,100707)],.pk 1342723 354 2 [(.sm 3793,1,1187461)],.pk 1347763 78 2 [(.sm 37,1,469493),(.sm 467,1,1178750)],.pk 1351243 38 2 [(.sm 3,4,451439),(.sm 439,1,1102430)],.pk 1353043 1 3 [(.sm 2,1,676521),(.sm 3,2,695831),(.pk 75169 29 7 [(.sm 2,5,37584),(.sm 3,4,28708)],1,1235958)],.pk 1356763 66 2 [(.sm 61,1,440487),(.sm 337,1,695339)],.pk 1361443 1 3 [(.sm 2,1,680721),(.sm 3,1,1024729),(.pk 226907 1 2 [(.sm 2,1,113453),(.pk 113453 4 2 [(.sm 113,1,86826),(.sm 251,1,61858)],1,75636)],1,787318)],.pk 1365163 618 2 [(.sm 47,2,137517)],.pk 1370683 162 2 [(.sm 8461,1,533951)],.pk 1371763 266 2 [(.sm 3,3,525622),(.sm 191,1,877395)],.pk 1372243 1 2 [(.sm 2,1,686121),(.sm 3,1,904973),(.pk 228707 346 2 [(.sm 661,1,176485)],1,239598)],.pk 1373563 18 2 [(.sm 137,1,832103),(.sm 557,1,605348)],.pk 1375243 66 2 [(.sm 67,1,565168),(.sm 311,1,76803)],.pk 1375723 414 2 [(.sm 3323,1,377542)],.pk 1377043 1 2 [(.sm 2,1,688521),(.sm 3,1,1317249),(.pk 229507 174 2 [(.sm 1319,1,108303)],1,502730)],.pk 1380283 1 2 [(.sm 2,1,690141),(.sm 3,1,1190129),(.pk 230047 138 2 [(.sm 1667,1,91681)],1,1292646)],.pk 1385563 174 2 [(.sm 7963,1,592435)],.pk 1386643 1 2 [(.sm 2,1,693321),(.sm 3,1,684308),(.pk 231107 1 2 [(.sm 2,1,115553),(.pk 115553 23 3 [(.sm 2,5,57776),(.sm 157,1,14079)],1,77036)],1,638296)],.pk 1393123 1 2 [(.sm 2,1,696561),(.sm 3,1,508486),(.pk 232187 34 2 [(.sm 6829,1,176214)],1,1039314)],.pk 1396723 786 2 [(.sm 1777,1,1200949)],.pk 1396963 126 2 [(.sm 11087,1,1144262)],.pk 1400803 78 2 [(.sm 17959,1,1380708)],.pk 1403443 1 2 [(.sm 2,1,701721),(.sm 3,2,254255),(.pk 77969 176 2 [(.sm 443,1,42491)],1,1039218)]]
private lemma bgOK_22 : checkPockMatch bgCert_22 bgBlk_22 = true := by decide +kernel
private lemma bgPr_22 : ∀ p ∈ bgBlk_22, p.Prime := checkPockMatch_prime _ _ bgOK_22
private def bgBlk_23 : List ℕ := [1405363,1406683,1411243,1415803,1419403,1422523,1423483,1423843,1424443,1432243,1436803,1453603,1457803,1459963,1461403,1461763,1462723,1463563,1471123,1474243,1482763,1484563,1494643,1496563,1501363,1505323,1516843,1520683,1530523,1533163,1540003,1540243,1540963,1552123,1552963,1565203,1565323,1566883,1570603,1572643,1574563,1580203,1583203,1584283,1587283,1590643,1592923,1593643,1599523,1600243]
private def bgCert_23 : List PockCert := [.pk 1405363 1 11 [(.sm 2,1,702681),(.sm 3,1,265622),(.sm 7,1,203772),(.pk 33461 140 2 [(.sm 239,1,5608)],1,879767)],.pk 1406683 306 2 [(.sm 4597,1,889441)],.pk 1411243 1 2 [(.sm 2,1,705621),(.sm 3,1,1018019),(.sm 7,1,594150),(.pk 33601 21 11 [(.sm 2,6,16800),(.sm 5,2,19327)],1,138088)],.pk 1415803 1 3 [(.sm 2,1,707901),(.sm 3,1,1335697),(.pk 235967 254 2 [(.sm 929,1,53303)],1,1316619)],.pk 1419403 1086 2 [(.sm 1307,1,715786)],.pk 1422523 486 2 [(.sm 2927,1,539584)],.pk 1423483 402 2 [(.sm 3541,1,130265)],.pk 1423843 174 2 [(.sm 7,2,804531),(.sm 167,1,24004)],.pk 1424443 6 2 [(.sm 199,1,1088664),(.sm 1193,1,1118312)],.pk 1432243 14 3 [(.sm 3,5,1366406),(.sm 421,1,748698)],.pk 1436803 258 2 [(.sm 5569,1,902667)],.pk 1453603 102 2 [(.sm 14251,1,691476)],.pk 1457803 1 2 [(.sm 2,1,728901),(.sm 3,2,89431),(.pk 80989 204 2 [(.sm 397,1,46958)],1,38683)],.pk 1459963 126 2 [(.sm 11587,1,64559)],.pk 1461403 62 2 [(.sm 3,5,1401880),(.sm 97,1,210117)],.pk 1461763 18 2 [(.sm 17,2,23201),(.sm 281,1,926180)],.pk 1462723 1 2 [(.sm 2,1,731361),(.sm 3,1,953263),(.pk 243787 246 2 [(.sm 991,1,78884)],1,534010)],.pk 1463563 54 2 [(.sm 27103,1,541388)],.pk 1471123 2 2 [(.sm 3,6,527891),(.sm 1009,1,849418)],.pk 1474243 462 2 [(.sm 3191,1,394768)],.pk 1482763 6 2 [(.sm 421,1,102204),(.sm 587,1,1257058)],.pk 1484563 1086 2 [(.sm 1367,1,1158920)],.pk 1494643 1 2 [(.sm 2,1,747321),(.sm 3,1,876996),(.pk 249107 22 2 [(.sm 13,2,189136),(.sm 67,1,217694)],1,47449)],.pk 1496563 1 3 [(.sm 2,1,748281),(.sm 3,1,656062),(.pk 249427 54 2 [(.sm 31,1,186781),(.sm 149,1,3000)],1,569434)],.pk 1501363 54 2 [(.sm 27803,1,1238864)],.pk 1505323 126 2 [(.sm 13,1,727255),(.sm 919,1,1367827)],.pk 1516843 306 2 [(.sm 4957,1,742688)],.pk 1520683 1 2 [(.sm 2,1,760341),(.sm 3,1,932355),(.pk 253447 318 2 [(.sm 797,1,154280)],1,555170)],.pk 1530523 378 2 [(.sm 4049,1,1159984)],.pk 1533163 102 2 [(.sm 15031,1,331843)],.pk 1540003 258 2 [(.sm 47,1,1055327),(.sm 127,1,1028723)],.pk 1540243 594 2 [(.sm 2593,1,68658)],.pk 1540963 1062 2 [(.sm 1451,1,1200536)],.pk 1552123 286 3 [(.sm 3,4,173061),(.sm 67,1,1048713)],.pk 1552963 1 3 [(.sm 2,1,776481),(.sm 3,1,219788),(.pk 258827 254 2 [(.sm 1019,1,234296)],1,659156)],.pk 1565203 6 2 [(.sm 353,1,523158),(.sm 739,1,1488591)],.pk 1565323 66 2 [(.sm 37,1,408803),(.sm 641,1,595348)],.pk 1566883 1 3 [(.sm 2,1,783441),(.sm 3,2,468249),(.pk 87049 104 2 [(.sm 3,3,74719),(.sm 31,1,83583)],1,1416455)],.pk 1570603 66 2 [(.sm 53,1,820288),(.sm 449,1,788577)],.pk 1572643 1 3 [(.sm 2,1,786321),(.sm 3,3,638239),(.pk 29123 2 2 [(.sm 14561,1,9708)],1,324484)],.pk 1574563 66 2 [(.sm 23857,1,345599)],.pk 1580203 702 2 [(.sm 2251,1,1032265)],.pk 1583203 1 2 [(.sm 2,1,791601),(.sm 3,1,60818),(.pk 263867 1 2 [(.sm 2,1,131933),(.pk 131933 1 2 [(.sm 2,2,65966),(.pk 32983 138 2 [(.sm 239,1,9383)],1,114342)],1,87956)],1,728776)],.pk 1584283 42 2 [(.sm 67,1,350447),(.sm 563,1,1488375)],.pk 1587283 822 2 [(.sm 1931,1,1579011)],.pk 1590643 342 2 [(.sm 4651,1,89969)],.pk 1592923 114 2 [(.sm 89,1,1218295),(.sm 157,1,953287)],.pk 1593643 1 2 [(.sm 2,1,796821),(.sm 3,1,521985),(.pk 265607 22 2 [(.sm 12073,1,6711)],1,961245)],.pk 1599523 1 2 [(.sm 2,1,799761),(.sm 3,1,691795),(.pk 266587 6 2 [(.sm 157,1,38236),(.sm 283,1,156497)],1,1497966)],.pk 1600243 294 2 [(.sm 5443,1,392961)]]
private lemma bgOK_23 : checkPockMatch bgCert_23 bgBlk_23 = true := by decide +kernel
private lemma bgPr_23 : ∀ p ∈ bgBlk_23, p.Prime := checkPockMatch_prime _ _ bgOK_23
private def bgBlk_24 : List ℕ := [1606123,1609843,1613323,1618003,1620523,1623163,1623883,1629643,1631683,1634923,1655323,1655683,1668883,1673563,1674643,1675963,1676083,1676923,1678363,1685323,1707163,1707523,1708963,1720363,1720603,1727563,1727683,1737523,1744243,1748563,1750123,1758403,1765843,1767523,1779403,1781803,1785643,1786843,1789003,1789483,1795363,1798723,1803523,1808083,1808803,1811323,1811443,1813843,1815043,1816963]
private def bgCert_24 : List PockCert := [.pk 1606123 54 2 [(.sm 7,2,206828),(.sm 607,1,1568810)],.pk 1609843 78 2 [(.sm 20639,1,1105031)],.pk 1613323 846 2 [(.sm 1907,1,305012)],.pk 1618003 54 2 [(.sm 19,2,604587),(.sm 83,1,1445523)],.pk 1620523 18 2 [(.sm 197,1,12569),(.sm 457,1,40248)],.pk 1623163 1 5 [(.sm 2,1,811581),(.sm 3,1,142169),(.pk 270527 46 2 [(.sm 5881,1,154303)],1,661254)],.pk 1623883 78 2 [(.sm 109,1,1509325),(.sm 191,1,716059)],.pk 1629643 138 2 [(.sm 7,2,262534),(.sm 241,1,850530)],.pk 1631683 234 2 [(.sm 19,1,1502986),(.sm 367,1,1234487)],.pk 1634923 1098 2 [(.sm 1489,1,658610)],.pk 1655323 6 2 [(.sm 263,1,1227618),(.sm 1049,1,602426)],.pk 1655683 42 2 [(.sm 79,1,712051),(.sm 499,1,688428)],.pk 1668883 1 5 [(.sm 2,1,834441),(.sm 3,1,748958),(.pk 278147 22 2 [(.sm 47,1,57958),(.sm 269,1,260566)],1,541447)],.pk 1673563 66 2 [(.sm 25357,1,550661)],.pk 1674643 474 2 [(.sm 3533,1,929635)],.pk 1675963 306 2 [(.sm 5477,1,1217843)],.pk 1676083 6 3 [(.sm 409,1,1272799),(.sm 683,1,911324)],.pk 1676923 78 2 [(.sm 21499,1,1392851)],.pk 1678363 42 2 [(.sm 89,1,272952),(.sm 449,1,1492134)],.pk 1685323 1 2 [(.sm 2,1,842661),(.sm 3,2,1288820),(.pk 93629 4 2 [(.sm 89,1,41335),(.sm 263,1,4419)],1,744725)],.pk 1707163 1 2 [(.sm 2,1,853581),(.sm 3,1,1591603),(.pk 284527 22 2 [(.sm 3,3,180778),(.sm 479,1,13742)],1,623250)],.pk 1707523 1 2 [(.sm 2,1,853761),(.sm 3,1,936277),(.pk 284587 1 2 [(.sm 2,1,142293),(.sm 3,1,1110),(.pk 47431 90 2 [(.sm 17,1,28270),(.sm 31,1,10895)],1,266518)],1,1355177)],.pk 1708963 246 2 [(.sm 6947,1,725697)],.pk 1720363 1 2 [(.sm 2,1,860181),(.sm 3,1,600782),(.sm 7,1,349573),(.pk 40961 5 3 [(.sm 2,13,20480)],1,1328983)],.pk 1720603 494 2 [(.sm 3,4,88015),(.sm 43,1,258360)],.pk 1727563 498 2 [(.sm 3469,1,865703)],.pk 1727683 66 2 [(.sm 26177,1,1548026)],.pk 1737523 18 2 [(.sm 83,1,930278),(.sm 1163,1,554155)],.pk 1744243 1 2 [(.sm 2,1,872121),(.sm 3,1,749619),(.pk 290707 78 2 [(.sm 3727,1,206861)],1,138432)],.pk 1748563 678 2 [(.sm 2579,1,1128808)],.pk 1750123 198 2 [(.sm 8839,1,765995)],.pk 1758403 1 2 [(.sm 2,1,879201),(.sm 3,3,417282),(.pk 32563 134 2 [(.sm 3,5,11563)],1,681582)],.pk 1765843 78 2 [(.sm 22639,1,1756618)],.pk 1767523 354 2 [(.sm 4993,1,974560)],.pk 1779403 426 2 [(.sm 4177,1,541301)],.pk 1781803 198 2 [(.sm 8999,1,67405)],.pk 1785643 1 5 [(.sm 2,1,892821),(.sm 3,1,1071231),(.pk 297607 6 2 [(.sm 193,1,184501),(.sm 257,1,2531)],1,444925)],.pk 1786843 954 2 [(.sm 1873,1,1556281)],.pk 1789003 342 2 [(.sm 5231,1,1647461)],.pk 1789483 1 2 [(.sm 2,1,894741),(.sm 3,1,678885),(.pk 298247 26 2 [(.sm 11471,1,254798)],1,56809)],.pk 1795363 438 2 [(.sm 4099,1,772665)],.pk 1798723 1 2 [(.sm 2,1,899361),(.sm 3,2,1344156),(.pk 99929 8 2 [(.sm 12491,1,70930)],1,379845)],.pk 1803523 966 2 [(.sm 1867,1,756567)],.pk 1808083 162 2 [(.sm 11161,1,512079)],.pk 1808803 18 2 [(.sm 317,2,863614)],.pk 1811323 486 2 [(.sm 3727,1,1643223)],.pk 1811443 1 3 [(.sm 2,1,905721),(.sm 3,1,1641644),(.pk 301907 22 2 [(.sm 13723,1,116569)],1,151783)],.pk 1813843 1 3 [(.sm 2,1,906921),(.sm 3,2,1082849),(.pk 100769 32 2 [(.sm 47,1,66195),(.sm 67,1,26441)],1,848021)],.pk 1815043 1 2 [(.sm 2,1,907521),(.sm 3,1,1770475),(.pk 302507 1 2 [(.sm 2,1,151253),(.pk 151253 1 2 [(.sm 2,2,75626),(.pk 37813 12 2 [(.sm 23,1,9938),(.sm 137,1,29877)],1,131086)],1,100836)],1,835496)],.pk 1816963 1 3 [(.sm 2,1,908481),(.sm 3,1,872625),(.sm 7,1,1583680),(.pk 43261 60 2 [(.sm 7,1,14538),(.sm 103,1,7070)],1,980031)]]
private lemma bgOK_24 : checkPockMatch bgCert_24 bgBlk_24 = true := by decide +kernel
private lemma bgPr_24 : ∀ p ∈ bgBlk_24, p.Prime := checkPockMatch_prime _ _ bgOK_24
private def bgBlk_25 : List ℕ := [1825963,1830523,1840723,1840843,1843843,1853443,1854763,1862923,1866283,1867123,1888483,1892203,1901563,1901923,1918363,1920883,1922803,1924003,1928203,1929043,1941763,1950043,1952323,1964203,1964323,1972483,1973563,1976563,1978363,1983643,1992763,1993363,1993963,2017003,2019403,2021203,2029243,2029483,2031163,2037043,2038123,2042083,2053603,2056603,2058163,2066203,2070883,2073163,2080363,2084443]
private def bgCert_25 : List PockCert := [.pk 1825963 186 2 [(.sm 9817,1,744759)],.pk 1830523 426 2 [(.sm 4297,1,502423)],.pk 1840723 78 2 [(.sm 23599,1,382378)],.pk 1840843 558 2 [(.sm 3299,1,90823)],.pk 1843843 462 2 [(.sm 13,1,719907),(.sm 307,1,724128)],.pk 1853443 34 3 [(.sm 3,4,1824745),(.sm 673,1,1227946)],.pk 1854763 546 2 [(.sm 43,1,317803),(.sm 79,1,598416)],.pk 1862923 6 2 [(.sm 251,1,1785062),(.sm 1237,1,56423)],.pk 1866283 1 2 [(.sm 2,1,933141),(.sm 3,1,1307150),(.sm 11,1,377405),(.pk 28277 4 2 [(.sm 7069,1,13196)],1,272561)],.pk 1867123 846 2 [(.sm 2207,1,204690)],.pk 1888483 1 2 [(.sm 2,1,944241),(.sm 3,1,1566591),(.pk 314747 482 2 [(.sm 653,1,291032)],1,1139085)],.pk 1892203 1326 2 [(.sm 1427,1,60208)],.pk 1901563 78 2 [(.sm 24379,1,1254490)],.pk 1901923 1 2 [(.sm 2,1,950961),(.sm 3,1,1158022),(.sm 11,1,1203514),(.pk 28817 16 2 [(.sm 1801,1,1065)],1,184441)],.pk 1918363 1 2 [(.sm 2,1,959181),(.sm 3,1,1891998),(.pk 319727 22 2 [(.sm 14533,1,272839)],1,883056)],.pk 1920883 6 2 [(.sm 389,1,397820),(.sm 823,1,1083207)],.pk 1922803 714 2 [(.sm 2693,1,1512542)],.pk 1924003 18 3 [(.sm 89,1,1751039),(.sm 1201,1,852492)],.pk 1928203 1 3 [(.sm 2,1,964101),(.sm 3,1,236772),(.pk 321367 114 2 [(.sm 2819,1,168209)],1,903183)],.pk 1929043 54 2 [(.sm 139,1,799748),(.sm 257,1,750015)],.pk 1941763 114 2 [(.sm 17033,1,768712)],.pk 1950043 246 2 [(.sm 7927,1,1032384)],.pk 1952323 642 2 [(.sm 3041,1,755751)],.pk 1964203 6 2 [(.sm 467,1,536851),(.sm 701,1,1394470)],.pk 1964323 1098 2 [(.sm 1789,1,178088)],.pk 1972483 6 2 [(.sm 547,1,1156756),(.sm 601,1,181542)],.pk 1973563 582 2 [(.sm 3391,1,848473)],.pk 1976563 98 3 [(.sm 3,5,305292),(.sm 83,1,540415)],.pk 1978363 18 2 [(.sm 131,1,848055),(.sm 839,1,1952844)],.pk 1983643 1 3 [(.sm 2,1,991821),(.sm 3,1,501041),(.pk 330607 18 2 [(.sm 18367,1,256430)],1,1844679)],.pk 1992763 162 2 [(.sm 12301,1,568991)],.pk 1993363 1302 2 [(.sm 1531,1,1968574)],.pk 1993963 138 2 [(.sm 14449,1,1339108)],.pk 2017003 78 2 [(.sm 19,1,1210623),(.sm 1361,1,1636702)],.pk 2019403 1386 2 [(.sm 31,1,1624489),(.sm 47,1,2018405)],.pk 2021203 1 3 [(.sm 2,1,1010601),(.sm 3,2,1095076),(.pk 112289 29 3 [(.sm 2,5,56144),(.sm 11,2,58151)],1,1808878)],.pk 2029243 1 5 [(.sm 2,1,1014621),(.sm 3,1,972062),(.pk 338207 22 2 [(.sm 15373,1,147595)],1,1378415)],.pk 2029483 702 2 [(.sm 7,2,1241611),(.sm 59,1,1082311)],.pk 2031163 42 2 [(.sm 137,1,1616924),(.sm 353,1,1808889)],.pk 2037043 238 2 [(.sm 3,3,415048),(.sm 317,1,959209)],.pk 2038123 46 2 [(.sm 3,4,1895343),(.sm 547,1,510620)],.pk 2042083 126 2 [(.sm 19,1,1287919),(.sm 853,1,1621072)],.pk 2053603 1 3 [(.sm 2,1,1026801),(.sm 3,2,1640931),(.pk 114089 104 2 [(.sm 1097,1,60461)],1,1224790)],.pk 2056603 186 2 [(.sm 11057,1,1662751)],.pk 2058163 222 2 [(.sm 73,1,601596),(.sm 127,1,1542769)],.pk 2066203 54 2 [(.sm 83,1,1301673),(.sm 461,1,185852)],.pk 2070883 198 2 [(.sm 10459,1,621015)],.pk 2073163 546 2 [(.sm 3797,1,1548976)],.pk 2080363 222 2 [(.sm 9371,1,187520)],.pk 2084443 438 2 [(.sm 4759,1,1227485)]]
private lemma bgOK_25 : checkPockMatch bgCert_25 bgBlk_25 = true := by decide +kernel
private lemma bgPr_25 : ∀ p ∈ bgBlk_25, p.Prime := checkPockMatch_prime _ _ bgOK_25
private def bgBlk_26 : List ℕ := [2097523,2101243,2103403,2104363,2104723,2105203,2107603,2111803,2113843,2118283,2120203,2123083,2123683,2125603,2128603,2128963,2140603,2141803,2151283,2151403,2157763,2170603,2170723,2180683,2186563,2187043,2199523,2200483,2200843,2203963,2205883,2207203,2207323,2212003,2212123,2233123,2235283,2237563,2240323,2242843,2243803,2244883,2245483,2248123,2250043,2259643,2263243,2263483,2267203,2267563]
private def bgCert_26 : List PockCert := [.pk 2097523 378 2 [(.sm 31,1,488288),(.sm 179,1,1288007)],.pk 2101243 858 2 [(.sm 31,1,735863),(.sm 79,1,1783366)],.pk 2103403 42 2 [(.sm 61,1,1904900),(.sm 821,1,299540)],.pk 2104363 234 2 [(.sm 17,1,98764),(.sm 23,2,125875)],.pk 2104723 1 3 [(.sm 2,1,1052361),(.sm 3,2,1847915),(.pk 116929 63 11 [(.sm 2,6,58464),(.sm 29,1,32443)],1,1998956)],.pk 2105203 66 2 [(.sm 167,1,2023145),(.sm 191,1,816446)],.pk 2107603 126 2 [(.sm 43,1,355807),(.sm 389,1,600454)],.pk 2111803 66 3 [(.sm 7,2,1189837),(.sm 653,1,993608)],.pk 2113843 6 2 [(.sm 571,1,1265004),(.sm 617,1,961077)],.pk 2118283 1 2 [(.sm 2,1,1059141),(.sm 3,1,1726308),(.pk 353047 174 2 [(.sm 2029,1,52785)],1,1681177)],.pk 2120203 378 2 [(.sm 71,1,1068584),(.sm 79,1,1727447)],.pk 2123083 234 2 [(.sm 43,1,970375),(.sm 211,1,960127)],.pk 2123683 66 2 [(.sm 23,1,1402073),(.sm 1399,1,658958)],.pk 2125603 162 2 [(.sm 13121,1,845139)],.pk 2128603 42 2 [(.sm 59,1,1708836),(.sm 859,1,1317096)],.pk 2128963 1 2 [(.sm 2,1,1064481),(.sm 3,1,1324178),(.sm 11,1,861886),(.pk 32257 63 5 [(.sm 2,9,16128)],1,543899)],.pk 2140603 1182 2 [(.sm 1811,1,102280)],.pk 2141803 26 2 [(.sm 3,6,759922),(.sm 113,1,1560093)],.pk 2151283 714 2 [(.sm 23,1,1141678),(.sm 131,1,647213)],.pk 2151403 66 2 [(.sm 37,1,27735),(.sm 881,1,1279429)],.pk 2157763 642 2 [(.sm 3361,1,1075901)],.pk 2170603 414 2 [(.sm 7,2,1558628),(.sm 107,1,794275)],.pk 2170723 1 2 [(.sm 2,1,1085361),(.sm 3,1,2019088),(.pk 361787 74 2 [(.sm 4889,1,242328)],1,1309325)],.pk 2180683 14 2 [(.sm 3,5,1754589),(.sm 641,1,149179)],.pk 2186563 42 2 [(.sm 79,1,1829621),(.sm 659,1,341430)],.pk 2187043 858 2 [(.sm 2549,1,1947610)],.pk 2199523 78 2 [(.sm 163,1,1391845),(.sm 173,1,1780360)],.pk 2200483 774 2 [(.sm 2843,1,1288803)],.pk 2200843 126 2 [(.sm 17467,1,1515822)],.pk 2203963 114 2 [(.sm 19333,1,1724097)],.pk 2205883 738 2 [(.sm 7,2,1533800),(.sm 61,1,1664699)],.pk 2207203 1 2 [(.sm 2,1,1103601),(.sm 3,1,1215002),(.pk 367867 18 2 [(.sm 107,1,79658),(.sm 191,1,187820)],1,1121119)],.pk 2207323 234 2 [(.sm 9433,1,1393644)],.pk 2212003 598 3 [(.sm 3,3,1287105),(.sm 137,1,773544)],.pk 2212123 6 2 [(.sm 11,3,295248),(.sm 277,1,69907)],.pk 2233123 1338 2 [(.sm 1669,1,1750234)],.pk 2235283 294 2 [(.sm 7603,1,652736)],.pk 2237563 1 2 [(.sm 2,1,1118781),(.sm 3,2,553941),(.pk 124309 108 2 [(.sm 1151,1,112157)],1,81268)],.pk 2240323 42 2 [(.sm 41,1,1603606),(.sm 1301,1,1652530)],.pk 2242843 1 5 [(.sm 2,1,1121421),(.sm 3,1,1232412),(.sm 7,1,2064278),(.pk 53401 24 2 [(.sm 5,2,8771),(.sm 89,1,34100)],1,463910)],.pk 2243803 1 3 [(.sm 2,1,1121901),(.sm 3,1,2135657),(.sm 11,1,1965786),(.pk 33997 12 2 [(.sm 2833,1,11598)],1,1931622)],.pk 2244883 822 2 [(.sm 2731,1,747027)],.pk 2245483 162 2 [(.sm 83,1,1600524),(.sm 167,1,745842)],.pk 2248123 1 5 [(.sm 2,1,1124061),(.sm 3,1,338680),(.pk 374687 26 2 [(.sm 14411,1,128656)],1,915854)],.pk 2250043 186 2 [(.sm 12097,1,1674511)],.pk 2259643 462 2 [(.sm 67,1,1682117),(.sm 73,1,463018)],.pk 2263243 114 2 [(.sm 19853,1,1483101)],.pk 2263483 234 2 [(.sm 17,1,2203401),(.sm 569,1,1883938)],.pk 2267203 966 2 [(.sm 2347,1,479607)],.pk 2267563 1122 2 [(.sm 43,1,1206886),(.sm 47,1,1988632)]]
private lemma bgOK_26 : checkPockMatch bgCert_26 bgBlk_26 = true := by decide +kernel
private lemma bgPr_26 : ∀ p ∈ bgBlk_26, p.Prime := checkPockMatch_prime _ _ bgOK_26
private def bgBlk_27 : List ℕ := [2272483,2272603,2275243,2275363,2275723,2280283,2280403,2289163,2291683,2295763,2298763,2305363,2308963,2311123,2312923,2314843,2317363,2328523,2338123,2339683,2342443,2343763,2352043,2354083,2354203,2354923,2355883,2360203,2364643,2368843,2372443,2385883,2390803,2390923,2392003,2394163,2396323,2396803,2396923,2410483,2412763,2417083,2419603,2430163,2512843,2528923,2545603,2570083,2572243,2642323]
private def bgCert_27 : List PockCert := [.pk 2272483 1 5 [(.sm 2,1,1136241),(.sm 3,3,1868979),(.pk 42083 106 2 [(.sm 397,1,36259)],1,638712)],.pk 2272603 6 2 [(.sm 521,1,2177123),(.sm 727,1,1569738)],.pk 2275243 1 2 [(.sm 2,1,1137621),(.sm 3,1,295630),(.pk 379207 18 2 [(.sm 21067,1,174220)],1,1155679)],.pk 2275363 1494 2 [(.sm 1523,1,1219415)],.pk 2275723 918 2 [(.sm 37,1,43607),(.sm 67,1,791300)],.pk 2280283 1 5 [(.sm 2,1,1140141),(.sm 3,1,395982),(.pk 380047 582 2 [(.sm 653,1,71054)],1,547157)],.pk 2280403 18 2 [(.sm 151,1,382756),(.sm 839,1,1801237)],.pk 2289163 1 2 [(.sm 2,1,1144581),(.sm 3,1,274734),(.pk 381527 1 5 [(.sm 2,1,190763),(.pk 190763 286 2 [(.sm 23,1,78262),(.sm 29,1,97013)],1,15897)],1,1380765)],.pk 2291683 1158 2 [(.sm 1979,1,1474109)],.pk 2295763 42 2 [(.sm 47,1,1367262),(.sm 1163,1,845216)],.pk 2298763 1 2 [(.sm 2,1,1149381),(.sm 3,2,1385171),(.pk 127709 28 2 [(.sm 4561,1,94611)],1,228076)],.pk 2305363 1 2 [(.sm 2,1,1152681),(.sm 3,1,1396315),(.pk 384227 1 2 [(.sm 2,1,192113),(.pk 192113 16 2 [(.sm 12007,1,48627)],1,128076)],1,1719874)],.pk 2308963 1 3 [(.sm 2,1,1154481),(.sm 3,1,2028091),(.pk 384827 26 3 [(.sm 19,2,259623),(.sm 41,1,162063)],1,447203)],.pk 2311123 66 2 [(.sm 19,2,65787),(.sm 97,1,1148538)],.pk 2312923 6 2 [(.sm 397,1,1930695),(.sm 971,1,1690907)],.pk 2314843 1158 2 [(.sm 1999,1,477164)],.pk 2317363 1 5 [(.sm 2,1,1158681),(.sm 3,1,441086),(.pk 386227 18 2 [(.sm 43,1,380526),(.sm 499,1,249388)],1,278398)],.pk 2328523 1 3 [(.sm 2,1,1164261),(.sm 3,1,1573240),(.sm 7,1,2078508),(.pk 55441 35 19 [(.sm 2,4,27720),(.sm 3,2,40126),(.sm 11,1,16241)],1,1890068)],.pk 2338123 1 3 [(.sm 2,1,1169061),(.sm 3,1,1041562),(.pk 389687 22 2 [(.sm 17713,1,311546)],1,735481)],.pk 2339683 1 2 [(.sm 2,1,1169841),(.sm 3,1,1416461),(.pk 389947 102 2 [(.sm 3823,1,180862)],1,854170)],.pk 2342443 1 2 [(.sm 2,1,1171221),(.sm 3,1,2251325),(.pk 390407 1 5 [(.sm 2,1,195203),(.pk 195203 14 2 [(.sm 73,1,109622),(.sm 191,1,164605)],1,16267)],1,408998)],.pk 2343763 1 3 [(.sm 2,1,1171881),(.sm 3,3,1020577),(.pk 43403 2 2 [(.sm 21701,1,14468)],1,2074961)],.pk 2352043 1386 2 [(.sm 1697,1,1110685)],.pk 2354083 1 2 [(.sm 2,1,1177041),(.sm 3,1,978418),(.pk 392347 18 2 [(.sm 71,1,40045),(.sm 307,1,101500)],1,186832)],.pk 2354203 558 2 [(.sm 4219,1,2001391)],.pk 2354923 1 3 [(.sm 2,1,1177461),(.sm 3,2,2306484),(.pk 130829 1 2 [(.sm 2,2,65414),(.pk 32707 18 2 [(.sm 23,1,17928),(.sm 79,1,242)],1,8722)],1,2112063)],.pk 2355883 1 2 [(.sm 2,1,1177941),(.sm 3,1,93443),(.pk 392647 186 2 [(.sm 2111,1,221018)],1,1196639)],.pk 2360203 1 19 [(.sm 2,1,1180101),(.sm 3,1,882644),(.sm 13,1,1750964),(.pk 30259 18 2 [(.sm 41,2,15226)],1,1694263)],.pk 2364643 18 2 [(.sm 7,3,2311149),(.sm 383,1,2060625)],.pk 2368843 1 3 [(.sm 2,1,1184421),(.sm 3,1,958594),(.sm 7,1,497498),(.pk 56401 48 2 [(.sm 5,2,47583),(.sm 47,1,56211)],1,2127588)],.pk 2372443 1 2 [(.sm 2,1,1186221),(.sm 3,1,1925380),(.pk 395407 198 2 [(.sm 1997,1,264451)],1,866130)],.pk 2385883 782 3 [(.sm 3,3,1861453),(.sm 113,1,1908760)],.pk 2390803 1 2 [(.sm 2,1,1195401),(.sm 3,1,1395352),(.pk 398467 54 2 [(.sm 47,1,269814),(.sm 157,1,89929)],1,2239006)],.pk 2390923 342 2 [(.sm 6991,1,777199)],.pk 2392003 306 2 [(.sm 7817,1,53290)],.pk 2394163 414 2 [(.sm 5783,1,1500071)],.pk 2396323 1206 2 [(.sm 1987,1,2002046)],.pk 2396803 1086 2 [(.sm 2207,1,2170416)],.pk 2396923 1518 2 [(.sm 1579,1,511524)],.pk 2410483 1446 2 [(.sm 1667,1,395135)],.pk 2412763 66 2 [(.sm 139,1,1781681),(.sm 263,1,347526)],.pk 2417083 1 2 [(.sm 2,1,1208541),(.sm 3,1,486911),(.pk 402847 1 3 [(.sm 2,1,201423),(.sm 3,1,50634),(.pk 67141 180 2 [(.sm 373,1,34111)],1,297155)],1,191832)],.pk 2419603 1 3 [(.sm 2,1,1209801),(.sm 3,1,1639593),(.pk 403267 1 5 [(.sm 2,1,201633),(.sm 3,1,46493),(.pk 67211 110 2 [(.sm 13,1,60594),(.sm 47,1,33396)],1,147560)],1,1133358)],.pk 2430163 1134 2 [(.sm 2143,1,2200788)],.pk 2512843 138 2 [(.sm 131,1,1107853),(.sm 139,1,1473194)],.pk 2528923 1 2 [(.sm 2,1,1264461),(.sm 3,1,495110),(.sm 11,1,1881518),(.pk 38317 12 2 [(.sm 31,1,35663),(.sm 103,1,37213)],1,2157057)],.pk 2545603 1 2 [(.sm 2,1,1272801),(.sm 3,1,1914189),(.pk 424267 186 2 [(.sm 2281,1,128517)],1,202032)],.pk 2570083 1074 2 [(.sm 2393,1,1811298)],.pk 2572243 174 2 [(.sm 14783,1,2137709)],.pk 2642323 1194 2 [(.sm 2213,1,1291188)]]
private lemma bgOK_27 : checkPockMatch bgCert_27 bgBlk_27 = true := by decide +kernel
private lemma bgPr_27 : ∀ p ∈ bgBlk_27, p.Prime := checkPockMatch_prime _ _ bgOK_27
private def bgBlk_28 : List ℕ := [2886643,2900683,3104683,3272083,3595363]
private def bgCert_28 : List PockCert := [.pk 2886643 198 2 [(.sm 61,1,294217),(.sm 239,1,2240942)],.pk 2900683 1 3 [(.sm 2,1,1450341),(.sm 3,2,2193598),(.pk 161149 156 2 [(.sm 1033,1,95694)],1,2127545)],.pk 3104683 1218 2 [(.sm 2549,1,1814224)],.pk 3272083 726 2 [(.sm 4507,1,1317932)],.pk 3595363 174 2 [(.sm 20663,1,1411826)]]
private lemma bgOK_28 : checkPockMatch bgCert_28 bgBlk_28 = true := by decide +kernel
private lemma bgPr_28 : ∀ p ∈ bgBlk_28, p.Prime := checkPockMatch_prime _ _ bgOK_28

private def primeBlocks : List (List ℕ) := [smBlk_0, smBlk_1, smBlk_2, smBlk_3, smBlk_4, smBlk_5, smBlk_6, smBlk_7, smBlk_8, smBlk_9, smBlk_10, smBlk_11, smBlk_12, smBlk_13, smBlk_14, smBlk_15, smBlk_16, smBlk_17, smBlk_18, smBlk_19, smBlk_20, smBlk_21, smBlk_22, smBlk_23, smBlk_24, smBlk_25, smBlk_26, smBlk_27, smBlk_28, bgBlk_0, bgBlk_1, bgBlk_2, bgBlk_3, bgBlk_4, bgBlk_5, bgBlk_6, bgBlk_7, bgBlk_8, bgBlk_9, bgBlk_10, bgBlk_11, bgBlk_12, bgBlk_13, bgBlk_14, bgBlk_15, bgBlk_16, bgBlk_17, bgBlk_18, bgBlk_19, bgBlk_20, bgBlk_21, bgBlk_22, bgBlk_23, bgBlk_24, bgBlk_25, bgBlk_26, bgBlk_27, bgBlk_28]
private lemma primeBlocks_prime : ∀ blk ∈ primeBlocks, ∀ p ∈ blk, p.Prime := by
  intro blk hblk
  simp only [primeBlocks, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smPr_0
  · exact smPr_1
  · exact smPr_2
  · exact smPr_3
  · exact smPr_4
  · exact smPr_5
  · exact smPr_6
  · exact smPr_7
  · exact smPr_8
  · exact smPr_9
  · exact smPr_10
  · exact smPr_11
  · exact smPr_12
  · exact smPr_13
  · exact smPr_14
  · exact smPr_15
  · exact smPr_16
  · exact smPr_17
  · exact smPr_18
  · exact smPr_19
  · exact smPr_20
  · exact smPr_21
  · exact smPr_22
  · exact smPr_23
  · exact smPr_24
  · exact smPr_25
  · exact smPr_26
  · exact smPr_27
  · exact smPr_28
  · exact bgPr_0
  · exact bgPr_1
  · exact bgPr_2
  · exact bgPr_3
  · exact bgPr_4
  · exact bgPr_5
  · exact bgPr_6
  · exact bgPr_7
  · exact bgPr_8
  · exact bgPr_9
  · exact bgPr_10
  · exact bgPr_11
  · exact bgPr_12
  · exact bgPr_13
  · exact bgPr_14
  · exact bgPr_15
  · exact bgPr_16
  · exact bgPr_17
  · exact bgPr_18
  · exact bgPr_19
  · exact bgPr_20
  · exact bgPr_21
  · exact bgPr_22
  · exact bgPr_23
  · exact bgPr_24
  · exact bgPr_25
  · exact bgPr_26
  · exact bgPr_27
  · exact bgPr_28

private def sGrid_0 : List (List SEntry) := [
  [S 2 [81],S 2 [257],S 2 [521],S 4 [17,57],S 2 [633],S 2 [689],Z,S 2 [809],S 4 [25,105],Z,S 4 [9,209],S 4 [49,89],S 2 [1265],Z,S 2 [1385],Z,S 4 [17,241],S 2 [1673],Z,S 4 [41,177],Z,S 4 [9,337],Z,S 2 [2201],S 4 [65,145],S 4 [25,281],Z,Z,Z,S 4 [17,393],S 2 [2729],Z],
  [S 4 [9,537],S 2 [2865],Z,S 2 [3113],S 2 [3153],S 2 [3201],S 2 [3257],Z,S 4 [49,265],Z,S 8 [17,25,41],S 6 [10,81],S 2 [3705],S 2 [3769],S 2 [3825],S 2 [3881],Z,S 2 [3977],S 2 [4145],S 2 [4233],Z,Z,S 4 [9,649],Z,S 2 [4457],S 2 [4633],Z,S 4 [25,585],Z,S 4 [65,305],Z,S 2 [4993]],
  [S 2 [5169],S 8 [9,41,57],Z,S 4 [105,225],S 4 [17,681],Z,S 2 [5441],S 2 [5505],Z,S 2 [5729],S 2 [5777],S 2 [5825],S 4 [2,9,25],Z,S 2 [5993],Z,S 2 [6225],S 4 [17,737],Z,Z,Z,S 2 [6489],S 4 [81,353],S 4 [9,849],S 4 [41,601],Z,Z,Z,Z,S 4 [25,705],S 6 [18,121],S 2 [7217]],
  [S 4 [57,545],Z,S 8 [9,49,65],Z,S 2 [7449],S 2 [7505],Z,S 4 [145,249],Z,S 4 [89,385],S 2 [7865],S 4 [17,881],Z,S 4 [9,1113],Z,Z,Z,Z,S 2 [8377],Z,Z,Z,Z,Z,S 8 [9,17,177],S 2 [8841],S 2 [8889],S 4 [209,217],S 2 [8961],S 2 [2,529],S 4 [105,369],S 8 [25,49,57]],
  [Z,S 2 [34,81],S 2 [9385],S 4 [9,1233],Z,S 4 [17,1161],Z,S 4 [65,593],Z,Z,S 2 [9833],Z,Z,Z,S 4 [9,1297],Z,S 4 [25,905],Z,Z,S 2 [10337],Z,S 2 [10425],S 2 [10473],Z,S 4 [89,561],Z,S 2 [10801],Z,Z,Z,S 4 [57,665],Z],
  [Z,S 6 [26,121],S 2 [11073],Z,S 6 [10,257],Z,Z,Z,Z,S 2 [11481],S 2 [11537],S 2 [11585],S 8 [17,65,81],Z,Z,S 4 [9,1585],S 2 [11929],S 2 [11985],S 4 [25,1185],Z,S 4 [41,841],Z,S 4 [145,513],S 2 [12313],Z,S 8 [17,49,105],Z,S 2 [12473],Z,S 4 [57,721],Z,S 2 [12625]],
  [Z,S 2 [12809],Z,Z,Z,S 4 [9,1713],Z,S 4 [89,625],S 2 [13097],Z,Z,S 4 [41,1033],Z,Z,S 2 [13369],S 4 [233,265],S 4 [9,1753],Z,S 2 [13481],S 4 [17,1617],Z,Z,Z,S 4 [81,657],Z,S 2 [13849],S 2 [13897],S 4 [9,1825],S 4 [57,777],S 4 [177,377],Z,S 2 [2,641]],
  [Z,S 2 [14137],S 4 [41,1105],Z,S 4 [121,577],S 4 [25,1345],Z,S 2 [14441],S 2 [14473],Z,Z,Z,S 4 [209,361],Z,Z,S 2 [14945],Z,S 4 [9,2065],Z,Z,Z,Z,S 8 [25,65,89],Z,S 2 [15105],S 4 [41,1201],S 4 [17,1793],Z,S 4 [9,2161],Z,S 4 [217,337],S 2 [15177]],
  [S 2 [15185],Z,Z,S 2 [15201],S 4 [249,305],S 4 [145,569],Z,S 12 [9,18,25],Z,Z,S 2 [15401],S 2 [15409],S 2 [15441],S 2 [15465],Z,Z,S 4 [2,41,49],S 2 [15529],Z,Z,S 4 [17,1921],Z,Z,Z,S 4 [25,1625],Z,S 4 [57,1049],Z,Z,Z,Z,Z],
  [Z,S 4 [17,2089],Z,S 2 [15753],S 2 [15873],Z,Z,S 6 [42,121],Z,S 4 [25,1697],S 2 [15921],S 2 [15929],Z,S 6 [50,81],S 4 [17,2185],S 4 [105,673],Z,S 2 [16001],Z,Z,Z,S 2 [16057],S 2 [16065],S 2 [16081],Z,S 4 [57,1129],Z,Z,S 2 [16121],S 2 [16137],S 8 [9,41,241],Z],
  [S 4 [65,1025],S 2 [2,761],S 4 [177,553],S 2 [16209],S 2 [16233],Z,Z,S 4 [257,353],Z,Z,S 4 [49,1217],S 4 [25,1801],Z,Z,S 2 [16465],Z,Z,Z,Z,Z,S 8 [9,89,145],S 8 [17,41,225],Z,Z,S 6 [58,81],S 2 [16545],Z,Z,Z,Z,Z,S 4 [9,2793]],
  [S 2 [16593],Z,S 4 [17,2409],S 2 [16617],Z,Z,Z,S 4 [49,1273],Z,Z,S 8 [9,105,121],Z,S 4 [41,1577],S 4 [25,2049],Z,S 4 [17,2585],S 2 [16705],Z,Z,S 2 [16737],Z,S 4 [9,2897],S 4 [265,385],Z,Z,Z,Z,Z,S 4 [17,2617],Z,Z,S 4 [281,369]],
  [Z,S 4 [217,537],Z,S 8 [41,81,89],S 4 [49,1329],Z,Z,Z,Z,S 4 [17,2713],S 4 [65,1193],Z,S 2 [17081],Z,Z,S 4 [25,2209],Z,Z,Z,Z,S 2 [17137],Z,S 12 [10,17,57],Z,S 2 [17193],Z,S 4 [41,1705],S 2 [17217],Z,Z,Z,Z],
  [Z,S 8 [9,49,249],Z,S 4 [2,17,145],Z,Z,Z,S 4 [177,617],Z,Z,Z,S 2 [17289],S 4 [9,3273],Z,S 4 [81,1121],S 4 [65,1225],Z,Z,S 4 [89,1073],Z,Z,S 4 [57,1361],Z,S 4 [9,3321],Z,Z,Z,Z,Z,S 4 [17,2921],Z,Z],
  [Z,S 2 [17537],S 8 [9,27],Z,Z,Z,Z,Z,S 4 [41,1817],Z,Z,S 4 [305,513],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [241,545],Z,Z,Z,S 4 [81,1209],S 2 [17729],Z,Z,S 2 [17761],S 4 [225,585],Z],
  [S 4 [105,865],S 4 [89,1153],Z,S 4 [9,3665],S 8 [17,25,377],S 2 [17921],Z,S 4 [337,361],Z,Z,S 2 [34,257],Z,S 2 [17953],Z,S 4 [9,3729],S 2 [17977],Z,S 4 [17,3241],Z,S 4 [57,1601],Z,S 4 [25,2649],Z,Z,S 4 [49,1681],S 8 [9,65,233],S 2 [18033],Z,Z,Z,Z,S 2 [18057]],
  [Z,S 2 [18081],S 2 [18089],Z,S 8 [9,81,217],Z,S 4 [25,2737],Z,Z,S 2 [18113],Z,S 4 [17,3353],Z,S 4 [41,2153],Z,S 6 [10,633],Z,Z,S 4 [57,1649],Z,Z,S 4 [49,1737],Z,S 4 [25,2777],S 4 [17,3393],S 2 [18201],Z,S 4 [105,1057],Z,Z,S 4 [65,1401],Z],
  [S 2 [18241],Z,Z,Z,S 4 [41,2217],S 8 [9,17,601],Z,Z,Z,Z,Z,Z,Z,S 2 [18305],S 2 [18313],Z,S 4 [9,4185],Z,S 8 [17,49,281],Z,Z,S 2 [18449],Z,Z,S 4 [353,521],S 4 [25,2881],Z,S 8 [9,41,393],Z,Z,S 4 [249,593],Z],
  [Z,S 4 [145,801],Z,S 4 [65,1569],Z,S 2 [18537],S 4 [9,4313],S 2 [18569],Z,Z,Z,Z,S 4 [17,3753],Z,S 2 [18593],S 4 [49,1865],Z,S 4 [9,4361],Z,S 2 [18617],S 2 [18625],Z,S 4 [105,1137],Z,Z,Z,S 2 [74,81],S 4 [25,3121],Z,S 2 [18689],S 2 [18705],Z],
  [Z,Z,Z,Z,S 2 [18737],Z,Z,S 4 [2,9,225],S 4 [65,1641],S 4 [41,2377],S 2 [18777],S 2 [18801],S 8 [25,49,241],Z,Z,Z,S 2 [18825],S 4 [177,729],S 4 [9,4473],S 4 [17,3913],Z,Z,Z,Z,S 2 [18977],Z,Z,Z,Z,S 8 [9,25,577],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [81,1409],Z,S 4 [217,649],S 6 [10,689],Z,Z,Z,Z,Z,S 8 [25,57,233],Z,S 4 [145,889],Z,Z,S 4 [9,4769],Z,Z,Z,S 4 [41,2601],S 2 [2,1353],Z,S 4 [17,4225],Z,Z,S 4 [89,1377],Z,Z],
  [Z,S 2 [19129],S 2 [19137],Z,S 2 [19169],Z,Z,S 4 [17,4281],Z,S 4 [9,4873],S 2 [19193],S 2 [19217],Z,Z,S 4 [41,2673],Z,S 8 [25,81,209],Z,S 4 [65,1745],Z,Z,Z,Z,S 2 [19265],Z,S 4 [121,1177],Z,Z,Z,S 2 [19289],Z,S 4 [9,5129]],
  [S 2 [19297],Z,Z,S 4 [49,2257],S 4 [265,625],Z,Z,S 2 [19313],Z,Z,S 4 [9,5193],Z,S 8 [57,89,105],Z,Z,S 2 [19329],Z,Z,S 4 [25,3585],Z,Z,Z,S 4 [177,793],Z,Z,Z,Z,S 8 [17,81,249],S 4 [41,2785],Z,Z,S 4 [145,1081]],
  [S 8 [9,49,513],Z,S 4 [361,537],S 6 [26,529],Z,Z,Z,Z,S 4 [17,4625],S 2 [19513],Z,S 8 [9,57,377],Z,Z,Z,Z,S 4 [225,705],Z,Z,Z,Z,S 4 [17,4689],Z,Z,Z,Z,S 2 [2,1561],S 4 [89,1609],S 6 [66,121],S 4 [49,2353],Z,Z],
  [Z,Z,S 6 [18,641],Z,S 2 [19585],Z,S 4 [81,1721],Z,Z,Z,Z,Z,S 4 [9,5473],S 2 [19633],Z,Z,Z,Z,Z,S 2 [19657],S 2 [19665],Z,Z,Z,S 2 [19681],Z,Z,Z,S 4 [17,4857],Z,S 2 [19729],S 2 [19745]],
  [Z,S 8 [41,65,209],S 4 [9,5705],S 4 [233,697],Z,Z,S 2 [19793],Z,Z,S 8 [17,57,353],S 4 [89,1665],Z,Z,Z,S 4 [145,1169],Z,S 4 [257,657],Z,Z,Z,Z,Z,Z,S 4 [49,2593],Z,Z,Z,Z,Z,Z,Z,S 4 [121,1281]],
  [Z,Z,S 4 [105,1369],Z,Z,Z,S 4 [65,2145],Z,S 4 [57,2393],S 4 [25,4105],S 4 [393,545],Z,Z,Z,Z,S 4 [41,3161],Z,Z,S 2 [20025],S 2 [34,521],S 4 [49,2633],Z,Z,Z,Z,S 8 [9,89,305],Z,Z,Z,S 4 [17,5273],S 2 [20057],Z],
  [S 2 [20065],Z,Z,Z,S 4 [9,6025],S 2 [20105],Z,S 4 [57,2569],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,809],Z,S 4 [25,4305],S 8 [41,105,145],Z,Z],
  [S 2 [20185],Z,S 4 [121,1337],Z,S 4 [17,5393],S 4 [9,6305],Z,S 4 [81,1889],S 4 [89,1785],S 2 [20209],Z,Z,Z,S 4 [2,25,217],S 4 [49,2761],Z,S 8 [9,65,385],Z,S 4 [209,857],Z,Z,Z,Z,Z,S 4 [281,673],S 2 [20241],S 4 [241,721],Z,S 2 [20249],S 2 [20257],S 8 [17,25,617],Z],
  [S 4 [177,1065],Z,Z,Z,Z,Z,S 4 [9,6465],Z,S 2 [20281],Z,Z,S 12 [18,41,49],Z,Z,S 2 [20305],S 4 [25,4417],Z,S 4 [9,6529],Z,Z,Z,S 4 [65,2321],Z,Z,S 8 [17,105,233],S 4 [337,609],Z,S 2 [20345],S 4 [9,6713],S 2 [20481],S 2 [2,1809],Z],
  [S 4 [25,4465],Z,S 4 [41,3441],Z,Z,Z,Z,Z,S 4 [49,2873],Z,S 2 [20513],Z,Z,S 2 [20521],Z,Z,Z,Z,Z,Z,S 2 [20529],S 2 [20545],Z,Z,Z,Z,Z,Z,S 2 [20561],S 8 [9,81,361],Z,S 4 [17,5873]],
  [Z,Z,S 4 [25,4705],Z,Z,S 4 [49,2929],S 4 [89,1913],S 2 [20593],Z,S 2 [20601],S 2 [20609],Z,Z,Z,Z,Z,S 4 [41,3657],Z,Z,S 12 [10,25,105],Z,S 4 [513,593],Z,Z,S 2 [20641],S 4 [17,5977],Z,Z,Z,Z,Z,S 4 [65,2433]]
]
private lemma sGridOK_0 : checkSGrid primeBlocks 0 sGrid_0 = true := by decide +kernel
private def sGrid_1 : List (List SEntry) := [
  [Z,Z,S 8 [49,57,225],Z,Z,Z,Z,S 4 [41,3721],Z,S 4 [9,7041],Z,Z,S 2 [20713],Z,Z,Z,S 4 [217,849],Z,Z,Z,S 4 [9,7185],S 8 [25,89,249],S 4 [529,577],S 2 [20745],S 2 [20753],Z,S 4 [353,633],S 4 [145,1321],Z,Z,S 4 [41,3793],S 8 [9,49,569]],
  [Z,S 4 [57,2913],Z,Z,Z,Z,S 4 [25,4921],Z,Z,Z,S 4 [9,7281],Z,S 2 [20809],S 4 [17,6329],Z,Z,Z,Z,Z,S 4 [81,2273],Z,Z,Z,Z,Z,Z,Z,S 2 [20849],Z,Z,Z,Z],
  [S 8 [9,57,553],Z,S 2 [20873],Z,S 4 [89,2177],S 2 [21001],Z,S 4 [17,6433],Z,S 4 [65,2665],Z,S 8 [9,121,281],S 4 [41,3897],S 4 [233,817],Z,Z,Z,S 2 [2,2137],Z,Z,S 6 [18,761],Z,Z,Z,Z,S 8 [25,49,393],Z,S 2 [21073],Z,Z,S 4 [81,2329],Z],
  [Z,S 8 [9,17,841],Z,S 4 [41,3945],S 2 [21089],S 2 [21097],Z,Z,Z,S 4 [105,1777],Z,Z,S 6 [10,1089],Z,S 8 [17,65,521],Z,Z,S 2 [21121],Z,S 4 [89,2241],Z,Z,S 6 [50,257],Z,Z,Z,S 4 [41,4113],Z,Z,Z,Z,S 2 [21177]],
  [S 2 [21185],Z,S 4 [2,9,369],Z,Z,Z,Z,S 2 [21193],S 4 [17,6825],Z,Z,S 4 [225,905],Z,S 4 [9,7833],S 4 [121,1689],Z,Z,Z,Z,S 8 [49,65,217],Z,S 4 [17,6865],Z,Z,Z,Z,S 2 [21217],Z,Z,Z,Z,Z],
  [Z,Z,S 8 [17,89,337],S 4 [9,7945],Z,Z,Z,Z,S 4 [41,4249],Z,Z,S 2 [21257],Z,Z,S 8 [9,25,753],Z,Z,Z,Z,Z,Z,Z,S 2 [21281],Z,S 4 [65,2849],Z,Z,Z,Z,Z,Z,S 8 [25,41,545]],
  [S 2 [21297],Z,Z,Z,S 4 [9,8193],Z,S 2 [21313],Z,Z,S 4 [17,7049],Z,S 2 [21321],Z,Z,Z,Z,Z,S 6 [90,121],S 2 [21337],S 2 [21353],Z,Z,Z,S 2 [21361],S 4 [361,649],Z,S 4 [9,8297],S 4 [57,3337],Z,Z,S 2 [21369],S 6 [81,106]],
  [Z,Z,Z,S 4 [17,7249],Z,S 8 [11,209],Z,S 4 [305,745],Z,S 2 [21513],Z,Z,S 2 [21521],S 4 [41,4401],Z,Z,S 8 [9,17,1033],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,3369],S 4 [9,8449],Z,S 6 [18,825],S 4 [281,785],Z],
  [Z,Z,S 4 [65,2953],Z,S 4 [41,4433],S 2 [21537],S 4 [9,8497],Z,Z,Z,Z,S 4 [353,689],S 2 [21545],Z,Z,Z,Z,S 4 [9,8553],Z,Z,S 8 [25,121,225],Z,S 4 [217,1113],Z,Z,S 6 [58,257],Z,Z,Z,Z,S 2 [21569],S 2 [21577]],
  [Z,Z,Z,Z,S 8 [17,49,585],S 6 [26,641],Z,S 8 [9,65,561],Z,Z,Z,Z,Z,Z,Z,S 4 [89,2577],Z,Z,S 8 [9,41,681],Z,Z,Z,S 4 [25,6001],Z,Z,S 2 [21649],S 2 [21665],Z,Z,S 4 [9,8857],S 4 [17,7697],Z],
  [Z,Z,Z,Z,Z,S 2 [21681],Z,Z,S 4 [9,8913],Z,Z,S 4 [17,7745],Z,Z,Z,S 4 [249,1025],S 2 [21705],S 2 [21721],Z,Z,Z,S 4 [105,2169],S 4 [209,1241],Z,Z,Z,Z,Z,Z,Z,S 12 [10,49,89],S 4 [241,1049]],
  [S 8 [41,81,265],Z,Z,S 2 [21761],Z,Z,Z,Z,S 4 [393,665],Z,S 2 [21769],Z,S 2 [21777],Z,Z,Z,Z,S 4 [65,3217],Z,Z,S 4 [9,9065],Z,S 4 [57,3737],S 4 [2,41,233],Z,Z,Z,S 4 [49,3921],Z,S 2 [21809],Z,S 8 [9,17,1105]],
  [Z,Z,Z,Z,S 2 [21825],Z,Z,Z,Z,S 4 [521,657],S 4 [9,9321],Z,Z,Z,Z,Z,S 4 [105,2225],Z,Z,Z,Z,S 8 [9,57,617],S 4 [65,3265],Z,Z,S 8 [17,177,217],Z,Z,Z,S 4 [225,1185],S 2 [21865],Z],
  [Z,Z,Z,Z,Z,Z,S 8 [19,145],Z,Z,Z,S 4 [385,697],Z,S 4 [569,593],Z,S 4 [305,801],Z,Z,Z,Z,Z,S 4 [57,3857],Z,Z,Z,Z,S 2 [21881],S 2 [21889],Z,Z,Z,Z,Z],
  [Z,S 4 [9,9529],Z,Z,Z,S 2 [21897],Z,S 4 [209,1305],Z,Z,Z,Z,S 4 [9,9569],S 4 [17,8369],Z,S 4 [25,6761],S 2 [22033],Z,Z,S 8 [41,57,361],Z,S 2 [22041],Z,S 6 [10,1265],Z,Z,S 4 [17,8417],Z,Z,S 4 [121,2121],Z,Z],
  [Z,S 4 [81,3073],S 4 [9,9769],Z,Z,Z,Z,Z,Z,Z,S 4 [41,5241],Z,Z,S 4 [9,9817],Z,S 4 [49,4297],Z,S 4 [25,6849],Z,Z,S 4 [17,8521],Z,Z,Z,S 4 [9,9857],Z,Z,S 2 [22081],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [105,2337],S 4 [265,1073],Z,Z,Z,Z,S 8 [49,81,233],Z,Z,Z,Z,Z,Z,S 4 [25,6929],Z,Z,Z,Z,Z,S 4 [9,10017],S 4 [89,2857],Z,S 4 [217,1233],Z,Z,Z],
  [Z,Z,S 2 [22129],Z,S 8 [9,25,897],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,41,737],S 4 [57,4209],Z,Z,Z,Z,S 8 [17,25,793],Z,S 4 [81,3169],Z,Z,S 4 [9,10257],Z,S 2 [22169],Z,Z,Z],
  [Z,S 4 [105,2401],Z,Z,S 4 [145,1857],Z,S 12 [26,41,49],Z,Z,Z,S 2 [22185],Z,Z,S 2 [22193],Z,S 12 [18,57,65],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [22209],Z,S 4 [17,9009],S 4 [41,5465],Z,S 4 [257,1121]],
  [Z,Z,S 4 [81,3225],Z,S 4 [281,1057],Z,Z,Z,Z,Z,S 2 [22233],Z,S 2 [2,2889],Z,S 4 [57,4329],S 2 [22241],Z,Z,S 2 [22249],Z,Z,S 4 [305,889],Z,Z,Z,S 4 [25,7313],Z,Z,S 8 [9,105,529],Z,Z,S 2 [22281]],
  [Z,Z,Z,S 4 [17,9289],Z,Z,Z,S 4 [9,10553],Z,Z,Z,S 4 [41,5697],Z,S 8 [57,81,241],S 2 [22329],Z,Z,Z,Z,S 4 [145,1929],Z,S 2 [22345],Z,Z,Z,S 4 [65,3785],Z,S 4 [25,7409],Z,S 8 [2,9,17,49],Z,S 4 [217,1297]],
  [Z,S 4 [233,1217],S 4 [41,5761],Z,Z,S 2 [22353],S 4 [121,2305],S 4 [89,3137],S 4 [9,10817],S 4 [209,1417],Z,Z,S 8 [25,57,561],Z,Z,Z,Z,Z,Z,S 4 [9,10841],Z,Z,Z,Z,Z,Z,S 4 [49,4745],Z,S 2 [22369],Z,Z,Z],
  [Z,Z,Z,S 2 [22385],Z,Z,Z,Z,S 4 [177,1657],Z,Z,S 4 [57,4441],S 2 [22401],S 2 [22409],S 4 [2,25,361],Z,Z,S 4 [17,9545],S 2 [22529],Z,S 4 [9,10921],Z,Z,S 4 [49,4817],S 2 [22545],S 2 [22553],Z,Z,Z,Z,Z,S 8 [9,25,1097]],
  [Z,Z,S 4 [145,2097],Z,Z,Z,Z,S 4 [41,5905],Z,S 4 [121,2361],Z,Z,Z,S 4 [353,809],Z,Z,Z,Z,S 4 [105,2697],S 2 [22577],Z,S 4 [9,11033],Z,Z,Z,Z,Z,S 2 [22601],S 2 [22609],Z,S 4 [41,5953],Z],
  [S 4 [9,11089],S 4 [25,7825],S 4 [257,1209],S 2 [22625],Z,S 8 [17,89,537],Z,Z,S 4 [65,3937],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,4905],Z,Z,Z,S 4 [41,6017],S 4 [9,11313],S 4 [281,1137],Z,Z,S 4 [209,1593],Z,Z,Z,Z,S 4 [17,9937]],
  [Z,S 4 [9,11345],Z,S 4 [25,7913],Z,Z,S 4 [249,1225],Z,Z,Z,Z,Z,S 16 [9,17,41,121],S 8 [65,105,177],S 4 [49,5001],Z,Z,S 4 [145,2193],Z,S 2 [22657],Z,Z,S 4 [233,1273],Z,S 4 [225,1345],Z,S 2 [22665],S 2 [22673],S 4 [305,1081],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [17,10073],S 4 [57,4785],Z,Z,Z,S 4 [49,5177],Z,S 4 [9,11513],Z,Z,Z,Z,S 4 [65,4169],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,857],Z,Z],
  [S 4 [17,10281],Z,Z,S 8 [9,89,593],S 4 [81,3673],Z,S 4 [57,4841],S 6 [26,761],Z,Z,Z,Z,Z,Z,S 4 [9,11625],Z,S 2 [22689],S 4 [41,6361],Z,Z,Z,Z,Z,Z,S 4 [25,8289],S 4 [9,11785],Z,Z,Z,Z,Z,Z],
  [S 4 [145,2249],S 2 [22697],Z,Z,Z,S 8 [49,57,369],Z,S 4 [17,10369],Z,Z,Z,Z,S 4 [601,617],Z,S 2 [34,689],S 8 [9,81,609],S 2 [22705],Z,S 4 [2,89,177],Z,S 4 [17,10417],Z,Z,Z,S 2 [22713],Z,S 8 [9,25,1177],Z,Z,S 2 [22721],Z,Z],
  [Z,Z,Z,Z,S 4 [57,4953],S 8 [9,217,257],Z,Z,S 2 [22729],S 4 [545,681],Z,S 4 [25,8425],Z,Z,Z,Z,Z,Z,S 4 [121,2641],Z,Z,Z,S 4 [41,6521],Z,Z,Z,S 4 [81,3801],Z,Z,Z,Z,S 6 [50,521]],
  [Z,Z,Z,S 4 [2,57,249],S 4 [385,817],Z,Z,Z,Z,S 4 [361,849],Z,S 4 [233,1329],Z,S 8 [25,41,665],Z,Z,S 2 [22745],Z,Z,Z,Z,Z,S 2 [22753],S 2 [22761],Z,Z,Z,Z,S 8 [9,49,745],Z,S 8 [25,105,353],Z],
  [S 2 [22769],S 2 [22777],Z,Z,Z,S 4 [81,3841],Z,S 4 [9,12337],Z,Z,Z,Z,Z,Z,S 2 [22785],S 8 [17,25,1065],S 4 [89,3625],Z,S 4 [9,12377],Z,S 2 [2,3425],Z,Z,S 4 [177,1849],Z,S 4 [49,5449],Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_1 : checkSGrid primeBlocks 1024 sGrid_1 = true := by decide +kernel
private def sGrid_2 : List (List SEntry) := [
  [Z,S 4 [57,5249],Z,S 4 [305,1169],Z,Z,Z,Z,S 4 [9,12441],Z,Z,S 4 [65,4425],Z,S 2 [22793],S 4 [377,841],Z,Z,Z,Z,Z,S 2 [22801],S 2 [22809],S 8 [17,49,705],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [57,5289],Z,Z,S 4 [17,10961],Z,Z,Z,Z,Z,S 8 [9,41,881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,3953],Z,S 4 [17,11057],Z,S 8 [9,57,729]],
  [Z,Z,Z,Z,S 4 [25,8977],Z,S 4 [337,1041],Z,Z,S 4 [513,833],S 12 [9,18,225],Z,Z,Z,Z,Z,S 4 [49,5737],Z,Z,Z,S 4 [105,3129],S 12 [9,25,66],S 2 [2,3649],S 8 [17,41,785],Z,Z,Z,S 2 [22817],S 4 [177,1905],Z,Z,Z],
  [S 8 [9,233,249],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [585,673],Z,Z,S 8 [49,145,209],S 4 [41,7033],S 2 [22825],Z,Z,Z,Z,Z,Z,S 4 [9,12929],S 4 [25,9233],Z,Z,Z,S 4 [121,2833],Z,S 8 [57,89,281],S 4 [17,11409],Z],
  [Z,S 4 [9,12985],Z,S 2 [22833],Z,Z,S 4 [369,905],Z,S 6 [26,825],Z,Z,Z,S 4 [9,13033],Z,Z,S 4 [105,3185],Z,Z,Z,Z,Z,Z,Z,S 4 [9,13065],Z,Z,Z,Z,Z,Z,Z,Z],
  [S 2 [22841],S 2 [22849],S 4 [9,13113],Z,S 2 [22857],S 4 [17,11529],Z,Z,Z,Z,Z,Z,S 4 [89,3873],S 6 [10,1729],Z,Z,Z,Z,Z,S 4 [41,7273],Z,Z,S 2 [22865],Z,Z,S 2 [22873],S 2 [22881],Z,S 6 [81,146],S 4 [553,713],Z,Z],
  [Z,S 4 [177,2081],Z,Z,S 8 [49,65,361],Z,Z,Z,Z,Z,S 8 [41,105,305],Z,S 8 [17,25,1145],Z,S 4 [9,13337],S 4 [353,1089],Z,Z,Z,S 4 [225,1625],Z,S 2 [22889],Z,Z,Z,S 8 [9,17,1577],S 6 [58,521],Z,S 2 [22897],Z,S 4 [209,1833],Z],
  [Z,S 8 [41,49,577],Z,Z,Z,S 2 [22905],S 4 [17,11873],S 4 [81,4321],Z,Z,Z,S 2 [74,257],S 2 [22913],Z,Z,S 4 [9,13409],Z,Z,Z,S 6 [18,1353],S 2 [22921],S 4 [233,1553],Z,Z,S 4 [41,7425],S 4 [57,5769],S 4 [9,13425],Z,Z,S 4 [249,1401],Z,Z],
  [Z,S 4 [121,2937],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,7465],Z,Z,S 4 [81,4369],Z,Z,S 4 [377,1033],Z,Z,S 4 [57,5809],Z,S 4 [2,17,593],S 8 [9,49,801],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 12 [10,41,177],Z,Z,Z,Z,Z,Z,Z,S 4 [217,1713],Z,Z,Z,S 4 [25,9841],S 4 [65,5121],S 4 [17,12129],Z,Z,S 4 [57,5857],Z,S 4 [89,4129],Z,Z,S 4 [9,13641],Z,Z,Z],
  [S 4 [105,3345],Z,Z,Z,Z,Z,Z,S 4 [9,13665],Z,Z,Z,S 2 [2,3929],Z,Z,S 4 [17,12297],S 4 [209,1897],Z,Z,Z,Z,S 8 [25,41,721],S 4 [49,6345],Z,Z,S 4 [65,5185],Z,Z,Z,Z,S 4 [9,13865],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [25,10001],Z,Z,S 16 [9,17,81,89],Z,Z,S 6 [42,641],Z,Z,Z,Z,Z,Z,S 4 [49,6377],Z,Z,Z,S 4 [25,10049],Z,Z,Z,S 4 [609,649],S 4 [105,3377],Z,Z,S 4 [9,14017],Z],
  [S 4 [241,1601],Z,Z,Z,Z,S 2 [23049],Z,S 8 [25,121,369],Z,S 4 [9,14033],Z,S 4 [177,2233],Z,Z,S 4 [257,1409],Z,Z,Z,Z,Z,S 8 [9,57,793],S 2 [23057],Z,Z,Z,Z,S 4 [249,1569],S 2 [23065],S 6 [18,1393],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 2 [23073],Z,Z,S 4 [9,14113],Z,Z,Z,S 2 [23081],Z,S 4 [41,7937],S 4 [217,1753],Z,S 4 [57,6193],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,4657],S 4 [361,1113]],
  [S 8 [9,209,353],S 2 [23089],Z,Z,Z,S 2 [23097],S 4 [89,4337],Z,Z,Z,S 4 [123],Z,Z,S 2 [23105],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23113],Z,Z,Z,Z,S 4 [17,12849],Z,Z],
  [Z,Z,Z,S 4 [281,1369],Z,Z,S 4 [49,6753],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,2289],S 8 [57,105,265],Z,Z,S 2 [23121],Z,Z,S 8 [9,17,1705],S 4 [145,2825],Z,Z,Z,Z,Z,S 4 [25,10497],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,8233],S 8 [9,121,585],Z,Z,S 4 [57,6369],S 8 [17,65,689],S 2 [23129],Z,Z,S 4 [529,897],Z,Z,S 8 [11,337],Z,Z,Z,S 4 [377,1105],Z,Z,S 4 [233,1681]],
  [S 8 [25,49,681],S 2 [23137],S 2 [23145],S 8 [9,41,1161],Z,Z,Z,Z,S 2 [23153],Z,Z,Z,Z,Z,Z,S 4 [57,6417],Z,Z,Z,Z,S 4 [217,1825],Z,Z,S 4 [249,1641],S 4 [17,13129],Z,Z,S 4 [633,657],S 4 [553,769],S 4 [49,6881],Z,Z],
  [Z,Z,S 4 [25,10809],Z,Z,S 6 [18,1561],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,3305],Z,S 4 [17,13169],S 8 [25,89,569],Z,Z,Z,Z,Z,Z,S 8 [9,49,889],Z,Z,Z,Z,Z],
  [Z,S 2 [23161],Z,Z,Z,S 4 [9,15017],Z,S 4 [105,3745],S 4 [41,8441],Z,Z,Z,Z,S 4 [57,6665],S 4 [225,1801],Z,Z,S 2 [2,4393],Z,Z,Z,S 4 [25,10889],Z,Z,Z,Z,S 4 [577,761],Z,Z,Z,Z,Z],
  [Z,Z,S 4 [89,4617],Z,Z,Z,Z,Z,S 4 [369,1185],Z,S 2 [23169],Z,S 4 [57,6721],Z,Z,Z,Z,S 6 [10,2105],Z,Z,Z,S 4 [81,4945],S 8 [41,145,281],Z,S 4 [265,1609],Z,Z,Z,Z,S 2 [23177],S 2 [23185],Z],
  [S 4 [17,13441],Z,S 4 [2,105,209],Z,Z,S 4 [65,5753],Z,Z,S 4 [25,10985],Z,Z,Z,Z,Z,Z,S 2 [23193],Z,Z,Z,S 4 [393,1129],Z,Z,S 2 [23201],Z,Z,Z,S 8 [17,177,361],S 2 [23209],Z,Z,Z,Z],
  [S 4 [81,5137],Z,Z,Z,Z,Z,Z,S 4 [17,13553],S 4 [9,15145],Z,S 12 [26,57,65],Z,Z,Z,S 4 [49,7225],Z,S 2 [23217],S 4 [593,745],Z,Z,S 8 [17,249,257],Z,S 4 [121,3417],Z,Z,Z,Z,S 8 [25,41,777],Z,S 4 [105,3865],Z,Z],
  [S 4 [89,4737],Z,S 2 [23225],Z,S 2 [23233],Z,Z,Z,Z,Z,Z,S 8 [49,81,385],S 4 [25,11297],Z,S 6 [18,1633],Z,Z,Z,Z,Z,Z,S 2 [23241],Z,S 4 [225,1873],Z,Z,Z,S 4 [17,13689],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 2 [23249],S 2 [23257],S 12 [17,50,57],S 4 [41,8905],S 6 [10,2201],Z,Z,Z,S 4 [25,11377],S 4 [89,4793],S 4 [521,1121],Z,Z,Z,S 4 [65,5897],Z,Z,S 2 [23265],Z,Z,Z,Z,Z,Z,Z,S 8 [25,177,305]],
  [Z,Z,Z,Z,Z,S 4 [49,7353],S 4 [601,729],Z,S 4 [537,857],Z,Z,Z,Z,Z,Z,Z,S 4 [25,11465],Z,S 2 [23273],Z,S 4 [145,3145],S 2 [2,4713],Z,Z,Z,S 4 [65,5945],Z,Z,Z,Z,Z,S 4 [265,1665]],
  [Z,Z,Z,Z,Z,S 4 [241,1769],S 4 [57,7001],Z,Z,S 8 [17,233,281],Z,Z,Z,Z,S 4 [41,9017],Z,S 2 [23281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,3641],Z,S 4 [65,6009],Z],
  [Z,Z,Z,S 8 [17,25,1313],Z,Z,Z,Z,Z,S 2 [23289],Z,Z,S 4 [81,5321],Z,Z,Z,S 4 [17,14129],Z,Z,Z,Z,Z,Z,S 4 [257,1721],Z,Z,S 4 [617,713],Z,S 8 [43,49],Z,Z,Z],
  [Z,Z,Z,Z,S 8 [57,177,209],Z,Z,Z,S 4 [513,1193],Z,Z,S 2 [23297],Z,Z,S 8 [9,105,641],Z,Z,Z,Z,S 4 [41,9313],Z,Z,Z,Z,Z,S 8 [9,49,1081],Z,Z,S 4 [89,4977],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [25,11881],Z,Z,S 4 [41,9361],Z,Z,Z,Z,Z,S 4 [585,785],S 4 [17,14377],Z,Z,Z,S 4 [361,1233],Z,Z,S 4 [25,11945],Z,Z,S 4 [553,841],Z,S 4 [217,2161],S 4 [17,14433],Z],
  [Z,Z,S 8 [57,81,393],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,89,649],Z,Z,Z,Z,S 4 [9,15545],Z,Z,S 4 [49,7761],S 2 [23305],Z,Z,Z,S 8 [17,41,1137],Z,S 4 [25,12041],Z,Z,Z,S 4 [233,1865],Z],
  [Z,Z,S 4 [121,3777],Z,Z,S 4 [17,14865],S 8 [9,265,305],Z,Z,S 4 [177,2705],S 4 [337,1305],Z,Z,Z,Z,Z,S 4 [49,7817],Z,Z,Z,Z,S 4 [209,2385],Z,Z,S 4 [385,1217],Z,S 4 [89,5217],Z,S 12 [10,25,281],Z,Z,S 4 [17,14897]]
]
private lemma sGridOK_2 : checkSGrid primeBlocks 2048 sGrid_2 = true := by decide +kernel
private def sGrid_3 : List (List SEntry) := [
  [Z,Z,Z,Z,S 4 [105,4257],Z,S 4 [41,9521],Z,S 4 [545,881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,6393],S 4 [81,5633],S 4 [17,14913],S 4 [257,1761],Z,Z,S 8 [9,41,1257],Z,Z],
  [S 2 [23313],Z,S 2 [23321],Z,Z,S 4 [121,3833],S 4 [17,14937],S 2 [23329],Z,S 4 [89,5265],Z,S 4 [521,1209],Z,S 2 [23337],S 2 [23345],Z,S 2 [23353],Z,Z,S 8 [9,17,2057],S 4 [41,9609],Z,Z,Z,Z,Z,Z,Z,S 4 [65,6449],S 2 [23361],S 8 [9,57,1065],Z],
  [S 12 [18,25,217],Z,S 2 [23369],S 4 [81,5713],Z,Z,Z,S 4 [49,7977],Z,S 4 [9,15681],Z,S 4 [41,9761],Z,Z,Z,Z,Z,S 4 [25,12401],S 2 [23377],Z,Z,Z,Z,Z,S 4 [89,5297],Z,S 4 [17,15033],Z,Z,S 4 [57,7529],Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [209,2561],Z,S 4 [121,3889],Z,Z,S 2 [23385],Z,Z,Z,Z,Z,Z,S 2 [23393],S 8 [25,233,241],Z,S 6 [10,2345],Z,Z,Z,Z,Z,S 4 [529,1177],S 4 [57,7681],Z,Z,Z],
  [Z,Z,Z,Z,S 4 [25,12505],Z,S 4 [65,6705],Z,Z,S 4 [537,1041],Z,Z,Z,Z,Z,S 2 [23401],Z,S 2 [23409],S 4 [225,2209],Z,Z,S 4 [25,12561],Z,Z,Z,S 4 [81,5793],Z,S 8 [17,59],Z,S 4 [513,1225],S 4 [49,8217],S 2 [23417]],
  [Z,Z,Z,Z,Z,Z,S 4 [25,12585],Z,Z,S 2 [23425],Z,S 8 [65,121,249],Z,Z,Z,Z,S 4 [361,1297],Z,Z,Z,Z,Z,Z,S 8 [9,25,1689],S 2 [23433],Z,S 4 [57,7801],Z,Z,S 2 [4,257],S 4 [41,10009],S 4 [145,3401]],
  [Z,Z,S 8 [9,17,2153],Z,Z,Z,Z,Z,S 4 [25,12673],Z,Z,Z,Z,Z,Z,Z,S 4 [65,6801],S 4 [393,1249],Z,Z,Z,Z,Z,S 4 [209,2609],S 8 [9,49,1169],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [9,15937],Z,S 4 [89,5425],Z,Z,Z,S 6 [18,1809],Z,Z,Z,Z,S 6 [2,10,121],S 4 [81,5913],S 4 [105,4449],Z,S 2 [23553],S 4 [601,793],Z,Z,Z,Z,S 4 [57,7897],Z,S 2 [23561],S 4 [25,12873],Z,S 2 [23569],S 2 [23577],Z],
  [Z,Z,Z,Z,S 4 [9,15969],S 4 [385,1273],Z,Z,S 4 [233,2113],Z,Z,Z,Z,Z,S 4 [145,3457],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,7953],Z,S 2 [23585],S 16 [9,41,65,81],S 4 [225,2265],S 2 [23593],Z,Z,Z],
  [Z,Z,S 2 [23601],Z,Z,S 4 [9,16009],Z,Z,Z,Z,Z,S 4 [105,4489],Z,Z,S 4 [25,13017],S 4 [49,8481],Z,S 8 [41,121,377],S 2 [34,1089],Z,Z,S 2 [23609],S 4 [57,7993],S 4 [17,15225],Z,Z,S 4 [553,1033],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 8 [9,217,521],Z,S 8 [41,209,249],Z,Z,Z,Z,Z,Z,Z,S 4 [2,25,609],S 8 [9,17,2217],Z,S 4 [585,865],Z,Z,Z,Z,Z,Z,S 2 [23617],Z,Z,S 4 [145,3633],Z,Z],
  [S 4 [257,1889],S 4 [25,13145],S 4 [281,1777],Z,S 4 [65,6977],Z,S 4 [105,4673],Z,Z,S 4 [49,8585],Z,Z,Z,Z,Z,Z,Z,S 4 [617,769],Z,Z,S 8 [57,121,305],Z,S 4 [41,10457],S 2 [23625],Z,Z,Z,Z,Z,S 8 [9,177,545],Z,Z],
  [Z,Z,Z,S 4 [25,13177],S 4 [353,1385],Z,Z,Z,Z,S 4 [65,7025],Z,S 4 [369,1345],Z,Z,S 2 [23633],Z,Z,Z,S 6 [18,1881],S 8 [9,57,1145],Z,Z,Z,S 2 [23641],Z,Z,Z,S 4 [81,6249],Z,Z,Z,S 4 [17,15433]],
  [Z,S 8 [89,105,241],Z,S 4 [49,8777],Z,S 4 [25,13345],Z,S 2 [23649],Z,Z,Z,Z,S 8 [17,145,577],S 2 [23657],Z,Z,Z,S 4 [641,753],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,10609],S 4 [337,1417],Z,Z,S 4 [9,16169]],
  [Z,Z,Z,S 2 [23665],Z,Z,S 8 [17,81,745],Z,S 2 [23673],Z,Z,S 2 [23681],Z,Z,Z,Z,S 4 [89,5817],S 4 [57,8345],S 4 [41,10761],S 8 [17,65,809],Z,Z,S 2 [23689],Z,Z,Z,Z,S 4 [265,1913],Z,Z,Z,S 2 [23697]],
  [S 12 [10,17,393],Z,Z,S 2 [2,5681],Z,S 4 [249,2145],Z,Z,Z,S 8 [25,41,1049],Z,Z,S 2 [23705],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [17,25,49,121],S 4 [145,3761],S 2 [23713],Z,Z,Z],
  [S 4 [41,10833],Z,Z,Z,Z,S 2 [23721],Z,S 4 [17,15585],Z,Z,Z,Z,Z,Z,Z,S 4 [57,8473],S 2 [23729],S 2 [23737],S 4 [385,1329],Z,Z,Z,Z,S 16 [9,41,49,105],Z,Z,Z,Z,S 8 [25,81,649],S 4 [65,7321],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 2 [23745],Z,Z,S 4 [209,2801],Z,Z,S 12 [9,26,225],S 16 [17,41,57,89],Z,Z,Z,S 4 [233,2257],Z,Z,S 2 [23753],Z,Z,S 8 [9,241,377],Z,Z,Z,Z,S 4 [121,4385],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [2,41,561],S 2 [23761],Z,Z,Z,S 4 [145,3817],Z,Z,S 4 [57,8561],Z,Z,Z,S 6 [50,633],Z,Z,Z,Z,Z,Z,Z,S 6 [10,2729],Z,Z,Z,Z,S 2 [23769],Z],
  [Z,Z,Z,Z,Z,Z,S 2 [23777],S 4 [65,7417],Z,Z,Z,Z,S 4 [57,8713],Z,S 4 [49,9217],Z,Z,S 4 [25,13857],S 4 [81,6537],S 4 [41,10993],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [25,249,265],Z,Z,Z,Z,S 2 [23785],Z,Z,S 4 [41,11025],Z,S 8 [65,89,369],Z,Z,Z,Z,Z,Z,S 4 [25,13961],S 2 [23793],Z,Z,Z,Z,Z,Z,S 4 [9,34,209],Z,Z,S 2 [23801],Z],
  [Z,Z,Z,Z,S 4 [25,13993],S 4 [337,1593],S 8 [9,257,361],S 2 [2,5889],S 4 [49,9345],Z,S 4 [57,8801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,2417],Z,S 4 [41,11145],S 4 [553,1105],Z,S 4 [89,6209],Z,Z,Z,Z],
  [S 4 [601,873],Z,Z,Z,Z,S 4 [49,9393],S 4 [25,14057],S 8 [9,233,513],S 8 [81,105,281],S 4 [57,8865],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23809],Z,Z,Z,S 8 [17,25,1657],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [529,1281],Z,S 2 [23817],S 6 [18,2137],Z,Z,Z,S 16 [9,25,57,145],Z,S 4 [89,6273],S 2 [23825],Z,Z,Z,S 4 [393,1361],Z,Z,S 4 [545,1161],S 8 [9,81,857],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [665,737],S 4 [41,11385],Z,S 4 [49,9473]],
  [Z,Z,Z,S 4 [105,5201],Z,Z,S 2 [121,154],Z,S 2 [23833],S 4 [2,9,785],S 4 [25,14153],Z,Z,Z,S 4 [681,721],Z,Z,S 4 [177,3233],Z,Z,S 8 [9,41,1545],Z,S 2 [23841],Z,Z,Z,Z,S 4 [25,14185],Z,Z,Z,S 8 [9,249,385]],
  [Z,Z,Z,Z,Z,Z,S 4 [57,8993],Z,Z,S 4 [265,2177],Z,S 4 [41,11473],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23849],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,5257],S 8 [17,225,377]],
  [Z,Z,Z,Z,Z,S 8 [57,65,577],Z,Z,Z,S 8 [81,121,257],Z,S 8 [11,537],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23857],Z,Z,Z,S 4 [233,2353],Z,Z,S 4 [25,14457]],
  [Z,S 4 [9,16649],Z,Z,Z,Z,S 8 [17,241,353],Z,S 4 [617,841],S 2 [23865],S 4 [65,7873],Z,Z,Z,Z,Z,S 8 [25,41,1129],Z,Z,S 8 [17,49,1185],Z,Z,Z,S 8 [9,89,833],Z,Z,Z,S 4 [281,2073],S 2 [74,521],Z,Z,Z],
  [Z,S 4 [25,14849],Z,S 4 [57,9265],S 2 [23873],Z,S 4 [145,4137],Z,Z,Z,Z,S 2 [23881],Z,S 12 [9,18,369],Z,Z,S 4 [49,9801],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,16033],Z,Z,Z,S 6 [42,825],S 4 [81,6985]],
  [Z,S 4 [361,1585],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23889],Z,Z,S 4 [9,16681],S 2 [23897],Z,Z,Z,Z,S 16 [17,25,65,105],S 4 [41,11825],Z,Z,Z,Z,Z,Z,S 4 [249,2321],Z,S 2 [23905],Z],
  [Z,S 8 [17,57,1121],Z,Z,Z,S 4 [25,14905],Z,Z,S 4 [225,2649],S 4 [305,1857],S 8 [49,81,561],Z,S 4 [41,11889],S 2 [2,6353],Z,S 8 [9,121,705],S 4 [265,2241],Z,Z,Z,Z,S 8 [89,145,217],S 4 [25,14921],Z,Z,S 4 [65,8033],Z,Z,S 4 [513,1401],Z,Z,S 2 [23913]],
  [Z,Z,Z,S 4 [41,11961],Z,Z,Z,S 8 [25,49,881],Z,Z,Z,S 2 [23921],S 4 [257,2273],Z,Z,S 4 [105,5385],Z,Z,Z,Z,Z,S 8 [17,81,801],S 4 [593,1081],Z,S 4 [25,14985],Z,S 4 [41,12001],Z,Z,Z,S 4 [2,65,393],Z]
]
private lemma sGridOK_3 : checkSGrid primeBlocks 3072 sGrid_3 = true := by decide +kernel
private def sGrid_4 : List (List SEntry) := [
  [Z,Z,Z,Z,S 4 [34,49,89],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [23929],S 4 [17,16113],Z,S 8 [9,41,1617],S 4 [121,4865],Z,S 4 [529,1337],Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,2601],Z,S 4 [57,9505],Z],
  [Z,Z,Z,Z,S 4 [145,4289],Z,Z,Z,Z,Z,Z,Z,S 4 [385,1553],Z,S 4 [281,2169],Z,Z,Z,Z,S 4 [89,6769],Z,Z,Z,Z,S 4 [553,1201],Z,Z,Z,S 4 [25,15057],Z,S 4 [49,10089],S 4 [41,12113]],
  [S 4 [177,3385],Z,S 2 [23937],Z,Z,Z,S 4 [377,1577],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,2737],Z,Z,Z,S 4 [121,4913],Z,S 4 [353,1673],S 4 [217,2793],Z,Z,S 4 [49,10249],S 6 [58,633],Z,S 8 [9,25,2121],S 4 [209,3177]],
  [S 2 [2,6513],Z,S 4 [89,6817],Z,Z,S 4 [105,5489],Z,Z,Z,S 4 [9,16953],S 4 [17,16201],Z,Z,S 8 [41,65,649],Z,Z,Z,Z,Z,S 4 [145,4345],Z,Z,Z,S 8 [17,265,337],Z,S 2 [23945],Z,S 4 [57,9729],Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [17,41,1369],S 2 [24065],S 4 [233,2593],Z,Z,Z,Z,Z,Z,S 4 [601,1065],Z,Z,S 4 [305,1929],Z,Z,Z,S 4 [241,2569],S 8 [9,49,1321],Z,S 4 [521,1409],Z,S 4 [585,1137],S 4 [57,9785],Z,Z,Z,Z,Z],
  [S 8 [9,105,761],S 2 [81,202],Z,Z,S 2 [24073],Z,Z,Z,Z,Z,Z,Z,S 4 [537,1241],Z,Z,Z,Z,Z,S 8 [41,49,753],Z,Z,Z,S 6 [10,3113],S 4 [65,8433],Z,S 4 [57,9825],Z,Z,Z,Z,Z,Z],
  [S 4 [89,6913],Z,Z,Z,Z,Z,S 2 [24081],Z,Z,Z,Z,Z,S 8 [9,81,1041],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,9873],Z,S 4 [225,2777],Z,S 4 [65,8489],Z,Z,S 6 [18,2313]],
  [S 4 [41,12481],S 4 [281,2225],Z,Z,Z,Z,S 4 [25,15161],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [89,6953],Z,S 4 [513,1569],Z,Z,S 4 [713,729],Z,S 4 [249,2433],S 16 [25,41,57,81],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,10481],Z,Z,Z,Z,Z,Z,Z,S 4 [145,4409],Z,Z,Z,Z,Z,S 2 [24089],Z,S 4 [9,25,98],Z,S 4 [233,2633],Z,Z,S 8 [89,121,265],Z],
  [S 4 [17,16473],Z,S 4 [81,7513],Z,S 4 [2,9,865],S 4 [41,12593],S 8 [49,65,609],Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,3153],Z,Z,Z,Z,Z,S 4 [57,10033],Z,Z,Z,Z,S 8 [9,17,2745],S 4 [25,15209],S 4 [41,12633],Z,Z,Z],
  [Z,Z,Z,S 4 [49,10585],Z,Z,S 4 [657,809],Z,Z,Z,Z,Z,S 4 [25,15233],S 8 [81,89,377],Z,S 4 [561,1217],Z,Z,Z,Z,Z,Z,Z,S 4 [305,2097],Z,Z,Z,S 4 [9,17129],Z,Z,S 4 [217,2897],Z],
  [S 8 [49,145,337],S 8 [17,121,665],Z,Z,S 2 [24097],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,1849],Z,S 4 [65,8793],Z,Z,S 4 [57,10121],Z,Z,Z,Z,Z,S 2 [24105],Z,Z,Z,Z,Z,Z],
  [Z,Z,S 2 [24113],Z,Z,Z,Z,Z,S 6 [18,2369],Z,Z,Z,S 4 [105,5865],Z,Z,S 4 [369,1697],S 6 [26,1561],Z,S 8 [9,57,1313],Z,Z,S 8 [17,65,1089],Z,S 4 [361,1713],Z,Z,S 6 [50,689],Z,Z,Z,Z,Z],
  [S 2 [24121],S 4 [25,15393],Z,Z,S 4 [121,5313],Z,Z,Z,S 6 [10,3201],Z,Z,S 4 [89,7241],Z,S 4 [593,1169],Z,S 12 [17,42,145],Z,Z,S 8 [25,209,521],S 4 [9,17225],S 2 [24129],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [25,15417],Z,Z,Z,S 4 [105,5921],Z,S 8 [9,17,2785],S 2 [24137],Z,Z,Z,S 4 [81,7841],Z,Z,Z,Z,Z,S 16 [9,25,49,177],S 4 [257,2441],Z,Z,Z,Z,Z,Z,S 4 [545,1257],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [721,737],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,13057],Z,Z,S 4 [641,897],Z,Z,Z,Z,S 2 [24145],Z,Z,Z],
  [Z,S 2 [24153],S 4 [105,5969],Z,Z,Z,Z,Z,Z,S 4 [89,7345],Z,Z,Z,S 4 [537,1305],Z,Z,S 2 [24161],S 2 [24169],Z,Z,S 4 [569,1225],Z,Z,Z,Z,Z,Z,S 2 [24177],S 4 [393,1649],Z,S 4 [305,2193],Z],
  [Z,S 6 [10,3257],Z,S 4 [209,3361],S 8 [17,81,889],Z,Z,Z,S 2 [24185],Z,Z,Z,Z,Z,Z,Z,S 4 [249,2665],S 6 [18,2425],Z,Z,Z,Z,Z,Z,Z,S 8 [41,177,353],Z,Z,Z,S 4 [105,6153],Z,Z],
  [S 2 [24193],Z,Z,Z,Z,Z,S 4 [385,1681],S 4 [281,2337],Z,S 4 [337,1833],Z,S 8 [17,25,1905],S 4 [57,10513],Z,S 4 [65,9057],Z,Z,Z,Z,Z,S 4 [377,1705],Z,Z,Z,Z,S 4 [241,2753],S 4 [601,1145],Z,Z,Z,Z,Z],
  [Z,Z,S 4 [705,785],Z,Z,S 8 [17,49,1289],Z,S 8 [41,89,633],Z,S 2 [24201],Z,S 4 [57,10561],S 4 [265,2577],Z,Z,Z,Z,Z,Z,S 4 [65,9249],Z,S 4 [225,2945],Z,Z,S 6 [106,257],Z,S 6 [82,529],Z,Z,Z,S 8 [25,41,1249],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,2305],Z,Z,S 4 [361,1753],Z,S 4 [209,3449],Z,Z,Z,S 4 [65,9305],Z,S 6 [10,3297],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [17,16697],Z,Z,S 4 [57,10777],Z,Z,S 4 [2,41,625],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24209],Z,S 4 [9,17465],Z,Z,S 4 [649,857],Z],
  [Z,Z,Z,Z,Z,S 4 [89,7545],Z,Z,Z,Z,Z,Z,Z,S 8 [17,249,521],Z,Z,S 4 [81,8241],Z,Z,Z,S 4 [561,1273],Z,Z,S 2 [24217],Z,Z,S 12 [18,41,233],Z,Z,Z,Z,Z],
  [Z,Z,S 4 [65,9409],Z,Z,S 4 [305,2249],Z,S 16 [9,17,57,217],Z,Z,Z,Z,S 2 [24225],S 2 [24233],S 4 [105,6321],Z,S 4 [241,2809],S 4 [41,13489],Z,S 4 [121,5665],S 8 [17,89,849],Z,Z,Z,Z,Z,S 4 [281,2401],Z,Z,Z,S 4 [225,3121],Z],
  [Z,Z,Z,S 4 [177,3905],Z,S 4 [209,3617],S 8 [25,57,1073],Z,S 8 [9,41,1793],Z,S 2 [24241],S 2 [24249],Z,Z,Z,Z,Z,S 4 [609,1113],Z,S 12 [10,49,265],S 2 [24257],Z,Z,Z,Z,S 2 [24265],Z,S 8 [17,257,513],Z,Z,Z,S 4 [41,13561]],
  [Z,Z,Z,Z,S 2 [24273],S 4 [57,10905],Z,S 2 [24281],S 8 [17,25,2081],S 8 [9,105,825],Z,Z,S 4 [65,9497],Z,Z,Z,S 4 [49,11489],Z,S 4 [337,1897],Z,Z,Z,S 8 [41,121,553],S 2 [24289],Z,Z,S 4 [145,4897],Z,S 2 [24297],Z,Z,S 4 [2,9,1057]],
  [S 2 [24305],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24313],S 8 [9,25,2361],Z,S 2 [24321],Z,S 2 [24329],S 4 [17,16929],Z,S 8 [65,81,545],Z,S 4 [385,1737],Z,Z,S 4 [617,1105],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [41,105,593],Z,Z,Z,S 4 [177,3969],Z,S 8 [49,217,249],Z,Z,Z,Z,S 4 [233,2873],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,13825],S 4 [81,8457],Z,Z,Z],
  [Z,Z,S 4 [57,11001],Z,Z,Z,Z,S 8 [49,225,241],Z,Z,Z,Z,Z,S 4 [361,1825],Z,Z,Z,S 4 [369,1801],Z,Z,Z,Z,Z,S 4 [9,17593],Z,Z,Z,Z,Z,Z,Z,S 8 [25,105,657]],
  [Z,S 4 [2,57,569],Z,Z,S 4 [49,11657],Z,Z,Z,Z,S 4 [41,13921],Z,Z,S 4 [305,2297],S 8 [9,281,529],Z,Z,S 8 [25,89,745],S 4 [713,793],Z,S 4 [753,761],Z,Z,Z,S 4 [17,17025],Z,Z,Z,Z,S 4 [121,5833],Z,S 2 [114,257],Z],
  [Z,S 8 [25,49,1161],Z,Z,Z,Z,S 4 [665,881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,17049],S 6 [2,26,81],Z,Z,Z,Z,S 4 [41,14009],Z,Z,S 4 [105,6673],S 4 [729,769],S 2 [24337],S 2 [24345],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [65,9809],Z,Z,S 4 [521,1721],Z,Z,Z,Z,S 4 [217,3273],Z,S 4 [9,17665],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,17673],Z,Z,Z,S 4 [57,11329],Z]
]
private lemma sGridOK_4 : checkSGrid primeBlocks 4096 sGrid_4 = true := by decide +kernel
private def sGrid_5 : List (List SEntry) := [
  [Z,Z,Z,Z,S 4 [233,2929],Z,Z,S 4 [249,2849],S 2 [24353],Z,Z,Z,Z,Z,S 4 [89,8009],Z,S 8 [9,225,577],Z,Z,Z,Z,S 4 [105,6729],S 4 [25,15953],Z,Z,Z,S 4 [641,1097],Z,S 4 [41,14073],S 6 [58,689],S 4 [241,2913],Z],
  [Z,Z,Z,Z,Z,S 2 [24361],Z,S 8 [25,145,601],Z,S 2 [24369],Z,Z,Z,Z,Z,Z,S 4 [513,1745],Z,S 4 [177,4217],S 4 [41,14105],Z,S 4 [49,12033],Z,Z,Z,Z,S 4 [393,1769],Z,S 8 [9,57,1537],S 4 [89,8049],Z,S 2 [34,1385]],
  [S 2 [24377],Z,Z,Z,Z,Z,S 4 [17,17113],S 4 [9,17697],Z,Z,Z,Z,S 2 [24385],S 2 [24393],Z,Z,Z,Z,Z,S 8 [17,81,1081],S 4 [65,9953],Z,Z,Z,Z,S 4 [561,1329],Z,S 4 [57,11441],Z,S 4 [9,17713],Z,Z],
  [Z,S 8 [41,257,265],S 4 [377,1817],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,16041],Z,Z,Z,Z,S 4 [217,3321],Z,S 4 [633,1121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24401]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24409],Z,Z,Z,S 4 [369,1873],Z,S 8 [9,17,3161],S 2 [24417],S 2 [2,7921],S 4 [177,4265],Z,S 8 [57,225,233],Z,S 4 [89,8265],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [41,14361],Z,Z,S 8 [49,81,625],S 4 [9,17777],Z,Z,Z,S 4 [17,17177],Z,Z,Z,Z,Z,Z,S 8 [9,241,553],Z,Z,S 4 [57,11561],Z,Z,Z,Z,S 4 [41,14393],Z,Z],
  [Z,S 2 [24425],Z,S 4 [65,10105],Z,Z,S 8 [49,105,545],Z,Z,S 4 [209,3849],Z,Z,Z,S 2 [24433],Z,S 4 [537,1417],Z,Z,Z,Z,S 8 [41,81,697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [529,1689],S 4 [9,17929],S 8 [17,25,2233],Z,S 2 [24441],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24449],S 4 [705,865],S 4 [57,11641],S 6 [10,3705],S 2 [2,8025],Z,Z,S 2 [24457],S 8 [17,177,609],Z,Z,Z],
  [S 4 [49,12393],S 4 [105,6905],S 8 [9,41,1921],S 4 [521,1761],S 8 [25,257,337],Z,Z,Z,Z,Z,Z,Z,S 4 [353,2105],Z,Z,S 4 [649,1041],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 2 [24577],Z,Z,Z,Z,S 4 [25,16153],Z,S 4 [89,8409],S 2 [2,8073],S 4 [81,9025],Z,Z,Z,S 8 [9,233,569],Z,Z,S 2 [24585],S 4 [65,10313],Z,S 4 [57,11849],Z,Z,Z,Z,S 4 [9,17961],S 8 [49,209,305],Z,S 4 [105,6945],Z,Z,Z],
  [Z,S 4 [249,2953],Z,Z,S 4 [9,17969],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [617,1201],S 4 [121,6289],Z,Z,Z,S 2 [24593],Z,Z,S 4 [81,9073],Z,S 16 [17,49,65,89],Z,Z,S 4 [2,9,1137],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [145,5401],Z,S 4 [9,17985],Z,Z,Z,Z,Z,Z,Z,S 4 [385,1865],Z,Z,S 6 [10,3769],Z,Z,Z,S 4 [49,12553],Z,Z,S 4 [105,7009],Z,Z,Z,S 8 [9,25,2641],Z,Z,S 6 [18,2841],S 2 [24601]],
  [S 4 [81,9257],Z,Z,Z,Z,Z,S 8 [9,89,1193],Z,S 2 [24609],S 2 [24617],Z,S 4 [2,17,1025],S 8 [25,41,1361],Z,Z,Z,Z,Z,Z,S 4 [369,2049],Z,Z,S 2 [24625],Z,Z,Z,Z,Z,S 4 [9,18009],Z,Z,Z],
  [Z,S 4 [65,10449],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,209,225],Z,Z,Z,S 4 [265,2857],Z,Z,S 16 [9,17,105,145],S 2 [24633],Z,Z,Z,Z,S 2 [24641],S 2 [24649],Z,Z,S 2 [2,8321],Z,Z,Z],
  [S 2 [24657],Z,Z,Z,Z,Z,S 8 [65,177,281],Z,Z,Z,Z,S 4 [49,12665],S 4 [17,17425],S 2 [24665],Z,Z,S 4 [25,16409],Z,Z,Z,S 4 [121,6385],Z,S 4 [81,9369],Z,Z,Z,Z,Z,Z,Z,S 8 [9,249,561],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,49,897],S 6 [10,3825],Z,S 4 [65,10545],Z,S 4 [2,105,337],Z,Z,Z,Z,Z,Z,Z,S 2 [24673],Z,Z,S 4 [657,1089],S 4 [217,3609],Z,Z,Z,S 4 [353,2201],Z,Z],
  [Z,S 8 [81,145,305],Z,Z,S 2 [24681],S 4 [49,12857],Z,Z,Z,Z,S 4 [9,18073],Z,Z,S 4 [17,57,74],Z,Z,Z,Z,Z,S 6 [90,529],S 6 [26,1809],Z,Z,Z,Z,Z,Z,S 2 [24689],S 4 [209,4121],Z,S 2 [4,521],Z],
  [Z,Z,Z,Z,Z,Z,Z,S 6 [18,2889],Z,Z,Z,S 8 [9,177,665],Z,Z,Z,Z,S 4 [537,1593],Z,Z,Z,S 8 [17,225,553],S 4 [65,10753],Z,S 2 [24697],Z,Z,Z,Z,Z,S 4 [641,1177],Z,S 4 [49,12913]],
  [Z,Z,S 4 [89,8825],Z,S 4 [41,15089],Z,Z,Z,Z,Z,S 4 [257,3073],S 4 [57,12345],Z,Z,Z,Z,S 4 [145,5657],Z,Z,Z,S 2 [24705],Z,Z,S 8 [9,81,1241],S 8 [25,233,393],Z,S 8 [65,121,513],S 8 [17,41,1777],S 4 [49,12961],Z,Z,Z],
  [Z,Z,S 6 [10,3881],S 4 [105,7289],Z,S 2 [24713],Z,Z,S 4 [17,17497],Z,Z,Z,Z,S 4 [9,18121],S 4 [713,873],Z,S 4 [377,2057],S 4 [89,8881],Z,S 4 [681,1049],S 2 [24721],Z,Z,Z,S 4 [9,18129],Z,S 8 [25,241,385],Z,S 4 [217,3665],S 4 [633,1209],Z,Z],
  [Z,Z,S 8 [17,81,1169],Z,Z,Z,Z,Z,Z,S 8 [41,57,857],Z,Z,Z,Z,Z,Z,Z,S 2 [24729],Z,Z,S 4 [369,2129],Z,Z,Z,Z,Z,Z,S 2 [24737],Z,S 4 [121,6697],S 4 [105,7329],Z],
  [S 8 [41,89,689],Z,S 2 [24745],Z,S 8 [9,65,1377],Z,S 4 [625,1217],Z,S 4 [57,12457],Z,Z,Z,Z,S 8 [25,81,849],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,18169],S 4 [569,1401],Z,S 4 [225,3585],Z,Z],
  [S 2 [24753],Z,Z,Z,Z,Z,Z,S 4 [57,12497],S 4 [305,2625],S 4 [65,10897],Z,Z,Z,Z,Z,S 8 [25,89,801],S 16 [9,19,49],Z,S 4 [593,1321],Z,Z,Z,Z,Z,Z,S 4 [105,7369],Z,Z,S 2 [24761],Z,Z,Z],
  [Z,Z,S 2 [2,8737],Z,Z,Z,S 8 [9,57,1657],S 4 [609,1233],Z,Z,S 4 [17,17585],Z,Z,S 8 [49,233,257],S 8 [65,145,353],Z,Z,S 8 [9,25,2769],Z,S 2 [24769],Z,Z,Z,Z,Z,S 2 [24777],S 2 [24785],Z,S 8 [9,41,2185],S 4 [265,3097],Z,S 4 [217,3729]],
  [Z,Z,S 4 [25,16561],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [24793],S 4 [769,793],S 4 [17,34,241],Z,S 8 [2,25,41,65],Z,S 2 [24801],Z,Z,S 4 [249,3217],Z,Z,Z,Z,S 4 [9,18209],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [585,1369],Z,S 4 [49,13321],Z,Z,Z,S 4 [17,17601],Z,S 4 [89,9049],Z,Z,Z,Z,Z,Z,Z,S 6 [26,1881],Z,Z,Z,S 4 [521,1889],Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [577,1393],S 4 [57,12649],Z,Z,S 8 [25,225,529],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,4729],S 4 [697,1073],S 4 [89,9089],Z,Z,S 8 [9,17,3441]],
  [Z,Z,Z,S 4 [561,1553],Z,Z,S 4 [121,6841],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,209,513],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [18,25,361],S 2 [24809],Z,Z,Z,Z,Z],
  [Z,Z,S 8 [65,217,233],Z,Z,Z,S 8 [17,41,1841],S 4 [385,2113],S 4 [705,1057],Z,Z,S 8 [9,89,1225],S 4 [145,5881],Z,Z,S 4 [305,2721],S 4 [257,3169],Z,Z,Z,Z,S 4 [369,2209],Z,Z,Z,Z,Z,S 8 [25,49,1257],Z,S 4 [41,15377],Z,Z],
  [Z,S 4 [9,18273],Z,Z,Z,S 4 [721,881],Z,Z,S 4 [241,3337],Z,Z,Z,Z,Z,Z,S 4 [81,9961],Z,Z,Z,S 4 [553,1577],Z,S 4 [249,3265],Z,Z,Z,Z,S 8 [17,89,1113],Z,Z,Z,S 2 [24817],S 8 [57,177,337]],
  [Z,S 4 [601,1313],Z,S 2 [24825],Z,S 4 [105,7689],Z,Z,Z,Z,Z,Z,S 4 [65,11305],S 6 [10,4145],Z,Z,Z,Z,S 2 [24833],Z,Z,Z,Z,S 2 [2,8985],Z,Z,S 4 [81,10025],S 4 [145,5929],Z,Z,Z,Z],
  [S 4 [209,4377],Z,Z,Z,S 2 [24841],Z,Z,Z,Z,S 4 [89,9377],Z,Z,Z,Z,Z,S 2 [24849],Z,Z,S 4 [49,13529],Z,S 2 [24857],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,13001],Z,Z]
]
private lemma sGridOK_5 : checkSGrid primeBlocks 5120 sGrid_5 = true := by decide +kernel
private def sGrid_6 : List (List SEntry) := [
  [S 4 [105,7729],Z,Z,Z,Z,S 6 [81,218],Z,S 2 [24865],Z,S 2 [24873],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,3409],S 4 [89,9441],Z,Z,Z,S 4 [57,13041],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [41,15449],Z,Z,S 4 [145,5985],Z,Z,Z,Z,S 8 [17,121,777],S 8 [9,81,1305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,57,65,105],S 4 [17,17753],Z,S 4 [41,15473],Z],
  [Z,Z,Z,Z,Z,Z,S 6 [10,4233],Z,S 4 [569,1569],S 8 [17,49,1625],Z,Z,Z,S 2 [24881],Z,Z,Z,Z,S 4 [249,3313],Z,Z,Z,S 12 [17,26,305],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 6 [66,641],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [2,9241],Z,S 4 [41,15505],Z,Z,Z,S 4 [17,17785],Z,S 8 [9,121,905],Z,Z,Z,S 8 [89,105,393],Z,Z,S 8 [57,145,529],S 2 [34,1673],Z,Z,S 8 [9,17,3657],S 4 [377,2217],Z],
  [Z,Z,Z,S 8 [41,49,1097],S 4 [513,2145],S 4 [65,11505],Z,Z,S 8 [9,217,633],Z,Z,Z,Z,Z,Z,Z,S 4 [665,1161],Z,S 4 [281,3089],Z,Z,S 2 [24889],S 4 [369,2265],Z,Z,Z,S 8 [25,41,1601],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [625,1273],Z,Z,Z,Z,S 4 [337,2385],Z,S 4 [65,11545],Z,S 4 [233,3465],Z,Z,Z,Z,Z,Z,Z,S 4 [9,18521],S 4 [121,7177],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,145,585],Z,Z,S 6 [18,3209],Z,S 4 [25,16769],Z,S 4 [65,11593],Z,Z,S 4 [609,1297],Z,S 4 [89,9593],Z,S 8 [57,241,257],Z,Z,Z,Z,Z,S 4 [81,10345],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 2 [24897],Z,Z,Z,Z,Z,Z,S 4 [177,4969],Z,Z,Z,Z,Z,S 4 [65,11617],S 4 [57,13353],Z,Z,S 2 [121,194],S 2 [24905],S 2 [24913],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [89,9737],Z,Z,Z,S 4 [81,10393],Z,S 2 [24921],S 2 [24929],Z,Z,S 4 [41,15593],Z,Z,S 2 [24937],Z,Z,Z,S 8 [49,57,785],Z,Z,S 8 [9,145,817],Z,Z,Z,Z,Z,S 4 [305,2825],Z,Z],
  [Z,Z,S 8 [9,25,2937],S 4 [689,1121],Z,Z,Z,Z,Z,Z,Z,S 4 [713,1065],Z,Z,Z,Z,Z,Z,S 8 [81,89,553],Z,S 2 [24945],Z,Z,Z,Z,Z,Z,S 8 [41,121,617],Z,Z,S 4 [65,11817],S 2 [24953]],
  [Z,Z,Z,Z,S 4 [25,16937],S 4 [281,3129],Z,Z,Z,S 4 [673,1185],Z,Z,Z,Z,S 8 [9,49,1857],Z,Z,Z,S 8 [41,57,1041],S 4 [177,5153],Z,S 4 [25,16945],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [2,9489]],
  [Z,Z,S 4 [105,8041],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,14097],S 2 [24961],Z,Z,S 8 [9,361,521],Z,Z,Z,Z,Z,Z,Z,S 6 [26,2137],Z,S 4 [257,3329],Z,Z,Z,Z,S 4 [121,7305],Z],
  [S 4 [41,15649],Z,Z,Z,Z,S 8 [9,377,393],Z,Z,Z,Z,Z,Z,S 4 [249,3433],Z,Z,Z,S 8 [2,9,57,89],S 4 [337,2561],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [745,1025],S 8 [9,17,3793],Z,S 4 [105,8209],Z,Z],
  [Z,S 4 [385,2257],Z,Z,S 4 [209,4665],Z,Z,Z,S 4 [17,18017],S 4 [729,1033],Z,Z,Z,S 4 [65,11993],S 4 [41,15673],Z,Z,S 8 [11,649],Z,Z,Z,Z,S 2 [24969],Z,S 4 [177,5209],Z,Z,S 4 [25,17009],Z,Z,S 2 [25089],Z],
  [Z,S 4 [2,121,353],S 8 [17,49,1697],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,17033],S 2 [25097],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,8257],S 4 [761,897],Z,Z,S 8 [17,41,2073],Z,S 4 [81,10769],S 4 [49,14209]],
  [Z,Z,S 4 [697,1153],Z,Z,Z,Z,Z,S 4 [9,18665],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [9,42,225],Z,Z,Z,S 4 [65,12081],S 4 [281,3185],Z,Z,Z,S 4 [49,14345],Z,Z,Z],
  [Z,Z,Z,Z,S 8 [121,145,241],Z,Z,Z,Z,Z,S 4 [41,15737],Z,Z,Z,Z,Z,S 8 [17,25,2705],Z,Z,S 4 [105,8305],Z,Z,Z,Z,Z,S 4 [49,14385],Z,S 4 [705,1137],Z,S 12 [18,89,177],Z,S 4 [9,18713]],
  [Z,S 8 [25,41,1649],Z,Z,Z,Z,S 2 [25105],Z,Z,S 4 [249,3601],Z,S 4 [57,13673],Z,Z,S 2 [25113],Z,Z,Z,S 4 [25,17065],Z,Z,Z,S 4 [49,14449],Z,Z,Z,Z,Z,S 4 [801,833],Z,Z,Z],
  [S 8 [9,265,593],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,13841],Z,S 4 [89,10065],Z,S 4 [105,8353],Z,Z,Z,Z,S 8 [49,145,537],S 4 [2,25,857],Z,S 4 [9,18745],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [9,18753],Z,Z,Z,Z,S 8 [41,65,849],Z,Z,Z,Z,Z,Z,S 4 [561,1681],Z,S 4 [793,841],Z,Z,Z,Z,S 4 [577,1633],Z,Z,Z,Z,Z,Z,Z,S 4 [225,4105],Z,Z,Z],
  [Z,Z,S 8 [9,177,721],Z,Z,S 4 [2,17,1193],S 4 [209,4777],Z,S 4 [57,13929],Z,S 8 [81,121,521],S 4 [65,12329],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,217,393],Z,Z,Z,S 12 [9,26,369],Z,Z,Z,Z,Z,Z,Z],
  [S 4 [625,1329],Z,S 4 [145,6689],Z,Z,Z,Z,Z,Z,Z,S 8 [49,89,657],Z,S 4 [17,18153],Z,S 8 [9,385,513],Z,Z,S 4 [553,1705],Z,Z,Z,S 4 [81,10929],S 2 [2,9897],Z,S 4 [737,1049],S 8 [9,17,3897],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 2 [25121],S 2 [25129],Z,Z,Z,S 4 [121,7561],Z,S 4 [9,18817],Z,Z,Z,Z,Z,S 4 [65,12409],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [529,2121]],
  [Z,Z,Z,Z,Z,S 8 [9,57,1849],Z,S 4 [2,177,265],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,41,2409],S 4 [145,6745],Z,Z,Z,Z,Z,S 4 [209,4833],Z,Z,S 8 [17,65,1385],Z,Z,Z,S 4 [25,17161],S 4 [105,8513]],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [17,41,2169],S 4 [89,10329],Z,Z,Z,Z,Z,Z,Z,S 4 [121,7705],Z,Z,Z,Z,Z,Z,S 4 [217,4313],Z,Z,Z,Z,S 6 [10,4633],Z,S 8 [41,49,1177],Z],
  [Z,Z,Z,Z,Z,S 2 [25137],Z,S 4 [9,18969],Z,Z,S 2 [25145],Z,Z,Z,Z,Z,Z,Z,S 8 [9,241,617],Z,Z,S 4 [41,15961],Z,S 4 [89,10361],Z,Z,S 4 [105,8569],Z,S 2 [25153],Z,Z,Z],
  [S 4 [145,6777],Z,Z,Z,S 4 [65,12513],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,18217],Z,Z,Z,Z,Z,S 4 [601,1537],S 2 [25161],S 2 [25169],Z,Z],
  [Z,S 8 [57,81,681],S 8 [17,257,569],S 8 [41,249,337],Z,Z,Z,Z,S 4 [209,4881],Z,Z,S 2 [25177],Z,Z,Z,S 6 [18,3425],Z,Z,Z,Z,Z,S 12 [25,50,105],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [57,14161],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,11265],Z,Z,Z,Z,S 4 [41,16025],S 4 [49,15041],S 4 [377,2377],Z,S 12 [10,89,233],Z,Z,Z,S 4 [369,2417],S 4 [217,4361],Z,Z,Z,Z,S 6 [58,809]],
  [Z,Z,Z,S 8 [17,353,393],Z,S 4 [521,2273],S 4 [689,1209],Z,Z,Z,S 2 [25185],Z,Z,Z,Z,Z,Z,S 4 [177,5417],Z,Z,Z,Z,Z,S 4 [81,11321],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [513,2321],S 4 [89,10529],Z,Z,Z,Z,S 4 [241,3857],S 8 [17,25,2817],Z,S 8 [9,49,2097],S 2 [25193],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,4113],Z,S 6 [121,210],Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [9,81,1417],Z,Z,Z,Z,Z,S 4 [713,1145],Z,Z,S 4 [105,8809],Z,S 8 [9,41,2585],Z,Z,Z,Z,S 4 [561,1737],S 4 [89,10577],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,14401],S 8 [25,65,1217],Z,Z]
]
private lemma sGridOK_6 : checkSGrid primeBlocks 6144 sGrid_6 = true := by decide +kernel
private def sGrid_7 : List (List SEntry) := [
  [Z,Z,Z,Z,S 6 [42,1353],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,81,577],Z,S 4 [545,1793],Z,S 4 [281,3345],S 2 [98,529],Z,Z,Z,S 4 [177,5497],S 4 [225,4305],S 6 [18,3593],Z,Z,Z,S 4 [121,7905],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [105,8873],Z,Z,Z,Z,Z,Z,S 4 [145,6921],Z,Z,Z,Z,S 8 [17,41,2225],Z,S 2 [25201],Z,Z,Z,S 4 [81,11433],Z,S 8 [9,57,1905],Z,Z,Z,Z,Z],
  [S 4 [49,15121],S 4 [25,17281],Z,Z,Z,Z,Z,Z,Z,S 4 [41,16105],S 4 [209,5145],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [25209],Z,S 8 [17,57,1721],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 8 [9,17,4177],Z,Z,Z,Z,Z,S 4 [65,12921],S 4 [785,905],Z,S 2 [2,10377],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,5641],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [25,17433],Z,S 6 [10,4809],Z,Z,Z,Z,Z,Z,S 8 [41,81,817],Z,S 4 [729,1105],S 4 [65,12977],Z,Z,Z,Z,Z,Z,S 2 [25217],Z,S 8 [17,369,377],Z,S 4 [105,8953],Z,S 2 [74,633],Z],
  [S 4 [2,217,225],Z,Z,Z,Z,Z,S 4 [641,1337],Z,S 8 [9,257,609],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,49,1801],Z,S 8 [57,65,753],Z,S 4 [25,17441],S 4 [81,11553],Z,Z,Z,Z,Z,S 4 [233,4097]],
  [Z,S 6 [18,3649],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [145,7017],Z,Z,Z,Z,S 2 [25225],Z,Z,S 4 [41,16177],Z,Z,Z,S 4 [105,9001],Z,Z,S 6 [26,2313],Z,S 4 [265,3697],Z,S 4 [89,10881],Z],
  [S 4 [177,5721],S 2 [25233],Z,Z,S 4 [81,11601],S 4 [121,8057],Z,Z,S 4 [17,18481],Z,S 8 [9,41,2617],Z,S 4 [761,1097],Z,Z,S 4 [569,1745],Z,Z,Z,Z,Z,S 8 [9,17,4249],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [25241],Z],
  [S 12 [10,65,305],Z,S 4 [2,17,1225],S 4 [657,1265],Z,Z,Z,Z,Z,Z,Z,S 8 [9,49,2193],Z,S 8 [25,89,1081],Z,S 8 [17,81,1321],Z,Z,S 4 [105,9041],S 4 [57,14969],Z,S 4 [537,1897],Z,Z,S 4 [41,16225],Z,S 4 [145,7169],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [217,4473],Z,Z,Z,Z,S 8 [49,121,601],S 8 [17,225,617],Z,Z,Z,Z,Z,S 8 [25,41,1769],Z,Z,Z,S 2 [2,10601],Z,S 4 [337,2801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [49,177,529],Z,Z,Z,Z,Z,S 4 [257,3801],Z,Z,Z,Z,Z,S 8 [25,57,1377],Z,Z,S 4 [233,4153],Z,Z,Z,S 4 [9,19209],Z,S 4 [665,1257],S 4 [361,2681],Z,Z,Z,S 4 [721,1161]],
  [Z,Z,Z,Z,Z,S 4 [81,11833],Z,Z,Z,Z,S 6 [18,3713],Z,Z,Z,S 4 [9,19233],S 4 [65,13185],S 4 [57,15025],S 2 [25249],Z,Z,S 4 [41,16393],Z,S 2 [25257],S 8 [17,281,561],Z,Z,S 4 [769,1065],Z,Z,Z,Z,Z],
  [Z,S 2 [25265],Z,Z,S 16 [9,17,25,545],Z,Z,Z,S 4 [105,9273],Z,Z,Z,Z,Z,Z,Z,S 4 [81,11897],Z,Z,Z,Z,Z,Z,S 2 [25273],Z,Z,S 8 [9,89,1401],Z,Z,Z,Z,Z],
  [Z,S 4 [377,2601],Z,Z,S 2 [25281],Z,S 8 [25,217,577],Z,Z,S 4 [801,1025],Z,Z,Z,Z,S 8 [57,121,593],S 4 [553,1817],Z,Z,S 4 [225,4417],S 2 [25289],Z,Z,Z,Z,Z,S 12 [41,49,66],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [105,9337],Z,Z,S 4 [2,9,1369],S 4 [305,3249],Z,S 4 [89,11049],S 4 [825,897],Z,Z,Z,S 4 [793,1033],Z,S 4 [41,16441],Z,Z,S 4 [833,889],Z,S 4 [385,2593],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [9,41,2713],Z,Z,S 4 [25,17561],Z,S 8 [17,57,1761],S 4 [513,2433],S 4 [257,3841],Z,Z,S 4 [121,8385],Z,Z,Z,Z,Z,S 2 [2,10873],Z,Z,Z,S 6 [26,2369],Z,Z,Z,S 2 [25297]],
  [Z,Z,Z,S 4 [65,13401],S 2 [25305],Z,S 4 [17,18601],S 4 [145,7297],Z,Z,Z,Z,Z,Z,S 4 [209,5329],Z,Z,S 4 [81,12049],Z,Z,S 2 [25313],Z,Z,Z,Z,Z,Z,S 4 [673,1289],S 4 [841,873],Z,S 4 [9,34,337],S 4 [849,857]],
  [Z,Z,Z,Z,Z,S 4 [241,4209],Z,S 4 [89,11281],Z,S 8 [9,217,689],S 8 [57,265,281],Z,Z,Z,Z,Z,S 2 [25321],Z,Z,Z,S 8 [9,121,1185],Z,Z,Z,Z,S 4 [105,9433],Z,S 4 [225,4465],S 4 [81,12089],Z,S 2 [25329],S 8 [9,25,3417]],
  [S 2 [25337],Z,Z,Z,Z,Z,S 2 [25345],Z,Z,S 4 [57,15137],Z,Z,Z,Z,S 2 [25353],Z,S 4 [25,17609],Z,Z,Z,Z,Z,S 8 [89,145,361],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,15153],Z,Z,S 6 [10,5169],Z,Z,Z,Z,Z,Z,S 8 [25,65,1273],Z,S 8 [105,177,249],Z,Z,Z,Z,Z,Z,S 4 [17,18641],Z,Z,S 4 [233,4297],S 4 [209,5369]],
  [Z,Z,Z,Z,Z,S 4 [89,11361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,12153],S 4 [609,1585],Z,Z,Z,S 8 [9,65,1785],Z,Z,S 4 [625,1553],Z,S 4 [369,2737],Z,Z,Z],
  [Z,Z,S 8 [9,17,4401],Z,Z,S 8 [25,145,713],Z,Z,S 4 [377,2673],S 4 [633,1409],Z,Z,S 4 [217,4769],Z,Z,S 8 [17,105,1153],S 2 [25361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [18,65,241],S 4 [81,12169],S 6 [50,1089],Z],
  [Z,Z,Z,Z,S 4 [225,4641],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,3873],Z,Z,Z,Z,Z,Z,Z,S 8 [9,177,777],S 2 [25369],Z,Z,S 4 [281,3681],Z,Z],
  [Z,S 4 [65,13617],S 4 [385,2633],S 8 [17,89,1297],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [2,11017],Z,Z,Z,S 8 [17,209,697],Z,Z,Z,S 4 [145,7441],S 4 [601,1657],S 4 [521,2441],Z,Z,S 4 [545,1921],Z,S 4 [41,16537],Z,S 8 [17,121,1049],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [337,2905],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,89,809],S 6 [81,234],Z,Z,Z,Z,Z,Z,Z,Z,S 6 [26,2425],Z,Z,Z],
  [S 4 [617,1577],Z,S 4 [57,15193],Z,Z,S 4 [105,9577],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,4433],Z,Z,S 4 [257,3953],Z,S 2 [25377],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [577,1809]],
  [Z,Z,Z,S 4 [145,7497],Z,Z,Z,Z,Z,Z,Z,S 4 [17,18761],Z,S 4 [225,4705],Z,S 8 [25,49,1617],S 4 [65,13705],S 4 [361,2793],Z,S 4 [241,4329],S 4 [585,1777],Z,S 2 [25385],Z,Z,Z,Z,Z,Z,S 6 [10,5281],Z,Z],
  [Z,Z,Z,Z,Z,S 8 [19,593],Z,S 4 [353,2865],Z,S 4 [81,12449],Z,Z,Z,Z,Z,Z,S 4 [89,11577],Z,S 4 [17,18793],Z,Z,Z,Z,S 4 [729,1201],Z,Z,Z,Z,Z,Z,Z,S 4 [4,17,57]],
  [Z,Z,Z,S 4 [121,8785],S 4 [745,1193],Z,Z,S 2 [34,2105],Z,S 8 [9,49,2297],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,16585],S 4 [369,2777],Z,Z],
  [S 2 [25393],Z,Z,S 4 [177,6201],S 4 [25,17745],Z,S 8 [17,49,2049],S 2 [25401],Z,Z,Z,S 4 [529,2361],Z,Z,Z,S 4 [377,2745],Z,Z,S 4 [217,4873],S 8 [17,41,2401],Z,S 8 [9,25,3641],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [65,81,665]],
  [Z,Z,Z,Z,Z,Z,S 8 [25,121,785],Z,Z,Z,Z,Z,Z,Z,S 4 [89,11649],Z,Z,Z,Z,Z,Z,Z,S 12 [10,105,225],S 8 [25,257,537],Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [49,15633],S 8 [2,9,41,145],Z,Z,S 4 [65,14001],Z,Z,Z,Z,Z,S 6 [81,242],Z,Z,Z,Z,Z,S 4 [337,3081],Z,Z,Z,Z,Z,Z,Z,S 4 [41,16625],Z,Z,Z,Z,Z,Z,S 4 [761,1177]]
]
private lemma sGridOK_7 : checkSGrid primeBlocks 7168 sGrid_7 = true := by decide +kernel
private def sGrid_8 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,S 4 [817,1073],Z,Z,S 4 [177,6265],S 8 [65,121,569],S 4 [25,17793],Z,Z,Z,Z,Z,Z,S 6 [106,521],S 2 [2,11425],Z,Z,S 4 [81,12601],Z,S 4 [513,2665],Z,Z,S 8 [49,57,1057],S 8 [17,25,3193],S 4 [305,3401],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 6 [42,1561],Z,Z,Z,Z,Z,S 8 [25,89,1169],Z,Z,Z,S 4 [145,7753],S 2 [25409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [26,41,233],Z,Z],
  [S 4 [81,12641],Z,Z,S 4 [2,209,281],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [105,121,361],Z,Z,S 12 [10,17,681],Z,Z,Z,Z,S 8 [41,49,1281],Z,Z,Z,Z,Z,Z,S 4 [89,11913],Z,Z,S 2 [25417],Z],
  [Z,Z,Z,Z,Z,S 4 [9,19529],Z,Z,S 4 [865,905],Z,Z,Z,Z,Z,Z,Z,S 4 [9,25,138],Z,Z,Z,S 2 [2,11497],Z,Z,Z,Z,Z,S 4 [257,4193],Z,Z,Z,Z,S 4 [145,7809]],
  [Z,S 8 [25,241,561],Z,Z,S 4 [673,1345],Z,S 4 [9,19537],S 4 [105,9977],Z,Z,S 4 [89,11969],Z,Z,Z,Z,S 4 [121,8969],Z,Z,Z,Z,Z,Z,S 8 [57,81,737],Z,Z,S 4 [41,16673],Z,Z,Z,S 8 [17,65,1673],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [553,2057],S 2 [25425],S 4 [769,1145],Z,S 2 [25433],Z,Z,S 8 [25,209,633],Z,S 4 [377,2785],Z,S 4 [217,5129],Z,Z,Z,S 2 [25441],S 4 [9,19545],Z,Z],
  [Z,Z,S 8 [65,105,601],Z,Z,Z,S 4 [265,4129],Z,Z,Z,Z,Z,Z,Z,S 4 [145,7857],Z,Z,Z,S 8 [121,177,233],Z,S 4 [57,15489],Z,Z,Z,S 4 [577,1881],Z,S 2 [25449],Z,Z,Z,S 16 [9,17,41,529],Z],
  [Z,Z,Z,S 4 [305,3457],Z,Z,Z,S 8 [25,65,1329],S 8 [89,225,249],Z,Z,Z,S 6 [82,641],Z,S 4 [393,2753],Z,S 2 [34,2201],Z,Z,Z,Z,Z,S 4 [281,3865],S 4 [585,1841],S 8 [17,25,3233],Z,Z,Z,S 4 [385,2761],Z,Z,S 4 [9,19569]],
  [Z,Z,Z,Z,Z,Z,Z,S 2 [2,11609],Z,Z,Z,Z,S 8 [41,65,1113],Z,Z,S 2 [25457],Z,Z,S 8 [17,57,1889],Z,Z,Z,Z,S 8 [81,89,617],S 4 [241,4441],Z,Z,Z,Z,S 6 [146,257],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [209,5801],Z,Z,Z,Z,Z,S 8 [9,25,3777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,19593],S 4 [177,6425],S 4 [2,105,537],S 4 [17,19033],Z,Z,Z,Z,Z,Z],
  [Z,S 6 [10,5441],S 4 [81,12993],Z,Z,Z,Z,S 4 [361,2897],Z,S 4 [353,3113],Z,Z,S 4 [9,19609],Z,Z,Z,S 4 [57,15553],Z,Z,Z,Z,S 4 [825,1097],Z,Z,S 4 [121,9225],S 4 [49,15897],Z,Z,Z,Z,S 6 [26,2657],Z],
  [S 6 [18,4161],Z,Z,Z,Z,Z,S 2 [25465],Z,Z,Z,S 4 [833,1081],Z,Z,S 16 [9,17,81,265],Z,S 8 [25,57,1609],Z,S 4 [225,4921],Z,S 4 [105,10273],Z,Z,S 4 [49,15905],Z,Z,Z,Z,S 4 [65,14465],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,2289],Z,Z,S 4 [25,18025],Z,Z,Z,Z,Z,Z,S 4 [81,13073],Z,Z,Z,S 4 [177,6481],Z,Z,S 4 [369,2881]],
  [Z,Z,S 4 [25,18041],Z,S 8 [9,89,1641],Z,Z,Z,Z,Z,S 4 [305,3633],Z,Z,S 8 [41,57,1241],Z,Z,Z,Z,Z,Z,Z,S 4 [657,1385],Z,Z,S 4 [889,1025],Z,S 6 [10,5505],S 8 [17,145,897],Z,Z,Z,Z],
  [S 4 [257,4321],Z,S 4 [337,3177],Z,Z,S 8 [9,65,1913],Z,Z,Z,S 4 [841,1065],Z,S 2 [2,11953],S 4 [57,15601],Z,S 2 [25473],S 2 [25481],Z,Z,Z,S 4 [89,12353],Z,S 8 [17,25,3289],Z,Z,S 4 [849,1041],Z,Z,S 8 [9,41,2921],Z,Z,Z,Z],
  [Z,Z,Z,S 4 [545,2185],Z,Z,S 8 [9,25,3833],Z,Z,S 4 [105,10321],S 8 [49,65,857],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [873,1033],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [2,9,17,233],S 4 [393,2809],Z,Z],
  [Z,S 4 [177,6681],S 4 [89,12385],Z,Z,Z,S 4 [561,2113],S 12 [9,50,209],Z,S 12 [18,41,385],Z,Z,Z,Z,S 2 [25601],S 4 [65,14881],Z,Z,S 4 [9,19689],Z,Z,Z,Z,S 2 [25609],Z,S 8 [25,81,1233],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [121,9401],S 4 [249,4425],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [553,2153],Z,S 4 [777,1161],Z,Z,S 4 [89,12425],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,3153],Z,Z,Z,S 4 [9,19721],Z],
  [Z,S 8 [49,217,513],Z,S 2 [25617],S 4 [81,13193],Z,Z,S 2 [114,521],Z,Z,S 4 [17,19145],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [34,65,145],Z,Z,S 4 [281,3961],S 4 [25,18097],S 4 [2,49,729],Z],
  [S 4 [89,12465],Z,Z,S 4 [257,4369],S 8 [17,121,1129],Z,S 4 [177,6737],Z,Z,S 4 [609,1713],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,5961],S 4 [745,1225],Z,Z,Z,Z,Z,Z],
  [S 4 [9,19777],Z,Z,Z,Z,Z,S 4 [57,15657],Z,Z,Z,Z,Z,S 2 [25625],Z,Z,S 4 [2,89,601],Z,S 4 [233,4745],Z,Z,S 4 [625,1681],Z,Z,S 2 [25633],S 8 [17,49,2209],S 4 [537,2281],Z,Z,Z,Z,Z,Z],
  [Z,S 8 [9,25,3889],Z,S 4 [65,14961],Z,Z,Z,S 4 [121,9481],S 4 [145,8273],Z,Z,Z,S 6 [10,5729],Z,Z,Z,S 2 [25641],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,4337],Z,Z,S 4 [89,12537],S 8 [17,249,633]],
  [S 2 [2,12145],Z,S 4 [9,19801],Z,S 8 [57,217,377],Z,S 4 [681,1361],Z,S 4 [65,14993],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [593,1857],Z,Z,Z,Z,S 8 [9,41,3105],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,6145],Z,Z,Z,S 8 [65,89,673],Z,S 8 [41,49,1337],Z,Z,Z,Z,Z,S 4 [649,1417],Z,S 4 [145,8313],Z,S 4 [9,19809],Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [57,15721],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,225,393],Z,Z,S 8 [9,281,641],S 4 [105,10569],Z,S 6 [66,761],Z,Z,Z,S 4 [385,2873],Z,S 4 [25,18161],S 4 [721,1257],S 8 [9,17,4937],Z,Z,Z,Z,S 4 [785,1185]],
  [Z,S 6 [58,1089],S 2 [2,12321],S 4 [569,2145],Z,S 6 [10,5777],S 4 [233,4817],Z,Z,Z,Z,S 4 [353,3201],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,41,2697],Z,S 2 [25649],Z,S 4 [305,3761],Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [17,19249],S 4 [881,1049],Z,S 4 [529,2641],Z,Z,S 4 [217,5361],Z,Z,Z,S 16 [25,41,89,105],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,2849],Z,Z,Z,Z,Z,S 16 [9,25,65,249],Z,Z,Z],
  [Z,Z,S 8 [41,265,521],Z,Z,Z,Z,S 4 [9,19841],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,9601],S 4 [81,13497],Z,Z,S 4 [241,4785],Z,Z,S 2 [25657],Z,Z,S 4 [89,12681],Z,S 4 [817,1153],Z,S 8 [25,57,1665],Z],
  [Z,Z,S 4 [17,19273],Z,Z,S 4 [737,1249],Z,S 2 [25665],Z,Z,Z,Z,Z,S 2 [25673],Z,S 8 [17,25,3385],Z,Z,Z,Z,S 4 [337,3281],S 8 [145,177,225],S 2 [25681],Z,Z,Z,Z,Z,Z,S 8 [49,57,1137],S 6 [10,5825],Z],
  [Z,S 4 [369,3121],Z,Z,Z,Z,S 4 [65,15081],Z,Z,S 16 [9,17,89,257],Z,S 4 [553,2217],Z,Z,Z,Z,Z,Z,Z,S 4 [121,9753],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,17105],Z],
  [Z,Z,S 4 [25,34,281],Z,Z,Z,Z,S 4 [81,13569],Z,Z,Z,S 8 [65,209,377],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,16129],Z,S 2 [25689],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 2 [25697],S 8 [25,145,769],Z,Z,Z,Z,Z,Z,S 4 [9,19977],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,121,1289],Z,Z,S 4 [249,4721],Z,Z,Z,S 2 [25705],S 4 [697,1377],S 4 [305,3817]]
]
private lemma sGridOK_8 : checkSGrid primeBlocks 8192 sGrid_8 = true := by decide +kernel
private def sGrid_9 : List (List SEntry) := [
  [S 2 [25713],Z,Z,Z,S 6 [18,4393],Z,Z,S 4 [89,12897],Z,Z,S 4 [577,2137],S 4 [241,4841],Z,Z,Z,Z,Z,S 8 [17,49,2265],Z,Z,Z,S 4 [65,15129],Z,S 8 [2,11,25],Z,Z,Z,S 4 [393,2913],Z,S 4 [81,13649],Z,S 4 [713,1313]],
  [Z,Z,S 4 [9,19993],S 4 [385,2929],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,16161],Z,Z,Z,Z,Z,Z,S 2 [25721],S 4 [89,12945],Z,S 16 [9,17,57,361],S 8 [25,121,865],Z,Z,S 4 [209,6313],S 4 [585,2073],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 6 [2,42,81],Z,Z,Z,Z,Z,Z,Z,S 4 [233,4905],Z,S 4 [17,19321],Z,S 4 [609,1753],Z,Z,Z,Z,S 4 [9,20009],Z,Z,S 4 [601,1849],Z,S 2 [25729],Z],
  [Z,Z,Z,S 4 [905,1057],Z,S 4 [89,13009],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,13833],Z,Z,S 8 [41,57,1305],Z,Z,S 4 [2,17,1401],S 4 [9,20017],Z,S 4 [121,9889],S 8 [25,337,521],Z,Z],
  [Z,Z,S 4 [145,8577],S 4 [801,1193],Z,S 8 [9,49,2625],Z,Z,Z,S 4 [665,1545],S 4 [593,1929],Z,S 4 [793,1201],Z,Z,Z,S 6 [10,5937],Z,Z,Z,S 4 [89,13049],Z,S 4 [249,4761],Z,Z,Z,Z,S 4 [9,20041],Z,Z,S 4 [81,13873],Z],
  [Z,Z,S 8 [49,241,369],Z,Z,Z,Z,S 4 [225,5353],Z,Z,Z,Z,Z,S 12 [18,105,209],Z,Z,S 8 [25,265,569],Z,Z,Z,S 4 [57,15977],Z,Z,Z,Z,Z,Z,Z,S 4 [9,20049],Z,Z,Z],
  [Z,S 6 [26,2841],Z,S 4 [89,13089],Z,Z,Z,S 8 [9,17,5241],Z,Z,S 4 [633,1721],Z,Z,Z,Z,Z,Z,Z,S 16 [9,25,41,377],S 4 [57,15985],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,16249],Z,Z,Z],
  [S 4 [825,1177],Z,Z,Z,Z,Z,Z,S 2 [25737],S 8 [9,105,1393],Z,Z,Z,Z,Z,Z,S 4 [257,4657],Z,Z,Z,S 8 [9,65,2177],S 8 [25,81,1297],Z,Z,Z,Z,Z,Z,Z,S 2 [25745],Z,Z,Z],
  [Z,S 4 [833,1169],Z,Z,Z,Z,Z,Z,Z,S 6 [10,5993],Z,Z,S 2 [2,12825],S 4 [353,3297],Z,Z,S 4 [561,2257],Z,Z,Z,Z,Z,S 8 [25,49,1793],Z,Z,Z,Z,Z,Z,Z,S 4 [209,6409],S 8 [9,81,1833]],
  [S 4 [145,8769],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,393,553],S 2 [34,2345],Z,Z,Z,Z,S 8 [57,225,385],Z,S 4 [641,1689],S 8 [49,249,361],Z,S 4 [9,20073],Z,Z,Z,S 4 [241,4953],Z,Z,Z,S 4 [2,65,681],Z,Z],
  [Z,S 2 [25753],Z,Z,Z,S 8 [41,121,729],S 4 [649,1593],Z,Z,Z,S 4 [81,14041],Z,Z,Z,Z,S 4 [57,16049],S 8 [51,89],Z,Z,S 4 [217,5705],S 2 [25761],Z,S 12 [9,18,673],S 4 [265,4617],Z,Z,Z,S 4 [537,2385],Z,Z,Z,Z],
  [Z,S 4 [9,20113],Z,Z,Z,Z,S 4 [337,3361],Z,Z,Z,Z,Z,S 4 [9,20121],Z,S 4 [2,57,745],S 4 [145,8833],Z,Z,Z,S 4 [41,17265],S 2 [25769],Z,S 4 [841,1145],Z,Z,Z,S 4 [233,5177],Z,Z,S 4 [17,19497],Z,S 4 [89,13313]],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [65,15217],S 4 [121,10097],Z,Z,Z,Z,Z,S 4 [177,7201],S 4 [209,6473],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,11105],Z,Z,Z,Z,Z,Z],
  [S 4 [81,14081],Z,Z,S 8 [9,369,577],Z,S 2 [25777],Z,S 4 [49,16457],Z,Z,S 4 [529,2769],Z,S 8 [57,65,897],Z,S 8 [9,89,1745],Z,Z,Z,S 4 [689,1409],Z,Z,S 4 [857,1113],Z,S 2 [25785],Z,S 8 [9,225,753],Z,Z,Z,Z,S 8 [17,145,1097],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [873,1105],S 16 [17,57,81,121],Z,Z,Z,S 8 [9,41,3241],Z,S 8 [25,65,1553],Z,Z,S 4 [105,11273],Z,Z,Z,Z,S 4 [377,3161],Z,Z,Z,S 4 [89,13361],Z,Z],
  [Z,Z,S 6 [26,2889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,20145],Z,Z,Z,Z,Z,S 8 [65,81,721],Z,S 4 [809,1209],Z,Z,S 6 [10,6225],Z,Z,S 8 [49,265,353],S 6 [18,4649]],
  [Z,S 2 [2,13025],Z,S 2 [25793],S 4 [25,18513],Z,Z,S 2 [25801],Z,Z,Z,Z,S 8 [17,89,1585],S 4 [145,8929],S 4 [121,10289],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1033,1065],S 4 [17,19521],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [761,1281],Z,Z,Z,S 4 [601,1905],Z,Z,Z,Z,S 4 [361,3273],Z,S 2 [25809],S 2 [25817],Z,Z,Z,Z,S 2 [25825],Z,Z,Z,Z,S 4 [89,13417],Z,Z,Z,S 4 [609,1825]],
  [Z,S 4 [593,2097],S 8 [41,225,545],Z,Z,Z,S 2 [25833],Z,Z,Z,Z,Z,S 4 [81,14193],Z,Z,S 4 [337,3449],Z,S 4 [121,10297],Z,S 4 [9,20177],Z,Z,Z,S 2 [25841],Z,S 12 [25,42,217],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [17,241,657],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,17409],Z,Z,S 2 [25849],S 12 [10,17,737],S 2 [25857],Z,Z,Z,Z,Z,S 4 [25,18529],Z,S 2 [25865],Z,Z],
  [Z,Z,S 2 [25873],Z,Z,S 8 [57,105,697],Z,Z,Z,Z,S 8 [9,65,2241],Z,Z,Z,S 8 [17,281,625],Z,Z,Z,Z,Z,S 2 [2,34,121],S 8 [9,513,561],S 2 [25881],S 2 [25889],Z,S 4 [89,13465],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [57,233,369],Z,Z,Z,S 6 [18,4713],Z,Z,S 8 [9,145,1217],Z,Z,S 4 [25,18553],Z,Z,Z,Z,S 4 [521,3073],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,7337],Z,Z],
  [S 4 [105,11449],Z,Z,Z,S 2 [25897],Z,Z,Z,S 4 [89,13513],Z,Z,S 4 [225,5673],Z,Z,Z,S 4 [17,19553],Z,Z,Z,Z,Z,S 4 [633,1761],Z,S 8 [9,121,1345],S 4 [257,4825],Z,Z,Z,S 8 [17,217,713],S 4 [529,2833],Z,Z],
  [Z,Z,S 12 [9,58,209],S 4 [41,17449],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [665,1617],Z,Z,Z,Z,Z,Z,Z,S 4 [2,17,1569],S 4 [89,13545],S 8 [9,81,1897],Z,Z,Z,S 4 [617,1817],Z,S 4 [241,5249],Z],
  [Z,S 4 [57,16185],Z,S 24 [9,17,26,49],Z,Z,Z,Z,Z,Z,S 4 [249,5121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [25905],Z,Z,Z,Z,S 4 [121,10433],S 4 [305,4137],S 2 [25913],Z,Z,Z],
  [Z,S 4 [881,1129],S 4 [177,7377],Z,Z,Z,S 4 [89,13593],S 2 [2,13329],Z,Z,Z,Z,Z,Z,Z,S 4 [9,20217],Z,Z,Z,Z,Z,Z,S 8 [25,105,1121],Z,Z,S 4 [233,5305],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [281,4449],Z,Z,Z,Z,Z,S 4 [25,18609],Z,S 4 [145,9097],Z,S 2 [25921],S 4 [265,4793],Z,Z,Z,Z,Z,Z,S 4 [209,6809],Z,Z,Z,Z,S 4 [2,25,1241],Z,Z,Z,Z,S 4 [121,10489],S 8 [17,57,2273],Z],
  [Z,Z,Z,Z,S 2 [25929],Z,Z,Z,S 4 [65,15513],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,105,1561],Z,S 2 [25937],Z,Z,Z,Z,Z,S 4 [81,14873],Z,Z,S 4 [9,20225],S 4 [57,16265],Z,Z],
  [Z,Z,Z,S 4 [585,2225],S 8 [41,89,1089],Z,Z,S 8 [9,177,1049],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,5465],Z,Z,S 4 [241,5289],Z,Z,Z,Z,Z,Z,S 8 [25,57,1785],Z,Z,Z],
  [S 4 [121,10537],S 2 [25945],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,18633],Z,Z,Z,Z,S 8 [41,65,1233],Z,S 4 [681,1601],Z,Z,Z,Z,S 4 [17,19641],S 2 [2,13393],S 4 [57,16401],Z,Z,S 8 [9,25,4385],Z],
  [Z,Z,Z,S 2 [25953],Z,Z,Z,Z,Z,S 8 [9,41,3353],S 4 [569,2321],Z,Z,Z,Z,Z,S 2 [25961],Z,Z,S 4 [17,19649],Z,Z,Z,Z,Z,S 2 [25969],Z,Z,Z,Z,Z,Z],
  [S 16 [17,25,41,353],Z,S 8 [89,217,305],S 4 [121,10593],Z,Z,Z,S 8 [105,145,377],Z,S 2 [25977],Z,S 4 [2,49,793],S 4 [177,7481],Z,Z,Z,S 4 [801,1225],Z,Z,S 4 [265,4849],S 4 [281,4489],Z,S 4 [601,2081],Z,Z,Z,S 10 [20,81],Z,Z,Z,Z,Z]
]
private lemma sGridOK_9 : checkSGrid primeBlocks 9216 sGrid_9 = true := by decide +kernel
private def sGrid_10 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,S 2 [25985],S 2 [25993],Z,S 4 [49,16609],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [89,13889],Z,Z,Z,Z,Z,Z,S 4 [57,16433],Z,S 4 [561,2353],Z,Z,S 4 [537,2609],S 4 [257,4945],Z],
  [S 2 [26113],Z,S 4 [105,11793],Z,S 8 [27,361],Z,Z,Z,Z,Z,Z,Z,S 8 [9,241,729],Z,Z,Z,Z,Z,S 2 [26121],Z,Z,Z,Z,S 8 [9,57,2705],Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [89,13945],S 2 [26129],Z,Z,S 4 [249,5233],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,9,1777],Z,Z,Z,S 4 [177,7537],Z,Z,Z,Z,Z,Z,S 6 [10,6489],Z,Z,Z,Z,S 4 [105,11857],S 4 [905,1137],S 4 [49,16641]],
  [Z,Z,Z,S 8 [9,233,745],Z,S 4 [217,6025],S 4 [225,5841],Z,Z,Z,S 6 [42,1809],S 6 [66,825],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,15001],S 8 [17,49,2417],Z,Z,Z],
  [Z,S 4 [41,17569],Z,Z,S 4 [9,20313],Z,Z,Z,Z,Z,Z,S 4 [625,1865],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,19737],Z,S 8 [41,105,833],S 6 [50,1265],Z,S 4 [25,18721],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 8 [81,209,369],S 4 [281,4673],Z,Z,Z,Z,S 8 [25,121,1057],Z,Z,S 4 [2,41,1073],S 8 [9,17,5697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,3217]],
  [S 4 [657,1673],S 4 [257,5137],Z,S 4 [241,5377],Z,Z,S 8 [9,41,3393],Z,S 2 [26137],Z,Z,Z,S 2 [26145],S 4 [89,14049],Z,Z,Z,S 12 [10,81,353],Z,Z,S 4 [145,9465],S 4 [577,2313],Z,Z,S 4 [777,1257],Z,Z,Z,S 4 [9,20329],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,3169],Z,Z,S 2 [26153],Z,Z,S 6 [121,226],Z,S 8 [17,57,2329],Z,Z,Z,Z,Z,Z,S 4 [233,5449],Z,Z,Z,Z,S 4 [9,20337],Z,Z],
  [S 2 [26161],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,41,3089],S 4 [697,1609],Z,S 4 [105,12009],Z,S 4 [57,16497],Z,S 4 [25,18785],S 4 [9,20353],Z,Z,Z,S 4 [209,6993],Z,Z,Z,S 4 [177,7737],Z,Z,S 4 [9,20361],Z],
  [Z,Z,S 4 [41,17617],S 8 [25,145,841],Z,Z,Z,S 4 [81,15065],Z,Z,Z,Z,S 4 [545,2585],Z,Z,S 4 [57,16505],Z,Z,S 8 [17,121,1249],Z,Z,S 2 [26169],Z,S 2 [26177],S 4 [761,1337],S 4 [41,17633],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [265,4977],Z,S 4 [529,2937],S 2 [26185],Z,Z,Z,Z,Z,S 8 [11,849],Z,Z,Z,Z,Z,Z,S 2 [26193],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [89,241,281],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [737,1361],Z,Z,S 4 [17,34,393],S 8 [25,41,2393],Z,Z,Z,S 8 [9,217,809],Z,Z,Z,Z,S 4 [305,4345],Z,Z,S 4 [2,17,1641],Z,S 4 [121,10913],Z,Z,S 8 [25,225,641],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [889,1193],Z,S 4 [105,12097],Z,Z,Z,Z,S 8 [25,89,1321],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,17657],Z,Z,Z,S 4 [713,1537],S 8 [17,25,3905],S 2 [26201],Z,Z,Z,Z],
  [Z,S 4 [873,1201],Z,Z,Z,Z,Z,S 8 [17,369,553],S 4 [81,15097],Z,Z,Z,Z,Z,Z,S 4 [593,2249],Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,65,89,121],Z,Z,Z,Z,Z,Z,S 4 [105,12121]],
  [Z,S 8 [17,145,1177],S 4 [353,3705],S 12 [10,41,601],Z,Z,Z,Z,S 2 [26209],Z,Z,Z,S 2 [26217],S 4 [25,18961],Z,Z,Z,S 4 [785,1289],Z,S 4 [81,15113],S 4 [513,3265],S 2 [2,13913],S 4 [1025,1169],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [177,7849],Z,Z,S 8 [17,265,649],Z,Z,Z,S 2 [26225],Z,S 4 [217,6305],S 4 [9,25,154],Z,Z,Z,S 4 [337,3809],Z,S 12 [18,49,377],Z,Z,Z,S 4 [209,7193],S 8 [9,105,1633],S 4 [121,10977],Z,Z,Z,Z],
  [Z,S 4 [225,6001],S 8 [17,65,2105],Z,S 4 [521,3225],Z,Z,S 2 [162,257],S 8 [41,57,1417],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [89,14337],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [673,1697],Z,Z,S 4 [681,1649],S 2 [26233],Z,Z,S 4 [49,16745],Z,Z,Z,S 4 [25,18985],Z,S 4 [105,12289],Z,Z,Z,Z,S 2 [26241],Z,S 6 [10,6833],S 4 [1033,1145],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [769,1313],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1041,1113],S 4 [145,9793]],
  [Z,Z,Z,Z,Z,Z,S 6 [26,3209],Z,Z,Z,S 8 [17,209,817],Z,Z,Z,S 4 [577,2369],Z,Z,S 8 [65,217,385],Z,Z,S 4 [89,14425],S 4 [393,3337],Z,Z,Z,S 2 [26249],Z,S 6 [42,1881],Z,Z,Z,Z],
  [Z,S 4 [121,11081],Z,Z,Z,Z,Z,Z,S 8 [25,241,625],Z,S 4 [225,6169],Z,Z,Z,Z,S 4 [265,5217],Z,Z,Z,S 2 [26257],S 4 [9,20577],Z,Z,Z,Z,S 4 [2,25,1305],Z,Z,Z,Z,Z,S 4 [9,20585]],
  [Z,S 4 [545,2617],Z,S 12 [49,58,89],Z,Z,Z,Z,Z,Z,Z,S 8 [17,105,1377],Z,Z,Z,S 4 [177,7961],Z,Z,Z,S 4 [353,3769],Z,Z,Z,Z,S 8 [17,249,689],Z,Z,Z,Z,Z,Z,Z],
  [S 16 [9,41,49,281],Z,S 4 [57,16601],Z,Z,Z,Z,S 2 [26265],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [26273],Z,Z,Z,Z,Z,Z,Z,S 4 [337,3849],S 8 [25,49,2089],S 2 [26281],Z],
  [Z,S 8 [9,57,2817],Z,Z,S 4 [569,2433],Z,Z,Z,Z,Z,S 4 [617,2057],S 4 [633,1889],S 8 [9,17,5905],Z,S 8 [25,41,2569],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,19017]],
  [S 8 [57,81,881],Z,Z,S 2 [26289],Z,S 8 [41,65,1297],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,225,729],S 4 [177,8001],S 4 [361,3665],Z,Z,Z,S 4 [657,1729],Z,Z,Z,Z,Z,S 8 [57,241,521]],
  [Z,S 8 [25,105,1209],Z,Z,S 4 [561,2593],Z,S 4 [553,2601],Z,S 2 [26297],Z,Z,Z,S 2 [2,14145],Z,Z,Z,Z,Z,S 4 [25,19025],Z,Z,Z,S 4 [265,5265],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 6 [18,5225],Z,Z,S 8 [41,121,793],Z,S 8 [145,209,233],S 4 [257,5321],Z,Z,Z,S 4 [49,16961],Z,Z,Z,Z,Z,S 2 [26305],S 4 [745,1401],S 2 [26313],Z,Z,Z,S 4 [2,57,801],Z,S 4 [89,14889]],
  [Z,S 8 [17,41,3185],Z,Z,Z,S 8 [9,25,4753],S 4 [593,2297],Z,Z,Z,Z,Z,Z,Z,S 8 [17,49,2649],Z,Z,Z,Z,Z,Z,Z,S 4 [25,19041],S 4 [217,6465],Z,Z,Z,S 8 [9,17,5953],S 4 [57,16657],S 2 [26321],S 4 [385,3409],Z],
  [Z,Z,Z,Z,S 4 [393,3369],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [601,2233],Z,Z,S 4 [697,1665],Z,Z,Z,S 4 [105,12529],Z,Z,Z,S 8 [57,145,641],Z,Z,Z,S 2 [26329]],
  [Z,Z,Z,Z,S 4 [353,3825],Z,Z,S 6 [10,6961],Z,S 8 [25,369,529],Z,Z,Z,Z,Z,Z,S 4 [721,1545],Z,S 4 [9,20649],Z,Z,S 2 [26337],S 4 [241,5769],Z,Z,Z,S 8 [25,57,1913],S 4 [753,1393],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [49,305,337],Z,Z,Z,Z,Z,Z,S 4 [1049,1161],Z,Z,Z,S 4 [121,11417],Z,S 4 [105,12577],Z,Z,Z,Z,S 4 [81,15241],Z,Z,Z,Z,Z,S 4 [265,5297],S 8 [9,177,1129],S 2 [26345]],
  [Z,Z,Z,S 8 [17,65,2201],Z,Z,Z,S 4 [1089,1121],Z,Z,S 4 [145,10041],Z,Z,Z,Z,Z,S 6 [2,18,257],Z,S 4 [249,5513],Z,S 4 [9,20673],Z,Z,Z,Z,Z,S 4 [217,6529],Z,S 2 [26353],Z,Z,Z]
]
private lemma sGridOK_10 : checkSGrid primeBlocks 10240 sGrid_10 = true := by decide +kernel
private def sGrid_11 : List (List SEntry) := [
  [Z,Z,S 8 [41,81,1217],Z,Z,Z,Z,S 4 [577,2425],Z,Z,S 8 [9,17,6017],S 2 [26361],Z,S 4 [105,12609],Z,Z,S 4 [361,3729],Z,Z,Z,Z,Z,S 4 [545,2713],S 8 [17,57,2441],Z,Z,Z,Z,Z,Z,Z,Z],
  [S 12 [10,25,705],Z,Z,Z,S 4 [17,20097],Z,S 4 [281,4961],Z,Z,Z,S 2 [26369],Z,Z,Z,S 4 [209,7433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,145,649],S 4 [521,3329],Z,Z,Z,S 4 [17,20129],Z],
  [Z,Z,S 4 [25,19097],Z,Z,Z,Z,Z,Z,Z,S 4 [89,15009],Z,Z,S 4 [241,5809],Z,Z,Z,S 2 [26377],S 4 [2,65,737],Z,Z,Z,S 8 [49,121,713],Z,S 8 [17,81,1857],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [585,2401],Z,Z,Z,S 2 [26385],Z,Z,Z,Z,Z,Z,Z,S 4 [9,20705],Z,Z,Z,Z,S 4 [217,6713],Z,Z],
  [Z,Z,Z,S 8 [2,9,81,105],Z,S 4 [625,2113],Z,Z,S 4 [145,10241],Z,Z,S 4 [385,3465],Z,Z,S 4 [9,20721],S 4 [249,5689],Z,Z,Z,Z,Z,S 4 [353,3881],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [26393],Z],
  [Z,Z,Z,Z,Z,S 4 [553,2673],Z,S 2 [26401],Z,S 4 [561,2633],Z,S 2 [26409],Z,Z,Z,Z,Z,Z,S 4 [57,16713],Z,S 2 [2,14857],Z,S 2 [26417],Z,Z,Z,S 8 [9,41,3753],Z,Z,Z,S 4 [105,12841],Z],
  [Z,Z,Z,Z,S 2 [26425],Z,Z,Z,S 2 [26433],Z,S 8 [25,49,2185],Z,Z,S 4 [17,20137],Z,Z,Z,S 8 [41,57,1593],Z,S 2 [26441],Z,Z,Z,Z,Z,S 6 [81,282],Z,Z,S 6 [122,529],Z,Z,Z],
  [Z,S 4 [617,2153],Z,Z,Z,Z,S 8 [9,65,2577],S 8 [17,49,2737],Z,Z,Z,Z,Z,Z,S 2 [26449],Z,S 4 [57,16729],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,12865],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [849,1241],S 8 [49,81,1073],Z,S 4 [89,15073],Z,Z,Z,Z,S 8 [65,233,361],Z,Z,S 8 [17,25,4265],Z,S 4 [209,7521],Z,S 6 [10,7217],Z,Z,Z,S 4 [2,41,1153],Z,Z,Z,S 2 [26457],Z,Z,Z,Z,S 8 [25,121,1137]],
  [Z,Z,Z,S 2 [26465],Z,Z,Z,Z,Z,Z,S 4 [785,1345],Z,Z,Z,S 4 [57,16753],Z,S 8 [25,65,1737],Z,Z,Z,S 4 [105,12889],S 8 [17,89,1753],S 4 [257,5481],S 4 [225,6441],Z,Z,Z,S 4 [689,1721],Z,Z,S 8 [9,49,3145],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [857,1233],Z,Z,Z,Z,Z,Z,S 4 [25,19201],S 4 [305,4697],Z,Z,Z,Z,Z,S 2 [26473],Z,S 8 [41,49,1689],Z,S 4 [601,2289],Z,Z],
  [Z,Z,S 4 [121,11777],Z,Z,Z,Z,S 4 [889,1225],Z,Z,Z,Z,S 4 [57,16897],Z,Z,Z,Z,Z,S 8 [41,177,657],Z,Z,S 8 [9,145,1329],Z,S 2 [26481],S 4 [2,49,873],S 2 [26489],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 8 [17,217,769],Z,S 8 [25,81,1585],Z,Z,Z,Z,Z,S 12 [10,57,545],S 4 [281,5201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,4121],Z,S 2 [26497],Z,Z,Z,Z,Z,Z],
  [S 8 [41,233,577],Z,Z,Z,Z,S 4 [121,11809],Z,Z,Z,S 2 [2,14929],Z,Z,Z,Z,Z,S 2 [26505],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [26625]],
  [S 4 [225,6505],Z,S 8 [9,89,2145],Z,S 12 [17,66,145],Z,Z,Z,Z,S 12 [26,57,249],S 2 [26633],Z,Z,Z,Z,Z,Z,Z,S 4 [265,5425],Z,Z,Z,Z,Z,S 4 [9,20793],S 4 [257,5633],Z,S 2 [81,290],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [41,105,1025],Z,Z,Z,Z,Z,Z,S 4 [49,17145],Z,S 4 [9,20817],Z,S 2 [26641],Z,S 4 [209,7721],Z,Z,Z,Z,Z,S 4 [17,20201],Z,S 4 [729,1577],Z,S 8 [25,41,2689],Z,S 4 [569,2665],Z],
  [Z,Z,Z,Z,Z,Z,S 8 [81,217,361],Z,Z,S 4 [49,17153],Z,Z,Z,Z,Z,S 8 [9,529,585],Z,S 4 [377,3721],Z,Z,Z,Z,S 2 [26649],Z,Z,Z,Z,Z,Z,S 4 [665,1793],S 4 [25,19257],Z],
  [Z,Z,Z,Z,S 4 [553,2745],Z,Z,Z,S 4 [513,3601],Z,Z,S 4 [121,11937],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [26657],Z,Z,Z,Z,Z,Z,S 4 [9,20841],Z,Z,Z,S 4 [281,5257]],
  [Z,Z,Z,Z,Z,Z,S 8 [9,17,6361],Z,Z,Z,Z,Z,Z,Z,S 2 [26665],Z,Z,Z,Z,Z,Z,Z,S 2 [26673],Z,Z,S 2 [26681],Z,S 4 [105,13121],S 8 [9,81,2281],Z,S 2 [26689],Z],
  [Z,Z,S 8 [25,145,1033],S 4 [209,7793],S 6 [58,1265],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,19281],Z,Z,Z,S 4 [353,3977],Z,Z,Z,Z,S 4 [257,5713],Z,Z,Z],
  [S 4 [337,4201],Z,Z,S 4 [57,16977],Z,Z,Z,Z,Z,Z,S 4 [649,1833],Z,Z,S 4 [721,1617],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [42,2137],S 4 [2,9,2073],S 2 [26697]],
  [Z,Z,S 8 [57,65,1177],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [121,145,393],Z,Z,Z,Z,S 4 [1065,1201],Z,Z,Z,Z,Z,S 4 [753,1561],Z,Z,Z],
  [Z,Z,Z,Z,Z,S 2 [26705],Z,S 4 [65,16217],Z,Z,S 8 [9,233,801],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,209,593],S 8 [9,17,6401],Z,Z,S 4 [617,2217],Z,Z,Z,Z,Z,Z,S 4 [881,1249]],
  [Z,S 4 [305,4801],S 8 [17,41,3345],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,16241],Z,Z,Z,Z,Z,Z,Z,S 4 [121,12073],Z,S 6 [10,7393],Z,Z,Z,S 4 [673,1801],Z,Z,Z,Z,Z],
  [S 4 [2,145,545],Z,S 4 [537,2905],Z,S 4 [1105,1145],Z,Z,Z,Z,Z,Z,Z,S 16 [9,25,105,217],Z,Z,Z,S 4 [41,18145],S 4 [65,16257],Z,Z,Z,Z,Z,Z,S 4 [377,3793],S 4 [681,1769],Z,Z,Z,Z,Z,Z],
  [S 4 [265,5649],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [50,1385],Z,Z,Z,Z,Z,Z,Z,S 4 [81,15625],Z,Z,Z,S 4 [121,12105],Z,S 4 [577,2657],Z,Z,Z,S 12 [18,57,513],Z,Z],
  [S 4 [241,6193],S 4 [737,1601],S 4 [529,3305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [145,10633],Z,S 2 [26713],Z,Z,Z,Z,Z,Z,Z,S 4 [9,21017],Z,Z,Z,Z,Z,S 4 [233,6281]],
  [Z,Z,Z,Z,S 8 [9,17,6457],Z,Z,Z,S 4 [353,4145],Z,Z,S 4 [177,8761],Z,Z,Z,S 6 [10,7449],Z,Z,Z,Z,S 2 [26721],Z,Z,Z,Z,Z,S 8 [9,121,1625],Z,Z,Z,Z,Z],
  [Z,S 4 [825,1337],S 8 [49,105,777],S 8 [25,41,2753],Z,Z,S 2 [26729],Z,Z,Z,Z,S 8 [17,521,569],Z,Z,Z,Z,Z,Z,S 2 [26737],Z,Z,S 2 [26745],Z,Z,S 8 [17,89,1825],Z,Z,Z,Z,S 2 [26753],S 4 [145,10793],Z],
  [S 4 [249,5945],Z,Z,S 4 [553,2785],S 2 [26761],Z,Z,Z,Z,Z,Z,Z,S 4 [865,1289],Z,Z,Z,Z,S 8 [9,41,3913],S 8 [17,385,585],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,49,3249],Z,S 4 [689,1761],Z],
  [S 4 [393,3737],Z,S 4 [257,5793],Z,Z,Z,S 4 [833,1321],Z,Z,Z,S 4 [65,16425],Z,S 4 [17,20289],Z,Z,Z,S 4 [177,8817],Z,Z,Z,Z,Z,Z,S 4 [241,6257],Z,Z,Z,Z,Z,S 4 [9,21057],Z,S 8 [41,81,1273]],
  [Z,S 4 [641,2121],Z,S 2 [26769],Z,Z,S 6 [18,5681],Z,S 6 [10,7505],Z,Z,Z,Z,S 4 [145,10825],Z,Z,Z,Z,Z,Z,S 4 [233,6345],Z,S 12 [41,49,90],Z,Z,Z,Z,Z,Z,S 2 [26777],Z,Z]
]
private lemma sGridOK_11 : checkSGrid primeBlocks 11264 sGrid_11 = true := by decide +kernel
private def sGrid_12 : List (List SEntry) := [
  [S 8 [17,121,1361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [26,3593],Z,S 8 [17,41,3377],Z,Z,Z,Z,S 4 [217,7041],Z,Z,Z,S 4 [57,17097],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [41,18185],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,13433],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [145,10865],Z,S 4 [25,19465],Z],
  [Z,Z,Z,S 4 [121,12369],S 2 [26785],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [74,809],S 8 [41,337,513],S 2 [26793],S 8 [57,89,905],Z,Z,Z,S 4 [281,5385],S 4 [353,4233],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,6889],Z,S 4 [305,4897],Z,S 4 [25,19473],Z,Z,Z,S 8 [17,529,545],Z,Z,Z,Z,Z,Z,Z,S 4 [841,1313],Z,Z],
  [Z,Z,S 16 [9,17,25,665],S 8 [65,89,785],Z,Z,Z,Z,Z,S 4 [233,6377],Z,S 8 [81,145,593],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [217,7185],Z,Z,S 8 [9,209,1121],Z,S 4 [177,8921],S 4 [1129,1161],Z,Z,Z,Z],
  [Z,S 4 [697,1785],Z,Z,Z,Z,S 4 [521,3673],S 2 [26801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,19481],Z,S 2 [26809],S 4 [769,1537],S 4 [2,9,2169],Z,Z,S 4 [849,1305],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,12433],Z,Z,Z,Z,Z,S 8 [9,393,617],S 4 [17,57,114],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,145,249],S 4 [649,1897],Z,S 4 [17,20505],Z,S 2 [26817]],
  [Z,S 8 [81,89,729],Z,Z,S 4 [105,13537],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,16489],Z,Z,Z,S 4 [225,6929],S 8 [17,361,601],Z,S 4 [25,19489],Z,Z,Z,Z,Z,Z],
  [S 2 [26825],Z,Z,Z,Z,S 4 [241,6369],Z,Z,S 4 [257,5913],S 4 [209,8201],S 8 [25,41,2809],Z,S 8 [81,121,633],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,5817],S 4 [857,1297],Z,S 8 [49,217,569],Z,Z,S 4 [2,25,1417],Z,Z,Z,S 4 [105,13577]],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [9,21137],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,21153],Z,Z,Z,Z,Z,S 12 [18,41,561],Z,Z,S 4 [337,4377],Z,S 8 [9,25,5313],Z,S 4 [89,15425]],
  [Z,Z,S 4 [745,1641],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,57,889],Z,Z,S 8 [41,121,873],Z,Z,S 8 [17,49,2881],Z,Z,S 4 [585,2697],Z,Z,S 4 [817,1377],S 4 [1073,1217],Z,Z,Z,Z,Z,S 8 [17,25,4609]],
  [S 2 [26833],Z,S 4 [81,15889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [89,15457],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [249,6241],S 4 [145,10969],Z,S 4 [209,8249],Z,Z,Z,Z,S 8 [9,225,897]],
  [S 2 [26841],Z,Z,Z,Z,Z,S 8 [17,65,2345],Z,Z,Z,S 8 [9,57,3193],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,18281],S 8 [9,105,1809],Z,Z,Z,Z,Z,S 4 [217,7281],S 4 [241,6417],S 4 [89,15481],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [529,3417],S 8 [49,57,1369],Z,S 16 [9,41,65,257],Z,Z,Z,S 4 [369,4105],Z,Z,Z,S 4 [233,6497],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [753,1633],S 4 [281,5489],Z],
  [Z,S 8 [9,521,609],Z,Z,Z,Z,Z,S 8 [17,145,1281],S 4 [57,17209],Z,Z,Z,S 12 [10,89,385],Z,Z,Z,Z,Z,S 2 [26849],Z,S 4 [17,20537],Z,Z,Z,Z,Z,Z,Z,S 2 [34,3113],Z,S 4 [393,3857],Z],
  [S 4 [1137,1185],S 6 [18,5849],Z,S 8 [49,81,1153],Z,Z,Z,Z,S 2 [26857],Z,S 4 [545,2921],Z,Z,Z,Z,Z,Z,Z,S 4 [361,4185],Z,Z,Z,Z,Z,S 8 [9,25,5345],Z,Z,Z,Z,S 4 [305,5161],Z,Z],
  [S 4 [49,17505],Z,Z,Z,Z,Z,Z,Z,S 8 [17,225,793],Z,Z,Z,Z,Z,S 8 [9,81,2385],Z,S 2 [2,15369],Z,Z,Z,Z,Z,S 4 [145,11065],Z,Z,Z,S 8 [25,65,1865],Z,Z,Z,Z,Z],
  [Z,S 2 [26865],Z,S 2 [26873],S 8 [9,337,657],Z,Z,Z,Z,S 2 [26881],S 4 [89,15521],Z,Z,Z,S 4 [177,9081],S 8 [9,17,6857],Z,Z,Z,Z,Z,Z,Z,S 4 [801,1401],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 2 [4,689],S 4 [593,2625],Z,Z,S 6 [10,7865],S 4 [105,13881],Z,Z,Z,Z,Z,Z,S 6 [26,3713],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,17521],Z,S 4 [89,15537],Z,Z,S 4 [209,8337],Z,Z,Z],
  [Z,Z,Z,S 16 [17,41,57,265],Z,S 4 [145,11121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,281,761],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,18433],Z,S 8 [9,513,625],Z,Z,Z],
  [Z,S 4 [105,13937],Z,Z,Z,Z,S 2 [26889],Z,S 4 [89,15561],Z,S 6 [18,5889],Z,Z,S 2 [26897],Z,Z,Z,Z,Z,S 4 [177,9281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,12817],Z],
  [Z,S 8 [57,217,553],Z,Z,Z,S 4 [569,2849],Z,Z,S 8 [9,41,4225],Z,Z,Z,Z,Z,S 8 [49,65,1241],Z,Z,Z,Z,Z,S 4 [145,11289],Z,Z,S 4 [89,15577],Z,Z,S 4 [81,15945],Z,S 4 [105,13969],Z,S 12 [10,17,881],Z],
  [Z,Z,Z,Z,S 8 [25,305,601],Z,Z,Z,Z,Z,S 4 [241,6665],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [777,1545],Z,S 4 [385,3921],Z,Z,S 4 [521,3801],S 4 [233,6753],S 4 [1081,1225],S 8 [9,57,3233]],
  [Z,Z,Z,Z,Z,S 8 [17,81,2193],Z,S 4 [665,1921],Z,Z,S 4 [9,21233],Z,Z,S 8 [41,361,393],Z,Z,Z,S 4 [257,6185],Z,S 2 [26905],S 2 [26913],Z,Z,Z,S 8 [65,177,585],Z,Z,Z,Z,Z,Z,S 4 [17,20617]],
  [Z,S 2 [26921],Z,Z,Z,S 4 [2,49,1065],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [81,298],Z,Z,Z,Z,Z,S 4 [9,21249],S 4 [633,2273],Z,S 8 [17,25,4729],Z,S 4 [41,18473],Z,S 8 [57,67],Z,Z],
  [S 2 [26929],Z,Z,Z,S 8 [121,217,281],S 4 [537,3177],Z,Z,Z,Z,Z,Z,S 8 [9,353,649],Z,Z,Z,Z,S 2 [26937],Z,Z,S 4 [377,4113],Z,Z,S 6 [10,7969],Z,Z,Z,S 8 [25,81,1713],Z,Z,S 4 [209,8465],Z],
  [Z,S 2 [26945],Z,Z,Z,S 2 [34,3153],Z,Z,Z,S 4 [41,18497],Z,Z,Z,Z,S 4 [249,6393],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [545,3105]],
  [Z,S 4 [241,6721],Z,Z,Z,Z,Z,S 8 [2,17,65,121],Z,Z,Z,Z,Z,S 4 [105,14065],Z,Z,S 2 [26953],Z,S 4 [233,6785],Z,Z,Z,Z,Z,Z,S 8 [9,49,3401],Z,Z,Z,S 4 [865,1345],Z,S 4 [25,19617]],
  [S 4 [1169,1193],Z,Z,Z,S 4 [9,21265],Z,Z,Z,Z,S 2 [26961],Z,Z,Z,Z,S 8 [17,41,3681],Z,Z,Z,S 2 [26969],Z,S 4 [257,6249],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [25,145,1105],Z,S 4 [225,7257],Z,S 8 [9,41,4281],Z,S 4 [217,7473],Z,Z,S 4 [121,12969],S 2 [26977],Z,Z,Z,S 4 [209,8505],S 8 [11,1113],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,81,1329],Z,Z,Z],
  [Z,Z,Z,Z,S 4 [809,1409],Z,Z,S 2 [26985],S 4 [729,1705],Z,Z,S 4 [1145,1201],S 4 [673,2049],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [705,1841],S 2 [26993],Z,S 12 [9,18,785],Z,Z,Z],
  [S 2 [27001],Z,Z,S 4 [105,14121],Z,Z,S 4 [385,4097],S 8 [9,81,2561],Z,Z,Z,S 4 [249,6449],Z,S 8 [49,121,769],Z,Z,Z,Z,Z,Z,Z,Z,S 16 [17,25,57,337],S 4 [521,3841],Z,S 4 [593,2721],Z,Z,Z,S 4 [9,21289],Z,Z]
]
private lemma sGridOK_12 : checkSGrid primeBlocks 12288 sGrid_12 = true := by decide +kernel
private def sGrid_13 : List (List SEntry) := [
  [Z,Z,Z,Z,S 4 [577,2841],Z,Z,S 8 [25,233,681],Z,Z,Z,Z,Z,Z,S 4 [529,3641],Z,S 4 [17,20689],S 2 [27009],Z,Z,Z,Z,Z,S 2 [27017],S 8 [25,41,2913],Z,Z,Z,Z,Z,S 8 [9,105,1881],Z],
  [S 8 [65,209,553],Z,Z,Z,Z,Z,Z,S 8 [49,177,641],Z,Z,S 8 [17,217,841],Z,S 4 [225,7313],Z,Z,S 8 [41,89,1265],Z,Z,Z,Z,S 8 [9,57,3289],Z,Z,Z,Z,Z,Z,S 4 [377,4177],Z,Z,Z,S 8 [9,145,1553]],
  [Z,Z,S 4 [561,2929],Z,S 8 [17,49,3121],S 4 [65,16665],S 4 [41,18545],Z,S 2 [27137],Z,S 4 [9,21305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,6209],Z,Z,Z,S 4 [2,25,1593],S 4 [41,18561],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 2 [27145],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,13105],S 4 [41,18577],Z,Z,Z,Z,S 4 [625,2353],Z,Z,Z,S 4 [657,2105],S 8 [25,49,2409],Z],
  [Z,Z,Z,Z,S 2 [27153],S 6 [18,6177],Z,Z,Z,Z,Z,Z,S 8 [9,177,1249],S 4 [2,89,713],Z,S 12 [26,65,241],Z,S 8 [57,209,601],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,6881],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [513,3937],Z,Z,Z,Z,S 2 [27161],Z,S 8 [9,217,1089],Z,Z,Z,Z,S 4 [369,4305],Z,Z,Z,S 4 [121,13137],Z,S 8 [9,49,3457],S 8 [17,41,3745],Z,Z,S 4 [89,15705],S 4 [617,2377],Z,Z],
  [S 2 [27169],Z,Z,Z,S 4 [689,1889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,105,817],S 6 [42,2313],Z,Z,Z,Z,Z,S 2 [27177],Z,Z,S 8 [9,65,2857],Z,Z,S 2 [27185],Z,Z,S 4 [337,4665]],
  [Z,Z,Z,S 4 [361,4361],S 8 [9,25,5665],Z,Z,Z,Z,Z,Z,S 4 [89,15713],Z,Z,Z,Z,Z,S 4 [177,9537],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,65,1585],S 4 [265,6273]],
  [Z,Z,S 4 [209,8753],Z,Z,S 4 [9,21329],Z,Z,Z,Z,S 4 [105,14369],Z,S 2 [27193],Z,S 4 [353,4457],Z,S 4 [9,21345],Z,Z,Z,S 8 [17,81,2249],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27201],Z,Z],
  [Z,Z,S 4 [633,2329],Z,Z,S 4 [249,6705],S 8 [9,241,873],Z,Z,Z,Z,Z,S 16 [41,49,57,145],Z,Z,Z,S 4 [217,7713],S 8 [9,233,889],Z,Z,Z,Z,Z,Z,S 2 [27209],Z,Z,Z,Z,S 4 [281,5865],S 4 [225,7409],Z],
  [Z,Z,S 4 [377,4249],Z,Z,S 4 [105,14409],Z,Z,Z,S 8 [49,89,1121],Z,Z,S 4 [665,2089],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,9585],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [17,20761],Z,Z,Z,Z,S 4 [793,1577],Z,Z,S 8 [57,81,1161],Z,Z,Z,Z,Z,S 4 [897,1353],Z,Z,S 8 [9,209,1209],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,257,649],Z,Z],
  [Z,Z,Z,Z,S 4 [761,1689],Z,Z,S 4 [1057,1289],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,20769],Z,Z,Z,Z,Z,Z,S 4 [577,2889],Z,S 16 [9,25,41,553]],
  [Z,Z,Z,Z,S 4 [801,1569],Z,Z,Z,Z,Z,S 4 [9,21377],Z,Z,Z,Z,S 4 [697,1913],S 12 [17,26,593],Z,Z,S 4 [2,217,369],Z,S 4 [9,21385],Z,Z,Z,Z,Z,S 8 [105,177,513],Z,S 12 [17,50,241],Z,S 4 [569,2953]],
  [S 8 [9,81,2609],Z,S 6 [121,250],Z,Z,Z,S 4 [233,6969],S 8 [57,225,561],Z,Z,S 8 [17,145,1337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,17737],Z,Z,Z,Z,Z],
  [Z,Z,S 2 [27217],Z,S 8 [2,17,41,209],S 2 [27225],S 6 [58,1385],S 4 [537,3281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,49,3633],Z,Z,Z,S 4 [41,18649],Z,Z,Z,S 4 [353,4633]],
  [Z,S 4 [65,16777],Z,S 4 [1025,1321],Z,S 16 [25,57,89,121],Z,Z,Z,Z,Z,Z,Z,S 6 [10,8377],Z,Z,Z,Z,S 4 [41,18657],Z,Z,Z,S 8 [25,81,1753],S 2 [34,3257],S 8 [9,17,7273],Z,S 4 [393,4209],Z,Z,Z,Z,Z],
  [S 6 [178,257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [777,1617],S 4 [521,3953],Z,Z,Z,Z,Z,Z,Z,S 4 [673,2129],S 4 [217,7833],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [57,17529],Z,Z,Z,Z,Z,S 8 [25,377,545],S 4 [641,2305],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27233],Z,Z,Z,Z,Z,Z,S 8 [9,25,5785],Z,Z,Z,S 4 [601,2705],S 4 [249,6801]],
  [Z,Z,Z,Z,Z,Z,S 4 [17,20825],Z,S 4 [145,11921],Z,Z,S 8 [25,49,2585],S 8 [81,105,705],Z,Z,Z,Z,Z,Z,Z,S 4 [529,3777],Z,Z,Z,Z,Z,S 2 [27241],Z,S 4 [25,19825],Z,Z,Z],
  [S 6 [18,6353],S 4 [57,17553],Z,S 2 [27249],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,4969],S 2 [27257],S 2 [27265],Z,Z,Z,Z,Z,Z,S 2 [27273],S 6 [82,825],Z,Z,Z,Z,Z,S 4 [881,1361],Z,Z],
  [Z,Z,S 2 [27281],Z,Z,Z,Z,S 16 [9,17,105,305],Z,Z,Z,Z,S 4 [1033,1313],Z,Z,Z,S 4 [1153,1217],S 4 [337,4777],Z,Z,Z,Z,Z,S 4 [145,11977],Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [25,19849],S 8 [17,89,2161],Z,S 4 [257,6537],Z,Z,S 4 [209,8945],Z,Z,Z,Z,Z,Z,Z,S 8 [17,121,1601],Z,Z,S 6 [26,3929],Z,Z,Z,Z,Z,Z,Z,S 4 [2,225,361],Z,Z,S 2 [27289],Z,S 8 [9,57,3385],S 8 [49,65,1305]],
  [Z,S 6 [42,2369],S 4 [25,74,105],Z,Z,Z,Z,Z,Z,Z,S 4 [177,9881],S 4 [241,7001],Z,S 4 [81,16385],Z,Z,S 8 [89,233,353],Z,Z,Z,S 8 [9,265,833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [25,65,2113],Z,S 4 [145,12025],Z,Z,Z,S 4 [2,9,2337],Z,Z,S 4 [385,4297],Z,S 8 [17,41,3865],Z,Z,Z,Z,Z,S 8 [9,25,5833],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [553,3161],Z],
  [Z,Z,S 4 [769,1657],Z,S 4 [721,1793],Z,Z,S 4 [1041,1297],Z,S 12 [18,65,393],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,209,809],Z,Z,Z,S 4 [2,57,1081],S 4 [217,7945],Z,Z,Z],
  [Z,Z,Z,S 8 [17,81,2297],Z,Z,Z,Z,S 8 [25,521,537],Z,S 4 [713,1849],Z,S 8 [9,561,569],Z,S 8 [65,89,865],S 4 [177,9921],Z,Z,Z,Z,S 8 [41,121,1065],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [9,225,1097],Z,Z,Z,Z,S 4 [593,2825],Z,Z,Z,S 4 [41,18769],Z,Z,S 6 [81,306],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,8529],S 4 [57,17625],Z,Z,Z,Z,Z,Z],
  [S 2 [34,3297],Z,S 8 [41,241,609],Z,Z,S 4 [233,7225],Z,Z,Z,Z,Z,Z,S 4 [25,19985],Z,S 4 [9,21553],Z,Z,Z,S 2 [27297],Z,Z,S 2 [27305],Z,Z,Z,S 16 [9,41,81,249],S 4 [337,4833],Z,Z,Z,S 4 [17,21009],Z],
  [Z,S 2 [27313],Z,Z,Z,Z,Z,S 4 [529,3833],S 4 [209,9033],Z,S 4 [49,17945],Z,Z,Z,Z,Z,Z,S 4 [665,2185],Z,Z,S 4 [177,9985],S 4 [369,4417],Z,S 4 [57,17641],Z,Z,Z,Z,Z,S 4 [65,16985],Z,Z],
  [Z,Z,Z,Z,Z,S 8 [9,17,7425],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,105,649],Z,Z,Z,Z,Z,Z,Z,S 4 [57,17649],S 4 [841,1537],Z,Z,S 4 [121,13609],Z,Z,Z,Z,Z],
  [Z,S 8 [25,353,585],Z,Z,Z,S 4 [513,4241],Z,Z,Z,Z,Z,S 4 [225,7769],Z,Z,Z,Z,Z,Z,Z,S 4 [145,12137],Z,S 8 [41,57,1833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_13 : checkSGrid primeBlocks 13312 sGrid_13 = true := by decide +kernel
private def sGrid_14 : List (List SEntry) := [
  [S 2 [27321],Z,S 2 [27329],Z,Z,Z,Z,S 8 [9,65,3097],Z,S 8 [105,257,281],S 4 [89,15993],Z,S 4 [41,18809],Z,S 4 [737,1769],Z,Z,Z,S 4 [9,21561],Z,Z,Z,Z,Z,Z,S 8 [177,209,241],S 8 [81,233,385],Z,Z,S 8 [9,121,1801],Z,Z],
  [S 4 [17,21025],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,21033],S 4 [849,1417],Z,Z,Z,Z,Z,Z,S 4 [305,5657],S 8 [25,249,697],Z,S 4 [393,4329],S 4 [89,16017],Z,Z,S 2 [27337],S 2 [27345],Z,Z],
  [Z,Z,S 8 [145,217,265],Z,S 4 [105,15049],Z,S 4 [817,1609],S 8 [17,25,5209],Z,Z,S 4 [905,1369],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,7465],S 4 [1169,1225],Z,Z,S 8 [25,49,2617],S 4 [1113,1241],Z,Z,Z,Z,Z,Z],
  [S 4 [121,13657],S 4 [2,17,2145],Z,S 4 [521,4193],Z,Z,Z,Z,Z,Z,S 6 [10,8721],Z,Z,S 4 [641,2361],Z,Z,Z,Z,Z,S 4 [625,2593],S 4 [225,7825],S 8 [9,49,3761],Z,Z,Z,Z,S 4 [25,20033],S 6 [18,6513],Z,Z,S 4 [177,10057],S 8 [41,105,1193]],
  [S 4 [9,21585],Z,Z,S 4 [337,4881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27353],Z,S 4 [145,12305],S 4 [2,49,1145],Z,Z,S 4 [17,21065],Z,Z,Z,Z,Z,S 8 [65,81,1049],Z,Z,S 4 [673,2209],Z],
  [Z,Z,Z,S 4 [121,13697],Z,Z,Z,Z,Z,S 4 [537,3361],Z,S 4 [617,2601],S 8 [9,257,857],Z,Z,S 16 [17,49,57,233],Z,Z,Z,Z,Z,Z,S 4 [369,4465],S 4 [9,21609],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [217,8193],Z,S 2 [27361],Z,S 4 [17,21081],Z,Z,Z,S 4 [9,21625],Z,S 8 [25,361,577],Z,Z,S 4 [353,4809],Z,Z,Z,Z,Z,Z,Z,S 4 [529,3889],Z,Z,Z,Z,Z],
  [S 8 [25,145,1201],Z,Z,S 16 [11,17,177],Z,Z,Z,Z,Z,S 4 [34,49,265],Z,S 2 [27369],Z,Z,Z,Z,Z,S 8 [25,81,1825],S 6 [42,2425],Z,Z,S 8 [89,105,681],Z,Z,S 2 [27377],Z,Z,Z,Z,S 8 [17,225,873],Z,S 4 [705,2073]],
  [Z,Z,Z,Z,Z,Z,S 6 [50,1673],Z,Z,Z,Z,Z,S 4 [57,17689],Z,Z,Z,Z,S 4 [801,1641],Z,S 6 [26,4161],Z,Z,S 4 [889,1401],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 16 [19,25,89],S 4 [2,9,2401],Z,Z,Z,S 4 [121,13905],Z,Z,Z,Z,Z,S 8 [65,145,657],S 8 [9,105,2137],S 4 [17,21105],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,21641],Z,S 2 [27385],Z,Z],
  [Z,Z,Z,Z,S 4 [233,7353],Z,S 4 [9,25,170],S 8 [81,241,393],Z,Z,S 4 [57,17705],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,17089],Z,Z,Z,Z,Z,Z,Z,S 6 [10,8841],Z,S 4 [377,4433],Z],
  [Z,S 4 [897,1393],Z,Z,Z,S 8 [17,41,3961],Z,Z,Z,S 4 [57,17721],Z,Z,S 8 [121,209,337],S 4 [609,2681],Z,S 4 [281,6321],S 4 [249,7025],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27393],Z,S 4 [9,21657],S 6 [146,521],Z],
  [Z,Z,S 4 [89,16089],Z,S 4 [585,3089],Z,S 4 [225,7913],Z,Z,S 2 [27401],S 4 [25,20081],Z,Z,Z,Z,Z,S 4 [265,6769],Z,Z,S 8 [9,41,4689],Z,Z,S 4 [729,1817],Z,Z,Z,Z,Z,Z,Z,S 8 [9,65,3137],Z],
  [Z,Z,Z,Z,Z,Z,S 8 [17,105,1785],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [121,13985],Z,Z,Z,S 4 [17,21113],S 8 [9,49,3817],Z,Z,S 4 [369,4641],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 8 [65,305,353],Z,Z,Z,Z,Z,Z,S 8 [9,361,689],S 4 [217,8297],Z,Z,Z,Z,S 4 [1057,1345],Z,Z,Z,Z,S 6 [10,8889],Z,Z,Z,S 4 [233,7401],S 4 [17,21129],Z,Z,S 4 [209,9417],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,21673],S 2 [27409],Z,Z,Z,Z,Z,S 6 [121,258],Z,Z,Z,Z,Z,S 4 [601,2817],Z,S 4 [1121,1265],Z,Z,Z,Z,Z],
  [S 2 [27417],S 16 [9,17,25,721],Z,S 4 [1073,1329],Z,Z,Z,S 4 [713,1905],Z,Z,S 4 [537,3449],S 4 [49,18065],Z,S 8 [65,249,529],Z,S 8 [89,225,513],Z,Z,S 8 [25,177,1025],Z,Z,S 4 [1129,1257],Z,Z,Z,Z,Z,Z,S 8 [105,145,553],Z,Z,S 4 [649,2281]],
  [S 2 [27425],Z,S 8 [9,281,825],S 8 [25,57,2577],Z,Z,Z,Z,Z,Z,S 2 [27433],Z,Z,S 4 [9,21697],Z,Z,Z,Z,Z,Z,S 12 [26,41,385],Z,Z,S 4 [265,6817],Z,S 4 [1161,1249],Z,Z,S 2 [27441],Z,Z,Z],
  [S 2 [27449],Z,S 8 [17,57,3169],Z,Z,S 8 [25,49,2713],Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,209,217],Z,Z,Z,Z,Z,Z,S 4 [337,5145],S 8 [25,393,561],S 8 [65,105,769],Z,Z,Z,Z,S 4 [17,21161],Z,Z,Z],
  [Z,Z,S 8 [41,49,2121],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [145,12545],Z,Z,Z,Z,S 4 [625,2633],S 2 [27457],Z,Z,S 4 [81,16569],Z,S 6 [18,6793],S 4 [177,10353],Z,Z,Z,Z,S 4 [2,65,881],Z,Z,Z],
  [S 4 [57,17801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27465],S 4 [785,1697],Z,S 16 [9,17,41,641],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,4321],Z,S 4 [9,21729],S 8 [49,89,1209],Z,Z,Z],
  [Z,Z,S 4 [617,2673],Z,Z,Z,Z,Z,S 4 [545,3353],Z,S 8 [17,249,809],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27473],Z,Z,Z,Z,Z,Z,S 8 [9,25,6233],S 4 [697,2177],S 8 [41,57,1897],Z],
  [S 4 [753,1809],Z,Z,Z,Z,S 4 [361,4769],Z,S 6 [10,8961],Z,Z,Z,Z,Z,S 8 [25,105,1409],Z,Z,Z,Z,Z,Z,Z,S 8 [41,281,593],Z,Z,Z,Z,Z,S 2 [27481],S 4 [177,10409],Z,S 8 [2,17,25,265],Z],
  [Z,S 2 [27489],Z,Z,Z,Z,Z,Z,S 4 [9,21737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27497],S 2 [27505],Z,Z,Z,Z,S 4 [57,17937],Z,S 8 [9,121,1873],Z],
  [Z,Z,Z,S 8 [43,233],Z,Z,Z,S 4 [673,2265],Z,S 8 [9,145,1681],Z,S 2 [27513],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27521],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [9,18,865]],
  [Z,S 4 [225,8065],S 4 [25,20169],Z,Z,S 2 [27529],Z,S 4 [585,3129],Z,Z,Z,Z,S 4 [17,21201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,6985],Z,Z,Z,Z,Z,Z,Z],
  [S 6 [2,10,529],S 8 [121,177,385],Z,S 6 [106,633],Z,Z,Z,Z,S 4 [41,19049],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [305,5881],Z,Z,S 4 [217,8449],Z,Z,Z,S 8 [89,145,609],Z,Z,Z,Z,Z,Z,S 4 [41,19057]],
  [Z,Z,S 4 [1137,1289],Z,Z,S 4 [393,4441],Z,Z,Z,Z,Z,S 4 [537,3617],S 8 [9,377,681],Z,Z,Z,S 2 [27649],Z,Z,Z,Z,Z,S 8 [41,81,1553],S 8 [9,25,6289],Z,Z,Z,Z,Z,S 4 [1153,1273],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [265,6913],Z,Z,S 8 [25,281,657],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [705,2169],Z,Z,Z,S 2 [27657],Z,S 8 [9,233,1081],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 8 [9,241,1065],S 8 [41,65,1713],Z,S 4 [177,10521],S 4 [145,12801],Z,Z,S 8 [25,225,761],Z,Z,Z,S 8 [9,17,7881],Z,Z,Z,Z,Z,S 4 [521,4369],Z,S 8 [57,89,1185],Z,Z,S 12 [10,105,369],Z,S 8 [17,25,34,41],Z,S 4 [817,1665],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [121,14217],S 6 [18,6897],Z,Z,S 4 [1097,1353],Z,Z,Z,S 4 [9,21785],Z,Z,Z,Z,Z,Z,Z,S 4 [217,8497],Z,Z,Z,S 8 [49,257,561],Z,S 4 [25,20193],Z,Z],
  [Z,Z,Z,Z,Z,S 8 [9,89,2665],Z,Z,Z,S 4 [41,19105],Z,S 2 [27665],S 2 [27673],Z,S 8 [25,65,2257],Z,Z,Z,Z,S 4 [569,3265],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_14 : checkSGrid primeBlocks 14336 sGrid_14 = true := by decide +kernel
private def sGrid_15 : List (List SEntry) := [
  [S 4 [41,19113],S 4 [577,3209],Z,Z,Z,S 2 [27681],Z,Z,Z,Z,S 4 [121,14353],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,65,1337],Z,Z,Z,Z,S 4 [305,5929],Z,Z,Z,S 4 [9,21793],S 4 [545,3393],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,6953],Z,Z,Z,Z,Z,S 24 [10,25,49,57],S 4 [225,8289],Z,Z,Z,Z,Z,S 4 [513,4425],S 4 [241,7529],S 4 [281,6673],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [41,145,905],Z,Z,Z,Z,Z,Z,Z,S 8 [81,121,689],Z,S 6 [50,1729],Z,Z,Z,Z,Z,S 2 [27689],Z,S 4 [17,21241],Z,Z,S 4 [217,8553],Z,S 4 [41,19121],Z,Z,Z],
  [S 2 [27697],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,21817],Z,Z,Z,Z,Z,Z,S 8 [57,177,649],S 6 [18,6937],S 4 [89,16417],S 8 [41,377,529],Z,Z,S 6 [26,4353],S 4 [857,1585],Z,Z,Z,Z,Z,Z,S 8 [17,257,801],Z],
  [Z,S 4 [249,7361],Z,S 4 [209,9777],Z,Z,Z,Z,Z,Z,S 8 [9,41,4857],Z,Z,Z,Z,S 4 [57,17993],Z,Z,Z,Z,S 4 [145,12905],Z,S 4 [353,5169],Z,S 8 [17,25,5417],S 4 [617,2745],Z,Z,Z,Z,Z,Z],
  [Z,S 8 [41,89,1385],Z,Z,S 2 [27705],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,18001],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,19161],Z,Z,S 4 [361,4873],Z,Z,Z,Z],
  [S 2 [27713],Z,Z,Z,S 4 [713,2081],Z,Z,S 2 [27721],Z,Z,Z,Z,S 16 [9,17,65,537],Z,Z,Z,Z,S 4 [241,7681],Z,Z,Z,S 4 [177,10785],Z,Z,Z,Z,Z,S 4 [1105,1313],Z,Z,S 4 [721,1921],S 4 [305,5985]],
  [S 8 [49,105,1049],Z,Z,S 4 [145,12953],Z,Z,S 8 [17,41,4257],Z,Z,Z,Z,Z,Z,S 8 [9,25,6385],S 4 [281,6729],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [889,1569],Z,S 4 [41,49,98],Z,S 4 [89,16449]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [42,2657],Z,S 8 [65,121,745],Z,Z,S 4 [9,21841],S 12 [18,49,553],S 4 [105,15385],Z,Z,S 4 [249,7417],Z],
  [Z,Z,Z,Z,S 6 [10,34,81],Z,Z,Z,Z,Z,Z,S 4 [41,19185],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [17,21273],S 8 [25,41,3337],S 4 [609,2793],S 4 [697,2241],S 8 [9,225,1177],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,513,633],Z,Z,Z,S 4 [897,1561],Z,Z,Z,Z,S 4 [233,7817],Z,S 8 [41,121,1145],Z,S 8 [2,9,17,385],Z,Z,Z,Z],
  [S 8 [65,217,561],Z,Z,Z,Z,S 4 [209,9865],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27729],Z,Z,Z,Z,Z,Z],
  [S 4 [569,3313],Z,Z,Z,Z,Z,Z,S 16 [9,41,57,353],Z,Z,Z,Z,S 4 [2,89,769],Z,Z,Z,Z,Z,S 8 [9,545,601],Z,Z,Z,Z,S 6 [26,4393],S 2 [27737],Z,Z,Z,Z,S 6 [10,9385],Z,S 4 [177,10857]],
  [Z,Z,Z,Z,Z,Z,S 8 [57,305,529],Z,Z,Z,Z,Z,Z,S 4 [825,1689],Z,Z,Z,Z,Z,S 4 [9,21857],Z,Z,Z,Z,Z,S 4 [25,20273],Z,S 8 [89,249,369],Z,S 2 [2,16193],Z,Z],
  [Z,S 4 [753,1881],Z,Z,Z,Z,Z,Z,S 4 [49,18249],Z,Z,Z,S 8 [41,105,1225],Z,S 4 [225,8425],Z,S 12 [17,82,145],Z,Z,Z,Z,Z,S 4 [209,9913],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,121,2049]],
  [Z,S 4 [657,2345],Z,S 8 [41,217,681],Z,Z,S 2 [27745],Z,Z,S 2 [27753],S 16 [9,17,89,521],Z,S 8 [25,233,737],Z,Z,Z,Z,Z,Z,Z,S 4 [65,17417],Z,Z,Z,Z,S 4 [337,5329],Z,Z,Z,Z,Z,S 4 [241,7801]],
  [Z,Z,Z,Z,S 8 [17,177,1241],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [11,1233],Z,Z,S 8 [65,89,1057],Z,Z,Z,S 4 [809,1721],Z,S 8 [2,25,49,145]],
  [Z,S 8 [9,265,1025],S 8 [57,121,833],Z,Z,S 4 [705,2225],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [593,3145],Z,Z,Z,S 4 [209,9969],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [81,314],S 8 [17,25,5641],Z,Z,Z,Z,Z,S 8 [9,249,1073],Z,Z,S 4 [881,1601],Z,Z,Z,Z],
  [Z,Z,Z,S 16 [9,25,65,513],Z,Z,S 4 [217,8857],Z,S 4 [385,4745],Z,S 4 [625,2761],Z,Z,S 8 [41,305,585],S 8 [9,145,1737],Z,Z,Z,S 2 [27761],Z,Z,Z,Z,Z,S 4 [353,5281],S 8 [9,17,8233],Z,Z,Z,S 4 [105,15497],Z,Z],
  [Z,S 4 [2,233,377],Z,Z,S 8 [9,41,4985],Z,Z,S 2 [27769],Z,Z,Z,Z,Z,S 2 [34,3705],Z,Z,S 4 [617,2785],Z,Z,S 8 [17,49,3585],Z,Z,Z,S 2 [27777],Z,S 4 [553,3441],Z,Z,Z,Z,Z,Z],
  [Z,S 2 [27785],Z,Z,Z,Z,S 4 [89,16513],S 8 [25,81,2065],S 4 [121,14953],Z,Z,Z,Z,S 8 [17,65,2865],Z,Z,S 8 [9,49,4137],S 4 [361,5129],S 4 [2,41,1377],Z,Z,Z,Z,Z,S 12 [26,105,209],Z,Z,Z,S 4 [369,4921],S 8 [57,145,761],Z,Z],
  [Z,S 4 [649,2385],Z,Z,S 2 [27793],Z,Z,Z,S 4 [265,7241],S 8 [25,41,3369],Z,S 2 [27801],Z,Z,Z,Z,S 4 [689,2273],Z,S 8 [65,81,1129],Z,Z,Z,S 4 [641,2641],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [41,225,665],Z,S 4 [337,5369],Z,Z,S 4 [561,3409],Z,Z,Z,S 4 [217,8913],Z,S 8 [25,121,1369],Z,Z,Z,Z,S 4 [865,1625],Z,Z,Z,Z,Z,S 4 [1033,1537],S 8 [41,65,1753],Z,Z,Z,S 8 [17,57,3329],S 4 [25,20321],S 8 [9,81,2905],Z,Z],
  [Z,Z,Z,Z,Z,S 4 [521,4481],Z,S 8 [49,281,545],S 12 [10,17,1161],Z,S 2 [202,257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [18,7233],S 4 [233,7977],Z,Z,Z,S 4 [57,18105],Z,Z,Z,S 8 [9,25,6697],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,16905],Z,Z,Z,Z,S 4 [241,7897],S 8 [105,121,609],S 8 [17,25,5721],Z,S 4 [841,1657],Z,S 8 [89,177,577],S 8 [9,305,817],S 2 [27809],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [49,65,1417],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,18137],S 2 [114,633],Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [25,89,1857],Z,S 4 [729,2057],Z,S 4 [65,17481],Z,Z,S 8 [105,225,353],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [385,4817],S 4 [2,9,2697],Z,S 4 [513,4721],Z,S 2 [27817],Z,Z,Z,S 4 [81,16913],Z],
  [Z,S 12 [10,41,713],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,21505],Z,S 4 [9,22017],S 2 [27825],S 4 [537,3809],Z,Z,S 4 [89,16553],Z,Z,Z,Z,Z,Z,S 12 [41,50,177],Z,S 4 [209,10113],Z,Z,Z,Z,Z],
  [Z,S 4 [393,4785],Z,Z,S 8 [17,105,1913],Z,S 4 [25,20489],Z,Z,Z,Z,S 4 [233,8017],Z,S 8 [9,257,1041],Z,S 4 [41,19305],S 4 [65,17489],Z,Z,Z,Z,Z,Z,Z,S 4 [9,22025],Z,S 4 [281,6905],S 4 [721,2089],Z,Z,S 6 [18,7265],Z],
  [Z,Z,Z,Z,S 4 [241,7953],S 4 [1209,1265],Z,Z,Z,Z,Z,S 8 [17,337,697],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,81,1257],Z,Z,Z,S 4 [2,17,2321],S 12 [9,26,673],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [801,1745],Z,Z,Z,S 16 [9,49,89,217],S 2 [27833],S 2 [27841],S 8 [17,225,1065],Z,Z,S 4 [1081,1401],Z,Z,Z,S 4 [145,13385],Z,Z,Z,S 4 [177,11041],Z,Z]
]
private lemma sGridOK_15 : checkSGrid primeBlocks 15360 sGrid_15 = true := by decide +kernel
private def sGrid_16 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,209,745],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,7345],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,17513]],
  [S 4 [521,4657],Z,Z,S 4 [1137,1345],Z,Z,S 8 [9,17,8401],Z,Z,S 4 [49,18457],Z,S 4 [777,1793],Z,Z,Z,Z,Z,S 8 [9,57,3905],Z,Z,S 4 [1097,1393],S 2 [27849],Z,Z,Z,Z,S 4 [2,121,657],Z,Z,Z,S 2 [27857],Z],
  [S 8 [17,233,905],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1153,1329],Z,Z,Z,Z,Z,S 16 [25,41,57,257],Z,Z,Z,Z,Z,Z,S 2 [27865],Z,Z,S 8 [17,353,681],S 4 [241,7993],Z,Z,Z,Z],
  [Z,Z,S 4 [177,11113],Z,Z,Z,S 2 [27873],S 12 [18,41,625],Z,Z,Z,Z,Z,S 4 [281,6945],Z,Z,Z,Z,Z,S 6 [10,9745],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [89,209,545],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,4761],Z,S 4 [377,4937],S 4 [105,15617],Z,S 2 [27881],Z,S 4 [9,25,186],Z,Z,S 4 [145,13449],Z,Z,S 4 [569,3433],Z,Z,S 4 [49,18489],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,89,873],S 4 [41,19337],Z,Z,Z,S 4 [393,4841],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,7385],Z,Z],
  [S 8 [9,121,2129],S 4 [769,1849],S 8 [17,305,753],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,105,2313],S 8 [57,249,577],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,8217],S 8 [9,81,3081],Z,Z,Z,Z,Z,Z,Z,S 2 [27889],Z],
  [S 4 [889,1641],S 4 [9,22065],Z,S 2 [27897],Z,Z,S 4 [145,13473],Z,S 2 [27905],Z,Z,Z,Z,Z,Z,S 4 [537,3849],Z,Z,Z,S 4 [257,7513],Z,S 4 [217,9065],Z,Z,Z,Z,S 6 [26,4649],Z,Z,S 4 [65,17545],Z,Z],
  [Z,Z,Z,S 8 [17,121,1769],Z,Z,Z,Z,S 4 [41,19457],Z,S 4 [57,18193],Z,Z,Z,Z,Z,Z,Z,S 4 [649,2561],Z,Z,Z,Z,Z,Z,S 4 [609,2897],Z,Z,Z,Z,Z,Z],
  [S 4 [281,7009],Z,Z,Z,Z,S 4 [1049,1545],Z,Z,Z,S 6 [58,1673],Z,Z,S 8 [81,177,601],Z,S 8 [9,49,4289],Z,Z,Z,Z,Z,Z,S 4 [145,13521],Z,S 4 [17,21529],S 6 [90,825],Z,Z,Z,Z,Z,Z,S 4 [529,4385]],
  [S 4 [785,1801],Z,Z,S 4 [897,1633],Z,S 4 [665,2409],S 2 [121,274],Z,S 4 [57,18225],Z,Z,Z,Z,Z,Z,S 8 [9,25,6841],Z,Z,Z,S 4 [689,2329],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,209,1217],Z],
  [S 4 [2,25,1833],Z,Z,Z,S 8 [41,265,633],S 6 [10,9833],Z,Z,Z,S 4 [249,7873],S 4 [233,8281],Z,Z,Z,Z,Z,Z,S 4 [25,20553],Z,Z,Z,Z,Z,Z,S 8 [17,217,1105],Z,Z,S 8 [9,41,5273],Z,Z,Z,Z],
  [Z,Z,S 8 [25,81,2161],Z,Z,Z,S 8 [9,57,3969],Z,Z,S 8 [121,241,305],Z,Z,Z,S 4 [225,8897],Z,Z,S 4 [809,1761],S 8 [2,9,65,177],S 8 [17,41,4449],Z,Z,Z,Z,S 4 [553,3657],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27913],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [593,3249],Z,S 4 [585,3345],Z,S 4 [25,20569],Z,S 4 [105,15665],Z,S 8 [19,833],Z,Z,S 2 [27921],Z,Z,S 8 [49,369,393]],
  [Z,Z,S 2 [2,16529],Z,S 4 [57,18233],Z,Z,Z,Z,Z,Z,S 2 [27929],Z,Z,Z,S 4 [209,10401],Z,Z,Z,S 16 [9,17,145,281],Z,Z,S 4 [1089,1409],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [545,3753],S 4 [105,15689],Z,S 8 [9,89,2849],Z,S 4 [177,11401],Z,Z,S 8 [25,49,2921],Z,S 4 [217,9321],Z,Z,Z,S 8 [9,233,1169]],
  [Z,Z,Z,Z,Z,Z,S 4 [249,7929],Z,Z,Z,Z,S 4 [265,7489],Z,Z,S 2 [27937],Z,S 2 [27945],Z,Z,Z,Z,S 4 [9,22089],Z,Z,Z,Z,Z,S 6 [26,4713],Z,Z,S 2 [27953],Z],
  [S 8 [9,241,1145],S 4 [17,57,130],S 4 [145,13633],Z,Z,Z,S 4 [1177,1353],S 4 [569,3601],Z,Z,Z,Z,Z,Z,S 8 [17,81,2721],Z,Z,Z,Z,S 8 [41,49,2305],Z,Z,Z,Z,Z,Z,S 4 [881,1649],Z,S 4 [353,5441],Z,S 4 [713,2233],Z],
  [Z,Z,S 4 [673,2417],Z,Z,Z,Z,Z,Z,Z,S 8 [41,65,1825],S 4 [729,2153],Z,Z,Z,S 2 [27961],S 8 [49,305,537],Z,S 8 [89,121,697],Z,Z,Z,Z,S 6 [10,9945],S 2 [27969],Z,Z,S 4 [177,11457],Z,Z,Z,Z],
  [Z,Z,S 12 [9,18,1057],Z,Z,S 4 [577,3425],Z,Z,Z,Z,Z,Z,Z,S 8 [9,49,4345],Z,S 8 [17,65,3113],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27977],Z,Z,Z,S 4 [1193,1321],S 8 [57,217,617],Z],
  [Z,S 8 [25,89,1929],Z,Z,S 4 [81,17073],Z,S 4 [2,281,337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [721,2185],Z,Z,Z,S 4 [385,5001],S 8 [57,361,377],Z,S 4 [225,8977]],
  [Z,Z,Z,S 16 [17,25,105,249],S 4 [9,22105],Z,S 4 [41,19505],Z,Z,Z,Z,S 4 [817,1785],Z,S 4 [1073,1553],Z,Z,Z,S 4 [209,10505],S 4 [265,7545],Z,Z,Z,Z,S 4 [2,241,513],Z,Z,Z,Z,Z,S 8 [17,41,4489],Z,Z],
  [S 8 [145,177,369],S 4 [865,1697],Z,Z,Z,Z,Z,Z,S 2 [34,3881],Z,S 4 [17,21593],Z,Z,Z,S 4 [393,4953],Z,S 6 [10,9993],Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27985],Z,Z,S 4 [257,7785],Z,Z,Z],
  [Z,Z,Z,S 4 [793,1817],S 4 [17,21601],Z,Z,S 4 [25,20625],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [27993],Z,Z,Z,Z,Z,Z,S 4 [601,3193],Z,Z,S 4 [9,22113],Z,Z,S 2 [28001]],
  [S 4 [745,2145],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1201,1313],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [553,3721],S 4 [305,6689],S 4 [17,21617],S 8 [2,41,57,105],Z,S 8 [49,121,1033],S 4 [641,2769],Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [17,177,1305],Z,Z,S 12 [9,66,225],Z,Z,S 4 [25,20633],Z,S 4 [353,5505],Z,Z,S 8 [41,81,1681],Z,S 4 [17,21633],Z,Z,Z,Z,Z,S 8 [49,57,1777],Z,Z,Z,Z,Z,Z,Z],
  [S 4 [249,8033],Z,S 2 [28009],Z,Z,Z,Z,S 6 [42,2841],Z,S 8 [11,1297],Z,S 4 [705,2337],Z,Z,S 4 [241,8345],Z,Z,Z,Z,Z,S 8 [9,105,2369],Z,S 4 [585,3377],S 4 [57,18289],Z,S 8 [17,265,849],Z,Z,S 4 [1121,1385],Z,S 16 [25,41,121,145],Z],
  [Z,Z,Z,S 4 [649,2609],Z,Z,Z,Z,Z,S 2 [28017],S 4 [9,22121],Z,Z,Z,Z,S 8 [25,337,633],Z,S 4 [521,4825],S 8 [49,65,1593],Z,Z,S 8 [9,41,5337],S 4 [57,18297],Z,Z,Z,Z,Z,S 2 [28025],Z,Z,S 4 [257,7841]],
  [S 16 [9,17,25,777],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,11569],Z,Z,Z,Z,S 8 [49,105,1129],Z,S 4 [25,20657],Z,S 4 [209,10625],Z,Z,Z,Z,S 4 [361,5361],Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [9,121,2209],Z,Z,S 4 [377,5241],Z,Z,Z,Z,S 4 [385,5177],S 4 [665,2585],Z,Z,S 4 [145,13953],Z,Z,Z,S 8 [81,225,537],Z,Z,S 12 [18,57,569],Z,Z,Z,S 2 [28033],Z,Z,Z,S 4 [65,17681],Z,S 4 [233,8481],Z],
  [Z,Z,S 6 [10,10081],S 4 [753,2137],Z,Z,Z,Z,Z,Z,S 8 [89,105,737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,20665],Z,S 4 [1161,1361],S 4 [9,22145],Z,S 2 [28041],Z,Z,S 4 [2,249,393],S 4 [305,6745],Z],
  [Z,Z,Z,Z,Z,Z,S 8 [25,49,3105],Z,S 8 [17,41,4673],Z,Z,Z,Z,Z,Z,Z,S 4 [1041,1585],Z,Z,Z,Z,Z,S 4 [769,1905],S 4 [25,20681],Z,Z,Z,Z,S 4 [145,13977],Z,S 4 [577,3593],Z]
]
private lemma sGridOK_16 : checkSGrid primeBlocks 16384 sGrid_16 = true := by decide +kernel
private def sGrid_17 : List (List SEntry) := [
  [Z,Z,Z,Z,S 4 [9,74,209],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [857,1713],Z,S 8 [9,17,8849],Z,S 4 [57,18441],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [257,7889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,4217],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,9233],Z,Z,Z,Z,Z],
  [Z,S 4 [1065,1577],Z,Z,Z,Z,Z,S 2 [28161],Z,Z,Z,S 4 [145,14025],Z,Z,Z,Z,S 8 [17,65,3153],Z,S 4 [1081,1569],S 4 [233,8537],Z,Z,Z,Z,S 4 [337,5801],Z,Z,Z,S 4 [9,22153],S 18 [18,26,81],Z,Z],
  [Z,S 4 [625,2929],Z,Z,Z,Z,S 2 [28169],S 4 [9,22161],Z,Z,Z,Z,Z,Z,S 8 [25,57,2857],Z,Z,Z,S 8 [9,41,5393],Z,Z,S 8 [65,209,617],Z,Z,S 2 [28177],Z,S 4 [249,8225],Z,S 4 [241,8473],Z,Z,Z],
  [S 2 [28185],Z,S 4 [873,1705],S 2 [28193],Z,Z,Z,S 2 [28201],S 8 [9,81,3177],Z,S 4 [217,9529],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,18697],S 4 [553,3793],Z,Z,Z,Z,Z,S 2 [28209],Z,S 4 [1097,1561],Z,S 4 [281,7329]],
  [Z,S 4 [2,25,1897],Z,Z,Z,S 4 [305,6777],Z,Z,Z,Z,Z,S 8 [17,377,673],S 4 [57,18465],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,19561],S 4 [17,21689],S 4 [177,11801],Z,Z,Z,Z,S 2 [28217],S 8 [9,65,3625]],
  [Z,Z,S 4 [369,5353],S 8 [25,225,825],Z,S 8 [17,257,889],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,49,2361],S 2 [28225],Z,Z,S 4 [2,17,2433],Z,Z,Z,Z,Z,S 2 [154,529],Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [513,5121],Z,S 4 [761,2121],S 8 [65,89,1137],S 8 [25,41,3737],S 4 [209,10849],Z,S 4 [233,8585],Z,S 6 [58,1729],S 8 [9,49,4409],S 8 [17,393,657],Z,Z,Z,Z,Z,Z,Z,S 2 [28233],Z,S 8 [9,25,7177],Z,Z,S 8 [17,561,585],Z,S 4 [713,2289],Z,Z,Z,Z],
  [Z,Z,Z,Z,S 2 [28241],Z,S 6 [18,7777],Z,Z,S 12 [57,65,82],Z,Z,Z,S 4 [217,9569],Z,S 4 [353,5729],Z,Z,S 4 [537,4121],Z,Z,Z,Z,S 8 [9,249,1153],Z,Z,Z,Z,S 2 [28249],Z,S 4 [177,11865],Z],
  [S 4 [17,21713],S 2 [28257],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,19577],Z,Z,Z,Z,Z,Z,S 2 [28265],S 4 [729,2217],Z,S 4 [2,81,897],Z,Z,Z,S 8 [9,145,1865],Z,S 8 [17,25,6201],Z,Z,Z,Z,S 4 [641,2833]],
  [Z,S 8 [41,337,569],Z,Z,Z,Z,Z,S 8 [17,57,3673],S 4 [681,2569],Z,S 2 [28273],S 4 [25,20737],Z,S 2 [28281],Z,Z,Z,Z,S 4 [281,7369],Z,Z,Z,Z,Z,S 6 [42,2889],Z,Z,Z,Z,Z,Z,S 8 [49,81,1377]],
  [Z,Z,Z,Z,S 4 [9,22201],Z,Z,Z,Z,Z,S 4 [1049,1617],Z,Z,Z,Z,S 8 [9,41,5433],Z,S 4 [89,16921],Z,Z,Z,Z,Z,Z,S 4 [65,17769],Z,Z,Z,Z,S 4 [233,8729],Z,Z],
  [Z,Z,Z,S 4 [177,11905],Z,S 8 [9,57,4265],Z,Z,Z,Z,S 4 [81,17233],Z,S 4 [1185,1369],Z,S 4 [361,5473],Z,S 8 [9,217,1265],Z,Z,S 4 [1249,1257],Z,Z,Z,S 4 [577,3649],Z,Z,S 2 [34,3977],Z,Z,Z,Z,Z],
  [S 8 [25,89,2097],Z,S 8 [17,105,2177],Z,Z,Z,S 6 [10,10337],S 4 [521,4945],Z,Z,S 4 [241,8561],Z,Z,Z,S 2 [28289],Z,Z,S 4 [9,25,194],Z,Z,S 8 [41,249,649],S 4 [81,17257],Z,Z,S 2 [28297],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [25,65,2593],S 8 [57,369,385],Z,Z,Z,Z,Z,S 4 [17,21745],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,105,2425],S 4 [705,2401],Z],
  [Z,Z,S 8 [41,57,2281],Z,Z,Z,Z,Z,S 8 [9,177,1601],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,22217],Z,S 8 [25,265,745],S 4 [513,5185],Z,S 2 [2,16689],Z,Z,S 4 [393,5249],Z,Z,S 8 [9,89,2953],Z],
  [S 4 [353,5777],Z,Z,Z,Z,Z,Z,S 2 [28305],S 2 [28313],Z,S 4 [17,21753],S 8 [81,257,529],Z,Z,Z,S 4 [665,2617],Z,Z,S 4 [233,8777],S 4 [217,9769],Z,S 4 [1105,1537],Z,S 8 [17,25,6265],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [145,14169],Z,Z,Z,Z,S 12 [9,50,337],Z,Z,Z,Z,Z,Z,S 8 [17,65,3201],Z,S 4 [305,6873],Z,S 4 [9,22225],Z,Z,Z,S 8 [25,209,1089],Z,Z,Z,S 2 [28321],Z,S 8 [57,121,1025]],
  [Z,S 4 [241,8713],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,9017],Z,S 4 [177,12017],Z,Z,S 4 [545,3913],S 4 [249,8393],Z,Z,S 4 [1113,1417],Z,S 8 [9,65,3697],Z,Z,S 4 [689,2441],Z,Z,S 4 [89,16969],Z,S 8 [57,225,625],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,25,41,617],Z,Z,Z,Z,Z,Z,S 4 [537,4201],S 4 [145,14201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [9,121,2265],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,89,841],S 8 [17,81,2825],Z,S 8 [25,105,1721],Z,Z,Z,Z,S 4 [601,3289],Z,Z,S 4 [217,9817],Z,S 6 [10,10425],Z,Z,Z,S 8 [57,265,585],Z,Z,S 6 [26,4929]],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 2 [28329],S 2 [28337],S 4 [209,10953],S 4 [1057,1625],Z,Z,Z,Z,Z,Z,S 4 [177,12065],Z,Z,Z,Z,Z,Z,S 8 [9,377,737],Z,S 8 [49,57,1841],Z,Z,Z,Z],
  [Z,S 4 [25,20777],S 4 [521,5137],Z,S 8 [9,369,753],S 8 [65,121,801],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [569,3785],Z,S 4 [385,5305],Z,S 4 [25,20785],Z,S 4 [1169,1401],S 4 [777,1921],S 4 [593,3401],Z,Z,Z,S 16 [9,17,57,609],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [25,20801],Z,Z,Z,S 8 [17,225,1145],Z,S 4 [89,17001],Z,Z,Z,Z,S 4 [249,8433],Z,Z,S 4 [353,5825],Z,Z,Z,S 4 [49,18953],Z,Z,Z,Z,Z,Z,S 2 [28345],Z,Z,Z],
  [Z,S 6 [18,7921],Z,Z,Z,Z,Z,S 4 [1177,1393],Z,Z,S 4 [393,5289],S 4 [513,5233],Z,S 8 [41,81,1737],Z,Z,Z,S 6 [10,10473],S 8 [49,145,849],S 4 [337,5961],S 4 [673,2649],Z,Z,Z,S 8 [57,89,1289],S 4 [217,9857],Z,Z,S 4 [9,22257],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,7305],Z,Z,Z,S 4 [769,2081],Z,S 2 [28353],Z,Z,S 4 [577,3713],S 2 [28361],S 4 [9,22265],Z,Z,Z,Z,S 4 [57,18585],Z,Z,Z,Z,Z,S 4 [9,22273],S 4 [529,4753],Z],
  [S 4 [1033,1657],Z,Z,S 4 [265,8009],Z,S 4 [657,2729],Z,S 4 [89,17017],Z,S 4 [25,20833],Z,Z,Z,Z,Z,Z,Z,S 4 [257,8241],S 4 [41,19697],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,21801],Z,Z,Z],
  [S 4 [697,2577],Z,Z,Z,Z,Z,Z,Z,Z,S 24 [9,17,42,49],Z,Z,Z,Z,Z,S 4 [241,8801],Z,Z,Z,Z,Z,Z,S 8 [17,89,2681],Z,Z,Z,Z,Z,S 8 [25,177,1193],Z,Z,Z],
  [S 4 [2,41,1609],Z,Z,Z,Z,S 4 [633,3073],Z,Z,Z,Z,Z,S 4 [249,8489],Z,Z,Z,Z,Z,Z,Z,S 4 [553,3897],Z,Z,Z,S 4 [41,19713],Z,S 2 [28369],Z,Z,Z,Z,Z,Z],
  [S 4 [9,22289],S 2 [28377],Z,Z,S 2 [28385],S 4 [89,17041],Z,Z,Z,Z,Z,S 4 [9,22297],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,16073],S 4 [9,22305],Z,Z,Z,Z,Z,Z,Z,S 2 [28393],Z],
  [S 12 [26,49,377],Z,Z,Z,Z,S 8 [41,369,545],Z,Z,Z,Z,Z,Z,S 4 [9,22313],Z,S 2 [28401],Z,Z,S 16 [17,25,121,233],Z,Z,Z,Z,Z,Z,S 4 [857,1753],S 2 [28409],S 2 [28417],Z,Z,S 8 [49,385,521],Z,Z],
  [Z,S 4 [177,12161],S 8 [2,9,25,353],Z,Z,Z,Z,Z,Z,Z,S 4 [265,8049],S 4 [17,21833],Z,Z,Z,Z,Z,Z,Z,S 8 [25,41,3857],Z,Z,S 2 [98,761],Z,S 8 [9,17,9313],S 4 [225,9561],Z,Z,S 4 [337,6145],S 4 [209,11097],Z,Z]
]
private lemma sGridOK_17 : checkSGrid primeBlocks 17408 sGrid_17 = true := by decide +kernel
private def sGrid_18 : List (List SEntry) := [
  [Z,S 2 [28425],S 2 [28433],S 12 [10,89,561],Z,Z,S 4 [241,8865],Z,Z,Z,Z,Z,Z,Z,S 4 [9,22321],Z,Z,Z,S 8 [17,65,3257],Z,S 4 [121,15569],S 4 [25,20857],Z,Z,Z,S 8 [9,393,729],Z,Z,Z,Z,S 4 [281,7689],S 8 [17,217,1201]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [89,17057],Z,Z,Z,Z,S 8 [25,65,2633],S 4 [41,19785],Z,S 8 [9,81,3281],Z,Z,Z,Z,S 4 [585,3681]],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [25,20865],Z,Z,Z,S 4 [1129,1545],Z,S 8 [57,145,825],Z,S 4 [9,22337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,569,625],Z,Z,Z,Z],
  [Z,Z,Z,S 4 [617,3161],Z,Z,S 16 [9,41,105,233],Z,Z,Z,S 4 [25,20993],Z,S 2 [34,4233],S 8 [17,57,3801],Z,Z,Z,S 8 [9,529,705],Z,Z,S 4 [665,2713],Z,S 4 [809,1889],Z,Z,Z,S 4 [17,21849],Z,Z,Z,Z,Z],
  [Z,S 6 [66,1353],Z,Z,Z,Z,Z,Z,S 4 [305,7017],Z,Z,Z,S 8 [25,57,3097],S 4 [593,3457],Z,Z,Z,Z,Z,Z,S 8 [17,41,4889],Z,Z,S 4 [257,8329],Z,Z,Z,Z,Z,S 16 [9,25,145,241],Z,Z],
  [Z,S 8 [17,105,2241],S 4 [217,10017],Z,Z,Z,S 4 [2,65,1161],Z,S 8 [9,49,4697],Z,S 4 [889,1745],S 12 [41,58,177],Z,Z,S 8 [17,25,6425],S 4 [1081,1641],Z,S 2 [28441],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1225,1321],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 2 [28449],Z,S 8 [49,249,609],S 4 [369,5673],S 4 [377,5465],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [281,7729],Z,S 4 [353,5937],Z,Z,S 2 [28457],Z,Z,Z,Z,Z,S 6 [106,689],Z,Z,S 8 [9,209,1409]],
  [Z,Z,Z,Z,Z,Z,S 4 [81,17457],S 4 [833,1857],Z,Z,S 8 [9,385,745],Z,Z,S 2 [28465],Z,Z,S 8 [41,65,2065],Z,Z,Z,Z,S 6 [10,10801],Z,Z,S 2 [162,521],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 2 [28473],Z,Z,Z,S 4 [1097,1633],Z,Z,Z,S 2 [28481],S 8 [9,225,1281],Z,Z,Z,Z,Z,Z,S 4 [553,3945],S 2 [28489],Z,Z,Z,Z,S 2 [28497],Z,Z,Z,Z,Z,Z,Z],
  [S 4 [121,15609],Z,Z,Z,Z,S 8 [25,217,897],Z,S 4 [57,18673],S 4 [393,5377],Z,Z,Z,Z,Z,S 2 [28505],Z,Z,Z,Z,Z,Z,S 8 [41,513,537],Z,Z,S 4 [265,8265],S 4 [2,49,1313],S 8 [65,257,545],Z,Z,Z,S 2 [28513],Z],
  [Z,Z,Z,Z,Z,Z,S 4 [57,18681],Z,S 4 [1233,1305],Z,Z,Z,S 8 [41,89,1673],Z,Z,S 4 [305,7169],Z,Z,S 4 [105,16145],Z,Z,Z,S 4 [49,19009],Z,S 8 [9,25,7457],Z,S 4 [1241,1297],Z,Z,Z,Z,S 4 [65,18049]],
  [Z,Z,Z,Z,S 4 [17,21873],Z,Z,S 2 [81,330],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [50,2105],Z,S 4 [177,12417],Z,Z,Z,Z,S 12 [25,42,361],Z,Z,S 4 [673,2737],Z,Z],
  [Z,Z,Z,Z,S 16 [9,57,65,281],S 4 [641,2937],Z,Z,S 4 [561,3921],Z,Z,S 8 [17,25,6481],Z,Z,S 2 [28521],Z,S 8 [49,233,633],Z,S 4 [81,17473],Z,Z,Z,Z,Z,Z,S 4 [817,1913],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [793,2057],Z,Z,S 4 [529,4865],S 12 [9,18,1137],Z,Z,S 8 [41,217,737],Z,Z,Z,S 2 [28529],S 8 [25,49,3241],S 2 [28537],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,41,4961]],
  [Z,S 4 [209,11393],Z,Z,S 4 [353,5993],Z,S 4 [9,22361],S 4 [369,5745],Z,Z,Z,S 4 [241,8993],Z,S 2 [28545],S 8 [65,337,377],S 4 [25,21041],S 2 [28553],Z,Z,Z,Z,Z,S 4 [41,19833],Z,Z,S 12 [17,90,145],Z,Z,Z,S 4 [257,8457],Z,Z],
  [S 4 [25,21049],Z,S 4 [585,3745],Z,S 4 [1153,1553],Z,Z,Z,Z,S 4 [121,15641],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,65,3297],Z,Z,Z,S 4 [385,5449],S 4 [881,1769],S 2 [28673],S 2 [28681],Z,Z,S 4 [2,9,3089],Z,S 4 [249,8793]],
  [S 8 [17,57,3841],Z,S 6 [26,5225],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [28689],S 2 [28697],Z,S 16 [9,25,81,521],S 2 [28705],Z,S 4 [305,7209],S 4 [1209,1385],Z,Z,Z,Z,Z,S 4 [225,9841],S 4 [9,22377],S 4 [57,18729]],
  [Z,Z,Z,Z,Z,S 4 [233,9217],Z,Z,S 4 [145,14977],Z,S 4 [777,2089],S 4 [217,10257],Z,S 4 [601,3385],Z,Z,Z,Z,S 8 [41,209,801],Z,Z,Z,S 4 [681,2689],S 8 [89,281,393],S 4 [841,1849],Z,S 2 [28713],S 2 [28721],Z,Z,S 16 [49,57,81,105],S 8 [9,177,1649]],
  [Z,Z,Z,Z,S 4 [593,3633],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [19,1025],Z,Z,Z,Z,Z,Z,Z,S 4 [649,2801],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 12 [10,41,769],Z,S 8 [65,241,577],S 4 [865,1801],Z,Z,Z,Z,S 8 [17,25,6681],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,361,713],Z,S 8 [41,145,1185],Z,S 8 [25,105,1761],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [9,22393],Z,Z,S 2 [28729],Z,S 4 [265,8361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [553,4113],Z,Z,Z,S 4 [49,74,89],S 4 [537,4377],Z,Z,S 2 [28737],Z,S 8 [25,57,3137],S 8 [17,249,1089],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [545,4225],S 4 [609,3273],Z,S 8 [49,121,1105],Z,Z,Z,Z,S 4 [337,6313],Z,Z,Z,S 2 [28745],Z,Z,Z,Z],
  [Z,Z,Z,S 8 [9,17,9521],S 4 [89,17169],Z,Z,Z,Z,Z,Z,S 4 [849,1833],Z,Z,S 8 [9,25,7561],Z,Z,Z,Z,Z,S 2 [28753],S 4 [377,5697],Z,S 4 [529,4913],Z,S 12 [10,57,665],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [17,41,81,281],Z,S 4 [49,19073],Z,Z,S 8 [9,105,2657],Z,Z,Z,Z,S 4 [1057,1697],S 4 [121,15697],Z,S 6 [18,8321],Z,Z,Z,Z,Z,S 4 [1113,1593],Z,Z],
  [Z,Z,Z,Z,S 8 [17,385,705],Z,Z,Z,Z,S 8 [49,177,761],Z,S 2 [28761],Z,S 4 [561,4097],Z,Z,Z,Z,Z,Z,S 4 [209,11521],Z,Z,Z,Z,Z,Z,S 8 [9,65,3873],Z,Z,Z,Z],
  [Z,Z,S 4 [89,17201],S 6 [2,26,257],Z,Z,S 8 [9,49,4801],Z,Z,S 2 [28769],Z,Z,Z,S 4 [265,8409],S 4 [521,5321],S 8 [41,225,721],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [28777],Z,Z,Z,Z],
  [S 8 [65,81,1249],Z,Z,Z,Z,S 8 [17,25,6737],Z,S 4 [9,22537],Z,Z,S 2 [28785],S 4 [785,2129],Z,Z,Z,S 4 [233,9345],Z,Z,S 12 [10,17,1257],Z,Z,Z,Z,S 4 [1073,1681],Z,Z,S 2 [28793],Z,Z,S 8 [9,41,5873],Z,S 8 [17,513,689]],
  [S 4 [49,19089],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,12617],S 2 [28801],Z,Z,Z,Z,S 8 [41,57,2385],S 4 [569,3937],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [2,209,585],Z,Z,Z,S 8 [9,25,7705],Z,Z,Z,Z,Z,Z,S 4 [241,9265],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [633,3169],Z,Z,Z,Z],
  [S 12 [18,105,337],Z,Z,S 4 [857,1825],S 4 [305,7297],Z,S 4 [353,6225],Z,Z,S 4 [1169,1569],Z,Z,Z,Z,S 4 [1145,1577],Z,Z,Z,Z,Z,Z,S 4 [9,22561],Z,Z,S 4 [225,10001],S 4 [41,20001],Z,Z,Z,Z,S 4 [121,15729],Z],
  [Z,S 4 [81,17577],Z,Z,Z,Z,S 4 [257,8705],Z,Z,S 4 [369,5841],Z,Z,S 2 [28809],Z,Z,Z,Z,S 4 [57,18945],Z,S 4 [177,12657],S 16 [17,49,65,265],Z,Z,Z,Z,Z,Z,Z,S 4 [377,5761],Z,S 8 [25,89,2249],Z],
  [Z,S 8 [9,17,9609],Z,Z,S 4 [233,9393],Z,S 4 [673,2777],S 4 [2,41,1665],S 4 [1177,1561],Z,Z,Z,S 8 [9,81,3361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,537,657],Z,Z,Z,S 8 [17,577,593],Z,Z,Z,Z]
]
private lemma sGridOK_18 : checkSGrid primeBlocks 18432 sGrid_18 = true := by decide +kernel
private def sGrid_19 : List (List SEntry) := [
  [S 4 [25,21145],S 4 [121,15745],S 8 [9,145,2113],Z,Z,Z,Z,Z,S 4 [17,22049],Z,Z,Z,S 4 [1217,1377],S 8 [9,89,3217],Z,Z,S 4 [553,4177],Z,Z,Z,Z,S 8 [17,41,5201],Z,Z,S 4 [2,9,3129],Z,Z,Z,S 2 [28817],Z,Z,Z],
  [Z,Z,Z,S 4 [9,22569],S 4 [545,4281],Z,Z,S 4 [241,9329],Z,S 2 [28825],Z,Z,Z,Z,S 8 [9,57,4609],Z,S 4 [873,1817],S 4 [905,1777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,89,2793],Z,Z,Z],
  [S 2 [28833],S 4 [225,10049],Z,S 8 [41,65,2161],S 18 [10,26,121],Z,Z,Z,Z,S 6 [2,18,521],Z,S 2 [28841],Z,Z,Z,Z,Z,S 8 [105,145,617],Z,Z,Z,S 8 [25,393,625],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [17,22057],Z,Z,Z,S 4 [209,11633],Z,S 4 [257,8745],Z,S 8 [89,305,361],Z,Z,Z,Z,S 8 [9,17,9761],Z,Z,Z,Z,Z,S 4 [1041,1713],Z,Z,S 4 [233,9449],Z,S 8 [9,265,1193],Z,Z,S 4 [833,1929],Z],
  [Z,Z,S 4 [49,19153],Z,Z,Z,Z,S 4 [121,15881],Z,S 4 [337,6409],Z,Z,Z,Z,Z,Z,S 2 [28849],S 4 [9,22585],S 4 [561,4153],Z,Z,Z,Z,S 8 [17,353,737],Z,Z,Z,S 4 [609,3321],Z,Z,Z,S 8 [41,49,2641]],
  [Z,S 2 [28857],S 2 [28865],Z,Z,Z,Z,S 4 [9,34,649],S 2 [28873],Z,Z,Z,Z,S 4 [681,2753],Z,Z,S 2 [28881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,11073],S 8 [17,241,1121],Z],
  [Z,Z,Z,Z,Z,Z,S 4 [753,2313],Z,S 4 [9,22593],S 8 [57,89,1345],S 8 [121,225,369],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [28889],Z,Z,Z,Z,Z,Z,Z,S 2 [2,17121],Z,Z,S 4 [1065,1705]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,19177],Z,Z,S 2 [28897],Z,Z,Z,Z,Z,Z],
  [S 4 [793,2153],Z,S 8 [105,177,569],S 4 [281,8041],Z,Z,Z,S 4 [57,18993],Z,S 4 [1129,1617],S 4 [9,22617],Z,S 8 [17,257,1081],Z,S 4 [233,9473],Z,S 8 [25,249,817],Z,Z,Z,Z,Z,S 4 [897,1809],Z,Z,Z,Z,Z,S 2 [28905],Z,S 4 [385,5737],Z],
  [Z,S 8 [25,65,2761],Z,Z,Z,Z,S 8 [17,57,3953],Z,S 4 [585,3865],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,305,713],Z,S 4 [1201,1537],Z,S 6 [10,11129],Z,Z,Z,S 2 [28913],Z,Z,S 8 [105,217,529],S 4 [2,145,665],Z],
  [S 8 [17,41,5257],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,11841],Z,Z,Z,S 8 [17,49,4305],Z,Z,Z,Z,Z,Z,Z,S 4 [241,9425],Z,S 8 [9,41,5977],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [57,393,521],Z,S 4 [361,6025],S 8 [17,177,1417],Z,Z,S 4 [49,19225],S 4 [65,18177],Z,Z,Z,S 4 [2,81,1097],Z,Z,S 4 [337,6473],Z,Z,S 4 [1161,1601],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [777,2185]],
  [Z,S 4 [17,22073],Z,S 8 [9,57,4681],Z,S 8 [41,89,1729],Z,S 8 [25,49,3353],S 4 [353,6337],S 4 [513,5513],Z,Z,Z,Z,S 8 [9,17,9849],S 4 [553,4249],Z,Z,Z,S 4 [121,15913],S 4 [577,3929],S 4 [769,2233],Z,S 4 [705,2697],Z,Z,Z,S 6 [18,8545],S 6 [42,3209],Z,Z,S 4 [801,2145]],
  [Z,Z,Z,S 4 [233,9513],S 8 [9,49,4897],Z,S 4 [633,3225],Z,Z,S 4 [25,21209],S 2 [28921],Z,Z,S 4 [249,9057],Z,S 10 [12,257],Z,Z,S 4 [593,3761],S 8 [41,105,1401],S 4 [89,17273],Z,S 4 [281,8209],Z,Z,Z,S 12 [9,25,210],Z,Z,Z,Z,Z],
  [S 4 [217,10553],S 8 [49,57,2073],Z,Z,Z,S 8 [9,81,3449],Z,Z,Z,Z,Z,S 8 [25,369,641],S 4 [177,12937],Z,Z,Z,Z,Z,Z,S 2 [28929],S 2 [28937],Z,Z,Z,Z,Z,S 6 [66,1393],Z,S 16 [17,25,145,225],S 2 [28945],Z,Z],
  [Z,S 4 [41,20089],S 2 [114,689],Z,Z,S 4 [841,1905],Z,S 4 [729,2377],Z,Z,Z,Z,Z,Z,S 4 [105,16481],S 2 [28953],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [305,7441],Z,Z,Z,Z,Z,S 8 [57,65,1689]],
  [Z,S 2 [28961],S 2 [2,17185],Z,Z,S 2 [28969],S 2 [28977],Z,Z,Z,Z,Z,S 4 [721,2409],Z,Z,S 8 [25,41,4209],Z,Z,S 8 [9,89,3265],Z,Z,Z,Z,Z,S 4 [49,19241],Z,Z,Z,S 4 [761,2305],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,11337],Z,S 4 [17,22097],S 8 [145,209,385],Z,Z,Z,Z,Z,S 8 [25,177,1225],Z,S 4 [2,9,3185],S 4 [865,1873],Z,Z,Z,S 4 [233,9553],Z,Z,Z,Z,S 8 [41,57,2561],Z,Z],
  [Z,Z,Z,S 4 [217,10617],Z,Z,Z,Z,Z,Z,S 4 [249,9249],Z,Z,Z,Z,Z,S 4 [657,2865],Z,S 8 [49,257,625],Z,S 8 [9,41,6161],Z,Z,Z,Z,Z,Z,S 4 [337,6657],Z,Z,Z,S 4 [9,22633]],
  [Z,Z,Z,Z,S 4 [4,25,105],S 4 [225,10305],S 4 [1137,1625],Z,Z,S 4 [281,8257],S 4 [9,22641],Z,Z,Z,Z,Z,S 8 [89,265,529],Z,Z,S 4 [393,5769],Z,Z,Z,S 2 [28985],Z,Z,Z,Z,Z,Z,Z,S 4 [521,5481]],
  [Z,Z,Z,Z,S 4 [849,1897],Z,S 8 [27,609],Z,Z,Z,S 2 [28993],Z,Z,Z,Z,S 4 [569,4169],Z,Z,Z,Z,Z,Z,Z,S 4 [25,21225],Z,Z,Z,Z,Z,Z,S 4 [513,5689],S 16 [17,89,105,121]],
  [Z,S 6 [10,11369],Z,Z,S 4 [785,2209],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29001],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [17,25,57,537],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 2 [29009],Z,Z,S 8 [2,17,49,217],S 8 [41,81,1865],Z,S 4 [145,15169],Z,Z,S 4 [369,6001],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,4729],Z,S 4 [105,16521],Z,S 4 [1281,1353],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [18,8737],S 8 [9,225,1337],Z,Z,S 4 [377,5905],Z,Z,Z,S 8 [41,257,697],Z,S 4 [2,57,1321],Z,Z,Z,S 4 [177,13081],Z,S 8 [25,89,2297],Z,S 4 [1089,1721]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,12057],Z,S 4 [9,22649],Z,Z,Z,Z,Z,Z,Z,S 4 [265,8825],Z,Z,Z,S 2 [29017],S 4 [281,8305],S 8 [49,81,1609],Z,Z],
  [Z,Z,Z,Z,Z,S 8 [9,121,2417],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,7985],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [217,10817],Z,Z,Z,Z,Z,S 4 [1105,1657],Z,S 8 [9,41,6217],Z,Z,Z,Z,Z,Z,Z,S 2 [2,17249],Z,Z,S 8 [9,361,809],Z,Z,Z],
  [Z,Z,S 8 [17,233,1185],Z,S 4 [825,2121],Z,Z,Z,S 8 [41,121,1313],S 4 [593,3817],Z,S 4 [1297,1305],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,49,3393],Z,Z,Z,Z,S 2 [34,4457],Z,Z,Z,Z,Z,S 4 [41,20153]],
  [Z,Z,S 4 [393,5809],Z,S 4 [249,9353],Z,S 4 [737,2393],S 4 [305,7553],Z,Z,S 4 [2,89,1033],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [601,3689],Z,S 24 [18,25,41,65],Z,Z,Z,Z,Z,S 4 [561,4297],Z,S 8 [9,81,3617],Z],
  [Z,Z,Z,S 8 [17,529,665],Z,Z,Z,S 6 [26,5457],Z,Z,Z,Z,S 4 [1073,1737],Z,Z,Z,Z,S 8 [57,241,633],Z,S 4 [513,5753],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [753,2369],Z,Z,Z,Z,S 4 [217,10841],S 4 [369,6169],Z,S 4 [281,8353],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [9,65,4129],Z,Z,Z,Z,Z,Z,Z,S 8 [49,89,1409],Z,Z,Z,Z,Z,S 6 [122,641],Z,Z,Z,S 4 [41,20161],Z,S 2 [81,346],Z,Z,Z,S 4 [377,5953],Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_19 : checkSGrid primeBlocks 19456 sGrid_19 = true := by decide +kernel
private def sGrid_20 : List (List SEntry) := [
  [S 4 [225,10441],Z,Z,Z,Z,S 12 [50,65,145],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [57,19065],Z,Z,Z,Z,Z,Z,S 4 [833,2097],Z,S 8 [9,89,3313],S 4 [17,22137],Z,S 4 [537,4665],Z,S 4 [569,4241],Z,Z,Z],
  [Z,S 4 [249,9409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [905,1841],S 12 [9,58,337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,9025],Z,Z,Z,S 12 [18,49,617]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [2,9,41,305],S 8 [65,217,625],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,6489],Z,Z,Z,S 4 [793,2217]],
  [Z,Z,Z,Z,Z,S 8 [41,265,689],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [585,3961],Z,Z,Z,Z,Z,S 8 [65,121,889],S 8 [81,89,1145],Z,S 4 [105,16577],Z,Z,Z,Z,Z,Z,S 4 [1169,1641],Z],
  [Z,Z,Z,Z,Z,S 6 [10,11537],Z,S 4 [817,2177],Z,S 4 [225,10497],S 4 [57,19081],Z,Z,Z,Z,Z,Z,S 4 [393,5857],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [145,15361],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,5713],Z,Z,S 4 [673,2881],S 4 [1041,1753],Z,Z,Z,Z,Z,Z],
  [Z,S 8 [17,41,5385],Z,Z,Z,Z,S 4 [577,4161],Z,S 12 [26,57,513],S 4 [1177,1633],Z,Z,Z,Z,S 8 [17,369,729],Z,Z,Z,S 8 [9,217,1385],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,9073],S 4 [241,9785]],
  [Z,Z,S 2 [34,4633],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,11585],S 4 [377,6017]],
  [Z,Z,Z,Z,Z,Z,S 8 [41,57,2609],Z,Z,Z,Z,Z,S 8 [25,265,801],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,6809],Z,Z,Z,Z,Z,Z,S 8 [25,41,4329],Z,Z],
  [Z,S 8 [81,233,561],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [9,22681],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,41,6329],S 6 [81,354],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [217,10921],Z,Z,Z,Z,Z,S 4 [249,9497],Z,Z,Z,Z],
  [Z,S 16 [9,25,49,601],Z,S 8 [57,105,1217],Z,Z,Z,Z,Z,Z,S 4 [17,22177],Z,Z,Z,Z,S 4 [1121,1673],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [257,9257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [18,8937],S 4 [841,2081],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [2,25,2281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,233,881],Z,S 8 [17,49,4417],Z,Z,Z,S 4 [633,3329],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29025],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,217,1097],Z,Z,Z,S 4 [305,7809],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [281,8513],S 6 [26,5681],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,249,545],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [865,2049],Z,Z,S 4 [665,2921],S 4 [529,5345],Z,S 8 [25,65,2873],S 4 [553,4401],S 4 [241,9873],Z,Z,Z,Z,Z,Z,S 4 [105,16633],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [209,225,257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [617,3441],Z,Z,S 4 [1049,1793],S 6 [18,8985],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [1161,1649],Z,Z,Z,Z,Z,Z,Z,S 4 [625,3409],Z,Z,Z,Z,Z,S 2 [29033],Z,Z,Z,Z,Z,Z,Z,S 4 [265,9049],Z,S 4 [609,3609],Z,Z,S 8 [41,385,577]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [57,65,90],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [305,7857],S 16 [25,41,81,241],Z,Z,Z,Z,Z,Z,Z,S 4 [713,2705],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1273,1377],Z,S 4 [41,20233],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [257,9369],S 4 [753,2425],Z,Z,Z,S 8 [9,145,2257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29041],Z,Z],
  [Z,Z,S 8 [11,1585],Z,Z,Z,Z,Z,S 8 [25,337,689],Z,Z,S 4 [521,5793],Z,Z,Z,S 2 [98,825],Z,Z,S 4 [513,5897],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [41,105,1569],S 4 [265,9089],Z,Z,Z,Z,S 4 [209,12489],Z,Z,Z,Z,Z,Z,Z,S 8 [9,65,4273],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,145,1577],Z,Z,Z,Z],
  [Z,S 4 [673,2945],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,353,601],Z,Z,Z,Z,S 6 [66,1561],Z,Z,S 8 [89,225,569],Z,Z,Z,Z,Z,S 4 [529,5409],Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [9,41,6433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,13505],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,20265],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [145,257,305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,12521],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [1057,1801],Z,Z,Z,Z,S 4 [553,4433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,265,1225],S 2 [29049],Z,Z,S 4 [833,2193],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29057],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [721,2617],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,337,369],S 4 [241,10033],Z,S 6 [10,11985],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [209,12569],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,81,1665],Z,Z,Z]
]
private lemma sGridOK_20 : checkSGrid primeBlocks 20480 sGrid_20 = true := by decide +kernel
private def sGrid_21 : List (List SEntry) := [
  [Z,S 8 [17,281,1073],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,10249],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,13585],Z,Z,S 4 [353,6833]],
  [Z,S 8 [9,89,3433],Z,Z,Z,Z,Z,S 8 [81,105,905],Z,Z,Z,S 12 [26,41,561],S 8 [9,57,4969],Z,Z,Z,Z,Z,Z,Z,S 4 [641,3305],S 6 [18,9241],Z,Z,Z,Z,Z,Z,Z,S 4 [537,4833],Z,Z],
  [Z,Z,Z,S 4 [361,6529],Z,Z,Z,Z,S 4 [225,10889],S 4 [625,3465],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,49,1537],Z,Z,Z,Z,Z,S 8 [41,209,889],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [217,11313],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,49,2833],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,385,801],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [177,13625],Z,Z,S 4 [2,9,3345],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [9,22737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,20297],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1281,1393],Z,Z,S 8 [9,257,1241],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,6993],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [17,25,7337],Z,Z,S 8 [49,57,2225],Z,Z,Z,Z,Z,S 4 [393,6193],Z,Z,Z,Z,S 4 [369,6441],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [18,9297],Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [9,121,2649],Z,Z,S 4 [217,11345],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,9377],Z,Z,Z,Z,Z,S 4 [1041,1825],Z,Z,Z],
  [S 4 [241,10121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,105,2889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [521,5913],Z,Z,Z,Z,Z,Z,Z,S 8 [9,81,3809],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [25,49,89,209],S 4 [1145,1705],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [177,13681],S 6 [26,5849],Z,S 4 [105,16721],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,10937],Z,Z,Z,Z,Z],
  [S 8 [9,17,10609],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1065,1817],Z,S 8 [25,81,2681]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [673,3121],Z,Z,Z,Z,Z,Z,S 4 [577,4353],Z,Z,Z,Z,Z,S 8 [9,241,1313],Z,Z,Z,Z,Z,S 4 [265,9441],Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [249,9905],Z,Z,Z,Z,Z,S 4 [209,12833],Z,Z,Z,S 8 [121,177,561],Z,S 8 [25,41,4441],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [369,6505],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [225,10985],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,10761],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [105,16761]],
  [Z,Z,Z,S 2 [29065],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [1121,1729],Z,Z,S 8 [17,49,4705],S 4 [617,3657],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,145,513],S 4 [609,3729],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,41,65,521],Z,Z,Z],
  [Z,Z,Z,S 4 [249,9953],Z,S 4 [593,4137],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,545,641],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,20497],Z,S 4 [225,11009],S 6 [26,5889],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,177,825],S 4 [1025,1929],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,553,681],Z,Z,Z,Z,S 4 [209,12881],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,9,3377]],
  [Z,Z,Z,S 4 [721,2713],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1217,1609],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [281,8953],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [18,9457],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [105,265,393],Z,Z,Z,Z,Z,Z,S 4 [353,6961],Z,Z,S 16 [25,57,65,225],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [121,209,537]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,17,10833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 6 [10,12361],Z,Z,Z,Z,Z,S 4 [377,6457],S 4 [577,4393],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,361,769],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [513,6241],Z,Z,Z,Z,Z,Z,S 4 [305,8273],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,7481],Z,Z,S 4 [1201,1657],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [281,9001],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 24 [10,17,49,105],Z,Z,Z],
  [S 4 [385,6377],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [745,2665],S 4 [657,3201],S 4 [873,2153],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1033,1905],S 4 [369,6761],Z,Z,Z,Z,Z,Z,Z,S 8 [17,569,633],Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [801,2321],Z,Z,Z,Z,Z,Z,Z,S 4 [689,3073],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [393,6369],Z,Z,Z,Z,Z]
]
private lemma sGridOK_21 : checkSGrid primeBlocks 21504 sGrid_21 = true := by decide +kernel
private def sGrid_22 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,S 4 [225,11297],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [305,8313],Z,Z,Z,Z,Z,S 4 [249,10105],S 4 [617,3721],Z,S 8 [65,233,609],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 24 [9,18,57,89],Z,Z,Z,Z,Z,Z,Z,S 4 [281,9041],Z,Z,S 8 [9,41,6825],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1073,1865],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [537,5145],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,6185],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,89,1105],S 4 [241,10465],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [601,3969],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [2,9,17,561],Z,Z,Z,Z,Z],
  [Z,Z,Z,S 8 [105,209,577],Z,Z,Z,Z,Z,Z,S 4 [753,2657],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [265,9737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [841,2233],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,145,1113],Z,Z,Z,Z,Z,S 4 [105,16993],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [225,11377],Z,Z,Z,Z,Z,Z],
  [Z,S 4 [241,10513],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,41,6865],S 4 [209,13153],Z,Z,Z,Z,Z,Z,S 4 [529,5785],Z,Z,Z,Z],
  [Z,S 4 [545,4857],Z,Z,Z,Z,Z,S 8 [145,233,337],Z,S 8 [9,17,10945],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [34,4993],Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [41,57,2801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,19673],Z,Z,S 4 [1345,1369],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,6249],Z,Z,Z,Z,S 4 [1209,1673],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [177,225,305],Z,Z,S 4 [209,13161],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [809,2329],Z,Z,S 4 [241,10561],Z,Z,Z,Z,Z,S 8 [17,57,4481],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,9961],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [369,6849],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,7737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,19705],Z,Z],
  [Z,Z,S 6 [42,3649],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1233,1593],Z,Z,Z,Z,Z,S 8 [17,41,5921],S 8 [9,49,5657],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,41,89,337],Z,Z,S 8 [17,81,3401],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [281,9337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,577,673],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,10025],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [793,2377],Z,S 4 [1281,1561],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1025,2097],Z,Z,S 4 [649,3281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,121,2777],S 4 [1097,1881],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [9,82,225],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [49,19769],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,177,1121],Z,S 4 [777,2409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [9,25,8969],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,7433],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [249,10385],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,81,2793],S 4 [177,14417],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 6 [10,12809],Z,Z,Z,S 4 [2,25,2561],S 4 [209,13377],S 4 [593,4345],Z,Z,Z,Z,Z,Z,Z,S 8 [41,121,1537],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,9929],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [873,2217],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [697,3137],Z,Z,Z,S 4 [665,3241],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,7849],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,57,2337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [1161,1769],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1033,2081],Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_22 : checkSGrid primeBlocks 22528 sGrid_22 = true := by decide +kernel
private def sGrid_23 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,S 8 [17,49,4921],S 4 [785,2417],Z,Z,Z,S 4 [81,18257],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1057,2049],Z,Z,S 4 [361,7041],Z,Z,Z,Z],
  [Z,Z,Z,S 8 [25,265,889],Z,Z,Z,Z,Z,Z,S 8 [9,34,41,57],S 4 [545,4985],Z,Z,Z,S 4 [601,4217],Z,Z,Z,Z,Z,S 8 [9,89,3785],Z,S 4 [81,18265],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 4 [1249,1617],Z,Z,Z,Z,S 4 [377,6857],Z,Z,Z,Z,Z,Z,Z,S 4 [257,10265],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,145,721],S 4 [49,19817],Z],
  [Z,Z,S 8 [17,81,3457],Z,Z,S 8 [177,249,281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [65,105,1201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,81,4121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,49,65,353],S 4 [841,2289],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1137,1801],Z,S 8 [25,241,1073],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [18,177,265],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,521,649],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,9,3681],Z,Z,Z,S 4 [689,3169],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [65,19001],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [11,1713],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [849,2281],Z,Z,Z,S 4 [41,20729],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [2,41,1913],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [577,4713],Z,Z,Z,Z,S 2 [34,5281],Z,Z,Z,Z,Z,S 8 [25,145,1705],Z,Z,Z,Z,Z,Z],
  [S 8 [9,545,713],S 4 [1113,1833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,17,3217],Z,Z,Z,Z,Z,S 8 [49,81,1785],Z,Z,S 4 [57,19601],Z,Z],
  [Z,Z,Z,Z,S 4 [513,6705],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,89,1625],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,98,145],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29185],Z,Z,Z,Z,S 4 [601,4265],Z,Z,Z],
  [S 4 [617,3897],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [25,81,105,121],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [217,12337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,65,4737],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [305,8833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,89,2105],Z,Z,S 2 [29193],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,7449],Z,Z,Z,Z,Z],
  [S 8 [41,209,1081],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,7721],Z,Z],
  [S 4 [801,2433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [561,4905],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [34,105,225],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,9,3745],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,105,3209],Z,Z,S 8 [17,529,721],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [17,377,785],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,7505],S 4 [1177,1809],S 4 [2,49,1657],Z,Z,Z,Z,S 4 [105,17241],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,105,1329],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [41,145,1345],Z,Z,Z,Z,Z,Z,S 8 [17,601,609],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [81,18505],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_23 : checkSGrid primeBlocks 23552 sGrid_23 = true := by decide +kernel
private def sGrid_24 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,385,889],S 4 [633,3841],Z,Z,Z,Z,Z,Z,S 8 [65,89,1369],Z,Z,Z,Z,Z,Z,Z,S 4 [905,2225],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1281,1633],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [9,145,2593],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,225,281],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [769,2705],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [57,19761],Z,Z,Z,Z,Z,Z,Z,S 8 [25,81,2897],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [145,16097],Z],
  [S 4 [1073,2113],Z,S 8 [57,361,553],Z,Z,Z,S 4 [641,3777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,17,41,825],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [25,57,3873],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [105,281,521],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [241,11329],Z,Z,Z,Z,Z,Z,S 4 [1137,1873],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [41,49,122],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,89,1201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [529,6289],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1321,1569],Z,Z,Z,Z,Z,S 4 [609,4185],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [753,2841],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [817,2577],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [2,25,41,249],S 16 [17,49,145,177],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,105,2273],Z,S 8 [121,281,361],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,209,833],Z,Z,Z,Z,Z,Z,S 4 [257,10769],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 12 [17,42,593],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1065,2153],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [41,89,2201],Z,Z,Z,Z,Z,Z,S 4 [265,10529],Z,Z,Z,Z,S 4 [2,17,3313],Z,S 4 [281,9977],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [18,217,225],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,49,57,529],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1081,2145],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [41,105,1745],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [58,2345],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [225,12401],Z,Z,Z,Z,Z,Z,Z,S 8 [9,121,2945],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,13481],Z,Z,Z,Z,Z,Z,S 4 [545,5337],Z,Z,Z,Z,Z,Z,Z,S 4 [1097,2137],S 4 [377,7273],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,89,1697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 8 [9,145,2633],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [577,4929],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_24 : checkSGrid primeBlocks 24576 sGrid_24 = true := by decide +kernel
private def sGrid_25 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,S 4 [9,23041],Z,Z,Z,Z,Z,S 8 [19,1225],S 6 [106,809],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [65,81,1601],Z,Z,Z],
  [S 4 [353,7865],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,89,105,177],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,25,1289]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 8 [105,305,377],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,281,537],Z,Z,Z,Z,Z,Z,Z,Z,S 4 [777,2713],Z,Z,Z,Z,Z,S 6 [10,13601],Z,S 4 [849,2385],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1361,1545],S 4 [545,5393],Z,S 4 [233,11657],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,41,5249],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [1385,1409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [29201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [57,19969],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [257,10929],Z],
  [Z,Z,Z,Z,Z,S 8 [17,265,1233],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [10,49,817],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1193,1857],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [609,4313],S 8 [49,377,577],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,145,833]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,65,3409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [353,7969],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [785,2737],Z,S 8 [17,233,1345],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,537,633],S 4 [1137,2049],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,89,4169],Z,Z,S 4 [2,41,2177],Z,Z,Z,Z,S 16 [17,49,57,385],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,121,2689],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,41,5289]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,241,1153],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [1377,1553],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [81,394],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 16 [41,65,89,145],Z,Z,Z,Z],
  [Z,Z,S 4 [281,10321],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,553,737],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,177,1833],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [41,21169],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [34,5729],Z,Z,S 4 [609,4361],Z,S 4 [2,9,3961],S 8 [49,81,1913],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,17,3433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [57,257,681],Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,545,617],Z,Z,Z,S 4 [337,8337],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [17,57,162],Z,Z,S 8 [49,521,561],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_25 : checkSGrid primeBlocks 25600 sGrid_25 = true := by decide +kernel
private def sGrid_26 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [249,11505],Z,Z,Z,Z,Z,S 4 [1337,1633],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 12 [10,57,777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1145,2057],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1033,2289],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [713,3233],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [249,11545],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [34,5777],Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [1121,2105],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [881,2393],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [337,8465],Z,Z,Z,Z,Z,Z,S 8 [17,225,1537],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [705,3377],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,305,1273],Z,Z,Z,Z,S 8 [89,209,665],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 2 [29209],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [217,13425],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [10,14177],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_26 : checkSGrid primeBlocks 26624 sGrid_26 = true := by decide +kernel
private def sGrid_27 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1329,1665],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,11361],Z,S 8 [49,217,801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [833,2721],Z,S 4 [881,2569],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [34,5937],Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,121,2809],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,105,2441],Z,Z,Z],
  [Z,Z,Z,S 4 [377,7881],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,9081],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [66,1881],Z,Z,Z,S 24 [9,18,41,145],Z,Z,Z,S 4 [225,13345],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,81,1337],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,10537],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,25,9281],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,25,2905],Z,Z,Z,Z,Z,S 4 [241,12497],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [545,5873],Z,Z,Z],
  [S 4 [569,5513],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [393,7801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,S 4 [1273,1785],Z,Z,Z,S 8 [17,57,5481],Z,Z,Z,Z,Z,Z,Z,S 4 [697,3697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_27 : checkSGrid primeBlocks 27648 sGrid_27 = true := by decide +kernel
private def sGrid_28 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [785,2881],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [65,19625],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,8721],Z,Z],
  [Z,Z,S 2 [121,322],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [577,5457],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,89,3145],Z,Z,Z,Z,Z,Z,S 8 [9,145,2873],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,6481],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [217,14033],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 2 [74,1673],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [393,7953],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [337,9033],Z,S 4 [281,11273],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [817,2857],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [17,66,305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,7873],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [393,7993],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [689,3801],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [361,8553],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [249,12513],S 4 [41,49,138],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 12 [26,57,569],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,145,1297],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [9,41,8521],S 4 [257,12153],Z,Z,S 8 [57,81,2089],Z,Z,Z,Z,Z,Z,S 8 [9,377,1161],Z,Z,Z,Z,Z,S 4 [1369,1697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_28 : checkSGrid primeBlocks 28672 sGrid_28 = true := by decide +kernel
private def sGrid_29 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,7785],Z,Z,Z,Z,S 4 [1377,1681],Z,Z,S 4 [681,3857],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [281,11353],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 4 [1049,2409],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [585,5489],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,7929],Z,S 4 [49,20697]],
  [Z,Z,Z,Z,Z,Z,S 4 [257,12169],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 8 [57,89,1873],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,145,2929],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [529,7305],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [9,42,673]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 8 [17,209,1865],Z,Z,Z,Z,Z,S 2 [29217],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1153,2257],Z,Z,Z,Z,Z,Z],
  [S 4 [1097,2369],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [521,7841],Z,Z,Z,Z,Z,Z,S 16 [9,19,233],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [537,6473],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,49,4857],Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 16 [9,65,105,241],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [801,2953],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [42,4649],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,561,577],Z],
  [Z,Z,Z,Z,Z,Z,S 8 [9,385,1169],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,11137],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [50,3153],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,393,513],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [545,6329],Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_29 : checkSGrid primeBlocks 29696 sGrid_29 = true := by decide +kernel
private def sGrid_30 : List (List SEntry) := [
  [Z,Z,Z,Z,S 8 [41,57,3617],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [865,2777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [529,7457],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1081,2433],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,217,1161],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 6 [42,4713],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1345,1777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,12425],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1097,2425],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,13457]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,65,2609],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,561,801],S 8 [49,241,785],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [385,8537],Z,S 8 [9,17,14009],Z,Z,Z],
  [Z,Z,S 4 [1273,1913],Z,Z,Z,Z,Z,S 8 [49,57,3089],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,353,1233],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_30 : checkSGrid primeBlocks 30720 sGrid_30 = true := by decide +kernel
private def sGrid_31 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 8 [41,145,1697],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [57,105,1681],Z,Z,S 4 [1065,2601],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,41,2577],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,S 4 [1553,1665],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1177,2313],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [81,257,641],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [665,4281],S 18 [18,42,81],S 8 [25,177,1745],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [58,2865],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,S 4 [601,5417],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,25,11777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,7201],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [849,2905],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [41,74,177],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [57,361,617],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,121,1905],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1577,1657],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [753,3593],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_31 : checkSGrid primeBlocks 31744 sGrid_31 = true := by decide +kernel
private def sGrid_32 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [897,2841],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [353,9745],Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1065,2673],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,217,673],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [377,9017],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,13009],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,65,3273],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [265,13049],Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,S 8 [65,89,1777],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [25,209,1673],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [577,6297],Z,S 8 [57,377,609],Z,Z,Z,Z,Z,Z,Z,S 4 [833,3145],Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [1617,1649],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [513,8793],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,14097],Z,Z,Z,Z,Z],
  [Z,Z,S 4 [849,3081],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [9,57,7337],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 8 [9,241,1849],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_32 : checkSGrid primeBlocks 32768 sGrid_32 = true := by decide +kernel
private def sGrid_33 : List (List SEntry) := [
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,89,3457],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,S 4 [353,9945],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [241,14089],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 6 [58,3113],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1033,2817],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,S 4 [233,14345],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 12 [17,57,178],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [241,14161],Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [1417,1753]],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [25,121,2697],Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,S 4 [2,49,2233],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [S 4 [81,19753],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [233,14449],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [17,337,1217],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,S 8 [9,177,2753],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [41,209,1321],Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 8 [49,121,1705],Z,Z,Z,Z,Z,Z,Z,S 8 [17,377,1137],Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,S 4 [393,9265],Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z],
  [Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z,Z]
]
private lemma sGridOK_33 : checkSGrid primeBlocks 33792 sGrid_33 = true := by decide +kernel

private def sGrids : List (List (List SEntry)) := [sGrid_0, sGrid_1, sGrid_2, sGrid_3, sGrid_4, sGrid_5, sGrid_6, sGrid_7, sGrid_8, sGrid_9, sGrid_10, sGrid_11, sGrid_12, sGrid_13, sGrid_14, sGrid_15, sGrid_16, sGrid_17, sGrid_18, sGrid_19, sGrid_20, sGrid_21, sGrid_22, sGrid_23, sGrid_24, sGrid_25, sGrid_26, sGrid_27, sGrid_28, sGrid_29, sGrid_30, sGrid_31, sGrid_32, sGrid_33]
private lemma sGrids_sound : ∀ s, slotScore (getSEntry sGrids s) ≤ R (120 * s + 43) := by
  refine getSEntry_sound sGrids (by simp [sGrids]) ?_
  intro a ha b c
  interval_cases a
  · change slotScore ((sGrid_0.getD b []).getD c none) ≤ R (120 * (1024 * 0 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_0 0 b c sGridOK_0
  · change slotScore ((sGrid_1.getD b []).getD c none) ≤ R (120 * (1024 * 1 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_1 1024 b c sGridOK_1
  · change slotScore ((sGrid_2.getD b []).getD c none) ≤ R (120 * (1024 * 2 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_2 2048 b c sGridOK_2
  · change slotScore ((sGrid_3.getD b []).getD c none) ≤ R (120 * (1024 * 3 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_3 3072 b c sGridOK_3
  · change slotScore ((sGrid_4.getD b []).getD c none) ≤ R (120 * (1024 * 4 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_4 4096 b c sGridOK_4
  · change slotScore ((sGrid_5.getD b []).getD c none) ≤ R (120 * (1024 * 5 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_5 5120 b c sGridOK_5
  · change slotScore ((sGrid_6.getD b []).getD c none) ≤ R (120 * (1024 * 6 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_6 6144 b c sGridOK_6
  · change slotScore ((sGrid_7.getD b []).getD c none) ≤ R (120 * (1024 * 7 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_7 7168 b c sGridOK_7
  · change slotScore ((sGrid_8.getD b []).getD c none) ≤ R (120 * (1024 * 8 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_8 8192 b c sGridOK_8
  · change slotScore ((sGrid_9.getD b []).getD c none) ≤ R (120 * (1024 * 9 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_9 9216 b c sGridOK_9
  · change slotScore ((sGrid_10.getD b []).getD c none) ≤ R (120 * (1024 * 10 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_10 10240 b c sGridOK_10
  · change slotScore ((sGrid_11.getD b []).getD c none) ≤ R (120 * (1024 * 11 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_11 11264 b c sGridOK_11
  · change slotScore ((sGrid_12.getD b []).getD c none) ≤ R (120 * (1024 * 12 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_12 12288 b c sGridOK_12
  · change slotScore ((sGrid_13.getD b []).getD c none) ≤ R (120 * (1024 * 13 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_13 13312 b c sGridOK_13
  · change slotScore ((sGrid_14.getD b []).getD c none) ≤ R (120 * (1024 * 14 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_14 14336 b c sGridOK_14
  · change slotScore ((sGrid_15.getD b []).getD c none) ≤ R (120 * (1024 * 15 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_15 15360 b c sGridOK_15
  · change slotScore ((sGrid_16.getD b []).getD c none) ≤ R (120 * (1024 * 16 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_16 16384 b c sGridOK_16
  · change slotScore ((sGrid_17.getD b []).getD c none) ≤ R (120 * (1024 * 17 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_17 17408 b c sGridOK_17
  · change slotScore ((sGrid_18.getD b []).getD c none) ≤ R (120 * (1024 * 18 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_18 18432 b c sGridOK_18
  · change slotScore ((sGrid_19.getD b []).getD c none) ≤ R (120 * (1024 * 19 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_19 19456 b c sGridOK_19
  · change slotScore ((sGrid_20.getD b []).getD c none) ≤ R (120 * (1024 * 20 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_20 20480 b c sGridOK_20
  · change slotScore ((sGrid_21.getD b []).getD c none) ≤ R (120 * (1024 * 21 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_21 21504 b c sGridOK_21
  · change slotScore ((sGrid_22.getD b []).getD c none) ≤ R (120 * (1024 * 22 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_22 22528 b c sGridOK_22
  · change slotScore ((sGrid_23.getD b []).getD c none) ≤ R (120 * (1024 * 23 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_23 23552 b c sGridOK_23
  · change slotScore ((sGrid_24.getD b []).getD c none) ≤ R (120 * (1024 * 24 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_24 24576 b c sGridOK_24
  · change slotScore ((sGrid_25.getD b []).getD c none) ≤ R (120 * (1024 * 25 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_25 25600 b c sGridOK_25
  · change slotScore ((sGrid_26.getD b []).getD c none) ≤ R (120 * (1024 * 26 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_26 26624 b c sGridOK_26
  · change slotScore ((sGrid_27.getD b []).getD c none) ≤ R (120 * (1024 * 27 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_27 27648 b c sGridOK_27
  · change slotScore ((sGrid_28.getD b []).getD c none) ≤ R (120 * (1024 * 28 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_28 28672 b c sGridOK_28
  · change slotScore ((sGrid_29.getD b []).getD c none) ≤ R (120 * (1024 * 29 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_29 29696 b c sGridOK_29
  · change slotScore ((sGrid_30.getD b []).getD c none) ≤ R (120 * (1024 * 30 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_30 30720 b c sGridOK_30
  · change slotScore ((sGrid_31.getD b []).getD c none) ≤ R (120 * (1024 * 31 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_31 31744 b c sGridOK_31
  · change slotScore ((sGrid_32.getD b []).getD c none) ≤ R (120 * (1024 * 32 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_32 32768 b c sGridOK_32
  · change slotScore ((sGrid_33.getD b []).getD c none) ≤ R (120 * (1024 * 33 + 32 * b + c) + 43)
    exact checkSGrid_sound primeBlocks primeBlocks_prime sGrid_33 33792 b c sGridOK_33

private def nBlk_0 : List ℕ := [0,32,1,0,32,0,1,1,0,1,0,0,0,1,0,1,2,48,1,0,1,0,49,32,2,0,2,2,1,0,48,1,0,48,49,32,32,32,2,1,0,1,0,2,32,2,32,48,49,2,32,2,2,1,0,49,32,48,1,0,1,0,49,32,1,0,1,0,0,49,2,48,2,32,32,1,0,2,48,49,2,0,2,3,49,1,0,1,0,2,66,3,1,0,3,1,0,3,0,3,32,3,1,0,3,0,1,0,3,0,2,2,3,49,48,2,3,2,3,2,0,32,3,0,32,1,3,0,2,64,3,0,1,0,1,0,2,65,3,3,3,1,2,1,0,2,49,3,2,32,64,1,0,49,48,3,2,1,0,2,3,0,2,1,0,3,2,66,3,2,32,1,0,2,1,0,32,1,0,1,0,1,0,2,1,0,65,2,1,0,49,2,49,0,2,2,1,0,1,0]
private lemma nOK_0 : checkNBlk sGrids 0 nBlk_0 = true := by decide +kernel
private lemma nLen_0 : nBlk_0.length = 200 := by rfl
private def nBlk_1 : List ℕ := [0,3,1,0,2,2,1,0,3,49,1,0,2,2,3,48,3,32,1,1,0,3,3,48,65,2,0,1,0,0,2,32,64,2,2,1,0,3,2,3,1,0,3,66,2,1,0,2,1,0,0,1,0,1,0,32,2,82,81,3,4,0,4,3,2,81,2,4,32,4,3,4,0,2,4,1,0,4,3,4,0,1,0,3,3,2,2,2,1,0,65,32,4,3,1,0,1,0,32,3,1,1,0,0,4,48,4,3,49,32,32,2,4,3,2,4,32,1,4,1,0,1,0,4,2,3,4,0,2,1,0,0,4,1,80,4,3,4,3,1,0,0,3,1,0,0,2,3,2,2,1,0,48,1,0,48,3,2,2,4,4,4,0,1,4,0,1,2,80,2,4,2,2,1,0,3,4,2,2,1,0,4,1,0,1,0,1,1,0,4,2,4,3,1,0,49,64,3,1,0]
private lemma nOK_1 : checkNBlk sGrids 200 nBlk_1 = true := by decide +kernel
private lemma nLen_1 : nBlk_1.length = 200 := by rfl
private def nBlk_2 : List ℕ := [4,2,3,2,64,1,0,2,80,1,4,48,2,4,2,2,1,0,1,0,3,2,1,4,3,4,81,1,0,1,4,0,4,1,4,3,1,3,1,0,2,4,3,2,3,0,3,4,81,3,0,4,4,2,3,1,0,2,4,0,4,3,2,83,2,2,4,3,1,0,4,2,1,0,48,4,4,1,0,3,4,3,1,4,0,2,1,3,4,2,3,4,0,3,0,48,4,0,3,0,2,3,2,1,1,0,80,2,4,2,3,2,3,32,2,1,0,1,0,2,2,64,1,0,1,0,1,0,2,1,0,83,2,0,1,0,3,64,1,3,4,1,0,65,2,3,2,1,0,0,4,3,2,4,4,2,3,32,2,1,0,1,0,2,3,48,2,1,0,0,1,0,2,1,0,2,1,2,1,0,49,1,0,64,4,3,4,1,0,49,1,0,1,0,81,80,4,1,3,2]
private lemma nOK_2 : checkNBlk sGrids 400 nBlk_2 = true := by decide +kernel
private lemma nLen_2 : nBlk_2.length = 200 := by rfl
private def nBlk_3 : List ℕ := [2,2,1,0,2,3,80,3,82,3,2,2,4,4,1,4,1,0,32,1,0,2,3,65,1,1,5,3,5,2,5,2,2,3,4,3,5,0,2,5,2,3,4,2,1,0,1,0,0,5,2,3,5,5,4,3,0,5,3,5,98,5,1,2,4,1,5,98,1,0,2,3,2,32,2,5,3,5,1,0,5,2,3,3,3,1,0,1,0,1,0,2,2,3,5,48,1,0,2,3,2,80,1,0,4,5,2,1,0,5,2,64,4,1,0,1,0,5,65,2,2,1,0,2,100,1,0,5,3,3,5,1,0,4,5,1,0,1,1,0,5,2,3,1,0,80,1,0,2,2,5,1,0,3,2,4,1,0,2,5,3,3,1,1,0,0,3,4,5,1,0,5,48,5,0,4,3,4,5,1,2,64,5,66,4,2,2,3,4,4,3,81,5,2,2,1,0,1,2,4]
private lemma nOK_3 : checkNBlk sGrids 600 nBlk_3 = true := by decide +kernel
private lemma nLen_3 : nBlk_3.length = 200 := by rfl
private def nBlk_4 : List ℕ := [2,4,0,0,5,5,4,2,1,0,0,3,5,1,0,1,0,3,2,4,3,5,1,0,2,5,2,5,3,3,1,2,4,1,0,5,4,1,0,3,0,1,0,4,4,4,1,0,5,81,32,1,2,3,5,2,1,4,3,5,5,0,3,97,3,4,5,1,0,80,1,0,3,5,2,3,4,2,4,3,5,3,2,4,2,2,4,3,2,1,4,1,0,0,2,81,5,1,0,1,1,0,1,5,2,48,2,4,3,1,0,1,0,3,0,4,3,5,2,1,0,1,0,5,32,1,0,2,0,2,5,4,3,1,0,65,3,5,1,0,2,49,1,0,1,0,2,5,1,0,3,1,2,0,49,1,0,32,5,5,0,1,0,3,3,3,5,1,0,5,3,100,49,2,3,2,3,4,2,5,32,3,2,82,4,3,4,4,1,0,1,4,2,1,3,4,1,4,0,4]
private lemma nOK_4 : checkNBlk sGrids 800 nBlk_4 = true := by decide +kernel
private lemma nLen_4 : nBlk_4.length = 200 := by rfl
private def nBlk_5 : List ℕ := [49,2,64,5,5,4,5,3,4,5,1,3,1,0,3,2,1,0,4,3,3,5,4,0,2,1,4,3,4,2,4,0,5,0,2,4,80,3,2,2,3,2,5,1,1,0,2,32,3,4,5,3,5,3,1,0,1,0,3,2,4,1,0,4,5,3,5,49,5,0,5,4,5,5,1,0,2,5,4,5,5,2,3,2,2,2,4,1,0,49,3,1,0,80,1,0,4,2,1,1,0,0,2,4,81,2,3,1,0,4,4,5,1,0,5,96,2,5,2,4,5,0,1,2,32,64,5,3,4,0,2,1,0,1,0,66,49,4,1,0,4,1,4,4,2,1,0,4,5,2,2,4,3,5,0,2,5,2,65,1,0,3,1,0,1,5,3,5,4,5,3,2,3,4,3,5,2,4,0,66,3,4,2,3,5,1,1,0,5,5,4,1,2,3,4,0,4,3,5,2]
private lemma nOK_5 : checkNBlk sGrids 1000 nBlk_5 = true := by decide +kernel
private lemma nLen_5 : nBlk_5.length = 200 := by rfl
private def nBlk_6 : List ℕ := [5,3,5,3,4,3,48,1,0,2,3,5,5,5,1,0,3,2,98,1,0,3,0,4,3,0,2,2,4,4,66,2,1,0,32,2,3,2,5,2,0,1,4,0,5,2,1,0,2,3,1,0,1,0,1,0,65,64,2,2,1,0,2,1,0,4,2,5,2,5,2,3,4,1,0,2,1,1,0,99,5,1,0,1,0,1,0,5,5,2,1,0,4,3,3,5,6,0,115,6,5,1,5,3,1,0,4,5,4,97,5,6,3,5,2,3,6,3,2,6,6,5,3,6,6,6,3,4,4,1,6,5,5,6,0,4,2,3,4,2,1,1,0,2,6,4,6,6,4,5,2,1,0,5,6,0,3,83,1,2,2,112,5,5,1,3,0,6,2,3,5,3,4,6,1,0,0,2,4,3,2,6,2,1,0,65,6,2,80,5,4,2,1,0,6,1,0,1,0,0]
private lemma nOK_6 : checkNBlk sGrids 1200 nBlk_6 = true := by decide +kernel
private lemma nLen_6 : nBlk_6.length = 200 := by rfl
private def nBlk_7 : List ℕ := [6,4,1,0,3,96,1,0,2,5,3,4,64,2,5,4,6,3,0,4,3,2,82,1,6,3,6,4,1,6,2,5,6,4,2,4,1,0,2,4,3,4,4,6,2,1,0,3,4,1,0,1,0,1,0,5,6,2,5,1,0,3,3,2,5,32,4,3,2,2,6,2,1,0,3,2,6,48,1,0,4,3,2,6,1,0,4,0,6,4,1,0,4,5,1,4,5,1,0,6,1,0,6,3,1,2,0,5,5,117,3,6,2,3,0,6,1,4,1,5,1,0,4,3,0,4,2,1,0,5,6,80,2,5,4,6,4,4,4,2,6,1,0,0,4,2,2,1,0,5,3,6,5,3,1,0,2,4,4,5,6,1,0,5,0,3,5,4,2,4,112,4,0,2,5,2,3,6,2,3,4,4,1,1,0,5,3,100,2,6,1,0,4,1,0,5,5,66,6,2]
private lemma nOK_7 : checkNBlk sGrids 1400 nBlk_7 = true := by decide +kernel
private lemma nLen_7 : nBlk_7.length = 200 := by rfl
private def nBlk_8 : List ℕ := [1,0,5,1,0,1,0,4,3,97,3,5,6,4,3,2,3,3,2,5,2,3,3,3,3,5,48,1,0,4,2,0,6,1,0,4,4,2,4,6,5,2,6,97,6,1,0,48,5,4,64,2,6,5,5,3,1,0,3,2,0,3,6,0,3,83,1,6,5,4,3,4,5,6,1,2,4,2,3,2,5,2,4,0,4,48,2,6,2,0,1,0,3,0,1,0,1,0,0,2,3,6,0,1,0,5,2,6,0,3,6,3,3,3,6,0,3,5,4,3,2,1,4,2,48,5,2,4,3,2,5,6,3,3,3,1,0,3,1,0,32,1,0,5,1,0,3,1,0,3,6,0,32,6,117,3,3,2,4,0,6,1,2,5,5,2,1,5,6,0,6,3,1,0,2,4,2,1,2,48,1,0,3,4,6,4,5,32,3,1,0,1,0,1,0,4,1,2,2,6]
private lemma nOK_8 : checkNBlk sGrids 1600 nBlk_8 = true := by decide +kernel
private lemma nLen_8 : nBlk_8.length = 200 := by rfl
private def nBlk_9 : List ℕ := [4,5,2,4,3,6,4,2,1,0,3,2,1,6,0,0,5,6,5,6,2,2,1,0,3,0,1,0,6,1,0,3,2,4,98,1,6,0,0,3,6,0,113,6,3,1,3,6,0,5,32,3,0,2,3,4,5,3,2,3,4,1,1,0,6,3,4,0,1,0,5,5,2,1,0,2,3,4,2,4,3,5,3,116,1,0,2,1,4,2,1,0,0,3,0,0,2,3,4,6,5,4,4,81,1,0,3,3,6,2,6,2,0,0,3,4,2,4,4,1,0,4,2,100,1,0,1,0,4,6,2,1,0,3,6,4,64,1,0,1,0,2,6,4,48,1,0,5,5,64,3,5,6,3,4,1,1,0,2,5,1,0,2,0,4,4,6,5,3,1,5,4,2,1,0,3,6,1,0,2,4,3,5,0,6,6,1,5,4,3,5,5,6,0,5,0,5,0,2,3]
private lemma nOK_9 : checkNBlk sGrids 1800 nBlk_9 = true := by decide +kernel
private lemma nLen_9 : nBlk_9.length = 200 := by rfl
private def nBlk_10 : List ℕ := [48,5,3,4,5,6,32,2,3,4,4,1,0,1,0,2,6,4,5,6,1,0,4,2,6,5,3,116,3,113,1,0,0,1,0,2,96,6,5,0,2,4,4,2,5,5,2,3,1,4,1,0,3,66,3,1,0,5,6,0,113,1,0,3,2,5,4,2,32,1,0,5,4,2,4,6,3,3,6,1,0,6,1,0,5,3,6,5,1,0,3,2,3,2,4,5,3,5,4,4,5,3,2,3,6,4,2,3,1,0,3,0,4,6,5,6,2,2,3,2,1,1,0,82,2,6,4,5,6,3,6,1,6,0,1,0,4,6,2,3,3,5,2,1,0,6,3,5,6,4,2,2,4,1,5,3,1,1,0,5,3,2,4,6,6,1,0,0,2,6,5,6,2,5,0,2,1,0,3,6,99,1,5,1,0,3,5,1,0,3,1,0,3,6,2,6,4,3,1,0]
private lemma nOK_10 : checkNBlk sGrids 2000 nBlk_10 = true := by decide +kernel
private lemma nLen_10 : nBlk_10.length = 200 := by rfl
private def nBlk_11 : List ℕ := [5,5,4,83,6,2,5,5,32,1,0,5,3,0,98,3,3,3,4,6,1,0,5,6,3,4,1,0,2,5,6,5,113,32,2,1,0,0,2,4,6,3,6,1,0,82,4,3,5,3,4,6,0,1,0,0,6,2,1,0,5,3,2,2,1,6,0,49,48,5,0,2,1,0,3,2,49,1,0,0,3,2,2,5,112,5,1,3,6,2,5,0,1,0,3,1,1,0,0,5,1,3,4,5,1,0,6,3,3,2,5,3,2,5,2,5,4,6,1,0,4,1,0,5,3,0,2,1,4,1,0,0,4,5,6,4,4,3,5,4,2,1,0,2,5,2,3,5,2,6,0,4,2,1,1,0,4,6,5,4,1,0,6,4,0,4,2,1,0,6,4,3,5,4,1,0,2,3,5,3,5,1,0,0,4,5,4,4,0,2,115,1,0,3,4,2,6,0,6,3]
private lemma nOK_11 : checkNBlk sGrids 2200 nBlk_11 = true := by decide +kernel
private lemma nLen_11 : nBlk_11.length = 200 := by rfl
private def nBlk_12 : List ℕ := [3,6,5,6,1,0,2,4,0,5,1,0,7,4,3,7,2,1,6,7,5,5,0,2,5,7,4,2,6,1,0,5,0,7,4,6,7,48,7,5,4,5,1,0,3,7,0,7,7,4,7,5,6,4,6,5,4,7,6,1,0,7,82,3,4,2,4,2,7,4,5,7,4,1,0,6,5,3,2,2,1,0,1,4,5,6,2,6,5,6,2,3,3,1,1,0,4,64,5,5,7,1,0,3,7,1,0,5,97,2,4,7,83,6,3,2,6,7,5,65,6,7,6,4,1,0,3,6,4,2,6,3,82,1,3,3,2,7,3,4,3,6,4,1,7,3,7,6,3,7,113,4,0,6,6,4,2,1,0,3,2,6,3,7,6,2,116,7,2,3,5,1,0,0,7,4,2,0,48,2,4,5,3,1,0,6,7,6,3,3,1,2,0,7,1,0,2,4,7,2]
private lemma nOK_12 : checkNBlk sGrids 2400 nBlk_12 = true := by decide +kernel
private lemma nLen_12 : nBlk_12.length = 200 := by rfl
private def nBlk_13 : List ℕ := [4,3,5,2,7,2,1,0,4,3,2,1,0,2,1,0,0,4,1,0,1,0,7,5,7,1,0,2,1,0,5,3,7,5,2,7,6,5,4,3,7,3,1,0,3,2,6,2,6,1,0,7,4,2,4,5,6,48,3,4,1,7,1,0,0,3,2,6,1,0,0,3,4,7,2,6,5,0,6,4,2,1,0,134,4,3,5,5,6,1,0,3,4,2,2,7,2,97,3,1,7,98,4,3,2,6,2,4,5,2,0,1,0,4,3,3,4,3,6,1,0,1,0,2,1,0,3,4,0,5,3,98,6,7,113,7,2,6,1,0,7,4,64,2,6,7,6,4,6,5,2,1,0,2,4,3,2,5,7,0,0,6,0,2,6,1,0,7,2,7,7,4,7,3,0,3,4,7,1,0,7,0,2,1,0,65,5,3,64,6,4,2,3,4,6,2,5,1,0,5]
private lemma nOK_13 : checkNBlk sGrids 2600 nBlk_13 = true := by decide +kernel
private lemma nLen_13 : nBlk_13.length = 200 := by rfl
private def nBlk_14 : List ℕ := [4,5,7,5,3,4,1,0,7,2,1,0,4,3,2,2,5,7,6,5,2,5,4,1,4,1,0,3,5,3,1,0,0,7,5,1,0,2,2,4,2,4,5,3,6,4,1,3,2,5,5,6,1,4,3,1,0,4,5,3,6,132,6,1,5,7,5,7,4,2,7,3,7,0,7,5,4,3,2,0,4,6,3,4,1,7,0,4,3,0,5,3,2,1,0,6,112,4,6,2,7,5,3,7,4,3,4,1,0,1,0,5,2,5,7,0,3,7,4,2,7,112,3,6,2,3,7,1,0,3,100,7,2,4,1,0,5,1,0,1,0,6,2,7,6,7,3,2,0,6,4,1,0,2,6,96,2,1,0,5,6,115,1,0,7,3,7,2,1,0,2,7,0,4,4,3,7,5,7,7,3,2,1,0,2,3,0,2,5,2,7,1,4,0,2,3,1,0,117,3]
private lemma nOK_14 : checkNBlk sGrids 2800 nBlk_14 = true := by decide +kernel
private lemma nLen_14 : nBlk_14.length = 200 := by rfl
private def nBlk_15 : List ℕ := [0,5,1,0,6,5,4,4,2,1,0,2,98,7,3,7,4,7,6,0,3,7,2,6,4,4,1,0,3,2,2,1,3,5,0,7,5,1,0,6,2,6,3,3,6,1,0,6,1,0,2,3,7,7,4,1,0,131,3,4,7,0,3,1,2,1,0,5,0,5,1,0,3,5,5,1,0,4,0,1,0,6,2,6,7,2,6,7,6,5,6,7,6,2,1,0,0,2,4,5,1,0,130,7,48,65,5,2,1,0,0,128,1,0,3,7,2,32,4,4,2,4,1,5,0,3,4,2,3,5,4,1,0,6,0,1,0,2,1,0,3,5,1,0,4,0,5,0,3,3,7,5,1,0,128,4,5,3,5,1,5,1,3,130,1,4,6,3,4,4,4,6,4,1,3,1,0,3,7,2,2,3,3,7,5,4,1,5,4,7,2,3,6,5,1,0,6,7,5,3]
private lemma nOK_15 : checkNBlk sGrids 3000 nBlk_15 = true := by decide +kernel
private lemma nLen_15 : nBlk_15.length = 200 := by rfl
private def nBlk_16 : List ℕ := [3,5,6,4,4,1,0,3,7,4,7,4,5,2,2,48,113,1,5,4,3,0,2,7,5,0,1,6,7,1,0,3,7,4,6,5,7,1,0,2,49,7,2,0,4,66,2,1,0,4,7,7,3,5,1,6,2,1,5,4,4,1,0,0,2,2,0,100,6,6,4,1,0,3,7,83,6,5,5,1,0,0,4,7,7,2,1,1,0,2,3,6,7,3,7,2,2,7,1,2,6,3,3,6,2,7,7,5,116,1,5,1,0,113,1,0,2,2,7,3,0,7,7,4,81,6,2,5,4,7,3,1,1,0,5,2,0,66,2,98,3,7,6,3,7,3,4,3,6,5,1,0,3,1,0,2,5,4,2,5,3,7,48,3,1,3,2,2,7,6,1,0,3,1,0,0,5,0,3,7,1,1,0,6,2,6,3,6,7,4,6,7,2,2,3,2,5,4,0,1]
private lemma nOK_16 : checkNBlk sGrids 3200 nBlk_16 = true := by decide +kernel
private lemma nLen_16 : nBlk_16.length = 200 := by rfl
private def nBlk_17 : List ℕ := [0,6,4,5,7,2,3,1,2,4,1,0,2,6,2,5,5,5,7,3,1,0,5,1,0,2,0,1,0,6,7,4,5,0,3,3,4,2,6,7,1,0,4,2,0,3,0,64,7,2,99,2,1,0,5,3,3,3,1,0,0,5,7,5,1,5,1,0,7,5,64,3,7,2,1,4,3,2,6,48,3,6,1,7,2,98,7,0,1,0,1,0,4,0,4,80,4,3,4,1,0,5,6,7,1,0,7,5,131,6,2,7,4,4,1,4,0,6,3,0,6,3,5,2,6,1,0,4,4,4,6,2,3,5,5,1,0,1,6,0,7,6,64,6,7,2,1,0,3,3,6,1,5,4,7,6,4,7,5,3,1,0,6,2,3,5,6,4,2,5,4,4,3,6,6,2,6,3,7,0,3,4,7,1,0,6,2,4,113,7,100,2,3,4,5,6,2,2,7,6]
private lemma nOK_17 : checkNBlk sGrids 3400 nBlk_17 = true := by decide +kernel
private lemma nLen_17 : nBlk_17.length = 200 := by rfl
private def nBlk_18 : List ℕ := [32,1,0,5,4,6,3,0,7,6,2,3,1,0,2,5,6,7,3,5,5,7,4,7,2,5,6,4,1,1,0,7,117,3,0,5,7,2,66,1,0,3,2,3,1,0,4,4,7,6,3,6,7,0,6,7,5,1,0,4,1,0,7,5,1,0,7,3,6,3,66,2,6,3,6,5,2,129,2,6,7,2,2,2,7,3,1,0,4,5,3,1,0,1,0,3,4,1,6,0,3,3,3,6,3,7,7,4,2,6,5,7,5,1,0,2,82,5,4,6,7,1,0,1,0,4,130,6,3,7,1,0,2,2,2,66,5,3,2,0,6,6,3,7,5,6,3,1,0,1,0,32,5,1,0,2,3,5,115,5,2,5,3,5,4,2,6,2,3,2,1,0,4,3,5,1,0,4,6,3,1,0,1,0,1,0,4,6,4,116,7,4,4,2,5,48,2,5,1,0]
private lemma nOK_18 : checkNBlk sGrids 3600 nBlk_18 = true := by decide +kernel
private lemma nLen_18 : nBlk_18.length = 200 := by rfl
private def nBlk_19 : List ℕ := [6,4,3,5,5,6,5,2,1,0,2,1,0,7,5,7,7,1,0,80,4,2,1,0,5,7,0,2,6,7,4,6,3,2,4,1,1,0,6,7,6,2,1,0,2,6,112,65,1,0,6,3,6,1,3,2,1,0,4,1,0,7,2,6,7,2,1,2,7,7,4,3,6,5,6,7,5,6,0,7,1,0,1,0,4,6,2,7,5,7,3,4,128,3,6,5,4,7,5,2,3,1,0,3,4,5,7,6,6,0,4,7,1,6,1,7,2,3,3,2,3,4,6,7,7,4,5,4,2,98,2,1,0,5,1,0,2,0,4,3,3,4,0,1,0,1,7,3,130,4,7,1,0,7,1,7,66,7,2,3,3,3,5,7,64,2,3,3,2,0,6,5,6,1,0,6,3,6,49,6,1,7,2,1,4,2,3,7,7,4,6,132,5,4,4,3,5,1,0,0]
private lemma nOK_19 : checkNBlk sGrids 3800 nBlk_19 = true := by decide +kernel
private lemma nLen_19 : nBlk_19.length = 200 := by rfl
private def nBlk_20 : List ℕ := [1,0,7,5,2,3,7,3,6,3,97,5,2,5,0,128,5,2,4,6,0,0,6,4,2,6,2,1,0,49,64,6,1,7,7,3,6,2,82,1,0,1,0,1,4,3,1,0,6,7,6,2,1,0,5,2,1,0,7,3,2,5,129,4,4,4,3,0,7,6,2,6,7,5,2,1,6,7,2,4,6,7,6,6,5,1,0,4,0,1,0,5,6,1,0,6,3,7,2,1,5,8,3,5,8,4,7,3,2,5,2,64,1,8,0,1,3,8,7,8,6,4,6,8,8,7,6,7,4,5,4,2,4,4,8,5,2,5,3,1,0,1,2,7,8,6,1,0,115,4,2,1,0,7,4,5,7,6,6,3,8,2,112,8,3,6,4,2,7,3,6,2,8,4,2,8,1,0,2,6,8,2,1,0,0,2,1,8,5,6,0,5,6,1,0,5,6,0,3,6]
private lemma nOK_20 : checkNBlk sGrids 4000 nBlk_20 = true := by decide +kernel
private lemma nLen_20 : nBlk_20.length = 200 := by rfl
private def nBlk_21 : List ℕ := [8,5,0,2,1,0,4,3,6,5,1,4,5,66,5,7,7,80,8,3,6,5,7,8,2,7,5,6,8,2,0,8,4,5,2,3,4,5,3,1,0,114,4,1,1,0,7,5,1,1,0,7,2,8,3,6,3,80,6,7,4,3,3,2,4,2,5,4,0,8,5,8,2,1,4,4,5,1,8,0,5,0,7,6,2,150,7,5,7,5,8,4,6,5,6,4,3,5,2,1,0,3,6,2,2,3,8,3,3,7,2,1,0,6,0,6,4,6,8,7,5,2,5,8,3,5,2,8,6,7,3,4,8,6,1,0,1,6,3,5,4,3,8,5,8,2,6,3,3,6,5,8,7,2,4,6,6,7,3,146,1,2,5,2,7,4,7,3,1,5,2,7,2,2,5,6,8,0,1,6,5,8,4,2,5,1,0,1,7,6,0,7,83,7,7,8,2,6,5,6]
private lemma nOK_21 : checkNBlk sGrids 4200 nBlk_21 = true := by decide +kernel
private lemma nLen_21 : nBlk_21.length = 200 := by rfl
private def nBlk_22 : List ℕ := [5,4,6,2,1,0,2,3,8,1,6,5,5,2,3,7,5,8,1,0,3,1,0,8,6,8,6,6,1,0,4,0,7,2,6,3,7,5,1,3,7,4,3,0,3,1,6,1,8,3,4,2,112,4,5,4,6,5,8,4,7,1,0,8,0,8,6,8,7,4,3,5,2,6,4,8,2,3,4,2,2,113,2,3,6,2,7,1,0,5,2,1,0,6,8,7,6,1,0,5,1,0,7,0,2,1,3,2,8,5,7,5,1,0,2,3,8,5,7,1,0,5,1,0,4,8,1,7,115,1,0,0,96,8,5,6,8,6,8,7,3,7,2,5,6,5,8,3,5,4,1,0,1,8,64,3,5,4,0,149,4,7,3,8,4,8,6,6,8,7,4,2,0,6,6,7,3,6,4,8,2,4,8,4,5,8,1,0,6,6,4,6,4,5,2,4,0,3,3,0]
private lemma nOK_22 : checkNBlk sGrids 4400 nBlk_22 = true := by decide +kernel
private lemma nLen_22 : nBlk_22.length = 200 := by rfl
private def nBlk_23 : List ℕ := [3,2,4,3,8,2,4,5,6,5,7,6,2,4,8,7,4,3,132,82,1,0,2,8,32,3,8,1,0,6,3,6,66,8,3,1,0,1,0,4,1,8,8,5,3,4,5,3,5,4,5,7,8,3,8,1,4,8,7,6,7,5,6,2,7,2,4,2,1,0,2,4,80,8,7,3,8,7,1,5,1,0,2,6,5,1,0,6,7,4,5,4,0,5,4,2,5,8,0,3,8,8,5,6,8,1,0,5,4,2,8,0,4,6,1,7,0,3,2,4,5,5,6,0,1,0,6,1,7,8,0,4,3,1,0,3,6,7,4,3,5,6,5,4,2,3,7,5,7,4,1,8,5,3,5,1,3,6,3,1,6,8,0,5,2,3,5,4,3,4,3,6,4,6,0,8,8,3,6,1,4,3,7,6,7,4,3,4,3,2,7,3,97,5,65,8,4,2,8,8]
private lemma nOK_23 : checkNBlk sGrids 4600 nBlk_23 = true := by decide +kernel
private lemma nLen_23 : nBlk_23.length = 200 := by rfl
private def nBlk_24 : List ℕ := [2,4,3,5,2,0,8,114,5,5,2,6,1,0,3,1,0,7,2,1,0,2,65,2,3,1,0,4,5,5,2,3,2,1,0,2,1,0,1,0,4,3,2,65,32,8,2,8,6,0,1,0,0,8,2,8,2,1,0,66,5,1,0,5,3,2,3,5,1,3,5,1,0,49,5,7,6,5,4,8,4,0,8,3,48,2,8,3,2,2,4,5,4,4,3,6,2,8,5,8,1,8,7,4,1,0,2,6,0,7,6,1,0,3,4,4,8,4,3,128,6,1,0,7,3,4,5,7,3,2,6,2,8,7,2,8,97,1,0,8,80,81,3,0,1,0,1,0,2,1,0,7,2,4,5,3,3,4,7,2,3,4,4,1,0,5,6,1,0,6,7,2,2,5,1,0,8,8,2,6,8,3,7,2,5,7,5,0,8,2,8,7,6,1,0,7,7,8,1,0]
private lemma nOK_24 : checkNBlk sGrids 4800 nBlk_24 = true := by decide +kernel
private lemma nLen_24 : nBlk_24.length = 200 := by rfl
private def nBlk_25 : List ℕ := [5,7,6,7,1,0,7,2,5,2,4,6,4,8,81,3,6,4,6,4,2,2,1,0,1,2,5,5,0,6,4,2,1,8,7,1,0,0,130,1,1,0,1,8,7,4,2,7,4,7,5,6,0,3,144,3,1,0,7,4,5,1,4,7,7,3,2,8,5,3,5,4,1,1,0,5,4,2,3,0,2,5,1,0,32,2,6,3,4,3,4,149,3,6,5,1,0,5,5,3,3,0,2,64,7,5,5,6,2,4,4,6,82,8,7,83,4,5,2,8,2,4,3,4,0,2,1,8,3,7,2,8,4,1,0,1,0,3,6,6,1,0,7,2,5,1,0,1,0,8,0,8,2,3,2,5,113,2,1,0,4,80,4,6,5,2,4,5,0,1,0,0,1,0,8,5,8,6,0,1,1,0,6,32,7,3,6,3,2,7,3,0,3,2,3,2,5,4,4,117]
private lemma nOK_25 : checkNBlk sGrids 5000 nBlk_25 = true := by decide +kernel
private lemma nLen_25 : nBlk_25.length = 200 := by rfl
private def nBlk_26 : List ℕ := [8,7,2,0,0,3,5,5,1,0,4,6,8,0,5,5,2,1,0,8,3,8,7,3,7,7,1,0,3,4,6,1,4,1,3,8,4,3,5,4,3,8,8,4,5,8,3,80,6,6,2,3,2,8,7,2,100,2,8,2,4,6,5,3,7,3,0,1,0,32,2,0,1,0,1,0,4,6,8,5,5,6,8,131,3,1,0,5,2,0,0,3,5,7,112,4,8,3,3,2,5,0,2,1,0,2,7,3,1,0,7,2,81,8,1,0,2,1,0,8,1,0,8,4,6,80,1,0,2,5,2,1,0,5,4,3,7,3,7,7,8,3,4,1,8,1,0,6,48,2,2,2,8,4,5,4,2,4,5,8,3,2,2,2,1,0,1,0,4,4,6,1,0,3,5,2,1,4,1,0,3,4,3,7,5,8,7,1,0,4,1,0,8,5,3,4,4,5,8,5]
private lemma nOK_26 : checkNBlk sGrids 5200 nBlk_26 = true := by decide +kernel
private lemma nLen_26 : nBlk_26.length = 200 := by rfl
private def nBlk_27 : List ℕ := [2,6,2,5,3,7,2,3,8,48,2,3,5,1,6,1,0,1,0,4,6,1,0,3,6,2,7,8,5,4,7,5,1,8,6,3,0,4,2,4,1,0,5,6,6,2,8,7,7,5,4,4,1,1,0,151,8,113,96,2,1,0,8,4,4,1,4,4,5,2,3,6,2,3,4,7,2,0,8,2,4,5,5,2,1,0,4,8,0,4,6,1,0,6,8,0,6,130,3,6,2,1,0,1,0,5,4,2,6,3,0,8,8,4,1,1,0,3,8,5,6,2,6,7,4,7,96,3,3,8,3,2,7,4,4,2,4,6,2,8,4,6,7,3,3,6,8,5,3,4,1,0,3,1,8,64,3,8,2,145,32,8,4,2,3,6,5,7,2,7,3,3,7,6,2,4,4,4,1,0,32,64,2,8,4,8,4,7,8,1,0,5,5,2,3,2,100,1,0,3]
private lemma nOK_27 : checkNBlk sGrids 5400 nBlk_27 = true := by decide +kernel
private lemma nLen_27 : nBlk_27.length = 200 := by rfl
private def nBlk_28 : List ℕ := [6,5,8,3,3,5,4,6,1,0,1,0,3,4,3,5,7,2,7,7,49,2,8,6,8,3,3,8,1,0,8,4,1,0,4,2,2,5,3,3,5,3,3,3,5,8,6,7,4,3,1,0,0,116,7,2,8,8,113,2,0,3,7,5,3,5,6,7,2,2,1,0,7,5,1,0,3,2,8,2,6,3,5,1,1,0,145,5,3,4,2,5,1,0,1,0,2,8,8,3,5,7,4,2,2,1,0,2,8,3,7,3,0,7,2,6,7,3,1,0,0,1,1,0,3,2,2,4,2,1,0,5,49,5,4,8,0,3,2,5,2,1,0,4,1,0,2,0,8,7,3,3,3,2,0,1,6,5,3,3,7,1,4,6,2,6,4,100,1,0,8,4,4,2,2,4,2,64,5,1,0,4,5,7,2,8,113,4,3,0,7,1,0,6,64,5,7,4,0,7]
private lemma nOK_28 : checkNBlk sGrids 5600 nBlk_28 = true := by decide +kernel
private lemma nLen_28 : nBlk_28.length = 200 := by rfl
private def nBlk_29 : List ℕ := [4,7,2,8,1,0,3,4,7,5,5,4,6,4,7,2,2,2,7,7,6,8,83,3,8,4,3,100,147,7,1,0,8,6,5,8,4,4,1,7,0,1,6,5,3,8,2,8,5,0,4,4,8,2,2,7,4,5,7,6,3,1,0,0,3,4,0,7,1,0,7,2,1,5,4,7,6,3,8,8,8,32,7,1,0,6,1,0,2,6,112,2,7,4,5,7,6,3,3,3,6,5,3,1,0,0,1,0,5,2,6,1,0,7,8,8,4,6,7,5,7,8,6,7,1,0,7,0,3,7,6,0,5,0,7,4,4,3,2,2,1,3,8,3,5,8,6,4,7,5,3,3,5,1,1,0,3,1,0,5,4,4,2,2,7,133,7,2,5,5,4,8,3,7,4,3,8,1,1,0,6,8,1,0,4,7,3,0,3,1,0,5,5,2,82,5,4,5,1,0]
private lemma nOK_29 : checkNBlk sGrids 5800 nBlk_29 = true := by decide +kernel
private lemma nLen_29 : nBlk_29.length = 200 := by rfl
private def nBlk_30 : List ℕ := [3,7,2,7,3,6,4,6,1,4,80,2,3,7,6,2,2,1,0,8,4,2,7,1,0,3,3,7,6,7,1,0,4,2,8,5,1,0,6,7,2,5,4,7,8,0,7,2,8,3,5,2,1,0,6,1,0,6,2,7,4,8,1,3,5,6,1,0,8,4,7,7,5,1,0,6,7,2,8,0,1,0,49,112,1,5,3,6,4,8,7,2,1,0,6,5,6,113,4,8,6,6,4,7,6,5,1,0,4,5,3,6,7,7,2,8,48,6,7,8,7,0,3,8,8,2,4,7,2,1,0,8,7,4,8,3,3,82,8,6,5,6,5,7,0,3,6,4,1,3,145,4,2,7,6,5,2,4,7,3,7,8,7,6,5,5,1,5,6,5,5,1,0,8,8,2,2,3,4,4,8,3,1,5,3,1,0,2,3,7,1,0,0,5,3,3,3,6,2,8]
private lemma nOK_30 : checkNBlk sGrids 6000 nBlk_30 = true := by decide +kernel
private lemma nLen_30 : nBlk_30.length = 200 := by rfl
private def nBlk_31 : List ℕ := [2,2,1,4,0,5,4,3,5,3,2,7,5,4,2,1,0,3,6,6,7,8,4,6,2,1,0,4,7,1,0,7,8,7,6,3,5,8,8,1,0,7,4,8,3,8,2,6,7,2,8,4,0,2,5,4,0,1,7,2,7,1,0,7,1,0,3,8,1,0,4,5,2,3,7,1,0,3,5,1,7,7,2,3,4,5,5,1,0,6,0,2,113,1,6,5,8,1,0,7,2,3,6,5,7,7,1,0,3,7,8,1,0,4,0,1,0,5,7,8,8,4,3,6,1,0,3,6,2,6,6,2,3,2,6,8,7,8,2,3,2,6,2,1,0,5,1,7,2,7,1,5,7,3,3,1,8,1,0,6,8,7,3,1,0,6,2,4,7,6,4,7,2,2,129,112,82,8,3,6,149,1,0,8,5,5,5,2,1,0,6,2,7,32,96,7,4,3,6,7]
private lemma nOK_31 : checkNBlk sGrids 6200 nBlk_31 = true := by decide +kernel
private lemma nLen_31 : nBlk_31.length = 200 := by rfl
private def nBlk_32 : List ℕ := [146,3,1,0,4,7,1,0,7,32,4,6,6,2,8,6,4,3,2,2,0,6,1,8,7,4,3,5,1,0,3,4,5,1,0,0,5,7,3,8,5,6,1,2,6,3,7,6,7,1,8,7,3,2,4,7,7,2,1,0,4,1,2,3,4,8,2,8,1,0,6,7,1,0,4,7,3,1,0,130,3,1,0,5,4,0,4,3,3,5,7,5,3,7,7,2,3,1,0,8,6,7,4,2,5,2,1,8,0,4,2,4,8,5,7,8,4,8,1,0,8,0,5,3,5,1,0,1,2,5,5,6,1,4,4,6,4,8,4,4,7,2,7,1,0,3,6,5,7,6,7,3,6,2,8,0,1,0,5,6,5,8,4,1,0,5,3,5,1,0,4,3,1,9,7,8,1,7,2,3,6,4,80,1,8,4,1,0,5,49,9,8,9,6,8,8,7,7,9,5]
private lemma nOK_32 : checkNBlk sGrids 6400 nBlk_32 = true := by decide +kernel
private lemma nLen_32 : nBlk_32.length = 200 := by rfl
private def nBlk_33 : List ℕ := [2,5,3,1,9,4,2,2,3,9,2,7,8,4,8,1,9,5,3,1,0,1,0,9,6,1,0,2,6,3,7,2,8,6,7,3,2,9,8,3,4,4,1,9,2,8,1,4,0,3,8,5,0,3,100,4,9,8,9,1,9,3,9,4,8,9,5,2,6,2,9,7,6,2,1,7,5,6,5,4,1,2,1,9,3,7,3,5,1,0,2,9,7,81,2,9,8,0,9,8,2,97,7,5,2,3,4,7,3,1,0,3,9,3,2,9,0,6,2,1,0,6,9,6,2,5,9,3,7,1,0,1,9,1,8,3,5,3,7,1,0,6,2,6,9,6,5,4,9,2,8,2,3,4,4,9,3,1,9,6,3,5,7,5,1,0,1,0,165,8,2,5,5,2,2,9,2,5,2,2,3,9,5,9,4,8,0,7,1,0,9,1,0,1,0,0,4,6,3,5]
private lemma nOK_33 : checkNBlk sGrids 6600 nBlk_33 = true := by decide +kernel
private lemma nLen_33 : nBlk_33.length = 200 := by rfl
private def nBlk_34 : List ℕ := [2,5,2,4,3,4,6,1,7,4,9,6,5,7,9,3,0,9,0,9,5,2,3,5,2,2,7,8,0,1,3,8,1,0,5,8,1,0,3,5,1,0,7,9,7,2,7,3,8,7,7,4,4,2,6,6,32,4,4,3,1,0,1,2,6,6,9,9,1,7,3,7,9,4,6,7,9,8,1,0,2,3,4,5,1,0,3,2,4,3,5,8,9,4,8,1,0,0,4,4,5,6,1,0,6,5,0,9,4,4,1,0,2,6,7,5,7,9,1,0,0,5,3,6,6,4,2,1,0,4,3,5,8,8,6,3,4,8,66,1,9,1,0,5,6,8,2,9,8,48,8,2,7,7,2,7,146,4,9,7,5,1,0,6,2,5,8,0,9,1,0,3,6,7,9,6,0,7,3,9,6,2,7,8,3,3,4,6,8,8,3,7,9,2,5,2,3,3,5,148]
private lemma nOK_34 : checkNBlk sGrids 6800 nBlk_34 = true := by decide +kernel
private lemma nLen_34 : nBlk_34.length = 200 := by rfl
private def nBlk_35 : List ℕ := [6,5,1,0,32,5,9,2,7,8,1,0,5,8,7,1,0,9,6,160,4,9,8,6,2,6,3,9,6,0,5,6,3,3,6,3,2,5,8,7,5,9,2,2,8,2,6,7,3,2,5,1,0,6,4,9,8,3,1,0,1,0,2,8,1,0,3,8,9,5,1,6,4,2,3,0,9,1,6,8,9,8,5,5,3,5,5,7,8,0,6,3,2,9,4,0,5,4,2,8,2,7,3,4,3,4,6,1,0,8,9,3,5,2,0,1,0,96,6,9,8,7,7,6,7,3,1,6,1,0,4,2,6,2,4,149,4,1,0,9,4,4,6,1,0,3,4,0,1,0,7,7,8,1,1,0,2,7,7,117,3,3,5,1,9,2,9,2,4,2,4,9,0,7,2,8,6,9,8,4,1,6,7,0,1,0,9,4,5,7,8,1,0,7,9,6,9,2,9,9]
private lemma nOK_35 : checkNBlk sGrids 7000 nBlk_35 = true := by decide +kernel
private lemma nLen_35 : nBlk_35.length = 200 := by rfl
private def nBlk_36 : List ℕ := [8,9,5,4,8,9,5,7,4,9,2,5,1,0,8,4,2,6,0,81,5,4,3,6,7,6,8,5,6,3,5,7,3,160,7,9,167,9,9,66,6,7,0,3,5,8,6,3,6,7,8,5,7,3,9,3,7,0,6,4,2,7,9,6,5,6,9,6,9,3,0,3,3,7,4,1,0,0,7,4,3,5,5,7,4,9,164,2,7,9,3,0,7,8,6,9,2,7,3,5,4,5,1,0,8,3,2,9,2,1,0,3,2,0,6,3,6,7,5,7,2,3,7,1,0,7,3,1,0,4,5,7,3,8,4,1,6,2,6,7,7,7,4,5,6,2,6,1,5,1,0,7,1,6,3,2,3,9,9,0,1,0,3,6,3,6,4,4,6,4,9,0,2,7,2,129,2,8,3,6,2,2,1,3,3,6,2,1,5,1,0,9,0,7,5,1,0,0,8,4]
private lemma nOK_36 : checkNBlk sGrids 7200 nBlk_36 = true := by decide +kernel
private lemma nLen_36 : nBlk_36.length = 200 := by rfl
private def nBlk_37 : List ℕ := [0,1,0,7,6,4,1,0,2,4,6,2,1,0,6,6,5,8,3,2,9,2,112,1,0,1,0,8,8,2,9,4,2,3,3,0,1,0,4,9,9,6,6,7,1,0,8,1,2,3,0,4,6,3,6,4,9,6,9,0,7,2,3,1,0,7,6,5,5,9,1,0,8,6,97,3,6,5,8,8,9,4,5,4,4,9,9,3,9,9,5,7,5,0,83,7,2,9,7,2,6,7,6,9,3,0,7,9,6,3,6,1,3,1,1,0,7,8,1,7,2,3,8,9,1,9,5,7,6,9,7,4,9,1,1,0,5,48,3,5,2,8,7,0,3,5,0,7,7,3,4,6,2,6,3,1,0,8,9,1,6,6,2,8,8,7,5,1,0,2,4,4,5,7,2,5,6,1,0,9,4,3,2,2,5,0,2,49,5,1,0,9,4,9,5,6,4,9,6,4]
private lemma nOK_37 : checkNBlk sGrids 7400 nBlk_37 = true := by decide +kernel
private lemma nLen_37 : nBlk_37.length = 200 := by rfl
private def nBlk_38 : List ℕ := [116,1,0,2,6,5,6,2,1,2,2,5,4,3,2,5,8,9,8,0,4,7,9,0,1,0,3,3,5,9,3,5,0,4,5,0,1,7,3,2,7,8,2,5,2,6,5,6,7,2,4,5,9,6,1,0,3,1,5,2,1,0,0,66,1,0,7,2,4,4,4,5,9,4,1,0,7,4,2,6,6,2,6,0,48,3,9,9,6,5,6,2,2,1,5,2,7,6,116,9,9,6,5,2,7,5,1,0,0,8,1,0,4,3,7,3,9,4,1,0,8,2,0,8,5,9,3,2,48,7,6,1,4,9,9,6,1,0,1,6,5,97,5,7,9,3,3,5,9,5,3,5,1,3,9,3,6,4,144,4,4,5,6,7,3,1,0,3,3,151,7,8,8,7,3,163,6,5,8,8,6,4,9,4,7,4,1,0,6,5,6,2,4,1,5,3,0,6,5,4]
private lemma nOK_38 : checkNBlk sGrids 7600 nBlk_38 = true := by decide +kernel
private lemma nLen_38 : nBlk_38.length = 200 := by rfl
private def nBlk_39 : List ℕ := [9,9,1,5,8,1,0,7,3,7,7,2,6,5,7,2,3,4,7,7,2,8,6,7,3,6,1,0,9,7,1,0,2,6,0,1,0,8,8,2,82,9,8,6,1,9,4,5,0,9,3,4,5,2,1,0,7,8,4,9,2,4,3,6,9,7,5,6,7,0,0,9,9,2,3,1,0,5,5,5,5,9,8,7,9,2,4,3,5,0,9,9,9,8,5,4,5,0,9,6,1,9,9,8,1,4,8,3,2,2,2,5,5,6,4,49,7,2,6,5,9,9,3,1,0,1,0,2,1,5,8,6,3,0,5,4,5,6,5,2,7,4,1,0,4,7,9,9,8,6,9,6,2,4,1,0,3,2,3,4,8,8,4,4,4,5,6,1,0,2,0,7,1,0,4,5,6,6,7,5,6,6,9,2,4,9,3,5,0,7,64,7,7,9,7,2,5,2,1,9]
private lemma nOK_39 : checkNBlk sGrids 7800 nBlk_39 = true := by decide +kernel
private lemma nLen_39 : nBlk_39.length = 200 := by rfl
private def nBlk_40 : List ℕ := [8,8,8,4,5,7,7,5,9,5,5,7,1,0,7,4,9,5,1,6,4,6,64,2,5,2,3,4,9,0,7,8,7,3,5,6,5,9,1,5,4,0,5,8,7,6,3,8,9,1,5,7,7,6,1,7,5,5,4,7,6,3,1,4,6,4,8,8,9,3,3,4,9,0,4,5,5,2,7,9,3,5,6,3,2,5,2,7,8,3,9,2,1,4,8,2,6,5,2,8,6,1,0,3,5,9,1,0,8,7,3,4,5,6,0,6,3,0,4,3,4,3,6,5,8,5,2,0,3,131,4,6,3,1,8,2,9,5,3,3,9,1,9,9,6,7,4,5,2,3,1,0,6,5,2,3,9,9,4,3,1,0,7,9,6,9,8,4,5,1,0,5,4,8,4,9,0,6,3,5,8,2,4,4,2,6,2,3,4,9,3,0,6,2,7,3,1,0,6,1]
private lemma nOK_40 : checkNBlk sGrids 8000 nBlk_40 = true := by decide +kernel
private lemma nLen_40 : nBlk_40.length = 200 := by rfl
private def nBlk_41 : List ℕ := [0,0,3,2,2,8,6,7,1,0,8,9,7,0,2,3,4,1,1,0,0,4,5,3,2,7,6,6,8,1,0,5,5,3,9,4,0,2,3,1,0,112,5,2,9,6,3,5,9,7,6,5,9,0,3,2,6,4,1,0,2,3,6,4,3,4,5,2,3,5,1,0,4,9,8,1,0,5,6,9,2,9,1,0,3,65,3,6,4,7,9,3,49,3,6,1,0,9,2,131,9,8,9,2,7,3,7,4,2,7,2,2,6,1,0,4,5,3,1,0,1,3,9,8,5,1,1,0,5,6,0,8,9,2,4,0,6,4,7,9,7,1,3,3,7,7,6,3,1,0,5,2,7,5,6,7,4,6,2,7,2,6,4,3,1,9,1,0,5,96,2,1,5,1,0,1,4,8,4,3,8,0,2,6,4,1,0,5,6,1,0,3,2,4,9,132,3,1,2,8]
private lemma nOK_41 : checkNBlk sGrids 8200 nBlk_41 = true := by decide +kernel
private lemma nLen_41 : nBlk_41.length = 200 := by rfl
private def nBlk_42 : List ℕ := [8,1,0,4,7,4,5,2,4,129,3,9,2,1,0,9,114,8,1,4,8,5,1,0,6,4,4,1,0,7,6,9,3,5,8,4,6,1,3,8,9,8,9,9,4,6,6,5,5,9,4,5,3,7,4,9,2,9,8,5,8,2,81,3,7,1,0,7,5,8,8,1,0,3,7,2,1,0,6,9,7,4,3,5,9,0,9,2,2,7,1,0,4,5,4,6,5,2,6,7,9,1,1,2,5,2,4,8,6,3,4,6,1,0,5,6,4,2,1,0,1,0,7,3,8,5,7,8,2,5,7,3,1,8,5,6,8,4,5,9,4,9,4,1,0,2,9,2,6,113,4,3,9,3,0,2,1,0,1,0,1,3,1,0,3,6,0,8,3,4,6,0,7,131,2,8,9,2,3,7,3,6,9,3,5,7,7,7,2,1,0,4,1,4,3,5,2,8,5,9]
private lemma nOK_42 : checkNBlk sGrids 8400 nBlk_42 = true := by decide +kernel
private lemma nLen_42 : nBlk_42.length = 200 := by rfl
private def nBlk_43 : List ℕ := [3,4,5,6,0,2,1,9,9,4,9,1,0,2,5,4,2,1,2,3,5,6,5,8,6,3,2,9,7,3,3,1,0,1,0,4,2,8,4,4,7,1,0,2,9,2,4,6,2,0,9,9,6,6,32,160,3,3,1,0,1,0,9,1,0,2,2,3,9,3,8,5,3,8,1,0,9,1,6,9,1,0,0,7,2,4,6,4,3,9,5,3,5,4,2,7,8,2,6,1,0,8,7,2,7,1,9,9,7,1,0,0,3,9,6,3,5,9,8,4,4,2,4,9,5,3,6,112,9,5,9,5,2,7,2,5,1,0,0,7,8,4,6,3,3,6,2,1,0,1,0,7,1,5,7,2,2,3,9,8,4,1,9,115,5,1,3,5,1,0,8,1,0,8,7,4,3,2,0,4,2,6,2,7,5,7,5,2,2,7,2,3,1,0,7,1,0,1,0,1]
private lemma nOK_43 : checkNBlk sGrids 8600 nBlk_43 = true := by decide +kernel
private lemma nLen_43 : nBlk_43.length = 200 := by rfl
private def nBlk_44 : List ℕ := [9,6,4,8,7,1,0,4,2,2,3,7,6,3,3,5,4,7,9,6,4,3,7,5,1,0,4,9,9,7,4,2,0,8,6,5,2,4,7,3,2,2,8,9,6,148,1,0,6,9,9,8,4,4,81,1,1,0,9,133,3,4,3,5,1,4,6,0,3,5,7,1,0,4,134,2,7,5,9,2,48,3,2,4,2,7,2,8,2,6,1,0,8,1,3,7,112,3,5,1,0,1,0,4,5,3,8,4,5,7,3,9,3,163,9,6,3,9,9,6,7,7,3,6,6,2,8,5,9,7,9,6,4,2,6,8,1,9,6,4,1,0,1,0,3,7,2,9,1,0,3,9,9,4,3,5,2,5,5,2,9,6,2,165,4,5,2,4,2,2,2,4,0,6,1,0,0,1,0,2,6,2,0,5,1,8,9,4,6,4,5,3,1,0,1,3,1,0,0,7]
private lemma nOK_44 : checkNBlk sGrids 8800 nBlk_44 = true := by decide +kernel
private lemma nLen_44 : nBlk_44.length = 200 := by rfl
private def nBlk_45 : List ℕ := [5,3,7,3,8,3,7,5,6,2,5,1,3,81,4,2,4,5,9,2,4,9,9,9,1,5,9,3,5,9,1,0,5,8,1,0,2,5,8,6,3,7,2,6,4,6,6,2,3,5,6,1,9,7,5,8,2,8,3,4,2,4,1,8,5,7,2,6,2,8,2,1,0,5,8,1,0,2,3,48,7,8,3,1,0,1,0,2,8,1,4,9,1,0,7,5,6,6,4,6,4,5,8,0,4,2,147,1,8,0,6,6,7,2,3,5,5,1,4,6,6,8,4,2,9,8,0,8,1,0,8,0,3,9,3,6,4,6,1,0,5,7,9,2,9,3,3,2,8,5,7,9,3,4,0,4,8,6,1,0,8,7,1,0,3,7,3,7,5,5,3,7,7,7,7,0,161,8,7,5,8,7,5,6,4,6,5,8,0,3,9,8,4,2,7,3,3,8,2,2]
private lemma nOK_45 : checkNBlk sGrids 9000 nBlk_45 = true := by decide +kernel
private lemma nLen_45 : nBlk_45.length = 200 := by rfl
private def nBlk_46 : List ℕ := [114,9,7,4,4,1,5,2,1,8,7,2,7,1,6,0,6,7,6,5,8,9,1,8,3,4,1,0,9,2,8,2,4,0,3,2,3,0,4,7,8,5,9,0,1,0,8,0,8,1,6,0,5,3,2,8,2,2,7,9,2,2,0,9,4,6,4,4,3,1,0,1,0,3,5,8,0,0,9,8,9,116,8,3,8,3,4,1,0,9,6,9,5,3,130,5,4,3,0,2,0,2,4,5,9,0,5,6,8,8,9,3,6,7,1,0,1,0,5,5,6,2,2,5,5,2,4,4,3,7,3,8,6,9,4,7,9,8,2,1,2,8,9,4,2,9,0,0,1,5,2,5,4,1,0,1,0,8,2,3,0,6,2,1,0,1,0,3,6,4,1,7,8,1,0,6,2,1,0,4,2,7,8,0,6,5,4,99,1,0,7,1,0,2,4,2,0,4,8,2]
private lemma nOK_46 : checkNBlk sGrids 9200 nBlk_46 = true := by decide +kernel
private lemma nLen_46 : nBlk_46.length = 200 := by rfl
private def nBlk_47 : List ℕ := [3,4,9,65,7,8,4,3,1,0,9,7,6,5,6,9,5,1,7,4,9,9,3,4,2,4,0,0,4,6,5,9,2,8,131,5,0,4,7,1,0,3,3,6,8,6,161,1,0,6,6,6,5,5,1,0,83,6,6,1,0,3,4,117,9,2,7,4,48,2,4,3,2,7,8,7,4,3,2,9,1,0,8,97,4,4,8,1,0,9,5,5,8,1,0,9,4,4,2,6,9,1,3,7,9,5,8,2,5,3,8,9,9,2,0,5,7,6,4,5,8,9,1,0,1,9,2,3,1,0,2,4,7,8,6,9,2,7,4,5,9,8,2,2,3,8,9,2,4,5,6,1,0,4,3,0,64,1,8,0,5,3,9,7,9,3,2,2,1,3,5,2,3,1,2,8,3,7,8,6,0,3,1,0,8,6,5,8,4,1,0,7,2,3,5,5,1,8,3,2]
private lemma nOK_47 : checkNBlk sGrids 9400 nBlk_47 = true := by decide +kernel
private lemma nLen_47 : nBlk_47.length = 200 := by rfl
private def nBlk_48 : List ℕ := [3,7,5,3,8,5,1,1,0,2,4,7,9,9,1,0,2,3,9,2,100,4,148,5,1,0,2,6,2,8,2,8,9,7,2,0,8,2,1,3,4,1,0,4,5,3,2,8,6,1,0,4,1,0,65,7,1,0,2,8,3,4,0,2,4,9,8,9,2,9,8,3,4,1,8,4,6,6,1,0,1,0,2,1,0,9,7,4,7,0,6,6,4,3,6,7,7,1,0,4,8,147,8,8,2,9,3,2,5,9,2,2,3,3,5,114,5,5,4,8,0,9,1,3,2,1,0,8,9,144,3,9,6,6,65,7,2,6,4,1,1,0,7,6,5,6,8,5,6,2,6,1,0,7,9,4,116,9,2,3,8,7,7,3,9,0,6,5,5,0,7,2,8,1,0,2,32,2,2,9,3,5,4,9,9,4,1,0,2,7,5,5,1,1,0,66,3,65,64,4]
private lemma nOK_48 : checkNBlk sGrids 9600 nBlk_48 = true := by decide +kernel
private lemma nLen_48 : nBlk_48.length = 200 := by rfl
private def nBlk_49 : List ℕ := [6,8,9,1,0,6,5,0,5,6,5,4,9,6,6,2,9,0,3,7,9,4,6,8,5,7,3,5,2,7,1,5,8,7,9,8,3,114,6,3,0,4,49,1,0,2,7,3,5,4,3,96,4,80,5,9,8,8,9,4,1,7,3,5,9,1,9,3,7,8,0,117,9,3,4,9,1,0,32,6,2,6,5,2,4,5,2,7,4,5,6,2,0,3,5,8,0,9,1,0,7,2,0,9,2,8,1,0,4,6,5,8,2,3,9,2,1,0,4,1,0,5,6,8,64,2,9,2,0,4,1,0,2,2,8,112,5,8,5,6,1,3,1,0,0,8,6,1,0,0,8,8,6,8,8,4,6,3,2,4,3,5,8,4,4,1,9,9,8,7,5,4,8,1,0,6,7,9,5,1,0,6,0,5,6,0,3,0,5,82,8,5,4,1,8,2,3,8,7,9]
private lemma nOK_49 : checkNBlk sGrids 9800 nBlk_49 = true := by decide +kernel
private lemma nLen_49 : nBlk_49.length = 200 := by rfl
private def nBlk_50 : List ℕ := [6,4,2,5,7,8,2,66,10,1,0,10,9,4,6,9,3,10,7,10,10,1,2,8,10,2,6,9,4,10,6,0,5,2,3,10,9,1,0,8,1,0,10,8,8,6,5,9,10,3,10,2,10,7,6,5,8,0,8,10,8,2,8,3,5,5,9,0,9,10,10,1,7,10,10,7,1,0,0,4,10,2,8,10,96,5,4,8,7,66,4,4,2,3,8,7,1,9,65,2,10,6,10,5,9,7,7,6,4,5,5,9,7,4,1,0,5,8,1,0,9,5,5,9,2,9,10,3,2,1,3,5,9,6,7,5,4,4,3,1,0,2,9,1,0,144,3,3,2,3,4,8,8,3,114,7,4,0,2,4,4,8,9,1,8,7,10,5,1,2,5,0,10,1,0,9,3,4,5,9,9,8,4,3,1,0,0,5,3,4,8,65,2,6,2,2,4,4,6,9]
private lemma nOK_50 : checkNBlk sGrids 10000 nBlk_50 = true := by decide +kernel
private lemma nLen_50 : nBlk_50.length = 200 := by rfl
private def nBlk_51 : List ℕ := [4,48,7,2,2,5,10,1,0,9,1,0,2,8,2,0,9,6,1,0,9,5,7,4,9,9,1,6,7,1,0,7,4,1,0,6,3,10,6,10,5,2,6,5,5,32,6,8,0,8,5,4,3,2,4,6,5,0,3,4,3,3,7,4,9,3,8,4,1,0,9,129,6,1,0,1,0,6,6,2,5,7,3,1,0,8,6,4,5,49,4,3,7,8,1,0,8,10,5,6,7,2,5,1,0,4,8,4,0,3,8,3,3,182,8,6,1,6,7,5,9,0,6,2,8,3,2,1,9,8,2,10,1,0,3,3,8,8,1,4,1,9,0,4,6,1,0,4,5,8,3,3,3,2,10,8,8,8,10,10,4,5,9,6,6,5,8,9,9,9,4,3,3,9,9,3,2,2,1,0,10,9,10,5,6,8,9,10,5,6,2,1,0,0,4,9,7,9,3,2]
private lemma nOK_51 : checkNBlk sGrids 10200 nBlk_51 = true := by decide +kernel
private lemma nLen_51 : nBlk_51.length = 200 := by rfl
private def nBlk_52 : List ℕ := [2,4,5,8,5,1,0,3,5,8,9,8,8,7,1,8,0,2,6,5,6,5,8,10,4,7,9,99,10,3,1,0,1,0,4,7,2,5,3,145,2,6,3,113,1,7,9,8,10,4,8,1,0,0,4,1,0,2,8,5,9,9,10,2,8,3,6,8,7,9,99,5,2,0,6,145,6,2,1,0,5,8,3,4,5,4,6,1,0,4,4,2,9,5,2,6,2,4,9,9,7,10,8,2,4,3,1,0,9,1,0,1,9,8,3,5,6,3,9,0,6,7,3,6,9,10,0,5,9,1,2,0,3,8,5,3,4,8,5,4,0,9,1,6,8,1,0,2,49,4,5,1,5,0,2,9,4,4,10,5,1,0,1,0,7,5,8,8,3,3,2,6,6,7,4,10,3,160,6,2,5,10,2,2,9,1,0,2,8,7,3,9,2,5,1,0,10,2,4,3]
private lemma nOK_52 : checkNBlk sGrids 10400 nBlk_52 = true := by decide +kernel
private lemma nLen_52 : nBlk_52.length = 200 := by rfl
private def nBlk_53 : List ℕ := [2,7,1,0,6,5,3,8,8,3,5,0,1,0,9,1,0,2,9,9,7,6,7,5,3,4,0,3,8,3,8,9,1,0,2,98,9,6,6,9,8,2,6,8,3,0,5,3,1,1,0,64,5,3,8,9,1,0,3,4,3,5,9,0,2,3,9,4,6,9,1,4,3,3,2,9,8,9,10,1,0,10,6,9,7,5,1,0,4,1,0,7,2,6,2,81,5,5,8,8,32,5,9,6,1,0,6,1,0,1,0,3,2,8,3,163,5,8,2,2,133,5,3,2,3,2,6,1,0,9,2,4,3,7,9,0,6,2,8,0,1,0,10,9,8,1,8,5,6,3,7,4,7,0,0,8,0,4,7,1,6,9,8,8,7,8,3,8,9,7,5,9,4,4,0,5,7,4,5,2,8,9,5,7,3,9,8,8,4,2,4,1,0,6,1,0,2,7,1,0]
private lemma nOK_53 : checkNBlk sGrids 10600 nBlk_53 = true := by decide +kernel
private lemma nLen_53 : nBlk_53.length = 200 := by rfl
private def nBlk_54 : List ℕ := [3,6,6,7,8,0,4,8,5,3,96,1,9,9,2,6,7,5,7,3,7,8,7,4,3,7,4,10,4,1,8,9,3,10,3,10,6,9,2,8,4,5,3,7,5,1,3,6,5,4,3,7,2,4,0,7,5,1,6,8,9,1,4,3,5,2,6,6,0,5,5,8,7,128,2,7,8,100,4,2,1,0,7,66,4,7,7,1,5,1,0,3,7,115,6,9,4,2,5,6,0,7,7,4,7,8,3,2,8,3,1,2,1,0,8,7,4,5,7,4,8,4,8,0,6,7,1,0,4,9,6,0,3,148,6,9,0,5,4,4,9,7,8,7,8,1,3,3,3,8,7,8,3,7,5,7,2,2,3,6,3,9,4,3,9,3,6,4,6,9,7,2,1,6,7,164,1,7,5,7,6,3,6,9,10,1,1,0,5,1,0,2,4,5,4,9,9,2,3,7]
private lemma nOK_54 : checkNBlk sGrids 10800 nBlk_54 = true := by decide +kernel
private lemma nLen_54 : nBlk_54.length = 200 := by rfl
private def nBlk_55 : List ℕ := [10,3,4,7,3,6,8,1,0,5,6,8,2,2,6,3,99,8,9,9,3,4,3,2,3,2,7,1,1,0,2,4,7,0,5,5,7,3,9,8,4,8,9,1,0,1,0,8,96,10,3,7,7,3,4,5,7,9,0,3,5,1,0,2,8,4,4,7,2,2,4,3,8,8,6,8,9,7,1,0,2,6,9,1,0,4,99,5,1,2,4,5,8,9,3,1,0,96,9,7,7,6,2,3,1,0,8,7,1,8,0,2,5,3,3,2,8,1,0,7,148,9,6,6,3,1,9,8,7,6,1,6,32,8,0,3,2,3,7,7,0,8,3,2,4,5,6,5,3,3,83,1,0,9,8,9,2,5,1,2,8,2,1,0,10,7,5,3,9,7,2,8,8,4,1,0,1,7,8,2,5,7,8,1,0,9,0,7,8,2,3,5,10,8,5,8,3,8,4,6]
private lemma nOK_55 : checkNBlk sGrids 11000 nBlk_55 = true := by decide +kernel
private lemma nLen_55 : nBlk_55.length = 200 := by rfl
private def nBlk_56 : List ℕ := [6,7,2,9,1,0,3,8,8,9,4,6,0,2,9,7,7,1,0,2,6,5,1,8,10,4,2,8,7,3,0,176,2,4,1,0,7,8,4,6,7,3,5,5,146,9,8,1,0,5,9,5,0,7,9,2,6,4,0,49,3,2,10,9,2,8,0,4,4,6,7,0,6,7,8,5,1,0,4,7,2,10,7,8,2,1,4,0,8,5,82,3,5,8,2,1,0,9,9,7,0,1,7,3,6,2,2,6,5,1,0,6,4,5,8,8,3,4,4,3,1,1,0,8,7,2,7,6,5,9,2,7,3,6,2,9,6,6,0,4,1,0,7,8,113,1,0,4,3,9,0,1,3,5,7,4,7,4,7,9,146,7,4,5,5,7,7,6,6,7,9,1,0,3,5,6,8,5,9,8,9,4,8,8,2,3,6,2,1,0,8,2,3,8,1,8,9,7,7,1]
private lemma nOK_56 : checkNBlk sGrids 11200 nBlk_56 = true := by decide +kernel
private lemma nLen_56 : nBlk_56.length = 200 := by rfl
private def nBlk_57 : List ℕ := [0,9,1,4,4,6,1,0,3,5,9,5,8,2,7,4,8,8,7,5,10,65,7,6,4,8,7,6,1,0,49,5,3,0,9,176,9,6,2,9,9,6,3,9,48,9,10,6,9,7,2,8,6,9,0,7,4,2,4,49,4,3,5,145,5,1,0,7,5,0,6,5,5,2,9,9,7,8,2,2,1,4,6,8,0,3,8,3,1,0,6,8,3,3,8,0,6,2,9,9,10,6,5,1,6,10,4,2,2,9,2,9,1,0,3,9,4,8,5,8,2,3,1,0,0,1,2,7,163,5,7,0,3,1,0,4,5,5,5,7,6,1,0,10,9,8,9,10,10,4,6,7,2,9,129,9,4,2,2,5,4,1,0,4,7,5,2,9,0,166,5,9,9,1,0,0,10,9,3,2,7,1,0,4,5,5,8,8,8,8,7,6,9,10,1,5,6,2,8,3]
private lemma nOK_57 : checkNBlk sGrids 11400 nBlk_57 = true := by decide +kernel
private lemma nLen_57 : nBlk_57.length = 200 := by rfl
private def nBlk_58 : List ℕ := [7,5,2,6,3,5,7,8,65,8,1,4,1,0,83,5,9,1,7,4,4,2,9,0,2,9,9,1,9,7,5,3,7,3,9,9,1,5,113,9,7,144,6,2,5,7,7,10,7,7,1,6,1,0,9,8,3,7,1,0,0,4,6,7,2,6,8,7,3,6,1,0,6,48,5,3,5,9,6,1,0,5,4,7,9,7,8,3,9,7,10,3,6,8,6,48,9,4,2,5,2,3,4,10,3,2,6,8,4,7,3,1,0,1,0,1,0,83,7,6,9,2,4,5,8,6,9,6,8,1,0,3,4,4,7,3,1,0,3,7,2,6,2,8,98,8,4,8,9,0,10,7,5,7,9,7,8,7,3,6,10,1,9,7,4,3,2,1,0,8,4,1,0,1,5,8,4,7,4,10,8,1,7,6,1,6,3,3,4,7,1,0,1,3,5,3,2,6,8,7]
private lemma nOK_58 : checkNBlk sGrids 11600 nBlk_58 = true := by decide +kernel
private lemma nLen_58 : nBlk_58.length = 200 := by rfl
private def nBlk_59 : List ℕ := [2,8,5,2,1,0,0,8,4,7,8,1,0,8,3,1,0,5,1,0,10,7,6,2,9,134,3,4,128,5,2,9,7,4,1,10,3,4,6,0,9,4,4,8,5,1,7,7,5,9,10,2,3,3,48,6,7,6,9,7,2,161,7,6,5,80,1,0,9,6,5,5,3,1,6,8,7,9,8,2,8,6,5,3,2,8,8,4,6,9,1,5,6,7,7,0,8,3,4,1,0,2,6,1,0,4,4,4,6,5,5,3,5,1,7,4,1,0,3,98,3,6,2,6,5,6,9,6,4,8,6,5,1,0,9,6,10,1,0,4,5,5,7,5,7,3,5,9,6,7,5,3,8,3,8,3,6,1,0,2,6,7,2,3,4,8,4,3,4,8,4,10,2,9,4,3,2,6,0,168,6,7,5,2,9,2,8,6,7,9,8,6,0,9,3,5,2,6,1,0]
private lemma nOK_59 : checkNBlk sGrids 11800 nBlk_59 = true := by decide +kernel
private lemma nLen_59 : nBlk_59.length = 200 := by rfl
private def nBlk_60 : List ℕ := [8,7,0,7,5,7,4,9,3,6,2,8,3,4,5,3,3,3,2,9,6,1,9,6,7,1,0,8,2,8,6,7,9,1,0,1,0,9,5,9,2,9,9,1,0,4,6,1,6,0,7,7,7,5,8,6,0,5,7,2,6,7,3,1,0,10,7,2,9,9,9,2,8,2,5,6,10,8,8,6,7,3,6,8,6,10,1,0,1,0,3,9,1,0,5,1,1,8,7,4,83,9,9,3,7,9,7,7,6,3,7,2,5,80,3,83,9,7,5,165,2,4,10,5,10,10,1,2,3,3,8,6,8,9,8,1,0,6,9,3,7,6,1,0,5,3,2,2,112,3,8,165,8,7,0,2,6,6,10,7,1,1,0,4,9,49,3,5,2,4,1,4,5,146,8,10,7,7,64,2,7,3,6,1,9,9,8,4,3,5,0,1,0,8,1,0,8,7,4,9]
private lemma nOK_60 : checkNBlk sGrids 12000 nBlk_60 = true := by decide +kernel
private lemma nLen_60 : nBlk_60.length = 200 := by rfl
private def nBlk_61 : List ℕ := [6,5,10,9,2,6,9,3,7,0,2,5,6,7,2,9,4,4,3,8,0,5,8,6,6,1,0,7,7,1,0,2,7,6,0,8,112,2,7,7,4,5,9,6,6,5,2,0,8,8,4,4,9,2,1,0,1,4,3,9,4,1,0,9,0,7,9,8,1,0,6,9,2,9,5,1,5,8,4,4,9,8,6,2,113,8,6,1,9,3,2,9,6,4,2,9,3,4,1,8,9,0,7,7,5,1,6,10,2,4,4,5,4,5,10,4,3,7,9,4,6,6,5,7,3,7,9,4,134,7,9,8,2,6,6,7,5,8,3,0,8,6,10,5,3,6,3,4,9,7,0,4,8,9,2,9,2,7,6,3,2,2,8,5,4,5,7,4,8,1,0,7,0,4,9,6,1,0,6,8,9,2,9,9,6,9,8,6,3,2,5,8,3,7,7,3,1,0,5,0]
private lemma nOK_61 : checkNBlk sGrids 12200 nBlk_61 = true := by decide +kernel
private lemma nLen_61 : nBlk_61.length = 200 := by rfl
private def nBlk_62 : List ℕ := [10,0,9,2,6,9,5,4,7,2,4,2,7,0,3,3,5,1,1,0,9,2,4,5,1,9,1,0,9,6,5,6,3,7,8,3,6,4,9,7,0,7,8,4,4,9,9,6,7,0,7,6,10,1,3,48,5,2,5,6,7,6,7,4,8,7,6,5,3,9,6,6,1,0,6,3,0,8,7,9,2,9,7,5,3,3,5,9,1,0,2,2,8,5,1,1,0,2,116,7,2,8,6,6,9,1,1,0,81,5,4,128,8,0,2,1,0,9,2,6,148,2,3,6,3,7,5,6,5,3,4,8,9,8,5,0,4,2,9,3,5,4,3,97,4,5,6,8,3,2,2,3,5,0,7,1,0,10,4,5,6,9,8,5,1,0,0,1,0,8,4,7,6,5,1,0,8,100,9,5,4,6,3,3,2,8,9,2,8,9,8,7,5,1,5,6,5,8,5,4]
private lemma nOK_62 : checkNBlk sGrids 12400 nBlk_62 = true := by decide +kernel
private lemma nLen_62 : nBlk_62.length = 200 := by rfl
private def nBlk_63 : List ℕ := [7,5,1,7,2,0,5,8,8,7,4,8,3,2,4,7,2,7,3,5,0,4,9,6,10,1,0,5,1,0,9,5,0,0,5,6,9,7,3,7,8,1,3,4,7,8,7,2,5,8,2,5,9,3,0,2,6,4,5,9,7,5,5,0,8,1,9,3,5,6,1,0,128,4,8,3,2,2,0,6,5,8,4,2,9,8,9,3,8,8,8,5,1,0,5,6,2,3,1,0,6,7,4,2,6,6,7,2,9,4,7,3,7,0,9,0,3,5,1,5,6,9,1,6,4,8,5,2,2,8,10,5,9,3,6,8,7,6,146,5,4,3,7,0,0,6,5,1,0,9,5,6,10,5,6,5,9,5,8,7,66,4,6,6,4,3,0,7,6,0,7,0,6,4,3,4,2,1,0,5,5,2,10,9,7,3,0,7,3,3,6,1,0,8,6,8,1,0,2,9]
private lemma nOK_63 : checkNBlk sGrids 12600 nBlk_63 = true := by decide +kernel
private lemma nLen_63 : nBlk_63.length = 200 := by rfl
private def nBlk_64 : List ℕ := [0,7,5,9,7,9,8,1,5,10,2,7,5,1,0,129,80,10,3,98,2,7,7,6,9,4,0,8,7,4,2,2,8,8,8,1,7,9,8,8,9,1,0,5,6,1,0,0,3,7,2,8,4,5,1,0,6,3,6,9,8,9,6,6,9,1,7,7,1,9,7,9,5,7,8,9,5,7,4,149,3,10,6,7,3,2,9,6,7,0,7,8,7,3,6,4,9,4,1,0,1,0,7,4,5,3,7,9,9,4,5,8,1,2,4,5,9,6,7,9,2,4,7,1,0,8,8,4,4,0,10,2,7,113,8,1,3,1,0,3,3,9,4,9,9,5,1,0,4,2,3,6,6,5,6,9,8,8,2,8,7,4,9,5,6,4,8,4,9,7,4,8,2,8,0,4,9,5,7,1,9,6,1,8,10,1,2,1,4,8,6,5,5,8,9,1,4,3,9,6]
private lemma nOK_64 : checkNBlk sGrids 12800 nBlk_64 = true := by decide +kernel
private lemma nLen_64 : nBlk_64.length = 200 := by rfl
private def nBlk_65 : List ℕ := [4,1,9,4,5,2,8,9,8,7,7,3,5,6,1,2,5,4,7,6,4,9,1,0,83,2,10,4,7,5,1,4,9,1,3,4,7,4,7,2,1,9,10,32,64,2,5,6,0,4,9,7,6,3,6,5,8,160,5,10,4,0,9,4,7,2,6,2,9,2,3,7,3,7,7,5,2,7,3,8,1,0,1,8,3,9,4,65,4,3,7,1,0,6,6,4,3,9,4,1,5,8,5,3,8,48,6,5,0,7,6,7,7,5,6,4,10,3,2,4,7,64,4,3,4,6,4,8,6,6,5,8,5,1,0,2,3,2,3,6,3,5,3,2,4,3,7,10,4,2,1,0,1,0,2,6,6,6,1,0,9,2,8,3,1,0,6,9,2,1,0,3,7,5,5,3,1,0,7,3,1,4,2,1,0,6,7,1,2,7,5,9,3,64,8,3,4,1,0,8]
private lemma nOK_65 : checkNBlk sGrids 13000 nBlk_65 = true := by decide +kernel
private lemma nLen_65 : nBlk_65.length = 200 := by rfl
private def nBlk_66 : List ℕ := [5,2,3,1,0,2,3,2,8,6,2,6,3,9,7,6,1,0,1,0,1,0,1,0,3,1,0,80,2,8,1,5,0,8,4,3,2,7,3,114,2,7,7,1,0,4,8,6,83,10,8,1,0,9,9,1,0,2,6,0,2,3,9,3,6,9,5,2,9,8,3,2,1,0,144,1,0,2,9,4,9,6,1,0,4,6,1,0,9,2,3,0,1,0,3,6,8,3,9,3,2,1,7,2,1,0,5,9,8,0,9,7,2,6,4,1,0,9,1,0,2,10,4,3,9,8,2,5,2,9,9,9,4,6,65,2,0,6,2,10,2,1,0,1,0,6,4,3,9,4,1,0,3,1,9,2,3,3,1,2,4,7,2,1,2,2,5,6,82,9,1,0,3,4,1,0,5,1,0,1,0,4,9,145,2,4,0,3,2,2,6,5,8,6,5,8,10,3,4,1]
private lemma nOK_66 : checkNBlk sGrids 13200 nBlk_66 = true := by decide +kernel
private lemma nLen_66 : nBlk_66.length = 200 := by rfl
private def nBlk_67 : List ℕ := [8,10,7,1,0,5,9,6,6,8,10,2,2,3,145,4,5,2,4,7,3,2,5,7,4,5,8,4,6,8,6,9,1,5,8,9,1,0,7,5,7,2,7,5,4,0,6,9,8,7,9,7,1,0,6,0,9,0,9,3,8,5,2,9,7,5,3,1,9,4,7,4,3,8,9,7,4,1,0,6,2,9,4,8,1,2,3,9,4,9,0,9,2,7,5,1,7,3,9,4,1,0,7,8,2,7,4,3,9,9,4,4,9,6,4,5,66,6,1,9,0,3,9,2,2,3,160,5,1,5,4,5,112,5,1,3,3,2,6,1,0,8,4,4,6,10,6,8,3,3,2,2,1,5,2,6,3,2,5,4,3,8,2,3,10,5,2,6,9,1,7,4,2,3,8,7,10,1,0,10,7,7,0,8,0,5,2,1,0,2,3,8,7,3,4,10,2,5,8,3]
private lemma nOK_67 : checkNBlk sGrids 13400 nBlk_67 = true := by decide +kernel
private lemma nLen_67 : nBlk_67.length = 200 := by rfl
private def nBlk_68 : List ℕ := [2,1,0,7,6,9,0,6,5,5,8,9,4,2,2,1,0,0,8,3,8,2,5,5,7,2,8,9,1,0,6,8,5,8,0,5,1,0,2,6,1,0,4,1,3,9,3,7,9,7,8,3,5,1,0,2,8,3,2,6,7,5,3,4,2,113,3,2,8,5,1,0,7,1,3,4,6,2,3,1,0,7,1,0,2,3,3,2,8,3,5,9,1,8,6,7,4,7,5,1,0,8,1,0,7,6,7,6,6,2,8,2,8,99,6,8,2,3,5,8,6,10,6,10,1,0,1,0,8,5,8,1,0,2,3,4,5,5,8,2,4,2,3,2,6,4,2,0,8,6,2,6,168,7,1,0,1,0,1,0,0,1,0,4,5,1,0,0,9,1,0,117,7,7,4,3,7,5,7,7,2,5,2,2,166,4,0,3,3,8,4,4,7,4,4,5,3,1,0,2]
private lemma nOK_68 : checkNBlk sGrids 13600 nBlk_68 = true := by decide +kernel
private lemma nLen_68 : nBlk_68.length = 200 := by rfl
private def nBlk_69 : List ℕ := [5,9,4,4,6,4,6,5,4,2,5,6,4,2,1,0,3,6,1,8,5,9,1,0,8,7,5,5,5,0,4,146,7,3,4,8,1,5,3,6,2,6,8,8,7,7,0,6,0,1,3,3,2,2,4,1,5,5,4,3,4,8,9,4,6,4,8,1,0,7,9,3,6,6,5,6,1,0,0,4,5,7,5,5,4,147,5,9,7,8,1,7,6,5,3,9,4,0,4,8,4,8,4,2,8,8,6,160,8,6,3,9,2,8,7,2,6,7,8,0,3,5,4,7,7,1,3,4,0,5,1,0,8,6,4,5,2,2,3,8,8,6,9,7,7,9,96,9,0,3,10,1,0,5,6,176,5,4,114,2,3,10,7,8,8,3,3,128,3,3,82,6,7,5,1,2,7,3,6,5,7,0,6,3,5,2,5,3,6,5,1,0,4,6,7,6,0,6,9,1]
private lemma nOK_69 : checkNBlk sGrids 13800 nBlk_69 = true := by decide +kernel
private lemma nLen_69 : nBlk_69.length = 200 := by rfl
private def nBlk_70 : List ℕ := [1,0,8,2,4,3,1,0,5,3,9,8,3,4,2,5,1,2,1,0,8,4,0,6,7,2,7,6,10,1,0,2,8,2,2,7,8,8,3,4,1,0,2,2,112,1,1,0,2,1,0,6,2,4,3,8,9,1,0,3,10,5,8,1,0,6,3,1,0,4,2,3,5,3,2,3,5,3,5,5,10,8,164,6,0,1,0,4,6,1,0,8,1,6,4,0,10,3,7,5,8,5,3,2,8,4,4,7,6,3,0,5,9,1,6,6,0,9,1,0,9,6,6,6,2,5,7,131,8,3,8,7,3,4,1,0,2,7,2,1,0,6,2,6,8,163,4,5,2,8,4,1,0,1,0,1,0,1,0,7,115,8,2,1,4,4,3,2,4,4,5,2,7,9,2,7,4,1,0,3,3,9,1,0,5,8,4,7,5,1,0,8,10,6,2,4,3,4,8,1]
private lemma nOK_70 : checkNBlk sGrids 14000 nBlk_70 = true := by decide +kernel
private lemma nLen_70 : nBlk_70.length = 200 := by rfl
private def nBlk_71 : List ℕ := [0,0,6,4,8,3,4,7,8,5,0,4,1,8,3,5,6,5,2,8,0,1,7,100,5,4,5,8,7,4,5,2,2,5,3,4,5,1,5,9,8,2,7,4,2,2,1,0,0,4,9,4,4,10,5,4,1,7,5,1,0,2,3,0,7,3,9,3,6,3,2,7,8,6,9,5,1,0,5,2,7,3,2,6,3,7,6,6,6,8,4,6,7,2,6,0,8,1,4,2,3,5,7,7,4,8,8,4,3,0,5,3,3,4,8,0,10,6,7,6,9,3,7,8,1,3,147,2,8,3,5,10,8,8,2,7,96,145,48,3,7,5,1,0,3,2,2,5,0,1,0,3,3,4,8,4,6,9,4,7,1,1,0,9,3,5,8,5,0,7,3,3,3,2,2,10,5,4,3,5,7,3,3,7,4,5,2,6,1,0,2,8,0,5,2,9,32,80,6,8]
private lemma nOK_71 : checkNBlk sGrids 14200 nBlk_71 = true := by decide +kernel
private lemma nLen_71 : nBlk_71.length = 200 := by rfl
private def nBlk_72 : List ℕ := [3,1,0,1,2,1,0,6,2,2,0,5,8,5,8,5,2,2,3,1,5,0,5,1,1,0,3,3,4,2,3,1,0,0,1,2,2,2,8,9,9,1,0,2,1,0,2,4,4,8,1,0,1,0,8,6,3,1,1,0,6,1,0,0,0,2,6,0,4,2,4,6,8,3,4,2,8,5,2,3,1,0,5,2,8,7,6,8,5,2,7,2,2,6,4,2,3,8,1,0,3,7,8,2,8,0,1,0,0,134,1,0,5,6,10,4,4,3,5,4,6,9,7,9,6,2,6,7,3,7,2,4,1,8,7,5,1,0,2,4,1,7,1,5,2,6,5,8,3,4,150,5,3,1,0,7,6,4,3,1,0,2,1,5,6,2,8,8,1,6,8,4,83,2,5,6,1,0,4,3,5,0,2,129,4,10,4,5,1,0,1,0,10,2,9,4,7,1,6,4]
private lemma nOK_72 : checkNBlk sGrids 14400 nBlk_72 = true := by decide +kernel
private lemma nLen_72 : nBlk_72.length = 200 := by rfl
private def nBlk_73 : List ℕ := [10,6,4,8,5,4,7,4,1,0,6,0,5,2,0,5,9,2,9,3,7,7,3,3,2,5,4,4,1,7,9,9,1,0,83,9,3,3,1,1,0,0,5,3,4,3,5,7,8,8,8,7,7,5,7,3,11,9,7,5,0,4,1,0,5,1,5,6,7,3,4,8,7,7,8,6,0,3,7,4,6,2,8,1,7,6,6,2,7,0,4,3,1,0,5,151,6,6,5,4,1,7,1,0,0,6,3,8,2,8,2,4,5,3,3,7,4,8,0,3,2,1,7,1,0,1,0,10,3,6,0,8,3,9,2,1,5,134,1,0,11,1,2,6,7,4,3,9,4,1,0,7,6,3,4,2,8,1,0,3,4,3,4,5,5,8,1,0,3,6,3,1,0,7,7,0,7,6,7,7,3,4,3,8,4,5,6,0,7,4,6,4,5,2,5,8,7,2,3,7]
private lemma nOK_73 : checkNBlk sGrids 14600 nBlk_73 = true := by decide +kernel
private lemma nLen_73 : nBlk_73.length = 200 := by rfl
private def nBlk_74 : List ℕ := [6,3,3,10,5,6,9,7,1,0,0,6,1,0,5,7,6,132,2,3,8,9,7,6,2,5,2,6,6,6,10,99,10,1,0,2,3,7,10,1,0,1,0,7,11,3,4,2,8,0,1,0,3,5,3,4,167,4,0,9,1,0,1,0,5,7,5,2,7,0,8,8,11,5,3,1,0,6,6,4,64,4,1,0,2,8,3,4,5,7,8,3,1,8,7,3,5,6,8,1,0,2,8,8,4,0,10,145,64,3,2,8,4,4,0,4,1,0,2,2,3,7,5,3,7,1,0,11,7,3,6,7,4,0,1,0,4,3,10,2,0,7,11,4,8,7,8,8,5,4,6,2,8,7,1,0,2,5,5,3,0,6,5,1,3,5,3,4,10,8,6,1,0,4,6,1,2,6,11,11,3,4,8,7,4,2,6,3,2,1,0,7,0,6,2,9,6,8,8,3]
private lemma nOK_74 : checkNBlk sGrids 14800 nBlk_74 = true := by decide +kernel
private lemma nLen_74 : nBlk_74.length = 200 := by rfl
private def nBlk_75 : List ℕ := [1,0,2,1,0,6,10,6,11,1,0,4,4,5,4,1,0,1,0,6,7,3,4,8,2,11,3,5,4,2,3,2,3,4,99,4,0,1,0,1,0,7,11,8,1,0,1,0,6,6,10,8,2,0,8,7,3,5,5,5,5,8,3,4,9,7,10,4,0,5,0,6,7,5,6,9,11,6,5,3,5,6,8,10,11,6,2,3,3,7,3,2,8,8,32,7,10,2,11,6,7,1,0,10,7,4,1,3,8,130,1,0,1,0,4,144,9,8,3,2,6,2,2,4,3,48,5,2,4,7,3,6,4,4,1,0,1,0,0,8,6,3,1,0,2,7,6,1,3,8,8,8,2,2,4,2,3,5,10,1,0,4,6,4,5,9,7,1,0,3,1,0,2,8,9,3,2,9,7,8,11,4,11,4,5,0,3,1,0,2,3,6,7,3,4,5,2,3,7,5]
private lemma nOK_75 : checkNBlk sGrids 15000 nBlk_75 = true := by decide +kernel
private lemma nLen_75 : nBlk_75.length = 200 := by rfl
private def nBlk_76 : List ℕ := [82,1,0,3,1,0,2,2,3,4,3,1,0,2,5,11,5,7,5,4,8,2,4,0,2,5,3,5,1,0,4,6,7,4,2,4,1,0,3,1,5,8,3,7,3,11,5,4,8,1,0,2,2,7,4,2,4,4,2,6,6,3,2,11,6,4,1,0,2,5,8,0,5,2,0,2,7,1,0,3,3,5,6,1,0,1,7,2,1,0,1,0,6,0,8,9,132,8,3,10,4,6,8,2,0,8,1,2,3,10,1,0,6,7,5,7,8,4,1,0,198,7,1,0,8,0,4,4,7,3,3,4,1,6,4,5,8,3,3,32,8,1,0,11,9,2,5,6,3,5,9,5,6,5,2,8,5,5,3,11,1,0,6,2,65,9,11,5,2,6,0,9,8,2,7,9,6,9,1,0,4,8,4,1,0,6,4,1,1,0,6,3,3,3,2,2,4,6,3,8]
private lemma nOK_76 : checkNBlk sGrids 15200 nBlk_76 = true := by decide +kernel
private lemma nLen_76 : nBlk_76.length = 200 := by rfl
private def nBlk_77 : List ℕ := [5,2,2,2,0,7,8,6,3,1,0,0,10,2,7,5,1,0,1,0,8,2,3,2,5,5,4,8,1,4,7,3,3,8,2,5,5,0,1,0,6,8,4,7,6,6,1,4,5,4,0,4,0,10,9,5,4,5,7,2,10,5,2,8,6,8,3,8,10,10,2,5,8,2,6,2,5,1,0,0,5,6,5,8,7,6,8,5,1,0,1,0,3,5,5,4,2,8,3,5,5,3,3,3,9,2,3,1,0,3,0,1,0,0,7,8,3,3,2,7,1,0,9,6,9,5,4,8,2,6,7,2,3,8,7,6,146,7,7,4,7,10,7,5,0,4,1,0,5,5,8,6,5,4,5,6,7,2,8,11,8,7,8,2,4,3,2,2,5,0,7,2,1,0,2,11,7,9,1,0,151,1,0,4,7,4,1,0,6,1,0,5,165,6,7,6,4,2,0,7]
private lemma nOK_77 : checkNBlk sGrids 15400 nBlk_77 = true := by decide +kernel
private lemma nLen_77 : nBlk_77.length = 200 := by rfl
private def nBlk_78 : List ℕ := [7,5,3,7,3,7,6,10,7,4,1,0,1,7,9,4,8,3,8,8,4,5,3,5,3,8,2,6,8,5,8,3,8,6,6,7,2,1,4,6,1,4,0,5,149,5,6,4,5,8,4,6,0,4,8,5,8,5,7,7,6,7,6,3,5,2,8,5,8,2,3,7,9,10,6,7,5,8,2,5,8,3,1,0,1,0,3,2,134,2,5,6,3,5,0,10,2,7,0,5,5,3,1,0,1,0,7,4,3,6,9,6,0,7,3,4,8,0,8,5,4,114,3,8,9,4,4,7,3,6,8,7,7,7,6,2,4,7,5,3,2,3,5,8,0,5,2,8,5,8,1,0,5,8,11,1,5,6,3,6,3,1,0,6,8,8,2,8,64,4,5,3,8,6,1,8,7,6,6,8,8,1,0,6,3,7,7,2,1,6,3,8,4,6,8,7,8,5,8,7]
private lemma nOK_78 : checkNBlk sGrids 15600 nBlk_78 = true := by decide +kernel
private lemma nLen_78 : nBlk_78.length = 200 := by rfl
private def nBlk_79 : List ℕ := [4,10,5,0,2,4,6,11,1,0,10,5,100,3,7,1,3,4,7,1,0,1,3,2,0,2,4,2,3,1,4,6,10,5,8,10,2,7,1,0,1,0,1,0,7,4,7,8,10,2,5,1,0,11,8,2,7,5,3,10,2,11,5,4,1,0,6,4,5,4,1,0,179,3,5,1,0,4,2,6,7,2,3,6,6,2,7,2,10,2,3,9,9,1,0,3,1,0,4,7,3,6,1,0,6,1,0,5,7,0,5,3,8,5,7,8,11,4,4,4,6,8,7,8,8,10,7,6,8,6,5,6,163,8,6,5,11,4,1,8,6,9,6,0,3,6,8,2,5,9,6,5,8,5,8,2,8,3,2,1,2,164,1,8,3,2,2,3,3,3,1,0,5,8,8,1,0,8,0,3,1,0,0,5,8,2,96,8,2,4,4,7,3,0,6,10,7,48,5,6]
private lemma nOK_79 : checkNBlk sGrids 15800 nBlk_79 = true := by decide +kernel
private lemma nLen_79 : nBlk_79.length = 200 := by rfl
private def nBlk_80 : List ℕ := [7,3,5,6,5,3,8,48,6,2,9,11,81,80,4,3,0,3,7,0,3,167,2,7,1,0,4,7,7,6,8,3,2,4,2,10,4,7,3,0,5,11,3,4,3,2,6,5,0,7,6,6,3,9,3,1,5,2,6,4,1,5,4,9,1,0,2,145,5,4,2,6,1,0,113,4,8,6,5,5,2,1,0,11,4,1,7,3,4,4,8,2,3,3,7,1,6,1,3,3,1,0,6,2,1,0,1,7,6,2,8,5,3,8,4,5,5,4,1,0,5,4,1,0,1,4,11,6,5,6,7,10,1,7,2,5,64,129,5,4,7,8,2,8,7,5,6,3,1,7,0,8,5,9,10,10,5,2,2,5,4,5,9,2,2,3,4,7,0,9,6,4,1,0,0,0,3,2,1,7,4,80,7,117,11,3,4,6,7,3,10,9,1,0,6,6,5,7,10,7]
private lemma nOK_80 : checkNBlk sGrids 16000 nBlk_80 = true := by decide +kernel
private lemma nLen_80 : nBlk_80.length = 200 := by rfl
private def nBlk_81 : List ℕ := [6,3,4,9,6,6,5,8,3,6,2,3,2,3,2,9,32,2,4,4,3,9,5,3,10,1,6,1,7,6,2,4,1,0,3,8,6,3,2,10,7,2,7,4,3,1,0,1,6,145,3,7,4,11,2,8,1,0,8,3,8,6,7,3,5,7,2,11,0,1,0,4,1,2,9,9,2,5,8,1,0,1,0,6,8,2,3,2,1,0,10,1,0,7,9,8,3,6,5,2,3,0,2,6,4,5,6,6,2,2,5,161,0,1,1,0,10,1,0,7,4,4,5,1,1,0,7,7,2,2,1,5,4,5,9,3,11,5,3,1,0,4,4,1,0,0,3,6,6,11,100,2,4,5,2,3,115,2,6,7,8,2,5,7,9,2,7,0,32,1,0,4,1,4,6,7,1,0,4,2,1,0,5,6,8,9,6,4,9,8,130,6,4,3,1,0,5,5,6,2]
private lemma nOK_81 : checkNBlk sGrids 16200 nBlk_81 = true := by decide +kernel
private lemma nLen_81 : nBlk_81.length = 200 := by rfl
private def nBlk_82 : List ℕ := [2,3,4,2,7,5,3,8,8,4,8,2,7,9,1,1,4,2,3,7,2,1,0,5,6,4,1,0,5,8,4,7,1,6,5,1,0,4,9,6,7,1,2,8,5,113,3,4,5,5,6,7,7,4,5,7,6,1,0,2,5,11,8,1,5,9,2,4,6,10,49,2,11,1,1,0,9,5,7,3,4,1,0,2,4,4,1,0,10,4,7,5,3,6,8,3,3,3,1,0,8,6,5,8,4,9,3,3,7,2,6,2,6,7,4,7,3,3,4,6,5,4,2,5,1,4,1,3,6,4,4,1,0,3,7,6,10,1,0,2,7,0,7,7,2,7,3,8,3,5,5,5,5,3,5,5,0,2,11,1,0,2,7,6,5,7,7,5,8,4,10,2,5,0,11,5,0,3,0,10,7,2,8,5,3,7,7,1,0,6,6,3,2,7,6,4,1,0,5,7]
private lemma nOK_82 : checkNBlk sGrids 16400 nBlk_82 = true := by decide +kernel
private lemma nLen_82 : nBlk_82.length = 200 := by rfl
private def nBlk_83 : List ℕ := [3,10,5,3,10,3,7,1,0,0,145,2,3,2,6,3,5,9,2,6,9,5,3,3,6,4,1,0,1,0,4,11,11,4,0,6,10,0,5,7,5,7,2,6,5,6,4,7,9,2,0,4,8,3,5,3,2,1,0,3,3,6,7,10,1,0,6,4,2,8,2,1,0,4,4,6,1,2,4,3,1,0,3,1,0,1,0,2,2,3,9,4,1,0,49,1,3,5,7,6,3,6,1,0,6,3,4,2,6,0,6,97,10,6,4,4,8,5,6,0,2,5,1,0,2,2,7,4,10,5,2,4,6,1,0,1,0,8,7,6,1,0,5,5,2,0,7,2,5,7,3,4,1,0,2,131,7,5,7,1,0,2,1,6,6,2,4,5,2,1,0,6,10,5,4,2,1,0,9,5,1,0,7,1,0,1,0,7,9,9,7,0,4,10,6,6,5,4,5,4]
private lemma nOK_83 : checkNBlk sGrids 16600 nBlk_83 = true := by decide +kernel
private lemma nLen_83 : nBlk_83.length = 200 := by rfl
private def nBlk_84 : List ℕ := [3,2,6,4,4,3,4,49,3,2,3,6,7,4,3,2,1,4,6,7,6,3,8,4,1,0,7,49,8,4,1,0,6,4,7,2,6,6,6,9,164,5,3,176,7,7,4,3,3,3,1,0,10,3,3,6,8,6,5,9,4,3,6,5,10,5,3,4,7,6,2,5,8,2,7,3,5,3,7,2,5,6,80,1,0,1,2,6,1,0,6,6,7,6,1,0,4,5,6,6,6,1,0,99,6,5,3,2,8,7,48,97,2,2,2,7,7,0,2,4,4,4,1,0,4,113,3,1,0,1,0,2,5,4,1,0,7,11,2,11,2,4,6,7,4,11,1,0,5,3,8,11,4,8,5,1,0,1,0,7,4,6,0,7,8,7,5,4,5,1,0,2,3,7,5,1,0,5,3,3,4,2,4,7,9,6,1,0,3,2,4,2,3,5,0,4,1,7,3,165]
private lemma nOK_84 : checkNBlk sGrids 16800 nBlk_84 = true := by decide +kernel
private lemma nLen_84 : nBlk_84.length = 200 := by rfl
private def nBlk_85 : List ℕ := [7,82,4,9,3,2,1,0,3,2,4,7,5,6,2,163,11,5,5,6,1,3,0,4,7,0,9,6,0,1,0,7,2,9,4,7,2,2,9,4,6,4,3,2,9,5,7,1,0,10,7,1,1,0,1,0,10,2,1,0,4,1,5,2,3,4,4,7,1,2,115,3,1,2,0,9,7,6,1,0,82,3,2,8,1,0,2,1,1,0,4,5,9,3,3,5,6,5,3,3,2,1,0,7,5,6,6,2,3,4,5,4,10,96,6,7,3,4,4,3,7,5,7,6,0,10,116,3,7,2,10,8,6,6,5,3,4,65,8,6,7,11,3,9,1,0,3,1,4,3,5,1,0,8,6,3,4,3,7,2,7,2,7,2,2,4,6,7,11,4,3,11,5,2,1,0,1,0,1,0,0,2,3,5,2,3,5,11,1,0,5,6,7,165,6,64,1,0,3,1]
private lemma nOK_85 : checkNBlk sGrids 17000 nBlk_85 = true := by decide +kernel
private lemma nLen_85 : nBlk_85.length = 200 := by rfl
private def nBlk_86 : List ℕ := [0,7,48,8,11,5,5,2,0,3,4,2,6,9,3,1,0,4,3,5,2,8,1,0,1,0,1,0,7,1,0,9,4,5,4,1,0,1,6,0,4,3,2,1,3,7,0,2,3,6,2,3,6,7,6,7,7,7,8,3,5,3,1,0,1,3,4,183,1,4,0,5,6,3,2,129,4,6,7,2,0,11,4,2,6,5,3,6,4,1,0,8,3,3,1,5,1,6,1,0,2,4,6,1,6,2,5,6,11,2,5,3,1,2,5,1,2,3,5,9,7,1,0,4,1,7,2,7,1,0,2,1,5,6,6,6,80,5,2,1,3,1,0,4,7,1,0,6,5,7,8,7,5,1,0,9,6,2,2,6,5,7,4,7,8,7,1,6,2,129,5,10,5,0,0,5,2,4,9,5,4,5,2,1,5,3,4,4,2,5,2,1,0,11,201,11,7,1,4,0]
private lemma nOK_86 : checkNBlk sGrids 17200 nBlk_86 = true := by decide +kernel
private lemma nLen_86 : nBlk_86.length = 200 := by rfl
private def nBlk_87 : List ℕ := [9,4,3,6,0,2,0,3,9,3,5,7,0,7,4,3,11,4,8,3,1,0,7,4,3,7,4,9,7,6,3,4,6,9,5,5,8,5,7,8,2,3,7,9,7,5,7,5,7,6,2,3,8,7,7,1,0,2,4,7,4,8,7,3,4,1,0,7,6,8,7,6,2,4,2,7,3,7,113,4,2,8,5,0,7,2,7,1,0,7,0,5,3,7,162,1,0,7,3,9,1,0,2,5,1,0,2,5,5,2,10,8,3,5,7,7,2,6,3,4,8,1,0,130,1,0,5,49,2,1,0,1,0,4,115,9,6,3,0,4,7,2,7,1,0,6,0,98,4,2,4,2,5,6,3,4,6,0,5,4,6,5,3,2,5,6,7,0,4,5,5,5,1,3,4,5,3,2,1,0,0,8,7,2,8,7,2,2,4,3,5,6,1,0,5,6,3,113,1,0]
private lemma nOK_87 : checkNBlk sGrids 17400 nBlk_87 = true := by decide +kernel
private lemma nLen_87 : nBlk_87.length = 200 := by rfl
private def nBlk_88 : List ℕ := [117,3,2,4,1,0,3,7,162,6,7,163,5,5,0,5,7,1,7,7,6,2,2,7,48,9,2,2,7,4,4,9,5,3,7,3,1,0,2,6,4,7,1,0,0,6,3,7,3,7,6,7,48,1,0,3,5,0,7,4,8,2,5,2,4,3,2,6,7,7,6,2,7,0,4,4,1,0,1,7,2,1,7,4,5,6,1,0,6,3,6,6,9,6,3,9,0,8,5,7,2,4,6,6,2,8,4,10,3,9,6,6,97,2,0,1,0,11,7,1,0,1,0,3,8,3,1,3,1,0,3,7,5,5,3,0,2,65,32,4,8,4,8,3,4,1,6,6,4,3,4,1,6,4,2,9,4,99,4,2,5,2,10,3,10,7,7,5,2,6,0,7,4,2,1,0,5,5,3,4,4,2,6,7,0,5,11,7,1,0,2,8,2,6,5,2,1,6,6,2]
private lemma nOK_88 : checkNBlk sGrids 17600 nBlk_88 = true := by decide +kernel
private lemma nLen_88 : nBlk_88.length = 200 := by rfl
private def nBlk_89 : List ℕ := [5,1,146,4,5,1,0,1,2,3,1,0,7,5,1,0,4,161,7,11,4,8,7,1,0,5,6,5,2,3,1,0,5,1,3,4,7,5,5,3,8,0,4,6,0,0,7,65,11,4,3,4,7,10,6,10,9,3,3,0,4,6,5,6,1,6,9,9,9,2,5,7,4,9,2,8,3,4,4,5,2,3,4,5,1,0,0,6,3,1,0,8,6,2,2,4,0,4,5,2,11,6,4,8,2,4,5,0,6,5,0,49,128,6,3,2,3,6,0,1,0,4,2,2,6,3,177,4,3,5,1,0,9,3,1,0,5,1,1,0,4,2,1,5,4,4,2,3,5,6,6,6,8,7,3,5,1,0,5,4,9,1,0,4,5,82,10,2,5,2,1,0,1,6,11,5,1,5,3,2,8,2,4,6,2,0,6,8,2,4,2,3,9,2,1,0,1,0,2,1]
private lemma nOK_89 : checkNBlk sGrids 17800 nBlk_89 = true := by decide +kernel
private lemma nLen_89 : nBlk_89.length = 200 := by rfl
private def nBlk_90 : List ℕ := [0,4,7,1,5,1,0,8,1,0,3,1,2,1,0,11,5,3,5,2,6,6,7,9,3,4,3,5,0,8,5,4,3,3,1,0,0,6,5,9,11,6,8,2,2,3,2,3,6,1,0,3,3,4,2,7,2,3,1,0,0,1,0,2,6,133,1,4,6,5,6,1,0,6,5,1,0,3,6,7,3,5,2,8,7,4,11,97,6,2,1,2,10,7,9,5,3,1,0,10,2,2,6,5,1,6,1,0,3,10,2,9,2,1,0,3,2,2,2,3,5,5,2,7,6,1,6,1,0,4,0,1,1,0,6,2,4,1,0,5,6,4,5,3,10,4,4,0,10,2,1,0,10,5,4,6,3,3,0,3,1,2,6,4,3,8,100,2,4,4,2,2,6,4,7,8,1,0,5,2,2,6,4,0,2,1,0,0,5,0,4,3,1,1,4,1,0,4,7,1]
private lemma nOK_90 : checkNBlk sGrids 18000 nBlk_90 = true := by decide +kernel
private lemma nLen_90 : nBlk_90.length = 200 := by rfl
private def nBlk_91 : List ℕ := [0,4,5,2,0,7,3,5,6,6,11,8,7,3,1,0,5,8,1,0,6,11,2,3,5,6,9,5,3,2,1,4,4,6,3,117,5,1,0,4,0,2,3,0,1,0,8,0,1,0,9,10,4,8,5,3,1,0,0,5,7,5,5,6,7,2,5,6,96,5,8,2,6,9,11,4,3,7,4,7,1,0,4,6,5,4,1,0,2,4,6,5,3,2,4,6,5,6,9,2,0,7,7,1,3,4,6,2,1,0,5,3,4,10,1,0,5,4,5,5,3,5,1,0,4,2,1,4,113,3,10,2,8,6,7,9,8,4,3,97,1,5,4,3,4,9,4,3,3,6,6,4,2,83,3,8,5,3,6,5,6,5,6,11,5,3,48,1,0,3,9,3,1,4,5,4,2,9,98,1,0,3,5,6,1,2,2,4,8,8,9,1,0,32,2,2,4,0,10,4]
private lemma nOK_91 : checkNBlk sGrids 18200 nBlk_91 = true := by decide +kernel
private lemma nLen_91 : nBlk_91.length = 200 := by rfl
private def nBlk_92 : List ℕ := [1,0,0,2,10,5,3,4,2,1,0,7,2,2,3,5,6,5,1,0,7,4,2,5,0,6,7,3,1,0,6,9,6,32,2,0,5,1,0,8,5,2,3,4,10,9,2,2,10,1,0,9,8,3,6,11,6,0,8,147,3,1,0,0,3,11,6,3,5,3,6,2,4,3,5,5,9,6,6,2,6,7,0,8,10,4,1,0,4,4,4,3,2,6,1,0,2,5,11,3,7,6,3,6,4,9,9,1,0,1,0,4,3,3,5,2,6,3,2,3,4,3,5,0,162,5,3,6,8,2,6,0,5,1,0,164,5,3,2,129,1,0,9,6,1,0,8,4,3,6,0,6,2,6,4,7,2,4,5,6,3,0,3,5,2,6,5,2,0,8,8,3,6,0,3,6,4,2,2,1,0,8,1,0,2,4,2,2,5,6,2,6,1,0,6,5,4,1,0,1]
private lemma nOK_92 : checkNBlk sGrids 18400 nBlk_92 = true := by decide +kernel
private lemma nLen_92 : nBlk_92.length = 200 := by rfl
private def nBlk_93 : List ℕ := [0,1,0,0,7,4,1,0,6,6,5,130,10,2,2,2,10,1,3,6,5,5,5,4,10,2,65,2,1,0,1,4,11,9,6,4,2,116,4,2,1,0,1,0,5,6,11,2,7,4,5,1,0,4,1,0,8,5,4,7,4,2,1,0,3,1,0,7,5,64,5,6,0,134,114,4,1,0,2,4,4,7,82,2,6,4,3,4,4,9,4,5,5,1,0,3,9,3,1,0,6,9,10,9,11,1,0,4,5,2,4,4,6,7,9,6,11,4,11,5,0,6,3,6,6,4,11,1,6,2,4,4,3,6,48,5,10,11,4,5,1,5,4,4,1,0,6,8,2,5,4,2,6,8,6,7,6,1,9,1,3,8,2,6,0,10,1,0,3,9,176,3,3,6,6,3,5,6,0,99,3,11,1,0,6,8,4,6,0,2,7,7,4,11,2,5,8,2,3,6]
private lemma nOK_93 : checkNBlk sGrids 18600 nBlk_93 = true := by decide +kernel
private lemma nLen_93 : nBlk_93.length = 200 := by rfl
private def nBlk_94 : List ℕ := [5,11,1,0,2,5,3,5,2,4,3,5,1,0,3,6,2,7,2,1,0,0,4,1,0,2,5,0,3,8,6,1,0,2,8,3,2,4,4,5,1,0,11,5,5,2,114,5,1,0,3,1,0,0,3,1,0,6,10,9,1,0,3,2,4,3,4,5,2,8,6,2,8,6,7,2,6,5,1,0,5,0,3,4,0,3,1,0,6,2,1,0,3,2,4,0,5,11,5,5,2,4,0,4,5,3,3,7,1,0,6,1,5,3,0,1,0,3,3,2,2,0,4,6,9,2,3,4,2,7,2,0,4,4,5,0,5,32,5,7,1,0,1,5,0,1,0,2,4,3,2,2,5,4,5,116,6,4,2,3,32,3,1,0,4,1,0,3,5,8,2,2,1,2,0,0,6,5,2,4,1,0,2,2,3,1,0,0,1,4,4,2,8,1,0,8,2,3,1,0]
private lemma nOK_94 : checkNBlk sGrids 18800 nBlk_94 = true := by decide +kernel
private lemma nLen_94 : nBlk_94.length = 200 := by rfl
private def nBlk_95 : List ℕ := [0,6,32,80,5,1,1,0,3,6,10,1,3,4,2,7,131,10,3,4,5,5,0,4,2,9,2,2,6,5,0,4,2,5,132,6,8,4,3,1,0,1,0,0,6,7,3,1,0,2,10,8,9,9,5,6,7,7,3,7,4,4,2,0,1,0,3,9,8,3,8,9,1,2,10,65,3,2,0,7,3,4,8,2,2,8,6,5,4,5,5,6,1,0,0,6,5,3,1,0,0,5,3,5,4,6,2,3,4,5,4,2,9,4,8,98,3,5,4,0,5,1,0,2,8,5,1,5,3,4,65,2,3,6,2,6,7,5,1,0,48,2,4,2,8,4,1,0,5,1,0,5,6,8,3,4,1,0,1,0,1,0,2,11,3,3,3,2,8,4,7,9,2,2,4,2,4,1,0,177,4,2,1,0,6,11,7,1,3,5,1,0,7,2,3,4,1,2,5,11]
private lemma nOK_95 : checkNBlk sGrids 19000 nBlk_95 = true := by decide +kernel
private lemma nLen_95 : nBlk_95.length = 200 := by rfl
private def nBlk_96 : List ℕ := [4,5,4,1,2,6,3,6,1,0,6,2,1,0,5,7,4,6,5,1,5,4,5,5,5,8,1,0,6,2,2,2,7,1,1,3,3,1,5,4,9,80,5,5,1,0,5,0,4,4,5,5,3,2,8,9,3,9,49,2,4,7,5,3,0,5,2,4,1,0,1,2,9,4,1,0,7,2,1,3,5,4,0,3,5,3,1,0,3,7,5,5,1,0,2,0,0,10,9,7,2,2,7,4,8,4,8,4,7,1,0,160,4,133,8,1,0,3,5,6,3,2,6,4,8,7,4,9,2,6,3,3,1,0,7,4,1,4,11,3,8,3,5,1,0,4,4,2,2,3,2,3,8,2,1,3,8,9,2,1,0,5,1,1,0,1,0,4,1,0,3,5,8,4,0,3,9,3,7,10,1,10,2,5,0,2,5,3,3,4,4,3,5,0,5,5,3,1,0,5]
private lemma nOK_96 : checkNBlk sGrids 19200 nBlk_96 = true := by decide +kernel
private lemma nLen_96 : nBlk_96.length = 200 := by rfl
private def nBlk_97 : List ℕ := [1,0,4,65,5,8,2,6,1,2,5,1,0,9,2,2,2,5,7,1,2,3,0,5,3,5,8,5,0,1,0,1,0,9,5,1,0,7,6,6,3,2,3,3,5,5,1,0,3,8,1,0,2,2,9,5,3,1,5,4,3,2,6,8,2,4,4,1,0,0,4,1,4,6,9,5,1,0,3,2,3,98,3,8,7,10,2,3,2,2,1,1,0,3,4,0,4,7,3,8,2,1,0,1,1,0,4,2,4,8,4,8,3,2,11,1,0,4,4,65,4,3,1,0,0,2,3,8,1,0,3,6,8,4,3,7,1,0,11,6,1,5,3,2,10,2,6,2,3,8,8,6,2,9,8,0,4,8,1,0,1,0,1,0,3,3,2,1,0,6,4,8,9,3,0,3,3,2,1,0,5,1,0,4,5,6,2,4,5,4,5,4,1,0,5,2,5,8,3,4]
private lemma nOK_97 : checkNBlk sGrids 19400 nBlk_97 = true := by decide +kernel
private lemma nLen_97 : nBlk_97.length = 200 := by rfl
private def nBlk_98 : List ℕ := [1,1,0,10,4,4,1,2,8,8,1,0,4,2,1,4,49,11,128,4,4,3,1,0,6,8,100,5,1,0,2,4,9,3,4,4,5,9,2,10,3,2,2,3,1,1,0,3,4,4,7,7,11,1,0,1,1,1,0,4,4,3,11,2,3,7,10,10,80,3,10,3,5,6,4,7,4,10,1,0,5,3,7,3,7,4,2,4,6,66,11,5,3,3,4,3,2,5,2,2,8,6,7,5,3,2,5,6,2,6,2,4,2,1,0,0,3,10,3,0,1,0,10,1,0,1,0,1,0,2,4,3,6,3,2,11,2,7,7,10,4,1,3,9,1,3,2,5,2,1,0,1,4,6,6,4,8,2,3,11,2,4,0,4,3,1,3,3,4,2,9,5,1,4,0,1,0,9,5,4,3,2,3,2,1,0,4,3,1,0,3,6,4,10,4,3,4,0,2,0]
private lemma nOK_98 : checkNBlk sGrids 19600 nBlk_98 = true := by decide +kernel
private lemma nLen_98 : nBlk_98.length = 200 := by rfl
private def nBlk_99 : List ℕ := [3,7,2,4,3,9,3,2,10,3,2,1,0,4,4,0,8,4,6,9,7,10,1,2,4,1,0,4,3,2,10,2,2,2,3,3,11,5,1,0,1,0,1,0,1,0,1,0,1,0,7,3,2,1,1,2,10,131,1,1,2,0,3,0,11,8,1,1,0,2,1,0,8,4,2,1,0,1,0,5,3,5,2,5,1,0,1,0,2,1,0,0,8,2,0,6,6,1,0,2,2,8,3,1,0,3,7,82,1,0,4,4,7,7,1,0,0,114,5,10,11,162,6,7,9,2,9,3,4,1,3,1,0,5,5,114,3,32,3,3,1,0,1,3,8,2,5,11,3,4,4,2,6,4,3,10,5,4,6,4,1,3,7,4,2,4,1,3,8,3,2,3,5,32,5,9,2,10,3,1,2,4,1,0,8,1,0,3,3,3,5,4,2,3,2,2,0,4,6,3]
private lemma nOK_99 : checkNBlk sGrids 19800 nBlk_99 = true := by decide +kernel
private lemma nLen_99 : nBlk_99.length = 200 := by rfl
private def nBlk_100 : List ℕ := [8,2,3,2,2,4,6,1,0,9,1,0,6,2,3,8,1,0,1,0,0,3,9,1,0,11,2,7,1,0,3,7,2,11,2,0,2,10,3,5,5,1,0,2,8,3,3,1,0,1,0,1,0,2,2,5,5,2,1,0,4,5,1,0,2,5,4,2,1,0,0,6,1,0,0,4,11,5,5,1,0,165,1,0,2,3,2,0]
private lemma nOK_100 : checkNBlk sGrids 20000 nBlk_100 = true := by decide +kernel
private lemma nLen_100 : nBlk_100.length = 88 := by rfl

private lemma nGroup_0 {n : ℕ} (hn1 : 0 ≤ n) (hn2 : n ≤ 3999) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  by_cases h_0 : n ≤ 199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_0 0 n (by omega) (by rw [nLen_0]; omega) nOK_0
  by_cases h_1 : n ≤ 399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_1 200 n (by omega) (by rw [nLen_1]; omega) nOK_1
  by_cases h_2 : n ≤ 599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_2 400 n (by omega) (by rw [nLen_2]; omega) nOK_2
  by_cases h_3 : n ≤ 799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_3 600 n (by omega) (by rw [nLen_3]; omega) nOK_3
  by_cases h_4 : n ≤ 999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_4 800 n (by omega) (by rw [nLen_4]; omega) nOK_4
  by_cases h_5 : n ≤ 1199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_5 1000 n (by omega) (by rw [nLen_5]; omega) nOK_5
  by_cases h_6 : n ≤ 1399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_6 1200 n (by omega) (by rw [nLen_6]; omega) nOK_6
  by_cases h_7 : n ≤ 1599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_7 1400 n (by omega) (by rw [nLen_7]; omega) nOK_7
  by_cases h_8 : n ≤ 1799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_8 1600 n (by omega) (by rw [nLen_8]; omega) nOK_8
  by_cases h_9 : n ≤ 1999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_9 1800 n (by omega) (by rw [nLen_9]; omega) nOK_9
  by_cases h_10 : n ≤ 2199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_10 2000 n (by omega) (by rw [nLen_10]; omega) nOK_10
  by_cases h_11 : n ≤ 2399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_11 2200 n (by omega) (by rw [nLen_11]; omega) nOK_11
  by_cases h_12 : n ≤ 2599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_12 2400 n (by omega) (by rw [nLen_12]; omega) nOK_12
  by_cases h_13 : n ≤ 2799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_13 2600 n (by omega) (by rw [nLen_13]; omega) nOK_13
  by_cases h_14 : n ≤ 2999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_14 2800 n (by omega) (by rw [nLen_14]; omega) nOK_14
  by_cases h_15 : n ≤ 3199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_15 3000 n (by omega) (by rw [nLen_15]; omega) nOK_15
  by_cases h_16 : n ≤ 3399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_16 3200 n (by omega) (by rw [nLen_16]; omega) nOK_16
  by_cases h_17 : n ≤ 3599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_17 3400 n (by omega) (by rw [nLen_17]; omega) nOK_17
  by_cases h_18 : n ≤ 3799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_18 3600 n (by omega) (by rw [nLen_18]; omega) nOK_18
  exact checkNBlk_sound sGrids sGrids_sound nBlk_19 3800 n (by omega) (by rw [nLen_19]; omega) nOK_19

private lemma nGroup_1 {n : ℕ} (hn1 : 4000 ≤ n) (hn2 : n ≤ 7999) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  by_cases h_20 : n ≤ 4199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_20 4000 n (by omega) (by rw [nLen_20]; omega) nOK_20
  by_cases h_21 : n ≤ 4399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_21 4200 n (by omega) (by rw [nLen_21]; omega) nOK_21
  by_cases h_22 : n ≤ 4599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_22 4400 n (by omega) (by rw [nLen_22]; omega) nOK_22
  by_cases h_23 : n ≤ 4799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_23 4600 n (by omega) (by rw [nLen_23]; omega) nOK_23
  by_cases h_24 : n ≤ 4999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_24 4800 n (by omega) (by rw [nLen_24]; omega) nOK_24
  by_cases h_25 : n ≤ 5199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_25 5000 n (by omega) (by rw [nLen_25]; omega) nOK_25
  by_cases h_26 : n ≤ 5399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_26 5200 n (by omega) (by rw [nLen_26]; omega) nOK_26
  by_cases h_27 : n ≤ 5599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_27 5400 n (by omega) (by rw [nLen_27]; omega) nOK_27
  by_cases h_28 : n ≤ 5799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_28 5600 n (by omega) (by rw [nLen_28]; omega) nOK_28
  by_cases h_29 : n ≤ 5999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_29 5800 n (by omega) (by rw [nLen_29]; omega) nOK_29
  by_cases h_30 : n ≤ 6199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_30 6000 n (by omega) (by rw [nLen_30]; omega) nOK_30
  by_cases h_31 : n ≤ 6399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_31 6200 n (by omega) (by rw [nLen_31]; omega) nOK_31
  by_cases h_32 : n ≤ 6599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_32 6400 n (by omega) (by rw [nLen_32]; omega) nOK_32
  by_cases h_33 : n ≤ 6799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_33 6600 n (by omega) (by rw [nLen_33]; omega) nOK_33
  by_cases h_34 : n ≤ 6999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_34 6800 n (by omega) (by rw [nLen_34]; omega) nOK_34
  by_cases h_35 : n ≤ 7199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_35 7000 n (by omega) (by rw [nLen_35]; omega) nOK_35
  by_cases h_36 : n ≤ 7399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_36 7200 n (by omega) (by rw [nLen_36]; omega) nOK_36
  by_cases h_37 : n ≤ 7599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_37 7400 n (by omega) (by rw [nLen_37]; omega) nOK_37
  by_cases h_38 : n ≤ 7799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_38 7600 n (by omega) (by rw [nLen_38]; omega) nOK_38
  exact checkNBlk_sound sGrids sGrids_sound nBlk_39 7800 n (by omega) (by rw [nLen_39]; omega) nOK_39

private lemma nGroup_2 {n : ℕ} (hn1 : 8000 ≤ n) (hn2 : n ≤ 11999) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  by_cases h_40 : n ≤ 8199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_40 8000 n (by omega) (by rw [nLen_40]; omega) nOK_40
  by_cases h_41 : n ≤ 8399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_41 8200 n (by omega) (by rw [nLen_41]; omega) nOK_41
  by_cases h_42 : n ≤ 8599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_42 8400 n (by omega) (by rw [nLen_42]; omega) nOK_42
  by_cases h_43 : n ≤ 8799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_43 8600 n (by omega) (by rw [nLen_43]; omega) nOK_43
  by_cases h_44 : n ≤ 8999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_44 8800 n (by omega) (by rw [nLen_44]; omega) nOK_44
  by_cases h_45 : n ≤ 9199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_45 9000 n (by omega) (by rw [nLen_45]; omega) nOK_45
  by_cases h_46 : n ≤ 9399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_46 9200 n (by omega) (by rw [nLen_46]; omega) nOK_46
  by_cases h_47 : n ≤ 9599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_47 9400 n (by omega) (by rw [nLen_47]; omega) nOK_47
  by_cases h_48 : n ≤ 9799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_48 9600 n (by omega) (by rw [nLen_48]; omega) nOK_48
  by_cases h_49 : n ≤ 9999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_49 9800 n (by omega) (by rw [nLen_49]; omega) nOK_49
  by_cases h_50 : n ≤ 10199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_50 10000 n (by omega) (by rw [nLen_50]; omega) nOK_50
  by_cases h_51 : n ≤ 10399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_51 10200 n (by omega) (by rw [nLen_51]; omega) nOK_51
  by_cases h_52 : n ≤ 10599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_52 10400 n (by omega) (by rw [nLen_52]; omega) nOK_52
  by_cases h_53 : n ≤ 10799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_53 10600 n (by omega) (by rw [nLen_53]; omega) nOK_53
  by_cases h_54 : n ≤ 10999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_54 10800 n (by omega) (by rw [nLen_54]; omega) nOK_54
  by_cases h_55 : n ≤ 11199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_55 11000 n (by omega) (by rw [nLen_55]; omega) nOK_55
  by_cases h_56 : n ≤ 11399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_56 11200 n (by omega) (by rw [nLen_56]; omega) nOK_56
  by_cases h_57 : n ≤ 11599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_57 11400 n (by omega) (by rw [nLen_57]; omega) nOK_57
  by_cases h_58 : n ≤ 11799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_58 11600 n (by omega) (by rw [nLen_58]; omega) nOK_58
  exact checkNBlk_sound sGrids sGrids_sound nBlk_59 11800 n (by omega) (by rw [nLen_59]; omega) nOK_59

private lemma nGroup_3 {n : ℕ} (hn1 : 12000 ≤ n) (hn2 : n ≤ 15999) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  by_cases h_60 : n ≤ 12199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_60 12000 n (by omega) (by rw [nLen_60]; omega) nOK_60
  by_cases h_61 : n ≤ 12399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_61 12200 n (by omega) (by rw [nLen_61]; omega) nOK_61
  by_cases h_62 : n ≤ 12599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_62 12400 n (by omega) (by rw [nLen_62]; omega) nOK_62
  by_cases h_63 : n ≤ 12799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_63 12600 n (by omega) (by rw [nLen_63]; omega) nOK_63
  by_cases h_64 : n ≤ 12999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_64 12800 n (by omega) (by rw [nLen_64]; omega) nOK_64
  by_cases h_65 : n ≤ 13199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_65 13000 n (by omega) (by rw [nLen_65]; omega) nOK_65
  by_cases h_66 : n ≤ 13399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_66 13200 n (by omega) (by rw [nLen_66]; omega) nOK_66
  by_cases h_67 : n ≤ 13599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_67 13400 n (by omega) (by rw [nLen_67]; omega) nOK_67
  by_cases h_68 : n ≤ 13799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_68 13600 n (by omega) (by rw [nLen_68]; omega) nOK_68
  by_cases h_69 : n ≤ 13999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_69 13800 n (by omega) (by rw [nLen_69]; omega) nOK_69
  by_cases h_70 : n ≤ 14199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_70 14000 n (by omega) (by rw [nLen_70]; omega) nOK_70
  by_cases h_71 : n ≤ 14399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_71 14200 n (by omega) (by rw [nLen_71]; omega) nOK_71
  by_cases h_72 : n ≤ 14599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_72 14400 n (by omega) (by rw [nLen_72]; omega) nOK_72
  by_cases h_73 : n ≤ 14799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_73 14600 n (by omega) (by rw [nLen_73]; omega) nOK_73
  by_cases h_74 : n ≤ 14999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_74 14800 n (by omega) (by rw [nLen_74]; omega) nOK_74
  by_cases h_75 : n ≤ 15199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_75 15000 n (by omega) (by rw [nLen_75]; omega) nOK_75
  by_cases h_76 : n ≤ 15399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_76 15200 n (by omega) (by rw [nLen_76]; omega) nOK_76
  by_cases h_77 : n ≤ 15599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_77 15400 n (by omega) (by rw [nLen_77]; omega) nOK_77
  by_cases h_78 : n ≤ 15799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_78 15600 n (by omega) (by rw [nLen_78]; omega) nOK_78
  exact checkNBlk_sound sGrids sGrids_sound nBlk_79 15800 n (by omega) (by rw [nLen_79]; omega) nOK_79

private lemma nGroup_4 {n : ℕ} (hn1 : 16000 ≤ n) (hn2 : n ≤ 19999) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  by_cases h_80 : n ≤ 16199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_80 16000 n (by omega) (by rw [nLen_80]; omega) nOK_80
  by_cases h_81 : n ≤ 16399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_81 16200 n (by omega) (by rw [nLen_81]; omega) nOK_81
  by_cases h_82 : n ≤ 16599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_82 16400 n (by omega) (by rw [nLen_82]; omega) nOK_82
  by_cases h_83 : n ≤ 16799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_83 16600 n (by omega) (by rw [nLen_83]; omega) nOK_83
  by_cases h_84 : n ≤ 16999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_84 16800 n (by omega) (by rw [nLen_84]; omega) nOK_84
  by_cases h_85 : n ≤ 17199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_85 17000 n (by omega) (by rw [nLen_85]; omega) nOK_85
  by_cases h_86 : n ≤ 17399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_86 17200 n (by omega) (by rw [nLen_86]; omega) nOK_86
  by_cases h_87 : n ≤ 17599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_87 17400 n (by omega) (by rw [nLen_87]; omega) nOK_87
  by_cases h_88 : n ≤ 17799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_88 17600 n (by omega) (by rw [nLen_88]; omega) nOK_88
  by_cases h_89 : n ≤ 17999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_89 17800 n (by omega) (by rw [nLen_89]; omega) nOK_89
  by_cases h_90 : n ≤ 18199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_90 18000 n (by omega) (by rw [nLen_90]; omega) nOK_90
  by_cases h_91 : n ≤ 18399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_91 18200 n (by omega) (by rw [nLen_91]; omega) nOK_91
  by_cases h_92 : n ≤ 18599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_92 18400 n (by omega) (by rw [nLen_92]; omega) nOK_92
  by_cases h_93 : n ≤ 18799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_93 18600 n (by omega) (by rw [nLen_93]; omega) nOK_93
  by_cases h_94 : n ≤ 18999
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_94 18800 n (by omega) (by rw [nLen_94]; omega) nOK_94
  by_cases h_95 : n ≤ 19199
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_95 19000 n (by omega) (by rw [nLen_95]; omega) nOK_95
  by_cases h_96 : n ≤ 19399
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_96 19200 n (by omega) (by rw [nLen_96]; omega) nOK_96
  by_cases h_97 : n ≤ 19599
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_97 19400 n (by omega) (by rw [nLen_97]; omega) nOK_97
  by_cases h_98 : n ≤ 19799
  · exact checkNBlk_sound sGrids sGrids_sound nBlk_98 19600 n (by omega) (by rw [nLen_98]; omega) nOK_98
  exact checkNBlk_sound sGrids sGrids_sound nBlk_99 19800 n (by omega) (by rw [nLen_99]; omega) nOK_99

private lemma nGroup_5 {n : ℕ} (hn1 : 20000 ≤ n) (hn2 : n ≤ 20087) :
    (if n ∈ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528,
      550, 551, 613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132,
      12434, 20087} : Finset ℕ) then (2 : ℤ) else 4) ≤
    ∑ z ∈ (range (n + 1)).filter (fun z ↦ z ^ 4 ≤ n),
      ∑ d ∈ (120 * (n + z ^ 4) + 43).divisors, jacobiSym (-120) d := by
  exact checkNBlk_sound sGrids sGrids_sound nBlk_100 20000 n (by omega) (by rw [nLen_100]; omega) nOK_100

end OMA.P_oeis_a270921_R1_H2

theorem OMA.solution : OMA.R_oeis_a270921_R1.H2 := by
  intro n hnmax
  by_cases hg_0 : n ≤ 3999
  · exact OMA.P_oeis_a270921_R1_H2.nGroup_0 (by omega) hg_0
  by_cases hg_1 : n ≤ 7999
  · exact OMA.P_oeis_a270921_R1_H2.nGroup_1 (by omega) hg_1
  by_cases hg_2 : n ≤ 11999
  · exact OMA.P_oeis_a270921_R1_H2.nGroup_2 (by omega) hg_2
  by_cases hg_3 : n ≤ 15999
  · exact OMA.P_oeis_a270921_R1_H2.nGroup_3 (by omega) hg_3
  by_cases hg_4 : n ≤ 19999
  · exact OMA.P_oeis_a270921_R1_H2.nGroup_4 (by omega) hg_4
  exact OMA.P_oeis_a270921_R1_H2.nGroup_5 (by omega) hnmax
