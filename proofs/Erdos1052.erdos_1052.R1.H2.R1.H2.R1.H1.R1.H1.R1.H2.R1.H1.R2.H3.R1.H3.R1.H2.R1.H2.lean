import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1

namespace Erdos1052Sniper80587

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2
  (component_dvd lift_odd_dvd prime_59649589127497217)

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m else
      let r := modPow m a fuel (e / 2)
      (r * r * (a ^ (e % 2))) % m

theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm

theorem modPow_modEq (m a fuel e : Nat) (he : e < 2 ^ fuel) :
    modPow m a fuel e ≡ a ^ e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [he0, modPow, Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e = 0
    · simp [he0, modPow, Nat.ModEq]
    · have hh : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e / 2)
      have hr : r ≡ a ^ (e / 2) [MOD m] := ih (e / 2) hh
      simp only [modPow, if_neg he0]
      change (r * r * a ^ (e % 2)) % m ≡ a ^ e [MOD m]
      calc
        (r * r * a ^ (e % 2)) % m ≡ r * r * a ^ (e % 2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a ^ e [MOD m] := by
          rw [← pow_add, ← pow_add]
          have heq : e / 2 + e / 2 + e % 2 = e := by omega
          rw [heq]

theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2 ^ fuel) :
    modPow m a fuel e = a ^ e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a ^ e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1 < n)
    (power : n - 1 < 2 ^ bits) (decomp : fs.prod = n - 1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n - 1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n - 1) / p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2 ^ bits) :
      (g : ZMod n) ^ e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g ^ e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n - 1) power).mpr check.1)
  intro p hp hd
  rw [← decomp] at hd
  obtain ⟨q, hq, d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n - 1) / p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)

set_option maxRecDepth 32768 in
theorem c6939437 : Nat.Prime 6939437 := by
  apply certify 6939437 2 23 [2, 2, 7, 139, 1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 7, 139, 1783] : List ℕ), q = 2 ∨ q = 7 ∨ q = 139 ∨ q = 1783 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c55515497 : Nat.Prime 55515497 := by
  apply certify 55515497 3 26 [2, 2, 2, 6939437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 6939437] : List ℕ), q = 2 ∨ q = 6939437 := by decide +kernel
    rcases h q hq with rfl | rfl
    · norm_num
    · exact c6939437
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c733803839347 : Nat.Prime 733803839347 := by
  apply certify 733803839347 2 40 [2, 3, 2203, 55515497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 3, 2203, 55515497] : List ℕ), q = 2 ∨ q = 3 ∨ q = 2203 ∨ q = 55515497 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact c55515497
  · decide +kernel

set_option maxRecDepth 32768 in
theorem prime_Q : Nat.Prime 5704689200685129054721 := by
  apply certify 5704689200685129054721 21 73 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347] : List ℕ),
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 12497 ∨ q = 733803839347 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact c733803839347
  · decide +kernel

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p ∣ n) (sp : s.Prime) (sn : s ∣ n) (distinct : p ≠ s)
    (cp : c.Prime) (c2 : c ≠ 2)
    (dc : c ∣ 1 + p ^ n.factorization p) (ds : c ∣ 1 + s ^ n.factorization s) : c ^ 2 ∣ n := by
  have sub : ({p, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl | m
    · exact Nat.mem_primeFactors.mpr ⟨pp, pn, h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp, sn, h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  rw [Finset.prod_pair distinct, prod_eq_two_mul h] at two
  have sq : c ^ 2 ∣ 2 * n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

set_option maxRecDepth 32768 in
theorem p40193 : Nat.Prime 40193 := by
  apply certify 40193 3 16 [2, 2, 2, 2, 2, 2, 2, 2, 157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 157] : List ℕ), q = 2 ∨ q = 157 := by decide +kernel
    rcases h q hq with rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p9239 : Nat.Prime 9239 := by
  apply certify 9239 19 14 [2, 31, 149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 31, 149] : List ℕ), q = 2 ∨ q = 31 ∨ q = 149 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p166303 : Nat.Prime 166303 := by
  apply certify 166303 7 18 [2, 3, 3, 9239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 3, 3, 9239] : List ℕ), q = 2 ∨ q = 3 ∨ q = 9239 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact p9239
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p75270673 : Nat.Prime 75270673 := by
  apply certify 75270673 5 27 [2, 2, 2, 2, 3, 3, 719, 727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 3, 3, 719, 727] : List ℕ), q = 2 ∨ q = 3 ∨ q = 719 ∨ q = 727 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 32768 in
theorem p201891841 : Nat.Prime 201891841 := by
  apply certify 201891841 13 28 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 53]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀ q ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 53] : List ℕ),
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 31 ∨ q = 53 := by decide +kernel
    rcases h q hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

theorem dyadic_divisor {b e : ℕ} (ep : 0 < e) : b ^ (2 ^ padicValNat 2 e) + 1 ∣ b ^ e + 1 := by
  let u := e / 2 ^ (e.factorization 2)
  have nu : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have eq : 2 ^ (e.factorization 2) * u = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have eq' : 2 ^ padicValNat 2 e * u = e := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using eq
  have d := hu.nat_add_dvd_pow_add_pow (b ^ (2 ^ padicValNat 2 e)) 1
  rwa [one_pow, ← pow_mul, eq'] at d

theorem dvd_pow_check (r b bits e : ℕ) (hr : 0 < r) (he : e < 2 ^ bits)
    (hchk : (modPow r b bits e + 1) % r = 0) : r ∣ b ^ e + 1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [← Nat.mod_add_mod, ← modPow_correct r b bits e hr he]
  exact hchk

theorem factorization_prod_apply (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 hprod0,
      Finsupp.coe_add, Pi.add_apply, ih hs0]

theorem zero_val_166303_of_odd_ord {b m : ℕ}
    (hchk : modPow 166303 (b % 166303) 17 83151 = 1) :
    (1 + b ^ m).factorization 166303 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hord : (b : ZMod 166303) ^ 83151 = 1 := by
    have hm := modPow_correct 166303 (b % 166303) 17 83151 (by norm_num) (by norm_num)
    have hcast : (((b % 166303) ^ 83151 : ℕ) : ZMod 166303) = ((1 : ℕ) : ZMod 166303) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← hm, hchk])
    simpa only [Nat.cast_pow, ZMod.natCast_mod, Nat.cast_one] using hcast
  have hz : ((1 + b ^ m : ℕ) : ZMod 166303) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (b : ZMod 166303) ^ m = -1 := by linear_combination hz
  have h1 : ((b : ZMod 166303) ^ m) ^ 83151 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hord, one_pow]
  rw [hneg] at h1
  have hneg1 : (-1 : ZMod 166303) ^ 83151 = -1 := Odd.neg_one_pow ⟨41575, by decide⟩
  rw [hneg1] at h1
  have h2 : ((2 : ℕ) : ZMod 166303) = 0 := by
    have : (2 : ZMod 166303) = 0 := by linear_combination -h1
    exact_mod_cast this
  have h2d := (ZMod.natCast_eq_zero_iff 2 166303).mp h2
  omega

abbrev Pval : ℕ := 59649589127497217
abbrev Qval : ℕ := 5704689200685129054721
abbrev Fset : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}
abbrev Kset : Finset ℕ := {2, 59649589127497217, 5704689200685129054721, 166303, 201891841}

theorem fac_prime_mul_eq_one {p k : ℕ} (hp : p.Prime) (hk0 : k ≠ 0) (hnd : ¬ p ∣ k) :
    (p * k).factorization p = 1 := by
  rw [Nat.factorization_mul hp.ne_zero hk0, Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hnd]

end Erdos1052Sniper80587

open Erdos1052Sniper80587

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H2
  dsimp only
  intro n S hn hs floor h5 loc qS hq4096 hS_eq hvP9
  let U := n.primeFactors.filter (fun r => r ∉ Kset)
  have hPp : Pval.Prime :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.prime_59649589127497217
  have hPS : Pval ∈ S := by
    rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h166S : 166303 ∈ S := by
    rw [hS_eq]; exact Finset.mem_insert_self _ _
  have hPn : Pval ∣ n := (dvd_pow_self Pval (by decide : 2 ≠ 0)).trans ((hs Pval).mp hPS).2.2
  have h166n : 166303 ∣ n := (dvd_pow_self 166303 (by decide : 2 ≠ 0)).trans ((hs 166303).mp h166S).2.2
  have heP_pos : 0 < n.factorization Pval := hPp.factorization_pos_of_dvd hn.2.ne' hPn
  have he166_ge2 : 2 ≤ n.factorization 166303 :=
    (p166303.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 166303).mp h166S).2.2
  have he166_pos : 0 < n.factorization 166303 := by clear * - he166_ge2; omega
  have exp_one_of_not_S {r : ℕ} (hrp : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrout : r ∉ S) :
      n.factorization r = 1 := by
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' hrn
    have hns : ¬ 2 ≤ n.factorization r := fun h2 =>
      hrout ((hs r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
    clear * - hpos hns; omega
  have bad_small {c : ℕ} (hcp : c.Prime) (hc2 : c ≠ 2) (hclt : c < 50000) (hcout : c ∉ insert 16381 Fset)
      (hcn : c ∣ n) (hcoutS : c ∉ S) : False :=
    hcout (loc c hcp hc2 hcn (exp_one_of_not_S hcp hc2 hcn hcoutS) hclt)
  -- 1. 201891841 ∈ n.primeFactors ∧ n.factorization 201891841 = 1
  have h201_dvd_P512 : 201891841 ∣ Pval ^ 512 + 1 :=
    dvd_pow_check 201891841 Pval 10 512 (by norm_num) (by norm_num) (by decide +kernel)
  have hP512_dvd : Pval ^ 512 + 1 ∣ Pval ^ (n.factorization Pval) + 1 := by
    have hd := dyadic_divisor (b := Pval) heP_pos
    rw [hvP9, show (2 : ℕ) ^ 9 = 512 by norm_num] at hd
    exact hd
  have h201n : 201891841 ∣ n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
      hn hPp hPn p201891841 (by norm_num) (h201_dvd_P512.trans hP512_dvd)
  have h201_pf : 201891841 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p201891841, h201n, hn.2.ne'⟩
  have h201_outS : 201891841 ∉ S := by
    rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have he201 : n.factorization 201891841 = 1 := exp_one_of_not_S p201891841 (by norm_num) h201n h201_outS
  -- 2. 256 ∣ n.factorization 166303
  have hs8 : 8 ≤ padicValNat 2 (n.factorization 166303) := by
    by_contra! hslt
    let s := padicValNat 2 (n.factorization 166303)
    have hdyad : 166303 ^ (2 ^ s) + 1 ∣ 166303 ^ (n.factorization 166303) + 1 := dyadic_divisor he166_pos
    have step166 {c : ℕ} (hcp : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ 166303 ^ (2 ^ s) + 1) : c ∣ n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
        hn p166303 h166n hcp hc2 (hcd.trans hdyad)
    have not_in_S {c : ℕ} (h1 : c ≠ 166303) (h2 : c ≠ 59649589127497217) (h3 : c ≠ 5704689200685129054721) : c ∉ S := by
      rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
    have not_in_F {c : ℕ} (h0 : c ≠ 16381) (h1 : c ≠ 3) (h2 : c ≠ 5) (h3 : c ≠ 7) (h4 : c ≠ 19)
        (h5' : c ≠ 31) (h6 : c ≠ 223) (h7 : c ≠ 607) (h8 : c ≠ 3967) (h9 : c ≠ 8191) : c ∉ insert 16381 Fset := by
      simp only [Fset, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
      · exact h4 rfl
      · exact h5' rfl
      · exact h6 rfl
      · exact h7 rfl
      · exact h8 rfl
      · exact h9 rfl
    change s < 8 at hslt
    interval_cases s
    · exact bad_small (by norm_num : Nat.Prime 5197) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (by norm_num))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small (by norm_num : Nat.Prime 29) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (by norm_num))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small (by norm_num : Nat.Prime 17) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (by norm_num))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · have h75n : 75270673 ∣ n :=
        step166 p75270673 (by norm_num) (dvd_pow_check 75270673 166303 4 8 (by norm_num) (by norm_num) (by decide +kernel))
      have he75 : n.factorization 75270673 = 1 :=
        exp_one_of_not_S p75270673 (by norm_num) h75n (not_in_S (by norm_num) (by norm_num) (by norm_num))
      have h23n : 23 ∣ n :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2.component_dvd
          hn p75270673 h75n (by norm_num : Nat.Prime 23) (by norm_num)
          (by rw [he75, pow_one]; norm_num)
      exact bad_small (by norm_num : Nat.Prime 23) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        h23n (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small (by norm_num : Nat.Prime 97) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (dvd_pow_check 97 166303 5 16 (by norm_num) (by norm_num) (by decide +kernel)))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small (by norm_num : Nat.Prime 1153) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (dvd_pow_check 1153 166303 6 32 (by norm_num) (by norm_num) (by decide +kernel)))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small p40193 (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 p40193 (by norm_num) (dvd_pow_check 40193 166303 7 64 (by norm_num) (by norm_num) (by decide +kernel)))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
    · exact bad_small (by norm_num : Nat.Prime 257) (by norm_num) (by norm_num)
        (not_in_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (step166 (by norm_num) (by norm_num) (dvd_pow_check 257 166303 8 128 (by norm_num) (by norm_num) (by decide +kernel)))
        (not_in_S (by norm_num) (by norm_num) (by norm_num))
  have h256_e166 : 256 ∣ n.factorization 166303 := by
    change 2 ^ 8 ∣ n.factorization 166303
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) he166_pos.ne').mpr hs8
  -- 3. Valuation balance at 166303
  have hbal := congrArg (fun m : ℕ => m.factorization 166303) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.coe_add, Pi.add_apply,
    show (2 : ℕ).factorization 166303 = 0 by
      exact Nat.factorization_eq_zero_of_not_dvd (by norm_num), zero_add] at hbal
  rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ (n.factorization p)) 166303
    (fun p _ => by clear * -; omega)] at hbal
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun r => r ∈ Kset)
    (fun p => (1 + p ^ (n.factorization p)).factorization 166303)
  have hU_sum : ∑ p ∈ U, (1 + p ^ (n.factorization p)).factorization 166303 =
      ∑ r ∈ U, (r + 1).factorization 166303 := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    obtain ⟨hr_pf, hr_notK⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp, hrn, _⟩ := Nat.mem_primeFactors.mp hr_pf
    have hr2 : r ≠ 2 := fun h => hr_notK (by subst h; exact Finset.mem_insert_self _ _)
    have hr_outS : r ∉ S := by
      intro hrS
      apply hr_notK
      rw [hS_eq] at hrS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
      simp only [Kset, Finset.mem_insert, Finset.mem_singleton]
      rcases hrS with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    have her1 : n.factorization r = 1 := exp_one_of_not_S hrp hr2 hrn hr_outS
    rw [her1, pow_one, Nat.add_comm]
  have hK_sum : ∑ p ∈ n.primeFactors.filter (fun r => r ∈ Kset), (1 + p ^ (n.factorization p)).factorization 166303 = 1 := by
    have h201_in : 201891841 ∈ n.primeFactors.filter (fun r => r ∈ Kset) :=
      Finset.mem_filter.mpr ⟨h201_pf, by
        simp only [Kset, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inr trivial)))⟩
    rw [Finset.sum_eq_single 201891841]
    · rw [he201, pow_one]
      have hrew : (1 + 201891841 : ℕ) = 166303 * 1214 := by norm_num
      rw [hrew]
      exact fac_prime_mul_eq_one p166303 (by norm_num)
        (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num))
    · intro p hp hp_ne
      obtain ⟨_, hpK⟩ := Finset.mem_filter.mp hp
      simp only [Kset, Finset.mem_insert, Finset.mem_singleton] at hpK
      rcases hpK with rfl | rfl | rfl | rfl | rfl
      · exact zero_val_166303_of_odd_ord (by decide +kernel)
      · exact zero_val_166303_of_odd_ord (by decide +kernel)
      · exact zero_val_166303_of_odd_ord (by decide +kernel)
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hpow : 166303 ∣ 166303 ^ (n.factorization 166303) := dvd_pow_self 166303 he166_pos.ne'
        have h1 : 166303 ∣ 1 := (Nat.dvd_add_left hpow).mp hd
        exact absurd (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
      · exact False.elim (hp_ne rfl)
    · intro hnot
      exact False.elim (hnot h201_in)
  have heq_sum : (∑ r ∈ U, (r + 1).factorization 166303) + 1 = n.factorization 166303 := by
    have hsum_all : (∑ p ∈ n.primeFactors.filter (fun r => r ∈ Kset), (1 + p ^ (n.factorization p)).factorization 166303) +
        (∑ p ∈ U, (1 + p ^ (n.factorization p)).factorization 166303) = n.factorization 166303 := by
      dsimp [U]
      rwa [hsplit]
    rw [hK_sum, hU_sum, Nat.add_comm] at hsum_all
    exact hsum_all
  have hge256 : 256 ≤ n.factorization 166303 := Nat.le_of_dvd he166_pos h256_e166
  have hge255 : 255 ≤ ∑ r ∈ U, (r + 1).factorization 166303 := by clear * - heq_sum hge256; omega
  have hex_r : ∃ r ∈ U, 166303 ∣ r + 1 := by
    have hne0 : ∑ r ∈ U, (r + 1).factorization 166303 ≠ 0 := by clear * - hge255; omega
    obtain ⟨r, hrU, hr_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    refine ⟨r, hrU, ?_⟩
    by_contra hnd
    exact hr_nz (Nat.factorization_eq_zero_of_not_dvd hnd)
  exact ⟨h256_e166, h201_pf, he201, heq_sum, hge255, hex_r⟩
