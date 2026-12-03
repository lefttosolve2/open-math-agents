import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1

/-!
# One supplier case in the q = 53, exponent-eleven balance

The two supplier commitments are followed only until all remaining prime
states can be closed without a membership assumption. The ternary profiles
[2] and [1,1] are both handled. The underlying finite census and its
soundness come from @kaleidoKurt, revision
d2b15779c116fcfd970663586039ca67860f14ee (research/erdos1052-e11).
The q = 53 normalization, finite-window bounds, supplier routing and the
certified continuations are by @RGerhardt-Pressmind with Codex.
-/

/-
# Two certified partitions in the exponent-eleven branch of Erdős problem 1052

This file is self-contained over the accepted parent reduction. It covers the
normalized balance with five factors of three remaining, at exponent a ≥ 262.
If 37 is present, its removal leaves at least two primes with successors divisible
by three. If 37 is absent, removing the forced 23 and 31 still leaves at least
two such primes. The exact partitions [5] and [4], respectively, are excluded.

The proof classifies the remaining three-adic valuations, enumerates all possible
least primes in a finite interval, and bounds the weight of every possible
completion. The recursive Boolean checker has a proved soundness theorem.
Two closed kernel computations finish the single-part jobs. The theorem
`OMA.ElevenVerifiedCensus.normalized_from_remaining` identifies the six present
jobs and four absent jobs still required for this route to the full bound.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

Verified with Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

/-
# Closed finite catalogs of possible primes in a census state
A catalog may contain new primes in addition to the old open slots. Finite
closure under the successor formula proves its completeness by strong
induction. No bound on the number of new odd factors is required.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenReplaySound ElevenPartitionBridge ElevenCensusReplay

/-- A lower bound on every actual remaining prime changes only the search floor. -/
theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

private theorem from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

/-- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
theorem catalog_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

end OMA.SixtyOneWindow

/-
# Checking whole finite intervals of residual primes
These bounds apply to the remaining list during a window scan, even when some
admissible primes in the list are ultimately absent.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem empty_budget_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) := by
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let O := s.openPrimes.toFinset ∪ small
  have subS : small⊆S := filter_subset _ _
  have subK : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp hp with old | sm
    · exact disjoint_left.mp r.state.disjoint old (mem_sdiff.mp hf).1
    · exact (mem_sdiff.mp hf).2 sm
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,le⟩)
  have hpos (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp hp with h|h
    · exact r.state.old p h
    · exact r.state.future p (subS h)
  have htotal : ∑ p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have none : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hf,hd⟩ := mem_filter.mp h
    have one := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    have zero := (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) ((mem_sdiff.mp hf).1)).trans htotal.le
    exact (Nat.not_lt_of_ge zero) one
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W 0 hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    none tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (by simpa only [Nat.add_zero] using cards)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

/-- A state with no remaining three-adic charge can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
theorem excludes_coarse {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := empty_budget_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

end OMA.SixtyOneWindow

/-
# A sound executable scan of an entire window
Each selected candidate must consume a divisor of the current odd denominator.
Skipping an absent candidate leaves the arithmetic state unchanged. At the
end all remaining members exceed W. Either operation preserves realizability.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def raised (s : Node) (W : ℕ) : Node := {s with first:=max s.first (W+1)}

def may_take (s : Node) (p : ℕ) : Bool :=
  s.denominator % ((p+1)/2^(valuation 2 128 (p+1))) == 0

theorem may_take_true {side a s S p} (r : Realizes side a s S) (hp : p∈S)
    (least : ∀ q∈S,p≤q) (limit : p+1<2^128) : may_take s p=true := by
  obtain ⟨_,_,shape,dvd,_,_⟩ := advance r.state hp least
  have v := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have eq : (p+1)/2^((p+1).factorization 2)=oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  simpa only [may_take,v,eq,r.den,beq_iff_eq] using Nat.mod_eq_zero_of_dvd dvd

def scan (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool) :
    List ℕ → Node → Bool
  | [], s => cut s [] || finish (raised s W)
  | p::ps, s => cut s (p::ps) ||
      (scan W cut finish ps s && (!may_take s p || scan W cut finish ps (after s p)))

theorem scan_sound {side : Bool} {a W : ℕ} {cut : Node→List ℕ→Bool} {finish : Node→Bool}
    (limit : W+1<2^128)
    (hcut : ∀ s ps S, Realizes side a s S → (∀ p∈S,p≤W → p∈ps) → cut s ps=true → False)
    (hfinish : ∀ s S, Realizes side a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes side a s S)
    (sorted : ps.Pairwise (·≤·)) (below : ∀p∈ps,p≤W)
    (complete : ∀ p∈S,p≤W → p∈ps) (yes : scan W cut finish ps s=true) : False := by
  induction ps generalizing s S with
  | nil =>
    simp only [scan,Bool.or_eq_true] at yes
    rcases yes with dead|done
    · exact hcut s [] S r complete dead
    · have future (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (complete p hp (by omega))
      exact hfinish (raised s W) S (raise_floor r future) done
  | cons p ps ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true] at yes
    rcases yes with dead|more
    · exact hcut s (p::ps) S r complete dead
    · obtain ⟨skipped,took⟩ := more
      obtain ⟨head,ord⟩ := List.pairwise_cons.mp sorted
      have subbound (q : ℕ) (hq : q∈ps) := below q (List.mem_cons_of_mem p hq)
      by_cases hp : p∈S
      · have least (q : ℕ) (hq : q∈S) : p≤q := by
          by_cases small : q≤W
          · rcases List.mem_cons.mp (complete q hq small) with rfl|h
            · exact le_rfl
            · exact head q h
          · exact (below p List.mem_cons_self).trans (by omega)
        have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
        have alive := may_take_true r hp least short
        simp only [alive,Bool.not_true,Bool.false_eq_true,false_or] at took
        apply ih (after s p) (S.erase p) (after_realizes r hp least short) ord subbound _ took
        intro q hq small
        exact (List.mem_cons.mp (complete q (mem_of_mem_erase hq) small)).resolve_left (mem_erase.mp hq).1
      · apply ih s S r ord subbound _ skipped
        intro q hq small
        exact (List.mem_cons.mp (complete q hq small)).resolve_left (fun eq => hp (eq ▸ hq))

end OMA.SixtyOneWindow

/- The earlier cap can be used at any larger verified right endpoint.
The original state ensures that an actual least prime occurs by the default
horizon. The longer list sharpens the cap for suppliers beyond that horizon. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def hasWindow (s : Node) : Bool :=
  decide (2^s.twos<2*s.denominator ∧ 2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128)

theorem window_data {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (safe : hasWindow s=true) :
    (∀ p∈S,floor s≤p) ∧ ∃ p∈S,p≤ceiling s := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,_⟩ := next_live r ha up gap limit
  obtain ⟨lo,hi⟩ := choice_bounds hp
  exact ⟨fun q hq => lo.trans (least q hq),p,hs,hi⟩

def wideReject (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
    match choices side s (floor s) hi with
    | [] => false
    | head::tail =>
      let v := cap (head::tail) s head hi
      decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

theorem wide_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (hi : ℕ) (yes : wideReject side s hi=true) : False := by
  simp only [wideReject,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨safe,cover,limit⟩,yes⟩ := yes
  obtain ⟨lower,p,hp,within⟩ := window_data r ha safe
  cases head : choices side s (floor s) hi with
  | nil => simp [head] at yes
  | cons h t =>
    let v := cap (h::t) s h hi
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator :=
      ElevenReplayCap.choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lower
        limit ⟨p,hp,within.trans cover⟩ (bounded_cost (r.state.total.le.trans r.small))
        (fun j hj => r.counts j (mem_Icc.mp hj).1) (fun p hp raw lim => choice_mem r hp raw lim) head
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have bound : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
        ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
      _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
      _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*(∏p∈S,AW p)*((threshold:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
      _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*(∏p∈S,AW p)) := by ring
      _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator :=
        mul_le_mul_of_nonneg_left capQ (by positivity)
      _ = _ := by ring
    have islow : 2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) := by
      simpa only [head,decide_eq_true_eq] using yes
    exact (not_lt_of_ge (show s.denominator*v.denominator*(2*threshold) ≤
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast bound)) islow

end OMA.SixtyOneWindow

/- From a finite, independently generated list of window exits to a proof
that the original arithmetic state is impossible. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private def closedCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.candidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || excludesComposite p || K.contains p)

def coarseCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty &&
    decide ((2^s.twos:ℕ)*(∏p∈K.toFinset,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.toFinset.card) * (((W:ℚ)+1)/(W-3))) <
       2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)))

private theorem coarse_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : coarseCut W s K=true) : False := by
  simp only [coarseCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at cut
  rcases cut with big|⟨parts,low⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  · exact excludes_coarse r ha hw parts _ (fun p hp top => List.mem_toFinset.mpr (complete p hp top)) low

private def eqNode (a b : Node) : Bool :=
  a.first==b.first && a.twos==b.twos && a.denominator==b.denominator &&
    a.parts==b.parts && a.openPrimes==b.openPrimes

private theorem eqNode_eq {s t : Node} (h : eqNode s t=true) : s=t := by
  cases s
  cases t
  simp only [eqNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def exits (side : Bool) (children : List Node) (s : Node) : Bool :=
  run side 1 s || wideReject side s (ceiling s*64) || children.any (eqNode s)

private theorem exits_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {children : List Node} (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : exits side children s=true) : False := by
  simp only [exits,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (trivial|wide)|⟨n,hn,eq⟩
  · exact ElevenReplayCap.closed_of_replay ha 1 s S trivial r
  · exact wide_sound r ha _ wide
  · exact closed n hn S ((eqNode_eq eq) ▸ r)

def windowCertificate (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    closedCatalog side s W K && scan W (coarseCut W) (exits side children) K s

theorem windowCertificate_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : windowCertificate side s W K children=true) : False := by
  simp only [windowCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := catalog_complete r K lower limit nd pos (by
    intro p hp pr exc
    have hit := List.all_eq_true.mp covered p hp
    simp only [Bool.or_eq_true,List.contains_iff_mem] at hit
    exact hit.elim (fun alt => alt.elim (fun h => (exc h).elim) (fun h => (excludesComposite_sound h pr).elim)) id)
  exact scan_sound limit (fun _ _ _ real complete hc => coarse_sound real ha hw complete hc)
    (fun _ _ real hit => exits_sound real ha closed hit) K s S r ord below allS scanOK

theorem children_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {ps : List ℕ} (safe : hasWindow s=true)
    (choicesEq : choices side s (floor s) (ceiling s)=ps)
    (closed : ∀ p∈ps, ∀ U, ¬Realizes side a (after s p) U) : False := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,short⟩ := next_live r ha up gap limit
  exact closed p (choicesEq ▸ hp) _ (after_realizes r hs least short)

end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def integerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem integerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : integerCut W s K=true) : False := by
  simp only [integerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_coarse r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [ratio_prod V pos,div_pow]
  exact cross c e h (by positivity) low
end OMA.SixtyOneWindow

/- A prime-preserving gcd sieve and lower-window generator for checking the finite catalog. -/

/- Exact lower-window acceleration for kaleidoKurt's candidate list. -/
namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

def fastCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  let js := List.range (b+1)
  (products (hi+1) slots).flatMap fun d =>
    js.flatMap fun j =>
      (windowDoubles (hi+1) (lo+1) K (2*(3^j*d))).map (fun z => z-1)

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

private theorem window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
    (xs.filter (fun z => decide (lo+1<z))).map (fun z => z-1) =
      (xs.map (fun z => z-1)).filter (fun p => decide (lo<p ∧ p≤hi)) := by
  rw [List.filter_map]
  apply congrArg (List.map (fun z : ℕ => z-1))
  apply List.filter_congr
  intro x hx
  have ub := upper x hx
  have same : (lo+1<x) ↔ (lo<x-1 ∧ x-1≤hi) := by omega
  simp only [Function.comp_apply,same]

theorem fastCandidates_eq (K b lo hi : ℕ) (slots : List ℕ) :
    fastCandidates K b lo hi slots = candidates K b lo hi slots := by
  unfold fastCandidates candidates shifts
  simp only [List.map_flatMap,List.filter_flatMap]
  congr 1
  funext d
  congr 1
  funext j
  rw [windowDoubles_eq]
  exact window_pred lo hi _ (fun _ hx => (doubles_bounds hx).2)

end Core243Event

namespace OMA.SixtyOneWindow
open Finset ElevenCensusReplay ElevenReplaySound
private theorem small_product_coprime {p B : ℕ} (hp : p.Prime) (h : B < p) (xs : List ℕ)
    (bound : xs.all (fun n => decide (0 < n ∧ n ≤ B)) = true) : Nat.Coprime p xs.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have lo : 0 < n ∧ n ≤ B := of_decide_eq_true (List.all_eq_true.mp bound n hn)
  exact Nat.coprime_of_lt_prime lo.1.ne' (lo.2.trans_lt h) hp

def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
set_option maxRecDepth 100000 in
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private theorem wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
set_option maxRecDepth 100000 in
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private theorem wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
set_option maxRecDepth 100000 in
private def factors8191 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
set_option maxRecDepth 100000 in
private theorem wheel8191_coprime {p : ℕ} (hp : p.Prime) (h : 8191 < p) : Nat.Coprime p wheel8191 := by
  have e : factors8191.prod = wheel8191 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors8191 (by decide +kernel)
def wheel (p : ℕ) : ℕ := if 8191<p then wheel8191 else if 1021<p then wheel1021 else if 127<p then wheel127 else 1
theorem wheel_prime {p : ℕ} (prime : p.Prime) : Nat.Coprime p (wheel p) := by
  unfold wheel
  split
  · next h => exact wheel8191_coprime prime h
  · split
    · next h => exact wheel1021_coprime prime h
    · split
      · next h => exact wheel127_coprime prime h
      · exact Nat.coprime_one_right _

def wheelCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || K.contains p || Nat.gcd p (wheel p) != 1 || excludesComposite p)

theorem wheel_complete {side a s S} (r : Realizes side a s S) (K : List ℕ)
    {W : ℕ} (lower : ∀ p∈S,floor s≤p) (limit : W+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (pos : ∀ p∈K,0<p) (hc : wheelCatalog side s W K=true) :
    ∀ p∈S,p≤W → p∈K := by
  apply catalog_complete r K lower limit nd pos
  intro p hp pr exc
  unfold wheelCatalog at hc
  rw [Core243Event.fastCandidates_eq] at hc
  have hit := List.all_eq_true.mp hc p hp
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime pr
  simp only [Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,cop] at hit
  rcases hit with ((no|yes)|wrong)|bad
  · exact (exc no).elim
  · exact yes
  · exact (wrong rfl).elim
  · exact (excludesComposite_sound bad pr).elim

end OMA.SixtyOneWindow

/- Integer comparisons for the certified window traversal. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameNode {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def wheelWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (exits side children) K s

theorem wheelWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : wheelWindow side s W K children=true) : False := by
  simp only [wheelWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNode eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- The number of long paths can be increased only by Mersenne primes.
An ordinary prime in the window consumes a distinct old or smaller prime.
The resulting tail bound uses the actual Mersenne entries of the catalog. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def binaryRoot (p : ℕ) : Bool := p+1 == 2^(p+1).log2

theorem tight_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have totals : ∑p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have zero {p : ℕ} (hp : p∈S) : cost p=0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans totals.le)
  have no3 : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hf,hd⟩ := mem_filter.mp hp
    have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    exact (Nat.not_lt_of_ge (zero (farS hf)).le) pos
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W 0 hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) no3 tail
  let roots := small.filter (fun p => binaryRoot p=true)
  have rootsK : roots⊆ K.filter (fun p => binaryRoot p=true) := by
    intro p hp
    obtain ⟨hs,yes⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨sk hs,yes⟩
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero (ss hs),pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := card_le_card rootsK
    change (pool\spent).card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem excludes_tight {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := tight_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem tight_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem tight_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def rootCountCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem rootCountCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : rootCountCut W s K=true) : False := by
  simp only [rootCountCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_tight r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [tight_ratio_prod V pos,div_pow]
  exact tight_cross c e h (by positivity) low
private theorem sameNodeTight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def tightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (rootCountCut W) (exits side children) K s

theorem tightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : tightWindow side s W K children=true) : False := by
  simp only [tightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNodeTight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- A prime-preserving wheel may skip either Fermat test on any chosen candidates. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenReplayCap

def lightChoices (bypass : ℕ → Bool) (side : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.fastCandidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    Nat.gcd p (wheel p)==1 && (bypass p || !excludesComposite p))).insertionSort (·≤·)

private theorem light_member {side a s S p lo hi} (r : Realizes side a s S) (hp : p∈S)
    {bypass : ℕ → Bool} (h : p∈choices side s lo hi) : p∈lightChoices bypass side s lo hi := by
  simp only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at h
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime (r.state.future p hp).1
  simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter,
    Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq]
  exact ⟨h.1,⟨h.2.1,cop⟩,Or.inr h.2.2⟩

private theorem light_catalog {side a s S lo hi} (bypass : ℕ → Bool) (r : Realizes side a s S)
    (lo2 : 2≤lo) (lower : ∀ p∈S,lo≤p) (lim : hi+1<2^128) :
    Cata s.openPrimes.toFinset S ((lightChoices bypass side s lo hi).map (tag s)) hi := by
  have orig := choices_catalog (present:=side) r.state r.nodup lo2 lower lim
    (fun p hp raw cap => choice_mem r hp raw cap)
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp high old
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (orig.cover p hp high old)
    have same : t=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst t
    exact List.mem_map.mpr ⟨p,light_member r hp ht,eq⟩

def lightReject (bypass : ℕ → Bool) (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  decide (2*s.denominator≤2^s.twos) ||
    (hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
      match lightChoices bypass side s (floor s) hi with
      | [] => true
      | h::t => let v := cap (h::t) s h hi
                decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold)))

theorem light_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (bypass : ℕ → Bool) (hi : ℕ) (yes : lightReject bypass side s hi=true) : False := by
  simp only [lightReject,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  rcases yes with up|⟨⟨safe,cover,lim⟩,yes⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) up
  obtain ⟨lower,p,hp,bound⟩ := window_data r ha safe
  have cat : Cata s.openPrimes.toFinset S ((lightChoices bypass side s (floor s) hi).map (tag s)) hi :=
    light_catalog bypass r (r.first_two.trans (le_max_left _ _)) lower lim
  cases head : lightChoices bypass side s (floor s) hi with
  | nil =>
    have ne : S.Nonempty := ⟨p,hp⟩
    have mem := min'_mem S ne
    have least := fun q hq => min'_le S q hq
    have orig := cat.cover _ mem ((least p hp).trans (bound.trans cover)) (advance r.state mem least).2.1
    rw [head] at orig
    exact List.not_mem_nil orig
  | cons h t =>
    rw [head] at cat
    let v := cap (h::t) s h hi
    have boundQ := cap_sound r.state cat r.nodup rfl
      (fun j hj => r.counts j (mem_Icc.mp hj).1) (bounded_cost (r.state.total.le.trans r.small))
      ⟨p,hp,bound.trans cover⟩
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
      change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at boundQ
      by_cases zero : v.denominator=0
      · simp [zero]
      · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
        simpa only [mul_comm] using (le_div_iff₀ pos).mp boundQ
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have compared : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
        ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
      _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
      _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*(∏p∈S,AW p)*((threshold:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
      _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*(∏p∈S,AW p)) := by ring
      _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator :=
        mul_le_mul_of_nonneg_left capQ (by positivity)
      _ = _ := by ring
    have islow : 2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) := by
      simpa only [head,decide_eq_true_eq] using yes
    exact (not_lt_of_ge (show s.denominator*v.denominator*(2*threshold) ≤
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast compared)) islow

end OMA.SixtyOneWindow

/- Integer comparisons for the certified window traversal. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameLight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def lightMatch (s n : Node) : Bool :=
  s.first==n.first && s.twos==n.twos && s.denominator==n.denominator &&
          s.parts==n.parts && s.openPrimes==n.openPrimes

def earlyExits (side : Bool) (children : List Node) (s : Node) : Bool :=
  children.any (lightMatch s) || lightReject (fun _ => true) side s (ceiling s) ||
    lightReject (fun _ => true) side s (ceiling s*64) || exits side children s

def lightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (earlyExits side children) K s

theorem lightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : lightWindow side s W K children=true) : False := by
  simp only [lightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [earlyExits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with ((⟨n,hn,eq⟩|quick)|wide)|old
      · exact closed n hn _ ((sameLight eq) ▸ real)
      · exact light_sound real ha _ _ quick
      · exact light_sound real ha _ _ wide
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at old
      rcases old with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameLight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- Restore the q=53 H4 equation as one of the two exact census states after
31 and 53. The normalized balance is the reconstruction of Q53Tail. -/
namespace OMA.ElevenQ53Window
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

/-- Advance through the two least primes reconstructed from the H4 balance. -/
theorem advance_q53 {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    (lower : ∀ p ∈ R, 53 < p)
    (r : Realizes true a (start true parts) (insert 31 (insert 53 R))) :
    Realizes true a (after (after (start true parts) 31) 53) R := by
  have h53 : 53 ∉ R := fun h => (Nat.lt_irrefl 53) (lower 53 h)
  have h31 : 31 ∉ insert 53 R := by
    intro h
    obtain h | h := Finset.mem_insert.mp h
    · omega
    · have := lower 31 h
      omega
  have least31 (p : ℕ) (h : p ∈ insert 31 (insert 53 R)) : 31 ≤ p := by
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · have := lower p h
      omega
  have least53 (p : ℕ) (h : p ∈ insert 53 R) : 53 ≤ p := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · exact (lower p h).le
  have r31 := after_realizes r (Finset.mem_insert_self 31 _) least31 (by decide)
  rw [Finset.erase_insert h31] at r31
  have r53 := after_realizes r31 (Finset.mem_insert_self 53 _) least53 (by decide)
  rwa [Finset.erase_insert h53] at r53


theorem q53_realizes
    {a : ℕ} {R : Finset ℕ} (_ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5) :
    Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R ∨
    Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R := by
  have reduced : (2^a+1)*2^28*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    calc
      _ = (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) := by ring
      _ = 2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r) := bal
      _ = _ := by ring
  have remaining : (∑ r ∈ R, cost r) = 2 := by
    change (∑ r ∈ R, cost r) + cost 53 = 5 at budget
    rw [show cost 53 = 3 by decide +kernel] at budget
    omega
  let S := insert 31 (insert 53 R)
  let T := insert 37 S
  have outside {p : ℕ} (small : p ≤ 53) : p ∉ R :=
    fun hp => (Nat.not_lt_of_ge small) ((prime p hp).1)
  have h53 : 53 ∉ R := outside (by decide)
  have h31 : 31 ∉ insert 53 R := by simp [outside (p := 31) (by decide)]
  have h37 : 37 ∉ S := by simp [S,outside (p := 37) (by decide)]
  have members {p : ℕ} (hp : p ∈ T) : p = 37 ∨ p = 31 ∨ p = 53 ∨ p ∈ R := by
    simpa only [T,S,mem_insert] using hp
  have initial : InitialPrime T := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pr,n2,ofr⟩ := prime p hr
      refine ⟨pr,n2,?_⟩
      exact fun hp => ofr ((show ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) ⊆
        {3,5,7,11,17,19,37,43,67,83,257,331,661} by decide +kernel) hp)
  have balance : ElevenPartitionStart.balance a T := by
    unfold ElevenPartitionStart.balance
    simp only [T,prod_insert h37,S,prod_insert h31,prod_insert h53]
    calc
      _ = (19*27)*((2^a+1)*2^28*(∏ r ∈ R, (r+1))) := by ring
      _ = (19*27)*(2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r)) :=
        congrArg ((19*27) * ·) reduced
      _ = _ := by ring
  have no257 : ∀ p ∈ T, ¬257 ∣ p+1 := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · exact (unused p hr).2.2
  have total : ∑ p ∈ T, cost p = 5 := by
    simp only [T,sum_insert h37,S,sum_insert h31,sum_insert h53]
    rw [show cost 37 = 0 by decide +kernel, show cost 31 = 0 by decide +kernel,
      show cost 53 = 3 by decide +kernel, remaining]
    decide
  have present : 37 ∈ T := mem_insert_self _ _
  obtain ⟨allowed,real⟩ := present_start initial balance no257 total present
  have h53set : 53 ∈ T.erase 37 := mem_erase.mpr ⟨by decide,by simp [T,S]⟩
  have pos : 0 < count (T.erase 37) 3 :=
    Finset.card_pos.mpr ⟨53,mem_filter.mpr ⟨h53set,by decide +kernel⟩⟩
  have cost3 := real.counts 3 (by decide)
  change (encode (partition (T.erase 37))).count 3 = count (T.erase 37) 3 at cost3
  have profiles : ∀ ps ∈ jobs true, 0 < ps.count 3 → ps = [3,2] ∨ ps = [3,1,1] := by
    decide +kernel
  have e37 : T.erase 37 = S := Finset.erase_insert h37
  have lower (p : ℕ) (hp : p ∈ R) := (prime p hp).1
  obtain h32 | h311 := profiles _ allowed (cost3 ▸ pos)
  · rw [h32,e37] at real
    exact Or.inl (advance_q53 lower real)
  · rw [h311,e37] at real
    exact Or.inr (advance_q53 lower real)

end OMA.ElevenQ53Window

/- An ordinary finite replay at a terminal window position can discharge that
position directly. Only exceptional continuations need to occur in the list. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem match_fallback {s t : Node} (h : lightMatch s t=true) : s=t := by
  cases s
  cases t
  simp only [lightMatch,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def ordinaryFallback (s : Node) (k : ℕ) : Bool :=
  lightReject (fun _ => true) true s (ceiling s) || run true k s

theorem ordinaryFallback_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a)
    (ok : ordinaryFallback s k=true) : False := by
  simp only [ordinaryFallback,Bool.or_eq_true] at ok
  exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r)

def fallbackExit (quick : Bool) (k : ℕ) (named : List Node) (s : Node) : Bool :=
  named.any (lightMatch s) ||
    (quick && (lightReject (fun _ => true) true s (ceiling s) ||
               lightReject (fun _ => true) true s (ceiling s*64))) ||
    run true 1 s || wideReject true s (ceiling s*64) || (decide (1<k) && run true k s)

theorem fallbackExit_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a) (quick : Bool)
    (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackExit quick k named s=true) : False := by
  simp only [fallbackExit,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at ok
  rcases ok with (((⟨n,hn,eq⟩ | ⟨_,quick1|quick2⟩) | one) | wide) | ⟨_,many⟩
  · exact dead n hn U (match_fallback eq ▸ r)
  · exact light_sound r ha _ _ quick1
  · exact light_sound r ha _ _ quick2
  · exact ElevenReplayCap.closed_of_replay ha 1 _ _ one r
  · exact wide_sound r ha _ wide
  · exact ElevenReplayCap.closed_of_replay ha k _ _ many r

def fallbackWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (rootCountCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem fallbackWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackWindow s w fuel catalog named=true) : False := by
  simp only [fallbackWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The full-window geometric cutoff counts the remaining ternary supply
budget as additional possible long paths. The finite interval needs no
hypothesis that all remaining primes have zero ternary cost. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem charged_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) := by
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let O := s.openPrimes.toFinset ∪ small
  have subS : small⊆S := filter_subset _ _
  have subK : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp hp with old | sm
    · exact disjoint_left.mp r.state.disjoint old (mem_sdiff.mp hf).1
    · exact (mem_sdiff.mp hf).2 sm
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,le⟩)
  have hpos (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp hp with h|h
    · exact r.state.old p h
    · exact r.state.future p (subS h)
  let charged := far.filter (fun p => 3∣p+1)
  have inc : charged⊆S := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have count : charged.card ≤ s.parts.sum := calc
    _ = ∑ p∈charged, (1:ℕ) := by simp
    _ ≤ ∑ p∈charged, cost p := by
      apply sum_le_sum
      intro p hp
      exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp hp).2
    _ ≤ ∑ p∈S, cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
    _ = _ := r.state.total
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W s.parts.sum hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    count tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (Nat.add_le_add_right cards s.parts.sum)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

/-- A state with a finite residual three-adic budget can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
theorem excludes_charged {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := charged_window_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

private theorem chargedCross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem chargedProd (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def chargedIntegerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem chargedIntegerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : chargedIntegerCut W s K=true) : False := by
  simp only [chargedIntegerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_charged r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [chargedProd V pos,div_pow]
  exact chargedCross c e h (by positivity) low
def chargedWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (chargedIntegerCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem chargedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : chargedWindow s w fuel catalog named=true) : False := by
  simp only [chargedWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => chargedIntegerCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The window horizon uses the certified numerical Mersenne tail of
@kaleidoKurt and the number of new binary roots plus unused ternary charges.
Bonds for both are applied to the very same residual set. -/
namespace ElevenForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem mersenne_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (Core243Large.mtDynamic C).val := by
  classical
  let X := C+1
  let M := (Core243Large.mtDynamic C).val
  have x2 : 2≤X := by dsimp [X]; omega
  have geBW {p : ℕ} (two : 2≤p) : (1:ℚ)≤BW p := by
    have twoQ : (2:ℚ)≤p := by exact_mod_cast two
    unfold BW
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (geBW x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨zero_le_one.trans (geBW (x2.trans hle)),B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      exact Core243Large.mersenne_dynamic C R (fun p hp => (hT p (hr hp)).1)
        mers (fun p hp => far p (hr hp)))
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem sharp_root_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) *
        (Core243Large.mtDynamic W).val) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  let smallCharge := small.filter (fun p => 3∣p+1)
  let farCharge := far.filter (fun p => 3∣p+1)
  have chargeSum : smallCharge.card+farCharge.card ≤ s.parts.sum := by
    have sep : Disjoint smallCharge farCharge := by
      apply disjoint_left.mpr
      intro p h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have inc : smallCharge∪farCharge ⊆ S := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ss (mem_filter.mp h).1
      · exact farS (mem_filter.mp h).1
    rw [← Finset.card_union_of_disjoint sep]
    calc
      _ = ∑ p∈smallCharge∪farCharge,(1:ℕ) := by simp
      _ ≤ ∑ p∈smallCharge∪farCharge,cost p := by
        apply sum_le_sum
        intro p hp
        obtain h|h := mem_union.mp hp
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
      _ ≤ ∑ p∈S,cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
      _ = _ := r.state.total
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := ElevenForest.mersenne_far_weight O far W farCharge.card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsCount : roots.card ≤ (K.filter (fun p => binaryRoot p=true)).card+smallCharge.card := by
    apply le_trans _ (card_union_le (K.filter (fun p => binaryRoot p=true)) smallCharge)
    apply card_le_card
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    have no3 : ¬ 3∣p+1 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr h⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
    rw [em,prod_empty,mul_one,zero,pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,Or.inl ?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card+farCharge.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    change (pool\spent).card+farCharge.card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤(Core243Large.mtDynamic W).val := by
    unfold Core243Large.Frac.val
    positivity
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    cardO) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
theorem excludes_sharp_roots {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) * (Core243Large.mtDynamic W).val) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := sharp_root_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem sharp_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem sharp_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

private theorem positiveTailDen (W : ℕ) : 0<(Core243Large.mtDynamic W).d := by
  have atLeast := Core243Large.mersenne_dynamic W ∅ (by simp) (by simp) (by simp)
  by_contra! zero
  have z : (Core243Large.mtDynamic W).d = 0 := by omega
  simp [Core243Large.Frac.val,z] at atLeast
  norm_num at atLeast

def sharpRootCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d))

theorem sharpRootCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : sharpRootCut W s K=true) : False := by
  simp only [sharpRootCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : (0:ℚ)<(Core243Large.mtDynamic W).d := by exact_mod_cast positiveTailDen W
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(Core243Large.mtDynamic W).d := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d:ℕ):ℚ) by exact_mod_cast small)
    push_cast at q
    push_cast
    exact q
  apply excludes_sharp_roots r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [sharp_ratio_prod V pos,div_pow,Core243Large.Frac.val]
  exact sharp_cross c e h (by positivity) low

end OMA.SixtyOneWindow

/- Finite catalog scan with the dynamic Mersenne tail at every suffix. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
def sharpWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (sharpRootCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem sharpWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : sharpWindow s w fuel catalog named=true) : False := by
  simp only [sharpWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => sharpRootCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- Kernel verification of a finite plan mixing original census steps, adaptive windows
and previously certified continuations. Numerical search only supplies candidates. -/
namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def mixedWindow (s : Node) (w k : ℕ) (cat : List ℕ) (named : List Node) : Bool :=
  sharpWindow s w k cat named ||
    (if s.parts.isEmpty then fallbackWindow s w k cat named else chargedWindow s w k cat named)

theorem mixedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w k : ℕ) (cat : List ℕ) (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : mixedWindow s w k cat named=true) : False := by
  unfold mixedWindow at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with strong | old
  · exact sharpWindow_sound r ha w k cat named dead strong
  · split at old
    · exact fallbackWindow_sound r ha w k cat named dead old
    · exact chargedWindow_sound r ha w k cat named dead old

inductive Plan where
  | tail (fuel : ℕ)
  | wide
  | composite
  | exit
  | next (defaultFuel : ℕ) (children : List (ℕ × Plan))
  | jump (w defaultFuel : ℕ) (catalog : List ℕ) (children : List (Node × Plan))

def nodesMatch (a b : Node) : Bool :=
  a.first == b.first && a.twos == b.twos && a.denominator == b.denominator &&
    a.openPrimes == b.openPrimes && a.parts == b.parts

theorem equal_of_match {s t : Node} (eq : nodesMatch s t = true) : s = t := by
  cases s
  cases t
  simp only [nodesMatch,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def validate (exits : List Node) : ℕ → Node → Plan → Bool
  | 0, _, _ => false
  | fuel+1, s, cert =>
      match cert with
      | .tail k => lightReject (fun _ => true) true s (ceiling s) || run true k s
      | .wide => lightReject (fun _ => true) true s (ceiling s * 64) || wideReject true s (ceiling s * 64)
      | .composite => s.openPrimes.contains 49141
      | .exit => exits.any (nodesMatch s)
      | .next k children =>
          hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
            match children.lookup q with
            | some child => validate exits fuel (after s q) child
            | none => ordinaryFallback (after s q) k)
      | .jump w k catalog children =>
          mixedWindow s w k catalog (children.map Prod.fst) &&
            children.all (fun entry => validate exits fuel entry.1 entry.2)

set_option maxRecDepth 100000 in
theorem validate_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (previous : ∀ n ∈ ends, ∀ U, ¬Realizes true a n U) (depth : ℕ)
    {s : Node} {U : Finset ℕ} {cert : Plan}
    (ok : validate ends depth s cert = true) (r : Realizes true a s U) : False := by
  induction depth generalizing s U cert with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases cert with
    | tail k =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r)
    | wide =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => wide_sound r ha _ h)
    | composite =>
      change s.openPrimes.contains 49141 = true at ok
      have raw : 49141 ∈ s.openPrimes := List.contains_iff_mem.mp ok
      exact (by decide +kernel : ¬Nat.Prime 49141) (r.state.old 49141 (by simpa using raw)).1
    | exit =>
      obtain ⟨n,hn,eq⟩ := List.any_eq_true.mp ok
      exact previous n hn U (equal_of_match eq ▸ r)
    | next k cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply children_sound r ha ok.1 rfl
      intro q hq V v
      have step := ok.2 q hq
      cases found : cs.lookup q with
      | none =>
        rw [found] at step
        exact ordinaryFallback_sound v ha step
      | some c =>
        rw [found] at step
        exact ih step v
    | jump w k cat cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply mixedWindow_sound r ha w k cat (cs.map Prod.fst) _ ok.1
      intro n hn V v
      obtain ⟨⟨t,c⟩,ht,rfl⟩ := List.mem_map.mp hn
      exact ih (ok.2 (t,c) ht) v

end OMA.ElevenQ53Window

/- The finite inputs and the kernel computations that check them are
independent at the declared cut points. The last group composes the cuts. -/

/- Decide prime-membership commitments while traversing only the initial
ordinary prime steps. Each terminal state may use an unconditional certified
subtree from the adaptive census. -/

namespace OMA.ElevenQ53Quarter
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow ElevenQ53Window

def Honors (rules : List (ℕ × Bool)) (S : Finset ℕ) : Prop :=
  ∀ t∈rules, (t.1 ∈ S ↔ t.2 = true)

def permits (q : ℕ) (rules : List (ℕ × Bool)) : Bool :=
  rules.all (fun t => if t.2 then decide (q ≤ t.1) else q != t.1)

def afterRules (q : ℕ) (rules : List (ℕ × Bool)) : List (ℕ × Bool) :=
  rules.filter (fun t => t.1 != q)

def missed (s : Node) (rules : List (ℕ × Bool)) : Bool :=
  rules.any (fun t => t.2 && decide (t.1 < s.first))

theorem permitted {S : Finset ℕ} {rules : List (ℕ × Bool)} {q : ℕ}
    (sat : Honors rules S) (mem : q ∈ S) (least : ∀ n∈S, q ≤ n) :
    permits q rules = true := by
  apply List.all_eq_true.mpr
  intro t ht
  cases val : t.2 with
  | false =>
    have neq : q ≠ t.1 := by
      intro eq
      have impossible := (sat t ht).mp (eq ▸ mem)
      simp [val] at impossible
    simp [neq]
  | true =>
    have h := least _ ((sat t ht).mpr val)
    simp [h]

theorem after_honors {S : Finset ℕ} {rules : List (ℕ × Bool)} (q : ℕ)
    (sat : Honors rules S) : Honors (afterRules q rules) (S.erase q) := by
  intro t ht
  obtain ⟨present,comp⟩ := List.mem_filter.mp ht
  have neq : t.1 ≠ q := bne_iff_ne.mp comp
  constructor
  · intro h
    exact (sat t present).mp (Finset.mem_of_mem_erase h)
  · intro yes
    exact Finset.mem_erase.mpr ⟨neq,(sat t present).mpr yes⟩

theorem missed_impossible {a s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (hit : missed s rules = true) : False := by
  obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp hit
  have pair : t.2=true ∧ t.1 < s.first := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
  exact (Nat.not_lt_of_ge (r.lower _ ((sat t ht).mpr pair.1))) pair.2

def route (ends : List Node) : ℕ → Node → List (ℕ × Bool) → Bool
  | 0, _, _ => false
  | k+1, s, rules =>
    if missed s rules then true else
    if ends.any (nodesMatch s) then true else
    if run true 1 s then true else
    hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
      !permits q rules || route ends k (after s q) (afterRules q rules))

theorem route_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (closed : ∀ n∈ends, ∀ U, ¬Realizes true a n U) (k : ℕ)
    {s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (ok : route ends k s rules = true) : False := by
  induction k generalizing s S rules with
  | zero => simp [route] at ok
  | succ k ih =>
    simp only [route] at ok
    split at ok
    next stale => exact missed_impossible r sat stale
    next _ =>
      split at ok
      next found =>
        obtain ⟨n,hn,same⟩ := List.any_eq_true.mp found
        exact closed n hn S (equal_of_match same ▸ r)
      next _ =>
        split at ok
        next fast => exact ElevenReplayCap.closed_of_replay ha 1 _ _ fast r
        next _ =>
          simp only [Bool.and_eq_true,List.all_eq_true] at ok
          obtain ⟨up,gap,lim⟩ : 2^s.twos < 2*s.denominator ∧
              2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 :=
            of_decide_eq_true ok.1
          obtain ⟨q,hq,mem,least,small⟩ := next_live r ha up gap lim
          have step := ok.2 q hq
          simp only [permitted sat mem least,Bool.not_true,Bool.false_or] at step
          exact ih (after_realizes r mem least small) (after_honors q sat) step

end OMA.ElevenQ53Quarter


namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound
def n0 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[],257*o.prod,z,f⟩
def n1 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[1],771*o.prod,z,f⟩
def n2 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[2],2313*o.prod,z,f⟩
def n11 (o : List ℕ) (z f : ℕ) : Node := ⟨o,[1,1],2313*o.prod,z,f⟩
def Pa : ℕ := 33548287
def Pb : ℕ := 524287
def Pc : ℕ := 16777183
def Pd : ℕ := 1048573
def Pe : ℕ := 131071
def Pf : ℕ := 2147483647
def Pg : ℕ := 16381
def Ph : ℕ := 1728511
def Pi : ℕ := 4194271
def Pj : ℕ := 67108351
def Pk : ℕ := 6267367
def Pl : ℕ := 33554167
def Pm : ℕ := 200555743
def Pn : ℕ := 2373247
def Po : ℕ := 783421
def Pp : ℕ := 55312351
def Pq : ℕ := 499711
def Pr : ℕ := 393143
def Ps : ℕ := 536866807
def Pt : ℕ := 4746493
def Pu : ℕ := 211
def Pv : ℕ := 1604445943
def Pw : ℕ := 18541
def Px : ℕ := 2147477503
def Py : ℕ := 63963007
def Pz : ℕ := 391711
def PA : ℕ := 7995391
def PB : ℕ := 1073733343
def PC : ℕ := 442498807
def PD : ℕ := 607551103
def PE : ℕ := 151887871
def PF : ℕ := 127926013
def PG : ℕ := 48767
def PH : ℕ := 1769996287
def PI : ℕ := 38273023
def PJ : ℕ := 9492991
def PK : ℕ := 149503
def PL : ℕ := 4294148101
def PM : ℕ := 12534271
def PN : ℕ := 31231
def PO : ℕ := 153064063
def PP : ℕ := 31981567
def PQ : ℕ := 1566847
def PR : ℕ := 786431
def PS : ℕ := 24481
def PT : ℕ := 2046816223
def PU : ℕ := 607551487
def PV : ℕ := 68718952447
def PW : ℕ := 303775741
def PX : ℕ := 200548351
def PY : ℕ := 16374529663
def PZ : ℕ := 4860411901
def Paa : ℕ := 97927
def Pab : ℕ := 31975711
def Pac : ℕ := 41159347
def Pad : ℕ := 2430205951
def Pae : ℕ := 109758463
def Paf : ℕ := 53593
def Pag : ℕ := 15990781
def Pah : ℕ := 2430205927
def Pai : ℕ := 66572383
def Paj : ℕ := 50138623
def Pak : ℕ := 2046820351
def Pal : ℕ := 105439231
def Pam : ℕ := 802193407
def Pan : ℕ := 12241
def Pao : ℕ := 6291437
def Pap : ℕ := 56629477381
def Paq : ℕ := 1327496447
def Par : ℕ := 77766541183
def Pas : ℕ := 146891
def Pat : ℕ := 255852511
def Pau : ℕ := 511611391
def Pav : ℕ := 1983103
def Paw : ℕ := 33292033
def Pax : ℕ := 37604201
def Pay : ℕ := 100663097
def Paz : ℕ := 6589567
def PaA : ℕ := 783487
def PaB : ℕ := 16777182
def PaC : ℕ := 31545343
def PaD : ℕ := 47786911
def PaE : ℕ := 2592763
def PaF : ℕ := 1554733
def PaG : ℕ := 9047911
def PaH : ℕ := 802224127
def PaI : ℕ := 1023408223
def PaJ : ℕ := 190386367
def PaK : ℕ := 195071
def PaL : ℕ := 3145721
def PaM : ℕ := 805304831
def PaN : ℕ := 511705021
def PaO : ℕ := 255850591
def PaP : ℕ := 761545471
def PaQ : ℕ := 105433087
def PaR : ℕ := 12535807
def PaS : ℕ := 18095821
def PaT : ℕ := 1224512503
def PaU : ℕ := 33548288
def PaV : ℕ := 374783
def PaW : ℕ := 648191
def PaX : ℕ := 102967
def PaY : ℕ := 28314755071
def PaZ : ℕ := 3121087
def Pba : ℕ := 38883294847
def Pbb : ℕ := 67108352
def Pbc : ℕ := 612366631
def Pbd : ℕ := 524288
def Pbe : ℕ := 13496194687
def Pbf : ℕ := 12482321
def Pbg : ℕ := 37604207
def Pbh : ℕ := 14296903
def Pbi : ℕ := 6267368
def Pbj : ℕ := 201325001
def Pbk : ℕ := 100278271
def Pbl : ℕ := 7079929447
def Pbm : ℕ := 226559393790
def Pbn : ℕ := 374771
def Pbo : ℕ := 4898049901
def Pbp : ℕ := 155533180927
def Pbq : ℕ := 226559393791
def Pbr : ℕ := 137412739231
def Pbs : ℕ := 226557735583
def Pbt : ℕ := 8187265783
def Pbu : ℕ := 33554168
def Pbv : ℕ := 16374560767
def Pbw : ℕ := 42317261983
def Pbx : ℕ := 16374529662
def Pby : ℕ := 306151423
def Pbz : ℕ := 1535112191
def PbA : ℕ := 1023410041
def PbB : ℕ := 1687027711
def PbC : ℕ := 1950875281
def PbD : ℕ := 1317099103
def PbE : ℕ := 3109213
def PbF : ℕ := 4194272
def PbG : ℕ := 780287
def PbH : ℕ := 82967551
def PbI : ℕ := 36191641
def PbJ : ℕ := 36191647
def PbK : ℕ := 23986111
def PbL : ℕ := 57189367
def PbM : ℕ := 191147647
def PbN : ℕ := 77766541182
def PbO : ℕ := 5996527
def PbP : ℕ := 9401023
def PbQ : ℕ := 52717927
def PbR : ℕ := 20742103
def PbS : ℕ := 33554166
def PbT : ℕ := 4898937727
def PbU : ℕ := 63963008
def PbV : ℕ := 55312352
def PbW : ℕ := 16777184
def PbX : ℕ := 4092891007
def PbY : ℕ := 20579711
def PbZ : ℕ := 18238903
def Pca : ℕ := 165935101
def Pcb : ℕ := 150416831
def Pcc : ℕ := 200555742
def Pcd : ℕ := 200555744
def Pce : ℕ := 536866808
def Pcf : ℕ := 805300007
def Pcg : ℕ := 137437872127
def Pch : ℕ := 511703623
def Pci : ℕ := 511701181
def Pcj : ℕ := 130996485247
def Pck : ℕ := 191888887
def Pcl : ℕ := 19253297143
def Pcm : ℕ := 84959772607
def Pcn : ℕ := 53984778751
def Pco : ℕ := 15607003231
def Pcp : ℕ := 10536793087
def Ka : List ℕ := [Pas,Pb,Pp,Pf,PL,PZ,Pbv]
def Kb : List ℕ := [Pb,Pp,PL,PZ,Pbv,Pcl]
def Kc : List ℕ := [Pw,Pq,Pb,PR,Pk,PB,PaY]
def Kd : List ℕ := [Pb,Po,Pi,PbO,Pa,Pp,PU]
def Ke : List ℕ := [Pan,Pg,PN,PK,Pd,Ph,PaZ,Pi]
def Kf : List ℕ := [Pg,Pw,Pq,Pb,PR,PB,Pbw]
def Kg : List ℕ := [Pg,PN,PG,Pe,PK,Pd,PQ,Ph]
def Kh : List ℕ := [Pv,Px,Pf,Pad,PL]
def Ki : List ℕ := [Pg,Pe,Pb,PbO,PJ,Pp,Pm]
def Kj : List ℕ := [Pu,Pg,PN,PK,Pd,PQ,PaZ,Pi]
def Kk : List ℕ := [PC,PD,805300003,Pv,Pf]
def Kl : List ℕ := [Pg,Paf,Pq,Pb,1793983,Pi,Pk]
def Km : List ℕ := [61,Pg,Pd,Pn,PaE,Pi,Pk]
def Kn : List ℕ := [Pg,28031,Paf,Pq,Po,Pd,Pi]
def Ko : List ℕ := [Pg,28031,Paf,Pe,Pq,Pd,Pk]
def Kp : List ℕ := [61,Pw,Pe,Pz,Pr,Pd,Ph]
def Kq : List ℕ := [61,Pw,Pe,Pr,Pb,Po,Ph]
def Kr : List ℕ := [Pu,Pg,Pw,Pe,PaV,Po,Pd]
def Ks : List ℕ := [127,Pg,28031,PN,Pb,PQ,Ph]
def Kt : List ℕ := [127,Pan,Pg,PN,Pb,Ph,1793983]
def Ku : List ℕ := [61,Pg,Pw,Pe,Pas,Pb,Ph]
def Kv : List ℕ := [Pu,Pg,Pw,Pe,PaV,Pb,Po]
def Kw : List ℕ := [Pu,Pg,PN,PG,PK,Po,Pi]
def Kx : List ℕ := [Pz,PJ,Pa,Py,Pca]
def Ky : List ℕ := [127,Pu,Pg,PN,Pb,PQ,1793983]
def Kz : List ℕ := [61,Pu,Pw,Pe,Pr,Po,Pd]
def KA : List ℕ := [Pw,Pe,Pr,Pq,Po,Ph]
def KB : List ℕ := [61,73,Pu,Pg,PS,PG,Pe,Pb]
def KC : List ℕ := [Pd,PQ,Pi,Pc,Pa]
def KD : List ℕ := [73,Pg,PN,PG,Paa,Pe,Ph]
def KE : List ℕ := [25741,PG,PO,Pm,Ps]
def KF : List ℕ := [61,Pu,Pw,Pe,Pr,Pb,Po]
def KG : List ℕ := [73,Pu,Pg,PN,Paa,PaZ,Pi]
def KH : List ℕ := [25741,PG,Pj,PO,Pm]
def KI : List ℕ := [61,Pu,Pg,Pw,Pe,Pas,Pb]
def KJ : List ℕ := [Pb,Pd,Ph,Pi,Pc]
def KK : List ℕ := [73,Pu,Pg,PS,PG,Pe,Pq]
def KL : List ℕ := [61,Pu,Pg,PS,PG,PK,Pb]
def KM : List ℕ := [Pu,Pw,Pe,Pr,Pq,Po]
def KN : List ℕ := [Pb,587563,Pd,Pi,PbP]
def KO : List ℕ := [Pu,Pg,28031,PN,Pd,PbE]
def KP : List ℕ := [61,Pg,Pw,Pe,587563,Ph]
def KQ : List ℕ := [Pq,Pb,587563,Pd,Ph]
def KR : List ℕ := [Pz,Pb,Po,Pd,PQ]
def KS : List ℕ := [127,Pg,28031,PN,Pz,Ph]
def KT : List ℕ := [127,Pu,Pg,PN,Pz,1793983]
def s0 : Node := (n1 [127,Pu,9343,Pg,PN,Pe,Pb,PaA] 123 783488)
def p0 : Plan := .next 2 [(PR,.jump 8186956800 1 [Pd,Ph,Pi,Pc,Paw,Pa,Pl,PbQ,Pp,Pai,Pj,Pby,PC,Ps,PB,PH,2002914967,2030764543,Px,Pf,3184091167,4261412863,PL,Pbl] []),(896927,.jump 442498806 1 [Pd,Ph,3587707,Pi,Pc,Paw,Pa,Pl,PbQ,Pp,Pai,Pj,114806623] []),(Pd,.jump 33292032 1 [Ph,3587711,Pi,Pao,11828237,11992703,Pbf] []),(Ph,.tail 2)]
def s1 : Node := (n1 [127,Pu,6121,9343,Pg,PN,Pe,Pb] 116 Pbd)
def p1 : Plan := .next 3 [(PaW,.jump 199005822 1 [PaA,Pd,PaF,PaE,Pi,PaR,Pc,PbR,Paw,Pa,Pl,Pai,Pj] []),(749543,.jump PbS 1 [PaA,Pd,PaF,Ph,Pi,PaR,Pc,Paw,Pa] []),(PbG,.jump PaB 1 [PaA,Pd,Ph,Pi,PaR] [((n0 [9343,Pg,PN,Pe,PbG,PaA,Pd,Ph] 148 Pc),.jump 137412739230 1 [Pj,199753471,Pby,Ps,Px,Pf,PL,8186956801,Pap,58560952327,PV] [])]),(PaA,.exit),(PR,.jump 33292032 1 [Pd,PaF,Ph,Pi,PaR,Pc] []),(896927,.jump 33292032 1 [Pd,PaF,Ph,3587707,Pi,PaR,Pc] []),(Pd,.jump 11828236 1 [PaF,Ph,2350463,3587711,Pi,Pao] []),(PaF,.tail 3),(Ph,.tail 2)]
def s2 : Node := (n0 [127,Pu,6121,9343,PN,Pe,Pr] 100 393144)
def p2 : Plan := .jump 67108350 1 [Pb,PaA,Pd,PaF,Ph,Pi,PaR,Pc,Paw,Pl,PbQ,Pp] [((n0 [127,9343,Pr,Pb,PaA,Pl,PbQ] 137 Pj),.jump 155524923390 1 [Pf,3184091167,4261412863,8522758417,9720307711,53561413831,58560952327] []),((n0 [6121,9343,PN,Pr,Pd,Ph,Paw] 134 Pj),.jump Pbm 1 [Px,Pf,3209166847,6418333693,7320128383,102693339103] []),((n0 [127,6121,9343,PN,Pe,Pr,Pd,Pp] 138 Pj),.jump 2030764542 1 [Pby,398011903,PC] []),((n0 [127,6121,9343,PN,Pe,Pr,Pd,Ph] 133 Pj),.jump 2030764542 1 [Pj,Pby,398011903,Ps] []),((n0 [9343,PN,Pr,PaF,Ph,Pc,Pl] 146 Pj),.jump 2147483646 1 [199005823,Pby,PB] [])]
def s3 : Node := (n1 [127,Pu,6121,9343,Pg,PN,Pe] 97 131072)
def p3 : Plan := .next 3 [(PaK,.jump 442498806 1 [Ph,Pi,12484543,PaR,Pa,Pl,PbQ,Pp,Pj,Pby] []),(Pbn,.jump 199005822 1 [Pb,PaA,Pd,PaF,Ph,Pi,PaR,Pc,Paw,Pa,Pl,Pp,Pai,Pj] []),(Pr,.exit),(Pb,.exit),(PaW,.jump 12535806 1 [PaA,PaF,PaE,Pi] []),(749543,.jump 4194270 1 [PaA,PaF,Ph] []),(PbG,.tail 3),(PaA,.jump 9437170 1 [PR,896927,Ph,3587707,3587711,Pi,5381561] []),(PR,.tail 2),(896927,.tail 2)]
def s4 : Node := (n1 [127,Pu,6121,9343,Pg,PN] 80 31232)
def p4 : Plan := .next 4 [(81023,.jump 1579608726 1 [PaA,PaF,PaR,Pa,Pai,PbH,Pca,199005823,Pby,394902181,398011903,658554943] []),(Pe,.exit),(160781,.tail 4),(PaK,.tail 4),(Pbn,.tail 3),(Pr,.tail 3),(Pb,.tail 3)]
def s5 : Node := (n1 [127,6121,9343,Pg,25741] 72 25742)
def p5 : Plan := .next 2 [(PaK,.tail 2),(Pr,.jump PaB 1 [Pb,PaA,Pd,PaF,PaR] []),(Pb,.next 3 [(PbG,.tail 3),(PaA,.tail 3),(PR,.tail 3),(896927,.jump 33548286 1 [Pd,PaF,3587707,PaR,Pc] []),(Pd,.tail 2)]),(PbG,.tail 2),(PaA,.tail 2)]
def s6 : Node := (n1 [61,127,Pu,6121,9343,Pg] 71 16382)
def p6 : Plan := .next 5 [(25741,.exit),(PN,.exit),(PG,.jump 1048572 1 [PaX,Pe,Pq,Pb,PaA] []),(Paf,.tail 5),(81023,.tail 2),(PaX,.tail 3),(Pe,.tail 2)]
def s7 : Node := (n1 [73,15493,Pg,Pb,Po,Ph] 104 1728512)
def p7 : Plan := .jump 805304830 1 [PaG,13571867,Pc,PaS,Pa,PbI,PbJ,Pbg,PI,Pp,Pay,108574943,Pcb,PO,217149887,325724807,380755967,434299771,PC] [((n1 [Pb,Po,Ph,PaG,Pa] 118 PaM),.jump 37060243446 1 [PaM,1158132607,Paq,Pf,3221219327,4632530431,6441271103,6948795641,12884877307,19327315961,27795182567] [])]
def s8 : Node := (n1 [73,Pu,Pg,Pb,Po,Pav] 98 1983104)
def p8 : Plan := .jump 805304830 1 [5914751,Pk,Pc,PaC,Pa,Pax,Pbg,PI,Pay,Pcb,PO,Pm,663627071,663747341] [((n0 [73,Pu,Pb,Pav,Pa,Pax] 113 PaM),.jump 313532612460 1 [Pf,3347477863,Pbo,PbT,9796099801,18530114431,43921706767,78368798407,244365884071] []),((n1 [Pu,Pb,Pav,Pk,Pa,PI] 131 PaM),.jump 154026811386 1 [1203334463,PH,Pf,3221219327,3347477863,6441271103,12884877307,15868973243,19253351407,19327315961,38506702813,38506702847,Pbw,51539607551,63475892971,80339468711] [])]
def s9 : Node := (n1 [73,Pu,15493,Pg,Pb,Po] 91 783422)
def p9 : Plan := .next 2 [(Ph,.exit),(Pav,.exit),(PaL,.jump 918550530 1 [Pk,PaG,PaS,PaC,Pa,PbI,PbJ,PI,PO,Pm,201326143,418434943] []),(5914751,.tail 2),(5949311,.jump 31545342 1 [Pk,Pc] []),(Pk,.jump 31545342 1 [PaG,13571867,Pc,PaS] [])]
def s10 : Node := (n1 [73,Pu,15493,Pg,Pz,Pb] 90 Pbd)
def p10 : Plan := .next 2 [(PaW,.jump 1224512502 1 [PaE,PaG,Pc,PaS,PbR,Pa,PbI,PbJ,PI,PO,PaH,1158132607] [((n0 [15493,PaE,Pc,PO,PaH] 125 PaT),.jump 19592200062 1 [PaT,Pf] [])]),(Po,.exit),(PR,.jump 418434942 1 [Ph,Pav,PaG,Pc,PaS,PaC,Pa,PbI,PbJ,PI,Pp,PO,229637851] []),(Pd,.jump 142783462 1 [Ph,Pav,5914751,5949311,Pao,PaG,13571867,PaS,PaC,Pa,PbI,PbJ,PI,Pp,78456551,108574943] []),(Ph,.jump 18095820 1 [Pav,PaL,5949311,PaG,13571867,Pc] []),(Pav,.tail 2)]
def s11 : Node := (n1 [73,Pu,15493,Pg,Pz] 71 391712)
def p11 : Plan := .next 3 [(Pr,.jump 418434942 1 [Po,Ph,Pav,Pk,PaG,PaS,PaC,PbI,PbJ,PI,Pp,Pm] []),(Pb,.exit),(PaW,.jump 18095820 1 [Po,Pav,PaE,Pk,PaG] [((n0 [73,Pg,Pav,PaE,Pk] 94 PaS),.jump 58562277246 1 [Pa,PI,PO,Pm,PaT,Pv,Pf,Pbo,9796099801,18530114431,19592200063] []),((n0 [73,Pg,Po,Pav,PaE] 91 PaS),.jump 153064062 1 [PbR,Pa,PI] [])]),(Po,.next 2 [(PR,.jump Pcc 1 [Ph,Pav,Pk,PaG,PaS,PaC,Pa,PbI,PbJ,PI,Pp,PO] []),(Ph,.tail 2)]),(PR,.tail 3)]
def s12 : Node := (n1 [73,Pu,Pan,15493,Pg] 66 16382)
def p12 : Plan := .next 2 [(371831,.jump 55312350 1 [Pz,Pb,Po,Pd,PQ,Ph,Pk,Pc,23797183,PaC,Pa,PI] []),(Pz,.exit),(Pr,.jump 31545342 1 [Pb,Pd,PQ,Ph,Pav,PaG,Pc,PaS] []),(Pb,.next 4 [(PaW,.jump PaB 1 [Pd,PQ,Pav,PaE,PaG] []),(PR,.jump PaB 1 [Pd,PQ,Ph,Pav,PaG] []),(Pd,.tail 4),(PQ,.tail 3)]),(PR,.tail 2)]
def s13 : Node := (n1 [Pg,Pe,Pq,Pd,Ph,PU,Pv] 161 1604445944)
def p13 : Plan := .tail 6
def s14 : Node := (n1 [Pg,Pe,Pq,Pd,Ph,Pm,PU] 158 607551488)
def p14 : Plan := .next 4 [(Paq,.jump 84959772606 1 [Pv,Px,Pf,PL,PV] []),(Pbz,.jump 68718952446 1 [Pv,Px,Pf,PL,Pap] []),(Pv,.exit),(Px,.tail 4),(Pf,.tail 3),(3645308921,.tail 2)]
def s15 : Node := (n1 [Pg,Pw,Pe,Pq,Pd,Ph,Pv] 146 1604445944)
def p15 : Plan := .tail 6
def s16 : Node := (n0 [Pg,Pw,Pe,Pq,Pd,Pm,Paq] 151 1327496448)
def p16 : Plan := .jump 4860411900 1 Kh []
def s17 : Node := (n1 [Pg,Pw,Pe,Pq,Pd,Ph,Pm] 143 Pcd)
def p17 : Plan := .next 5 [(402650111,.jump 412313713662 1 [Pv,Px,Pf,Pad,PZ,Pap,Pbp,Pbq] []),(PU,.exit),(Paq,.exit),(Pbz,.jump 4860411900 1 Kh []),(Pv,.exit),(Px,.tail 5),(Pf,.tail 3)]
def s18 : Node := (n1 [Pg,Pe,Pq,Pd,Ph,Pk,PE] 151 151887872)
def p18 : Plan := .next 3 [(1203334463,.jump 56629477380 1 [Px,Pf,PL,19253351407,38506702813] []),(Paq,.jump 137412739230 1 [Px,Pf,PL,PV,Pcm] []),(Pbz,.jump 137412739230 1 [Px,Pf,PL,Pap,PV] []),(Px,.tail 3),(Pf,.tail 2)]
def s19 : Node := (n1 [Pg,Pw,Pe,Pq,Pd,Ph,Pk] 138 Pbi)
def p19 : Plan := .next 4 [(PE,.exit),(Pm,.exit),(402650111,.tail 4),(PU,.tail 2)]
def s20 : Node := (n1 [Po,Pd,Ph,PJ,Pa,Py,Ps] 174 Pce)
def p20 : Plan := .next 5 [(PT,.next 1 [(25769730047,.jump 1649262722982 1 [103078920187,206157840373,Pbq,311066329087,410738229247,906237575167] [])]),(Px,.tail 2),(Pf,.tail 5)]
def s21 : Node := (n1 [Po,Pd,Ph,PJ,Pa,Py,Pj] 171 Pbb)
def p21 : Plan := .next 4 [(Ps,.exit),(805300211,.jump 410738229246 1 [PT,Px,Pf,Pbq,311066329087] []),(Paq,.jump 410738229246 1 [PT,Px,Pf,Pcm,311066329087] []),(PT,.tail 4),(Px,.tail 2)]
def s22 : Node := (n1 [Pe,Po,Pd,Ph,PJ,Pa,Py] 162 PbU)
def p22 : Plan := .next 4 [(Pj,.exit),(PF,.tail 4)]
def s23 : Node := (n1 [Pe,Pq,Po,Pd,Ph,PJ,Pa] 155 PaU)
def p23 : Plan := .next 3 [(Pp,.tail 3),(Py,.exit),(Pj,.tail 3)]
def s24 : Node := (n1 [Pg,Po,Pd,PJ,Pp,Py,Pj] 165 Pbb)
def p24 : Plan := .next 6 [(PF,.tail 6),(Pcb,.jump 154026834942 1 [PC,Ps,PT,Px,Pf] []),(383778041,.tail 3),(PC,.tail 2)]
def s25 : Node := (n1 [Pg,Pe,Po,Pd,PJ,Pp,Py] 156 PbU)
def p25 : Plan := .next 3 [(Pj,.exit),(PF,.tail 3)]
def s26 : Node := (n1 [Pg,Pe,Pq,Po,Pd,PJ,Pp] 149 PbV)
def p26 : Plan := .next 2 [(Py,.exit),(Pj,.tail 2)]
def s27 : Node := (n1 [Pg,Pe,Pq,Po,Pd,Ph,PJ] 144 9492992)
def p27 : Plan := .next 4 [(Pa,.exit),(Pbg,.jump Pbx 1 [Pp,Py,Pj,PF,PC,Ps,PT,Px,Pf,2406669247,PL,4813338493] []),(Pp,.exit),(Py,.tail 4)]
def s28 : Node := (n1 [Pg,Pw,Pe,Pq,Po,Pd,Ph] 135 1728512)
def p28 : Plan := .next 3 [(Pk,.exit),(Pao,.jump Pbm 1 [PE,PW,402651967,PU,Pf,Pah,Pad,PL,PZ,6442431487,12884862973,Pba,Pap,PV,Pbr,Pbp,206157807103] []),(7119743,.jump 536866806 1 [Pp,Py,Pj,PF,PC] []),(PJ,.exit),(Pa,.next 3 [(Pbg,.jump 303775740 1 [Pp,Py,Pj,PF,PE] []),(Pp,.tail 3)]),(Pbg,.tail 3),(Pp,.tail 2)]
def s29 : Node := (n1 [Pu,Po,Pd,Pn,Pa,Pl,PF] 156 127926014)
def p29 : Plan := .next 3 [(455663423,.jump 453117753342 1 [PB,PH,Px,Pf,PY,29162459071,Pbs,384579929011,410738229247] []),(Pcf,.jump Pbx 1 [PH,Px,Pf] []),(PB,.jump Pbx 1 [PH,1983621971,Px,Pf,5309973671,6009061403,6140448623,6441271103,6442432511] []),(PH,.tail 3),(1983621971,.tail 3),(Px,.tail 2)]
def s30 : Node := (n1 [Pu,Po,Pd,Pn,Pa,Pl,Py] 155 PbU)
def p30 : Plan := .next 6 [(PF,.exit),(Pcb,.jump 154026834942 1 [PB,PH,PT,Px,Pf] []),(Pbj,.tail 6)]
def s31 : Node := (n1 [Pu,Pq,Po,Pd,Pn,Pa,Pl] 148 Pbu)
def p31 : Plan := .next 1 [(Pbg,.jump 453117753342 1 [PH,Px,Pf,2406669247,4813338493,Pbe,Pcn,Pbs] []),(Py,.exit)]
def s32 : Node := (n1 [Pu,Pq,Po,Pd,Pn,Pi,Pa] 145 PaU)
def p32 : Plan := .next 3 [(Pl,.exit),(Pbg,.jump 2147483646 1 [Py,PF,PH,PT,Px] []),(Py,.tail 3)]
def s33 : Node := (n1 [Pu,Pg,Pq,Po,Pd,Pn,Pi] 134 PbF)
def p33 : Plan := .next 7 [(Pa,.exit),(Pl,.tail 7),(Pbg,.tail 3),(Py,.tail 2)]
def s34 : Node := (n1 [Pu,Pg,Pe,Pq,Pd,Pn,Pk] 132 Pbi)
def p34 : Plan := .next 4 [(Pao,.jump 53984778750 1 [Pm,402651967,Pv,PH,Pf,PL,5309972827,6442431487,12884862973,Pbe,PaY,Pbw] []),(Pa,.tail 4),(Pax,.tail 2)]
def s35 : Node := (n1 [Pu,Pg,Pe,Pq,Po,Pd,Pn] 129 2373248)
def p35 : Plan := .next 6 [(Pi,.exit),(Pt,.tail 6),(Pk,.exit),(Pao,.tail 3)]
def s36 : Node := (n0 [Pu,Pg,Pw,Pq,Pi,Pk,Pao] 131 6291438)
def p36 : Plan := .jump 206157807102 2 [PJ,Pa,Pl,Py,PF,PE,Pm,PW,402651967,PU,PB,Pv,PH,PT,Pf,Pah,Pad,PZ,5309972827,6442431487,Pbl,12884862973,Pbe,PY,PaY,Pba,Pbw,Pcn,128193362701,Pcg,155531957221,Pbp] [((n0 [PJ,Pa,Pl,Py,402651967,Pv,PH,Pf] 229 206157807103),.tail 2)]
def s37 : Node := (n1 [Pu,Pg,Pw,Pq,Pd,Pi,Pk] 130 Pbi)
def p37 : Plan := .next 4 [(Pao,.exit),(7119743,.jump 113915880 1 [28478971,Pa,Pl,56957941,Py] []),(PJ,.tail 4)]
def s38 : Node := (n1 [Pu,Pg,Pw,Pq,Po,Pd,Pi] 127 PbF)
def p38 : Plan := .next 1 [(Pk,.exit),(Pao,.jump 151887870 1 [PJ,Pa,Pl,Py,PF] [])]
def s39 : Node := (n1 [Pu,Pg,Pw,Pe,Pq,Po,Pd] 122 1048574)
def p39 : Plan := .next 3 [(Ph,.exit),(Pn,.exit),(Pi,.exit),(Pk,.tail 3),(Pao,.tail 2)]
def s40 : Node := (n1 [Pb,Ph,Pa,PF,PD,PB,Pv] 192 1604445944)
def p40 : Plan := .tail 5
def s41 : Node := (n1 [Pb,Ph,Pa,PF,Pm,PD,PB] 189 1073733344)
def p41 : Plan := .next 4 [(Pv,.exit),(Pf,.tail 4)]
def s42 : Node := (n1 [Pb,Ph,Pa,Pl,PF,Pm,PD] 184 607551104)
def p42 : Plan := .next 4 [(Pcf,.jump 824627207166 1 [Pv,Pf,PY,Par,Pbq] []),(PaM,.jump Pbm 1 [Pv,Pf,PY,51539509183,Par] []),(PB,.exit),(Paq,.jump 140711445970950 1 [Pv,Pf,PY,Par,Pcm] []),(Pv,.tail 4),(Pf,.tail 2)]
def s43 : Node := (n1 [Pb,Ph,Pt,Pa,Pl,PF,Pm] 177 Pcd)
def p43 : Plan := .next 4 [(PD,.exit),(Pcf,.tail 3),(PaM,.jump Pbm 1 [PB,Pv,Pf,PY,51539509183] []),(PB,.tail 4),(Paq,.tail 3),(Pv,.tail 3)]
def s44 : Node := (n1 [Pb,Ph,Pt,Pk,Pa,Pl,PF] 172 127926014)
def p44 : Plan := .next 3 [(Pm,.exit),(Pbj,.jump Pbm 1 [PD,805300003,Pf,PY,Par] []),(PD,.tail 3),(PaM,.tail 2),(PB,.tail 2)]
def s45 : Node := (n1 [Pb,Ph,Pt,Pk,Pa,Pl,Py] 171 PbU)
def p45 : Plan := .next 3 [(PF,.exit),(Pm,.next 4 [(Pbj,.jump PbN 1 [PD,805300003,Pv,PT,Pf] []),(383778041,.tail 4),(PD,.tail 3)]),(Pbj,.tail 3),(PD,.tail 2)]
def s46 : Node := (n1 [Pq,Pb,Pt,Pa,Pl,Pm,PC] 177 442498808)
def p46 : Plan := .next 5 [(PD,.tail 5),(Pcf,.tail 2),(PaM,.tail 4),(PB,.tail 3),(Pbz,.tail 2)]
def s47 : Node := (n1 [Pq,Pb,Pt,Pa,Pl,Pp,Pm] 174 Pcd)
def p47 : Plan := .next 4 [(Pbj,.jump PbN 1 Kk []),(PC,.exit),(PD,.tail 4),(PaM,.tail 2),(PB,.tail 2)]
def s48 : Node := (n1 [Pq,Pb,Pt,Pk,Pa,Pl,Pp] 169 PbV)
def p48 : Plan := .next 4 [(Pm,.exit),(Pbj,.jump 26388070498302 1 [PC,PD,805300003,Pf,Par] []),(PC,.tail 4),(PD,.tail 2)]
def s49 : Node := (n1 [Pq,Pb,Ph,Pt,Pk,Pa,Pl] 164 Pbu)
def p49 : Plan := .next 2 [(Pax,.jump 906237575166 1 [PD,PB,Pf,Par,Pbq] []),(Pp,.exit),(Py,.exit),(Pm,.tail 2)]
def s50 : Node := (n1 [Pq,Pb,Ph,Pi,Pt,Pk,Pa] 161 PaU)
def p50 : Plan := .next 7 [(Pl,.exit),(Pax,.jump PbN 1 [Pp,Py,PF,PC,PD,PT,Pf,PY] []),(Pp,.tail 7),(Py,.tail 2)]
def s51 : Node := (n1 [Pg,Ph,Pi,Pt,Pc,PF,Pm] 168 Pcd)
def p51 : Plan := .next 3 [(PD,.next 2 [(Paq,.jump PbN 1 [Pv,Pf,PY] []),(Pv,.jump 56629477380 1 [1610600063,Pf,3221200127,6140448623,PY,51539607551] []),(1610600063,.tail 2),(Pf,.tail 2)]),(Paq,.tail 3),(Pv,.tail 3),(1610600063,.tail 2)]
def s52 : Node := (n1 [Pg,Ph,Pi,Pt,Pk,Pc,PF] 163 127926014)
def p52 : Plan := .next 2 [(Pm,.exit),(PD,.tail 2)]
def s53 : Node := (n1 [Pg,Ph,Pi,Pt,Pk,Pc,Py] 162 PbU)
def p53 : Plan := .next 3 [(Pay,.jump 906237575166 1 [Pm,PD,Pv,PT,Pf,25769752831,Pap,Par,Pcg,Pbq,412316045311,824632090591] []),(PF,.exit),(Pm,.tail 3)]
def s54 : Node := (n1 [Pg,Pq,Ph,Pt,Pk,Pc,Pl] 158 Pbu)
def p54 : Plan := .next 4 [(PD,.tail 4),(Pcf,.tail 2),(PB,.jump 154026811386 1 [1203334463,Paq,Pbz,Pf,19253351407,38506702813,38506702847,51539200463,51539607551,Pap,Pcm] []),(1203334463,.tail 2),(Paq,.tail 2),(Pbz,.tail 2)]
def s55 : Node := (n1 [Pg,Pq,Pi,Pt,Pk,Pc,Pp] 160 PbV)
def p55 : Plan := .next 3 [(Pay,.jump 137437872126 1 [PC,PD,Pf,25769752831,Par] []),(Pm,.next 5 [(PC,.tail 5),(PD,.tail 3)]),(PC,.tail 3)]
def s56 : Node := (n1 [Pg,Pq,Ph,Pi,Pt,Pk,Pc] 155 PbW)
def p56 : Plan := .next 5 [(Pa,.tail 5),(Pl,.exit),(Pax,.tail 3),(Pp,.exit),(Py,.exit),(Pay,.tail 2)]
def s57 : Node := (n1 [Pg,Pq,Pb,Pt,Pk,Pl,Pp] 158 PbV)
def p57 : Plan := .next 1 [(Py,.next 3 [(PF,.next 3 [(Pm,.next 3 [(Pbj,.jump Pbx 1 Kk []),(PC,.tail 3),(PD,.tail 2)]),(Pbj,.tail 3),(PC,.tail 2)]),(Pm,.tail 3)])]
def s58 : Node := (n1 [Pg,Pq,Pb,Ph,Pt,Pk,Pl] 153 Pbu)
def p58 : Plan := .next 4 [(Pax,.jump Pbx 1 [Pp,Py,PF,PC,PD,PB,PT,Pf] []),(Pp,.exit),(Py,.tail 4)]
def s59 : Node := (n1 [Pg,Pq,Pb,Ph,Pi,Pt,Pk] 150 Pbi)
def p59 : Plan := .next 3 [(Pc,.exit),(Pa,.exit),(Pl,.exit),(Pax,.jump 2046816222 1 [Pp,Py,PF,PC,PD] []),(Pp,.tail 3)]
def s60 : Node := (n1 [Pg,Pq,Pb,Po,Ph,Pi,Pt] 147 4746494)
def p60 : Plan := .next 3 [(Pk,.exit),(Pc,.next 5 [(Pa,.tail 5),(Pl,.tail 3)]),(Pa,.tail 3),(Pl,.tail 2)]
def s61 : Node := (n1 [Pg,Pq,Pb,Po,Ph,Pn,Pi] 146 PbF)
def p61 : Plan := .next 5 [(Pt,.exit),(Pk,.tail 5)]
def s62 : Node := (n1 [Pg,Pe,Pq,Pb,Po,Ph,Pn] 141 2373248)
def p62 : Plan := .next 5 [(PaL,.jump 137437872126 1 [Pi,Pt,Pk,Pa,Pl,Pp,Py,Pj,PF,Pm,201326143,PC,Ps,PD,PB,Pv,PT,Pf,PL,PY,Pap,PV,Par,Pbr] []),(Pi,.exit),(Pt,.tail 5)]
def s63 : Node := (n1 [Pg,Pw,Pe,Pq,Pb,Po,Ph] 134 1728512)
def p63 : Plan := .next 3 [(Pn,.exit),(PaL,.jump 55312350 1 [Pi,Pk,PJ,Pa,Pl] []),(Pi,.tail 3),(Pk,.tail 2)]
def s64 : Node := (n0 Kc 168 Pbs)
def p64 : Plan := .jump 35184094183422 1 [933197898943,2488530894847,3624288649087,7465583191543,9954123579391] []
def s65 : Node := (n0 Kf 160 Pbs)
def p65 : Plan := .jump 9954123579390 1 [311065768543,933197898943,2488530894847,5416609533823,7465583191543] []
def s66 : Node := (n0 [Pu,Pg,Pw,Pe,Pq,Pb,Po,PR] 139 786432)
def p66 : Plan := .jump 226557735582 1 [Pn,Pi,Pt,Pk,PJ,Pc,Pa,Pl,Py,Pj,PF,PE,Pm,PW,Ps,PD,PU,PB,Pv,PH,PT,Pf,Pah,Pad,PL,PZ,Pbl,Pbe,PY,PaY,Pba,Pbw,Pcn,PV,Par,113278896487,128193362701,Pbr,Pcg,155531957221,Pbp,169919427583] [((n0 Kc 168 Pbs),.exit),((n0 Kf 160 Pbs),.exit)]
def s67 : Node := (n1 [Pu,Pg,Pw,Pe,Pq,Pb,Po] 121 783422)
def p67 : Plan := .next 3 [(PR,.exit),(Pd,.exit),(Ph,.exit),(Pn,.next 3 [(PaL,.jump 63963006 1 [Pi,Pt,Pk,Pa,Pl] []),(Pi,.tail 3),(Pt,.tail 2)]),(PaL,.tail 3),(Pi,.tail 2)]
def s68 : Node := (n0 [Pg,Pw,Pe,Pz,Pq,Pb,PaW] 130 648192)
def p68 : Plan := .jump 311065768542 1 [Po,Pd,Pn,PaE,Pi,Pt,Pk,PJ,Pc,PbR,Pa,Pl,Py,Pj,PF,PE,Pm,PW,Ps,PD,PU,PaH,PB,Pv,PT,Px,Pf,Pah,Pad,PL,PZ,PY,Pba,51342344191,58101709207,PV,Par,Pbr,Pcg,155531957221,Pbp,274825478461] []
def s69 : Node := (n0 [Pu,Pg,Pw,Pe,Pz,Pq,Pb,PR] 138 786432)
def p69 : Plan := .jump 23341812120 1 [Pd,Ph,Pn,Pi,Pt,PJ,Pc,Pa,Pl,Pp,Py,Pj,PF,PE,PW,PC,Ps,PD,PU,PaH,PB,PH,PT,Px,Pf,Pah,Pad,PL,PZ,Pbl,Pbe,PY] []
def s70 : Node := (n1 [Pu,Pg,Pw,Pe,Pz,Pq,Pb] 120 Pbd)
def p70 : Plan := .next 6 [(PaW,.exit),(Po,.exit),(PR,.exit),(Pd,.tail 6),(Ph,.tail 4),(Pn,.tail 2)]
def s71 : Node := (n1 [Pu,Pg,Pw,Pe,Pz,Pq] 101 499712)
def p71 : Plan := .next 7 [(Pb,.exit),(PaW,.jump 6267366 1 [Po,Pn,PaE,Pi,Pt] []),(Po,.tail 7),(PR,.tail 2)]
def s72 : Node := (n0 [Pw,Pr,Pb,Pk,Pl,Pp,PaN] 163 511705022)
def p72 : Plan := .tail 7
def s73 : Node := (n0 [Pw,Pr,Pb,Pk,Pl,Pp,Pat] 162 255852512)
def p73 : Plan := .next 5 [(PC,.tail 5),(PaN,.exit),(PU,.tail 3),(PB,.tail 2)]
def s74 : Node := (n0 [Pw,Pr,Pb,PA,Pl,Pm,PC] 165 442498808)
def p74 : Plan := .tail 5
def s75 : Node := (n0 [Pw,Pr,Pb,PA,Pl,Pp,Pm] 162 Pcd)
def p75 : Plan := .next 5 [(PC,.exit),(PU,.tail 4),(PB,.tail 5),(Pv,.tail 3)]
def s76 : Node := (n0 [Pw,Pr,Pb,Pk,PA,Pl,Pp] 157 PbV)
def p76 : Plan := .next 4 [(PE,.tail 3),(Pm,.exit),(Pat,.exit),(PC,.tail 4),(PU,.tail 2)]
def s77 : Node := (n0 [Pw,Pr,Pb,Ph,Pk,PA,Pl] 152 Pbu)
def p77 : Plan := .next 3 [(Pp,.exit),(PE,.next 3 [(Pm,.next 1 [(Pat,.next 6 [(PW,.tail 6),(PaN,.tail 3)])]),(Pat,.tail 3)]),(Pm,.tail 3)]
def s78 : Node := (n0 [Pw,Pr,Pb,Ph,Pi,Pk,PA] 149 7995392)
def p78 : Plan := .next 6 [(Pl,.exit),(Pp,.tail 6)]
def s79 : Node := (n0 [61,Pw,Pr,Pb,Ph,Pi,Pk] 132 Pbi)
def p79 : Plan := .next 6 [(PA,.exit),(PJ,.tail 5),(Pc,.tail 6),(PP,.tail 2)]
def s80 : Node := (n0 [61,Pw,Pr,Pb,Po,Ph,Pi] 129 PbF)
def p80 : Plan := .next 4 [(Pk,.exit),(PA,.next 7 [(PJ,.tail 7),(Pag,.tail 4),(Pc,.tail 2)]),(PJ,.tail 4),(Pc,.tail 2)]
def s81 : Node := (n0 Kq 124 Pn)
def p81 : Plan := .next 8 [(Pn,.tail 7),(Pi,.exit),(Pk,.tail 8),(PA,.tail 4)]
def s82 : Node := (n0 [Pu,Pe,Pr,Pd,Pk,PP,PE] 147 151887872)
def p82 : Plan := .next 5 [(Pm,.tail 4),(PW,.tail 5)]
def s83 : Node := (n0 [Pu,Pw,Pe,Pr,Pd,Pk,PP] 134 31981568)
def p83 : Plan := .next 4 [(PE,.exit),(Pm,.tail 4)]
def s84 : Node := (n0 [61,Pu,Pw,Pe,Pr,Pd,Pk] 115 Pbi)
def p84 : Plan := .next 3 [(PP,.exit),(Pj,.next 5 [(Pal,.next 8 [(PE,.tail 8),(Pm,.tail 2)]),(PE,.tail 5),(Pm,.tail 2)]),(Pal,.tail 3),(PE,.tail 3)]
def s85 : Node := (n0 [Pu,Pw,Pe,Pr,Po,Pd,Pag] 130 15990782)
def p85 : Plan := .next 5 [(Pj,.tail 5),(PE,.tail 3)]
def s86 : Node := (n0 [Pu,Pw,Pe,Pr,Po,Pd,PA] 129 7995392)
def p86 : Plan := .next 1 [(Pag,.exit)]
def s87 : Node := (n0 Kz 112 Pn)
def p87 : Plan := .next 3 [(Pk,.exit),(PA,.exit),(PJ,.tail 3)]
def s88 : Node := (n0 [61,Pu,Pr,Pi,Pt,Pk,Pc] 132 PbW)
def p88 : Plan := .next 6 [(PP,.tail 6),(Pl,.tail 3)]
def s89 : Node := (n0 [61,Pu,Pr,Pb,Pi,Pt,Pk] 127 Pbi)
def p89 : Plan := .next 7 [(PA,.tail 7),(Pc,.exit),(PP,.tail 2)]
def s90 : Node := (n0 [61,Pu,Pr,Pb,Po,Pi,Pt] 124 4746494)
def p90 : Plan := .next 6 [(Pk,.exit),(PA,.tail 6),(Pc,.tail 2)]
def s91 : Node := (n0 [61,Pu,Pr,Pb,Po,Pn,Pi] 123 PbF)
def p91 : Plan := .next 5 [(Pt,.exit),(Pk,.tail 5),(PA,.tail 3)]
def s92 : Node := (n0 [61,Pu,Pe,Pr,Pb,Po,Pn] 118 2373248)
def p92 : Plan := .next 5 [(Pi,.exit),(Pt,.tail 5),(Pk,.tail 3)]
def s93 : Node := (n0 KF 111 Pn)
def p93 : Plan := .next 5 [(Pn,.exit),(Pi,.tail 5),(Pk,.tail 2)]
def s94 : Node := (n0 [61,Pz,Pr,Pd,Ph,Pt,Pl] 140 Pbu)
def p94 : Plan := .tail 4
def s95 : Node := (n0 [61,Pz,Pr,Pd,Ph,Pi,Pt] 137 4746494)
def p95 : Plan := .next 1 [(Pl,.exit),(Pp,.next 6 [(191154967,.tail 4),(383707567,.tail 6),(PC,.tail 4),(Pch,.tail 2)])]
def s96 : Node := (n0 [61,Pz,Pr,Pd,Ph,Pn,Pi] 136 PbF)
def p96 : Plan := .next 2 [(Pt,.exit),(PA,.next 8 [(Pag,.tail 8),(Pl,.tail 2)]),(PP,.tail 2)]
def s97 : Node := (n0 [61,Pe,Pz,Pr,Pd,Ph,Pn] 131 2373248)
def p97 : Plan := .next 5 [(Pi,.exit),(Pt,.tail 5),(PA,.tail 2)]
def s98 : Node := (n0 Kp 124 Pn)
def p98 : Plan := .next 3 [(Pn,.exit),(Pi,.tail 3)]
def s99 : Node := (n0 [Pw,Pr,Pk,Pl,Pp,PF] 142 127926014)
def p99 : Plan := .next 4 [(PE,.next 5 [(Pm,.tail 5),(PW,.tail 4),(PC,.tail 2)]),(Pm,.tail 4)]
def s100 : Node := (n0 [Pw,Pr,Pk,Pl,Pp,Py] 141 PbU)
def p100 : Plan := .next 7 [(PF,.exit),(PE,.tail 7)]
def s101 : Node := (n0 [Pw,Pr,Pq,Pk,Pl,Pp] 134 PbV)
def p101 : Plan := .next 2 [(Py,.exit),(PE,.tail 2)]
def s102 : Node := (n0 [Pw,Pr,Pq,Ph,Pk,Pl] 129 Pbu)
def p102 : Plan := .next 4 [(Pp,.exit),(Py,.tail 4)]
def s103 : Node := (n0 [Pw,Pr,Pq,Ph,Pi,Pk] 126 Pbi)
def p103 : Plan := .next 4 [(Pl,.exit),(Pp,.tail 4)]
def s104 : Node := (n0 [Pw,Pr,Pq,Po,Ph,Pi] 123 PbF)
def p104 : Plan := .next 3 [(Pk,.exit),(PJ,.tail 3)]
def s105 : Node := (n0 KA 118 Pn)
def p105 : Plan := .next 8 [(Pn,.tail 8),(Pi,.exit),(Pk,.tail 2)]
def s106 : Node := (n0 KM 105 Pn)
def p106 : Plan := .tail 12
def s107 : Node := (n0 [61,Pu,Pw,Pe,Pz,Pr] 91 393144)
def p107 : Plan := .jump 2373246 8 [Pq,Pb,Po,Pd,Ph] [((n0 [Pu,Pw,Pe,Pz,Pr,Pq,Pb] 123 Pn),.tail 8),((n0 KA 118 Pn),.exit),((n0 KM 105 Pn),.exit),((n0 Kz 112 Pn),.exit),((n0 Kq 124 Pn),.exit),((n0 KF 111 Pn),.exit),((n0 Kp 124 Pn),.exit),((n0 [61,Pu,Pw,Pe,Pz,Pr,Pd] 111 Pn),.tail 5)]
def s108 : Node := (n0 [61,Pu,Pg,Pw,Pe,Pb,Po,PR] 126 786432)
def p108 : Plan := .jump 24467804670 1 [Pd,Ph,Pn,Pi,Pt,Pk,PA,PJ,Pag,Pc,Pab,PP,Pa,Pl,Pp,Pj,Pal,PE,Pm,210878341,PaO,Pat,PW,PC,Pau,Pci,Pch,PaN,Ps,PD,PU,PaI,PbA,PB,Pv,PbB,PH,PbC,Pak,Px,Pf,Pah,Pad,3070226623,PbX,PL,PZ,Pbl,8187218821,8187218911,Pbt,13496195953,Pco,Pbv,23341812121] []
def s109 : Node := (n1 [61,Pu,Pg,Pw,Pe,Pb,Po] 108 783422)
def p109 : Plan := .next 3 [(PR,.exit),(Pd,.next 3 [(Ph,.next 5 [(Pn,.tail 5),(Pi,.tail 2)]),(Pn,.tail 3)]),(Ph,.tail 3)]
def s110 : Node := (n0 Km 136 37060640767)
def p110 : Plan := .tail 4
def s111 : Node := (n0 [61,Pg,Pw,Pe,Pz,Pb,PaW] 117 648192)
def p111 : Plan := .jump 37060640766 1 [Po,Pd,Pn,PaE,Pi,Pt,Pk,PA,PJ,Pag,Pc,PbR,Pab,PP,Pa,Pl,Pj,PE,191154967,Pm,PaO,Pat,PW,Pau,Pci,Pch,PaN,Ps,PD,PU,PaH,PaI,PbA,PB,Pv,PbC,Pak,Px,Pf,Pah,Pad,PbX,PL,PZ,6116958943,8187218821,8187218911,Pbt,10122146263,Pco,Pbv,24467804671,31214004511,32748867967,32749121311] [((n0 Km 136 37060640767),.exit)]
def s112 : Node := (n1 [61,Pu,Pg,Pw,Pe,Pz,Pb] 107 Pbd)
def p112 : Plan := .next 2 [(PaW,.exit),(Po,.exit),(PR,.jump 7995390 1 [Pd,Ph,Pn,Pi,Pt] []),(Pd,.tail 2)]
def s113 : Node := (n1 [61,Pu,Pg,Pw,Pe,Pz] 88 391712)
def p113 : Plan := .next 3 [(Pr,.exit),(Pq,.exit),(Pb,.exit),(PaW,.tail 2),(Po,.tail 3)]
def s114 : Node := (n0 Ka 200 Pcj)
def p114 : Plan := .tail 3
def s115 : Node := (n0 Kb 186 Pcj)
def p115 : Plan := .tail 3
def s116 : Node := (n0 Ku 117 Pn)
def p116 : Plan := .jump 130996485246 1 [PA,PbP,PJ,Pag,Pc,Pab,PP,Pa,Pp,Pj,PE,210878341,PaO,Pat,PW,PC,Pau,Pci,PaN,Ps,PU,PaI,PbA,1203330943,PbC,Pak,Pf,2406662143,Pah,Pad,PbX,PL,PZ,8187218821,8187218911,Pbt,9626647543,Pco,Pbv,Pcl,26992427647,31214004511,32749121311,37060640767,Pba,Pap,PV,74121281413] [((n0 Ka 200 Pcj),.exit),((n0 Kb 186 Pcj),.exit)]
def s117 : Node := (n0 KI 104 Pn)
def p117 : Plan := .jump 31214004510 1 [Pn,Pi,Pt,PA,PbP,PJ,Pag,Pc,Pab,PP,Pa,Pl,Pj,Pal,PE,PaO,Pat,PW,Pau,Pci,PaN,Ps,PD,PU,PaI,PbA,PB,1203330943,PbB,PH,PbC,Pak,Pf,2406662143,Pah,Pad,PbX,PL,PZ,Pbl,7562536243,8187218821,8187218911,Pbt,9626647543,13496195953,Pco,Pbv,Pcl,26987500927,PaY] []
def s118 : Node := (n0 KP 100 Pn)
def p118 : Plan := .jump 2430205926 1 [Pi,PA,PJ,Pag,Pab,PP,Pa,Pl,Pp,Pj,PE,210878341,PaO,Pat,PW,PC,Pau,Pci,PaN,Ps,PU,PbA,PB,PbC,Pak,Pf] []
def s119 : Node := (n0 [61,Pu,Pg,Pw,Pe,Pas] 85 146892)
def p119 : Plan := .jump 2373246 1 KQ [((n0 [Pg,Pw,Pe,Pas,Pq,Ph] 111 Pn),.jump Pbm 1 [Pa,Pp,Py,Pj,PF,PE,PW,PC,Ps,PU,PT,Pf,2406662143,Pah,Pad,PL,PZ,PY,Pcl,Pba,Pap,PV,Pbr,Pbp] []),((n0 [Pu,Pg,Pw,Pe,Pas,Pq] 98 Pn),.jump 303775740 1 [Pn,Pi,Pt,PbP,PJ,Pa,Pl,Py,Pj,PF,PE] []),((n0 Ku 117 Pn),.exit),((n0 KI 104 Pn),.exit),((n0 KP 100 Pn),.exit),((n0 [61,Pu,Pg,Pw,Pe,587563] 87 Pn),.jump 511611390 1 [Pn,Pi,Pt,PA,PJ,Pag,Pab,PP,Pa,Pl,Pj,Pal,PE,PaO,Pat,PW] [])]
def s120 : Node := (n0 Ki 158 PV)
def p120 : Plan := .tail 5
def s121 : Node := (n0 Kd 172 PV)
def p121 : Plan := .tail 3
def s122 : Node := (n0 Kv 119 Ph)
def p122 : Plan := .jump 68718952446 1 [Ph,Pn,Pi,Pt,PbO,Pk,PJ,Pc,PbK,Pa,Pl,Pp,Pj,PE,191888863,Pck,Pm,PW,316316851,PC,Ps,PD,PU,PB,Pv,PH,Pf,Pah,Pad,3070221823,PL,PZ,6140444383,Pbl,10122139231,23341812121,24561774463,27795406411,PaY,Pba,Pbw,Pap] [((n0 Kd 172 PV),.exit),((n0 Ki 158 PV),.exit)]
def s123 : Node := (n0 Kr 120 Ph)
def p123 : Plan := .jump 128193362700 3 [PbK,Pa,Pj,PE,Pck,PW,316316851,Ps,PU,PH,Px,Pf,Pah,Pad,PL,PZ,6140444383,10122139231,27795406411,PaY,Pba,PV,80977114111,113278896487] [((n0 [Pe,Po,PbK,Pa,PE,PH,Px,Pf] 215 128193362701),.tail 3)]
def s124 : Node := (n0 [Pu,Pan,Pg,Pw,Pe,PaV] 94 374784)
def p124 : Plan := .jump 1728510 5 KR [((n0 Kr 120 Ph),.exit),((n0 Kv 119 Ph),.exit),((n0 [Pu,Pg,Pw,Pe,PaV,Pz,Pd] 119 Ph),.jump 536866806 1 [Ph,Pn,Pi,Pt,PbO,PJ,PbK,Pa,Pl,Pp,Pj,PE,191888863,Pck,PW,316316851,PC] []),((n0 [Pu,Pg,Pw,Pe,PaV,Pz,Pb] 118 Ph),.jump 9492990 1 [Ph,Pn,Pi,Pt,PbO] []),((n0 [Pu,Pg,Pw,Pe,PaV,Po] 100 Ph),.tail 5)]
def s125 : Node := (n1 [Pu,Pan,Pg,Pw,Pe,Pq] 96 499712)
def p125 : Plan := .next 1 [(Pb,.next 6 [(PaW,.tail 6),(PR,.jump 4746492 1 [Pd,PQ,Ph,Pn,Pi] []),(Pd,.tail 3),(PQ,.tail 2)])]
def s126 : Node := (n1 [61,Pu,Pan,Pg,Pw,Pe] 83 131072)
def p126 : Plan := .next 5 [(Pas,.exit),(PaV,.exit),(Pz,.exit),(Pr,.jump 7995390 1 [Pq,Pb,Pd,PQ,Ph,Pn,Pi,Pt] []),(Pq,.exit),(Pb,.tail 5)]
def s127 : Node := (n1 [Pu,Pg,Pw,Paa,Pq,Pb] 101 Pbd)
def p127 : Plan := .next 3 [(PaW,.jump 38883294846 1 [Pd,Pn,PaE,Pt,PJ,Pc,PbR,Pa,Paj,Py,PF,PE,PW,PD,PU,PT,Px,Pf,Pah,Pad,PZ,PY] []),(PR,.jump Pbx 1 [Pd,Ph,Pn,Pt,PJ,Pc,Pa,Paj,Pp,Py,PF,PE,PW,PC,PD,PU,PH,PT,Px,Pf,Pah,Pad,PZ,Pbe] []),(Pd,.jump 33548286 1 [1175123,Ph,Pn,4700491,Pt,Pao,7050737,7119743,PJ,28478971] []),(1175123,.jump PaB 1 [Ph,Pn,4700491,Pt,PJ] []),(Ph,.tail 3)]
def s128 : Node := (n1 [Pu,Pg,Pw,Paa,Pq] 82 499712)
def p128 : Plan := .next 2 [(Pb,.exit),(PR,.tail 2)]
def s129 : Node := (n1 [61,Pu,Pg,Pw,Paa] 69 97928)
def p129 : Plan := .next 1 [(PaV,.jump 151887870 1 [Pb,Pd,Ph,Pn,Pt,PbO,PJ,Pc,PbK,Pa,Paj,Pp] [((n0 [Pd,Pt,PbK,Pa,Paj,Pp] 152 PE),.jump PbN 1 [Pck,PC,PD,Px,Pf,6140444383] [])]),(Pr,.jump 127926012 1 [Pq,Pb,Pd,Ph,Pn,Pt,PA,PJ,Pag,Pc,PP,Paj,Pp,60964741,Py,Pal] []),(Pq,.exit),(Pb,.jump 7778290 1 [PaW,PR,Pd,1175123,Ph,Pn,PaE,PaL,4700491,Pt,Pao,7050737,7119743] [])]
def s130 : Node := (n1 [Pg,Pw,PaX,Pb,Po] 94 783422)
def p130 : Plan := .next 1 [(PR,.jump Pcc 1 [Pk,PJ,Pc,Pa,PE] []),(Pd,.next 1 [(Pn,.jump Pcc 1 [Pt,Pk,Pao,Pa,Pax,Pbg,39539327,Pcb] [((n1 [PaX,Po,Pd,Pt,Pa] 114 Pm),.jump 25769730042 1 [316314623,PD,1897887737,Px,Pf,6441271103,6442432511,11387326421] [])]),(2471207,.jump Pcc 1 [Pk,PJ,9884827,19769653,Pa,PE] []),(Pk,.jump 56957940 1 [Pao,7119743,PJ,28478971,Pa,Pax,39539327] [])]),(Pn,.jump 29654482 1 [2471207,PaL,Pt,Pk,9884827,Pc,19769653] [])]
def s131 : Node := (n1 [Pg,Pw,PaX,Pz,Pb] 93 Pbd)
def p131 : Plan := .next 3 [(617801,.tail 3),(Po,.exit),(PR,.jump 607551102 1 [Pd,Pn,Pt,PJ,Pc,Pa,PE,PW] []),(Pd,.tail 3),(Pn,.tail 2)]
def s132 : Node := (n1 [Pg,Pw,PaX,Pz] 74 391712)
def p132 : Plan := .next 2 [(Pr,.jump 6267366 1 [Pb,Po,Pd,Pn,Pt] []),(Pb,.exit),(617801,.tail 2),(Po,.tail 2)]
def s133 : Node := (n1 [Pan,Pg,Pw,PaX] 69 102968)
def p133 : Plan := .next 4 [(Pas,.jump 151887870 1 [Pn,Pt,PbP,PJ,Pa] []),(Pz,.exit),(Pr,.jump 9492990 1 [Pb,Pd,PQ,Pn,Pt] []),(Pb,.tail 4)]
def s134 : Node := (n0 Kx 129 PaH)
def p134 : Plan := .tail 5
def s135 : Node := (n0 [61,Pan,Pg,Pw,81023] 73 81024)
def p135 : Plan := .jump 802224126 3 [Pz,Pq,Pb,Po,Pd,PQ,Pn,Pt,Pk,PA,PJ,Pag,Pc,Pab,PP,Pa,60964741,Py,PbH,Pbk,PF,PE,Pca,191154967,Pm,Pat,PW,Pau,Pch,PaN,PD,PU] [((n0 [Pz,PJ,Pa,PbH,PF] 129 PaH),.tail 3),((n0 Kx 129 PaH),.exit)]
def s136 : Node := (n1 [61,Pu,Pan,Pg,Pw] 66 18542)
def p136 : Plan := .next 5 [(81023,.exit),(Paa,.exit),(PaX,.exit),(Pe,.exit),(Pas,.jump 2373246 1 KQ []),(PaV,.tail 3),(Pz,.tail 5),(Pr,.tail 3),(Pq,.tail 3)]
def s137 : Node := (n0 [61,73,PG,Pc,Pa,Pj,PX,PH] 170 1769996288)
def p137 : Plan := .tail 5
def s138 : Node := (n0 [61,73,Pu,PG,Pc,Pa,PX,Ps] 150 Pce)
def p138 : Plan := .tail 4
def s139 : Node := (n0 [61,73,Pu,PG,Pc,Pa,Pj,PX] 147 200548352)
def p139 : Plan := .next 5 [(Ps,.exit),(PaP,.tail 3),(PbB,.tail 3),(PH,.exit),(Pak,.tail 5),(Pf,.tail 3)]
def s140 : Node := (n0 [61,73,Pu,PS,PG,Pc,Pa,Ps] 137 Pce)
def p140 : Plan := .next 5 [(PaP,.tail 5),(Pam,.tail 5),(872111143,.tail 3),(PbB,.tail 2),(PH,.tail 4),(Pak,.tail 2)]
def s141 : Node := (n0 [73,Pu,PS,Pc,Pa,Pj,PaJ] 140 190386368)
def p141 : Plan := .tail 6
def s142 : Node := (n0 [61,73,Pu,PS,PG,Pc,Pa,Pj] 134 Pbb)
def p142 : Plan := .next 5 [(PaJ,.exit),(PbM,.tail 5),(PX,.exit),(Ps,.exit),(PaP,.tail 4),(Pam,.tail 4)]
def s143 : Node := (n0 [73,Pu,PG,Pe,Pc,Pa,PaD,Pf] 161 2147483648)
def p143 : Plan := .tail 7
def s144 : Node := (n0 [73,Pu,PG,Pe,Pc,Pa,PaD] 130 47786912)
def p144 : Plan := .next 6 [(PH,.tail 6),(Pf,.exit),(Pbo,.tail 3)]
def s145 : Node := (n0 [61,73,Pu,PS,PG,Pe,Pc,Pa] 125 PaU)
def p145 : Plan := .next 3 [(PaD,.exit),(Pj,.exit),(Pal,.tail 2),(120266623,.tail 2),(PaJ,.tail 2),(PX,.tail 3)]
def s146 : Node := (n0 [61,Pu,Pg,PG,Pc,PI,Pj,PX] 155 200548352)
def p146 : Plan := .next 4 [(Pau,.tail 4),(Ps,.tail 4),(PaP,.tail 3),(PH,.tail 3)]
def s147 : Node := (n0 [Pu,Pg,PS,Pc,PI,Pj,PaJ] 148 190386368)
def p147 : Plan := .tail 5
def s148 : Node := (n0 [61,Pu,Pg,PS,PG,Pc,PI,Pj] 142 Pbb)
def p148 : Plan := .next 4 [(Pal,.tail 3),(PaJ,.exit),(PbM,.tail 4),(PX,.exit),(Pau,.tail 4),(Ps,.tail 3),(PaP,.tail 2)]
def s149 : Node := (n0 [61,Pg,PS,Pe,Pc,PI,PbD] 140 1317099104)
def p149 : Plan := .tail 4
def s150 : Node := (n0 [61,Pg,PS,Pe,Pc,PI,Pac] 135 41159348)
def p150 : Plan := .next 4 [(PbD,.exit),(Pak,.tail 4),(Pf,.tail 3),(3058362367,.tail 2)]
def s151 : Node := (n0 [61,Pu,Pg,PS,PG,Pe,Pc,PI] 133 38273024)
def p151 : Plan := .next 3 [(Pac,.exit),(PaD,.tail 3),(Pj,.exit),(Pal,.tail 2),(PaJ,.tail 2),(PX,.tail 2)]
def s152 : Node := (n0 [61,PS,Pc,Pac,PO,Ps] 135 Pce)
def p152 : Plan := .next 5 [(Pam,.tail 5),(PaT,.tail 4),(PbD,.tail 3),(Pak,.tail 2)]
def s153 : Node := (n0 [61,PS,Pc,Pac,Pj,PO] 132 153064064)
def p153 : Plan := .next 5 [(PbM,.tail 3),(PX,.tail 4),(Ps,.exit),(Pam,.tail 5),(PaT,.tail 3)]
def s154 : Node := (n0 [61,73,Pg,PS,Pc,Pac,Pj] 125 Pbb)
def p154 : Plan := .next 5 [(PO,.exit),(PbM,.tail 3),(PX,.tail 5),(Pau,.tail 3),(Ps,.tail 2)]
def s155 : Node := (n0 [61,73,Pg,PS,Pe,Pc,Pac] 116 41159348)
def p155 : Plan := .next 3 [(PaD,.tail 2),(Pj,.exit),(PO,.tail 3),(PX,.tail 2)]
def s156 : Node := (n0 [73,Pu,Pg,PG,Pc,PP,Pj,PX] 155 200548352)
def p156 : Plan := .tail 4
def s157 : Node := (n0 [73,Pu,Pg,PS,PG,Pc,PP,Pj] 142 Pbb)
def p157 : Plan := .next 5 [(PX,.exit),(Ps,.tail 5),(Pam,.tail 3),(PH,.tail 2)]
def s158 : Node := (n0 [73,Pu,Pg,PS,PG,Pe,Pc,PP] 133 31981568)
def p158 : Plan := .next 2 [(Pj,.exit),(PO,.tail 2)]
def s159 : Node := (n0 [73,Pu,PS,PG,Pc,Pab,Ps] 131 Pce)
def p159 : Plan := .tail 6
def s160 : Node := (n0 [73,Pu,PS,PG,Pc,Pab,Pj] 128 Pbb)
def p160 : Plan := .next 4 [(PX,.tail 4),(Ps,.exit),(Pam,.tail 3)]
def s161 : Node := (n0 [73,Pu,PS,PG,Pe,Pc,Pab] 119 31975712)
def p161 : Plan := .next 1 [(Pj,.exit)]
def s162 : Node := (n0 [61,Pg,PS,PG,Pc,PaC,Pj] 134 Pbb)
def p162 : Plan := .next 4 [(Pau,.tail 3),(Ps,.tail 4),(PaP,.tail 3),(Pam,.tail 3)]
def s163 : Node := (n0 [61,Pg,PS,PG,Pe,Pc,PaC] 125 31545344)
def p163 : Plan := .next 3 [(Pj,.exit),(PaJ,.tail 2),(PX,.tail 3)]
def s164 : Node := (n0 [61,73,Pu,Pg,PS,PG,Pe,Pc] 114 PbW)
def p164 : Plan := .next 4 [(PaC,.exit),(Pab,.exit),(PP,.exit),(Pa,.exit),(PI,.exit),(Pac,.exit),(PaD,.tail 4),(Pj,.tail 4),(Pal,.tail 2),(PO,.tail 2)]
def s165 : Node := (n0 [73,Pu,PG,Pe,PM,Pa,PaI,Pf] 165 2147483648)
def p165 : Plan := .next 5 [(Pbo,.tail 3),(Pbt,.tail 5),(Pcp,.tail 3)]
def s166 : Node := (n0 [73,Pu,PG,Pe,PM,Pa,PaI] 134 1023408224)
def p166 : Plan := .next 5 [(PH,.tail 4),(Pf,.exit),(3645430783,.tail 2),(Pbo,.tail 5),(7320014263,.tail 3),(Pbt,.tail 2)]
def s167 : Node := (n0 [61,73,PG,Pe,Pb,PM,Pa,PH,Pf] 183 2147483648)
def p167 : Plan := .tail 4
def s168 : Node := (n0 [61,73,PG,Pe,Pb,PM,Pa,PH] 152 1769996288)
def p168 : Plan := .next 3 [(Pak,.tail 3),(Pf,.exit),(3645430783,.tail 2),(Pbo,.tail 2),(PbT,.tail 2)]
def s169 : Node := (n0 [61,73,Pu,PG,Pe,Pb,PM,Pa,Pf] 160 2147483648)
def p169 : Plan := .tail 5
def s170 : Node := (n0 [73,Pu,PG,Pe,Pb,PM,Pa,Pak] 154 2046820352)
def p170 : Plan := .tail 5
def s171 : Node := (n0 [61,Pu,PG,Pe,PM,Pa,1224734431] 134 1224734432)
def p171 : Plan := .tail 5
def s172 : Node := (n0 [73,Pu,Pe,Pb,PM,Pa,PaP] 137 761545472)
def p172 : Plan := .tail 6
def s173 : Node := (n0 [61,73,Pu,PG,Pe,Pb,PM,Pa] 129 PaU)
def p173 : Plan := .next 4 [(PaP,.exit),(PaI,.exit),(1224734431,.exit),(PbB,.tail 4),(PH,.exit),(Pak,.exit),(Pf,.exit),(3645430783,.tail 2),(Pbo,.tail 2),(PbT,.tail 2)]
def s174 : Node := (n0 [Pu,Pg,PG,Pe,PM,PP,PbT] 144 4898937728)
def p174 : Plan := .tail 5
def s175 : Node := (n0 [73,Pu,Pg,PG,Pe,Pb,PM,PP] 137 31981568)
def p175 : Plan := .next 4 [(PbT,.exit),(7320014263,.tail 3),(Pcp,.tail 4)]
def s176 : Node := (n0 [61,Pu,PG,Pb,PM,Pj,PO] 134 153064064)
def p176 : Plan := .next 5 [(PaJ,.tail 5),(Ps,.tail 3)]
def s177 : Node := (n0 [61,73,Pu,Pg,PG,Pb,PM,Pj] 127 Pbb)
def p177 : Plan := .next 5 [(Pal,.tail 5),(120266623,.tail 2),(PO,.exit),(PaJ,.tail 3),(Ps,.tail 2)]
def s178 : Node := (n0 [73,Pg,Pb,PM,Pac,PaO] 125 255850592)
def p178 : Plan := .tail 5
def s179 : Node := (n0 [61,73,Pg,Pe,Pb,PM,Pac] 120 41159348)
def p179 : Plan := .next 5 [(PO,.tail 5),(PaO,.exit),(Pau,.tail 3),(PaI,.tail 2),(1224734431,.tail 2)]
def s180 : Node := (n0 [61,Pu,Pg,PG,Pe,Pb,PM,PI] 137 38273024)
def p180 : Plan := .next 5 [(PaJ,.tail 4),(PaO,.tail 5),(Pau,.tail 3),(PaP,.tail 3),(PaI,.tail 3),(PH,.tail 3)]
def s181 : Node := (n0 [73,Pu,PG,Pe,Pb,PM,Pab] 123 31975712)
def p181 : Plan := .tail 6
def s182 : Node := (n0 [61,73,Pu,Pg,PG,Pe,Pb,PM] 118 12534272)
def p182 : Plan := .next 2 [(Pab,.exit),(PP,.exit),(Pa,.exit),(PI,.exit),(Pac,.exit),(Pj,.exit),(Pal,.tail 2),(PO,.tail 2)]
def s183 : Node := (n0 [61,Pu,PG,Pe,Pb,Pbh,Pa] 123 PaU)
def p183 : Plan := .tail 5
def s184 : Node := (n0 [61,Pg,Pe,Pb,Pbh,Pac] 114 41159348)
def p184 : Plan := .tail 6
def s185 : Node := (n0 [Pu,Pg,PG,Pe,Pb,Pbh,PP] 131 31981568)
def p185 : Plan := .tail 6
def s186 : Node := (n0 [61,Pu,Pg,PG,Pe,Pb,Pbh] 112 14296904)
def p186 : Plan := .next 6 [(Pab,.tail 6),(PP,.exit),(Pa,.exit),(Pac,.exit),(Pj,.tail 4),(Pal,.tail 2),(114375223,.tail 2)]
def s187 : Node := (n0 [73,Pu,PS,PG,Pe,Pb,PP,Pa] 139 PaU)
def p187 : Plan := .next 7 [(PI,.tail 6),(Pac,.tail 7),(Pj,.tail 2)]
def s188 : Node := (n0 [73,Pu,Pg,PS,PG,Pe,Pb,PP] 128 31981568)
def p188 : Plan := .next 5 [(Pa,.exit),(PI,.tail 5),(Pac,.tail 3),(Pj,.tail 2)]
def s189 : Node := (n0 [61,73,Pu,PS,PG,Pe,Pb,Pa] 120 PaU)
def p189 : Plan := .next 3 [(PI,.next 5 [(Pac,.tail 5),(PaD,.tail 2),(Pj,.tail 3)]),(Pac,.tail 3),(PaD,.tail 2),(Pj,.tail 2)]
def s190 : Node := (n0 [61,Pg,PS,PG,Pe,Pb,PaC] 120 31545344)
def p190 : Plan := .next 6 [(Pab,.tail 2),(PP,.tail 6),(Pa,.tail 3),(PaD,.tail 2)]
def s191 : Node := (n0 KB 109 Pd)
def p191 : Plan := .next 6 [(PM,.exit),(Pbh,.exit),(Pc,.exit),(PaC,.exit),(Pab,.tail 6),(PP,.exit),(Pa,.exit),(PI,.tail 4),(Pac,.tail 4),(PaD,.tail 2),(Pj,.tail 2)]
def s192 : Node := (n0 KK 103 Pd)
def p192 : Plan := .jump 1099503239166 1 [Py,Pj,PF,PO,PX,Ps,Pam,PaT,PH,PT,Pf,3645430783,3660007423,PL,6417498301,Pcp,12781635631,Pbe,PY,19101838831,19592200063,21073586173,PaY,48266347903,Pcn,PV,74708793343,113278896487,Pbr,152814710647,205359945631,258417486463,274825478461,313475201023,313532612461,338525617753,466615140223,468480950143,627065224921,674354757631,906231185407,906238099033] []
def s193 : Node := (n0 KL 103 Pd)
def p193 : Plan := .jump 10536793086 1 [Pd,Ph,PaZ,PA,PM,Pag,Pc,Pab,PP,Pa,Pac,PaD,Pp,72957463,Pal,PaJ,PbM,PX,210878341,252361063,Pat,PC,Pau,Pch,PaN,PaP,Pam,PaI,PbA,1167319423,PbD,PbB,PH,PbC,Pak,Px,Pf,3058362367,PbX,6092363743,6116724247,Pbt] []
def s194 : Node := (n0 [61,73,Pu,Pg,PS,PG] 73 48768)
def p194 : Plan := .jump 1048572 1 [Pe,PK,Pq,Pb,569983] [((n0 KK 103 Pd),.exit),((n0 KB 109 Pd),.exit),((n0 [Pu,Pg,PS,PG,Pe,569983] 97 Pd),.jump 67108350 1 [Pi,PM,Pa,Pl,Pac] [((n0 [Pg,PS,569983,Pi,Pac] 104 Pj),.jump 137437872126 1 [Pam,PbD,Pf] [])]),((n0 [61,73,Pu,Pg,PS,PG,Pe] 90 Pd),.jump 14296902 1 [Ph,PaZ,Pi,PA,PM] []),((n0 [Pu,Pg,PS,PG,PK,Pq] 97 Pd),.jump 12781635630 1 [Ph,PaZ,PM,Pa,Pac,Pp,Py,PF,PX,252361063,PC,Pam,PbD,PH,PT,Pf,Pcp] []),((n0 KL 103 Pd),.exit)]
def s195 : Node := (n1 [61,73,Pg,PS,Paf,Pe,Pd] 104 1048574)
def p195 : Plan := .next 3 [(1709951,.jump 10496081862 1 [Pi,6839803,PM,Pa,Pl,Pj,109436863,Pae,PX,Ps,Pam,PB,Px,Pf,PL,6417498301] []),(Pi,.jump 95944690 1 [4700351,Pao,PA,PM,Pbh,Pag,18801403,PbY,23473733,Pab,PP,Pa,Pl,35840183,PI,41159423,PaD,47963567,82318843] []),(4700351,.tail 2),(Pao,.tail 3)]
def s196 : Node := (n1 [61,73,Pg,PS,Paf,Pe,Pb] 103 Pbd)
def p196 : Plan := .next 2 [(569983,.jump 2626481650 1 [PM,Pc,PbY,Pa,41159423,Pj,82318843,Pay,Pae,150411263,164637691,PX,218873471,300822503,329275391,402650111,Ps,Pam,805300211,PaM,Pf,2406580207] []),(PR,.jump 459275700 1 [Pi,PA,PM,Pbh,Pag,Pc,Pab,PP,Pa,Pl,PI,PaD,Pj,Pae,114375223,125193247,PO,PbM,PX,229637851,PaO,Pat] []),(Pd,.exit),(1709951,.tail 2)]
def s197 : Node := (n1 [61,73,Pg,PS,Paf,Pe] 84 131072)
def p197 : Plan := .next 3 [(PaV,.tail 3),(Pr,.tail 2),(Pq,.jump 18801402 1 [PR,Pi,4700351,9437171,PM,Pbh] []),(Pb,.exit),(569983,.jump 9437170 1 [PR,Pi,4700351] [])]
def s198 : Node := (n1 [61,73,Pg,PS,Paf] 67 53594)
def p198 : Plan := .next 3 [(106871,.jump 109758462 1 [Pb,Pd,PM,Pc,Pa] []),(Pe,.exit),(PK,.next 5 [(PaV,.jump 2147477502 1 [Pb,Pd,PbO,PM,Pc,PbK,Pa,Pae,191888863,Pck,PX,Pam] []),(Pr,.jump 47786910 1 [Pq,Pb,Pd,PA,PM,Pag,Pc,PP] []),(Pq,.tail 3),(Pb,.tail 5)]),(PaV,.tail 2),(Pr,.jump 12534270 1 [Pq,Pb,569983,Pd,PA] []),(Pq,.tail 3),(Pb,.tail 3)]
def s199 : Node := (n1 [61,Pu,Pg,PS,74167,Pe] 86 131072)
def p199 : Plan := .next 4 [(PaV,.tail 4),(Pr,.jump 7995390 1 [Pq,Pb,Pd,Ph,Pi] []),(445001,.jump 4194270 1 [Pq,Pb,Pd,Ph,1780003] []),(Pq,.next 4 [(Pb,.tail 4)]),(Pb,.tail 3)]
def s200 : Node := (n1 [61,Pu,Pg,PS,74167] 69 74168)
def p200 : Plan := .next 5 [(81023,.jump 15990780 1 [Pq,Pb,Pd,PA,PM] []),(PaX,.tail 5),(Pe,.exit),(Pr,.tail 3),(445001,.tail 3),(Pq,.tail 3)]
def s201 : Node := (n1 [61,73,127,Pu,Pg,PS,Pe] 83 131072)
def p201 : Plan := .next 3 [(PK,.next 4 [(160781,.tail 4),(PaK,.tail 4),(PaV,.tail 2),(Pr,.tail 3),(Pq,.tail 3),(Pb,.tail 2)]),(160781,.tail 3),(PaK,.tail 3),(Pr,.tail 2),(Pq,.tail 2),(Pb,.tail 2)]
def s202 : Node := (n1 [73,127,Pg,PS,PaX] 69 102968)
def p202 : Plan := .next 3 [(Pe,.next 2 [(PK,.next 3 [(PaK,.tail 2),(Pr,.jump 33292032 1 [Pb,Pd,Pi,PM,Pc] []),(Pb,.tail 3)]),(PaK,.tail 2),(Pr,.tail 2),(Pb,.tail 2)]),(PK,.tail 3)]
def s203 : Node := (n1 [61,73,127,Pu,Pg,PS] 66 24482)
def p203 : Plan := .next 3 [(PG,.exit),(Paf,.exit),(74167,.exit),(81023,.jump 31975710 1 [Pe,PK,Pq,Pb,569983,Pd,Pi,PA,PM,Pbh,Pag,Pc] [((n0 [127,Pg,81023,PK,Pd,Pi,PM,Pag] 153 Pab),.jump 658554942 1 [Pa,Pl,Pai,PbH,151895047,Pca] []),((n0 [127,Pg,81023,PK,Pd,Pi,PA,PM] 152 Pab),.jump 151895046 1 [Pa,Pl,Pai,PbH] [])]),(PaX,.exit),(106871,.tail 3),(Pe,.exit),(PK,.tail 3)]
def s204 : Node := (n1 [PN,Pe,PK,Pk,Pc,Pa,Pae] 158 109758464)
def p204 : Plan := .next 4 [(114818303,.jump 1047930470526 1 [1837092847,Pf,8186956801,29393485567,PV] []),(Pm,.tail 4)]
def s205 : Node := (n1 [PN,Paf,Pe,PK,Pk,Pc,Pa] 147 PaU)
def p205 : Plan := .next 4 [(Pj,.tail 4),(Pay,.jump 28098166782 1 [Pm,Pv,Pf,8186956801,25769752831] []),(Pae,.exit),(114818303,.jump 28098166782 1 [Pm,Pv,1837092847,Pf,8186956801] []),(Pm,.tail 2)]
def s206 : Node := (n1 [Pg,PN,Paf,PK,Pk,Pc,Pj] 145 Pbb)
def p206 : Plan := .next 4 [(Pay,.jump 25769752830 1 [Pae,Pm,Ps,Pv,Pf] []),(Pae,.tail 4),(114818303,.tail 2),(Pm,.tail 2)]
def s207 : Node := (n1 [Pg,PN,Paf,Pe,PK,Pk,Pc] 136 PbW)
def p207 : Plan := .next 3 [(PbY,.jump 2570899816962 1 [37353025543,PV,1099503239167,1254122061823,2095860941311] []),(Pa,.exit),(Pax,.jump 8186956800 1 [Pj,Pae,Ps,Pf,PL] []),(41159423,.jump 2147483646 1 [Pj,164637691,Pm,Ps,Pv] []),(Pj,.exit),(Pay,.tail 3),(Pae,.tail 3)]
def s208 : Node := (n1 [Pg,PN,Paf,Pe,PK,Pb,Pk] 131 Pbi)
def p208 : Plan := .next 4 [(11992703,.jump 98244222846 1 [Pj,Pae,Pm,Ps,767532991,1535065981,Pv,Pf,PL,28098166783,64098514231,PV] []),(Pc,.exit),(PbY,.jump 8186956800 1 [Pa,Pj,82318843,Pm,Ps,Pv,Pf,PL] []),(Pa,.tail 4),(Pax,.tail 2),(41159423,.tail 2)]
def s209 : Node := (n1 [Pg,PN,Paf,Pe,PK,Pb,Po] 128 783422)
def p209 : Plan := .next 4 [(Pi,.tail 4),(Pk,.exit),(11992703,.jump 767532990 1 [Pc,Pa,Pj,Pae,Ps] []),(Pc,.tail 3),(Pa,.tail 2)]
def s210 : Node := (n1 [Pg,PN,Paf,Pe,PK,Pz,Pb] 127 Pbd)
def p210 : Plan := .next 5 [(749543,.jump 536866806 1 [Pc,Pa,47970751,Pj,Pae] []),(Po,.exit),(PR,.jump 1073733342 1 [Pi,Pc,Pa,Pl,Pj,Pae,Ps,PaH] []),(Pd,.tail 5),(PaL,.tail 2)]
def s211 : Node := (n1 [Pg,PN,Paf,Pe,PK,Pz] 108 391712)
def p211 : Plan := .next 4 [(Pr,.tail 2),(Pb,.exit),(749543,.jump 47970750 1 [Po,Pi,Pk,Pa,Pl] []),(Po,.tail 4)]
def s212 : Node := (n1 [Pan,Pg,PN,Paf,Pe,PK] 103 149504)
def p212 : Plan := .next 1 [(Pbn,.jump 33548286 1 [Pz,Pb,Po,Pd,PQ,Pi,Pk,Pc] []),(Pz,.exit),(Pr,.jump PbS 1 [Pb,Pd,PQ,Pi,Pc] []),(Pb,.next 2 [(749543,.jump PbS 1 KC []),(PR,.jump PbS 1 KC []),(Pd,.tail 2)])]
def s213 : Node := (n1 [73,Pan,Pg,PN,Paf,Pe] 92 131072)
def p213 : Plan := .next 5 [(Pas,.jump PaB 1 KN []),(PK,.exit),(Pbn,.tail 5),(Pz,.tail 5),(Pr,.tail 2),(Pb,.tail 2)]
def s214 : Node := (n1 [73,Pg,PN,Paf,Paa,Pi,Pc] 124 PbW)
def p214 : Plan := .next 5 [(PbZ,.tail 5),(PbY,.jump 82318842 1 [Pa,Pl,PI,Paj,PbL] []),(23473733,.tail 2),(Pa,.tail 4),(Pl,.tail 3)]
def s215 : Node := (n1 [73,Pg,PN,Paf,Paa,Pb,Pi] 119 PbF)
def p215 : Plan := .next 3 [(11992703,.jump 57189366 1 [Pc,Pa,Pl,PI,Paj] []),(13679177,.jump 1073733342 1 [Pc,Pa,Pl,Paj,Pae] []),(Pc,.exit),(PbZ,.tail 3),(PbY,.tail 3),(Pa,.tail 3)]
def s216 : Node := (n1 [73,Pg,PN,Paf,Paa,Pe,Pb] 114 Pbd)
def p216 : Plan := .next 2 [(PaL,.jump 1830059742 5 [Pi,PbZ,Pa,Pl,PI,Paj,PbL,Pj,Pae,125193247,145911223,PO,201326143,Ps,918550531,PB,PaT] [((n0 [Pg,PN,Paf,PaL,Pi,PbL] 123 1830059743),.tail 5)]),(Pi,.exit),(Pc,.tail 2)]
def s217 : Node := (n1 [73,Pg,PN,Paf,Paa,Pe] 95 131072)
def p217 : Plan := .next 2 [(Pb,.exit),(749543,.tail 2),(PR,.tail 2),(1175123,.tail 2)]
def s218 : Node := (n1 [73,Pg,PN,Paf,Paa] 78 97928)
def p218 : Plan := .next 2 [(Pe,.exit),(PK,.next 1 [(Pb,.next 3 [(749543,.jump 2147483646 1 [Pc,Pa,47970751,Paj,Pae] []),(PR,.tail 3),(Pd,.tail 2),(1175123,.tail 2)])]),(Pbn,.tail 2),(Pr,.tail 2),(Pb,.tail 2)]
def s219 : Node := (n1 [73,Pan,Pg,PN,Paf] 75 53594)
def p219 : Plan := .next 2 [(Paa,.exit),(Pe,.exit),(Pas,.jump PaB 1 [PK,Pb,587563,Pd,PbP] []),(PK,.next 4 [(Pbn,.tail 4),(Pz,.tail 4),(Pr,.tail 2),(Pb,.tail 2)]),(Pbn,.tail 2),(Pz,.tail 2)]
def s220 : Node := (n0 [73,Pu,Pg,PN,Paa,PaZ,Pl] 115 Pbu)
def p220 : Plan := .tail 6
def s221 : Node := (n0 [73,Pu,PN,Paa,PaZ,Pi,Pa] 123 PaU)
def p221 : Plan := .tail 7
def s222 : Node := (n0 KG 112 Pc)
def p222 : Plan := .next 4 [(PbZ,.tail 4),(PaC,.tail 2),(Pa,.exit),(Pl,.exit),(PI,.tail 3),(Paj,.tail 3),(PbQ,.tail 2)]
def s223 : Node := (n0 [73,Pg,PN,PG,Pe,Ph,Paj] 123 50138624)
def p223 : Plan := .tail 6
def s224 : Node := (n0 [73,PN,PG,Paa,Pe,Ph,Pa] 125 PaU)
def p224 : Plan := .tail 4
def s225 : Node := (n0 KD 114 Pc)
def p225 : Plan := .next 7 [(PbZ,.tail 3),(Pa,.exit),(PI,.tail 3),(Paj,.exit),(Pp,.tail 7),(PbL,.tail 2),(Pj,.tail 2)]
def s226 : Node := (n0 Kw 120 Pc)
def p226 : Plan := .tail 6
def s227 : Node := (n0 Kg 149 Pc)
def p227 : Plan := .tail 6
def s228 : Node := (n0 Kj 147 Pc)
def p228 : Plan := .tail 4
def s229 : Node := (n0 Ke 153 Pc)
def p229 : Plan := .tail 4
def s230 : Node := (n0 [73,Pu,Pan,Pg,PN,PG] 81 48768)
def p230 : Plan := .jump PaB 3 [Paa,Pe,PK,Pz,Pb,Po,Pd,PQ,Ph,PaZ,Pi,Pk] [((n0 KD 114 Pc),.exit),((n0 KG 112 Pc),.exit),((n0 [73,Pu,Pg,PN,Paa,Pe,PaZ] 107 Pc),.tail 2),((n0 [73,Pu,Pg,PN,PG,Paa,Pi] 106 Pc),.tail 2),((n0 [Pu,Pg,PN,Pe,PK,Po,PaZ] 121 Pc),.tail 2),((n0 Kw 120 Pc),.exit),((n0 [Pu,Pg,PN,PG,Pe,PK,Pk] 118 Pc),.tail 3),((n0 Kg 149 Pc),.exit),((n0 Kj 147 Pc),.exit),((n0 Ke 153 Pc),.exit)]
def s231 : Node := (n1 [Pu,Pg,PN,74167,Paa] 80 97928)
def p231 : Plan := .next 2 [(Pe,.next 4 [(Pbn,.jump 33548286 1 KJ []),(Pr,.jump PbS 1 KJ []),(445001,.jump PaB 1 [Pb,Pd,Ph,1780003,Pi] []),(Pb,.tail 4)]),(Pbn,.tail 2),(Pr,.tail 2),(445001,.tail 2),(Pb,.tail 2)]
def s232 : Node := (n1 [Pu,Pan,Pg,PN,74167] 77 74168)
def p232 : Plan := .next 2 [(81023,.jump Pcc 1 [Paa,Pe,Pz,Pb,Po,Pd,PQ,Pi,Pk,Pc,Pa,Pl,Paj,Pj,PbH,Pbk,Pca] []),(Paa,.exit),(Pe,.next 4 [(Pas,.tail 3),(Pbn,.tail 3),(Pz,.tail 4),(Pb,.tail 2)]),(Pz,.tail 2)]
def s233 : Node := (n1 [73,127,Pu,Pg,PN,Paa] 77 97928)
def p233 : Plan := .next 2 [(Pe,.next 4 [(PK,.tail 4),(160781,.tail 2),(PaK,.tail 2),(Pb,.tail 2)]),(PK,.tail 2)]
def s234 : Node := (n1 [73,127,Pu,Pan,Pg,PN] 74 31232)
def p234 : Plan := .next 2 [(PG,.exit),(Paf,.exit),(74167,.exit),(81023,.jump 151895046 1 [Paa,Pe,PK,Pz,Pb,Po,Pd,PQ,PbE,Pi,Pk,Pc,PbZ,Paw,Pa,Pl,PI,Paj,PbL,Pai,Pj,PbH,Pbk,145911223] []),(Paa,.exit),(Pe,.next 3 [(Pas,.tail 3),(PK,.next 3 [(160781,.tail 3),(PaK,.tail 3),(Pbn,.tail 2),(Pz,.tail 3)]),(PaK,.tail 2),(Pz,.tail 2)]),(Pas,.tail 2),(PK,.tail 2)]
def s235 : Node := (n1 [73,127,Pg,51481,Pe,Pz,Pb] 108 Pbd)
def p235 : Plan := .next 1 [(2471087,.jump 153064062 1 [Pc,Paw,Pa,PI,Pai,Pj] []),(PaL,.jump 4261412862 1 [Pi,Paz,Paw,Pa,Pl,PI,Pai,Pj,PaQ,PO,201326143,303792127,Ps,PaH,918550531,PB,PaT,1837101061,Pf] []),(Pi,.jump 149787850 1 [Paz,Pbf,Pc,19768703,Pa,Pl,PI,49929287,49938431,Pai,79074811,Pay,PaQ,118612217] []),(Paz,.jump 49938430 1 [Pbf,Pc,Paw,Pa,PI,49929287] [])]
def s236 : Node := (n1 [73,127,Pg,51481,Pe,Pz] 89 391712)
def p236 : Plan := .next 2 [(Pr,.jump 51342344190 1 [PaH,Pf,4261412863,8522760703] []),(Pb,.exit),(PbG,.tail 2),(Po,.jump 33292032 1 [2471087,Pi,Pk,Paz,Pbf,14826521,19768703] []),(PR,.tail 2)]
def s237 : Node := (n1 [73,127,Pan,Pg,51481,Pe,Pb] 103 Pbd)
def p237 : Plan := .next 2 [(PbG,.jump 2147477502 1 [Pd,PQ,Pi,Paz,Pc,Pa,Pl,PI,Pj,Pbk,PaQ,PO,199753471,Ps,Pbc,PB,PaT,1224734431,1604452351] []),(PR,.jump 1224512502 1 [Pd,PQ,PbE,Pi,Paz,Pc,Paw,Pa,Pl,PI,Pai,Pj,Pbk,PaQ,PO,226972621,229637851,303792127,459275701,Ps,Pbc,PB] []),(Pd,.jump 14826520 1 [PQ,2471087,PbE,Pi,Pao,Paz,Pbf] []),(PQ,.tail 2),(2471087,.tail 2)]
def s238 : Node := (n1 [73,127,Pan,Pg,51481,Pe] 84 131072)
def p238 : Plan := .next 2 [(Pz,.exit),(Pr,.jump 612366630 3 [Pb,Pd,PQ,PbE,Pi,Paz,Pc,Paw,Pl,PI,Pj,Pbk,PaQ,226972621,303792127,Ps] [((n0 [73,127,Pe,Pr,Pb,PQ,PaQ] 124 Pbc),.tail 3)]),(Pb,.exit),(PR,.tail 2)]
def s239 : Node := (n1 [127,Pg,51481,PK,Pk,Pc] 111 PbW)
def p239 : Plan := .next 4 [(19768703,.jump 10042501122 1 [Pa,Pai,79074811,151895047,Pm,Pv,Pf,4261412863] []),(Pa,.tail 4),(Pax,.tail 3),(Pai,.tail 2),(Pay,.tail 2),(PaQ,.tail 2)]
def s240 : Node := (n1 [127,Pg,51481,PK,Pb,Pk] 106 Pbi)
def p240 : Plan := .next 2 [(Pbf,.tail 2),(Pc,.exit),(19768703,.jump 1604445942 1 [Pa,Pai,79074811,151895047,Pm] []),(Pa,.tail 2),(Pax,.tail 2)]
def s241 : Node := (n1 [127,Pg,51481,PK,Pb,Po] 103 783422)
def p241 : Plan := .next 2 [(Pk,.exit),(Paz,.next 4 [(Pbf,.tail 2),(Pc,.tail 4),(Pa,.tail 2)]),(Pbf,.tail 2),(Pc,.tail 2)]
def s242 : Node := (n1 [127,Pg,51481,PK,Pz,Pb] 102 Pbd)
def p242 : Plan := .next 3 [(PbG,.jump 802224126 1 [Paz,Pc,Pa,PaQ,199753471] []),(Po,.exit),(PR,.jump 151895046 1 [Paz,Pc,Pa,Pai,PaQ] []),(Pd,.tail 3)]
def s243 : Node := (n1 [127,Pg,51481,PK,Pz] 83 391712)
def p243 : Plan := .next 4 [(Pb,.exit),(PbG,.tail 3),(Po,.tail 4)]
def s244 : Node := (n1 [127,Pan,Pg,51481,PK] 78 149504)
def p244 : Plan := .next 4 [(PaK,.jump 105433086 1 [PQ,Paz,12484543,Pa,Pbk] []),(Pz,.exit),(Pr,.jump PaB 1 [Pb,Pd,PQ,PbE,Paz] []),(Pb,.tail 4)]
def s245 : Node := (n1 [73,127,Pan,Pg,51481] 67 51482)
def p245 : Plan := .next 5 [(Paa,.next 1 [(Pb,.jump 201326142 1 [2471087,PaL,Paz,Pbf,14826521,Pc,19768703,Pa,37748651,PI,49929287,49938431,Paj,PbL,Pai,79074811,Pay,PaQ,118612217,149787851,150994603,PO] [])]),(Pe,.exit),(Pas,.jump PaB 1 [Pb,587563,Pd,Paz,PbP] []),(PK,.exit),(PaK,.jump 6267366 1 KR []),(Pz,.tail 5),(Pr,.tail 2),(Pb,.tail 2)]
def s246 : Node := (n0 KE 123 Pbc)
def p246 : Plan := .tail 4
def s247 : Node := (n0 KH 120 Pbc)
def p247 : Plan := .tail 4
def s248 : Node := (n0 [73,Pan,Pg,25741,PG] 73 48768)
def p248 : Plan := .jump 612366630 4 [Paa,Pe,PK,Pz,Pb,Po,Pd,PQ,PaZ,Pi,Pk,Pc,Pa,Pl,PI,Paj,PbL,Pj,Pbk,PO,Pm,210870271,455678701,Ps] [((n0 KE 123 Pbc),.exit),((n0 KH 120 Pbc),.exit),((n0 [PG,Pk,PO,210870271,Ps] 131 Pbc),.tail 3),((n0 [73,Pg,PG,Pm,210870271,Ps] 129 Pbc),.tail 4)]
def s249 : Node := (n1 [Pan,Pg,25741,74167] 69 74168)
def p249 : Plan := .next 2 [(Paa,.next 5 [(Pe,.tail 5),(Pr,.tail 3),(445001,.tail 3),(Pb,.tail 3)]),(Pe,.next 3 [(Pas,.jump PaB 1 KN []),(Pz,.next 4 [(Pr,.jump PaB 1 [Pb,Po,Pd,Pi,Pk] []),(445001,.jump 6267366 1 [Pb,Po,Pd,1780003,Pi] []),(Pb,.tail 4),(Po,.tail 2)]),(Pr,.tail 2),(445001,.tail 3),(Pb,.tail 2)]),(Pas,.tail 2),(Pz,.tail 2)]
def s250 : Node := (n1 [73,127,Pg,25741,Paa] 69 97928)
def p250 : Plan := .next 3 [(Pe,.next 2 [(PK,.next 3 [(PaK,.jump 33548286 1 [Pb,Pd,Pi,12484543,Pc] []),(Pr,.tail 3),(Pb,.tail 3)]),(PaK,.tail 2),(Pr,.tail 2),(Pb,.tail 2)]),(PK,.tail 3)]
def s251 : Node := (n1 [73,127,Pan,Pg,25741] 66 25742)
def p251 : Plan := .next 3 [(PG,.exit),(51481,.exit),(74167,.exit),(Paa,.exit),(Pe,.next 5 [(Pas,.jump 9401022 1 [PK,Pb,587563,Pd,Pi] []),(PK,.tail 5),(PaK,.tail 3),(Pz,.tail 2)]),(Pas,.tail 2),(PK,.tail 3)]
def s252 : Node := (n0 Kn 134 PA)
def p252 : Plan := .tail 8
def s253 : Node := (n0 Ks 120 PA)
def p253 : Plan := .tail 7
def s254 : Node := (n0 Ky 113 PA)
def p254 : Plan := .tail 5
def s255 : Node := (n0 Kt 119 PA)
def p255 : Plan := .tail 5
def s256 : Node := (n0 KS 99 PA)
def p256 : Plan := .tail 4
def s257 : Node := (n0 KO 102 PA)
def p257 : Plan := .tail 4
def s258 : Node := (n0 Ko 132 PA)
def p258 : Plan := .tail 5
def s259 : Node := (n0 Kl 142 PA)
def p259 : Plan := .tail 5
def s260 : Node := (n0 KT 92 PA)
def p260 : Plan := .tail 4
def s261 : Node := (n0 [61,127,Pu,Pan,Pg,28031] 72 28032)
def p261 : Plan := .jump 7995390 1 [PN,Paf,Paa,PaX,Pe,Pz,Pq,Pb,Po,Pd,PQ,Ph,1793983,PbE,3810181,Pi,Pk] [((n0 KS 99 PA),.exit),((n0 KT 92 PA),.exit),((n0 KO 102 PA),.exit),((n0 Ks 120 PA),.exit),((n0 Ky 113 PA),.exit),((n0 Kt 119 PA),.exit),((n0 Kn 134 PA),.exit),((n0 Ko 132 PA),.exit),((n0 Kl 142 PA),.exit)]
def s262 : Node := (n1 [61,73,127,Pu,Pan,Pg] 65 16382)
def p262 : Plan := .next 5 [(Pw,.exit),(PS,.exit),(25741,.exit),(26717,.jump PbS 1 [Paf,Paa,106867,Pe,Pz,Pb,Po,Pd,PQ,Ph,PbE,Pi,Pk,Pc,22549147,Paw,Pa] []),(28031,.exit),(PN,.exit),(PG,.jump 499710 1 [Paa,PaX,Pe,PK,Pz] []),(Paf,.tail 5),(74167,.tail 4),(81023,.tail 4),(Paa,.tail 5),(PaX,.tail 3),(106871,.tail 2),(Pe,.tail 3)]
def s263 : Node := (n1 [61,73,127,Pu,6121,Pg] 64 16382)
def p263 : Plan := .next 4 [(Pw,.tail 4),(25741,.tail 4),(26717,.tail 2),(28031,.tail 4),(PN,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c0 : validate [] 2 s0 p0=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c1 : validate [s0] 3 s1 p1=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c2 : validate [] 2 s2 p2=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c3 : validate [s1,s2] 2 s3 p3=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c4 : validate [s3] 2 s4 p4=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c5 : validate [] 3 s5 p5=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c6 : validate [s4,s5] 2 s6 p6=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c7 : validate [] 2 s7 p7=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c8 : validate [] 2 s8 p8=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c9 : validate [s7,s8] 2 s9 p9=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c10 : validate [s9] 3 s10 p10=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c11 : validate [s10] 3 s11 p11=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c12 : validate [s11] 3 s12 p12=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c13 : validate [] 1 s13 p13=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c14 : validate [s13] 2 s14 p14=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c15 : validate [] 1 s15 p15=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c16 : validate [] 1 s16 p16=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c17 : validate [s14,s15,s16] 2 s17 p17=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c18 : validate [] 2 s18 p18=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c19 : validate [s17,s18] 2 s19 p19=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c20 : validate [] 3 s20 p20=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c21 : validate [s20] 2 s21 p21=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c22 : validate [s21] 2 s22 p22=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c23 : validate [s22] 2 s23 p23=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c24 : validate [] 2 s24 p24=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c25 : validate [s24] 2 s25 p25=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c26 : validate [s25] 2 s26 p26=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c27 : validate [s23,s26] 2 s27 p27=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c28 : validate [s19,s27] 3 s28 p28=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c29 : validate [] 2 s29 p29=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c30 : validate [s29] 2 s30 p30=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c31 : validate [s30] 2 s31 p31=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c32 : validate [s31] 2 s32 p32=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c33 : validate [s32] 2 s33 p33=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c34 : validate [] 2 s34 p34=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c35 : validate [s33,s34] 2 s35 p35=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c36 : validate [] 2 s36 p36=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c37 : validate [s36] 2 s37 p37=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c38 : validate [s37] 2 s38 p38=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c39 : validate [s28,s35,s38] 2 s39 p39=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c40 : validate [] 1 s40 p40=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c41 : validate [s40] 2 s41 p41=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c42 : validate [s41] 2 s42 p42=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c43 : validate [s42] 2 s43 p43=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c44 : validate [s43] 2 s44 p44=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c45 : validate [s44] 3 s45 p45=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c46 : validate [] 2 s46 p46=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c47 : validate [s46] 2 s47 p47=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c48 : validate [s47] 2 s48 p48=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c49 : validate [s45,s48] 2 s49 p49=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c50 : validate [s49] 2 s50 p50=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c51 : validate [] 3 s51 p51=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c52 : validate [s51] 2 s52 p52=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c53 : validate [s52] 2 s53 p53=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c54 : validate [] 2 s54 p54=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c55 : validate [] 3 s55 p55=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c56 : validate [s53,s54,s55] 2 s56 p56=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c57 : validate [] 5 s57 p57=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c58 : validate [s57] 2 s58 p58=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c59 : validate [s50,s56,s58] 2 s59 p59=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c60 : validate [s59] 3 s60 p60=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c61 : validate [s60] 2 s61 p61=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c62 : validate [s61] 2 s62 p62=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c63 : validate [s62] 2 s63 p63=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c64 : validate [] 1 s64 p64=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c65 : validate [] 1 s65 p65=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c66 : validate [s64,s65] 2 s66 p66=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c67 : validate [s39,s63,s66] 3 s67 p67=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c68 : validate [] 1 s68 p68=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c69 : validate [] 1 s69 p69=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c70 : validate [s67,s68,s69] 2 s70 p70=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c71 : validate [s70] 2 s71 p71=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c72 : validate [] 1 s72 p72=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c73 : validate [s72] 2 s73 p73=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c74 : validate [] 1 s74 p74=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c75 : validate [s74] 2 s75 p75=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c76 : validate [s73,s75] 2 s76 p76=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c77 : validate [s76] 5 s77 p77=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c78 : validate [s77] 2 s78 p78=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c79 : validate [s78] 2 s79 p79=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c80 : validate [s79] 3 s80 p80=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c81 : validate [s80] 2 s81 p81=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c82 : validate [] 2 s82 p82=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c83 : validate [s82] 2 s83 p83=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c84 : validate [s83] 4 s84 p84=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c85 : validate [] 2 s85 p85=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c86 : validate [s85] 2 s86 p86=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c87 : validate [s84,s86] 2 s87 p87=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c88 : validate [] 2 s88 p88=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c89 : validate [s88] 2 s89 p89=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c90 : validate [s89] 2 s90 p90=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c91 : validate [s90] 2 s91 p91=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c92 : validate [s91] 2 s92 p92=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c93 : validate [s92] 2 s93 p93=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c94 : validate [] 1 s94 p94=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c95 : validate [s94] 3 s95 p95=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c96 : validate [s95] 3 s96 p96=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c97 : validate [s96] 2 s97 p97=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c98 : validate [s97] 2 s98 p98=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c99 : validate [] 3 s99 p99=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c100 : validate [s99] 2 s100 p100=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c101 : validate [s100] 2 s101 p101=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c102 : validate [s101] 2 s102 p102=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c103 : validate [s102] 2 s103 p103=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c104 : validate [s103] 2 s104 p104=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c105 : validate [s104] 2 s105 p105=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c106 : validate [] 1 s106 p106=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c107 : validate [s81,s87,s93,s98,s105,s106] 2 s107 p107=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c108 : validate [] 1 s108 p108=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c109 : validate [s108] 4 s109 p109=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c110 : validate [] 1 s110 p110=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c111 : validate [s110] 2 s111 p111=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c112 : validate [s109,s111] 2 s112 p112=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c113 : validate [s71,s107,s112] 2 s113 p113=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c114 : validate [] 1 s114 p114=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c115 : validate [] 1 s115 p115=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c116 : validate [s114,s115] 2 s116 p116=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c117 : validate [] 1 s117 p117=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c118 : validate [] 1 s118 p118=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c119 : validate [s116,s117,s118] 2 s119 p119=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c120 : validate [] 1 s120 p120=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c121 : validate [] 1 s121 p121=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c122 : validate [s120,s121] 2 s122 p122=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c123 : validate [] 2 s123 p123=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c124 : validate [s122,s123] 2 s124 p124=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c125 : validate [] 3 s125 p125=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c126 : validate [s113,s119,s124,s125] 2 s126 p126=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c127 : validate [] 2 s127 p127=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c128 : validate [s127] 2 s128 p128=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c129 : validate [s128] 3 s129 p129=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c130 : validate [] 4 s130 p130=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c131 : validate [s130] 2 s131 p131=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c132 : validate [s131] 2 s132 p132=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c133 : validate [s132] 2 s133 p133=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c134 : validate [] 1 s134 p134=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c135 : validate [s134] 2 s135 p135=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c136 : validate [s126,s129,s133,s135] 2 s136 p136=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c137 : validate [] 1 s137 p137=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c138 : validate [] 1 s138 p138=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c139 : validate [s137,s138] 2 s139 p139=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c140 : validate [] 2 s140 p140=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c141 : validate [] 1 s141 p141=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c142 : validate [s139,s140,s141] 2 s142 p142=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c143 : validate [] 1 s143 p143=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c144 : validate [s143] 2 s144 p144=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c145 : validate [s142,s144] 2 s145 p145=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c146 : validate [] 2 s146 p146=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c147 : validate [] 1 s147 p147=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c148 : validate [s146,s147] 2 s148 p148=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c149 : validate [] 1 s149 p149=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c150 : validate [s149] 2 s150 p150=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c151 : validate [s148,s150] 2 s151 p151=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c152 : validate [] 2 s152 p152=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c153 : validate [s152] 2 s153 p153=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c154 : validate [s153] 2 s154 p154=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c155 : validate [s154] 2 s155 p155=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c156 : validate [] 1 s156 p156=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c157 : validate [s156] 2 s157 p157=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c158 : validate [s157] 2 s158 p158=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c159 : validate [] 1 s159 p159=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c160 : validate [s159] 2 s160 p160=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c161 : validate [s160] 2 s161 p161=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c162 : validate [] 2 s162 p162=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c163 : validate [s162] 2 s163 p163=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c164 : validate [s145,s151,s155,s158,s161,s163] 2 s164 p164=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c165 : validate [] 2 s165 p165=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c166 : validate [s165] 2 s166 p166=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c167 : validate [] 1 s167 p167=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c168 : validate [s167] 2 s168 p168=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c169 : validate [] 1 s169 p169=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c170 : validate [] 1 s170 p170=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c171 : validate [] 1 s171 p171=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c172 : validate [] 1 s172 p172=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c173 : validate [s166,s168,s169,s170,s171,s172] 2 s173 p173=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c174 : validate [] 1 s174 p174=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c175 : validate [s174] 2 s175 p175=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c176 : validate [] 2 s176 p176=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c177 : validate [s176] 2 s177 p177=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c178 : validate [] 1 s178 p178=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c179 : validate [s178] 2 s179 p179=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c180 : validate [] 2 s180 p180=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c181 : validate [] 1 s181 p181=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c182 : validate [s173,s175,s177,s179,s180,s181] 2 s182 p182=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c183 : validate [] 1 s183 p183=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c184 : validate [] 1 s184 p184=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c185 : validate [] 1 s185 p185=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c186 : validate [s183,s184,s185] 2 s186 p186=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c187 : validate [] 2 s187 p187=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c188 : validate [s187] 2 s188 p188=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c189 : validate [] 3 s189 p189=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c190 : validate [] 2 s190 p190=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c191 : validate [s164,s182,s186,s188,s189,s190] 2 s191 p191=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c192 : validate [] 1 s192 p192=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c193 : validate [] 1 s193 p193=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c194 : validate [s191,s192,s193] 3 s194 p194=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c195 : validate [] 2 s195 p195=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c196 : validate [s195] 2 s196 p196=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c197 : validate [s196] 2 s197 p197=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c198 : validate [s197] 3 s198 p198=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c199 : validate [] 3 s199 p199=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c200 : validate [s199] 2 s200 p200=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c201 : validate [] 3 s201 p201=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c202 : validate [] 4 s202 p202=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c203 : validate [s194,s198,s200,s201,s202] 3 s203 p203=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c204 : validate [] 2 s204 p204=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c205 : validate [s204] 2 s205 p205=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c206 : validate [] 2 s206 p206=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c207 : validate [s205,s206] 2 s207 p207=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c208 : validate [s207] 2 s208 p208=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c209 : validate [s208] 2 s209 p209=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c210 : validate [s209] 2 s210 p210=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c211 : validate [s210] 2 s211 p211=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c212 : validate [s211] 3 s212 p212=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c213 : validate [s212] 2 s213 p213=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c214 : validate [] 2 s214 p214=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c215 : validate [s214] 2 s215 p215=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c216 : validate [s215] 3 s216 p216=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c217 : validate [s216] 2 s217 p217=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c218 : validate [s217] 4 s218 p218=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c219 : validate [s213,s218] 3 s219 p219=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c220 : validate [] 1 s220 p220=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c221 : validate [] 1 s221 p221=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c222 : validate [s220,s221] 2 s222 p222=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c223 : validate [] 1 s223 p223=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c224 : validate [] 1 s224 p224=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c225 : validate [s223,s224] 2 s225 p225=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c226 : validate [] 1 s226 p226=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c227 : validate [] 1 s227 p227=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c228 : validate [] 1 s228 p228=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c229 : validate [] 1 s229 p229=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c230 : validate [s222,s225,s226,s227,s228,s229] 2 s230 p230=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c231 : validate [] 3 s231 p231=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c232 : validate [s231] 3 s232 p232=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c233 : validate [] 3 s233 p233=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c234 : validate [s219,s230,s232,s233] 4 s234 p234=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c235 : validate [] 2 s235 p235=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c236 : validate [s235] 2 s236 p236=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c237 : validate [] 2 s237 p237=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c238 : validate [s236,s237] 3 s238 p238=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c239 : validate [] 2 s239 p239=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c240 : validate [s239] 2 s240 p240=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c241 : validate [s240] 3 s241 p241=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c242 : validate [s241] 2 s242 p242=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c243 : validate [s242] 2 s243 p243=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c244 : validate [s243] 2 s244 p244=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c245 : validate [s238,s244] 3 s245 p245=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c246 : validate [] 1 s246 p246=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c247 : validate [] 1 s247 p247=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c248 : validate [s246,s247] 2 s248 p248=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c249 : validate [] 4 s249 p249=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c250 : validate [] 4 s250 p250=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c251 : validate [s245,s248,s249,s250] 3 s251 p251=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c252 : validate [] 1 s252 p252=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c253 : validate [] 1 s253 p253=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c254 : validate [] 1 s254 p254=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c255 : validate [] 1 s255 p255=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c256 : validate [] 1 s256 p256=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c257 : validate [] 1 s257 p257=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c258 : validate [] 1 s258 p258=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c259 : validate [] 1 s259 p259=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c260 : validate [] 1 s260 p260=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c261 : validate [s252,s253,s254,s255,s256,s257,s258,s259,s260] 2 s261 p261=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c262 : validate [s136,s203,s234,s251,s261] 2 s262 p262=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c263 : validate [] 2 s263 p263=true := by decide +kernel
def Dead (s : Node) : Prop := ∀ {a : ℕ}, 262≤a → ∀ U, ¬Realizes true a s U

def Known (ss : List Node) : Prop := ∀ s∈ss, Dead s

theorem knownNil : Known [] := fun _ h => (List.not_mem_nil h).elim

theorem prepend {s : Node} {ss : List Node} (first : Dead s) (rest : Known ss) :
    Known (s::ss) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|mem
  · exact first
  · exact rest n mem

theorem closePlan {s : Node} {ss : List Node} (k : ℕ) (p : Plan) (previous : Known ss)
    (ok : validate ss k s p=true) : Dead s := by
  intro a ha U real
  exact validate_sound ha ss (fun n hn => previous n hn ha) k ok real

theorem x0 : Dead s0 := closePlan 2 p0 knownNil c0
theorem x1 : Dead s1 := closePlan 3 p1 (prepend x0 knownNil) c1
theorem x2 : Dead s2 := closePlan 2 p2 knownNil c2
theorem x3 : Dead s3 := closePlan 2 p3 (prepend x1 (prepend x2 knownNil)) c3
theorem x4 : Dead s4 := closePlan 2 p4 (prepend x3 knownNil) c4
theorem x5 : Dead s5 := closePlan 3 p5 knownNil c5
theorem x6 : Dead s6 := closePlan 2 p6 (prepend x4 (prepend x5 knownNil)) c6
theorem x7 : Dead s7 := closePlan 2 p7 knownNil c7
theorem x8 : Dead s8 := closePlan 2 p8 knownNil c8
theorem x9 : Dead s9 := closePlan 2 p9 (prepend x7 (prepend x8 knownNil)) c9
theorem x10 : Dead s10 := closePlan 3 p10 (prepend x9 knownNil) c10
theorem x11 : Dead s11 := closePlan 3 p11 (prepend x10 knownNil) c11
theorem x12 : Dead s12 := closePlan 3 p12 (prepend x11 knownNil) c12
theorem x13 : Dead s13 := closePlan 1 p13 knownNil c13
theorem x14 : Dead s14 := closePlan 2 p14 (prepend x13 knownNil) c14
theorem x15 : Dead s15 := closePlan 1 p15 knownNil c15
theorem x16 : Dead s16 := closePlan 1 p16 knownNil c16
theorem x17 : Dead s17 := closePlan 2 p17 (prepend x14 (prepend x15 (prepend x16 knownNil))) c17
theorem x18 : Dead s18 := closePlan 2 p18 knownNil c18
theorem x19 : Dead s19 := closePlan 2 p19 (prepend x17 (prepend x18 knownNil)) c19
theorem x20 : Dead s20 := closePlan 3 p20 knownNil c20
theorem x21 : Dead s21 := closePlan 2 p21 (prepend x20 knownNil) c21
theorem x22 : Dead s22 := closePlan 2 p22 (prepend x21 knownNil) c22
theorem x23 : Dead s23 := closePlan 2 p23 (prepend x22 knownNil) c23
theorem x24 : Dead s24 := closePlan 2 p24 knownNil c24
theorem x25 : Dead s25 := closePlan 2 p25 (prepend x24 knownNil) c25
theorem x26 : Dead s26 := closePlan 2 p26 (prepend x25 knownNil) c26
theorem x27 : Dead s27 := closePlan 2 p27 (prepend x23 (prepend x26 knownNil)) c27
theorem x28 : Dead s28 := closePlan 3 p28 (prepend x19 (prepend x27 knownNil)) c28
theorem x29 : Dead s29 := closePlan 2 p29 knownNil c29
theorem x30 : Dead s30 := closePlan 2 p30 (prepend x29 knownNil) c30
theorem x31 : Dead s31 := closePlan 2 p31 (prepend x30 knownNil) c31
theorem x32 : Dead s32 := closePlan 2 p32 (prepend x31 knownNil) c32
theorem x33 : Dead s33 := closePlan 2 p33 (prepend x32 knownNil) c33
theorem x34 : Dead s34 := closePlan 2 p34 knownNil c34
theorem x35 : Dead s35 := closePlan 2 p35 (prepend x33 (prepend x34 knownNil)) c35
theorem x36 : Dead s36 := closePlan 2 p36 knownNil c36
theorem x37 : Dead s37 := closePlan 2 p37 (prepend x36 knownNil) c37
theorem x38 : Dead s38 := closePlan 2 p38 (prepend x37 knownNil) c38
theorem x39 : Dead s39 := closePlan 2 p39 (prepend x28 (prepend x35 (prepend x38 knownNil))) c39
theorem x40 : Dead s40 := closePlan 1 p40 knownNil c40
theorem x41 : Dead s41 := closePlan 2 p41 (prepend x40 knownNil) c41
theorem x42 : Dead s42 := closePlan 2 p42 (prepend x41 knownNil) c42
theorem x43 : Dead s43 := closePlan 2 p43 (prepend x42 knownNil) c43
theorem x44 : Dead s44 := closePlan 2 p44 (prepend x43 knownNil) c44
theorem x45 : Dead s45 := closePlan 3 p45 (prepend x44 knownNil) c45
theorem x46 : Dead s46 := closePlan 2 p46 knownNil c46
theorem x47 : Dead s47 := closePlan 2 p47 (prepend x46 knownNil) c47
theorem x48 : Dead s48 := closePlan 2 p48 (prepend x47 knownNil) c48
theorem x49 : Dead s49 := closePlan 2 p49 (prepend x45 (prepend x48 knownNil)) c49
theorem x50 : Dead s50 := closePlan 2 p50 (prepend x49 knownNil) c50
theorem x51 : Dead s51 := closePlan 3 p51 knownNil c51
theorem x52 : Dead s52 := closePlan 2 p52 (prepend x51 knownNil) c52
theorem x53 : Dead s53 := closePlan 2 p53 (prepend x52 knownNil) c53
theorem x54 : Dead s54 := closePlan 2 p54 knownNil c54
theorem x55 : Dead s55 := closePlan 3 p55 knownNil c55
theorem x56 : Dead s56 := closePlan 2 p56 (prepend x53 (prepend x54 (prepend x55 knownNil))) c56
theorem x57 : Dead s57 := closePlan 5 p57 knownNil c57
theorem x58 : Dead s58 := closePlan 2 p58 (prepend x57 knownNil) c58
theorem x59 : Dead s59 := closePlan 2 p59 (prepend x50 (prepend x56 (prepend x58 knownNil))) c59
theorem x60 : Dead s60 := closePlan 3 p60 (prepend x59 knownNil) c60
theorem x61 : Dead s61 := closePlan 2 p61 (prepend x60 knownNil) c61
theorem x62 : Dead s62 := closePlan 2 p62 (prepend x61 knownNil) c62
theorem x63 : Dead s63 := closePlan 2 p63 (prepend x62 knownNil) c63
theorem x64 : Dead s64 := closePlan 1 p64 knownNil c64
theorem x65 : Dead s65 := closePlan 1 p65 knownNil c65
theorem x66 : Dead s66 := closePlan 2 p66 (prepend x64 (prepend x65 knownNil)) c66
theorem x67 : Dead s67 := closePlan 3 p67 (prepend x39 (prepend x63 (prepend x66 knownNil))) c67
theorem x68 : Dead s68 := closePlan 1 p68 knownNil c68
theorem x69 : Dead s69 := closePlan 1 p69 knownNil c69
theorem x70 : Dead s70 := closePlan 2 p70 (prepend x67 (prepend x68 (prepend x69 knownNil))) c70
theorem x71 : Dead s71 := closePlan 2 p71 (prepend x70 knownNil) c71
theorem x72 : Dead s72 := closePlan 1 p72 knownNil c72
theorem x73 : Dead s73 := closePlan 2 p73 (prepend x72 knownNil) c73
theorem x74 : Dead s74 := closePlan 1 p74 knownNil c74
theorem x75 : Dead s75 := closePlan 2 p75 (prepend x74 knownNil) c75
theorem x76 : Dead s76 := closePlan 2 p76 (prepend x73 (prepend x75 knownNil)) c76
theorem x77 : Dead s77 := closePlan 5 p77 (prepend x76 knownNil) c77
theorem x78 : Dead s78 := closePlan 2 p78 (prepend x77 knownNil) c78
theorem x79 : Dead s79 := closePlan 2 p79 (prepend x78 knownNil) c79
theorem x80 : Dead s80 := closePlan 3 p80 (prepend x79 knownNil) c80
theorem x81 : Dead s81 := closePlan 2 p81 (prepend x80 knownNil) c81
theorem x82 : Dead s82 := closePlan 2 p82 knownNil c82
theorem x83 : Dead s83 := closePlan 2 p83 (prepend x82 knownNil) c83
theorem x84 : Dead s84 := closePlan 4 p84 (prepend x83 knownNil) c84
theorem x85 : Dead s85 := closePlan 2 p85 knownNil c85
theorem x86 : Dead s86 := closePlan 2 p86 (prepend x85 knownNil) c86
theorem x87 : Dead s87 := closePlan 2 p87 (prepend x84 (prepend x86 knownNil)) c87
theorem x88 : Dead s88 := closePlan 2 p88 knownNil c88
theorem x89 : Dead s89 := closePlan 2 p89 (prepend x88 knownNil) c89
theorem x90 : Dead s90 := closePlan 2 p90 (prepend x89 knownNil) c90
theorem x91 : Dead s91 := closePlan 2 p91 (prepend x90 knownNil) c91
theorem x92 : Dead s92 := closePlan 2 p92 (prepend x91 knownNil) c92
theorem x93 : Dead s93 := closePlan 2 p93 (prepend x92 knownNil) c93
theorem x94 : Dead s94 := closePlan 1 p94 knownNil c94
theorem x95 : Dead s95 := closePlan 3 p95 (prepend x94 knownNil) c95
theorem x96 : Dead s96 := closePlan 3 p96 (prepend x95 knownNil) c96
theorem x97 : Dead s97 := closePlan 2 p97 (prepend x96 knownNil) c97
theorem x98 : Dead s98 := closePlan 2 p98 (prepend x97 knownNil) c98
theorem x99 : Dead s99 := closePlan 3 p99 knownNil c99
theorem x100 : Dead s100 := closePlan 2 p100 (prepend x99 knownNil) c100
theorem x101 : Dead s101 := closePlan 2 p101 (prepend x100 knownNil) c101
theorem x102 : Dead s102 := closePlan 2 p102 (prepend x101 knownNil) c102
theorem x103 : Dead s103 := closePlan 2 p103 (prepend x102 knownNil) c103
theorem x104 : Dead s104 := closePlan 2 p104 (prepend x103 knownNil) c104
theorem x105 : Dead s105 := closePlan 2 p105 (prepend x104 knownNil) c105
theorem x106 : Dead s106 := closePlan 1 p106 knownNil c106
theorem x107 : Dead s107 := closePlan 2 p107 (prepend x81 (prepend x87 (prepend x93 (prepend x98 (prepend x105 (prepend x106 knownNil)))))) c107
theorem x108 : Dead s108 := closePlan 1 p108 knownNil c108
theorem x109 : Dead s109 := closePlan 4 p109 (prepend x108 knownNil) c109
theorem x110 : Dead s110 := closePlan 1 p110 knownNil c110
theorem x111 : Dead s111 := closePlan 2 p111 (prepend x110 knownNil) c111
theorem x112 : Dead s112 := closePlan 2 p112 (prepend x109 (prepend x111 knownNil)) c112
theorem x113 : Dead s113 := closePlan 2 p113 (prepend x71 (prepend x107 (prepend x112 knownNil))) c113
theorem x114 : Dead s114 := closePlan 1 p114 knownNil c114
theorem x115 : Dead s115 := closePlan 1 p115 knownNil c115
theorem x116 : Dead s116 := closePlan 2 p116 (prepend x114 (prepend x115 knownNil)) c116
theorem x117 : Dead s117 := closePlan 1 p117 knownNil c117
theorem x118 : Dead s118 := closePlan 1 p118 knownNil c118
theorem x119 : Dead s119 := closePlan 2 p119 (prepend x116 (prepend x117 (prepend x118 knownNil))) c119
theorem x120 : Dead s120 := closePlan 1 p120 knownNil c120
theorem x121 : Dead s121 := closePlan 1 p121 knownNil c121
theorem x122 : Dead s122 := closePlan 2 p122 (prepend x120 (prepend x121 knownNil)) c122
theorem x123 : Dead s123 := closePlan 2 p123 knownNil c123
theorem x124 : Dead s124 := closePlan 2 p124 (prepend x122 (prepend x123 knownNil)) c124
theorem x125 : Dead s125 := closePlan 3 p125 knownNil c125
theorem x126 : Dead s126 := closePlan 2 p126 (prepend x113 (prepend x119 (prepend x124 (prepend x125 knownNil)))) c126
theorem x127 : Dead s127 := closePlan 2 p127 knownNil c127
theorem x128 : Dead s128 := closePlan 2 p128 (prepend x127 knownNil) c128
theorem x129 : Dead s129 := closePlan 3 p129 (prepend x128 knownNil) c129
theorem x130 : Dead s130 := closePlan 4 p130 knownNil c130
theorem x131 : Dead s131 := closePlan 2 p131 (prepend x130 knownNil) c131
theorem x132 : Dead s132 := closePlan 2 p132 (prepend x131 knownNil) c132
theorem x133 : Dead s133 := closePlan 2 p133 (prepend x132 knownNil) c133
theorem x134 : Dead s134 := closePlan 1 p134 knownNil c134
theorem x135 : Dead s135 := closePlan 2 p135 (prepend x134 knownNil) c135
theorem x136 : Dead s136 := closePlan 2 p136 (prepend x126 (prepend x129 (prepend x133 (prepend x135 knownNil)))) c136
theorem x137 : Dead s137 := closePlan 1 p137 knownNil c137
theorem x138 : Dead s138 := closePlan 1 p138 knownNil c138
theorem x139 : Dead s139 := closePlan 2 p139 (prepend x137 (prepend x138 knownNil)) c139
theorem x140 : Dead s140 := closePlan 2 p140 knownNil c140
theorem x141 : Dead s141 := closePlan 1 p141 knownNil c141
theorem x142 : Dead s142 := closePlan 2 p142 (prepend x139 (prepend x140 (prepend x141 knownNil))) c142
theorem x143 : Dead s143 := closePlan 1 p143 knownNil c143
theorem x144 : Dead s144 := closePlan 2 p144 (prepend x143 knownNil) c144
theorem x145 : Dead s145 := closePlan 2 p145 (prepend x142 (prepend x144 knownNil)) c145
theorem x146 : Dead s146 := closePlan 2 p146 knownNil c146
theorem x147 : Dead s147 := closePlan 1 p147 knownNil c147
theorem x148 : Dead s148 := closePlan 2 p148 (prepend x146 (prepend x147 knownNil)) c148
theorem x149 : Dead s149 := closePlan 1 p149 knownNil c149
theorem x150 : Dead s150 := closePlan 2 p150 (prepend x149 knownNil) c150
theorem x151 : Dead s151 := closePlan 2 p151 (prepend x148 (prepend x150 knownNil)) c151
theorem x152 : Dead s152 := closePlan 2 p152 knownNil c152
theorem x153 : Dead s153 := closePlan 2 p153 (prepend x152 knownNil) c153
theorem x154 : Dead s154 := closePlan 2 p154 (prepend x153 knownNil) c154
theorem x155 : Dead s155 := closePlan 2 p155 (prepend x154 knownNil) c155
theorem x156 : Dead s156 := closePlan 1 p156 knownNil c156
theorem x157 : Dead s157 := closePlan 2 p157 (prepend x156 knownNil) c157
theorem x158 : Dead s158 := closePlan 2 p158 (prepend x157 knownNil) c158
theorem x159 : Dead s159 := closePlan 1 p159 knownNil c159
theorem x160 : Dead s160 := closePlan 2 p160 (prepend x159 knownNil) c160
theorem x161 : Dead s161 := closePlan 2 p161 (prepend x160 knownNil) c161
theorem x162 : Dead s162 := closePlan 2 p162 knownNil c162
theorem x163 : Dead s163 := closePlan 2 p163 (prepend x162 knownNil) c163
theorem x164 : Dead s164 := closePlan 2 p164 (prepend x145 (prepend x151 (prepend x155 (prepend x158 (prepend x161 (prepend x163 knownNil)))))) c164
theorem x165 : Dead s165 := closePlan 2 p165 knownNil c165
theorem x166 : Dead s166 := closePlan 2 p166 (prepend x165 knownNil) c166
theorem x167 : Dead s167 := closePlan 1 p167 knownNil c167
theorem x168 : Dead s168 := closePlan 2 p168 (prepend x167 knownNil) c168
theorem x169 : Dead s169 := closePlan 1 p169 knownNil c169
theorem x170 : Dead s170 := closePlan 1 p170 knownNil c170
theorem x171 : Dead s171 := closePlan 1 p171 knownNil c171
theorem x172 : Dead s172 := closePlan 1 p172 knownNil c172
theorem x173 : Dead s173 := closePlan 2 p173 (prepend x166 (prepend x168 (prepend x169 (prepend x170 (prepend x171 (prepend x172 knownNil)))))) c173
theorem x174 : Dead s174 := closePlan 1 p174 knownNil c174
theorem x175 : Dead s175 := closePlan 2 p175 (prepend x174 knownNil) c175
theorem x176 : Dead s176 := closePlan 2 p176 knownNil c176
theorem x177 : Dead s177 := closePlan 2 p177 (prepend x176 knownNil) c177
theorem x178 : Dead s178 := closePlan 1 p178 knownNil c178
theorem x179 : Dead s179 := closePlan 2 p179 (prepend x178 knownNil) c179
theorem x180 : Dead s180 := closePlan 2 p180 knownNil c180
theorem x181 : Dead s181 := closePlan 1 p181 knownNil c181
theorem x182 : Dead s182 := closePlan 2 p182 (prepend x173 (prepend x175 (prepend x177 (prepend x179 (prepend x180 (prepend x181 knownNil)))))) c182
theorem x183 : Dead s183 := closePlan 1 p183 knownNil c183
theorem x184 : Dead s184 := closePlan 1 p184 knownNil c184
theorem x185 : Dead s185 := closePlan 1 p185 knownNil c185
theorem x186 : Dead s186 := closePlan 2 p186 (prepend x183 (prepend x184 (prepend x185 knownNil))) c186
theorem x187 : Dead s187 := closePlan 2 p187 knownNil c187
theorem x188 : Dead s188 := closePlan 2 p188 (prepend x187 knownNil) c188
theorem x189 : Dead s189 := closePlan 3 p189 knownNil c189
theorem x190 : Dead s190 := closePlan 2 p190 knownNil c190
theorem x191 : Dead s191 := closePlan 2 p191 (prepend x164 (prepend x182 (prepend x186 (prepend x188 (prepend x189 (prepend x190 knownNil)))))) c191
theorem x192 : Dead s192 := closePlan 1 p192 knownNil c192
theorem x193 : Dead s193 := closePlan 1 p193 knownNil c193
theorem x194 : Dead s194 := closePlan 3 p194 (prepend x191 (prepend x192 (prepend x193 knownNil))) c194
theorem x195 : Dead s195 := closePlan 2 p195 knownNil c195
theorem x196 : Dead s196 := closePlan 2 p196 (prepend x195 knownNil) c196
theorem x197 : Dead s197 := closePlan 2 p197 (prepend x196 knownNil) c197
theorem x198 : Dead s198 := closePlan 3 p198 (prepend x197 knownNil) c198
theorem x199 : Dead s199 := closePlan 3 p199 knownNil c199
theorem x200 : Dead s200 := closePlan 2 p200 (prepend x199 knownNil) c200
theorem x201 : Dead s201 := closePlan 3 p201 knownNil c201
theorem x202 : Dead s202 := closePlan 4 p202 knownNil c202
theorem x203 : Dead s203 := closePlan 3 p203 (prepend x194 (prepend x198 (prepend x200 (prepend x201 (prepend x202 knownNil))))) c203
theorem x204 : Dead s204 := closePlan 2 p204 knownNil c204
theorem x205 : Dead s205 := closePlan 2 p205 (prepend x204 knownNil) c205
theorem x206 : Dead s206 := closePlan 2 p206 knownNil c206
theorem x207 : Dead s207 := closePlan 2 p207 (prepend x205 (prepend x206 knownNil)) c207
theorem x208 : Dead s208 := closePlan 2 p208 (prepend x207 knownNil) c208
theorem x209 : Dead s209 := closePlan 2 p209 (prepend x208 knownNil) c209
theorem x210 : Dead s210 := closePlan 2 p210 (prepend x209 knownNil) c210
theorem x211 : Dead s211 := closePlan 2 p211 (prepend x210 knownNil) c211
theorem x212 : Dead s212 := closePlan 3 p212 (prepend x211 knownNil) c212
theorem x213 : Dead s213 := closePlan 2 p213 (prepend x212 knownNil) c213
theorem x214 : Dead s214 := closePlan 2 p214 knownNil c214
theorem x215 : Dead s215 := closePlan 2 p215 (prepend x214 knownNil) c215
theorem x216 : Dead s216 := closePlan 3 p216 (prepend x215 knownNil) c216
theorem x217 : Dead s217 := closePlan 2 p217 (prepend x216 knownNil) c217
theorem x218 : Dead s218 := closePlan 4 p218 (prepend x217 knownNil) c218
theorem x219 : Dead s219 := closePlan 3 p219 (prepend x213 (prepend x218 knownNil)) c219
theorem x220 : Dead s220 := closePlan 1 p220 knownNil c220
theorem x221 : Dead s221 := closePlan 1 p221 knownNil c221
theorem x222 : Dead s222 := closePlan 2 p222 (prepend x220 (prepend x221 knownNil)) c222
theorem x223 : Dead s223 := closePlan 1 p223 knownNil c223
theorem x224 : Dead s224 := closePlan 1 p224 knownNil c224
theorem x225 : Dead s225 := closePlan 2 p225 (prepend x223 (prepend x224 knownNil)) c225
theorem x226 : Dead s226 := closePlan 1 p226 knownNil c226
theorem x227 : Dead s227 := closePlan 1 p227 knownNil c227
theorem x228 : Dead s228 := closePlan 1 p228 knownNil c228
theorem x229 : Dead s229 := closePlan 1 p229 knownNil c229
theorem x230 : Dead s230 := closePlan 2 p230 (prepend x222 (prepend x225 (prepend x226 (prepend x227 (prepend x228 (prepend x229 knownNil)))))) c230
theorem x231 : Dead s231 := closePlan 3 p231 knownNil c231
theorem x232 : Dead s232 := closePlan 3 p232 (prepend x231 knownNil) c232
theorem x233 : Dead s233 := closePlan 3 p233 knownNil c233
theorem x234 : Dead s234 := closePlan 4 p234 (prepend x219 (prepend x230 (prepend x232 (prepend x233 knownNil)))) c234
theorem x235 : Dead s235 := closePlan 2 p235 knownNil c235
theorem x236 : Dead s236 := closePlan 2 p236 (prepend x235 knownNil) c236
theorem x237 : Dead s237 := closePlan 2 p237 knownNil c237
theorem x238 : Dead s238 := closePlan 3 p238 (prepend x236 (prepend x237 knownNil)) c238
theorem x239 : Dead s239 := closePlan 2 p239 knownNil c239
theorem x240 : Dead s240 := closePlan 2 p240 (prepend x239 knownNil) c240
theorem x241 : Dead s241 := closePlan 3 p241 (prepend x240 knownNil) c241
theorem x242 : Dead s242 := closePlan 2 p242 (prepend x241 knownNil) c242
theorem x243 : Dead s243 := closePlan 2 p243 (prepend x242 knownNil) c243
theorem x244 : Dead s244 := closePlan 2 p244 (prepend x243 knownNil) c244
theorem x245 : Dead s245 := closePlan 3 p245 (prepend x238 (prepend x244 knownNil)) c245
theorem x246 : Dead s246 := closePlan 1 p246 knownNil c246
theorem x247 : Dead s247 := closePlan 1 p247 knownNil c247
theorem x248 : Dead s248 := closePlan 2 p248 (prepend x246 (prepend x247 knownNil)) c248
theorem x249 : Dead s249 := closePlan 4 p249 knownNil c249
theorem x250 : Dead s250 := closePlan 4 p250 knownNil c250
theorem x251 : Dead s251 := closePlan 3 p251 (prepend x245 (prepend x248 (prepend x249 (prepend x250 knownNil)))) c251
theorem x252 : Dead s252 := closePlan 1 p252 knownNil c252
theorem x253 : Dead s253 := closePlan 1 p253 knownNil c253
theorem x254 : Dead s254 := closePlan 1 p254 knownNil c254
theorem x255 : Dead s255 := closePlan 1 p255 knownNil c255
theorem x256 : Dead s256 := closePlan 1 p256 knownNil c256
theorem x257 : Dead s257 := closePlan 1 p257 knownNil c257
theorem x258 : Dead s258 := closePlan 1 p258 knownNil c258
theorem x259 : Dead s259 := closePlan 1 p259 knownNil c259
theorem x260 : Dead s260 := closePlan 1 p260 knownNil c260
theorem x261 : Dead s261 := closePlan 2 p261 (prepend x252 (prepend x253 (prepend x254 (prepend x255 (prepend x256 (prepend x257 (prepend x258 (prepend x259 (prepend x260 knownNil))))))))) c261
theorem x262 : Dead s262 := closePlan 2 p262 (prepend x136 (prepend x203 (prepend x234 (prepend x251 (prepend x261 knownNil))))) c262
theorem x263 : Dead s263 := closePlan 2 p263 knownNil c263
theorem frontier2 : Known [] := knownNil
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route2 : ElevenQ53Quarter.route [] 48 ⟨[37,31,53],[2],140609583,28,54⟩ [(6121,true),(16381,true)] = true := by decide +kernel
theorem close2 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,true),(16381,true)] R) : False :=
  ElevenQ53Quarter.route_sound ha [] (fun n hn U => frontier2 n hn ha U) 48 r sat route2
theorem frontier11 : Known [s6,s12,s262,s263] := (prepend x6 (prepend x12 (prepend x262 (prepend x263 knownNil))))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route11 : ElevenQ53Quarter.route [s6,s12,s262,s263] 48 ⟨[37,31,53],[1,1],140609583,28,54⟩ [(6121,true),(16381,true)] = true := by decide +kernel
theorem close11 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,true),(16381,true)] R) : False :=
  ElevenQ53Quarter.route_sound ha [s6,s12,s262,s263] (fun n hn U => frontier11 n hn ha U) 48 r sat route11

end OMA.ElevenQ53Window

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H1 := by
  intro a R ha prime balance unused budget first second
  have sat : OMA.ElevenQ53Quarter.Honors [(6121,true),(16381,true)] R := by
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · simp [first]
    · simp [second]
  obtain one | two := OMA.ElevenQ53Window.q53_realizes ha prime balance unused budget
  · exact OMA.ElevenQ53Window.close2 ha R one sat
  · exact OMA.ElevenQ53Window.close11 ha R two sat
