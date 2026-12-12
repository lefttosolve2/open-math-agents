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
def Pa : ℕ := 2147483647
def Pb : ℕ := 524287
def Pc : ℕ := 131071
def Pd : ℕ := 16777183
def Pe : ℕ := 1048573
def Pf : ℕ := 4194271
def Pg : ℕ := 33554167
def Ph : ℕ := 1728511
def Pi : ℕ := 67108351
def Pj : ℕ := 1048447
def Pk : ℕ := 33548287
def Pl : ℕ := 1531
def Pm : ℕ := 9343
def Pn : ℕ := 127
def Po : ℕ := 55312351
def Pp : ℕ := 211
def Pq : ℕ := 3210739711
def Pr : ℕ := 536866807
def Ps : ℕ := 16381
def Pt : ℕ := 3135487
def Pu : ℕ := 25083391
def Pv : ℕ := 63926143
def Pw : ℕ := 149503
def Px : ℕ := 306151423
def Py : ℕ := 8191
def Pz : ℕ := 499423
def PA : ℕ := 195967
def PB : ℕ := 1073733343
def PC : ℕ := 442498807
def PD : ℕ := 48991
def PE : ℕ := 262111
def PF : ℕ := 524221
def PG : ℕ := 53593
def PH : ℕ := 1769996287
def PI : ℕ := 31231
def PJ : ℕ := 3995647
def PK : ℕ := 2147477503
def PL : ℕ := 18541
def PM : ℕ := 33292033
def PN : ℕ := 249727
def PO : ℕ := 151887871
def PP : ℕ := 2096893
def PQ : ℕ := 4261412863
def PR : ℕ := 191
def PS : ℕ := 100335583
def PT : ℕ := 802668511
def PU : ℕ := 1951
def PV : ℕ := 303775741
def PW : ℕ := 21969923341
def PX : ℕ := 38273023
def PY : ℕ := 151895047
def PZ : ℕ := 25685917687
def Paa : ℕ := 15607
def Pab : ℕ := 13567
def Pac : ℕ := 1572607
def Pad : ℕ := 8182546303
def Pae : ℕ := 607551487
def Paf : ℕ := 25161727
def Pag : ℕ := 6143
def Pah : ℕ := 102743670751
def Pai : ℕ := 2373247
def Paj : ℕ := 9492991
def Pak : ℕ := 1224734431
def Pal : ℕ := 4746493
def Pam : ℕ := 2430205951
def Pan : ℕ := 499711
def Pao : ℕ := 16366174207
def Pap : ℕ := 2430205927
def Paq : ℕ := 7995391
def Par : ℕ := 511442941
def Pas : ℕ := 255721471
def Pat : ℕ := 127860223
def Pau : ℕ := 199102471
def Pav : ℕ := 15583
def Paw : ℕ := 99356671
def Pax : ℕ := 4860411901
def Pay : ℕ := 511705021
def Paz : ℕ := 28098166783
def PaA : ℕ := 109758463
def PaB : ℕ := 382517287
def PaC : ℕ := 607576063
def PaD : ℕ := 51371835391
def PaE : ℕ := 100646911
def PaF : ℕ := 255852511
def PaG : ℕ := 24571
def PaH : ℕ := 2045763583
def PaI : ℕ := 20287
def PaJ : ℕ := 137437872127
def PaK : ℕ := 524288
def PaL : ℕ := 74167
def PaM : ℕ := 4091543551
def PaN : ℕ := 100323367
def PaO : ℕ := 3061
def PaP : ℕ := 786431
def PaQ : ℕ := 3293287
def PaR : ℕ := 1523
def PaS : ℕ := 607551103
def PaT : ℕ := 3587711
def PaU : ℕ := 388111
def PaV : ℕ := 102743670781
def PaW : ℕ := 68718952447
def PaX : ℕ := 648191
def PaY : ℕ := 7079929447
def PaZ : ℕ := 3391
def Pba : ℕ := 7928863
def Pbb : ℕ := 2147483648
def Pbc : ℕ := 896927
def Pbd : ℕ := 2996537
def Pbe : ℕ := 442444633
def Pbf : ℕ := 661587967
def Pbg : ℕ := 100663097
def Pbh : ℕ := 24952831
def Pbi : ℕ := 23895847
def Pbj : ℕ := 32732348413
def Pbk : ℕ := 1023410041
def Pbl : ℕ := 8522760703
def Pbm : ℕ := 776221
def Pbn : ℕ := 113278896487
def Pbo : ℕ := 780287
def Pbp : ℕ := 3587707
def Pbq : ℕ := 16777184
def Pbr : ℕ := 63963007
def Pbs : ℕ := 66572383
def Pbt : ℕ := 41460751
def Pbu : ℕ := 20674201
def Pbv : ℕ := 1836806143
def Pbw : ℕ := 3053769343
def Pbx : ℕ := 12882804607
def Pby : ℕ := 114806623
def Pbz : ℕ := 1736191
def PbA : ℕ := 261858787327
def PbB : ℕ := 587863
def PbC : ℕ := 47791693
def PbD : ℕ := 906237575167
def PbE : ℕ := 18371
def PbF : ℕ := 223087
def PbG : ℕ := 131072
def PbH : ℕ := 9720307711
def PbI : ℕ := 8588877823
def PbJ : ℕ := 2147205121
def PbK : ℕ := 398204941
def PbL : ℕ := 4294148101
def PbM : ℕ := 42472996861
def PbN : ℕ := 99551743
def PbO : ℕ := 12882796543
def PbP : ℕ := 16777182
def PbQ : ℕ := 49141
def PbR : ℕ := 155533180927
def PbS : ℕ := 6291437
def PbT : ℕ := 150478927
def PbU : ℕ := 111116287
def PbV : ℕ := 125193247
def PbW : ℕ := 11986147
def PbX : ℕ := 3210739712
def PbY : ℕ := 75251711
def PbZ : ℕ := 4702903
def Pca : ℕ := 2592763
def Pcb : ℕ := 95629321
def Pcc : ℕ := 111128671
def Pcd : ℕ := 906238099033
def Pce : ℕ := 226559393791
def Pcf : ℕ := 169366418761
def Pcg : ℕ := 600050953
def Pch : ℕ := 2130434143
def Pci : ℕ := 2351603
def Pcj : ℕ := 3145721
def Pck : ℕ := 25685392351
def Pcl : ℕ := 12842857801
def Pcm : ℕ := 38883294847
def Pcn : ℕ := 2697035300863
def Pco : ℕ := 33554168
def Pcp : ℕ := 25083392
def Pcq : ℕ := 67108352
def Pcr : ℕ := 47788633
def Pcs : ℕ := 222232573
def Pct : ℕ := 1048574
def Pcu : ℕ := 1175807
def Pcv : ℕ := 911343847
def Pcw : ℕ := 73483
def Pcx : ℕ := 130929393631
def Pcy : ℕ := 102741573631
def Pcz : ℕ := 15493
def PcA : ℕ := 311066329087
def PcB : ℕ := 1516331527
def PcC : ℕ := 31545343
def PcD : ℕ := 15990781
def PcE : ℕ := 31981567
def PcF : ℕ := 63918661
def PcG : ℕ := 58135083007
def PcH : ℕ := 105384793
def PcI : ℕ := 102967
def PcJ : ℕ := 306151422
def PcK : ℕ := 393143
def PcL : ℕ := 2199006445566
def PcM : ℕ := 8182088191
def PcN : ℕ := 2030764543
def PcO : ℕ := 8522758417
def PcP : ℕ := 4260888607
def PcQ : ℕ := 4059577351
def PcR : ℕ := 1022757121
def PcS : ℕ := 8182546302
def PcT : ℕ := 5276567551
def PcU : ℕ := 4703207
def PcV : ℕ := 4194272
def PcW : ℕ := 1983103
def PcX : ℕ := 195071
def PcY : ℕ := 37619731
def PcZ : ℕ := 18238903
def Pda : ℕ := 20566591
def Pdb : ℕ := 102731128831
def Pdc : ℕ := 130913411071
def Pdd : ℕ := 410924515327
def Pde : ℕ := 33554166
def Pdf : ℕ := 786271
def Pdg : ℕ := 33292032
def Pdh : ℕ := 18812921
def Pdi : ℕ := 532610821
def Pdj : ℕ := 796413697
def Pdk : ℕ := 255852512
def Pdl : ℕ := 56632643071
def Pdm : ℕ := 56629477381
def Pdn : ℕ := 28314755071
def Pdo : ℕ := 4898937727
def Pdp : ℕ := 4261412864
def Pdq : ℕ := 1686163033
def Pdr : ℕ := 1585222381
def Pds : ℕ := 10368961
def Pdt : ℕ := 11828237
def Pdu : ℕ := 2002914967
def Pdv : ℕ := 2147483646
def Pdw : ℕ := 3221219327
def Pdx : ℕ := 1047435149311
def Pdy : ℕ := 6575582388223
def Pdz : ℕ := 1244037484567
def PdA : ℕ := 9954123579391
def PdB : ℕ := 155524923391
def PdC : ℕ := 612228103
def PdD : ℕ := 511705022
def PdE : ℕ := 252361063
def PdF : ℕ := 149340200263
def PdG : ℕ := 261858787261
def PdH : ℕ := 398204940
def PdI : ℕ := 215814662143
def PdJ : ℕ := 442498806
def PdK : ℕ := 536866806
def PdL : ℕ := 805304831
def PdM : ℕ := 201325001
def PdN : ℕ := 29388898303
def PdO : ℕ := 16366108543
def PdP : ℕ := 23341812121
def PdQ : ℕ := 38883294846
def PdR : ℕ := 12884877307
def Ka : List ℕ := [Ph,Pai,Pf,Pal,Paj]
def Kb : List ℕ := [PbZ,Pr,PH,PK,PdB,PbA,549686607871]
def Kc : List ℕ := [Pc,Pb,Ph,PO,Pa,Pad,Pbx,Pck]
def Kd : List ℕ := [Pl,Py,PG,Pf,Pd,PX,PaE,Pa,Pao]
def Ke : List ℕ := [PaL,PA,PP,PC,Par,PB,Pa,Pbx]
def Kf : List ℕ := [Pag,Py,Pt,Pi,Pa,Pdo,Paz,Pbj]
def Kg : List ℕ := [PN,PE,PF,Pb,Pj]
def Kh : List ℕ := [Py,PG,Pf,Pd,PX,Pq,Pbx,Pao]
def Ki : List ℕ := [Pn,Pp,Pz,PF,Pt,Pg,Pby,PK,Pa]
def Kj : List ℕ := [Pn,Pe,Pk,PS,165935101,Pas,Px,Pr]
def Kk : List ℕ := [Py,PG,Pf,Pd,PX,PaE,Pq,Pao]
def Kl : List ℕ := [Pn,Pw,PA,Pj,Pe,Pac,Po,Pi,Pat]
def Km : List ℕ := [73,Pag,Py,PG,Pd,Pg,Par,Pa,Pq]
def Kn : List ℕ := [Pl,PU,Py,PG,Pf,Pd,PX,PaE,Pa]
def Ko : List ℕ := [Pp,Pz,Pe,Pt,Pg,Pby,Pch,Pa]
def Kp : List ℕ := [Pcw,Pk,PC,Pr,Pa,Pap,PaM]
def Kq : List ℕ := [Pn,Pw,PA,PN,Pj,Pe,Pac,Po,Pi]
def Kr : List ℕ := [Pd,Paf,PX,Pat,PC,Pdi,PT]
def Ks : List ℕ := [PG,Pf,Pd,PX,Pq,PcM,Pbx]
def Kt : List ℕ := [Pag,PL,Pb,Ph,Pv,Pr,PT,Pa]
def Ku : List ℕ := [PcX,Pe,Ph,PP,Pt,Pf,Pv,Px]
def Kv : List ℕ := [PU,Py,PG,Pf,Pd,PX,Pq,Pbx]
def Kw : List ℕ := [Pp,PD,Pc,Pb,Pac,Pa,Pam,Pad]
def Kx : List ℕ := [PG,Pf,Pd,PX,PaE,Pq,PcM]
def Ky : List ℕ := [PL,PD,Pc,Pb,Paf,Po,Pv,Pa]
def Kz : List ℕ := [PU,Pag,PG,Pf,Pd,PX,PaN,Pa]
def KA : List ℕ := [Pn,Pp,Pw,PA,PF,Pe,PJ,Pf,PaE]
def KB : List ℕ := [Pw,PA,PF,Ph,3120643,PJ,Pd,Pg]
def KC : List ℕ := [Pn,Pc,Pw,PA,PF,Pb,Pac,Ph,PJ]
def KD : List ℕ := [Pn,PU,Pw,PA,PF,Pb,Pac,Pf,Po]
def KE : List ℕ := [Py,PG,Pd,Pg,Par,Pbv,Pq]
def KF : List ℕ := [Pn,PU,Pw,PA,PF,Pb,Pac,Ph,Pf]
def KG : List ℕ := [Pn,Pw,PA,PE,Pac,Po,Pi,Pat]
def KH : List ℕ := [Pm,PcX,Pz,Pe,PP,Pt,Pf,PC]
def KI : List ℕ := [73,Pb,Paf,PaN,PaA,Par,PB]
def KJ : List ℕ := [73,Pb,Paf,PaN,PaA,Pas,PB]
def KK : List ℕ := [PN,PE,PF,Pb,Pj,Pe,Pac,Ph]
def KL : List ℕ := [Py,PG,Pb,Pt,Pi,Pbv,Pcx]
def KM : List ℕ := [Py,Pb,Pg,PcY,PX,PaA,Pas]
def KN : List ℕ := [Pn,Pp,Pag,Pw,PA,PF,Pe,PJ,Pg]
def KO : List ℕ := [Pn,Pp,Pz,PF,Pe,Pt,Pby,PB]
def KP : List ℕ := [73,Pb,Paf,Pg,PaN,PaA,Par]
def KQ : List ℕ := [Pn,Pp,Pag,Pw,PA,PF,Pe,PJ,Pf]
def KR : List ℕ := [Pp,Pw,PA,PF,Pe,PJ,Pf,49930303]
def KS : List ℕ := [Pn,Pw,PA,PN,PE,Pac,Po,Pi]
def KT : List ℕ := [PaL,Pb,Pac,Ph,Pg,PaN,Pat]
def KU : List ℕ := [Pn,Pp,Py,PJ,Pbv,Pcy,PaJ]
def KV : List ℕ := [Pn,Pac,PP,Pd,PcC,Pat,PT]
def KW : List ℕ := [Pl,Py,PaL,PN,Pb,Pac,Pg,PC]
def KX : List ℕ := [PD,PJ,Pf,Pa,38880645631,PbM]
def KY : List ℕ := [Pp,PJ,Pf,Pbv,Pcy,136348565503]
def KZ : List ℕ := [Pn,Pac,PP,Pd,Pu,PcC,Pat]
def Kaa : List ℕ := [Pp,Pl,PaL,Pc,PN,PP,Pd,PaE]
def Kab : List ℕ := [Pl,Py,PaL,PN,Pb,Pac,Pg,Po]
def Kac : List ℕ := [Pn,Pp,PA,Pj,Pe,Pbp,Pf,Pv]
def Kad : List ℕ := [Pl,PU,Py,PG,Pb,Paf,Pg,PX]
def Kae : List ℕ := [Pp,Pb,PbB,Pj,PM,Pat,Px]
def Kaf : List ℕ := [PbB,Pe,PM,Pat,PdC,PH]
def Kag : List ℕ := [73,Pl,Pag,Py,PG,Pd,Par,PB]
def Kah : List ℕ := [73,Py,PG,Pd,Pg,PbT,Pao]
def Kai : List ℕ := [Pp,PaL,Pc,PP,Pd,Pat,PbT]
def Kaj : List ℕ := [Pp,Pl,Pag,PaL,Pc,PP,Pd,Pat]
def Kak : List ℕ := [Pp,Pl,Pag,PaL,PN,PP,Pd,Pi]
def Kal : List ℕ := [Pp,Py,PbB,Pe,PM,Pat,Px]
def Kam : List ℕ := [Pl,Ps,Pz,Pb,28703743,Pg,PaA]
def Kan : List ℕ := [Pp,Pc,PF,Pe,Pal,Pv,300990463]
def Kao : List ℕ := [Pz,Pb,Pk,Pg,PaA,171661843]
def Kap : List ℕ := [Pn,Pp,Pe,1175743,Pk,Pg,291663583]
def Kaq : List ℕ := [Pn,Pp,PU,Pm,PE,Pe,PbZ,Pr]
def Kar : List ℕ := [Pl,28031,PG,Pb,Pk,Pg,Pv]
def Kas : List ℕ := [Pp,Pl,PL,Pb,PbW,Pk,Pg]
def Kat : List ℕ := [Pl,Ps,28031,PG,Pf,Pd,Pv]
def Kau : List ℕ := [Pp,PbE,Pz,PF,Pe,Pal,Pi]
def Kav : List ℕ := [73,Pl,Pag,Py,PG,Pc,PJ,Pd]
def Kaw : List ℕ := [Pci,Pbd,Pcj,PaT,Pf,PcU]
def Kax : List ℕ := [Pp,PbB,Pe,PM,Pat,PdC]
def Kay : List ℕ := [Pm,Pb,PbB,PM,Pat,Pbe]
def Kaz : List ℕ := [Pp,Pe,9114487,Pk,Pg,298638721]
def KaA : List ℕ := [73,PU,Py,PG,Pd,Pg,PbT]
def KaB : List ℕ := [Pp,Pl,Ps,PL,Pf,PbW,Pd]
def KaC : List ℕ := [73,Pl,PU,Pag,Py,PG,Pf,Pd]
def KaD : List ℕ := [73,PU,Pag,Py,PG,Pc,Pb,Pt]
def KaE : List ℕ := [73,Pl,Pag,Py,PG,Pc,Pb,PJ]
def KaF : List ℕ := [Pn,Pp,PU,Pm,Pc,PE,Pb,PbB]
def KaG : List ℕ := [Pn,Pp,Py,Pm,Pc,PN,Pb,PbB]
def KaH : List ℕ := [Pp,Ps,PL,Pc,Pb,Pbd,Pt]
def KaI : List ℕ := [Pp,Ps,Pcw,Par,Pr,PaS]
def KaJ : List ℕ := [Pp,PL,PD,Pc,Pz,Pb,Pac]
def KaK : List ℕ := [Pn,Pp,PU,Pm,Pcw,Pc,PF,Pb]
def KaL : List ℕ := [Pn,Pp,Py,Pm,Pcw,Pc,PN,Pb]
def KaM : List ℕ := [Pn,Pp,PU,Pm,Pcw,Pc,PE,Pb]
def KaN : List ℕ := [Pp,Pl,Ps,PL,Pb,Pf,PbW]
def KaO : List ℕ := [73,Pl,PU,Pag,Py,PG,Pb,Pf]
def KaP : List ℕ := [Pn,Pp,PU,Pag,Py,Pc,Pw,PA]
def KaQ : List ℕ := [PU,Pm,PaG,Pd,Po,Pdj]
def KaR : List ℕ := [Py,Pm,PbB,Pe,PM,PcH]
def KaS : List ℕ := [Pn,Pp,PU,Py,Pm,Pc,Pb,PbB]
def KaT : List ℕ := [73,Pl,PU,Pag,Py,PG,Pc,Pb]
def KaU : List ℕ := [73,Pn,Pp,Pag,Py,PD,PJ,Pf]
def KaV : List ℕ := [Pn,Pp,Pl,PU,Pag,Py,Pc,Pw]
def KaW : List ℕ := [Pp,Pag,PL,PD,Pc,Pz,Pb]
def KaX : List ℕ := [PU,Py,Pm,PbE,PG,Pc,Pb]
def KaY : List ℕ := [Pn,Pp,Pm,PN,PF,Pb,PbB]
def KaZ : List ℕ := [73,Pn,Pp,PU,Pag,Py,Pc,PA]
def Kba : List ℕ := [Pj,Pe,Ph,PP,Pf]
def Kbb : List ℕ := [Pn,Pp,Pm,Pcw,Pc,PN,PE]
def Kbc : List ℕ := [Pp,PU,Pag,Py,PaL,Pc,PA]
def Kbd : List ℕ := [Pn,Pp,PU,Pm,Pc,PF,PbB]
def Kbe : List ℕ := [Pn,Pp,Py,Pm,Pc,PN,PbB]
def Kbf : List ℕ := [Pm,PbE,PG,PN,PE,Pb]
def Kbg : List ℕ := [Pp,Pl,PU,Pag,Py,PaL,Pc]
def Kbh : List ℕ := [PA,PN,Pb,Pe,Pt]
def Kbi : List ℕ := [PA,PN,Pb,Pe,Ph]
def Kbj : List ℕ := [73,Pl,PU,Pag,Py,PG,Pc]
def Kbk : List ℕ := [Py,Pm,PbE,PG,PN,Pb]
def Kbl : List ℕ := [PU,Pm,PbE,PG,PF,Pb]
def Kbm : List ℕ := [PU,Py,Pm,PbE,PG,Pc]
def Kbn : List ℕ := [Pp,Py,Paa,PbE,PL,Pc]
def Kbo : List ℕ := [Pp,PU,Ps,PL,Pcw,Pc]
def Kbp : List ℕ := [Pl,PU,Pag,Py,PG,Pw]
def Kbq : List ℕ := [Pp,PU,Pag,Py,PaL,PA]
def Kbr : List ℕ := [73,Pn,Pp,PU,Pag,Py,PD]
def Kbs : List ℕ := [61,Pn,Pp,PaO,Pag,Pm,Ps]
def Kbt : List ℕ := [73,PU,Pag,Py,PG,PA]
def Kbu : List ℕ := [73,Pn,Pp,Pl,PU,Pag,Py]
def Kbv : List ℕ := [Pm,PbE,PG,PN,PF]
def Kbw : List ℕ := [PL,PG,Pcw,PaL,Pc]
def Kbx : List ℕ := [Pn,PaO,Py,Pm,PaG,51481]
def Kby : List ℕ := [61,Pn,Pp,PaO,Pag,Py,Pm]
def Kbz : List ℕ := [Pp,Pl,PU,Pag,Py,PaL]
def KbA : List ℕ := [Pp,PaO,Pag,Py,Pm,Pcz]
def KbB : List ℕ := [73,Pl,PU,Pag,Py,PG]
def KbC : List ℕ := [Pn,Pp,Pl,PU,Pm,PaG]
def KbD : List ℕ := [73,Pn,Pp,Paa,PaG,PD]
def KbE : List ℕ := [Pn,Pp,PU,Pag,Pm,PD]
def KbF : List ℕ := [73,Pn,Pp,Paa,PD,PbQ]
def KbG : List ℕ := [61,Pp,PaO,Pag,Ps,PL]
def KbH : List ℕ := [73,Pn,Pp,Pl,Paa,PaG]
def KbI : List ℕ := [Pn,Pp,Pl,PU,Pag,Pm]
def KbJ : List ℕ := [73,Pn,Pp,Pl,Paa,PbQ]
def KbK : List ℕ := [73,Pn,Pp,PU,PD,PbQ]
def s0 : Node := (n0 [53,61,73,PaO,PaU] 57 388112)
def p0 : Plan := .next 6 [(Pan,.tail 3),(Pb,.next 1 [(3104887,.next 5 [(5975071,.tail 3),(6209773,.tail 5),(Paq,.tail 3)])]),(569983,.tail 2),(648931,.tail 6),(Pbm,.tail 3)]
def s1 : Node := (n0 [61,73,PR,PaO,430783] 59 430784)
def p1 : Plan := .next 2 [(Pan,.tail 2),(Pb,.next 6 [(892351,.tail 2),(Pe,.tail 6)]),(569983,.tail 2)]
def s2 : Node := (n0 [53,73,Pn,PR,PaO,Pan] 66 499712)
def p2 : Plan := .tail 7
def s3 : Node := (n0 [53,61,73,Pn,PR,PaO,Pb] 72 PaK)
def p3 : Plan := .next 6 [(569983,.tail 3),(648931,.tail 6),(892351,.tail 3),(990463,.tail 3),(Pe,.tail 3),(1642363,.tail 2),(1965451,.tail 2)]
def s4 : Node := (n0 [61,73,Pn,PR,Pl,27127] 61 27128)
def p4 : Plan := .tail 5
def s5 : Node := (n0 [73,Pl,PI,Pbz,Pd,198712831] 113 198712832)
def p5 : Plan := .tail 7
def s6 : Node := (n0 [73,Pl,PI,PaU,Pbz,Pd] 104 Pbq)
def p6 : Plan := .next 5 [(Pcb,.tail 3),(198712831,.exit),(222232447,.tail 5),(226656823,.tail 3),(PaB,.tail 2)]
def s7 : Node := (n0 [73,Pl,PI,PaU,Pb,Pbz] 99 1736192)
def p7 : Plan := .next 8 [(Pd,.exit),(PcZ,.tail 8),(PX,.tail 2)]
def s8 : Node := (n0 [73,Pl,PaZ,PI,PaU,Pb] 90 PaK)
def p8 : Plan := .next 6 [(Pbz,.exit),(1980343,.tail 2),(3104887,.tail 6),(Pt,.tail 3)]
def s9 : Node := (n0 [73,Pl,PaZ,PI,PaU] 71 388112)
def p9 : Plan := .next 4 [(Pb,.exit),(Pbm,.tail 4),(Pbz,.tail 3)]
def s10 : Node := (n0 [73,Pn,PR,PaZ,PI,PA] 74 195968)
def p10 : Plan := .next 5 [(PX,.tail 5),(57110527,.tail 4),(Paw,.tail 4),(PbU,.tail 4)]
def s11 : Node := (n0 [73,Pn,PR,Pl,PaZ,PI] 67 31232)
def p11 : Plan := .next 5 [(PA,.exit),(PbF,.tail 3),(PaU,.exit),(Pb,.tail 5)]
def s12 : Node := (n0 [Pn,PR,Pw,Pd,Pu,Pcs,Pay,PB] 176 1073733344)
def p12 : Plan := .tail 6
def s13 : Node := (n0 [Pn,PR,Pw,Pd,Pu,Pg,Pcs,Pbk] 172 1023410042)
def p13 : Plan := .tail 5
def s14 : Node := (n0 [Pn,PR,Pw,Pd,Pu,Pg,Pcs,Pay] 171 PdD)
def p14 : Plan := .next 2 [(Pbk,.exit),(PB,.exit),(Pa,.tail 2)]
def s15 : Node := (n0 [Pn,PR,Pw,Pd,Pu,Pg,Pcs,PaF] 170 Pdk)
def p15 : Plan := .next 7 [(Pay,.exit),(PT,.tail 7),(PB,.tail 2)]
def s16 : Node := (n0 [Pn,PR,Pw,Paq,Pd,Pu,Pg,Pcs] 165 222232574)
def p16 : Plan := .next 2 [(PaF,.exit),(PT,.tail 2)]
def s17 : Node := (n0 [Pn,PR,Pw,Paq,Pd,Pu,Pg,PbU] 164 111116288)
def p17 : Plan := .next 6 [(PY,.tail 4),(Pcs,.exit),(PaF,.tail 6)]
def s18 : Node := (n0 [PaZ,Pw,Pd,Pu,Pg,Paw,PaF] 166 Pdk)
def p18 : Plan := .next 4 [(Pay,.next 8 [(PT,.tail 8),(Pbk,.tail 4),(PB,.tail 3),(1777860607,.tail 2)]),(PT,.tail 4),(PB,.tail 2)]
def s19 : Node := (n0 [PaZ,Pw,Paq,Pd,Pu,Pg,Paw] 161 99356672)
def p19 : Plan := .next 6 [(PbU,.tail 6),(PaF,.exit)]
def s20 : Node := (n0 [Pn,PR,PaZ,Pw,Paq,Pd,Pu,Pg] 149 Pco)
def p20 : Plan := .next 7 [(Paw,.exit),(PbU,.exit),(PY,.tail 7),(PaF,.tail 3)]
def s21 : Node := (n0 [Pn,PR,PaZ,Pw,Pf,Paq,Pd,Pu] 146 Pcp)
def p21 : Plan := .next 3 [(Pg,.exit),(Paw,.tail 3),(PbU,.tail 3)]
def s22 : Node := (n0 [Pn,PR,PaZ,PD,Pw,Pf,Paq,Pd] 137 Pbq)
def p22 : Plan := .next 9 [(Pu,.exit),(Pg,.tail 9),(37429123,.tail 3)]
def s23 : Node := (n0 [Pn,PR,Pw,Pb,PcD,Pu,Pg,PbU] 160 111116288)
def p23 : Plan := .next 5 [(PY,.tail 3),(Pcs,.tail 5),(PT,.tail 2)]
def s24 : Node := (n0 [Pn,PR,PaZ,Pw,Pb,PcD,Pu,Pg] 145 Pco)
def p24 : Plan := .next 4 [(Paw,.tail 4),(PbU,.exit),(PY,.tail 2)]
def s25 : Node := (n0 [Pn,PR,PaZ,Pw,Pb,Pf,PcD,Pu] 142 Pcp)
def p25 : Plan := .next 3 [(Pg,.exit),(Paw,.tail 3),(PbU,.tail 2)]
def s26 : Node := (n0 [Pn,PR,PaZ,PD,Pw,Pf,PcD,Pd] 138 Pbq)
def p26 : Plan := .tail 5
def s27 : Node := (n0 [Pn,PR,PaZ,PD,Pw,Pb,Pf,PcD] 133 15990782)
def p27 : Plan := .next 5 [(Pd,.exit),(Pu,.exit),(Pg,.tail 5),(37429123,.tail 3)]
def s28 : Node := (n0 [Pn,PR,PaZ,PD,Pw,Pb,Pf,Paq] 132 7995392)
def p28 : Plan := .next 4 [(PcD,.exit),(Pd,.exit),(Pu,.tail 4),(Pg,.tail 2)]
def s29 : Node := (n0 [Pn,PR,PD,Pw,Pb,Pf,6619231] 120 6619232)
def p29 : Plan := .next 5 [(Pd,.tail 5),(Pu,.tail 4),(Pg,.tail 4),(37429123,.tail 2)]
def s30 : Node := (n0 [61,Pn,PR,PaZ,PD,Pw,Pb,Pf] 115 PcV)
def p30 : Plan := .next 3 [(6619231,.exit),(Paq,.exit),(Pd,.next 4 [(Pu,.tail 4),(26476927,.tail 3),(PcE,.tail 3),(Pg,.tail 3),(37429123,.tail 2)]),(Pu,.tail 3),(26476927,.tail 3),(PcE,.tail 3),(Pg,.tail 2)]
def s31 : Node := (n0 [61,Pn,PD,Pc,Pw,2590723,Pd] 117 Pbq)
def p31 : Plan := .next 7 [(Pu,.tail 7),(PcE,.tail 3),(PM,.tail 2),(63463423,.tail 2),(Pi,.tail 2)]
def s32 : Node := (n0 [61,Pn,PD,Pc,Pw,Pb,2590723] 112 2590724)
def p32 : Plan := .next 4 [(Paq,.tail 2),(Pd,.exit),(Pu,.tail 4),(PcE,.tail 2),(PM,.tail 2),(Pi,.tail 2)]
def s33 : Node := (n0 [61,Pn,PR,PaZ,PD,Pc,Pw,Pb] 110 PaK)
def p33 : Plan := .next 5 [(2590723,.exit),(Pf,.exit),(6619231,.tail 4),(Paq,.tail 5),(Pd,.tail 3)]
def s34 : Node := (n0 [61,Pn,PR,PaZ,PD,Pc,Pw] 91 149504)
def p34 : Plan := .next 1 [(Pan,.next 7 [(2590723,.tail 7),(Pf,.tail 5)]),(Pb,.exit)]
def s35 : Node := (n0 [Pn,Pbz,Pd,Pu,Pbr,114220543,Pr] 167 536866808)
def p35 : Plan := .tail 5
def s36 : Node := (n0 [Pn,Pbz,Pd,Pu,Pbr,Pi,114220543] 164 114220544)
def p36 : Plan := .next 6 [(Pr,.exit),(PT,.tail 6),(913764343,.tail 3),(2046816223,.tail 2)]
def s37 : Node := (n0 [Pn,PbF,Pbz,Pd,Pu,Pbr,Pi] 155 Pcq)
def p37 : Plan := .next 5 [(114220543,.exit),(127926013,.tail 5),(222232447,.tail 4)]
def s38 : Node := (n0 [Pn,Pc,PbF,Pbz,Pd,Pu,Pbr] 146 63963008)
def p38 : Plan := .next 6 [(Pi,.exit),(114220543,.tail 6),(127926013,.tail 2)]
def s39 : Node := (n0 [Pn,Pc,PbF,Pan,Pbz,Pd,Pu] 139 Pcp)
def p39 : Plan := .next 5 [(PM,.tail 5),(Pbr,.exit),(Pi,.tail 4)]
def s40 : Node := (n0 [Pn,PD,Pc,PbF,Pan,Pbz,Pd] 130 Pbq)
def p40 : Plan := .next 5 [(Pu,.exit),(PM,.tail 5),(Pbr,.tail 4)]
def s41 : Node := (n0 [Pn,PD,Pc,PbF,Pan,Pb,Pbz] 125 1736192)
def p41 : Plan := .next 5 [(Pd,.exit),(Pu,.tail 5)]
def s42 : Node := (n0 [Pn,PaZ,PD,Pc,PbF,Pan,Pb] 116 PaK)
def p42 : Plan := .next 1 [(Pbz,.exit)]
def s43 : Node := (n0 [Pn,PaZ,PD,Pc,PbF,Pan] 97 499712)
def p43 : Plan := .next 1 [(Pb,.exit)]
def s44 : Node := (n0 [61,Pn,PaZ,PD,Pc,PbF] 84 223088)
def p44 : Plan := .next 4 [(Pan,.exit),(Pb,.tail 4)]
def s45 : Node := (n0 [PaZ,Pan,Pbm,Pe,Pu,Pg,PX] 154 38273024)
def p45 : Plan := .next 3 [(Pbr,.next 6 [(99356287,.next 1 [(PbU,.next 6 [(127926013,.tail 6),(Pcs,.tail 3)])]),(PbU,.tail 6)]),(99356287,.tail 3)]
def s46 : Node := (n0 [73,PaZ,Pan,Pbm,Pe,Pu,Pg] 135 Pco)
def p46 : Plan := .next 4 [(PX,.exit),(Pbr,.tail 4)]
def s47 : Node := (n0 [73,PaZ,Pan,Pbm,Pe,Pf,Pu] 132 Pcp)
def p47 : Plan := .next 5 [(Pg,.exit),(PX,.tail 5),(Pbr,.tail 2)]
def s48 : Node := (n0 [73,PaZ,PD,Pan,Pbm,Pe,Pf] 123 PcV)
def p48 : Plan := .next 6 [(Pu,.exit),(Pg,.tail 6),(PX,.tail 2)]
def s49 : Node := (n0 [73,PaZ,PD,Pc,Pan,Pbm,Pe] 118 Pct)
def p49 : Plan := .next 1 [(Pf,.exit)]
def s50 : Node := (n0 [73,PaZ,PD,Pc,Pan,Pb,Pbm] 117 776222)
def p50 : Plan := .next 2 [(Pe,.exit),(Pbz,.tail 2),(1980343,.tail 2)]
def s51 : Node := (n0 [73,PaZ,PD,Pc,PaU,Pan,Pb] 116 PaK)
def p51 : Plan := .next 5 [(Pbm,.exit),(Pe,.tail 5),(Pbz,.tail 3),(1980343,.tail 2)]
def s52 : Node := (n0 [73,PaZ,PD,Pc,PaU,Pan] 97 499712)
def p52 : Plan := .next 2 [(Pb,.exit),(Pbm,.tail 2)]
def s53 : Node := (n0 [61,73,PaZ,PD,Pc,PaU] 84 388112)
def p53 : Plan := .next 2 [(Pan,.exit),(Pb,.next 3 [(569983,.next 8 [(Pbm,.tail 8),(Pe,.tail 5)]),(Pbm,.tail 3),(Pe,.tail 2)]),(569983,.tail 2)]
def s54 : Node := (n0 [61,73,Pn,PR,PaZ,PD,Pc] 80 PbG)
def p54 : Plan := .next 5 [(Pw,.exit),(PbF,.exit),(PaU,.exit),(Pan,.tail 5),(Pb,.tail 3)]
def s55 : Node := (n0 [61,73,Pn,PR,PaZ,PD] 63 48992)
def p55 : Plan := .next 7 [(PaL,.tail 6),(Pc,.exit),(Pw,.tail 7),(PbF,.tail 3),(PaU,.tail 3),(Pan,.tail 2),(Pb,.tail 2)]
def s56 : Node := (n0 [61,PR,Pl,PaZ,PaL] 61 74168)
def p56 : Plan := .tail 5
def s57 : Node := (n0 [61,73,Pn,PR,Pl,PaZ,Pc] 75 PbG)
def p57 : Plan := .next 5 [(Pw,.tail 5),(PA,.tail 3)]
def s58 : Node := (n0 [53,Pn,PR,Pl,Pm,PI,Pb,Pk,PB,Pa] 173 Pbb)
def p58 : Plan := .tail 4
def s59 : Node := (n0 [Pn,PR,Pl,Pm,PI,Pk,PB,1778381503] 148 1778381504)
def p59 : Plan := .tail 4
def s60 : Node := (n0 [53,Pn,PR,Pl,Pm,PI,Pb,Pk,PB] 142 1073733344)
def p60 : Plan := .next 4 [(1778381503,.exit),(PcN,.tail 4),(Pa,.exit),(2529211303,.tail 3),(Pq,.tail 2)]
def s61 : Node := (n0 [53,Pn,PR,Pm,Pb,Pk,Pg,PaB,Pa] 171 Pbb)
def p61 : Plan := .tail 3
def s62 : Node := (n0 [53,PR,Pm,Pb,Pk,Pg,PaB,PQ] 165 Pdp)
def p62 : Plan := .tail 3
def s63 : Node := (n0 [53,Pn,PR,Pm,Pb,Pk,Pg,PaB] 140 382517288)
def p63 : Plan := .next 3 [(Pa,.exit),(PQ,.exit),(7112236843,.tail 3),(PcO,.tail 2),(PbH,.tail 2),(12240553183,.tail 2)]
def s64 : Node := (n0 [Pn,Pl,PI,Pb,Pk,Pg,756633511] 140 756633512)
def p64 : Plan := .next 5 [(PB,.tail 5),(PcN,.tail 3),(Pa,.tail 3),(Pq,.tail 2)]
def s65 : Node := (n0 [Pn,PR,Pl,Pm,PI,Pk,Pg,1778381503] 143 1778381504)
def p65 : Plan := .tail 4
def s66 : Node := (n0 [53,Pn,PR,Pl,Pm,PI,Pb,Pk,Pg,Pa] 168 Pbb)
def p66 : Plan := .tail 3
def s67 : Node := (n0 [53,Pn,PR,Pl,Pm,PI,Pb,Pk,Pg] 137 Pco)
def p67 : Plan := .next 3 [(PaB,.exit),(756633511,.exit),(PB,.exit),(1778381503,.exit),(PcN,.tail 3),(Pa,.exit)]
def s68 : Node := (n0 [Pl,Pm,PI,Pb,Pf,Pk,41139871] 139 41139872)
def p68 : Plan := .tail 6
def s69 : Node := (n0 [53,Pn,PR,Pm,Pb,Pf,Pk,Pcb] 135 95629322)
def p69 : Plan := .tail 3
def s70 : Node := (n0 [53,Pn,PR,Pl,Pm,PI,Pb,Pf,Pk] 134 33548288)
def p70 : Plan := .next 4 [(Pg,.exit),(41139871,.exit),(41220643,.tail 4),(Pcb,.exit),(Paw,.tail 3),(PbN,.tail 2),(126765823,.tail 2),(Px,.tail 2)]
def s71 : Node := (n0 [53,PR,Pm,Ps,Pf,Pd,Pa,97159390897] 163 97159390898)
def p71 : Plan := .tail 5
def s72 : Node := (n0 [53,Pn,PR,Pm,Ps,Pd,PaB,Pa,PaJ] 177 137437872128)
def p72 : Plan := .tail 3
def s73 : Node := (n0 [53,PR,Pf,Pd,PaB,Pa,38874111481] 163 38874111482)
def p73 : Plan := .tail 3
def s74 : Node := (n0 [53,Pn,Pf,Pd,PaB,Pa,116928429811] 164 116928429812)
def p74 : Plan := .tail 3
def s75 : Node := (n0 [53,PR,Ps,Pf,Pd,PaB,Pa,PdB] 179 155524923392)
def p75 : Plan := .tail 2
def s76 : Node := (n0 [53,Pn,PR,Pm,Ps,Pf,Pd,PaB,Pa] 162 Pbb)
def p76 : Plan := .next 3 [(38874111481,.exit),(42119515201,.tail 2),(96092456023,.tail 2),(97159390897,.exit),(116928429811,.exit),(PaJ,.exit),(PdB,.exit),(227632818943,.tail 3),(313496591623,.tail 2)]
def s77 : Node := (n0 [53,PR,Pm,Ps,Pf,Pd,PaB,PQ] 156 Pdp)
def p77 : Plan := .tail 3
def s78 : Node := (n0 [53,Pn,PR,Pm,Ps,Pf,Pd,PaB] 131 382517288)
def p78 : Plan := .next 3 [(Pa,.exit),(PQ,.exit),(6357662671,.tail 3),(PbH,.tail 3),(12240553183,.tail 3),(14227051183,.tail 2)]
def s79 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pf,Pd,Pa] 159 Pbb)
def p79 : Plan := .tail 3
def s80 : Node := (n0 [Pn,Pl,Ps,PI,Pf,Pd,756633511] 131 756633512)
def p80 : Plan := .tail 4
def s81 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pf,Pd] 128 Pbq)
def p81 : Plan := .next 3 [(PaB,.exit),(756633511,.exit),(PcN,.tail 3),(Pa,.exit)]
def s82 : Node := (n0 [Pl,Pm,Ps,PI,Pb,Pg,41139871] 131 41139872)
def p82 : Plan := .next 5 [(Px,.tail 5),(PaB,.tail 5)]
def s83 : Node := (n0 [53,PR,Pl,Pm,PI,Pb,Pg,Pbs] 131 66572384)
def p83 : Plan := .next 5 [(Pcb,.tail 5),(126765823,.tail 4),(Px,.tail 3),(PaB,.tail 2)]
def s84 : Node := (n0 [PR,Pm,Ps,PI,Pb,Pg,41220643] 128 41220644)
def p84 : Plan := .tail 5
def s85 : Node := (n0 [53,Pn,PR,Pm,Ps,Pb,Pg,Pcb] Pn 95629322)
def p85 : Plan := .tail 5
def s86 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pb,Pg] 126 Pco)
def p86 : Plan := .next 3 [(41139871,.exit),(41220643,.exit),(Pbs,.exit),(Pcb,.exit),(Paw,.tail 3),(PbN,.tail 2),(126765823,.tail 2),(Px,.tail 2)]
def s87 : Node := (n0 [Pn,PR,Pl,Pm,Ps,Pb,Pf,26483887] Pn 26483888)
def p87 : Plan := .tail 4
def s88 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pb,Pf] 123 PcV)
def p88 : Plan := .next 4 [(Pd,.exit),(20772607,.tail 4),(26483887,.exit),(Pk,.exit),(Pg,.exit),(41139871,.tail 2),(Pbs,.tail 3),(Pcb,.tail 3),(Paw,.tail 2),(PbN,.tail 2),(126765823,.tail 2)]
def s89 : Node := (n0 [Pn,PR,Pb,Pcc,Px,Pa,Pq,8186956801] 193 8186956802)
def p89 : Plan := .tail 5
def s90 : Node := (n0 [Pc,Pb,Pcc,Px,Pa,Pq,12121125871] 196 12121125872)
def p90 : Plan := .tail 5
def s91 : Node := (n0 [PR,PI,Pb,Pcc,Px,Pa,Pq,Pbl] 201 8522760704)
def p91 : Plan := .tail 3
def s92 : Node := (n0 [Pn,PR,PI,Pc,Pb,Pcc,Px,Pa,Pq] 192 PbX)
def p92 : Plan := .next 3 [(8186956801,.exit),(Pbl,.exit),(12121125871,.exit),(12717556987,.tail 3),(PZ,.tail 3),(56897879551,.tail 2)]
def s93 : Node := (n0 [Pn,PR,Pl,PI,Pc,Pb,Pcc,Px,Pa] 171 Pbb)
def p93 : Plan := .next 5 [(Pq,.exit),(PQ,.tail 5)]
def s94 : Node := (n0 [Pn,PR,Pl,PI,Pc,Pb,Pcc,Px] 140 306151424)
def p94 : Plan := .next 5 [(PcN,.tail 5),(Pa,.exit),(Pq,.tail 4),(PQ,.tail 2)]
def s95 : Node := (n0 [Pn,PR,Pm,Pc,Pb,Pcc,PaB] 128 382517288)
def p95 : Plan := .tail 5
def s96 : Node := (n0 [Pn,PR,Pl,Pm,PI,Pc,Pb,Pcc] 125 111128672)
def p96 : Plan := .next 2 [(Px,.exit),(PaB,.exit),(PcN,.tail 2)]
def s97 : Node := (n0 [Pl,Pm,PI,Pc,Pb,3472771,Paw] 132 99356672)
def p97 : Plan := .tail 6
def s98 : Node := (n0 [Pn,PR,Pl,Pm,PI,Pc,Pb,3472771] 120 3472772)
def p98 : Plan := .next 3 [(Pcb,.tail 2),(Paw,.exit),(PbN,.tail 2),(Pcc,.exit),(148549867,.tail 3),(Px,.tail 3),(PaB,.tail 2)]
def s99 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pc,Pd] 123 Pbq)
def p99 : Plan := .next 4 [(20772607,.tail 4),(26483887,.tail 3),(Pk,.tail 2)]
def s100 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pc,Pb] 118 PaK)
def p100 : Plan := .next 3 [(3472771,.exit),(Pf,.exit),(Pd,.exit),(20772607,.tail 3),(26483887,.tail 2),(Pk,.tail 2)]
def s101 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI,Pc] 99 PbG)
def p101 : Plan := .next 3 [(Pb,.exit),(1169683,.tail 3),(Pt,.tail 3)]
def s102 : Node := (n0 [53,Pn,PR,Pl,Pm,Ps,PI] 82 31232)
def p102 : Plan := .next 6 [(Pc,.exit),(PA,.tail 6),(PaU,.tail 5),(430783,.tail 4),(Pb,.tail 3)]
def s103 : Node := (n0 [53,61,Pn,PR,Pl,Pm,Ps] 73 16382)
def p103 : Plan := .next 4 [(PI,.exit),(PD,.next 6 [(Pc,.tail 6),(206911,.tail 3),(PaU,.tail 2),(430783,.tail 2)]),(Pc,.tail 4),(PA,.tail 2)]
def s104 : Node := (n0 [Pab,Pj,Pi,Px,Pay,PT,Pa,12717653887] 220 12717653888)
def p104 : Plan := .tail 6
def s105 : Node := (n0 [Pab,Pj,Pi,Paw,Px,Pay,PT,Pa] 213 Pbb)
def p105 : Plan := .next 4 [(PbI,.tail 4),(12717653887,.exit)]
def s106 : Node := (n0 [Pab,Pj,Pi,Paw,Px,Pay,PT] 182 802668512)
def p106 : Plan := .next 2 [(Pa,.exit),(PbI,.tail 2)]
def s107 : Node := (n0 [Pab,Pj,Pu,Pi,Paw,Px,Pay] 177 PdD)
def p107 : Plan := .next 6 [(PT,.exit),(Pbk,.tail 6)]
def s108 : Node := (n0 [Pab,Pj,Pu,Pi,Paw,PaF,Px] 176 306151424)
def p108 : Plan := .next 6 [(Pay,.exit),(Pr,.tail 6),(PT,.tail 2)]
def s109 : Node := (n0 [Pm,Pab,Pj,Paw,Pr,PT,Pbk] 171 1023410042)
def p109 : Plan := .next 2 [(Pa,.next 7 [(4056207391,.tail 7),(PbI,.tail 4)]),(4056207391,.tail 2)]
def s110 : Node := (n0 [Pm,Pab,Pj,Paw,Pay,Pr,PT] 170 802668512)
def p110 : Plan := .next 2 [(Pbk,.exit),(Pa,.tail 2)]
def s111 : Node := (n0 [Pm,Pab,Pj,Pu,Paw,Pay,Pr] 165 536866808)
def p111 : Plan := .next 3 [(PT,.exit),(Pbk,.tail 3)]
def s112 : Node := (n0 [Pm,Pab,Pj,Pu,Pi,Paw,Pay] 162 PdD)
def p112 : Plan := .next 4 [(Pr,.exit),(PT,.tail 4),(Pbk,.tail 2)]
def s113 : Node := (n0 [Pm,Pab,Pj,Pu,Pi,Paw,PaF] 161 Pdk)
def p113 : Plan := .next 3 [(Px,.exit),(Pay,.exit),(Pr,.tail 3)]
def s114 : Node := (n0 [Pm,Pab,Pj,Paq,Pu,Pi,Paw] 156 99356672)
def p114 : Plan := .next 3 [(PaF,.exit),(Px,.tail 3),(Pr,.tail 2)]
def s115 : Node := (n0 [Pn,PR,Pm,Pab,Pj,Paq,Pu,Pi] 144 Pcq)
def p115 : Plan := .next 6 [(Paw,.exit),(PaF,.tail 6),(Px,.tail 2)]
def s116 : Node := (n0 [Pn,Pc,Pj,Pbt,Px,Pay,PT] 165 802668512)
def p116 : Plan := .next 3 [(Pbk,.next 6 [(PcP,.tail 2),(PQ,.tail 6),(Pbl,.tail 3)]),(Pa,.tail 3)]
def s117 : Node := (n0 [Pn,Pc,Pj,Pu,Pbt,Px,Pay] 160 PdD)
def p117 : Plan := .next 3 [(PT,.exit),(Pbk,.tail 3),(Pa,.tail 2)]
def s118 : Node := (n0 [Pn,Pc,Pj,Pu,Pbt,PaF,Px] 159 306151424)
def p118 : Plan := .next 2 [(Pay,.exit),(PT,.tail 2)]
def s119 : Node := (n0 [Pn,Pm,Pc,Pj,Pu,Pbt,PaF] 144 Pdk)
def p119 : Plan := .next 4 [(Px,.exit),(Pay,.tail 4)]
def s120 : Node := (n0 [Pn,Pm,Pc,Pj,Paq,Pu,Pbt] 139 41460752)
def p120 : Plan := .next 2 [(PaF,.exit),(Px,.tail 2)]
def s121 : Node := (n0 [PR,Pm,Pab,Pj,Pu,PM,PaF] 141 Pdk)
def p121 : Plan := .next 5 [(Pay,.tail 5),(PT,.tail 5),(Pa,.tail 2)]
def s122 : Node := (n0 [PR,Pm,Pab,Pj,Paq,Pu,PM] 136 33292034)
def p122 : Plan := .next 3 [(PaF,.exit),(Px,.tail 3)]
def s123 : Node := (n0 [Pn,PR,Pm,Pab,Pc,Pj,Paq,Pu] 135 Pcp)
def p123 : Plan := .next 3 [(PM,.exit),(Pbt,.exit),(Pi,.exit),(Paw,.tail 3)]
def s124 : Node := (n0 [Pn,PR,Pm,Pab,PD,Pc,Pj,Paq] 126 7995392)
def p124 : Plan := .next 5 [(PcD,.tail 4),(Pu,.exit),(PM,.tail 5),(37429123,.tail 3),(Pbt,.tail 2),(Pi,.tail 2)]
def s125 : Node := (n0 [61,Pn,PR,Pm,Pab,PD,Pc,Pj] 109 1048448)
def p125 : Plan := .next 4 [(Paq,.exit),(Pu,.tail 4),(26482783,.tail 3),(PcE,.tail 3),(PM,.tail 2)]
def s126 : Node := (n0 [61,Pn,PR,Py,Pm,Pab,PD,Pc] 102 PbG)
def p126 : Plan := .next 1 [(Pj,.exit)]
def s127 : Node := (n0 [Pn,PF,Pe,Pu,Pbt,Px,Pay] 162 PdD)
def p127 : Plan := .next 4 [(PT,.tail 4),(Pbk,.tail 4),(Pch,.tail 3),(PK,.tail 3)]
def s128 : Node := (n0 [Pn,PF,Pe,Pu,Pbt,PaF,Px] 161 306151424)
def p128 : Plan := .next 4 [(Pay,.exit),(PT,.tail 4),(Pch,.tail 3),(PK,.tail 2)]
def s129 : Node := (n0 [Pn,Pm,PF,Pe,Pu,Pbt,PaF] 146 Pdk)
def p129 : Plan := .next 2 [(Px,.exit),(Pay,.next 5 [(PT,.tail 5),(Pbk,.tail 4)]),(PT,.tail 2)]
def s130 : Node := (n0 [Pn,Pm,PF,Pe,Paq,Pu,Pbt] 141 41460752)
def p130 : Plan := .next 3 [(PaF,.exit),(Px,.tail 3)]
def s131 : Node := (n0 [Pn,PR,Pm,Pab,PF,Pe,Paq,Pu] 137 Pcp)
def p131 : Plan := .next 3 [(Pbt,.exit),(Paw,.tail 3),(PaF,.tail 3)]
def s132 : Node := (n0 [Pn,PR,Pm,Pab,PD,PF,Pe,Paq] 128 7995392)
def p132 : Plan := .next 5 [(PcD,.tail 5),(Pu,.exit)]
def s133 : Node := (n0 [61,Pn,PR,Pm,Pab,PD,PF,Pe] 111 Pct)
def p133 : Plan := .next 3 [(Paq,.exit),(Pu,.tail 3),(26482783,.tail 2),(PcE,.tail 2)]
def s134 : Node := (n0 [61,Pn,PR,Pm,Pab,PD,PF,Pb] 110 PaK)
def p134 : Plan := .next 1 [(Pe,.exit)]
def s135 : Node := (n0 [61,Pn,PR,Pm,Pab,PD,PF] 91 524222)
def p135 : Plan := .next 1 [(Pb,.exit)]
def s136 : Node := (n0 [61,Pm,Pab,PD,PE,Pb,3104887] 116 3104888)
def p136 : Plan := .next 8 [(6209773,.tail 8),(Pd,.tail 3),(Pu,.tail 2)]
def s137 : Node := (n0 [61,Pm,Pab,PD,PE,PaU,Pb] 113 PaK)
def p137 : Plan := .next 4 [(3104887,.exit),(Paq,.tail 4)]
def s138 : Node := (n0 [61,Pm,Pab,PD,PE,PaU] 94 388112)
def p138 : Plan := .next 8 [(Pan,.tail 8),(PF,.tail 6),(Pb,.exit)]
def s139 : Node := (n0 [61,Pn,PR,Pm,Pab,PD,PE] 90 262112)
def p139 : Plan := .next 8 [(PaU,.exit),(Pan,.tail 8),(PF,.exit),(Pb,.tail 2)]
def s140 : Node := (n0 [Py,Pm,Pab,Pbm,Pe,Pu,Pbr] 139 63963008)
def p140 : Plan := .next 6 [(PT,.tail 6),(2046816223,.tail 4),(PK,.tail 3),(Pa,.tail 2)]
def s141 : Node := (n0 [Py,Pm,Pab,Pan,Pbm,Pe,Pu] 132 Pcp)
def p141 : Plan := .next 5 [(Pbr,.exit),(99356287,.tail 5),(Px,.tail 2),(397425151,.tail 2)]
def s142 : Node := (n0 [Py,Pm,Pab,PD,Pan,Pbm,Pe] 123 Pct)
def p142 : Plan := .next 4 [(Pu,.exit),(Pbr,.tail 4)]
def s143 : Node := (n0 [Py,Pm,Pab,PD,Pan,Pb,Pbm] 122 776222)
def p143 : Plan := .next 1 [(Pj,.next 6 [(Pu,.tail 6),(Pbr,.tail 3)]),(Pe,.exit)]
def s144 : Node := (n0 [Py,Pm,Pab,PD,PaU,Pan,Pb] 121 PaK)
def p144 : Plan := .next 2 [(Pbm,.exit),(Pj,.next 10 [(Pe,.tail 10),(PP,.tail 4)]),(Pe,.tail 2)]
def s145 : Node := (n0 [Py,Pm,Pab,PD,PaU,Pan] 102 499712)
def p145 : Plan := .next 3 [(Pb,.exit),(Pbm,.tail 3)]
def s146 : Node := (n0 [61,Py,Pm,Pab,PD,PaU] 89 388112)
def p146 : Plan := .next 6 [(Pan,.exit),(Pb,.tail 6),(Pbm,.tail 2)]
def s147 : Node := (n0 [61,Pn,PR,Py,Pm,Pab,PD] 85 48992)
def p147 : Plan := .next 5 [(Pc,.exit),(PE,.exit),(PaU,.exit),(Pan,.tail 5),(Pb,.tail 3)]
def s148 : Node := (n0 [61,Pn,PR,Pl,Py,Pm,Pab,Pc] 97 PbG)
def p148 : Plan := .next 6 [(PA,.next 5 [(PE,.next 6 [(PaU,.tail 6),(Pan,.tail 4),(PF,.tail 2)]),(PaU,.tail 5),(Pan,.tail 2)]),(PE,.tail 6),(PaU,.tail 3)]
def s149 : Node := (n0 [61,Pn,PR,Pl,Py,Pm,Pab] 80 13568)
def p149 : Plan := .next 6 [(PD,.exit),(Pc,.exit),(PA,.tail 6),(PE,.tail 2)]
def s150 : Node := (n0 [53,61,Pn,PR,Pl,Py,Pm] 72 9344)
def p150 : Plan := .next 4 [(Pab,.exit),(Pcz,.next 8 [(PD,.tail 8),(Pc,.tail 4)]),(Ps,.exit),(PI,.tail 4),(PD,.tail 2)]
def s151 : Node := (n0 [PR,Pl,Pab,Pc,Pe,Pk,1158132607] 133 1158132608)
def p151 : Plan := .tail 5
def s152 : Node := (n0 [PR,Pl,Pab,Pc,Pe,9047911,Pk] 126 33548288)
def p152 : Plan := .next 4 [(664674463,.tail 4),(1158132607,.exit),(PK,.tail 4),(Pa,.tail 4)]
def s153 : Node := (n0 [PR,Pl,Pab,Ps,Pc,Pe,9047911] 115 9047912)
def p153 : Plan := .next 3 [(Pk,.exit),(41542153,.tail 3),(Pi,.tail 2)]
def s154 : Node := (n0 [73,PR,Pl,Pab,Pcz,Ps,Pc,Pe] 112 Pct)
def p154 : Plan := .next 4 [(9047911,.exit),(Pk,.tail 4),(36191647,.tail 2),(PX,.tail 2),(41542153,.tail 2)]
def s155 : Node := (n0 [73,PR,Pab,Ps,Pb,PcW,Pt,Pg] 137 Pco)
def p155 : Plan := .tail 4
def s156 : Node := (n0 [73,PR,Pab,Ps,Pb,PcW,Pt,Pf] 134 PcV)
def p156 : Plan := .next 4 [(Pk,.tail 3),(Pg,.exit),(Pbt,.tail 4),(57110527,.tail 2),(PS,.tail 2)]
def s157 : Node := (n0 [73,PR,Pab,Ps,Pc,Pb,PcW,Pt] 129 3135488)
def p157 : Plan := .next 4 [(Pf,.exit),(Pd,.tail 4),(Pk,.tail 3),(PX,.tail 2)]
def s158 : Node := (n0 [73,PR,Pl,Pab,Ps,Pc,Pb,PcW] 118 1983104)
def p158 : Plan := .next 1 [(Pt,.exit),(Pf,.next 5 [(Pd,.tail 5),(Pk,.tail 4),(Pg,.tail 2)])]
def s159 : Node := (n0 [73,Pab,Pcz,Ps,Pc,Pb,1169683] 113 1169684)
def p159 : Plan := .next 7 [(Pf,.tail 3),(9047911,.tail 7),(Pd,.tail 3),(Pk,.tail 2)]
def s160 : Node := (n0 [73,PR,Pl,Pab,Pcz,Ps,Pc,Pb] 111 PaK)
def p160 : Plan := .next 8 [(Pe,.exit),(1169683,.exit),(PcW,.exit),(Pt,.tail 8),(Pf,.tail 2)]
def s161 : Node := (n0 [73,PR,Pl,Pab,Pcz,Ps,Pc] 92 PbG)
def p161 : Plan := .next 4 [(Pb,.exit),(892351,.tail 4),(1169683,.tail 2),(PcW,.tail 2)]
def s162 : Node := (n0 [73,PR,Pl,Pab,Pcz,Ps] 75 16382)
def p162 : Plan := .next 6 [(Pc,.exit),(Pw,.tail 6),(PA,.tail 5),(PbF,.tail 4),(Pb,.tail 3)]
def s163 : Node := (n0 [73,PR,Pl,Py,Pab,Pcz] 74 15494)
def p163 : Plan := .next 3 [(Ps,.exit),(PD,.tail 3),(Pc,.tail 2)]
def s164 : Node := (n0 [PR,Pab,Ps,Pal,Paq,Pu] 114 Pcp)
def p164 : Plan := .next 7 [(Pk,.tail 6),(Pbt,.tail 7)]
def s165 : Node := (n0 [PR,Pab,Ps,PD,Pal,Paq] 105 7995392)
def p165 : Plan := .next 3 [(Pu,.exit),(Pk,.tail 3)]
def s166 : Node := (n0 [61,PR,Pab,Ps,PD,Pal] 88 4746494)
def p166 : Plan := .next 4 [(Paq,.exit),(Pu,.tail 4),(26482783,.tail 3),(31975711,.tail 2),(PcE,.tail 3),(Pk,.tail 2)]
def s167 : Node := (n0 [61,PR,Pab,Ps,PD,Pai] 87 2373248)
def p167 : Plan := .next 5 [(Pal,.exit),(Paq,.tail 5)]
def s168 : Node := (n0 [61,PR,Pab,Ps,PL,PD] 80 48992)
def p168 : Plan := .next 1 [(Pai,.exit)]
def s169 : Node := (n0 [61,PR,Pl,Pab,Ps,PL] 75 18542)
def p169 : Plan := .next 5 [(PD,.exit),(Pc,.tail 5),(PA,.tail 3)]
def s170 : Node := (n0 [61,73,Pn,PR,Pl,Pab,Ps] 74 16382)
def p170 : Plan := .next 3 [(PL,.exit),(PI,.next 4 [(PD,.next 6 [(PaL,.tail 2),(Pc,.tail 6),(Pw,.tail 3)]),(PaL,.tail 4),(Pc,.tail 4),(Pw,.tail 3),(PA,.tail 2)]),(PD,.tail 3),(PaL,.tail 2),(Pc,.tail 2)]
def s171 : Node := (n0 [61,73,Pn,PR,Pl,Py,Pab] 73 13568)
def p171 : Plan := .next 7 [(Pcz,.exit),(Ps,.exit),(PL,.tail 7),(PI,.tail 4),(PD,.tail 2)]
def s172 : Node := (n0 [53,61,73,Pn,PR,Pl,Py] 65 8192)
def p172 : Plan := .next 5 [(Pm,.exit),(Pab,.exit),(Pcz,.tail 5),(Ps,.tail 5),(PL,.tail 3),(PI,.tail 3)]
def s173 : Node := (n0 [53,61,Pn,PR,Pl,Pm] 59 9344)
def p173 : Plan := .tail 5
def s174 : Node := (n0 [61,73,Pp,Pl,194911] 57 194912)
def p174 : Plan := .next 5 [(Paq,.tail 5),(24948607,.tail 3),(PcC,.tail 2),(PcE,.tail 3)]
def s175 : Node := (n0 [73,Pp,6091,PA,Paq] 76 7995392)
def p175 : Plan := .next 3 [(PcC,.tail 3),(PX,.next 1 [(PaF,.next 5 [(Pay,.tail 5),(PH,.tail 3),(Pa,.tail 2)])])]
def s176 : Node := (n0 [61,73,Pp,6091,PA] 59 195968)
def p176 : Plan := .next 3 [(Paq,.exit),(12474367,.tail 3),(PcC,.tail 2),(PX,.tail 2)]
def s177 : Node := (n0 [73,Pp,Pl,6091,Pan] 65 499712)
def p177 : Plan := .next 1 [(Pb,.next 6 [(Pe,.tail 6),(Ph,.tail 3),(2570401,.tail 2)])]
def s178 : Node := (n0 [61,73,Pp,Pl,6091,Pb] 71 PaK)
def p178 : Plan := .tail 5
def s179 : Node := (n0 [73,Pp,Pl,PI,PF,Pb,Pbh,Pi] 137 Pcq)
def p179 : Plan := .next 5 [(Pcb,.tail 5),(PaB,.tail 4),(Pr,.tail 2)]
def s180 : Node := (n0 [73,Pp,Pl,PI,Pc,PF,Pb,Pbh] 128 24952832)
def p180 : Plan := .next 5 [(PX,.tail 5),(Pi,.exit)]
def s181 : Node := (n0 [73,Pl,PI,PF,Pb,Pda,Pi] 129 Pcq)
def p181 : Plan := .next 7 [(PaB,.tail 7),(Pr,.tail 4)]
def s182 : Node := (n0 [73,Pl,PI,Pc,PF,Pb,Pda] 120 20566592)
def p182 : Plan := .next 1 [(Pi,.exit)]
def s183 : Node := (n0 [Pp,PaR,Pl,PI,Pc,PF,Pb,PX] 133 38273024)
def p183 : Plan := .next 7 [(52717927,.tail 3),(Pi,.tail 7),(82266367,.tail 3)]
def s184 : Node := (n0 [73,Pp,PI,Pc,PF,Pb,37307407] 118 37307408)
def p184 : Plan := .tail 6
def s185 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PF,Pd] 119 Pbq)
def p185 : Plan := .tail 4
def s186 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PF,Pb] 114 PaK)
def p186 : Plan := .next 4 [(Pd,.exit),(PcZ,.tail 4),(Pda,.exit),(Pbh,.exit),(PcC,.tail 4),(37307407,.exit),(PX,.exit),(52717927,.tail 2),(Pi,.tail 4),(82266367,.tail 2)]
def s187 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PF] 95 524222)
def p187 : Plan := .next 3 [(Pb,.exit),(1285411,.tail 3),(Ph,.tail 3)]
def s188 : Node := (n0 [PaR,Pc,PE,Pe,Ph,Pt,PcZ] 141 18238904)
def p188 : Plan := .next 6 [(Pbh,.tail 6),(Po,.tail 5),(Pi,.tail 2)]
def s189 : Node := (n0 [73,PaR,PI,Pc,PE,Pe,Ph,Pt] 138 3135488)
def p189 : Plan := .next 7 [(PcZ,.exit),(Pbh,.tail 7),(PX,.tail 4),(Po,.tail 2)]
def s190 : Node := (n0 [73,PI,PE,Pe,Ph,Pf,9326851] 134 9326852)
def p190 : Plan := .next 7 [(PcZ,.tail 7),(Pg,.tail 5),(PX,.tail 3),(Po,.tail 2)]
def s191 : Node := (n0 [73,PaR,Pl,PI,PE,Pe,Ph,Pf] 132 PcV)
def p191 : Plan := .next 5 [(9326851,.exit),(PcZ,.tail 4),(Pbh,.tail 5),(Pg,.tail 3),(37307407,.tail 2)]
def s192 : Node := (n0 [73,PaR,Pl,PI,Pc,PE,Pe,Ph] Pn 1728512)
def p192 : Plan := .next 2 [(Pt,.exit),(Pf,.exit),(9326851,.tail 2)]
def s193 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PE,Pe] 114 Pct)
def p193 : Plan := .next 7 [(1285411,.tail 7),(Ph,.exit),(Pt,.tail 4),(Pf,.tail 2)]
def s194 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PE,Pb] 113 PaK)
def p194 : Plan := .next 3 [(Pe,.exit),(1285411,.tail 3),(Ph,.tail 3)]
def s195 : Node := (n0 [73,Pp,PaR,Pl,PI,Pc,PE] 94 262112)
def p195 : Plan := .next 1 [(PF,.exit),(Pb,.exit)]
def s196 : Node := (n0 [Pl,PI,Pw,Pj,Pbh,Pi,PH] 153 1769996288)
def p196 : Plan := .next 7 [(Pa,.tail 7),(Pq,.tail 4)]
def s197 : Node := (n0 [Pp,Pl,PI,Pw,Pj,Pbh,Pi] 130 Pcq)
def p197 : Plan := .next 5 [(PH,.exit),(Pa,.tail 5)]
def s198 : Node := (n0 [Pp,Pl,PI,Pc,Pw,Pj,Pbh] 121 24952832)
def p198 : Plan := .next 3 [(Pi,.exit),(Pcb,.tail 3),(PdE,.tail 2),(PaB,.tail 2)]
def s199 : Node := (n0 [Pp,PaR,Pl,PI,Pc,Pw,Pj] 107 1048448)
def p199 : Plan := .next 4 [(Pda,.tail 3),(Pbh,.exit),(37307407,.tail 4),(52717927,.tail 2),(Pi,.tail 4),(82266367,.tail 2)]
def s200 : Node := (n0 [Pp,PaR,Pl,Py,PI,Pc,Pw] 100 149504)
def p200 : Plan := .next 3 [(Pj,.exit),(Ph,.next 5 [(Pt,.tail 5),(Pf,.tail 5)]),(Pt,.tail 3),(Pf,.tail 2)]
def s201 : Node := (n0 [73,PaR,Py,PI,Pc,PA,Ph,Pd] 133 Pbq)
def p201 : Plan := .next 6 [(Pbh,.tail 2),(PX,.tail 6),(Po,.tail 5)]
def s202 : Node := (n0 [73,PaR,Py,PI,Pc,PA,Pb,Ph] 128 1728512)
def p202 : Plan := .next 6 [(Pd,.exit),(PcZ,.tail 6),(Pbh,.tail 6),(PX,.tail 3),(Po,.tail 2)]
def s203 : Node := (n0 [73,Pp,PaR,Py,PI,Pc,PA,Pb] 115 PaK)
def p203 : Plan := .next 4 [(Ph,.exit),(Pf,.tail 4),(Pd,.tail 2)]
def s204 : Node := (n0 [73,Pp,PaR,Py,PI,Pc,PA] 96 195968)
def p204 : Plan := .next 1 [(Pb,.exit),(Pj,.next 6 [(1285411,.tail 6),(Ph,.tail 4),(PP,.tail 2)])]
def s205 : Node := (n0 [73,Pp,PaR,Pl,Py,PI,Pc] 89 PbG)
def p205 : Plan := .next 5 [(Pw,.exit),(PA,.exit),(PE,.exit),(Pb,.tail 5),(Pj,.tail 2)]
def s206 : Node := (n0 [Pp,PaR,Pl,PI,Pw,PF,Pe] 109 Pct)
def p206 : Plan := .next 5 [(Pda,.tail 5),(Pbh,.tail 5),(37307407,.tail 2),(82266367,.tail 2)]
def s207 : Node := (n0 [Pp,PaR,Pl,PI,Pw,PF,Pb] 108 PaK)
def p207 : Plan := .next 6 [(Pe,.exit),(1285411,.tail 2),(Ph,.tail 6)]
def s208 : Node := (n0 [Pp,PaR,Pl,PI,Pw,PF] 89 524222)
def p208 : Plan := .next 1 [(Pb,.exit)]
def s209 : Node := (n0 [Pp,PaR,Pl,PI,Pw,PE] 88 262112)
def p209 : Plan := .next 4 [(PF,.exit),(Pb,.tail 4)]
def s210 : Node := (n0 [Pp,PaR,Pl,Py,PI,Pw] 83 149504)
def p210 : Plan := .next 4 [(PA,.next 3 [(Pb,.next 5 [(Pj,.tail 5),(Pe,.tail 4)]),(Pj,.tail 3)]),(PE,.exit),(Pb,.tail 4)]
def s211 : Node := (n0 [73,Pp,PaR,Pl,Py,PI] 72 31232)
def p211 : Plan := .next 5 [(Pc,.exit),(Pw,.exit),(PA,.next 5 [(PE,.tail 5),(Pb,.tail 4)]),(PE,.tail 5)]
def s212 : Node := (n0 [73,PaR,Py,PD,PcI,Pc] 88 PbG)
def p212 : Plan := .next 5 [(Pw,.next 2 [(Pb,.next 6 [(Pj,.tail 4),(Pe,.tail 6)]),(Pj,.tail 2)]),(PE,.tail 5),(Pb,.tail 2)]
def s213 : Node := (n0 [73,PaR,Py,PD,PcI] 71 102968)
def p213 : Plan := .next 5 [(Pc,.exit),(Pw,.tail 5),(PE,.tail 3)]
def s214 : Node := (n0 [61,73,Pp,PaR,Py,PD] 68 48992)
def p214 : Plan := .next 5 [(PcI,.exit),(Pc,.next 5 [(Pw,.next 5 [(PE,.next 6 [(Pan,.tail 6),(PF,.tail 4),(Pb,.tail 3)]),(Pan,.tail 5),(Pb,.tail 3)]),(PE,.tail 5),(Pb,.tail 2)]),(Pw,.tail 5),(PE,.tail 2)]
def s215 : Node := (n0 [61,73,Pp,PaR,Pl,Py] 63 8192)
def p215 : Plan := .next 7 [(25741,.next 7 [(Pc,.tail 3),(Pw,.tail 7),(PA,.tail 6),(PE,.tail 4),(Pb,.tail 3)]),(PI,.exit),(PD,.exit),(PcI,.tail 7),(Pc,.tail 5),(Pw,.tail 2)]
def s216 : Node := (n0 [Pp,PaR,Pm,PI,PD,Pf,Pd] 117 Pbq)
def p216 : Plan := .next 7 [(Pda,.tail 4),(Pbu,.tail 4),(Pbh,.tail 7),(Pu,.tail 3),(Pg,.tail 2)]
def s217 : Node := (n0 [Pp,PaR,Pm,PI,PD,Pb,Pf] 112 PcV)
def p217 : Plan := .next 4 [(Pd,.exit),(Pda,.tail 3),(Pbu,.tail 3),(Pbh,.tail 4),(Pu,.tail 3),(Pg,.tail 2)]
def s218 : Node := (n0 [Pp,PaR,Pm,PI,PD,Pc,Pb] 107 PaK)
def p218 : Plan := .next 2 [(Pf,.exit),(Pd,.tail 2)]
def s219 : Node := (n0 [Pp,PaR,Pm,PI,PD,Pc] 88 PbG)
def p219 : Plan := .next 1 [(Pb,.exit)]
def s220 : Node := (n0 [Pp,PaR,Pm,PI,PD] 71 48992)
def p220 : Plan := .next 1 [(Pc,.exit)]
def s221 : Node := (n0 [Pp,PaR,Pl,Pm,PI] 66 31232)
def p221 : Plan := .next 2 [(PD,.exit),(Pc,.tail 2)]
def s222 : Node := (n0 [61,Pp,PaR,Pl,Pm] 57 9344)
def p222 : Plan := .next 5 [(25741,.tail 5),(PI,.exit),(PD,.tail 3),(PcI,.tail 2)]
def s223 : Node := (n0 Kn 188 PW)
def p223 : Plan := .jump 4930893463710 1 [Paz,PaD,Pdb,PaV,Pdc,PaJ,PbA,392724246721,Pdd,523653644287,597365342983,Pdx] [((n0 [Py,Pd,PX,Pa,Paz,PaV,PaJ,392724246721] 249 4930893463711),.jump 160528693460982 1 [13151189859967,20066086682623] [])]
def s224 : Node := (n0 Kag 150 PW)
def p224 : Plan := .jump 10032964356990 1 [298682677543,Pdd,940329945343,1566038285341] []
def s225 : Node := (n0 Kh 208 PW)
def p225 : Plan := .jump 20066086682622 1 [PZ,Paz,Pbj,Pah,PaJ,412249747423] []
def s226 : Node := (n0 Kz 177 PW)
def p226 : Plan := .jump 6263388448542 1 [Paz,PaJ,PbA,391461778033,597365342983,Pdx] []
def s227 : Node := (n0 Kah 154 PW)
def p227 : Plan := .jump 2389461434220 1 [PW,Paz,Pbj,43939846681,175759386727] []
def s228 : Node := (n0 Kd Pp PW)
def p228 : Plan := .jump 4930893463710 1 [Pdb,PaJ,Pdd] []
def s229 : Node := (n0 Kx 187 PW)
def p229 : Plan := .jump 20066086682622 1 [PZ,Paz,Pah,PaJ] []
def s230 : Node := (n0 Kk 201 PW)
def p230 : Plan := .jump 137437872126 1 [PZ,Paz,Pbj,Pah] []
def s231 : Node := (n0 KaA 131 PW)
def p231 : Plan := .jump 523653644286 1 [PW,Paz,43939846681,Pdc,175759386727,PbA] []
def s232 : Node := (n0 KE 178 PW)
def p232 : Plan := .jump 8794949820702 1 [PZ,Paz,Pah] []
def s233 : Node := (n0 Km 197 PW)
def p233 : Plan := .jump 298682677542 1 [PZ,Paz,PdN,Pah] []
def s234 : Node := (n0 Ks 194 PW)
def p234 : Plan := .jump 20066086682622 1 [Pah,PaJ,412249747423] []
def s235 : Node := (n0 Kv 185 PW)
def p235 : Plan := .jump 412249747422 1 [PZ,Paz,Pah,Pdc,PaJ,PbA] []
def s236 : Node := (n0 KaC 124 Paf)
def p236 : Plan := .jump 21969923340 1 [Pg,PcY,PX,PaN,PaE,PaA,PbV,PbT,Pas,Par,PB,1529334271,Pbv,Pa,Pq,4006183903,PaM,4898908381,PcM,12272632831,Pcl,Pbx,Pao,18278214061] [((n0 Kah 154 PW),.exit),((n0 KaA 131 PW),.exit),((n0 Kag 150 PW),.exit),((n0 KE 178 PW),.exit),((n0 Km 197 PW),.exit),((n0 Kz 177 PW),.exit),((n0 Kd Pp PW),.exit),((n0 Kn 188 PW),.exit),((n0 Ks 194 PW),.exit),((n0 Kx 187 PW),.exit),((n0 Kh 208 PW),.exit),((n0 Kv 185 PW),.exit),((n0 Kk 201 PW),.exit)]
def s237 : Node := (n0 KL 172 PdF)
def p237 : Plan := .jump 268143398156286 1 [2199006445567,3287790145537,3596558488447,70359616389247,140719232778493] []
def s238 : Node := (n0 Kf 215 PdF)
def p238 : Plan := .jump 140719232778492 1 [1232722985023,2199006445567,70359616389247,105535129649407,120376697827843] []
def s239 : Node := (n0 KaD 125 Paf)
def p239 : Plan := .jump 149340200262 1 [Pi,PS,PaE,PaA,PbV,Pas,457781101,Par,Pr,Pak,Pbv,PbJ,Pa,3220676611,4006183903,PaM,Pdo,6441353221,PcM,12272632831,Pbx,Pao,18278214061,Paz,PdN,Pbj,51530825767,58777796023,64098942463,PaW,Pdc,Pcx] [((n0 KL 172 PdF),.exit),((n0 Kf 215 PdF),.exit)]
def s240 : Node := (n0 Kad 153 Pak)
def p240 : Plan := .jump 8794949820702 1 [Pa,Pq,PaM,PcM,Pao,PZ,Paz,Pbj,PaD,Pdb,Pah,PaV,Pdc,Pcx,PdG,PbA,Pdd,523653644287,597365342983,Pdx,3596558488447,Pdy] []
def s241 : Node := (n0 KM 171 Pak)
def p241 : Plan := .tail 2
def s242 : Node := (n0 KP 166 Pak)
def p242 : Plan := .jump 156765068190 1 [Pak,Pa,4898908381,Pdo] []
def s243 : Node := (n0 KI 171 Pak)
def p243 : Plan := .jump 234355385310 1 [Pa,Pdo] []
def s244 : Node := (n0 KJ 170 Pak)
def p244 : Plan := .jump 4898937726 1 [Pak,Pa] []
def s245 : Node := (n0 KaO 119 Paf)
def p245 : Plan := .jump 1224734430 1 [Paf,Pg,PcY,PX,PaN,PaE,PaA,PbV,PbT,Pas,Par,PB] [((n0 Kad 153 Pak),.exit),((n0 KI 171 Pak),.exit),((n0 KP 166 Pak),.exit),((n0 KJ 170 Pak),.exit),((n0 [73,Pb,Paf,Pg,PaN,PaA,Pas] 165 Pak),.jump 4898908380 1 [Pak,Pa] []),((n0 KM 171 Pak),.exit)]
def s246 : Node := (n0 Kav 130 Paf)
def p246 : Plan := .jump 102743670750 1 [Pi,PaN,PaE,PaA,PbV,PbT,Pr,Pbv,PbJ,Pa,Pq,3220676611,4006183903,6441353221,Pbx,18278214061,PW,PZ,Paz,PdN,43939846681,PaD,51530825767,58777796023,64098942463,PaW,Pdb] [((n0 [Pl,Pag,Py,PJ,Pd,PbV,Pr] 147 Pah),.jump 70368206127102 1 [1643886163033] [])]
def s247 : Node := (n0 KaE 125 Paf)
def p247 : Plan := .jump 2147205120 1 [Paf,PcY,PX,Pi,PaN,PaE,PaA,PbV,PbT,Pr,Pak,Pbv] []
def s248 : Node := (n0 KaT 114 Pt)
def p248 : Plan := .jump 25161726 1 [Pt,PJ,Pf,Pd,Pbi] [((n0 KaD 125 Paf),.exit),((n0 Kav 130 Paf),.exit),((n0 KaE 125 Paf),.exit),((n0 KaC 124 Paf),.exit),((n0 [73,Pag,Py,PG,Pb,Pf,Pbi] 122 Paf),.jump 12882804606 1 [Paf,Pg,PX,PbC,PaE,PaA,PbV,PB,Pak,Pbv,Pa,4006183903,4898908381,Pdo] []),((n0 KaO 119 Paf),.exit)]
def s249 : Node := (n0 Kbj 95 PN)
def p249 : Plan := .jump 3135486 1 [Pb,Pj,Pe,Pac,PP] [((n0 KaT 114 Pt),.exit),((n0 [73,Pl,PU,PG,Pc,Pac,PP] 111 Pt),.jump 229600620 1 [Pbi,PX,PbC,Pi,PaA,PbV] []),((n0 [73,Pl,PU,PG,Pc,Pj,Pac] 110 Pt),.jump 1073733342 1 [Pt,PJ,Pf,Pbi,Pg,PX,PbC,Pi,PS,PaA,PbV,229600621,Pas,457781101,459201241,Par,Pr] []),((n0 [73,Pl,PU,Pag,PG,Pc,PP] 103 Pt),.jump Pde 1 [Pt,PJ,Pf,Pbi,Paf] [((n0 [73,Pag,PG,PP,Pt,PJ,Pf] 130 Pg),.jump 28098166782 1 [457781101,Pbv,Pa,4898342047] [])]),((n0 [73,Pl,PU,Pag,PG,Pc,Pj] 102 Pt),.jump 23895846 1 [Pt,PJ,Pf] []),((n0 [73,Pl,PU,Py,PG,Pc,Pac] 103 Pt),.jump 23895846 1 [Pt,PJ,Pf] [])]
def s250 : Node := (n0 [Pp,Pag,Pw,PF,Pe,PJ,Pau,PB] 165 1073733344)
def p250 : Plan := .tail 6
def s251 : Node := (n0 [Pp,Pag,Pw,PF,Pe,PJ,Pg,Pau] 160 199102472)
def p251 : Plan := .next 4 [(PB,.exit),(Pdq,.tail 4),(PH,.tail 4),(PK,.tail 3),(Pa,.tail 2)]
def s252 : Node := (n0 [Pn,Pag,PA,PF,Pe,PJ,Pg,PdE] 160 252361064)
def p252 : Plan := .next 4 [(PB,.tail 4),(Pch,.tail 3),(PK,.tail 3),(Pa,.tail 2)]
def s253 : Node := (n0 KN 157 PY)
def p253 : Plan := .next 5 [(PY,.tail 2),(Pau,.exit),(PdE,.exit),(PB,.tail 5),(Pdq,.tail 2),(PH,.tail 2)]
def s254 : Node := (n0 [Pn,Pw,PA,PF,Pb,Pac,Pf,Pas,PC] 188 442498808)
def p254 : Plan := .tail 6
def s255 : Node := (n0 [Pn,Pw,PA,PF,Pb,Pac,Pf,Po,Pas] 185 255721472)
def p255 : Plan := .next 3 [(PC,.exit),(Par,.tail 3),(Pch,.tail 2)]
def s256 : Node := (n0 [PU,Pw,PF,Pb,Pac,Pf,Po,Pau] 171 199102472)
def p256 : Plan := .tail 6
def s257 : Node := (n0 KD 168 PY)
def p257 : Plan := .next 3 [(PY,.tail 3),(Pau,.exit),(Pas,.exit),(PC,.tail 3),(764663233,.tail 2)]
def s258 : Node := (n0 KF 163 PY)
def p258 : Plan := .tail 5
def s259 : Node := (n0 KA 168 PY)
def p259 : Plan := .tail 3
def s260 : Node := (n0 KB 176 PY)
def p260 : Plan := .tail 3
def s261 : Node := (n0 KC 169 PY)
def p261 : Plan := .tail 3
def s262 : Node := (n0 KQ 154 PY)
def p262 : Plan := .tail 3
def s263 : Node := (n0 KG 168 PY)
def p263 : Plan := .tail 2
def s264 : Node := (n0 KR 160 PY)
def p264 : Plan := .tail 2
def s265 : Node := (n0 Kl 190 PY)
def p265 : Plan := .jump PdH 1 [PY,Pau] []
def s266 : Node := (n0 Kq 181 PY)
def p266 : Plan := .jump PdH 1 [PY,Pau] []
def s267 : Node := (n0 KS 159 PY)
def p267 : Plan := .tail 2
def s268 : Node := (n0 KaP 112 PN)
def p268 : Plan := .jump 151895046 1 [PN,PE,PF,Pb,Pj,Pe,Pac,Ph,PP,3120643,PaQ,PJ,Pf,Pba,Pd,Paf,PM,Pg,49930303,Po,Pi,PaE,PcH,Pat] [((n0 KG 168 PY),.exit),((n0 KS 159 PY),.exit),((n0 Kl 190 PY),.exit),((n0 Kq 181 PY),.exit),((n0 KN 157 PY),.exit),((n0 KR 160 PY),.exit),((n0 KA 168 PY),.exit),((n0 KQ 154 PY),.exit),((n0 KC 169 PY),.exit),((n0 KD 168 PY),.exit),((n0 KF 163 PY),.exit),((n0 KB 176 PY),.exit)]
def s269 : Node := (n0 KW 160 PaC)
def p269 : Plan := .jump 281474439839742 1 [PaC,PB,PaH,Pa,Pq,4860608503,PbO,PZ,PaD,58137434623,Pdb,Pah,PaV,155539472383,Pdd,465099476983,785444856577,3132064047103,Pdy,7249015456273,8794949820703,9483009233407,13151189859967,16758762924817,26383967320063,35184094183423,39442307695093,52604659105783,57992123650183,67035581087743,134054796066823,210419037698047] []
def s270 : Node := (n0 Kak 145 PaC)
def p270 : Plan := .jump 465099476982 1 [PH,PaH,Pa,Pq,5309124607,21236498431,PZ,26978507263,PbM,PaD,58137434623,Pah,PaV,Pbn,155539472383,384533051563,410923927423] []
def s271 : Node := (n0 Kaa 150 PaC)
def p271 : Plan := .jump 3210739710 1 [PaC,Pbf,PH,PaH,Pa] []
def s272 : Node := (n0 Kab 157 PaC)
def p272 : Plan := .jump 4860608502 1 [PaC,PB,PaH,Pa,Pq] []
def s273 : Node := (n0 Kai 149 PaC)
def p273 : Plan := .jump 906231185406 1 [PH,Pa,PdO,PaW,155539472383] []
def s274 : Node := (n0 Kaj 145 PaC)
def p274 : Plan := .jump 3220676610 1 [PaC,Pbf,PH,Pa,Pq] []
def s275 : Node := (n0 KT 164 PaC)
def p275 : Plan := .jump 16366108542 1 [PaC,PB,Pa,4860608503,PbO] []
def s276 : Node := (n0 Kbg 97 PN)
def p276 : Plan := .jump 607576062 1 [PN,PE,PF,Pb,Pj,Pe,Pac,Ph,PP,Pt,PaQ,PJ,Pf,Pd,Pbi,Paf,Pg,PcY,PbC,Po,Pi,PaN,PS,PaE,PcH,Pat,PbT,Pas,Pbe,PC,Par,Pr] [((n0 Kak 145 PaC),.exit),((n0 Kaa 150 PaC),.exit),((n0 Kai 149 PaC),.exit),((n0 Kaj 145 PaC),.exit),((n0 KW 160 PaC),.exit),((n0 Kab 157 PaC),.exit),((n0 KT 164 PaC),.exit)]
def s277 : Node := (n0 Ke 216 21170706943)
def p277 : Plan := .tail 4
def s278 : Node := (n0 Kbc 104 PN)
def p278 : Plan := .jump 21170706942 1 [Pb,Pj,Pe,Pac,Ph,PP,PaQ,PJ,Pf,Pd,Paf,Pg,Po,Pi,PaE,Pas,Pbe,PC,Par,Pr,PaC,764663233,PB,Pdq,PH,PbJ,PK,Pa,3210331393,3220676611,PaM,4860608503,5309124607,6136312513,6441353221,PaY,PcM,PbI,12272632831,PbO,Pbx,Pao] [((n0 Ke 216 21170706943),.exit)]
def s279 : Node := (n0 KaV 105 PN)
def p279 : Plan := .jump 25161726 6 [PN,PE,PF,Pb,Pj,Pe,Pac,Ph,PP,3120643,Pt,PaQ,PJ,Pf,Pba,Pd,Pbi] [((n0 [Pn,Pc,Pw,PN,PF,Pe,Pac,Ph,Pt] 170 Paf),.tail 6)]
def s280 : Node := (n0 Kbp 89 PN)
def p280 : Plan := .jump 6136312512 1 [Pb,Pj,Pe,Pac,PP,Pt,PJ,Pd,Pbi,Paf,PcY,PbC,PaN,PS,PaE,PaA,PbT,Pas,Par,1529334271,PK,Pa,Pq,PaM] [((n0 [Py,PG,Pw,Pac,PJ,Pd,PS,Pa] 179 6136312513),.jump 8378456211702 1 [9796632583,PbO,Paz,64098514231,205487273983,1047307026463,1254122061823,5016478380097] []),((n0 [Py,PG,Pw,Pac,PJ,Pd,PS] 148 6136312513),.jump 64098514230 1 [9796632583,PbO,Paz] [])]
def s281 : Node := (n0 KbB 78 PN)
def p281 : Plan := .jump 255721470 1 [PN,PE,PF,Pb,Pj,Pe,Pac,PP,Pt,PJ,Pd,Pbi,Paf,PcY,PX,PbC,PaN,PS,PaE,PaA,PbV,Pat,PbT,229600621] []
def s282 : Node := (n0 KaZ 101 PN)
def p282 : Plan := .jump 2096892 1 KK []
def s283 : Node := (n0 Kbz 80 PN)
def p283 : Plan := .jump 2096892 1 KK []
def s284 : Node := (n0 Kbt 85 PN)
def p284 : Plan := .jump 100646910 1 [PN,PE,PF,Pb,Pj,Pe,Pac,PP,PJ,Pd,Paf,PX] []
def s285 : Node := (n0 Kbq 87 PN)
def p285 : Plan := .jump 25161726 1 [PN,PE,PF,Pb,Pj,Pe,Pac,Ph,PP,PaQ,PJ,Pd] []
def s286 : Node := (n0 Kbu 77 PG)
def p286 : Plan := .jump 249726 1 [PG,PaL,Pc,Pw,PA] [((n0 Kbj 95 PN),.exit),((n0 Kbp 89 PN),.exit),((n0 Kbt 85 PN),.exit),((n0 KbB 78 PN),.exit),((n0 Kbc 104 PN),.exit),((n0 Kbg 97 PN),.exit),((n0 Kbq 87 PN),.exit),((n0 Kbz 80 PN),.exit),((n0 KaP 112 PN),.exit),((n0 KaV 105 PN),.exit),((n0 KaZ 101 PN),.exit),((n0 [73,Pn,Pp,Pl,PU,Pag,Py,Pc] 94 PN),.jump 1048572 1 Kg []),((n0 [Pn,Pp,PU,Pag,Py,Pw,PA] 95 PN),.jump 1048572 1 Kg []),((n0 [Pn,Pp,Pl,PU,Pag,Py,Pw] 88 PN),.jump 1048572 1 Kg [])]
def s287 : Node := (n0 KU 163 Pcn)
def p287 : Plan := .tail 2
def s288 : Node := (n0 KX 170 Pcn)
def p288 : Plan := .tail 2
def s289 : Node := (n0 KY 165 Pcn)
def p289 : Plan := .tail 2
def s290 : Node := (n0 KaU 115 Pak)
def p290 : Plan := .jump 2697035300862 1 [Pbv,Pa,2625623653,PcQ,PQ,5309124607,PaY,19260909631,21236498431,25561195003,PdN,38880645631,PbM,50969452543,51364515967,64100139007,74087286673,77043638527,Pcy,128184628567,136348565503,PaJ,258387912703,268173696877,313532612461,516834849703,616349108191,627065224921,677369554327,679484994751,769076472511,815511240703,Pcd,940329945343,1047307026463,1358969989501,1812461938687,1875033718783,2067355664383,2370793172983,2389460836351,2465396432767] [((n0 KY 165 Pcn),.exit),((n0 KU 163 Pcn),.exit),((n0 KX 170 Pcn),.exit)]
def s291 : Node := (n0 KZ 158 Pak)
def p291 : Plan := .tail 3
def s292 : Node := (n0 KV 163 Pak)
def p292 : Plan := .jump 34905182830590 1 [PbO,PdO,Pck,203877801793,26383967320063] []
def s293 : Node := (n0 Kr 197 Pak)
def p293 : Plan := .tail 2
def s294 : Node := (n0 Kbr 82 PG)
def p294 : Plan := .jump 1224734430 1 [Pc,Pw,PN,PE,PF,Pb,Pj,Pe,Pac,Ph,PP,3120643,PaQ,PJ,Pf,Pba,Pd,Pbu,Pu,Paf,PcC,PM,Pg,PX,49930303,Po,Pi,PaE,PcH,Pat,PY,227807011,229600621,PdE,Pas,303792127,Pbe,PC,455614021,459201241,480819901,Par,Pdi,Pr,612366631,792643321,PT,911228047,961639801,974434753,1001564671,1009327783,1009450423,PcR,PB] [((n0 KaU 115 Pak),.exit),((n0 KV 163 Pak),.exit),((n0 KZ 158 Pak),.exit),((n0 Kr 197 Pak),.exit)]
def s295 : Node := (n0 Kt PR PbM)
def p295 : Plan := .jump 1025546318430 1 [PbR,Pce,311065768543,466523598847,PbD] []
def s296 : Node := (n0 Kc 225 PbM)
def p296 : Plan := .jump 35184036545022 1 [PaW,Pce,412249747423,PbD,1099503239167] []
def s297 : Node := (n0 Ky 182 PbM)
def p297 : Plan := .jump 2051092599780 1 [PaW,Pcy,PbR,311065768543,1099503239167] []
def s298 : Node := (n0 KaW 114 Ph)
def p298 : Plan := .jump 42472996860 1 [Ph,Pai,Pf,Pal,Paj,Pd,Pbu,Pu,Paf,Pg,Po,Pv,Pi,PaE,PO,PV,PC,Pr,PaS,Pae,PT,PB,PH,Pa,Pap,Pam,3220676611,Pax,5309124607,6441353221,PaY,Pad,10585190911,12842598721,Pbx,19260909631,21170381821,21236498431,PdP,Pck,29157724927,Pcm] [((n0 Kt PR PbM),.exit),((n0 Kc 225 PbM),.exit),((n0 Ky 182 PbM),.exit)]
def s299 : Node := (n0 Kw 184 Pbn)
def p299 : Plan := .jump 115998476676342 1 [906231185407,Pcd,1099503239167,1812462370813,5419618009087,10839236018173,14499809584543,28999619182591,35184036545023,43356613285471,57999238365181,65635002324607] []
def s300 : Node := (n0 KaJ 122 Ph)
def p300 : Plan := .jump 113278896486 1 [Pv,Pi,PO,PV,Pr,Pae,PH,Pa,Pap,Pam,Pax,Pad,12842598721,PbO,Pcm,PaW,Pcy] [((n0 Kw 184 Pbn),.exit),((n0 [Pp,Pz,Pb,Pi,Pae,PbO,Pcy] 180 Pbn),.jump PcL 1 [Pbn,PdI] []),((n0 [Pp,PD,Pz,Pb,Pi,Pae,PbO] 159 Pbn),.jump PcL 1 [Pbn,PdI] [])]
def s301 : Node := (n0 [Pp,Pag,Paa,PL,PD] 73 PG)
def p301 : Plan := .jump 1728510 1 [Pc,Pz,Pb,Pe,Pac] [((n0 KaJ 122 Ph),.exit),((n0 KaW 114 Ph),.exit),((n0 [Pp,PL,PD,Pc,Pz,Pac] 103 Ph),.jump 20674200 1 Ka []),((n0 [Pp,Pag,PL,PD,Pc,Pz] 95 Ph),.jump 9492990 1 [Ph,Pai,Pf,Pal] []),((n0 [Pp,Paa,PL,PD,Pc,Pe,Pac] 118 Ph),.jump PdJ 1 [Ph,Pai,Pf,Pal,Paj,Pbu,Pu,Pg,Po,Pi,PO,PV] [((n0 [Paa,Pc,Pe,Pac,Pai,Pu,Po] 152 PC),.jump 12882796542 1 [PC,PT,PK,Pa] [])]),((n0 [Pp,Pag,Paa,PL,PD,Pc,Pe] 110 Ph),.jump 100646910 1 [Ph,Pai,Pf,Pal,Paj,Pbu,Pu,Paf,Pg,Po,Pi] []),((n0 [Pp,Paa,PL,PD,Pc,Pb,Pac] 117 Ph),.jump 25083390 1 [Ph,Pai,Pf,Pal,Paj,Pd,Pbu] []),((n0 [Pp,Pag,Paa,PL,PD,Pc,Pb] 109 Ph),.jump PbP 1 Ka [])]
def s302 : Node := (n0 KaQ Pn Pdr)
def p302 : Plan := .jump 597301428222 1 [Pa,PaM,Pao,Pbj,Pcx,206116487167,PdG,PbA] []
def s303 : Node := (n0 KbC 73 PG)
def p303 : Plan := .jump 1585222380 1 [Pb,Pdf,Pe,Ph,Pt,PaQ,PJ,6241033,Pba,Pds,Pd,Pbi,PbC,Po,95876041,PbN,PS,Pas,Px,PC,Par,Pbf,Pdj,1529334271] [((n0 [Pp,Pm,Pe,95876041,PbN] 103 Pdr),.jump 49088532990 1 [PH,PK,Pa] []),((n0 KaQ Pn Pdr),.exit),((n0 [Pn,PU,Pm,PaG,Pt,Pd,Po] 126 Pdr),.jump 32732348412 1 [Pa,PaM,PQ,PbH,12176257333,Pao] []),((n0 [Pn,PaG,Ph,Pd,PS,Px,Par] 159 Pdr),.jump 205487273982 1 [Pa,PQ,25485238081] [])]
def s304 : Node := (n0 KbD 74 PG)
def p304 : Plan := .jump 10828380 3 [PG,PaL,Pc,Pw,Pz,Pb,Pdf,Pe,Ph,Pf,6241033,9114487,Pds] [((n0 [Paa,PaG,PD,PG,Pw] 86 10828381),.tail 3),((n0 [PD,PaL,Pz,Pb,Pf,Pds] 124 10828381),.jump 4860608502 1 [Pd,Pu,Pg,Pv,PaC,PT,PB,Pa] []),((n0 [Pp,PaG,PD,PaL,Pz,Pb,Pf] 123 10828381),.jump 607576062 1 [Pd,Pbu,Pu,Pg,Pv] []),((n0 [Pp,Paa,PD,PaL,Pc,Pdf,Pe] 119 10828381),.jump 67108350 1 [Pbu,Pu] [])]
def s305 : Node := (n0 KbE 76 PG)
def p305 : Plan := .jump 3293286 1 [PG,Pc,PN,Pb,Pe,Pac,Ph,3120643] []
def s306 : Node := (n0 KbH 69 PG)
def p306 : Plan := .jump 4194270 1 [PG,PaL,Pc,Pw,PA,Pz,Pb,Pdf,Pe,Ph,Pt] []
def s307 : Node := (n0 KbI 71 PG)
def p307 : Plan := .jump 1048572 1 [PG,Pc,PA,PN,Pb] []
def s308 : Node := (n0 KbF 75 PG)
def p308 : Plan := .composite
def s309 : Node := (n0 KbJ 70 PG)
def p309 : Plan := .composite
def s310 : Node := (n0 [Pp,PU,PL,PD,PbQ] 73 PG)
def p310 : Plan := .composite
def s311 : Node := (n0 [Pp,Pl,PU,PL,PbQ] 68 PG)
def p311 : Plan := .composite
def s312 : Node := (n0 KbK 72 PG)
def p312 : Plan := .composite
def s313 : Node := (n0 [73,Pn,Pp,Pl,PU,Pag] 64 6144)
def p313 : Plan := .jump 53592 3 [Py,Pm,Paa,Ps,PL,PaG,PD,PbQ] [((n0 Kbr 82 PG),.exit),((n0 Kbu 77 PG),.exit),((n0 KbC 73 PG),.exit),((n0 KbE 76 PG),.exit),((n0 KbI 71 PG),.exit),((n0 [Pp,Pag,Paa,PL,PD] 73 PG),.exit),((n0 [Pp,Pl,Pag,Paa,PL] 68 PG),.jump 1572606 1 [Pc,PA,Pz,Pb,Pe] []),((n0 KbF 75 PG),.exit),((n0 KbD 74 PG),.exit),((n0 KbJ 70 PG),.exit),((n0 KbH 69 PG),.exit),((n0 [73,Pn,Pp,Pag,Paa,PD] 72 PG),.jump 524286 1 [PG,PaL,Pc,Pw,Pz] []),((n0 [73,Pn,Pp,Pl,Pag,Paa] 67 PG),.tail 3),((n0 [Pp,PU,PL,PD,PbQ] 73 PG),.exit),((n0 [Pp,Pl,PU,PL,PbQ] 68 PG),.exit),((n0 KbK 72 PG),.exit),((n0 [73,Pn,Pp,PU,PaG,PD] 71 PG),.tail 3),((n0 [73,Pn,Pp,Pl,PU,PbQ] 67 PG),.composite),((n0 [73,Pn,Pp,Pl,PU,PaG] 66 PG),.tail 2),((n0 [73,Pn,Pp,PU,Pag,PD] 69 PG),.tail 2)]
def s314 : Node := (n1 [Pn,Pm,Pc,PA,Pz,Pe,Ph,PP] 146 2096894)
def p314 : Plan := .next 1 [(Pci,.jump PcJ 1 [PM,Po,Pv,Pi] []),(Pbd,.jump 68718952446 1 [Pf,PbW,PM,Pg,Po,Pi,Pau,Px,PbK,PC,Pdi,Pr,767113471,PB,PK,Pa,PQ,6088963183,6136907263,6136907767,PcO,Pbl,PbH,12177925351,17043546271,49095262207,51371181313] []),(PaT,.jump 1073733342 1 [Pf,PM,Pg,Po,Pv,Pi,Pau,PbK,PC,Pdi,Pr] []),(Pf,.jump 201325000 1 [PcU,PbS,12581357,Pg,49938431,Po,Pv,75251327,Pau] [])]
def s315 : Node := (n1 [Pn,Pm,Pc,PA,Pz,Pj,Pe,Ph] 145 1728512)
def p315 : Plan := .next 2 [(PP,.exit),(Pci,.tail 2),(Pbd,.jump Pdg 1 [Pf,PbW] []),(PaT,.tail 2),(Pf,.jump Pde 1 [PcU,6290681,PbS] [])]
def s316 : Node := (n1 [Pn,Pp,Pm,Pc,PA,Pz,Pj,Pe] 132 Pct)
def p316 : Plan := .next 2 [(Ph,.exit),(PP,.jump Pdg 1 [Pci,Pbd,PaT,Pf,PcU,PbS,Pdt,PbW,12581357] []),(Pci,.tail 2),(Pbd,.tail 2),(PaT,.tail 2),(Pf,.jump Pde 1 [PcU,6290681,PbS,Pdt] [])]
def s317 : Node := (n1 [Pn,Pp,Pm,Pc,PA,Pz,Pb,Pj] 131 1048448)
def p317 : Plan := .next 1 [(Pe,.exit),(Ph,.jump Pdg 1 [PP,Pci,Pbd,Pcj,PaT,Pf,PcU,6290681,PbW,12581357,Pd] []),(PP,.jump 11828236 1 Kaw [])]
def s318 : Node := (n0 Kac 151 Pby)
def p318 : Plan := .jump 3624923876862 1 [Pby,Pau,PbK,Pbe,PH,PK,Pa,PcP,PQ,PaY,Pad,PbI,21170706943,137422045183,PaJ,235123963903,272696870911,272729643007,407761860607,453117753343,466574115871,470247931903,815523725311,Pcd,933148239871,1099376361463,1406144355337,1726517270143,1812461938687,2198746432261,2987730226633,3596604159583] []
def s319 : Node := (n0 [Pn,Pp,Py,Pc,PA,Pz,Pb,Pbc] 129 896928)
def p319 : Plan := .jump 114806622 1 [Pj,Pe,Ph,PP,Pbp,Pf,Pd,PM,Pg,Po,Pv,Pi] [((n0 Kac 151 Pby),.exit),((n0 [Pn,Pp,PA,Pz,Pj,Pe,Pbp,Pf] 144 Pby),.jump 1769996286 1 [Pby,Pau,PbK,Pbe] [])]
def s320 : Node := (n0 [Pp,Py,Pm,Pc,PA,Pz,Pb,Pbo] 135 780288)
def p320 : Plan := .jump 442444632 1 [Pj,Pe,Ph,PP,Pf,Pd,Pg,Po,Pv,Pi,199753471,Px] [((n0 [Pm,PA,Pz,Pb,Ph,PP,Pg,199753471] 172 Pbe),.jump 3287374644246 1 [Pce,821843661061,821943604231,PbD,1636380434431,2507682726271] []),((n0 [PA,Pz,Pb,Pbo,Ph,PP,Pg,Px] 179 Pbe),.jump 204547555326 1 [PB,Pa] []),((n0 [Pm,PA,Pb,Pbo,PP,Pf,Po,Pv] 173 Pbe),.jump 137437872126 1 [Pa,Pad] [])]
def s321 : Node := (n0 [Pn,Pp,Py,Pm,Pc,PA,Pz,Pb,PaP] 142 786432)
def p321 : Plan := .jump 8588877822 1 [Pj,Pe,Ph,PP,Pf,Pd,PM,Pg,Po,Pv,Pi,Pau,Px,PbK,Pbe,PC,Pdi,Pr,PdC,PB,PH,Pdu,PbJ,PK,Pa,3210331393,PcP,PQ,PaY,Pad,PcO,Pbl] []
def s322 : Node := (n1 [Pn,Pp,Py,Pm,Pc,PA,Pz,Pb] 124 PaK)
def p322 : Plan := .next 1 [(PaX,.jump Pde 1 [Pj,Pe,PP,Pca,Pf,Pd,20742103,PM] []),(Pbo,.exit),(PaP,.exit),(Pbc,.exit),(Pj,.exit),(Pe,.jump 11828236 1 [Ph,Pci,Pbd,PaT,Pf,PcU,PbS] []),(Ph,.jump 11986146 1 Kaw [])]
def s323 : Node := (n1 [Pn,Pp,Py,Pm,Pc,PA,Pz] 105 499424)
def p323 : Plan := .next 4 [(Pb,.exit),(PaX,.tail 4),(Pbo,.tail 4),(PaP,.tail 4),(Pbc,.tail 4),(Pj,.tail 4)]
def s324 : Node := (n1 [Pn,Pp,Pm,Paa,Pc,PA,PE,Pe] 125 Pct)
def p324 : Plan := .next 2 [(Ph,.next 1 [(PcU,.jump 8522760702 1 [Px,1166529607,PK,Pa,PQ] []),(PbS,.jump 4261412862 1 [PM,Po,Pi,Pau,Px,PbK,402651967,PC,Pr,1166529607,Pa] [])]),(Pci,.jump PdK 1 [Pf,PM,Pg,Pi,Px] []),(PaT,.tail 2),(Pf,.tail 2)]
def s325 : Node := (n1 [Pn,Pp,Pm,Paa,Pc,PA,PE,Pb] 124 PaK)
def p325 : Plan := .next 3 [(PaX,.jump PdH 1 [Pd,PM,Pi,Pau,Px] []),(Pbo,.jump PcJ 1 [Pf,Pd,Pg,Pi,199753471] []),(PaP,.jump 199102470 1 [Pf,Pd,PM,Pg,Pi] []),(Pbc,.jump PdK 1 [Ph,Pbp,Pf,Pd,PM,Pg,Po,Pi,Pby,Pau,PbK,PC] []),(Pe,.exit),(Ph,.tail 3),(Pci,.tail 2),(Pcj,.tail 2),(PaT,.tail 2),(Pf,.tail 2)]
def s326 : Node := (n1 [Pn,Pp,Pm,Pc,PA,PE,Pz] 110 499424)
def p326 : Plan := .next 4 [(PaX,.jump PdH 1 [PM,Pv,Pi,Pau,Px] []),(Pbo,.jump PcJ 1 [Pf,Pg,Pv,Pi,199753471] []),(PaP,.jump 199102470 1 [Pf,PM,Pg,Pv,Pi] []),(Pbc,.jump 8522758416 1 [Pbp,Pf,PM,Pg,Pv,Pi,Pby,Pau,PbK,Pr,PB,1769773471,PH,Pa,PQ,PaY,Pad] []),(Ph,.tail 4),(Pci,.tail 2),(Pbd,.tail 2),(PaT,.tail 2),(Pf,.tail 2)]
def s327 : Node := (n1 [Pn,Pp,Pm,Paa,Pc,PA,PF] 106 524222)
def p327 : Plan := .next 3 [(PaX,.tail 2),(Pbo,.tail 2),(PaP,.jump PcJ 1 [Pf,PM,Pg,Pi,Pau] []),(Pbc,.jump 1073733342 1 [Ph,Pbp,Pf,PM,Pg,Po,Pi,Pby,Pau,PbK,PC,Pr] []),(Ph,.tail 3),(Pci,.tail 2),(Pf,.tail 2)]
def s328 : Node := (n1 [Pn,Pp,Pm,Paa,Pc,PA,PE] 105 262112)
def p328 : Plan := .next 3 [(Pz,.exit),(PF,.exit),(Pb,.exit),(PaX,.tail 2),(Pbo,.tail 2),(PaP,.tail 2),(Pbc,.tail 3),(Ph,.tail 2)]
def s329 : Node := (n1 [Pn,Pp,Py,Pm,Paa,Pc,PA,Pb] 119 PaK)
def p329 : Plan := .next 3 [(PaX,.jump PbP 1 [Pj,Pe,PP,Pca,Pf] []),(Pbo,.jump PbP 1 Kba []),(PaP,.jump PbP 1 Kba []),(Pbc,.jump 4194270 1 [Pj,Pe,Ph,PP,Pbp] []),(Pj,.next 4 [(Pe,.tail 4),(Ph,.tail 3),(PP,.tail 2)]),(Pe,.tail 3)]
def s330 : Node := (n1 [Pn,Pp,Py,Pm,Paa,Pc,PA] 100 195968)
def p330 : Plan := .next 3 [(196583,.jump 199102470 1 [Pz,Pb,Pe,Ph,3145327,Pf,Pd,PM,Pg,Po,Pv,Pi] []),(PE,.exit),(Pz,.exit),(Pb,.exit),(PaX,.tail 2),(Pbo,.tail 2),(PaP,.tail 3),(Pbc,.tail 2)]
def s331 : Node := (n0 KO 160 Pcf)
def p331 : Plan := .tail 3
def s332 : Node := (n0 Ki 197 Pcf)
def p332 : Plan := .tail 2
def s333 : Node := (n0 Ko PR Pcf)
def p333 : Plan := .tail 2
def s334 : Node := (n0 [Pn,Pp,Pl,Pc,Pz,PF,Pb,Pbc] 128 896928)
def p334 : Plan := .jump 169366418760 1 [Pe,Ph,Pt,Pbp,Pf,Pd,PM,Pg,Po,Pv,Pi,PbN,PS,Pby,PC,Pr,Pbf,Pdj,PB,PH,Pch,PK,Pa,Pq,PQ,6420658807,PaY,Pad,PcO,Pbl,Pcl,21971123791,PdP,25485238081,PZ,PaD,Pdl,PaW,Pah,PaV,Pbn,PaJ] [((n0 KO 160 Pcf),.exit),((n0 Ko PR Pcf),.exit),((n0 Ki 197 Pcf),.exit)]
def s335 : Node := (n0 [Pn,Pl,Pm,Pc,Pz,PF,Pb,PaX] 133 648192)
def p335 : Plan := .jump 3210739710 1 [Pe,Pca,Pt,Pf,Pd,20742103,PM,Pg,Pv,Pi,PbN,PS,Px,Pr,Pdj,PB,Pch,PK,Pa] []
def s336 : Node := (n1 [Pn,Pp,Pl,Pm,Pc,Pz,PF,Pb] 123 PaK)
def p336 : Plan := .next 3 [(PaX,.exit),(Pbo,.jump 199753470 1 [Pe,Ph,Pt,Pf,Pd,Pg,Po,Pv,Pi,PS] []),(PaP,.jump PdJ 1 [Pe,Ph,Pt,Pf,Pd,PM,Pg,Po,Pv,Pi,PbN,PS,Px] []),(Pbc,.exit),(Pe,.jump Pde 1 [Pcu,Ph,Pbd,Pt,PaT,3876491,Pf,PbS,Pdt,PbW,18665951,Pdh,PM] []),(Pcu,.tail 3),(Ph,.jump PbP 1 [Pbd,Pt,Pcj,PaT,Pf,PbW] []),(Pbd,.tail 2),(Pt,.tail 2)]
def s337 : Node := (n1 [Pn,Pp,Pl,Pm,Pc,Pz,PF] 104 524222)
def p337 : Plan := .next 2 [(Pb,.exit),(PaX,.tail 2),(Pbo,.tail 2),(PaP,.tail 2),(Pbc,.tail 2)]
def s338 : Node := (n1 [Pn,Pp,Pl,Pm,Pc,PE,Pz] 103 499424)
def p338 : Plan := .next 1 [(PF,.exit),(Pb,.jump PbP 1 [PaX,Pbo,PaP,Pbc,Pe,Pcu,Ph,Pca,Pbd,Pt,Pcj,Pbp,PaT,3876491,Pf,5381561,PbS,7778291,9363443,9437171,Pdt,PbW] [])]
def s339 : Node := (n1 [Pn,Pp,Pl,Pm,Paa,Pc,PE] 98 262112)
def p339 : Plan := .next 1 [(Pz,.exit),(PF,.jump 18665950 1 [Pb,PaX,Pbo,PaP,Pbc,Pe,Pcu,Ph,Pca,Pt,Pcj,Pbp,PaT,3876491,Pf,5381561,PbS,7778291,9363443,9437171,Pdt,Pd] []),(Pb,.jump 5381560 1 [PaX,Pbo,PaP,Pbc,Pe,Pcu,Ph,Pca,Pt,Pcj,Pbp,PaT,3876491,Pf] [])]
def s340 : Node := (n0 KH 172 Pcg)
def p340 : Plan := .tail 4
def s341 : Node := (n0 Ku 186 Pcg)
def p341 : Plan := .tail 4
def s342 : Node := (n0 [Pp,Pl,Py,Pm,Paa,Pc,PcX] 102 195072)
def p342 : Plan := .jump 600050952 4 [PA,PE,Pz,PF,Pb,Pj,Pe,Ph,PP,Pt,Pf,12484543,Pd,Pg,Pcr,Po,Pv,Pi,PaN,PS,Px,Pbe,PC,Pr] [((n0 [Pm,Paa,PA,PP,Pf,12484543,Po] 146 Pcg),.tail 3),((n0 KH 172 Pcg),.exit),((n0 [Pm,PcX,Pz,Pe,PP,Pt,Pf,Po] 169 Pcg),.tail 4),((n0 Ku 186 Pcg),.exit)]
def s343 : Node := (n1 [Pn,Pp,Pl,Py,Pm,Pc,Pz] 98 499424)
def p343 : Plan := .next 1 [(Pb,.next 4 [(PaX,.tail 3),(Pbo,.tail 4),(PaP,.tail 4),(Pbc,.tail 3),(Pj,.tail 3),(Pe,.tail 2)])]
def s344 : Node := (n1 [Pn,Pp,Pl,Py,Pm,Paa,Pc] 93 PbG)
def p344 : Plan := .next 4 [(160781,.jump 2147477502 1 [PA,PE,Pz,PF,Pb,Pj,Pe,PP,Pt,Pf,Pd,Pg,Pcr,Pv,Pi,PaN,PS,Px,Pr,Pcg,PdC,PB,1166529607,PbJ] []),(PcX,.exit),(PA,.exit),(196583,.jump 3145326 1 [Pz,Pb,Pe,Ph,Pt] []),(PE,.exit),(Pz,.exit),(Pb,.tail 4)]
def s345 : Node := (n1 [Pn,Pp,Pm,Paa,PA,PE] 88 262112)
def p345 : Plan := .next 4 [(Pz,.next 3 [(PF,.next 4 [(Pb,.tail 4)]),(Pb,.tail 3)]),(PF,.tail 4),(Pb,.tail 2)]
def s346 : Node := (n1 [Pn,Pp,Py,Pm,Paa,PA] 83 195968)
def p346 : Plan := .next 4 [(196583,.tail 4),(PE,.exit),(Pz,.tail 4),(Pb,.tail 2)]
def s347 : Node := (n1 [Pl,Py,Pm,Paa,PG] 77 53594)
def p347 : Plan := .next 6 [(Pbc,.jump 109758462 1 [Pt,Pbp,Pcr,PaN,PS] []),(Pj,.tail 6),(Pt,.tail 2)]
def s348 : Node := (n0 [Pp,Pl,Py,Pm,Paa,PcX] 85 195072)
def p348 : Plan := .jump 2096892 1 [PA,PE,Pz,PF,Pb,Pj,Pe,Ph] []
def s349 : Node := (n1 [Pn,Pp,Pl,Py,Pm,Paa] 76 15608)
def p349 : Plan := .next 3 [(PG,.exit),(81023,.jump PdH 1 [Pc,PA,PE,Pz,PF,Pb,Pj,Pe,PP,Pt,Pf,Pd,PM,Pg,Pcr,Pv,Pi,82967551,PbN,PaN,PS,165935101,Pau,Px] []),(Pc,.exit),(160781,.jump 3135486 1 [PA,PE,Pz,PF,Pb,Pj,Pe,PP] []),(PcX,.exit),(PA,.exit),(196583,.tail 3),(PE,.next 4 [(Pz,.tail 4),(PF,.tail 3),(Pb,.tail 2)]),(Pz,.tail 3)]
def s350 : Node := (n0 Kj 200 Pao)
def p350 : Plan := .jump 21749445558270 1 [42147515653,205487273983,272729643007,1244199383071,8796067856383] []
def s351 : Node := (n0 [Pn,Pl,PU,Pm,Ps,81023] 81 81024)
def p351 : Plan := .jump 16366174206 1 [Pc,PA,PN,Pb,Pe,Pt,PJ,Pf,Pba,Pd,Pbi,PM,Pk,Pg,PbC,PcF,Pbs,Pi,82967551,PbN,PS,Pat,165935101,Pau,Pas,Px,PbK,496184851,Par,Pr,Pcg,658554943,764663233,Pdj,974434753,992369701,1022698591,PB,1529334271,1984739401,PaH,PK,Pa,Pq,PcQ,PaM,PQ,PbL,5309923231,PcO,Pbl,PbH,Pcl,14532999127,PdO] [((n0 Kj 200 Pao),.exit)]
def s352 : Node := (n1 [Pn,Pm,Ps,Pb,Ph,PJ,Pu] 131 Pcp)
def p352 : Plan := .next 1 [(Pk,.jump Pdv 1 [Px,799013387,799014911,PT,PdL,1327496447] []),(47947763,.jump 155524923390 1 [Po,Pbs,Px,PC,767164207,PT,Pa,PQ,PbH,17042530303,24549254623,Pck,38874111481,Pdm] []),(49929287,.jump 102255179742 1 [Po,Px,PC,PT,Pa,3195474367,Pck] []),(49938431,.jump 130905387012 1 [Po,Px,PC,PT,Pa,Pck,Pdm] []),(Po,.jump 9588160642 1 [Pbs,Px,399434297,PC,799013387,799014911,PT,PdL,1597737187,Pa,3195474431,Pdw,PcQ,PQ] [])]
def s353 : Node := (n1 [Pn,Pm,Ps,PD,Ph,PJ,Pd] Pn Pbq)
def p353 : Plan := .jump 21970699822 1 [47947763,49929287,49938431,Po,Pbs,Pbg,Px,399434297,PC,597298271,767164207,799014911,1327496447,1597737187,Pa,3195474367,3195474431,PcQ,PQ,4793211551,6420172567,9588178931,PbH,10619971367,17042530303,19172846243,21074006111] []
def s354 : Node := (n1 [Pn,Pm,Ps,PD,Pb,Ph,PJ] 122 3995648)
def p354 : Plan := .next 2 [(12482321,.jump 102741573630 1 [Px,Pa] []),(Pd,.exit),(Pu,.exit),(Pk,.jump 9588178930 1 [37625087,47947763,49938431,Po,150500347,Px,PC,597298271,767164207,799013387,799014911,PdL,1327496447,Pa,Pdw,PcQ,PQ,6441271103,9588160643] []),(37625087,.jump Pdv 1 [Po,Pbs,150500347,Px,PC] []),(47947763,.jump 767164206 1 [Po,Pbs,Px,PC] []),(49929287,.tail 2),(49938431,.tail 2),(Po,.tail 2)]
def s355 : Node := (n1 [Pn,PU,Pm,Ps,PD,Pb,Ph] 111 1728512)
def p355 : Plan := .next 3 [(Pcj,.jump 9720307710 1 [PcF,Pbs,201326143,Pas,Px,Par,1022698591,Pa,PaM,PQ,6420172567] []),(PaT,.jump 32726354430 1 [Pu,Pk,Po,PcF,Pbs,Pas,PC,Par,PT,1022698591,Pa,PaM,PQ,6420172567,Pao,17042530303,Pck] []),(PJ,.exit),(Pba,.jump PcJ 1 [Pd,Pu,Pk,37625087,Po,Pbg,150500347] []),(12482321,.tail 3),(Pd,.tail 3)]
def s356 : Node := (n1 [Pn,Pp,PU,Pm,Ps,PD,Pb] 98 PaK)
def p356 : Plan := .next 2 [(Ph,.exit),(Pcj,.jump 63918660 1 [PaQ,PJ,Pba,Pbu,Pu,Pk] []),(PaQ,.jump PbP 1 [PaT,12482321] []),(PaT,.jump 63918660 1 [PJ,Pba,Pd,Pbu,Pu,Pk] []),(PJ,.jump 37625086 1 [Pdt,12482321,Pd,Pbu,Pu,Pk] []),(Pba,.tail 2)]
def s357 : Node := (n1 [Pn,Pp,PU,Pm,Ps,PD] 79 48992)
def p357 : Plan := .next 2 [(PcK,.jump 255721470 1 [PJ,Pba,Pbu,Pu] []),(Pb,.exit),(587891,.jump 55312350 1 [Ph,PaQ,PJ,Pba,Pk] []),(PaX,.jump 20742102 1 [Pca,PJ,Pba] []),(749183,.tail 2),(Pbo,.jump 20674200 1 [Ph,PaQ,PJ] []),(PaP,.jump 20674200 1 [Ph,PaQ,PJ,Pba] []),(Pbc,.jump 20674200 1 [Ph,PaQ,Pbp,PJ,Pba] []),(Ph,.tail 2)]
def s358 : Node := (n1 [Pn,Pp,Pm,Ps,Pc,PA,PN] 105 249728)
def p358 : Plan := .next 1 [(PcK,.jump Pdg 1 [Pb,Pe,Ph,Pf,Pd] []),(Pb,.next 3 [(PaX,.jump Pdg 1 [Pe,Pca,Pf,Pd,20742103] []),(Pbo,.jump Pde 1 [Pe,Ph,Pf,Pd,Pk] []),(PaP,.jump 33548286 1 [Pe,Ph,Pf,Pd,PM] []),(Pbc,.jump Pdg 1 [Pe,Ph,Pbp,Pf,Pd] []),(Pe,.tail 3),(1498361,.tail 2),(Ph,.tail 2)])]
def s359 : Node := (n1 [Pn,Pp,PU,Pm,Ps,Pc,PA] 98 195968)
def p359 : Plan := .next 3 [(PN,.exit),(PcK,.tail 3),(Pb,.tail 3)]
def s360 : Node := (n0 [Pl,PU,Pm,Ps,Pc,160781] 92 160782)
def p360 : Plan := .jump 3995646 1 Kbh [((n0 [Pm,Ps,Pc,160781,PA,PN] 106 PJ),.jump 42147774462 1 [Pf,Pk,Pg,Pi,Pat,Px,Pr,PB,PaH,Pa,PbL,PdO] [((n0 [Pm,Ps,160781,PA,Pat,PB] 128 42147774463),.jump 2016497294526 1 [42147774463,126031080907,337182195703] [])])]
def s361 : Node := (n1 [Pn,Pp,Pl,PU,Pm,Ps,Pc] 91 PbG)
def p361 : Plan := .next 4 [(160781,.exit),(PcX,.jump 3135486 1 Kbi []),(PA,.exit),(PN,.tail 4),(PcK,.tail 2),(Pb,.tail 2)]
def s362 : Node := (n1 [Pl,PU,Pm,Ps,PG,Pb] 94 PaK)
def p362 : Plan := .next 2 [(749183,.jump 2147477502 1 [Pe,Pt,Pd,Pk,PS,PaA,191790847,Px] []),(PaP,.jump 100335582 1 [Pe,Pt,PJ,Pd,Pbi,Pk,PbC,PcF] []),(Pbc,.jump 63918660 1 [Pe,Pt,Pbp,PJ,Pd,Pbi,Pk,PbC] [((n0 [PU,Ps,PG,Pe,Pt,Pbp] 113 PcF),.jump 1047243358206 1 [PK,Pa,PaM,Pao,Paz,Pbj,65452709887,112372087423,Pcx,261810839551,PdG,PbA,470247931903] []),((n0 [Ps,PG,Pbc,Pe,Pt,PJ] 122 PcF),.jump 2147477502 1 [PS,PaA] [])]),(Pe,.jump 23895846 1 [Pcu,Pt,PaT,PJ,PbS,Pdh,20579711] []),(Pt,.tail 2)]
def s363 : Node := (n1 [Pl,PU,Pm,Ps,PG] 75 53594)
def p363 : Plan := .next 1 [(PN,.jump 75251710 1 [Pt,PaT,Pdh,20579711,Pk,37625843,41159423] []),(PcK,.jump 255721470 3 [Pb,Pe,Pt,PJ,Pd,Pbi,PbC,PS,PaA] [((n0 [Pm,PG,PcK,Pd,PbC] 106 Pas),.tail 3)]),(Pb,.exit)]
def s364 : Node := (n1 [Pn,Pp,Pl,PU,Pm,Ps] 74 16382)
def p364 : Plan := .next 4 [(48767,.jump 55312350 1 [Pb,Pe,Ph,3121087,Pt,PaQ,PJ,Pd,Pbi,Pk,41159347,PbC] []),(PD,.exit),(PG,.exit),(81023,.exit),(Pc,.exit),(160781,.jump 3995646 1 Kbh []),(PcX,.jump 3135486 1 Kbi []),(PA,.tail 4),(PN,.tail 3)]
def s365 : Node := (n0 KaK 119 Pj)
def p365 : Plan := .jump 130929393630 1 [Pe,Ph,PaQ,PJ,Pf,Pba,Pd,PM,Pg,Po,Pi,Pas,Px,PC,Par,Pr,PB,Pdq,PH,Pdu,Pch,PK,Pa,2407890943,PcQ,PaM,PQ,PaY,PcO,Pbl,PbH,13383920743,15752991607,Pao,18350762623,PdP,Pbj,39182374423,Pdl,PaW,107914398751,Pbn] []
def s366 : Node := (n0 Kb 236 3624942025063)
def p366 : Plan := .tail 3
def s367 : Node := (n0 Kaq 137 PcR)
def p367 : Plan := .jump 3624942025062 1 [PcR,1769773471,PH,Pdu,PK,Pa,PaM,PQ,PbH,Pao,Pbj,65456455807,73402910023,Pcx,PdB,252047383381,PdG,PbA,272729643007,313498161247,431603505061,453062008831,453117753343,549686607871,597301428223,863207010121,906124017661,Pcd,Pdx,2034961606471,2094606583807,3453262757887] [((n0 Kb 236 3624942025063),.exit)]
def s368 : Node := (n0 KaF 121 Pj)
def p368 : Plan := .jump 1022757120 1 [Pe,Ph,PaQ,PJ,Pf,PbZ,Pba,Pd,PM,Pg,Po,Pi,Pas,Px,PC,Par,Pr] [((n0 Kaq 137 PcR),.exit),((n0 [Pn,Pp,PU,Pm,PE,Pe,PbZ,Pi] 134 PcR),.jump 65456455806 1 [PcR,1769773471,PH,Pdu,PK,Pa,PaM,PQ,PbH,Pao,Pbj] [])]
def s369 : Node := (n0 Kae 155 PaH)
def p369 : Plan := .tail 3
def s370 : Node := (n0 Kal 149 PaH)
def p370 : Plan := .tail 2
def s371 : Node := (n0 Kaf 160 PaH)
def p371 : Plan := .tail 4
def s372 : Node := (n0 KaR 126 PaH)
def p372 : Plan := .tail 4
def s373 : Node := (n0 Kax 137 PaH)
def p373 : Plan := .tail 3
def s374 : Node := (n0 Kay 141 PaH)
def p374 : Plan := .tail 3
def s375 : Node := (n0 KaG 123 Pj)
def p375 : Plan := .jump 2045763582 1 [Pj,Pe,Ph,PP,Pf,PbZ,Pd,PM,Pg,Po,Pi,PcH,Pat,Px,Pbe,PC,Pdi,Pr,PdC,PB,PH,Pdu] [((n0 Kae 155 PaH),.exit),((n0 Kay 141 PaH),.exit),((n0 KaR 126 PaH),.exit),((n0 Kal 149 PaH),.exit),((n0 Kaf 160 PaH),.exit),((n0 Kax 137 PaH),.exit)]
def s376 : Node := (n0 KaX 112 Pj)
def p376 : Plan := .tail 6
def s377 : Node := (n0 Kbd 103 Pj)
def p377 : Plan := .jump 511442940 1 [Ph,PaQ,PJ,Pf,PbZ,Pba,PM,Pg,Po,Pi,Pas,Px,PC] []
def s378 : Node := (n0 KaL 120 Pj)
def p378 : Plan := .jump PcJ 1 [Pj,Pe,Ph,PP,Pf,Pd,PM,Pg,Po,Pi,PcH,Pat] []
def s379 : Node := (n0 Kbm 93 Pj)
def p379 : Plan := .tail 6
def s380 : Node := (n0 Kbk 102 Pj)
def p380 : Plan := .tail 5
def s381 : Node := (n0 KaS 116 Pj)
def p381 : Plan := .jump PbP 1 [Pj,Pe,Ph,PP,PaQ,PJ,Pf,PbZ,Pba] []
def s382 : Node := (n0 KaM 118 Pj)
def p382 : Plan := .jump PbP 1 [Pe,Ph,PaQ,PJ,Pf,Pba] []
def s383 : Node := (n0 Kbb 106 Pj)
def p383 : Plan := .jump Pde 1 [Ph,Pf,PM] []
def s384 : Node := (n0 Kbf 107 Pj)
def p384 : Plan := .tail 2
def s385 : Node := (n0 Kbe 104 Pj)
def p385 : Plan := .jump Pdg 1 [Pj,Ph,PP,Pf,PbZ] []
def s386 : Node := (n0 Kbl 101 Pj)
def p386 : Plan := .tail 3
def s387 : Node := (n0 KaY 112 Pj)
def p387 : Plan := .jump PbP 1 [Pe,Ph,PbZ] []
def s388 : Node := (n0 Kbv 89 Pj)
def p388 : Plan := .tail 2
def s389 : Node := (n0 [Pn,Pp,PU,Py,Pm,PbE] 75 18372)
def p389 : Plan := .jump 1048446 1 [PG,Pcw,Pc,PN,PE,PF,Pb,PbB] [((n0 KaX 112 Pj),.exit),((n0 Kbm 93 Pj),.exit),((n0 Kbv 89 Pj),.exit),((n0 Kbf 107 Pj),.exit),((n0 Kbk 102 Pj),.exit),((n0 Kbl 101 Pj),.exit),((n0 Kbb 106 Pj),.exit),((n0 KaG 123 Pj),.exit),((n0 KaL 120 Pj),.exit),((n0 Kbe 104 Pj),.exit),((n0 KaK 119 Pj),.exit),((n0 Kbd 103 Pj),.exit),((n0 KaF 121 Pj),.exit),((n0 KaM 118 Pj),.exit),((n0 KaS 116 Pj),.exit),((n0 KaY 112 Pj),.exit)]
def s390 : Node := (n1 [Pn,Pp,Pl,PU,Py,Pm] 73 9344)
def p390 : Plan := .next 5 [(Paa,.exit),(Ps,.exit),(PbE,.exit),(48767,.jump 524220 1 [PD,Pc,PA,PN,PE] []),(PD,.tail 5),(PG,.tail 2),(81023,.tail 2),(Pc,.tail 2)]
def s391 : Node := (n1 [Pl,Pz,Pd,Pk,PC,Pr,Pap] 178 2430205928)
def p391 : Plan := .tail 4
def s392 : Node := (n1 [Pl,Pz,Pd,Pk,PV,PC,Pr] 175 536866808)
def p392 : Plan := .next 4 [(Pa,.tail 4),(Pap,.exit),(Pq,.tail 3)]
def s393 : Node := (n1 [Pl,Pz,Pd,Pk,Pi,PV,PC] 172 442498808)
def p393 : Plan := .next 3 [(Pr,.exit),(805300211,.jump 51371835390 1 [Pa,Pap,Pq,PZ,Pcm] []),(Pa,.tail 3),(2408054783,.tail 2),(Pap,.tail 2)]
def s394 : Node := (n1 [Pl,Pz,Pd,Pk,Po,Pi,PV] 169 303775742)
def p394 : Plan := .next 4 [(PC,.exit),(Pr,.tail 4),(805300211,.tail 3),(Pa,.tail 2)]
def s395 : Node := (n1 [Pl,Pz,Pd,Pk,Po,Pi,PO] 168 151887872)
def p395 : Plan := .next 3 [(PV,.exit),(PC,.tail 3)]
def s396 : Node := (n1 [Pl,PL,Pz,Pd,Pk,Po,Pi] 155 Pcq)
def p396 : Plan := .next 3 [(PbY,.jump PcL 1 [Pa,Pam,Pax,PbR,2051092599781] []),(Pbg,.jump 102743670780 1 [PC,Pr,Pae,Pa,Pam,Pq,Pax,PZ,25769752831,PaD,PcG,Pah] []),(PO,.exit),(PC,.tail 3),(Pr,.tail 2)]
def s397 : Node := (n1 [Pl,Pc,Pd,Pk,Pv,PV,PC] 170 442498808)
def p397 : Plan := .next 5 [(Pa,.tail 5),(2408054783,.tail 2),(Pap,.tail 3)]
def s398 : Node := (n1 [Pl,Pc,Pd,Pk,Po,Pv,PV] 167 303775742)
def p398 : Plan := .next 2 [(402650111,.jump PdQ 1 [Pa,Pap,Pq,Pad,PZ] []),(PC,.exit),(Pa,.tail 2)]
def s399 : Node := (n1 [Pl,Pc,Pd,Pk,Po,Pv,PO] 166 151887872)
def p399 : Plan := .next 2 [(PV,.exit),(402650111,.jump 51371835390 1 [PC,Pa,Pq,Pad,PZ] []),(PC,.tail 2)]
def s400 : Node := (n1 [Pl,PL,Pc,Pd,Pk,Po,Pv] 153 63926144)
def p400 : Plan := .next 3 [(PbY,.jump 155533180926 1 [Pa,Pam,Pax,Pad,PaW] []),(Pbg,.jump 824632090590 1 [PC,Pae,Pa,Pam,Pq,Pax,Pad,PZ,25769752831,PaD,PcG,PaW,Pah,PaV,PbR,Pcf,412316045311] []),(PO,.exit),(402650111,.tail 3),(PC,.tail 2)]
def s401 : Node := (n1 [Pl,PL,Pc,Pz,Pd,Pk,Po] 146 55312352)
def p401 : Plan := .next 4 [(Pv,.exit),(Pi,.exit),(PbY,.jump 2430205926 1 [PO,PV,PC,Pae,Pa] []),(Pbg,.tail 4),(PO,.tail 3)]
def s402 : Node := (n1 [Pl,PL,Ph,Pd,Pk,Pv,Pi] 157 Pcq)
def p402 : Plan := .next 5 [(PbY,.jump PcS 1 [Pr,Pae,Pa,Pam,Pax] []),(Pbg,.jump 1244265435102 1 [PO,PV,Pr,Pae,Pa,Pap,Pam,Pq,Pax,Pad,PZ,25769752831,Pcm,PaD,PcG,Pah,PaV,PbR,Pce,412316045311,622132717567,824632090591,PbD,1025546318431] []),(PO,.tail 5)]
def s403 : Node := (n1 [Pl,PL,Pc,Ph,Pd,Pk,Pv] 148 63926144)
def p403 : Plan := .next 3 [(Pi,.exit),(PbY,.tail 3),(Pbg,.tail 3),(PO,.tail 2)]
def s404 : Node := (n1 [Pl,PL,Pc,Pz,Ph,Pd,Pk] 141 33548288)
def p404 : Plan := .next 5 [(Po,.exit),(Pv,.exit),(Pi,.tail 5),(PbY,.tail 2),(Pbg,.tail 2)]
def s405 : Node := (n1 [Pl,Ps,PL,Pc,Pd,Po,Pv] 142 63926144)
def p405 : Plan := .next 3 [(Pi,.next 3 [(PbY,.jump 4860411900 1 [PO,PV,PC,Pr,Pae,Pa,Pap,Pam] []),(Pbg,.jump Pdv 1 [PO,PV,PC,Pr,Pae] []),(PO,.tail 3)]),(PbY,.tail 3),(Pbg,.tail 2)]
def s406 : Node := (n1 [Pl,Ps,PL,Pc,Pz,Pd,Po] 135 55312352)
def p406 : Plan := .next 4 [(Pv,.exit),(Pi,.tail 4)]
def s407 : Node := (n1 [Pl,Ps,PL,Pc,Pz,Ph,Pd] 130 Pbq)
def p407 : Plan := .next 4 [(Pk,.exit),(Po,.exit),(Pv,.tail 4),(Pi,.tail 2)]
def s408 : Node := (n1 [Pl,Ps,Pb,Ph,Paj,Pv,Pi,Pa] 181 Pbb)
def p408 : Plan := .jump 51371835390 1 [2408054783,Pq,Pdw,Pad,PdR,19327315961,24547638911,PZ,38528876531] [((n0 [Ps,Ph,Paj,Pi,Pa,Pq,Pdw,Pad] 220 PaD),.jump PcL 1 [Pdm,Pah,206158036927,Pce,PcA,PbD,Pdz] []),((n0 [Ps,Ph,Paj,Pv,Pi,Pa,PdR,PZ] 218 PaD),.jump PcL 1 [Pdm,Pce,PcA,PbD,Pdz] []),((n0 [Ps,Ph,Paj,Pv,Pi,Pa,Pq,PdR] 215 PaD),.jump 1244037484566 1 [Pdm,Pah,Pce,PcA,PbD] [])]
def s409 : Node := (n1 [Pl,Ps,Pb,Ph,Paj,Pv,Pi] 150 Pcq)
def p409 : Plan := .next 1 [(805300211,.jump 79632980246526 1 [PcA,PbD,Pdz,1354931374591,4976149938271,Pdy,21678901993471,52604659105783] []),(PdL,.jump 134038291005822 1 [PcA,PbD,Pdz,1354931374591,2199006445567,4976149938271,21678901993471,79632980246527] []),(1327496447,.jump 1244037484566 1 [Pa,Pq,Pad,PZ,PaD,84959772607,Pah,PaV,116270153767,205449715711,PcA,410899431421] []),(Pa,.exit),(Pq,.jump 38528876530 1 [Pdw,Pad,PdR,19327315961,24547638911,PZ] [])]
def s410 : Node := (n1 [Pl,Ps,Pc,Pb,Ph,Paj,Pv] 141 63926144)
def p410 : Plan := .next 2 [(Pi,.exit),(PbY,.tail 2)]
def s411 : Node := (n1 [Pl,Pc,Pz,Pb,Ph,Paj,Pk] 145 33548288)
def p411 : Plan := .tail 4
def s412 : Node := (n1 [Pl,Ps,Pc,Pz,Pb,Ph,Paj] 134 9492992)
def p412 : Plan := .next 4 [(Pk,.exit),(Po,.tail 3),(Pv,.exit),(Pi,.tail 4)]
def s413 : Node := (n1 [Pl,Ps,PL,Pc,Pz,Pb,Ph] 125 1728512)
def p413 : Plan := .next 5 [(Paj,.exit),(Pd,.exit),(Pk,.tail 5),(Po,.tail 4),(Pv,.tail 2)]
def s414 : Node := (n1 [Pp,Pd,Pk,Pg,Pv,PS,PO] 172 151887872)
def p414 : Plan := .next 2 [(PdM,.jump 906238099032 1 [805300003,PH,Pa,Pad,205487273983] []),(PV,.next 3 [(805300007,.jump PdQ 1 [PH,Pa,Pap,Pad] []),(PB,.jump 24547638910 1 [PH,Pa,Pap,4816107983,6441271103,Pad,14581235567] []),(PH,.tail 3),(Pa,.tail 2)]),(805300007,.tail 2),(PB,.tail 2)]
def s415 : Node := (n1 [Pp,PL,Pd,Pk,Pg,Pv,PS] 159 100335584)
def p415 : Plan := .next 4 [(Pbg,.jump 4860411900 1 [Pae,PB,PH,Pa,Pam] []),(PO,.exit),(PdM,.tail 4)]
def s416 : Node := (n1 [Pp,PL,Pt,Pd,Pk,Pg,Pv] 154 63926144)
def p416 : Plan := .next 4 [(PS,.exit),(Pbg,.jump Pdv 1 [PO,PV,Pae,PB,PH] []),(PO,.tail 4)]
def s417 : Node := (n1 [Pp,PL,Pz,Pt,Pd,Pk,Pg] 147 Pco)
def p417 : Plan := .next 4 [(37625843,.jump 14499809584542 1 [PO,PV,602013487,Pae,PB,PH,Pa,Pap,Pam,Pax,19264431583,Pcm,128193362701,PbR,PdI,226557735583,622132717567,Pcd,1244265435103,1812461884663,2488530894847,7249890535423,PdA,14499695077303] []),(Pv,.exit),(PS,.tail 4),(Pbg,.tail 2),(PO,.tail 2)]
def s418 : Node := (n1 [Pp,PL,Pz,Pt,Pf,Pd,Pk] 144 33548288)
def p418 : Plan := .next 4 [(Pg,.exit),(37625843,.jump 1769996286 1 [Pv,PO,PV,602013487,Pae] []),(Pv,.tail 4),(PS,.tail 2)]
def s419 : Node := (n1 [Pp,Ps,PL,Pz,Pt,Pf,Pd] 133 Pbq)
def p419 : Plan := .next 5 [(Pdh,.jump 137437872126 1 [Pk,Pg,Pv,PO,PV,Pae,PB,PH,Pa,Pap,Pam,Pax,PaY,Pad,Pdn,Pcm,128193362701] []),(Pk,.exit),(Pg,.tail 5),(37625843,.tail 2),(Pv,.tail 3)]
def s420 : Node := (n1 [Pp,Ps,Pz,Pb,Pt,Paj,Pg] 140 Pco)
def p420 : Plan := .next 3 [(Pv,.next 3 [(PdM,.jump 311066329086 1 [805300003,PH,Pa,Pad,Pdn] []),(663627071,.tail 2),(663747341,.tail 2),(PdL,.tail 3),(PB,.tail 3)]),(PS,.tail 3)]
def s421 : Node := (n1 [Pp,Ps,Pz,Pb,Pt,Pf,Paj] 137 9492992)
def p421 : Plan := .next 3 [(Pk,.tail 3),(Pg,.exit),(37625843,.jump PcS 1 [Pv,602013487,PH,Pa,PaY] []),(Pv,.tail 2)]
def s422 : Node := (n1 [Pp,Ps,PL,Pz,Pb,Pt,Pf] 128 PcV)
def p422 : Plan := .next 4 [(7119743,.jump PcS 1 [Pv,PS,PH,Pa,PaY] []),(Paj,.exit),(Pd,.exit),(Pdh,.jump 607551486 1 [Pk,Pg,Pv,PO,PV] []),(Pk,.tail 4),(Pg,.tail 3)]
def s423 : Node := (n1 [Pp,Ps,PL,Pc,Pz,Pb,Pt] 123 3135488)
def p423 : Plan := .next 4 [(Pcj,.jump PdQ 1 [Pk,Pv,Pi,PS,PO,201326143,PV,Pr,Pae,PH,Pa,Pap,Pam,PbL,Pax,Pad,Pdn] []),(Pf,.exit),(7119743,.jump 67108350 1 [Pd,28478971,Pk,56957941,Pv] []),(Paj,.tail 4),(Pd,.tail 2)]
def s424 : Node := (n1 [Pp,Pl,Ps,Pz,Pal,Pd,Pi] 134 Pcq)
def p424 : Plan := .next 4 [(124047743,.tail 2),(Pr,.tail 4),(PaS,.tail 3),(Pbf,.tail 2)]
def s425 : Node := (n1 [Pp,Pl,Ps,Pc,Pz,Pal,Pd] 125 Pbq)
def p425 : Plan := .next 5 [(Pv,.tail 5),(Pi,.exit),(PbY,.tail 2),(Pbg,.tail 3)]
def s426 : Node := (n1 [Pp,Pl,Ps,Pc,Pz,Pb,Pal] 120 4746494)
def p426 : Plan := .next 6 [(Pd,.exit),(Pk,.tail 6),(Pv,.tail 3),(Pi,.tail 2)]
def s427 : Node := (n1 [Pp,Pl,Ps,Pz,Pb,Pai,Pg] Pn Pco)
def p427 : Plan := .next 1 [(Pv,.next 3 [(124047743,.tail 3),(PdM,.jump PcS 1 [Pbf,805300003,PH,Pa,Pq] []),(455663423,.jump PcS 1 [Pbf,PB,PH,Pa,Pq] []),(Pbf,.tail 2)])]
def s428 : Node := (n1 [Pp,Pl,Ps,Pz,Pb,Pai,Pf] 124 PcV)
def p428 : Plan := .next 4 [(Pk,.tail 4),(Pg,.exit),(Pv,.tail 2)]
def s429 : Node := (n1 [Pp,Pl,Ps,Pc,Pz,Pb,Pai] 119 2373248)
def p429 : Plan := .next 2 [(3876491,.jump 4294148100 1 [Pk,Pv,Pi,Pr,Pa] []),(Pf,.exit),(Pal,.exit),(Pd,.tail 2)]
def s430 : Node := (n0 Kas 134 Pa)
def p430 : Plan := .jump 210419037698046 2 [Pa,Pam,Pq,Pax,6136907263,PZ,PaD,PcG,Pah,PaV,PbR,226557735583,311065768543,Pcd,1294887432703,1812461884663,2488530894847,Pdy,PdA,10839457263913,12568362104377,13151189859967,14499695077303,14499809584543,28999619182591,52604659105783,57999238365181,65635002324607,115998476676343,131270004649213,140711445970951] [((n0 [Pb,Pk,Pg,6136907263,Pah,PdA,57999238365181] 236 210419037698047),.tail 2)]
def s431 : Node := (n0 KaN 120 Pk)
def p431 : Plan := .jump Pdv 1 [Pk,Pg,PO,PV,Pae,Pbf,PB,PH] [((n0 Kas 134 Pa),.exit)]
def s432 : Node := (n0 KaB 125 Pk)
def p432 : Plan := .jump 11948826639960 1 [Pa,Pam,Pq,Pax,6136907263,PaY,Pcl,PZ,Pdn,PaD,PcG,Pah,PaV,PaJ,155531957221,PbR,205449715711,410899431421,512679564247,Pcd,1294887432703,1812461938687,2488530894847,2709842996221,2987730226633,3287195451367,3624288649087,3624923876863,4977022631071,7249890535423,PdA,10839457263913] []
def s433 : Node := (n0 KaH 124 Pk)
def p433 : Plan := .jump 28314755070 1 [Pk,Pi,PS,PO,PV,Pr,Pae,767113471,PH,Pa,Pap,Pam,2529077227,PbL,Pax,6136907767,10116308911] []
def s434 : Node := (n0 [Pp,Pl,Ps,PL,Pc,Pb,Pbd] 113 2996538)
def p434 : Plan := .jump 33548286 1 [Pt,Pf,Paj,PbW,Pd] [((n0 [Pp,Ps,PL,Pc,Pbd,Pt,Pd] 129 Pk),.jump 68718952446 1 [Pae,767113471,PH,Pa,Pam,2529077227,PbL,Pax,6136907767,10116308911,Pdn,49095262207] []),((n0 KaH 124 Pk),.exit),((n0 [Pp,Pl,Ps,Pb,Pbd,Pf,Paj] Pn Pk),.jump 1769996286 1 [Pk,Pg,Pbf,767113471,PB] []),((n0 KaB 125 Pk),.exit),((n0 KaN 120 Pk),.exit),((n0 [Pp,Pl,Ps,PL,Pbd,Pf,Pd] 123 Pk),.jump 661587966 1 [Pk,Pg,PO,PV,Pae] [])]
def s435 : Node := (n1 [Pp,Pl,Ps,PL,Pc,Pz,Pb] 112 PaK)
def p435 : Plan := .next 6 [(Ph,.exit),(Pai,.exit),(Pbd,.exit),(Pt,.exit),(Pcj,.jump 3210739710 1 [Pf,Paj,Pk,Pg,Pv,Pi,PO,201326143,PV,Pr,Pae,Pbf,PB,PH,Pa,Pap,Pam] []),(3876491,.jump 303775740 1 [Pf,Paj,Pd,Pk,Pg,Pv,Pi,PO] []),(Pf,.tail 6)]
def s436 : Node := (n0 [Pl,Ps,PL,Pc,Pz,PaX] 103 648192)
def p436 : Plan := .jump 77766541182 1 [Pai,Pca,Pt,Pf,Pal,Paj,20742103,Pk,Pg,Pv,Pi,PS,PO,PV,Pr,PaS,Pae,PB,Pa,Pap,Pam,Pq,PbL,Pax,Pad,Pcl,PZ,31756161223,Pcm,PaD,PcG,PaW] [((n0 [Pca,Pk,Pv,Pi,PaS,Pa,PaD] 203 77766541183),.jump 1359354527742 1 [77766541183,PaV] [])]
def s437 : Node := (n0 [Pp,Pl,Ps,PL,Pc,Pz,PaP] 111 786432)
def p437 : Plan := .jump 25685917686 1 [Ph,Pai,Pt,Pf,Pal,Paj,Pk,Pg,Po,Pv,Pi,PS,PO,PV,PC,Pr,PaS,Pae,Pbf,PB,PH,Pa,Pap,Pam,Pq,PbL,4816103443,Pax,PaY,Pad,Pcl,PdP] []
def s438 : Node := (n1 [Pp,Pl,Ps,PL,Pc,Pz] 93 499424)
def p438 : Plan := .next 6 [(Pb,.exit),(PaX,.exit),(PaP,.exit),(Pcu,.jump 33548286 1 Ka []),(Ph,.tail 6),(Pai,.tail 4)]
def s439 : Node := (n1 [Paa,Ps,Pc,Pe,Ph,Pai,Pt] 139 3135488)
def p439 : Plan := .next 1 [(Pf,.next 3 [(PbS,.jump 12884862972 1 [Pk,Pg,Po,PS,402651967,PC,PB,Pa,6442431487] []),(Pdh,.jump PdJ 1 [Pk,Pg,Po] []),(Pk,.tail 3),(Pg,.tail 2)]),(Pal,.next 2 [(PbS,.jump 56629477380 1 [Pk,Po,Pi,PS,402651967,PC,Pr,PaS,Pa,PbL,6442431487,12884862973] []),(Pdh,.tail 2),(Pk,.tail 2)])]
def s440 : Node := (n1 [Pl,Paa,Ps,Pc,Pe,Ph,Pai] 128 2373248)
def p440 : Plan := .next 2 [(Pt,.exit),(Pf,.next 1 [(Pal,.jump 402651966 1 [PbS,Pk,Pg,Pcr,Po,PbY,PdM] [])]),(Pal,.tail 2)]
def s441 : Node := (n1 [Pl,Paa,Ps,PL,Pc,Pe,Ph] 121 1728512)
def p441 : Plan := .next 4 [(Pai,.exit),(Pt,.tail 4),(Pf,.tail 2)]
def s442 : Node := (n1 [Pp,Pl,Paa,Ps,PL,Pc,Pe] 108 Pct)
def p442 : Plan := .next 5 [(Pcu,.jump PdK 1 [Ph,Pai,Pf,Pal,Paj,Pk,Pg,Po,Pi,PO,PV,PC] []),(Ph,.exit),(Pai,.tail 5),(Pt,.tail 3)]
def s443 : Node := (n0 [Pl,Paa,Ps,PL,Pc,Pb,PaX] 117 648192)
def p443 : Plan := .jump PdQ 1 [Pe,Pai,Pca,Pt,Pf,Pal,Paj,Pd,20742103,Pk,Pg,Pcr,Pi,PS,PO,PV,Pr,578738773,PaS,Pae,PB,PK,Pa,Pap,Pam,Pq,PbL,4629910183,Pax,Pcl,PZ,31756161223] []
def s444 : Node := (n0 [Pp,Pl,Paa,Ps,PL,Pc,Pb,PaP] 125 786432)
def p444 : Plan := .jump 2147477502 1 [Pe,Ph,Pai,Pt,Pf,Pal,Paj,Pd,Pk,Pg,Pcr,Po,Pi,PS,PO,PV,PC,Pr,578738773,PaS,Pae,Pbf,PB,PH] []
def s445 : Node := (n1 [Pp,Pl,Paa,Ps,PL,Pc,Pb] 107 PaK)
def p445 : Plan := .next 6 [(PaX,.exit),(PaP,.exit),(Pe,.exit),(Pcu,.jump PbP 1 Ka []),(Ph,.tail 6),(Pai,.tail 4),(Pt,.tail 2)]
def s446 : Node := (n1 [Pp,Pl,Paa,Ps,PL,Pc] 88 PbG)
def p446 : Plan := .next 4 [(PcK,.jump 303775740 1 [Pz,Pb,Pe,Ph,Pai,Pt,Pf,Pal,Paj,Pd,Pg,Pcr,Po,Pv,Pi,PS,PO] []),(Pz,.exit),(Pb,.exit),(PaX,.tail 4),(PaP,.tail 4),(Pcu,.tail 2)]
def s447 : Node := (n1 [Pp,Ps,PL,PA,Pz] 83 499424)
def p447 : Plan := .next 2 [(Pb,.next 5 [(PaX,.jump PbP 1 [Pe,Pai,Pca,Pal,Paj] []),(PaP,.jump 2430205926 1 [Pe,Ph,Pai,Pal,Paj,Pd,Pk,Po,Pv,PO,PV,PC,PaS,Pae,PH,PK,Pa] []),(Pe,.tail 5),(Ph,.tail 3),(Pai,.tail 2)]),(PaP,.tail 2)]
def s448 : Node := (n1 [Pp,Paa,Ps,PL,PA] 78 195968)
def p448 : Plan := .next 5 [(PcK,.jump PdJ 1 [Pz,Pb,Pe,Ph,Pai,Pal,Paj,Pd,Po,Pv,PO,PV] []),(Pz,.exit),(Pb,.tail 5)]
def s449 : Node := (n1 [Pp,Pl,Paa,Ps,PL] 71 18542)
def p449 : Plan := .next 3 [(Pc,.exit),(PA,.exit),(PcK,.jump 3135486 1 [Pz,Pb,Pe,Ph,Pai] []),(Pz,.tail 3),(Pb,.tail 2)]
def s450 : Node := (n0 Kar 145 Pcv)
def p450 : Plan := .tail 7
def s451 : Node := (n0 Kat 136 Pcv)
def p451 : Plan := .tail 3
def s452 : Node := (n0 Kam 148 Pcv)
def p452 : Plan := .tail 4
def s453 : Node := (n0 Kao 151 Pcv)
def p453 : Plan := .tail 3
def s454 : Node := (n0 [Pn,Pp,Pl,Paa,Ps,28031] 77 28032)
def p454 : Plan := .jump 911343846 1 [PD,PG,Pc,PA,Pz,Pb,Pe,Ph,1793983,Pt,Pf,14239747,14351863,Pd,Pbu,Pu,28703743,PM,Pk,Pg,Pcr,Po,56958991,Pv,Pbs,Pi,PbN,PS,PaA,113917981,171661843,Pau,217801951,PbK,PC,459259903,Pr,Pcg,Pbf,Pdj,PT,871207807] [((n0 Kat 136 Pcv),.exit),((n0 Kam 148 Pcv),.exit),((n0 Kar 145 Pcv),.exit),((n0 Kao 151 Pcv),.exit)]
def s455 : Node := (n0 Kap 142 Pr)
def p455 : Plan := .tail 6
def s456 : Node := (n0 Kaz 138 Pr)
def p456 : Plan := .tail 6
def s457 : Node := (n0 [73,Pn,Pp,Paa,Ps,PbE] 72 18372)
def p457 : Plan := .jump PdK 1 [Pc,Pw,Pz,Pb,Pe,1175743,Ph,Pf,9114487,15505123,Pd,PcC,PM,Pk,Pg,36457951,37329871,PX,Po,Pv,Pbs,Pi,PY,153064063,171658477,PdE,291663583,298638721,300990463,303792127,PC,480789241] [((n0 Kap 142 Pr),.exit),((n0 Kaz 138 Pr),.exit)]
def s458 : Node := (n1 [73,Pn,Pp,Paa,Ps,PD] 75 48992)
def p458 : Plan := .next 5 [(PG,.next 3 [(Pc,.next 4 [(Pw,.tail 4),(PcK,.tail 3),(Pz,.tail 3)]),(Pw,.tail 3)]),(PaL,.tail 5),(81023,.jump 4194270 1 [Pc,Pw,Pz,Pb,Pe] []),(Pc,.tail 3),(Pw,.tail 2)]
def s459 : Node := (n1 [73,Pn,Pp,Pl,Paa,Ps] 70 16382)
def p459 : Plan := .next 5 [(PbE,.exit),(PL,.exit),(28031,.exit),(48767,.jump 524286 1 [PD,Pc,Pw,PA,Pz] []),(PD,.exit),(PG,.tail 5),(PaL,.tail 4),(81023,.tail 4),(Pc,.tail 3),(Pw,.tail 2)]
def s460 : Node := (n0 Kau 137 Pr)
def p460 : Plan := .jump 274842779646 1 [Pr,PaS,PH,PK,Pa,3969311743,4815847423,31754493943,Pdl,77053558783,77766541183,Pbn,PdI] []
def s461 : Node := (n0 Kan 149 Pr)
def p461 : Plan := .jump 453117753342 1 [PK,Pa,Pad,Pdl,PaW,274842779647] []
def s462 : Node := (n0 Kbn 89 Pw)
def p462 : Plan := .jump PdK 1 [PE,Pz,PF,Pb,Pj,Pe,1175743,Ph,PP,Pai,Pf,Pal,Paj,15505123,Pd,Pg,Po,Pv,Pi,PO,300990463,PV,Pbe,PC] [((n0 Kan 149 Pr),.exit),((n0 [Pp,PbE,Pc,PF,Pe,Pal,Pv] 135 Pr),.jump 31754493942 1 [PaS,PH,PK,Pa,3969311743,4815847423,Pad] []),((n0 [Pp,Pz,PF,Pe,Pal,Pi,300990463] 151 Pr),.jump 113278896486 1 [PH,PK,Pa,Pdl] []),((n0 Kau 137 Pr),.exit)]
def s463 : Node := (n0 [Pp,Py,Paa,PL,Pcw] 74 Pw)
def p463 : Plan := .jump PcS 2 [PE,Pz,PF,Pb,PbB,Pj,Pe,Ph,PP,Pai,PbZ,Pal,Paj,Pd,Po,Pv,PO,PV,Pbe,PC,578738773,PaS,Pae,1769773471,PH,PK,Pa,2407890943,Pap,Pam,4629910183,Pax] [((n0 [PbB,Pj,Ph,Pv,PO,Pa] 153 Pad),.tail 2)]
def s464 : Node := (n0 [73,Pn,Pp,Py,Paa,PbE] 71 18372)
def p464 : Plan := .jump 149502 1 Kbw [((n0 [Pp,Py,Paa,PL,Pcw] 74 Pw),.exit),((n0 Kbn 89 Pw),.exit),((n0 [Pp,Py,Paa,PbE,PL] 72 Pw),.jump 1048572 1 [PE,Pz,PF,Pb,Pj] [])]
def s465 : Node := (n1 [73,Pn,Pp,Pl,Py,Paa] 69 15608)
def p465 : Plan := .next 4 [(Ps,.exit),(PbE,.exit),(PL,.tail 4),(28031,.jump 499422 1 [PD,PG,Pc,PA,PE] []),(48767,.tail 3),(PD,.tail 3),(PaL,.tail 2)]
def s466 : Node := (n0 Kp 202 Pao)
def p466 : Plan := .tail 2
def s467 : Node := (n0 KaI 134 Pao)
def p467 : Plan := .tail 2
def s468 : Node := (n0 Kbo 89 Pw)
def p468 : Plan := .jump 16366174206 1 [Ph,Pai,PaQ,PJ,Pf,Pal,Paj,Pk,Pg,Po,PcF,Pi,PO,Pas,PV,PC,Par,Pr,PaS,Pae,1022698591,PB,Pdq,PH,Pa,2407890943,Pap,Pam,PaM,PbL,Pax,PaY] [((n0 Kp 202 Pao),.exit),((n0 KaI 134 Pao),.exit)]
def s469 : Node := (n0 [Pp,PU,Ps,PL,Pcw] 72 Pw)
def p469 : Plan := .jump 974434752 1 [PN,Pb,PbB,Pe,Ph,Pai,PaQ,PJ,PbZ,Pal,Paj,Pd,Pk,Po,PcF,PcH,Pat,PO,Pas,PV,PC,Par,PaS,Pae] [((n0 [Pp,Pb,Pai,PbZ,Pk,Pat] 131 974434753),.jump 16366108542 1 [PH,Pa] []),((n0 [Pp,Pb,PbB,Pk,Pat,PaS] 136 974434753),.jump 15877003902 1 [PH,Pa] [])]
def s470 : Node := (n0 [73,Pn,Pp,PU,Ps,PbE] 69 18372)
def p470 : Plan := .jump 149502 1 Kbw [((n0 Kbo 89 Pw),.exit),((n0 [Pp,PU,Ps,PL,Pcw] 72 Pw),.exit),((n0 [Pp,PU,Ps,PbE,PL,Pc] 87 Pw),.jump 2373246 1 [PN,Pb,Pe,1175743,Ph] [])]
def s471 : Node := (n1 [73,Pn,Pp,Pl,PU,Ps] 67 16382)
def p471 : Plan := .next 4 [(PbE,.exit),(PL,.tail 4),(28031,.jump 524286 1 [PD,PG,Pc,PA,PN] []),(48767,.tail 2),(PD,.tail 3)]
def s472 : Node := (n1 [73,Pn,Pp,Pl,PU,Py] 66 8192)
def p472 : Plan := .next 3 [(Pm,.exit),(Paa,.exit),(Ps,.exit),(PbE,.tail 3),(PL,.tail 2),(28031,.tail 3),(PD,.tail 2)]
def s473 : Node := (n1 [Pn,Pp,Pl,PU,Pm] 60 9344)
def p473 : Plan := .tail 6
def s474 : Node := (n0 [61,2531,PaO,PL] 52 18542)
def p474 : Plan := .tail 9
def s475 : Node := (n0 [61,73,Pn,Pl,2531,Py] 63 8192)
def p475 : Plan := .tail 6
def s476 : Node := (n0 [73,Pn,Pp,PaO,46831,Pc,PE] 92 262112)
def p476 : Plan := .next 6 [(PF,.tail 4),(Pb,.tail 6)]
def s477 : Node := (n0 [73,Pn,Pp,PaO,Py,46831,Pc] 87 PbG)
def p477 : Plan := .next 5 [(PE,.exit),(Pb,.tail 5)]
def s478 : Node := (n0 [73,Pn,Pp,PaO,Py,46831] 70 46832)
def p478 : Plan := .next 5 [(PaL,.tail 4),(Pc,.exit),(Pw,.tail 5),(PE,.tail 4)]
def s479 : Node := (n0 [73,Pn,Pp,2927,PaO,Py] 66 8192)
def p479 : Plan := .next 6 [(46831,.exit),(PG,.next 5 [(Pc,.next 7 [(Pw,.tail 4),(PE,.tail 7),(Pb,.tail 4)]),(Pw,.tail 5),(PE,.tail 4)]),(PaL,.tail 6),(Pc,.tail 5),(Pw,.tail 2)]
def s480 : Node := (n0 [Pn,Pp,2927,PaO,Pm] 60 9344)
def p480 : Plan := .tail 8
def s481 : Node := (n0 [73,Pn,Pp,Pl,2927,Py] 65 8192)
def p481 : Plan := .tail 6
def s482 : Node := (n0 Kbx 84 PE)
def p482 : Plan := .jump 6589566 1 [PE,PF,Pb,Pdf,Pj,Pe,PP,6241033] []
def s483 : Node := (n0 Kby 80 PaG)
def p483 : Plan := .jump 262110 1 [PaG,25741,PI,PbQ,51481,PG,PcI,Pc] [((n0 [Pn,PaO,Py,Pm,25741,PbQ] 84 PE),.composite),((n0 [Pn,PaO,Py,Pm,PaG,51481,Pc] 101 PE),.jump 50145300 1 [Pf,6241033,6589567,PM,Pg] []),((n0 Kbx 84 PE),.exit),((n0 [Pn,Pp,PaO,Py,Pm,PI,PbQ,Pc] 109 PE),.composite),((n0 [PaO,Py,Pm,PaG,PI,PG,Pc] 109 PE),.jump 50145300 1 [PE,PF,Pb,Pdf,Pj,Pe,PP,Pf,Pd,Pg] [])]
def s484 : Node := (n0 KbA 81 PaG)
def p484 : Plan := .jump PcJ 3 [PaG,PbQ,Pc,PE,PF,Pb,Pdf,Pj,Pe,1572511,Pac,Ph,PcW,PP,Pf,6290047,Pds,12580093,Pd,Paf,Pg,50145301,50320351,Po,Pi,82671487,PaE,150423661,200581207,201281407,300847321,300859567] [((n0 [Pm,Pj,Ph,PcW,300847321] 112 Px),.tail 3)]
def s485 : Node := (n0 Kbs 81 PaG)
def p485 : Plan := .jump 10862700 1 [PaG,25741,PI,PbQ,51481,PG,PcI,Pc,Pan,Pb,Pdf,Pe,1572511,Pac,Ph,3120643,3810181,Pf,5975071,6241033,6290047,6589567,Paq,Pds] [((n0 [Pn,PaO,Pm,Ps,PaG,Pan,Pe,Ph] 129 10862701),.jump PdJ 1 [Pk,Po,Pbr,Pbs,127926013,150423661,300847321,Px] [])]
def s486 : Node := (n0 KbG 75 PaG)
def p486 : Plan := .jump 10862700 1 [PaG,25741,PI,PbQ,51481,PcI,Pc,Pan,Pb,Pdf,Pe,1572511,Pac,Ph,Pai,3810181,Pf,Pal,5975071,6290047,6589567,Paq,Paj,Pds] []
def s487 : Node := (n0 [61,73,Pn,Pp,PaO,Pag] 60 6144)
def p487 : Plan := .jump 24570 6 [Py,Pm,Pcz,Ps,PL] [((n0 KbA 81 PaG),.exit),((n0 Kbs 81 PaG),.exit),((n0 Kby 80 PaG),.exit),((n0 [73,Pp,PaO,Pag,Pcz,Ps] 75 PaG),.jump 786270 1 [PaG,PbQ,Pc,Pw,Pb] []),((n0 KbG 75 PaG),.exit),((n0 [61,73,Pn,Pp,PaO,Pag,Ps] 74 PaG),.jump 569982 1 [PaG,25741,PI,PbQ,51481,PG,PaL,PcI,Pc,Pw,Pan,Pb] []),((n0 [61,Pp,PaO,Pag,Py,PL] 74 PaG),.tail 6),((n0 [61,73,Pn,Pp,PaO,Pag,Py] 73 PaG),.jump 131070 1 [PaG,25741,PI,PbQ,51481,PG,PaL,PcI] []),((n0 [61,Pn,Pp,PaO,Pag,Pm] 67 PaG),.tail 5)]
def s488 : Node := (n1 [61,73,Pn,Pp,PaO,Py] 62 8192)
def p488 : Plan := .next 4 [(Pm,.tail 4),(Pcz,.tail 2),(Ps,.tail 3),(PL,.tail 2)]
def s489 : Node := (n0 [61,73,Pn,Pp,Pl,Pag] 59 6144)
def p489 : Plan := .next 5 [(Py,.tail 5),(Pm,.tail 2)]
def s490 : Node := (n0 [73,Pn,317,487,PaO,Pc] 68 PbG)
def p490 : Plan := .tail 4
def s491 : Node := (n0 [Pn,Py,PaI,Pc,PK,Pa,Pq,18635772031] 188 18635772032)
def p491 : Plan := .tail 4
def s492 : Node := (n0 [Pn,Py,Pm,Pav,PaI,Pc,PK,Pa,PZ] 184 25685917688)
def p492 : Plan := .tail 3
def s493 : Node := (n0 [Pn,Py,Pm,Pav,PaI,Pc,PK,Pa,Pq] 181 PbX)
def p493 : Plan := .next 3 [(18635772031,.exit),(PZ,.exit),(PaW,.tail 3),(85089196063,.tail 3),(Pah,.tail 2)]
def s494 : Node := (n0 [Pl,Py,Pm,Pav,PaI,Pc,PK,Pa,PQ] 185 Pdp)
def p494 : Plan := .tail 6
def s495 : Node := (n0 [Pn,Py,Pm,PaI,Pc,PK,Pa,Pbw] 167 3053769344)
def p495 : Plan := .tail 3
def s496 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc,PK,Pa] 160 Pbb)
def p496 : Plan := .next 5 [(Pbw,.exit),(Pq,.exit),(PQ,.exit),(PcT,.tail 5),(Pbl,.tail 2)]
def s497 : Node := (n0 [Pn,Py,Pm,Pav,PaI,Pc,PK,Pq] 150 PbX)
def p497 : Plan := .tail 4
def s498 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc,PK] 129 2147477504)
def p498 : Plan := .next 2 [(Pa,.exit),(Pbw,.tail 2),(Pq,.exit)]
def s499 : Node := (n0 [Pn,Pm,Pav,PaI,Pe,PbJ,Pa,Pq] 171 PbX)
def p499 : Plan := .tail 5
def s500 : Node := (n0 [Pn,Pl,Pm,Pav,PaI,Pe,PbJ,Pa] 150 Pbb)
def p500 : Plan := .next 5 [(Pq,.exit),(PQ,.tail 5),(PcT,.tail 3)]
def s501 : Node := (n0 [Pn,Pl,Pm,Pav,PaI,PbJ,PK] 130 2147477504)
def p501 : Plan := .next 4 [(Pq,.tail 4),(PQ,.tail 4),(PcT,.tail 3)]
def s502 : Node := (n0 [Pn,Pl,Pm,Pav,PaI,Pe,PbJ] 119 2147205122)
def p502 : Plan := .next 4 [(PK,.exit),(Pa,.exit),(Pbw,.tail 2),(Pq,.tail 4)]
def s503 : Node := (n0 [Pn,Py,Pm,Pav,PaI,Pc,Pe,Pa,Pq] 170 PbX)
def p503 : Plan := .tail 4
def s504 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc,Pe,Pa] 149 Pbb)
def p504 : Plan := .next 2 [(Pbw,.tail 2),(Pq,.exit),(PQ,.tail 2)]
def s505 : Node := (n0 [Pn,Py,Pav,Pc,Pe,PcB,Pq] 142 PbX)
def p505 : Plan := .tail 4
def s506 : Node := (n0 [Pn,Pl,Py,Pav,Pc,Pe,PcB] 121 1516331528)
def p506 : Plan := .next 3 [(PK,.tail 3),(Pa,.tail 3),(Pbw,.tail 2),(Pq,.exit)]
def s507 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc,Pe] 118 Pct)
def p507 : Plan := .next 2 [(PcB,.exit),(PbJ,.exit),(PK,.exit),(Pa,.exit),(Pbw,.tail 2),(Pq,.tail 2)]
def s508 : Node := (n0 [Pm,Pav,PaI,Pc,Pb,Pa,Pq,PQ,PbI] 214 8588877824)
def p508 : Plan := .tail 5
def s509 : Node := (n0 [Pm,Pav,PaI,Pc,Pb,Pj,Pa,Pq,PQ] 201 Pdp)
def p509 : Plan := .next 4 [(PbI,.exit),(18635772031,.tail 4)]
def s510 : Node := (n0 [Pm,Pav,Pc,Pb,Pj,Pa,Pq,PcT] 187 5276567552)
def p510 : Plan := .tail 6
def s511 : Node := (n0 [Pm,Pav,PaI,Pc,Pb,Pa,Pq,PcP] 181 4260888608)
def p511 : Plan := .tail 5
def s512 : Node := (n0 [Pn,Pm,Pav,PaI,Pc,Pb,Pj,Pa,Pq] 176 PbX)
def p512 : Plan := .next 5 [(PcP,.exit),(PQ,.exit),(PcT,.exit),(Pbl,.tail 5),(PbI,.tail 3)]
def s513 : Node := (n0 [Pn,Pm,PaI,Pc,Pb,Pj,Pa,Pbw] 162 3053769344)
def p513 : Plan := .tail 4
def s514 : Node := (n0 [Pl,Pm,Pav,PaI,Pc,Pb,Pj,Pa,PQ] 180 Pdp)
def p514 : Plan := .tail 3
def s515 : Node := (n0 [Pn,Pl,Pm,Pav,PaI,Pc,Pb,Pj,Pa] 155 Pbb)
def p515 : Plan := .next 3 [(Pbw,.exit),(Pq,.exit),(PcP,.tail 2),(PQ,.exit),(PcT,.tail 3),(Pbl,.tail 3),(PbI,.tail 2)]
def s516 : Node := (n0 [Pn,Pav,Pc,Pb,Pj,PcB,Pq] 148 PbX)
def p516 : Plan := .tail 4
def s517 : Node := (n0 [Pn,Pl,Pav,Pc,Pb,Pj,PcB,Pa] 158 Pbb)
def p517 : Plan := .tail 5
def s518 : Node := (n0 [Pn,Pl,Pav,Pc,Pb,Pj,PcB] Pn 1516331528)
def p518 : Plan := .next 2 [(Pa,.exit),(Pbw,.tail 2),(Pq,.exit),(PQ,.tail 2),(Pbl,.tail 2)]
def s519 : Node := (n0 [Pn,Pm,Pav,PaI,Pc,Pb,Pj,Pq] 145 PbX)
def p519 : Plan := .tail 4
def s520 : Node := (n0 [Pn,Pl,Pm,Pav,PaI,Pc,Pb,Pj] 124 1048448)
def p520 : Plan := .next 3 [(PcB,.exit),(Pa,.exit),(Pbw,.tail 3),(Pq,.exit),(PbI,.tail 2)]
def s521 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc,Pb] 117 PaK)
def p521 : Plan := .next 5 [(Pj,.exit),(Pe,.exit),(1994623,.tail 5),(Pt,.tail 3)]
def s522 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI,Pc] 98 PbG)
def p522 : Plan := .next 6 [(Pb,.exit),(649183,.tail 6),(Pj,.tail 5),(1994623,.tail 2)]
def s523 : Node := (n0 [Pn,Pm,Pav,PA,Pb,649183,Pj] 119 1048448)
def p523 : Plan := .next 2 [(Pe,.tail 2),(1994623,.next 6 [(PP,.tail 6)])]
def s524 : Node := (n0 [Pn,Py,Pm,Pav,PA,Pb,649183] 112 649184)
def p524 : Plan := .next 2 [(Pj,.exit),(Pe,.tail 2)]
def s525 : Node := (n0 [Pn,Py,Pm,Pav,PaI,PA,Pb] 107 PaK)
def p525 : Plan := .next 4 [(649183,.exit),(Pj,.tail 4),(Pe,.tail 2)]
def s526 : Node := (n0 [Pn,Py,Pm,Pav,PaI,PA] 88 195968)
def p526 : Plan := .next 4 [(PE,.tail 3),(Pb,.exit),(649183,.tail 4)]
def s527 : Node := (n0 [Pn,Pl,Py,Pm,Pav,PaI] 81 20288)
def p527 : Plan := .next 4 [(Pc,.exit),(PA,.exit),(PE,.next 6 [(PF,.tail 6),(Pb,.tail 5)]),(Pb,.tail 4)]
def s528 : Node := (n0 [Pn,317,Pl,Py,Pm,Pav] 75 15584)
def p528 : Plan := .next 3 [(PaI,.exit),(PD,.tail 3)]
def s529 : Node := (n0 [Pn,317,487,Pl,Py,Pm] 70 9344)
def p529 : Plan := .next 8 [(Pav,.exit),(Ps,.tail 8),(PaI,.tail 3)]
def s530 : Node := (n0 [317,Pl,Pav,Ps,PL] 70 18542)
def p530 : Plan := .next 2 [(PaI,.next 7 [(Pb,.tail 6),(649183,.tail 7),(1994623,.tail 3)]),(PD,.tail 2)]
def s531 : Node := (n0 [73,Pn,317,Pl,Pav,Ps] 69 16382)
def p531 : Plan := .next 5 [(PL,.exit),(PaI,.tail 5),(PD,.tail 2)]
def s532 : Node := (n0 [73,Pn,317,Pl,Py,Pav] 68 15584)
def p532 : Plan := .next 4 [(Ps,.exit),(PL,.tail 4),(PaI,.tail 3)]
def s533 : Node := (n0 [73,Pn,317,487,Pl,Py] 63 8192)
def p533 : Plan := .next 5 [(Pm,.exit),(Pav,.exit),(Ps,.tail 5),(PL,.tail 3),(PaI,.tail 2)]
def s534 : Node := (n0 [PR,421,PU,PaO,Py,Pm,Pb] 93 PaK)
def p534 : Plan := .next 5 [(862207,.next 5 [(Pj,.tail 5),(Pe,.tail 3),(1724413,.tail 2)]),(Pj,.tail 5),(Pe,.tail 3)]
def s535 : Node := (n0 [PR,421,PU,PaO,Pm,PE] 79 262112)
def p535 : Plan := .next 6 [(PF,.tail 3),(Pb,.tail 6),(862207,.tail 4),(1642741,.tail 2)]
def s536 : Node := (n0 [PR,421,PU,PaO,Py,Pm] 74 9344)
def p536 : Plan := .next 5 [(PN,.next 4 [(Pb,.tail 4),(862207,.tail 3),(Pj,.tail 4)]),(PE,.exit),(Pb,.exit),(862207,.tail 5),(Pj,.tail 2)]
def s537 : Node := (n0 [PR,PaO,Py,Paa,107773,Pc,Pw] 106 149504)
def p537 : Plan := .next 7 [(PE,.tail 5),(Pz,.tail 7),(Pb,.tail 5)]
def s538 : Node := (n0 [73,PR,PaO,Py,Paa,107773,Pc] 95 PbG)
def p538 : Plan := .next 6 [(Pw,.exit),(PbF,.tail 6),(PE,.tail 6),(Pz,.tail 3),(Pb,.tail 2)]
def s539 : Node := (n0 [73,PR,PaO,Py,Paa,107773] 78 107774)
def p539 : Plan := .next 6 [(Pc,.exit),(Pw,.tail 6),(PbF,.tail 5),(PE,.tail 4)]
def s540 : Node := (n0 [73,PR,PaO,Py,Paa,53887] 77 53888)
def p540 : Plan := .next 4 [(107773,.exit),(Pc,.next 6 [(Pw,.tail 6),(PbF,.tail 5),(PE,.tail 4)]),(Pw,.tail 4),(PbF,.tail 2)]
def s541 : Node := (n0 [73,PR,421,PaO,Py,Paa] 70 15608)
def p541 : Plan := .next 2 [(53887,.exit),(Pc,.tail 2)]
def s542 : Node := (n0 [73,PR,421,PU,PaO,Py] 67 8192)
def p542 : Plan := .next 2 [(Pm,.exit),(Paa,.exit),(Ps,.next 2 [(53887,.next 7 [(107773,.tail 7),(Pc,.tail 4),(Pw,.tail 2)]),(Pc,.tail 2)]),(53887,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c0 : validate [] 4 s0 p0=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c1 : validate [] 3 s1 p1=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c2 : validate [] 1 s2 p2=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c3 : validate [] 2 s3 p3=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c4 : validate [] 1 s4 p4=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c5 : validate [] 1 s5 p5=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c6 : validate [s5] 2 s6 p6=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c7 : validate [s6] 2 s7 p7=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c8 : validate [s7] 2 s8 p8=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c9 : validate [s8] 2 s9 p9=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c10 : validate [] 2 s10 p10=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c11 : validate [s9,s10] 2 s11 p11=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c12 : validate [] 1 s12 p12=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c13 : validate [] 1 s13 p13=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c14 : validate [s12,s13] 2 s14 p14=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c15 : validate [s14] 2 s15 p15=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c16 : validate [s15] 2 s16 p16=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c17 : validate [s16] 2 s17 p17=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c18 : validate [] 3 s18 p18=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c19 : validate [s18] 2 s19 p19=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c20 : validate [s17,s19] 2 s20 p20=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c21 : validate [s20] 2 s21 p21=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c22 : validate [s21] 2 s22 p22=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c23 : validate [] 2 s23 p23=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c24 : validate [s23] 2 s24 p24=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c25 : validate [s24] 2 s25 p25=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c26 : validate [] 1 s26 p26=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c27 : validate [s25,s26] 2 s27 p27=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c28 : validate [s22,s27] 2 s28 p28=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c29 : validate [] 2 s29 p29=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c30 : validate [s28,s29] 3 s30 p30=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c31 : validate [] 2 s31 p31=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c32 : validate [s31] 2 s32 p32=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c33 : validate [s30,s32] 2 s33 p33=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c34 : validate [s33] 3 s34 p34=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c35 : validate [] 1 s35 p35=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c36 : validate [s35] 2 s36 p36=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c37 : validate [s36] 2 s37 p37=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c38 : validate [s37] 2 s38 p38=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c39 : validate [s38] 2 s39 p39=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c40 : validate [s39] 2 s40 p40=true := by decide +kernel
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
theorem c45 : validate [] 5 s45 p45=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c46 : validate [s45] 2 s46 p46=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c47 : validate [s46] 2 s47 p47=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c48 : validate [s47] 2 s48 p48=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c49 : validate [s48] 2 s49 p49=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c50 : validate [s49] 2 s50 p50=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c51 : validate [s50] 2 s51 p51=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c52 : validate [s51] 2 s52 p52=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c53 : validate [s52] 4 s53 p53=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c54 : validate [s34,s44,s53] 2 s54 p54=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c55 : validate [s54] 2 s55 p55=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c56 : validate [] 1 s56 p56=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c57 : validate [] 2 s57 p57=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c58 : validate [] 1 s58 p58=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c59 : validate [] 1 s59 p59=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c60 : validate [s58,s59] 2 s60 p60=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c61 : validate [] 1 s61 p61=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c62 : validate [] 1 s62 p62=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c63 : validate [s61,s62] 2 s63 p63=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c64 : validate [] 2 s64 p64=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c65 : validate [] 1 s65 p65=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c66 : validate [] 1 s66 p66=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c67 : validate [s60,s63,s64,s65,s66] 2 s67 p67=true := by decide +kernel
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
theorem c71 : validate [] 1 s71 p71=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c72 : validate [] 1 s72 p72=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c73 : validate [] 1 s73 p73=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c74 : validate [] 1 s74 p74=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c75 : validate [] 1 s75 p75=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c76 : validate [s71,s72,s73,s74,s75] 2 s76 p76=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c77 : validate [] 1 s77 p77=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c78 : validate [s76,s77] 2 s78 p78=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c79 : validate [] 1 s79 p79=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c80 : validate [] 1 s80 p80=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c81 : validate [s78,s79,s80] 2 s81 p81=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c82 : validate [] 2 s82 p82=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c83 : validate [] 2 s83 p83=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c84 : validate [] 1 s84 p84=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c85 : validate [] 1 s85 p85=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c86 : validate [s82,s83,s84,s85] 2 s86 p86=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c87 : validate [] 1 s87 p87=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c88 : validate [s70,s81,s86,s87] 2 s88 p88=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c89 : validate [] 1 s89 p89=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c90 : validate [] 1 s90 p90=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c91 : validate [] 1 s91 p91=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c92 : validate [s89,s90,s91] 2 s92 p92=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c93 : validate [s92] 2 s93 p93=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c94 : validate [s93] 2 s94 p94=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c95 : validate [] 1 s95 p95=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c96 : validate [s94,s95] 2 s96 p96=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c97 : validate [] 1 s97 p97=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c98 : validate [s96,s97] 2 s98 p98=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c99 : validate [] 2 s99 p99=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c100 : validate [s88,s98,s99] 2 s100 p100=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c101 : validate [s100] 2 s101 p101=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c102 : validate [s101] 2 s102 p102=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c103 : validate [s102] 3 s103 p103=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c104 : validate [] 1 s104 p104=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c105 : validate [s104] 2 s105 p105=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c106 : validate [s105] 2 s106 p106=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c107 : validate [s106] 2 s107 p107=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c108 : validate [s107] 2 s108 p108=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c109 : validate [] 3 s109 p109=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c110 : validate [s109] 2 s110 p110=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c111 : validate [s110] 2 s111 p111=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c112 : validate [s111] 2 s112 p112=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c113 : validate [s108,s112] 2 s113 p113=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c114 : validate [s113] 2 s114 p114=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c115 : validate [s114] 2 s115 p115=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c116 : validate [] 3 s116 p116=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c117 : validate [s116] 2 s117 p117=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c118 : validate [s117] 2 s118 p118=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c119 : validate [s118] 2 s119 p119=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c120 : validate [s119] 2 s120 p120=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c121 : validate [] 2 s121 p121=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c122 : validate [s121] 2 s122 p122=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c123 : validate [s115,s120,s122] 2 s123 p123=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c124 : validate [s123] 2 s124 p124=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c125 : validate [s124] 2 s125 p125=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c126 : validate [s125] 2 s126 p126=true := by decide +kernel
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
theorem c130 : validate [s129] 2 s130 p130=true := by decide +kernel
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
theorem c134 : validate [s133] 2 s134 p134=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c135 : validate [s134] 2 s135 p135=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c136 : validate [] 2 s136 p136=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c137 : validate [s136] 2 s137 p137=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c138 : validate [s137] 2 s138 p138=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c139 : validate [s135,s138] 2 s139 p139=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c140 : validate [] 2 s140 p140=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c141 : validate [s140] 2 s141 p141=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c142 : validate [s141] 2 s142 p142=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c143 : validate [s142] 3 s143 p143=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c144 : validate [s143] 3 s144 p144=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c145 : validate [s144] 2 s145 p145=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c146 : validate [s145] 2 s146 p146=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c147 : validate [s126,s139,s146] 2 s147 p147=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c148 : validate [] 4 s148 p148=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c149 : validate [s147,s148] 2 s149 p149=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c150 : validate [s103,s149] 3 s150 p150=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c151 : validate [] 1 s151 p151=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c152 : validate [s151] 2 s152 p152=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c153 : validate [s152] 2 s153 p153=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c154 : validate [s153] 2 s154 p154=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c155 : validate [] 1 s155 p155=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c156 : validate [s155] 2 s156 p156=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c157 : validate [s156] 2 s157 p157=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c158 : validate [s157] 3 s158 p158=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c159 : validate [] 2 s159 p159=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c160 : validate [s154,s158,s159] 2 s160 p160=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c161 : validate [s160] 2 s161 p161=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c162 : validate [s161] 2 s162 p162=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c163 : validate [s162] 2 s163 p163=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c164 : validate [] 2 s164 p164=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c165 : validate [s164] 2 s165 p165=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c166 : validate [s165] 2 s166 p166=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c167 : validate [s166] 2 s167 p167=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c168 : validate [s167] 2 s168 p168=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c169 : validate [s168] 2 s169 p169=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c170 : validate [s169] 4 s170 p170=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c171 : validate [s163,s170] 2 s171 p171=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c172 : validate [s150,s171] 2 s172 p172=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c173 : validate [] 1 s173 p173=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c174 : validate [] 2 s174 p174=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c175 : validate [] 4 s175 p175=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c176 : validate [s175] 2 s176 p176=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c177 : validate [] 3 s177 p177=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c178 : validate [] 1 s178 p178=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c179 : validate [] 2 s179 p179=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c180 : validate [s179] 2 s180 p180=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c181 : validate [] 2 s181 p181=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c182 : validate [s181] 2 s182 p182=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c183 : validate [] 2 s183 p183=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c184 : validate [] 1 s184 p184=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c185 : validate [] 1 s185 p185=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c186 : validate [s180,s182,s183,s184,s185] 2 s186 p186=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c187 : validate [s186] 2 s187 p187=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c188 : validate [] 2 s188 p188=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c189 : validate [s188] 2 s189 p189=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c190 : validate [] 2 s190 p190=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c191 : validate [s190] 2 s191 p191=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c192 : validate [s189,s191] 2 s192 p192=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c193 : validate [s192] 2 s193 p193=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c194 : validate [s193] 2 s194 p194=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c195 : validate [s187,s194] 2 s195 p195=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c196 : validate [] 2 s196 p196=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c197 : validate [s196] 2 s197 p197=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c198 : validate [s197] 2 s198 p198=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c199 : validate [s198] 2 s199 p199=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c200 : validate [s199] 3 s200 p200=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c201 : validate [] 2 s201 p201=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c202 : validate [s201] 2 s202 p202=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c203 : validate [s202] 2 s203 p203=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c204 : validate [s203] 3 s204 p204=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c205 : validate [s195,s200,s204] 2 s205 p205=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c206 : validate [] 2 s206 p206=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c207 : validate [s206] 2 s207 p207=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c208 : validate [s207] 2 s208 p208=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c209 : validate [s208] 2 s209 p209=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c210 : validate [s209] 4 s210 p210=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c211 : validate [s205,s210] 3 s211 p211=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c212 : validate [] 4 s212 p212=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c213 : validate [s212] 2 s213 p213=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c214 : validate [s213] 5 s214 p214=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c215 : validate [s211,s214] 3 s215 p215=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c216 : validate [] 2 s216 p216=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c217 : validate [s216] 2 s217 p217=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c218 : validate [s217] 2 s218 p218=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c219 : validate [s218] 2 s219 p219=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c220 : validate [s219] 2 s220 p220=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c221 : validate [s220] 2 s221 p221=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c222 : validate [s221] 2 s222 p222=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c223 : validate [] 2 s223 p223=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c224 : validate [] 1 s224 p224=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c225 : validate [] 1 s225 p225=true := by decide +kernel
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
theorem c230 : validate [] 1 s230 p230=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c231 : validate [] 1 s231 p231=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c232 : validate [] 1 s232 p232=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c233 : validate [] 1 s233 p233=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c234 : validate [] 1 s234 p234=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c235 : validate [] 1 s235 p235=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c236 : validate [s223,s224,s225,s226,s227,s228,s229,s230,s231,s232,s233,s234,s235] 2 s236 p236=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c237 : validate [] 1 s237 p237=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c238 : validate [] 1 s238 p238=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c239 : validate [s237,s238] 2 s239 p239=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c240 : validate [] 1 s240 p240=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c241 : validate [] 1 s241 p241=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c242 : validate [] 1 s242 p242=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c243 : validate [] 1 s243 p243=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c244 : validate [] 1 s244 p244=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c245 : validate [s240,s241,s242,s243,s244] 2 s245 p245=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c246 : validate [] 2 s246 p246=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c247 : validate [] 1 s247 p247=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c248 : validate [s236,s239,s245,s246,s247] 2 s248 p248=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c249 : validate [s248] 3 s249 p249=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c250 : validate [] 1 s250 p250=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c251 : validate [s250] 2 s251 p251=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c252 : validate [] 2 s252 p252=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c253 : validate [s251,s252] 2 s253 p253=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c254 : validate [] 1 s254 p254=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c255 : validate [s254] 2 s255 p255=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c256 : validate [] 1 s256 p256=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c257 : validate [s255,s256] 2 s257 p257=true := by decide +kernel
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
theorem c261 : validate [] 1 s261 p261=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c262 : validate [] 1 s262 p262=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c263 : validate [] 1 s263 p263=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c264 : validate [] 1 s264 p264=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c265 : validate [] 1 s265 p265=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c266 : validate [] 1 s266 p266=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c267 : validate [] 1 s267 p267=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c268 : validate [s253,s257,s258,s259,s260,s261,s262,s263,s264,s265,s266,s267] 2 s268 p268=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c269 : validate [] 1 s269 p269=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c270 : validate [] 1 s270 p270=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c271 : validate [] 1 s271 p271=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c272 : validate [] 1 s272 p272=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c273 : validate [] 1 s273 p273=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c274 : validate [] 1 s274 p274=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c275 : validate [] 1 s275 p275=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c276 : validate [s269,s270,s271,s272,s273,s274,s275] 2 s276 p276=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c277 : validate [] 1 s277 p277=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c278 : validate [s277] 2 s278 p278=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c279 : validate [] 2 s279 p279=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c280 : validate [] 2 s280 p280=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c281 : validate [] 1 s281 p281=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c282 : validate [] 1 s282 p282=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c283 : validate [] 1 s283 p283=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c284 : validate [] 1 s284 p284=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c285 : validate [] 1 s285 p285=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c286 : validate [s249,s268,s276,s278,s279,s280,s281,s282,s283,s284,s285] 2 s286 p286=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c287 : validate [] 1 s287 p287=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c288 : validate [] 1 s288 p288=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c289 : validate [] 1 s289 p289=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c290 : validate [s287,s288,s289] 2 s290 p290=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c291 : validate [] 1 s291 p291=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c292 : validate [] 1 s292 p292=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c293 : validate [] 1 s293 p293=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c294 : validate [s290,s291,s292,s293] 2 s294 p294=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c295 : validate [] 1 s295 p295=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c296 : validate [] 1 s296 p296=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c297 : validate [] 1 s297 p297=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c298 : validate [s295,s296,s297] 2 s298 p298=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c299 : validate [] 1 s299 p299=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c300 : validate [s299] 2 s300 p300=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c301 : validate [s298,s300] 3 s301 p301=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c302 : validate [] 1 s302 p302=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c303 : validate [s302] 2 s303 p303=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c304 : validate [] 2 s304 p304=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c305 : validate [] 1 s305 p305=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c306 : validate [] 1 s306 p306=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c307 : validate [] 1 s307 p307=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c308 : validate [] 1 s308 p308=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c309 : validate [] 1 s309 p309=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c310 : validate [] 1 s310 p310=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c311 : validate [] 1 s311 p311=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c312 : validate [] 1 s312 p312=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c313 : validate [s286,s294,s301,s303,s304,s305,s306,s307,s308,s309,s310,s311,s312] 2 s313 p313=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c314 : validate [] 2 s314 p314=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c315 : validate [s314] 2 s315 p315=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c316 : validate [s315] 2 s316 p316=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c317 : validate [s316] 2 s317 p317=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c318 : validate [] 1 s318 p318=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c319 : validate [s318] 2 s319 p319=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c320 : validate [] 2 s320 p320=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c321 : validate [] 1 s321 p321=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c322 : validate [s317,s319,s320,s321] 2 s322 p322=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c323 : validate [s322] 2 s323 p323=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c324 : validate [] 3 s324 p324=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c325 : validate [s324] 2 s325 p325=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c326 : validate [] 2 s326 p326=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c327 : validate [] 2 s327 p327=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c328 : validate [s325,s326,s327] 2 s328 p328=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c329 : validate [] 3 s329 p329=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c330 : validate [s323,s328,s329] 2 s330 p330=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c331 : validate [] 1 s331 p331=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c332 : validate [] 1 s332 p332=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c333 : validate [] 1 s333 p333=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c334 : validate [s331,s332,s333] 2 s334 p334=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c335 : validate [] 1 s335 p335=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c336 : validate [s334,s335] 2 s336 p336=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c337 : validate [s336] 2 s337 p337=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c338 : validate [s337] 2 s338 p338=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c339 : validate [s338] 2 s339 p339=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c340 : validate [] 1 s340 p340=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c341 : validate [] 1 s341 p341=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c342 : validate [s340,s341] 2 s342 p342=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c343 : validate [] 3 s343 p343=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c344 : validate [s330,s339,s342,s343] 2 s344 p344=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c345 : validate [] 4 s345 p345=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c346 : validate [s345] 2 s346 p346=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c347 : validate [] 2 s347 p347=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c348 : validate [] 1 s348 p348=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c349 : validate [s344,s346,s347,s348] 3 s349 p349=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c350 : validate [] 1 s350 p350=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c351 : validate [s350] 2 s351 p351=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c352 : validate [] 2 s352 p352=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c353 : validate [] 1 s353 p353=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c354 : validate [s352,s353] 2 s354 p354=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c355 : validate [s354] 2 s355 p355=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c356 : validate [s355] 2 s356 p356=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c357 : validate [s356] 2 s357 p357=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c358 : validate [] 3 s358 p358=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c359 : validate [s358] 2 s359 p359=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c360 : validate [] 3 s360 p360=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c361 : validate [s359,s360] 2 s361 p361=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c362 : validate [] 3 s362 p362=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c363 : validate [s362] 3 s363 p363=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c364 : validate [s351,s357,s361,s363] 2 s364 p364=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c365 : validate [] 1 s365 p365=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c366 : validate [] 1 s366 p366=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c367 : validate [s366] 2 s367 p367=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c368 : validate [s367] 2 s368 p368=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c369 : validate [] 1 s369 p369=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c370 : validate [] 1 s370 p370=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c371 : validate [] 1 s371 p371=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c372 : validate [] 1 s372 p372=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c373 : validate [] 1 s373 p373=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c374 : validate [] 1 s374 p374=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c375 : validate [s369,s370,s371,s372,s373,s374] 2 s375 p375=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c376 : validate [] 1 s376 p376=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c377 : validate [] 1 s377 p377=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c378 : validate [] 1 s378 p378=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c379 : validate [] 1 s379 p379=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c380 : validate [] 1 s380 p380=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c381 : validate [] 1 s381 p381=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c382 : validate [] 1 s382 p382=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c383 : validate [] 1 s383 p383=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c384 : validate [] 1 s384 p384=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c385 : validate [] 1 s385 p385=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c386 : validate [] 1 s386 p386=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c387 : validate [] 1 s387 p387=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c388 : validate [] 1 s388 p388=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c389 : validate [s365,s368,s375,s376,s377,s378,s379,s380,s381,s382,s383,s384,s385,s386,s387,s388] 2 s389 p389=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c390 : validate [s349,s364,s389] 2 s390 p390=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c391 : validate [] 1 s391 p391=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c392 : validate [s391] 2 s392 p392=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c393 : validate [s392] 2 s393 p393=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c394 : validate [s393] 2 s394 p394=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c395 : validate [s394] 2 s395 p395=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c396 : validate [s395] 2 s396 p396=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c397 : validate [] 2 s397 p397=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c398 : validate [s397] 2 s398 p398=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c399 : validate [s398] 2 s399 p399=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c400 : validate [s399] 2 s400 p400=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c401 : validate [s396,s400] 2 s401 p401=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c402 : validate [] 2 s402 p402=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c403 : validate [s402] 2 s403 p403=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c404 : validate [s401,s403] 2 s404 p404=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c405 : validate [] 3 s405 p405=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c406 : validate [s405] 2 s406 p406=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c407 : validate [s404,s406] 2 s407 p407=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c408 : validate [] 2 s408 p408=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c409 : validate [s408] 2 s409 p409=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c410 : validate [s409] 2 s410 p410=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c411 : validate [] 1 s411 p411=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c412 : validate [s410,s411] 2 s412 p412=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c413 : validate [s407,s412] 2 s413 p413=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c414 : validate [] 3 s414 p414=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c415 : validate [s414] 2 s415 p415=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c416 : validate [s415] 2 s416 p416=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c417 : validate [s416] 2 s417 p417=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c418 : validate [s417] 2 s418 p418=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c419 : validate [s418] 2 s419 p419=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c420 : validate [] 3 s420 p420=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c421 : validate [s420] 2 s421 p421=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c422 : validate [s419,s421] 2 s422 p422=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c423 : validate [s422] 2 s423 p423=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c424 : validate [] 2 s424 p424=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c425 : validate [s424] 2 s425 p425=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c426 : validate [s425] 2 s426 p426=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c427 : validate [] 3 s427 p427=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c428 : validate [s427] 2 s428 p428=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c429 : validate [s426,s428] 2 s429 p429=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c430 : validate [] 2 s430 p430=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c431 : validate [s430] 2 s431 p431=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c432 : validate [] 1 s432 p432=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c433 : validate [] 1 s433 p433=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c434 : validate [s431,s432,s433] 2 s434 p434=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c435 : validate [s413,s423,s429,s434] 2 s435 p435=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c436 : validate [] 2 s436 p436=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c437 : validate [] 1 s437 p437=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c438 : validate [s435,s436,s437] 2 s438 p438=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c439 : validate [] 3 s439 p439=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c440 : validate [s439] 3 s440 p440=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c441 : validate [s440] 2 s441 p441=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c442 : validate [s441] 2 s442 p442=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c443 : validate [] 1 s443 p443=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c444 : validate [] 1 s444 p444=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c445 : validate [s442,s443,s444] 2 s445 p445=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c446 : validate [s438,s445] 2 s446 p446=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c447 : validate [] 3 s447 p447=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c448 : validate [s447] 2 s448 p448=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c449 : validate [s446,s448] 2 s449 p449=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c450 : validate [] 1 s450 p450=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c451 : validate [] 1 s451 p451=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c452 : validate [] 1 s452 p452=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c453 : validate [] 1 s453 p453=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c454 : validate [s450,s451,s452,s453] 2 s454 p454=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c455 : validate [] 1 s455 p455=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c456 : validate [] 1 s456 p456=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c457 : validate [s455,s456] 2 s457 p457=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c458 : validate [] 4 s458 p458=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c459 : validate [s449,s454,s457,s458] 2 s459 p459=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c460 : validate [] 1 s460 p460=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c461 : validate [] 1 s461 p461=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c462 : validate [s460,s461] 2 s462 p462=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c463 : validate [] 2 s463 p463=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c464 : validate [s462,s463] 2 s464 p464=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c465 : validate [s459,s464] 2 s465 p465=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c466 : validate [] 1 s466 p466=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c467 : validate [] 1 s467 p467=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c468 : validate [s466,s467] 2 s468 p468=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c469 : validate [] 2 s469 p469=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c470 : validate [s468,s469] 2 s470 p470=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c471 : validate [s470] 2 s471 p471=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c472 : validate [s390,s465,s471] 2 s472 p472=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c473 : validate [] 1 s473 p473=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c474 : validate [] 1 s474 p474=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c475 : validate [] 1 s475 p475=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c476 : validate [] 2 s476 p476=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c477 : validate [s476] 2 s477 p477=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c478 : validate [s477] 2 s478 p478=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c479 : validate [s478] 4 s479 p479=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c480 : validate [] 1 s480 p480=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c481 : validate [] 1 s481 p481=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c482 : validate [] 1 s482 p482=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c483 : validate [s482] 2 s483 p483=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c484 : validate [] 2 s484 p484=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c485 : validate [] 2 s485 p485=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c486 : validate [] 1 s486 p486=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c487 : validate [s483,s484,s485,s486] 2 s487 p487=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c488 : validate [] 2 s488 p488=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c489 : validate [] 2 s489 p489=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c490 : validate [] 1 s490 p490=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c491 : validate [] 1 s491 p491=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c492 : validate [] 1 s492 p492=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c493 : validate [s491,s492] 2 s493 p493=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c494 : validate [] 1 s494 p494=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c495 : validate [] 1 s495 p495=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c496 : validate [s493,s494,s495] 2 s496 p496=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c497 : validate [] 1 s497 p497=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c498 : validate [s496,s497] 2 s498 p498=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c499 : validate [] 1 s499 p499=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c500 : validate [s499] 2 s500 p500=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c501 : validate [] 2 s501 p501=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c502 : validate [s500,s501] 2 s502 p502=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c503 : validate [] 1 s503 p503=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c504 : validate [s503] 2 s504 p504=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c505 : validate [] 1 s505 p505=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c506 : validate [s505] 2 s506 p506=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c507 : validate [s498,s502,s504,s506] 2 s507 p507=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c508 : validate [] 1 s508 p508=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c509 : validate [s508] 2 s509 p509=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c510 : validate [] 1 s510 p510=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c511 : validate [] 1 s511 p511=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c512 : validate [s509,s510,s511] 2 s512 p512=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c513 : validate [] 1 s513 p513=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c514 : validate [] 1 s514 p514=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c515 : validate [s512,s513,s514] 2 s515 p515=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c516 : validate [] 1 s516 p516=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c517 : validate [] 1 s517 p517=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c518 : validate [s516,s517] 2 s518 p518=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c519 : validate [] 1 s519 p519=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c520 : validate [s515,s518,s519] 2 s520 p520=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c521 : validate [s507,s520] 2 s521 p521=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c522 : validate [s521] 2 s522 p522=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c523 : validate [] 3 s523 p523=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c524 : validate [s523] 2 s524 p524=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c525 : validate [s524] 2 s525 p525=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c526 : validate [s525] 2 s526 p526=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c527 : validate [s522,s526] 3 s527 p527=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c528 : validate [s527] 2 s528 p528=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c529 : validate [s528] 2 s529 p529=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c530 : validate [] 3 s530 p530=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c531 : validate [s530] 2 s531 p531=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c532 : validate [s531] 2 s532 p532=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c533 : validate [s529,s532] 2 s533 p533=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c534 : validate [] 3 s534 p534=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c535 : validate [] 2 s535 p535=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c536 : validate [s534,s535] 3 s536 p536=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c537 : validate [] 2 s537 p537=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c538 : validate [s537] 2 s538 p538=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c539 : validate [s538] 2 s539 p539=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c540 : validate [s539] 3 s540 p540=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c541 : validate [s540] 2 s541 p541=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c542 : validate [s536,s541] 4 s542 p542=true := by decide +kernel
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

theorem x0 : Dead s0 := closePlan 4 p0 knownNil c0
theorem x1 : Dead s1 := closePlan 3 p1 knownNil c1
theorem x2 : Dead s2 := closePlan 1 p2 knownNil c2
theorem x3 : Dead s3 := closePlan 2 p3 knownNil c3
theorem x4 : Dead s4 := closePlan 1 p4 knownNil c4
theorem x5 : Dead s5 := closePlan 1 p5 knownNil c5
theorem x6 : Dead s6 := closePlan 2 p6 (prepend x5 knownNil) c6
theorem x7 : Dead s7 := closePlan 2 p7 (prepend x6 knownNil) c7
theorem x8 : Dead s8 := closePlan 2 p8 (prepend x7 knownNil) c8
theorem x9 : Dead s9 := closePlan 2 p9 (prepend x8 knownNil) c9
theorem x10 : Dead s10 := closePlan 2 p10 knownNil c10
theorem x11 : Dead s11 := closePlan 2 p11 (prepend x9 (prepend x10 knownNil)) c11
theorem x12 : Dead s12 := closePlan 1 p12 knownNil c12
theorem x13 : Dead s13 := closePlan 1 p13 knownNil c13
theorem x14 : Dead s14 := closePlan 2 p14 (prepend x12 (prepend x13 knownNil)) c14
theorem x15 : Dead s15 := closePlan 2 p15 (prepend x14 knownNil) c15
theorem x16 : Dead s16 := closePlan 2 p16 (prepend x15 knownNil) c16
theorem x17 : Dead s17 := closePlan 2 p17 (prepend x16 knownNil) c17
theorem x18 : Dead s18 := closePlan 3 p18 knownNil c18
theorem x19 : Dead s19 := closePlan 2 p19 (prepend x18 knownNil) c19
theorem x20 : Dead s20 := closePlan 2 p20 (prepend x17 (prepend x19 knownNil)) c20
theorem x21 : Dead s21 := closePlan 2 p21 (prepend x20 knownNil) c21
theorem x22 : Dead s22 := closePlan 2 p22 (prepend x21 knownNil) c22
theorem x23 : Dead s23 := closePlan 2 p23 knownNil c23
theorem x24 : Dead s24 := closePlan 2 p24 (prepend x23 knownNil) c24
theorem x25 : Dead s25 := closePlan 2 p25 (prepend x24 knownNil) c25
theorem x26 : Dead s26 := closePlan 1 p26 knownNil c26
theorem x27 : Dead s27 := closePlan 2 p27 (prepend x25 (prepend x26 knownNil)) c27
theorem x28 : Dead s28 := closePlan 2 p28 (prepend x22 (prepend x27 knownNil)) c28
theorem x29 : Dead s29 := closePlan 2 p29 knownNil c29
theorem x30 : Dead s30 := closePlan 3 p30 (prepend x28 (prepend x29 knownNil)) c30
theorem x31 : Dead s31 := closePlan 2 p31 knownNil c31
theorem x32 : Dead s32 := closePlan 2 p32 (prepend x31 knownNil) c32
theorem x33 : Dead s33 := closePlan 2 p33 (prepend x30 (prepend x32 knownNil)) c33
theorem x34 : Dead s34 := closePlan 3 p34 (prepend x33 knownNil) c34
theorem x35 : Dead s35 := closePlan 1 p35 knownNil c35
theorem x36 : Dead s36 := closePlan 2 p36 (prepend x35 knownNil) c36
theorem x37 : Dead s37 := closePlan 2 p37 (prepend x36 knownNil) c37
theorem x38 : Dead s38 := closePlan 2 p38 (prepend x37 knownNil) c38
theorem x39 : Dead s39 := closePlan 2 p39 (prepend x38 knownNil) c39
theorem x40 : Dead s40 := closePlan 2 p40 (prepend x39 knownNil) c40
theorem x41 : Dead s41 := closePlan 2 p41 (prepend x40 knownNil) c41
theorem x42 : Dead s42 := closePlan 2 p42 (prepend x41 knownNil) c42
theorem x43 : Dead s43 := closePlan 2 p43 (prepend x42 knownNil) c43
theorem x44 : Dead s44 := closePlan 2 p44 (prepend x43 knownNil) c44
theorem x45 : Dead s45 := closePlan 5 p45 knownNil c45
theorem x46 : Dead s46 := closePlan 2 p46 (prepend x45 knownNil) c46
theorem x47 : Dead s47 := closePlan 2 p47 (prepend x46 knownNil) c47
theorem x48 : Dead s48 := closePlan 2 p48 (prepend x47 knownNil) c48
theorem x49 : Dead s49 := closePlan 2 p49 (prepend x48 knownNil) c49
theorem x50 : Dead s50 := closePlan 2 p50 (prepend x49 knownNil) c50
theorem x51 : Dead s51 := closePlan 2 p51 (prepend x50 knownNil) c51
theorem x52 : Dead s52 := closePlan 2 p52 (prepend x51 knownNil) c52
theorem x53 : Dead s53 := closePlan 4 p53 (prepend x52 knownNil) c53
theorem x54 : Dead s54 := closePlan 2 p54 (prepend x34 (prepend x44 (prepend x53 knownNil))) c54
theorem x55 : Dead s55 := closePlan 2 p55 (prepend x54 knownNil) c55
theorem x56 : Dead s56 := closePlan 1 p56 knownNil c56
theorem x57 : Dead s57 := closePlan 2 p57 knownNil c57
theorem x58 : Dead s58 := closePlan 1 p58 knownNil c58
theorem x59 : Dead s59 := closePlan 1 p59 knownNil c59
theorem x60 : Dead s60 := closePlan 2 p60 (prepend x58 (prepend x59 knownNil)) c60
theorem x61 : Dead s61 := closePlan 1 p61 knownNil c61
theorem x62 : Dead s62 := closePlan 1 p62 knownNil c62
theorem x63 : Dead s63 := closePlan 2 p63 (prepend x61 (prepend x62 knownNil)) c63
theorem x64 : Dead s64 := closePlan 2 p64 knownNil c64
theorem x65 : Dead s65 := closePlan 1 p65 knownNil c65
theorem x66 : Dead s66 := closePlan 1 p66 knownNil c66
theorem x67 : Dead s67 := closePlan 2 p67 (prepend x60 (prepend x63 (prepend x64 (prepend x65 (prepend x66 knownNil))))) c67
theorem x68 : Dead s68 := closePlan 1 p68 knownNil c68
theorem x69 : Dead s69 := closePlan 1 p69 knownNil c69
theorem x70 : Dead s70 := closePlan 2 p70 (prepend x67 (prepend x68 (prepend x69 knownNil))) c70
theorem x71 : Dead s71 := closePlan 1 p71 knownNil c71
theorem x72 : Dead s72 := closePlan 1 p72 knownNil c72
theorem x73 : Dead s73 := closePlan 1 p73 knownNil c73
theorem x74 : Dead s74 := closePlan 1 p74 knownNil c74
theorem x75 : Dead s75 := closePlan 1 p75 knownNil c75
theorem x76 : Dead s76 := closePlan 2 p76 (prepend x71 (prepend x72 (prepend x73 (prepend x74 (prepend x75 knownNil))))) c76
theorem x77 : Dead s77 := closePlan 1 p77 knownNil c77
theorem x78 : Dead s78 := closePlan 2 p78 (prepend x76 (prepend x77 knownNil)) c78
theorem x79 : Dead s79 := closePlan 1 p79 knownNil c79
theorem x80 : Dead s80 := closePlan 1 p80 knownNil c80
theorem x81 : Dead s81 := closePlan 2 p81 (prepend x78 (prepend x79 (prepend x80 knownNil))) c81
theorem x82 : Dead s82 := closePlan 2 p82 knownNil c82
theorem x83 : Dead s83 := closePlan 2 p83 knownNil c83
theorem x84 : Dead s84 := closePlan 1 p84 knownNil c84
theorem x85 : Dead s85 := closePlan 1 p85 knownNil c85
theorem x86 : Dead s86 := closePlan 2 p86 (prepend x82 (prepend x83 (prepend x84 (prepend x85 knownNil)))) c86
theorem x87 : Dead s87 := closePlan 1 p87 knownNil c87
theorem x88 : Dead s88 := closePlan 2 p88 (prepend x70 (prepend x81 (prepend x86 (prepend x87 knownNil)))) c88
theorem x89 : Dead s89 := closePlan 1 p89 knownNil c89
theorem x90 : Dead s90 := closePlan 1 p90 knownNil c90
theorem x91 : Dead s91 := closePlan 1 p91 knownNil c91
theorem x92 : Dead s92 := closePlan 2 p92 (prepend x89 (prepend x90 (prepend x91 knownNil))) c92
theorem x93 : Dead s93 := closePlan 2 p93 (prepend x92 knownNil) c93
theorem x94 : Dead s94 := closePlan 2 p94 (prepend x93 knownNil) c94
theorem x95 : Dead s95 := closePlan 1 p95 knownNil c95
theorem x96 : Dead s96 := closePlan 2 p96 (prepend x94 (prepend x95 knownNil)) c96
theorem x97 : Dead s97 := closePlan 1 p97 knownNil c97
theorem x98 : Dead s98 := closePlan 2 p98 (prepend x96 (prepend x97 knownNil)) c98
theorem x99 : Dead s99 := closePlan 2 p99 knownNil c99
theorem x100 : Dead s100 := closePlan 2 p100 (prepend x88 (prepend x98 (prepend x99 knownNil))) c100
theorem x101 : Dead s101 := closePlan 2 p101 (prepend x100 knownNil) c101
theorem x102 : Dead s102 := closePlan 2 p102 (prepend x101 knownNil) c102
theorem x103 : Dead s103 := closePlan 3 p103 (prepend x102 knownNil) c103
theorem x104 : Dead s104 := closePlan 1 p104 knownNil c104
theorem x105 : Dead s105 := closePlan 2 p105 (prepend x104 knownNil) c105
theorem x106 : Dead s106 := closePlan 2 p106 (prepend x105 knownNil) c106
theorem x107 : Dead s107 := closePlan 2 p107 (prepend x106 knownNil) c107
theorem x108 : Dead s108 := closePlan 2 p108 (prepend x107 knownNil) c108
theorem x109 : Dead s109 := closePlan 3 p109 knownNil c109
theorem x110 : Dead s110 := closePlan 2 p110 (prepend x109 knownNil) c110
theorem x111 : Dead s111 := closePlan 2 p111 (prepend x110 knownNil) c111
theorem x112 : Dead s112 := closePlan 2 p112 (prepend x111 knownNil) c112
theorem x113 : Dead s113 := closePlan 2 p113 (prepend x108 (prepend x112 knownNil)) c113
theorem x114 : Dead s114 := closePlan 2 p114 (prepend x113 knownNil) c114
theorem x115 : Dead s115 := closePlan 2 p115 (prepend x114 knownNil) c115
theorem x116 : Dead s116 := closePlan 3 p116 knownNil c116
theorem x117 : Dead s117 := closePlan 2 p117 (prepend x116 knownNil) c117
theorem x118 : Dead s118 := closePlan 2 p118 (prepend x117 knownNil) c118
theorem x119 : Dead s119 := closePlan 2 p119 (prepend x118 knownNil) c119
theorem x120 : Dead s120 := closePlan 2 p120 (prepend x119 knownNil) c120
theorem x121 : Dead s121 := closePlan 2 p121 knownNil c121
theorem x122 : Dead s122 := closePlan 2 p122 (prepend x121 knownNil) c122
theorem x123 : Dead s123 := closePlan 2 p123 (prepend x115 (prepend x120 (prepend x122 knownNil))) c123
theorem x124 : Dead s124 := closePlan 2 p124 (prepend x123 knownNil) c124
theorem x125 : Dead s125 := closePlan 2 p125 (prepend x124 knownNil) c125
theorem x126 : Dead s126 := closePlan 2 p126 (prepend x125 knownNil) c126
theorem x127 : Dead s127 := closePlan 2 p127 knownNil c127
theorem x128 : Dead s128 := closePlan 2 p128 (prepend x127 knownNil) c128
theorem x129 : Dead s129 := closePlan 3 p129 (prepend x128 knownNil) c129
theorem x130 : Dead s130 := closePlan 2 p130 (prepend x129 knownNil) c130
theorem x131 : Dead s131 := closePlan 2 p131 (prepend x130 knownNil) c131
theorem x132 : Dead s132 := closePlan 2 p132 (prepend x131 knownNil) c132
theorem x133 : Dead s133 := closePlan 2 p133 (prepend x132 knownNil) c133
theorem x134 : Dead s134 := closePlan 2 p134 (prepend x133 knownNil) c134
theorem x135 : Dead s135 := closePlan 2 p135 (prepend x134 knownNil) c135
theorem x136 : Dead s136 := closePlan 2 p136 knownNil c136
theorem x137 : Dead s137 := closePlan 2 p137 (prepend x136 knownNil) c137
theorem x138 : Dead s138 := closePlan 2 p138 (prepend x137 knownNil) c138
theorem x139 : Dead s139 := closePlan 2 p139 (prepend x135 (prepend x138 knownNil)) c139
theorem x140 : Dead s140 := closePlan 2 p140 knownNil c140
theorem x141 : Dead s141 := closePlan 2 p141 (prepend x140 knownNil) c141
theorem x142 : Dead s142 := closePlan 2 p142 (prepend x141 knownNil) c142
theorem x143 : Dead s143 := closePlan 3 p143 (prepend x142 knownNil) c143
theorem x144 : Dead s144 := closePlan 3 p144 (prepend x143 knownNil) c144
theorem x145 : Dead s145 := closePlan 2 p145 (prepend x144 knownNil) c145
theorem x146 : Dead s146 := closePlan 2 p146 (prepend x145 knownNil) c146
theorem x147 : Dead s147 := closePlan 2 p147 (prepend x126 (prepend x139 (prepend x146 knownNil))) c147
theorem x148 : Dead s148 := closePlan 4 p148 knownNil c148
theorem x149 : Dead s149 := closePlan 2 p149 (prepend x147 (prepend x148 knownNil)) c149
theorem x150 : Dead s150 := closePlan 3 p150 (prepend x103 (prepend x149 knownNil)) c150
theorem x151 : Dead s151 := closePlan 1 p151 knownNil c151
theorem x152 : Dead s152 := closePlan 2 p152 (prepend x151 knownNil) c152
theorem x153 : Dead s153 := closePlan 2 p153 (prepend x152 knownNil) c153
theorem x154 : Dead s154 := closePlan 2 p154 (prepend x153 knownNil) c154
theorem x155 : Dead s155 := closePlan 1 p155 knownNil c155
theorem x156 : Dead s156 := closePlan 2 p156 (prepend x155 knownNil) c156
theorem x157 : Dead s157 := closePlan 2 p157 (prepend x156 knownNil) c157
theorem x158 : Dead s158 := closePlan 3 p158 (prepend x157 knownNil) c158
theorem x159 : Dead s159 := closePlan 2 p159 knownNil c159
theorem x160 : Dead s160 := closePlan 2 p160 (prepend x154 (prepend x158 (prepend x159 knownNil))) c160
theorem x161 : Dead s161 := closePlan 2 p161 (prepend x160 knownNil) c161
theorem x162 : Dead s162 := closePlan 2 p162 (prepend x161 knownNil) c162
theorem x163 : Dead s163 := closePlan 2 p163 (prepend x162 knownNil) c163
theorem x164 : Dead s164 := closePlan 2 p164 knownNil c164
theorem x165 : Dead s165 := closePlan 2 p165 (prepend x164 knownNil) c165
theorem x166 : Dead s166 := closePlan 2 p166 (prepend x165 knownNil) c166
theorem x167 : Dead s167 := closePlan 2 p167 (prepend x166 knownNil) c167
theorem x168 : Dead s168 := closePlan 2 p168 (prepend x167 knownNil) c168
theorem x169 : Dead s169 := closePlan 2 p169 (prepend x168 knownNil) c169
theorem x170 : Dead s170 := closePlan 4 p170 (prepend x169 knownNil) c170
theorem x171 : Dead s171 := closePlan 2 p171 (prepend x163 (prepend x170 knownNil)) c171
theorem x172 : Dead s172 := closePlan 2 p172 (prepend x150 (prepend x171 knownNil)) c172
theorem x173 : Dead s173 := closePlan 1 p173 knownNil c173
theorem x174 : Dead s174 := closePlan 2 p174 knownNil c174
theorem x175 : Dead s175 := closePlan 4 p175 knownNil c175
theorem x176 : Dead s176 := closePlan 2 p176 (prepend x175 knownNil) c176
theorem x177 : Dead s177 := closePlan 3 p177 knownNil c177
theorem x178 : Dead s178 := closePlan 1 p178 knownNil c178
theorem x179 : Dead s179 := closePlan 2 p179 knownNil c179
theorem x180 : Dead s180 := closePlan 2 p180 (prepend x179 knownNil) c180
theorem x181 : Dead s181 := closePlan 2 p181 knownNil c181
theorem x182 : Dead s182 := closePlan 2 p182 (prepend x181 knownNil) c182
theorem x183 : Dead s183 := closePlan 2 p183 knownNil c183
theorem x184 : Dead s184 := closePlan 1 p184 knownNil c184
theorem x185 : Dead s185 := closePlan 1 p185 knownNil c185
theorem x186 : Dead s186 := closePlan 2 p186 (prepend x180 (prepend x182 (prepend x183 (prepend x184 (prepend x185 knownNil))))) c186
theorem x187 : Dead s187 := closePlan 2 p187 (prepend x186 knownNil) c187
theorem x188 : Dead s188 := closePlan 2 p188 knownNil c188
theorem x189 : Dead s189 := closePlan 2 p189 (prepend x188 knownNil) c189
theorem x190 : Dead s190 := closePlan 2 p190 knownNil c190
theorem x191 : Dead s191 := closePlan 2 p191 (prepend x190 knownNil) c191
theorem x192 : Dead s192 := closePlan 2 p192 (prepend x189 (prepend x191 knownNil)) c192
theorem x193 : Dead s193 := closePlan 2 p193 (prepend x192 knownNil) c193
theorem x194 : Dead s194 := closePlan 2 p194 (prepend x193 knownNil) c194
theorem x195 : Dead s195 := closePlan 2 p195 (prepend x187 (prepend x194 knownNil)) c195
theorem x196 : Dead s196 := closePlan 2 p196 knownNil c196
theorem x197 : Dead s197 := closePlan 2 p197 (prepend x196 knownNil) c197
theorem x198 : Dead s198 := closePlan 2 p198 (prepend x197 knownNil) c198
theorem x199 : Dead s199 := closePlan 2 p199 (prepend x198 knownNil) c199
theorem x200 : Dead s200 := closePlan 3 p200 (prepend x199 knownNil) c200
theorem x201 : Dead s201 := closePlan 2 p201 knownNil c201
theorem x202 : Dead s202 := closePlan 2 p202 (prepend x201 knownNil) c202
theorem x203 : Dead s203 := closePlan 2 p203 (prepend x202 knownNil) c203
theorem x204 : Dead s204 := closePlan 3 p204 (prepend x203 knownNil) c204
theorem x205 : Dead s205 := closePlan 2 p205 (prepend x195 (prepend x200 (prepend x204 knownNil))) c205
theorem x206 : Dead s206 := closePlan 2 p206 knownNil c206
theorem x207 : Dead s207 := closePlan 2 p207 (prepend x206 knownNil) c207
theorem x208 : Dead s208 := closePlan 2 p208 (prepend x207 knownNil) c208
theorem x209 : Dead s209 := closePlan 2 p209 (prepend x208 knownNil) c209
theorem x210 : Dead s210 := closePlan 4 p210 (prepend x209 knownNil) c210
theorem x211 : Dead s211 := closePlan 3 p211 (prepend x205 (prepend x210 knownNil)) c211
theorem x212 : Dead s212 := closePlan 4 p212 knownNil c212
theorem x213 : Dead s213 := closePlan 2 p213 (prepend x212 knownNil) c213
theorem x214 : Dead s214 := closePlan 5 p214 (prepend x213 knownNil) c214
theorem x215 : Dead s215 := closePlan 3 p215 (prepend x211 (prepend x214 knownNil)) c215
theorem x216 : Dead s216 := closePlan 2 p216 knownNil c216
theorem x217 : Dead s217 := closePlan 2 p217 (prepend x216 knownNil) c217
theorem x218 : Dead s218 := closePlan 2 p218 (prepend x217 knownNil) c218
theorem x219 : Dead s219 := closePlan 2 p219 (prepend x218 knownNil) c219
theorem x220 : Dead s220 := closePlan 2 p220 (prepend x219 knownNil) c220
theorem x221 : Dead s221 := closePlan 2 p221 (prepend x220 knownNil) c221
theorem x222 : Dead s222 := closePlan 2 p222 (prepend x221 knownNil) c222
theorem x223 : Dead s223 := closePlan 2 p223 knownNil c223
theorem x224 : Dead s224 := closePlan 1 p224 knownNil c224
theorem x225 : Dead s225 := closePlan 1 p225 knownNil c225
theorem x226 : Dead s226 := closePlan 1 p226 knownNil c226
theorem x227 : Dead s227 := closePlan 1 p227 knownNil c227
theorem x228 : Dead s228 := closePlan 1 p228 knownNil c228
theorem x229 : Dead s229 := closePlan 1 p229 knownNil c229
theorem x230 : Dead s230 := closePlan 1 p230 knownNil c230
theorem x231 : Dead s231 := closePlan 1 p231 knownNil c231
theorem x232 : Dead s232 := closePlan 1 p232 knownNil c232
theorem x233 : Dead s233 := closePlan 1 p233 knownNil c233
theorem x234 : Dead s234 := closePlan 1 p234 knownNil c234
theorem x235 : Dead s235 := closePlan 1 p235 knownNil c235
theorem x236 : Dead s236 := closePlan 2 p236 (prepend x223 (prepend x224 (prepend x225 (prepend x226 (prepend x227 (prepend x228 (prepend x229 (prepend x230 (prepend x231 (prepend x232 (prepend x233 (prepend x234 (prepend x235 knownNil))))))))))))) c236
theorem x237 : Dead s237 := closePlan 1 p237 knownNil c237
theorem x238 : Dead s238 := closePlan 1 p238 knownNil c238
theorem x239 : Dead s239 := closePlan 2 p239 (prepend x237 (prepend x238 knownNil)) c239
theorem x240 : Dead s240 := closePlan 1 p240 knownNil c240
theorem x241 : Dead s241 := closePlan 1 p241 knownNil c241
theorem x242 : Dead s242 := closePlan 1 p242 knownNil c242
theorem x243 : Dead s243 := closePlan 1 p243 knownNil c243
theorem x244 : Dead s244 := closePlan 1 p244 knownNil c244
theorem x245 : Dead s245 := closePlan 2 p245 (prepend x240 (prepend x241 (prepend x242 (prepend x243 (prepend x244 knownNil))))) c245
theorem x246 : Dead s246 := closePlan 2 p246 knownNil c246
theorem x247 : Dead s247 := closePlan 1 p247 knownNil c247
theorem x248 : Dead s248 := closePlan 2 p248 (prepend x236 (prepend x239 (prepend x245 (prepend x246 (prepend x247 knownNil))))) c248
theorem x249 : Dead s249 := closePlan 3 p249 (prepend x248 knownNil) c249
theorem x250 : Dead s250 := closePlan 1 p250 knownNil c250
theorem x251 : Dead s251 := closePlan 2 p251 (prepend x250 knownNil) c251
theorem x252 : Dead s252 := closePlan 2 p252 knownNil c252
theorem x253 : Dead s253 := closePlan 2 p253 (prepend x251 (prepend x252 knownNil)) c253
theorem x254 : Dead s254 := closePlan 1 p254 knownNil c254
theorem x255 : Dead s255 := closePlan 2 p255 (prepend x254 knownNil) c255
theorem x256 : Dead s256 := closePlan 1 p256 knownNil c256
theorem x257 : Dead s257 := closePlan 2 p257 (prepend x255 (prepend x256 knownNil)) c257
theorem x258 : Dead s258 := closePlan 1 p258 knownNil c258
theorem x259 : Dead s259 := closePlan 1 p259 knownNil c259
theorem x260 : Dead s260 := closePlan 1 p260 knownNil c260
theorem x261 : Dead s261 := closePlan 1 p261 knownNil c261
theorem x262 : Dead s262 := closePlan 1 p262 knownNil c262
theorem x263 : Dead s263 := closePlan 1 p263 knownNil c263
theorem x264 : Dead s264 := closePlan 1 p264 knownNil c264
theorem x265 : Dead s265 := closePlan 1 p265 knownNil c265
theorem x266 : Dead s266 := closePlan 1 p266 knownNil c266
theorem x267 : Dead s267 := closePlan 1 p267 knownNil c267
theorem x268 : Dead s268 := closePlan 2 p268 (prepend x253 (prepend x257 (prepend x258 (prepend x259 (prepend x260 (prepend x261 (prepend x262 (prepend x263 (prepend x264 (prepend x265 (prepend x266 (prepend x267 knownNil)))))))))))) c268
theorem x269 : Dead s269 := closePlan 1 p269 knownNil c269
theorem x270 : Dead s270 := closePlan 1 p270 knownNil c270
theorem x271 : Dead s271 := closePlan 1 p271 knownNil c271
theorem x272 : Dead s272 := closePlan 1 p272 knownNil c272
theorem x273 : Dead s273 := closePlan 1 p273 knownNil c273
theorem x274 : Dead s274 := closePlan 1 p274 knownNil c274
theorem x275 : Dead s275 := closePlan 1 p275 knownNil c275
theorem x276 : Dead s276 := closePlan 2 p276 (prepend x269 (prepend x270 (prepend x271 (prepend x272 (prepend x273 (prepend x274 (prepend x275 knownNil))))))) c276
theorem x277 : Dead s277 := closePlan 1 p277 knownNil c277
theorem x278 : Dead s278 := closePlan 2 p278 (prepend x277 knownNil) c278
theorem x279 : Dead s279 := closePlan 2 p279 knownNil c279
theorem x280 : Dead s280 := closePlan 2 p280 knownNil c280
theorem x281 : Dead s281 := closePlan 1 p281 knownNil c281
theorem x282 : Dead s282 := closePlan 1 p282 knownNil c282
theorem x283 : Dead s283 := closePlan 1 p283 knownNil c283
theorem x284 : Dead s284 := closePlan 1 p284 knownNil c284
theorem x285 : Dead s285 := closePlan 1 p285 knownNil c285
theorem x286 : Dead s286 := closePlan 2 p286 (prepend x249 (prepend x268 (prepend x276 (prepend x278 (prepend x279 (prepend x280 (prepend x281 (prepend x282 (prepend x283 (prepend x284 (prepend x285 knownNil))))))))))) c286
theorem x287 : Dead s287 := closePlan 1 p287 knownNil c287
theorem x288 : Dead s288 := closePlan 1 p288 knownNil c288
theorem x289 : Dead s289 := closePlan 1 p289 knownNil c289
theorem x290 : Dead s290 := closePlan 2 p290 (prepend x287 (prepend x288 (prepend x289 knownNil))) c290
theorem x291 : Dead s291 := closePlan 1 p291 knownNil c291
theorem x292 : Dead s292 := closePlan 1 p292 knownNil c292
theorem x293 : Dead s293 := closePlan 1 p293 knownNil c293
theorem x294 : Dead s294 := closePlan 2 p294 (prepend x290 (prepend x291 (prepend x292 (prepend x293 knownNil)))) c294
theorem x295 : Dead s295 := closePlan 1 p295 knownNil c295
theorem x296 : Dead s296 := closePlan 1 p296 knownNil c296
theorem x297 : Dead s297 := closePlan 1 p297 knownNil c297
theorem x298 : Dead s298 := closePlan 2 p298 (prepend x295 (prepend x296 (prepend x297 knownNil))) c298
theorem x299 : Dead s299 := closePlan 1 p299 knownNil c299
theorem x300 : Dead s300 := closePlan 2 p300 (prepend x299 knownNil) c300
theorem x301 : Dead s301 := closePlan 3 p301 (prepend x298 (prepend x300 knownNil)) c301
theorem x302 : Dead s302 := closePlan 1 p302 knownNil c302
theorem x303 : Dead s303 := closePlan 2 p303 (prepend x302 knownNil) c303
theorem x304 : Dead s304 := closePlan 2 p304 knownNil c304
theorem x305 : Dead s305 := closePlan 1 p305 knownNil c305
theorem x306 : Dead s306 := closePlan 1 p306 knownNil c306
theorem x307 : Dead s307 := closePlan 1 p307 knownNil c307
theorem x308 : Dead s308 := closePlan 1 p308 knownNil c308
theorem x309 : Dead s309 := closePlan 1 p309 knownNil c309
theorem x310 : Dead s310 := closePlan 1 p310 knownNil c310
theorem x311 : Dead s311 := closePlan 1 p311 knownNil c311
theorem x312 : Dead s312 := closePlan 1 p312 knownNil c312
theorem x313 : Dead s313 := closePlan 2 p313 (prepend x286 (prepend x294 (prepend x301 (prepend x303 (prepend x304 (prepend x305 (prepend x306 (prepend x307 (prepend x308 (prepend x309 (prepend x310 (prepend x311 (prepend x312 knownNil))))))))))))) c313
theorem x314 : Dead s314 := closePlan 2 p314 knownNil c314
theorem x315 : Dead s315 := closePlan 2 p315 (prepend x314 knownNil) c315
theorem x316 : Dead s316 := closePlan 2 p316 (prepend x315 knownNil) c316
theorem x317 : Dead s317 := closePlan 2 p317 (prepend x316 knownNil) c317
theorem x318 : Dead s318 := closePlan 1 p318 knownNil c318
theorem x319 : Dead s319 := closePlan 2 p319 (prepend x318 knownNil) c319
theorem x320 : Dead s320 := closePlan 2 p320 knownNil c320
theorem x321 : Dead s321 := closePlan 1 p321 knownNil c321
theorem x322 : Dead s322 := closePlan 2 p322 (prepend x317 (prepend x319 (prepend x320 (prepend x321 knownNil)))) c322
theorem x323 : Dead s323 := closePlan 2 p323 (prepend x322 knownNil) c323
theorem x324 : Dead s324 := closePlan 3 p324 knownNil c324
theorem x325 : Dead s325 := closePlan 2 p325 (prepend x324 knownNil) c325
theorem x326 : Dead s326 := closePlan 2 p326 knownNil c326
theorem x327 : Dead s327 := closePlan 2 p327 knownNil c327
theorem x328 : Dead s328 := closePlan 2 p328 (prepend x325 (prepend x326 (prepend x327 knownNil))) c328
theorem x329 : Dead s329 := closePlan 3 p329 knownNil c329
theorem x330 : Dead s330 := closePlan 2 p330 (prepend x323 (prepend x328 (prepend x329 knownNil))) c330
theorem x331 : Dead s331 := closePlan 1 p331 knownNil c331
theorem x332 : Dead s332 := closePlan 1 p332 knownNil c332
theorem x333 : Dead s333 := closePlan 1 p333 knownNil c333
theorem x334 : Dead s334 := closePlan 2 p334 (prepend x331 (prepend x332 (prepend x333 knownNil))) c334
theorem x335 : Dead s335 := closePlan 1 p335 knownNil c335
theorem x336 : Dead s336 := closePlan 2 p336 (prepend x334 (prepend x335 knownNil)) c336
theorem x337 : Dead s337 := closePlan 2 p337 (prepend x336 knownNil) c337
theorem x338 : Dead s338 := closePlan 2 p338 (prepend x337 knownNil) c338
theorem x339 : Dead s339 := closePlan 2 p339 (prepend x338 knownNil) c339
theorem x340 : Dead s340 := closePlan 1 p340 knownNil c340
theorem x341 : Dead s341 := closePlan 1 p341 knownNil c341
theorem x342 : Dead s342 := closePlan 2 p342 (prepend x340 (prepend x341 knownNil)) c342
theorem x343 : Dead s343 := closePlan 3 p343 knownNil c343
theorem x344 : Dead s344 := closePlan 2 p344 (prepend x330 (prepend x339 (prepend x342 (prepend x343 knownNil)))) c344
theorem x345 : Dead s345 := closePlan 4 p345 knownNil c345
theorem x346 : Dead s346 := closePlan 2 p346 (prepend x345 knownNil) c346
theorem x347 : Dead s347 := closePlan 2 p347 knownNil c347
theorem x348 : Dead s348 := closePlan 1 p348 knownNil c348
theorem x349 : Dead s349 := closePlan 3 p349 (prepend x344 (prepend x346 (prepend x347 (prepend x348 knownNil)))) c349
theorem x350 : Dead s350 := closePlan 1 p350 knownNil c350
theorem x351 : Dead s351 := closePlan 2 p351 (prepend x350 knownNil) c351
theorem x352 : Dead s352 := closePlan 2 p352 knownNil c352
theorem x353 : Dead s353 := closePlan 1 p353 knownNil c353
theorem x354 : Dead s354 := closePlan 2 p354 (prepend x352 (prepend x353 knownNil)) c354
theorem x355 : Dead s355 := closePlan 2 p355 (prepend x354 knownNil) c355
theorem x356 : Dead s356 := closePlan 2 p356 (prepend x355 knownNil) c356
theorem x357 : Dead s357 := closePlan 2 p357 (prepend x356 knownNil) c357
theorem x358 : Dead s358 := closePlan 3 p358 knownNil c358
theorem x359 : Dead s359 := closePlan 2 p359 (prepend x358 knownNil) c359
theorem x360 : Dead s360 := closePlan 3 p360 knownNil c360
theorem x361 : Dead s361 := closePlan 2 p361 (prepend x359 (prepend x360 knownNil)) c361
theorem x362 : Dead s362 := closePlan 3 p362 knownNil c362
theorem x363 : Dead s363 := closePlan 3 p363 (prepend x362 knownNil) c363
theorem x364 : Dead s364 := closePlan 2 p364 (prepend x351 (prepend x357 (prepend x361 (prepend x363 knownNil)))) c364
theorem x365 : Dead s365 := closePlan 1 p365 knownNil c365
theorem x366 : Dead s366 := closePlan 1 p366 knownNil c366
theorem x367 : Dead s367 := closePlan 2 p367 (prepend x366 knownNil) c367
theorem x368 : Dead s368 := closePlan 2 p368 (prepend x367 knownNil) c368
theorem x369 : Dead s369 := closePlan 1 p369 knownNil c369
theorem x370 : Dead s370 := closePlan 1 p370 knownNil c370
theorem x371 : Dead s371 := closePlan 1 p371 knownNil c371
theorem x372 : Dead s372 := closePlan 1 p372 knownNil c372
theorem x373 : Dead s373 := closePlan 1 p373 knownNil c373
theorem x374 : Dead s374 := closePlan 1 p374 knownNil c374
theorem x375 : Dead s375 := closePlan 2 p375 (prepend x369 (prepend x370 (prepend x371 (prepend x372 (prepend x373 (prepend x374 knownNil)))))) c375
theorem x376 : Dead s376 := closePlan 1 p376 knownNil c376
theorem x377 : Dead s377 := closePlan 1 p377 knownNil c377
theorem x378 : Dead s378 := closePlan 1 p378 knownNil c378
theorem x379 : Dead s379 := closePlan 1 p379 knownNil c379
theorem x380 : Dead s380 := closePlan 1 p380 knownNil c380
theorem x381 : Dead s381 := closePlan 1 p381 knownNil c381
theorem x382 : Dead s382 := closePlan 1 p382 knownNil c382
theorem x383 : Dead s383 := closePlan 1 p383 knownNil c383
theorem x384 : Dead s384 := closePlan 1 p384 knownNil c384
theorem x385 : Dead s385 := closePlan 1 p385 knownNil c385
theorem x386 : Dead s386 := closePlan 1 p386 knownNil c386
theorem x387 : Dead s387 := closePlan 1 p387 knownNil c387
theorem x388 : Dead s388 := closePlan 1 p388 knownNil c388
theorem x389 : Dead s389 := closePlan 2 p389 (prepend x365 (prepend x368 (prepend x375 (prepend x376 (prepend x377 (prepend x378 (prepend x379 (prepend x380 (prepend x381 (prepend x382 (prepend x383 (prepend x384 (prepend x385 (prepend x386 (prepend x387 (prepend x388 knownNil)))))))))))))))) c389
theorem x390 : Dead s390 := closePlan 2 p390 (prepend x349 (prepend x364 (prepend x389 knownNil))) c390
theorem x391 : Dead s391 := closePlan 1 p391 knownNil c391
theorem x392 : Dead s392 := closePlan 2 p392 (prepend x391 knownNil) c392
theorem x393 : Dead s393 := closePlan 2 p393 (prepend x392 knownNil) c393
theorem x394 : Dead s394 := closePlan 2 p394 (prepend x393 knownNil) c394
theorem x395 : Dead s395 := closePlan 2 p395 (prepend x394 knownNil) c395
theorem x396 : Dead s396 := closePlan 2 p396 (prepend x395 knownNil) c396
theorem x397 : Dead s397 := closePlan 2 p397 knownNil c397
theorem x398 : Dead s398 := closePlan 2 p398 (prepend x397 knownNil) c398
theorem x399 : Dead s399 := closePlan 2 p399 (prepend x398 knownNil) c399
theorem x400 : Dead s400 := closePlan 2 p400 (prepend x399 knownNil) c400
theorem x401 : Dead s401 := closePlan 2 p401 (prepend x396 (prepend x400 knownNil)) c401
theorem x402 : Dead s402 := closePlan 2 p402 knownNil c402
theorem x403 : Dead s403 := closePlan 2 p403 (prepend x402 knownNil) c403
theorem x404 : Dead s404 := closePlan 2 p404 (prepend x401 (prepend x403 knownNil)) c404
theorem x405 : Dead s405 := closePlan 3 p405 knownNil c405
theorem x406 : Dead s406 := closePlan 2 p406 (prepend x405 knownNil) c406
theorem x407 : Dead s407 := closePlan 2 p407 (prepend x404 (prepend x406 knownNil)) c407
theorem x408 : Dead s408 := closePlan 2 p408 knownNil c408
theorem x409 : Dead s409 := closePlan 2 p409 (prepend x408 knownNil) c409
theorem x410 : Dead s410 := closePlan 2 p410 (prepend x409 knownNil) c410
theorem x411 : Dead s411 := closePlan 1 p411 knownNil c411
theorem x412 : Dead s412 := closePlan 2 p412 (prepend x410 (prepend x411 knownNil)) c412
theorem x413 : Dead s413 := closePlan 2 p413 (prepend x407 (prepend x412 knownNil)) c413
theorem x414 : Dead s414 := closePlan 3 p414 knownNil c414
theorem x415 : Dead s415 := closePlan 2 p415 (prepend x414 knownNil) c415
theorem x416 : Dead s416 := closePlan 2 p416 (prepend x415 knownNil) c416
theorem x417 : Dead s417 := closePlan 2 p417 (prepend x416 knownNil) c417
theorem x418 : Dead s418 := closePlan 2 p418 (prepend x417 knownNil) c418
theorem x419 : Dead s419 := closePlan 2 p419 (prepend x418 knownNil) c419
theorem x420 : Dead s420 := closePlan 3 p420 knownNil c420
theorem x421 : Dead s421 := closePlan 2 p421 (prepend x420 knownNil) c421
theorem x422 : Dead s422 := closePlan 2 p422 (prepend x419 (prepend x421 knownNil)) c422
theorem x423 : Dead s423 := closePlan 2 p423 (prepend x422 knownNil) c423
theorem x424 : Dead s424 := closePlan 2 p424 knownNil c424
theorem x425 : Dead s425 := closePlan 2 p425 (prepend x424 knownNil) c425
theorem x426 : Dead s426 := closePlan 2 p426 (prepend x425 knownNil) c426
theorem x427 : Dead s427 := closePlan 3 p427 knownNil c427
theorem x428 : Dead s428 := closePlan 2 p428 (prepend x427 knownNil) c428
theorem x429 : Dead s429 := closePlan 2 p429 (prepend x426 (prepend x428 knownNil)) c429
theorem x430 : Dead s430 := closePlan 2 p430 knownNil c430
theorem x431 : Dead s431 := closePlan 2 p431 (prepend x430 knownNil) c431
theorem x432 : Dead s432 := closePlan 1 p432 knownNil c432
theorem x433 : Dead s433 := closePlan 1 p433 knownNil c433
theorem x434 : Dead s434 := closePlan 2 p434 (prepend x431 (prepend x432 (prepend x433 knownNil))) c434
theorem x435 : Dead s435 := closePlan 2 p435 (prepend x413 (prepend x423 (prepend x429 (prepend x434 knownNil)))) c435
theorem x436 : Dead s436 := closePlan 2 p436 knownNil c436
theorem x437 : Dead s437 := closePlan 1 p437 knownNil c437
theorem x438 : Dead s438 := closePlan 2 p438 (prepend x435 (prepend x436 (prepend x437 knownNil))) c438
theorem x439 : Dead s439 := closePlan 3 p439 knownNil c439
theorem x440 : Dead s440 := closePlan 3 p440 (prepend x439 knownNil) c440
theorem x441 : Dead s441 := closePlan 2 p441 (prepend x440 knownNil) c441
theorem x442 : Dead s442 := closePlan 2 p442 (prepend x441 knownNil) c442
theorem x443 : Dead s443 := closePlan 1 p443 knownNil c443
theorem x444 : Dead s444 := closePlan 1 p444 knownNil c444
theorem x445 : Dead s445 := closePlan 2 p445 (prepend x442 (prepend x443 (prepend x444 knownNil))) c445
theorem x446 : Dead s446 := closePlan 2 p446 (prepend x438 (prepend x445 knownNil)) c446
theorem x447 : Dead s447 := closePlan 3 p447 knownNil c447
theorem x448 : Dead s448 := closePlan 2 p448 (prepend x447 knownNil) c448
theorem x449 : Dead s449 := closePlan 2 p449 (prepend x446 (prepend x448 knownNil)) c449
theorem x450 : Dead s450 := closePlan 1 p450 knownNil c450
theorem x451 : Dead s451 := closePlan 1 p451 knownNil c451
theorem x452 : Dead s452 := closePlan 1 p452 knownNil c452
theorem x453 : Dead s453 := closePlan 1 p453 knownNil c453
theorem x454 : Dead s454 := closePlan 2 p454 (prepend x450 (prepend x451 (prepend x452 (prepend x453 knownNil)))) c454
theorem x455 : Dead s455 := closePlan 1 p455 knownNil c455
theorem x456 : Dead s456 := closePlan 1 p456 knownNil c456
theorem x457 : Dead s457 := closePlan 2 p457 (prepend x455 (prepend x456 knownNil)) c457
theorem x458 : Dead s458 := closePlan 4 p458 knownNil c458
theorem x459 : Dead s459 := closePlan 2 p459 (prepend x449 (prepend x454 (prepend x457 (prepend x458 knownNil)))) c459
theorem x460 : Dead s460 := closePlan 1 p460 knownNil c460
theorem x461 : Dead s461 := closePlan 1 p461 knownNil c461
theorem x462 : Dead s462 := closePlan 2 p462 (prepend x460 (prepend x461 knownNil)) c462
theorem x463 : Dead s463 := closePlan 2 p463 knownNil c463
theorem x464 : Dead s464 := closePlan 2 p464 (prepend x462 (prepend x463 knownNil)) c464
theorem x465 : Dead s465 := closePlan 2 p465 (prepend x459 (prepend x464 knownNil)) c465
theorem x466 : Dead s466 := closePlan 1 p466 knownNil c466
theorem x467 : Dead s467 := closePlan 1 p467 knownNil c467
theorem x468 : Dead s468 := closePlan 2 p468 (prepend x466 (prepend x467 knownNil)) c468
theorem x469 : Dead s469 := closePlan 2 p469 knownNil c469
theorem x470 : Dead s470 := closePlan 2 p470 (prepend x468 (prepend x469 knownNil)) c470
theorem x471 : Dead s471 := closePlan 2 p471 (prepend x470 knownNil) c471
theorem x472 : Dead s472 := closePlan 2 p472 (prepend x390 (prepend x465 (prepend x471 knownNil))) c472
theorem x473 : Dead s473 := closePlan 1 p473 knownNil c473
theorem x474 : Dead s474 := closePlan 1 p474 knownNil c474
theorem x475 : Dead s475 := closePlan 1 p475 knownNil c475
theorem x476 : Dead s476 := closePlan 2 p476 knownNil c476
theorem x477 : Dead s477 := closePlan 2 p477 (prepend x476 knownNil) c477
theorem x478 : Dead s478 := closePlan 2 p478 (prepend x477 knownNil) c478
theorem x479 : Dead s479 := closePlan 4 p479 (prepend x478 knownNil) c479
theorem x480 : Dead s480 := closePlan 1 p480 knownNil c480
theorem x481 : Dead s481 := closePlan 1 p481 knownNil c481
theorem x482 : Dead s482 := closePlan 1 p482 knownNil c482
theorem x483 : Dead s483 := closePlan 2 p483 (prepend x482 knownNil) c483
theorem x484 : Dead s484 := closePlan 2 p484 knownNil c484
theorem x485 : Dead s485 := closePlan 2 p485 knownNil c485
theorem x486 : Dead s486 := closePlan 1 p486 knownNil c486
theorem x487 : Dead s487 := closePlan 2 p487 (prepend x483 (prepend x484 (prepend x485 (prepend x486 knownNil)))) c487
theorem x488 : Dead s488 := closePlan 2 p488 knownNil c488
theorem x489 : Dead s489 := closePlan 2 p489 knownNil c489
theorem x490 : Dead s490 := closePlan 1 p490 knownNil c490
theorem x491 : Dead s491 := closePlan 1 p491 knownNil c491
theorem x492 : Dead s492 := closePlan 1 p492 knownNil c492
theorem x493 : Dead s493 := closePlan 2 p493 (prepend x491 (prepend x492 knownNil)) c493
theorem x494 : Dead s494 := closePlan 1 p494 knownNil c494
theorem x495 : Dead s495 := closePlan 1 p495 knownNil c495
theorem x496 : Dead s496 := closePlan 2 p496 (prepend x493 (prepend x494 (prepend x495 knownNil))) c496
theorem x497 : Dead s497 := closePlan 1 p497 knownNil c497
theorem x498 : Dead s498 := closePlan 2 p498 (prepend x496 (prepend x497 knownNil)) c498
theorem x499 : Dead s499 := closePlan 1 p499 knownNil c499
theorem x500 : Dead s500 := closePlan 2 p500 (prepend x499 knownNil) c500
theorem x501 : Dead s501 := closePlan 2 p501 knownNil c501
theorem x502 : Dead s502 := closePlan 2 p502 (prepend x500 (prepend x501 knownNil)) c502
theorem x503 : Dead s503 := closePlan 1 p503 knownNil c503
theorem x504 : Dead s504 := closePlan 2 p504 (prepend x503 knownNil) c504
theorem x505 : Dead s505 := closePlan 1 p505 knownNil c505
theorem x506 : Dead s506 := closePlan 2 p506 (prepend x505 knownNil) c506
theorem x507 : Dead s507 := closePlan 2 p507 (prepend x498 (prepend x502 (prepend x504 (prepend x506 knownNil)))) c507
theorem x508 : Dead s508 := closePlan 1 p508 knownNil c508
theorem x509 : Dead s509 := closePlan 2 p509 (prepend x508 knownNil) c509
theorem x510 : Dead s510 := closePlan 1 p510 knownNil c510
theorem x511 : Dead s511 := closePlan 1 p511 knownNil c511
theorem x512 : Dead s512 := closePlan 2 p512 (prepend x509 (prepend x510 (prepend x511 knownNil))) c512
theorem x513 : Dead s513 := closePlan 1 p513 knownNil c513
theorem x514 : Dead s514 := closePlan 1 p514 knownNil c514
theorem x515 : Dead s515 := closePlan 2 p515 (prepend x512 (prepend x513 (prepend x514 knownNil))) c515
theorem x516 : Dead s516 := closePlan 1 p516 knownNil c516
theorem x517 : Dead s517 := closePlan 1 p517 knownNil c517
theorem x518 : Dead s518 := closePlan 2 p518 (prepend x516 (prepend x517 knownNil)) c518
theorem x519 : Dead s519 := closePlan 1 p519 knownNil c519
theorem x520 : Dead s520 := closePlan 2 p520 (prepend x515 (prepend x518 (prepend x519 knownNil))) c520
theorem x521 : Dead s521 := closePlan 2 p521 (prepend x507 (prepend x520 knownNil)) c521
theorem x522 : Dead s522 := closePlan 2 p522 (prepend x521 knownNil) c522
theorem x523 : Dead s523 := closePlan 3 p523 knownNil c523
theorem x524 : Dead s524 := closePlan 2 p524 (prepend x523 knownNil) c524
theorem x525 : Dead s525 := closePlan 2 p525 (prepend x524 knownNil) c525
theorem x526 : Dead s526 := closePlan 2 p526 (prepend x525 knownNil) c526
theorem x527 : Dead s527 := closePlan 3 p527 (prepend x522 (prepend x526 knownNil)) c527
theorem x528 : Dead s528 := closePlan 2 p528 (prepend x527 knownNil) c528
theorem x529 : Dead s529 := closePlan 2 p529 (prepend x528 knownNil) c529
theorem x530 : Dead s530 := closePlan 3 p530 knownNil c530
theorem x531 : Dead s531 := closePlan 2 p531 (prepend x530 knownNil) c531
theorem x532 : Dead s532 := closePlan 2 p532 (prepend x531 knownNil) c532
theorem x533 : Dead s533 := closePlan 2 p533 (prepend x529 (prepend x532 knownNil)) c533
theorem x534 : Dead s534 := closePlan 3 p534 knownNil c534
theorem x535 : Dead s535 := closePlan 2 p535 knownNil c535
theorem x536 : Dead s536 := closePlan 3 p536 (prepend x534 (prepend x535 knownNil)) c536
theorem x537 : Dead s537 := closePlan 2 p537 knownNil c537
theorem x538 : Dead s538 := closePlan 2 p538 (prepend x537 knownNil) c538
theorem x539 : Dead s539 := closePlan 2 p539 (prepend x538 knownNil) c539
theorem x540 : Dead s540 := closePlan 3 p540 (prepend x539 knownNil) c540
theorem x541 : Dead s541 := closePlan 2 p541 (prepend x540 knownNil) c541
theorem x542 : Dead s542 := closePlan 4 p542 (prepend x536 (prepend x541 knownNil)) c542
theorem frontier2 : Known [] := knownNil
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route2 : ElevenQ53Quarter.route [] 48 ⟨[37,31,53],[2],140609583,28,54⟩ [(6121,false),(1531,true)] = true := by decide +kernel
theorem close2 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,false),(1531,true)] R) : False :=
  ElevenQ53Quarter.route_sound ha [] (fun n hn U => frontier2 n hn ha U) 48 r sat route2
theorem frontier11 : Known [s0,s1,s2,s3,s4,s11,s55,s56,s57,s172,s173,s174,s176,s177,s178,s215,s222,s313,s472,s473,s474,s475,s479,s480,s481,s487,s488,s489,s490,s533,s542] := (prepend x0 (prepend x1 (prepend x2 (prepend x3 (prepend x4 (prepend x11 (prepend x55 (prepend x56 (prepend x57 (prepend x172 (prepend x173 (prepend x174 (prepend x176 (prepend x177 (prepend x178 (prepend x215 (prepend x222 (prepend x313 (prepend x472 (prepend x473 (prepend x474 (prepend x475 (prepend x479 (prepend x480 (prepend x481 (prepend x487 (prepend x488 (prepend x489 (prepend x490 (prepend x533 (prepend x542 knownNil)))))))))))))))))))))))))))))))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route11 : ElevenQ53Quarter.route [s0,s1,s2,s3,s4,s11,s55,s56,s57,s172,s173,s174,s176,s177,s178,s215,s222,s313,s472,s473,s474,s475,s479,s480,s481,s487,s488,s489,s490,s533,s542] 48 ⟨[37,31,53],[1,1],140609583,28,54⟩ [(6121,false),(1531,true)] = true := by decide +kernel
theorem close11 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,false),(1531,true)] R) : False :=
  ElevenQ53Quarter.route_sound ha [s0,s1,s2,s3,s4,s11,s55,s56,s57,s172,s173,s174,s176,s177,s178,s215,s222,s313,s472,s473,s474,s475,s479,s480,s481,s487,s488,s489,s490,s533,s542] (fun n hn U => frontier11 n hn ha U) 48 r sat route11

end OMA.ElevenQ53Window

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H3 := by
  intro a R ha prime balance unused budget first second
  have sat : OMA.ElevenQ53Quarter.Honors [(6121,false),(1531,true)] R := by
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · simp [first]
    · simp [second]
  obtain one | two := OMA.ElevenQ53Window.q53_realizes ha prime balance unused budget
  · exact OMA.ElevenQ53Window.close2 ha R one sat
  · exact OMA.ElevenQ53Window.close11 ha R two sat
