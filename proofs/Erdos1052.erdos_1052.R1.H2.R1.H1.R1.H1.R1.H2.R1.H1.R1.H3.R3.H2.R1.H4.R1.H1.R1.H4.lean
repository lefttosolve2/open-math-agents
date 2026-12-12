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
def Pa : ℕ := 131071
def Pb : ℕ := 524287
def Pc : ℕ := 4194271
def Pd : ℕ := 1048573
def Pe : ℕ := 16777183
def Pf : ℕ := 262111
def Pg : ℕ := 1048447
def Ph : ℕ := 33554167
def Pi : ℕ := 149503
def Pj : ℕ := 1728511
def Pk : ℕ := 249727
def Pl : ℕ := 1951
def Pm : ℕ := 1568767
def Pn : ℕ := 8191
def Po : ℕ := 16381
def Pp : ℕ := 67108351
def Pq : ℕ := 524221
def Pr : ℕ := 579583
def Ps : ℕ := 211
def Pt : ℕ := 194911
def Pu : ℕ := 2096893
def Pv : ℕ := 27127
def Pw : ℕ := 383
def Px : ℕ := 4636663
def Py : ℕ := 499711
def Pz : ℕ := 9343
def PA : ℕ := 388111
def PB : ℕ := 98047
def PC : ℕ := 3995647
def PD : ℕ := 127
def PE : ℕ := 25100287
def PF : ℕ := 33548287
def PG : ℕ := 38273023
def PH : ℕ := 2147483647
def PI : ℕ := 53887
def PJ : ℕ := 2405791
def PK : ℕ := 63963007
def PL : ℕ := 421
def PM : ℕ := 15607
def PN : ℕ := 4811581
def PO : ℕ := 4194272
def PP : ℕ := 6091
def PQ : ℕ := 7995391
def PR : ℕ := 761
def PS : ℕ := 1724413
def PT : ℕ := 862207
def PU : ℕ := 3448831
def PV : ℕ := 107773
def PW : ℕ := 524288
def PX : ℕ := 255721471
def PY : ℕ := 2147477503
def PZ : ℕ := 31231
def Paa : ℕ := 55312351
def Pab : ℕ := 499423
def Pac : ℕ := 536866807
def Pad : ℕ := 49141
def Pae : ℕ := 776221
def Paf : ℕ := 9623161
def Pag : ℕ := 25161727
def Pah : ℕ := 1073733343
def Pai : ℕ := 74167
def Paj : ℕ := 306151423
def Pak : ℕ := 2031103
def Pal : ℕ := 18541
def Pam : ℕ := 24571
def Pan : ℕ := 3104887
def Pao : ℕ := 223087
def Pap : ℕ := 433981
def Paq : ℕ := 1523
def Par : ℕ := 10252183
def Pas : ℕ := 2046816223
def Pat : ℕ := 1048574
def Pau : ℕ := 216991
def Pav : ℕ := 6143
def Paw : ℕ := 127926013
def Pax : ℕ := 55181311
def Pay : ℕ := 50200543
def Paz : ℕ := 786271
def PaA : ℕ := 12474367
def PaB : ℕ := 3967
def PaC : ℕ := 75181
def PaD : ℕ := 1769996287
def PaE : ℕ := 323251
def PaF : ℕ := 24948607
def PaG : ℕ := 126943
def PaH : ℕ := 31981567
def PaI : ℕ := 100646911
def PaJ : ℕ := 2373247
def PaK : ℕ := 412199034943
def PaL : ℕ := 16777184
def PaM : ℕ := 33554168
def PaN : ℕ := 7157503
def PaO : ℕ := 1568768
def PaP : ℕ := 20504383
def PaQ : ℕ := 50200573
def PaR : ℕ := 1572607
def PaS : ℕ := 1281523
def PaT : ℕ := 131072
def PaU : ℕ := 67108352
def PaV : ℕ := 127860223
def PaW : ℕ := 220725247
def PaX : ℕ := 882789847
def PaY : ℕ := 1728512
def PaZ : ℕ := 8192
def Pba : ℕ := 198712831
def Pbb : ℕ := 262112
def Pbc : ℕ := 25100288
def Pbd : ℕ := 1610283007
def Pbe : ℕ := 612366631
def Pbf : ℕ := 76985287
def Pbg : ℕ := 15990781
def Pbh : ℕ := 71881
def Pbi : ℕ := 2405792
def Pbj : ℕ := 249728
def Pbk : ℕ := 16248823
def Pbl : ℕ := 245863
def Pbm : ℕ := 185683
def Pbn : ℕ := 153970591
def Pbo : ℕ := 593492863
def Pbp : ℕ := 4811582
def Pbq : ℕ := 4636664
def Pbr : ℕ := 2096894
def Pbs : ℕ := 1048448
def Pbt : ℕ := 6209773
def Pbu : ℕ := 6943711
def Pbv : ℕ := 579584
def Pbw : ℕ := 388112
def Pbx : ℕ := 68718952447
def Pby : ℕ := 25741
def Pbz : ℕ := 16248703
def PbA : ℕ := 24952831
def PbB : ℕ := 511442941
def PbC : ℕ := 2570401
def PbD : ℕ := 1023279391
def PbE : ℕ := 1186985983
def PbF : ℕ := 3933823
def PbG : ℕ := 63368671
def PbH : ℕ := 2970943
def PbI : ℕ := 149504
def PbJ : ℕ := 153064063
def PbK : ℕ := 222198271
def PbL : ℕ := 1769773471
def PbM : ℕ := 2045763583
def PbN : ℕ := 3191865343
def PbO : ℕ := 3293287
def PbP : ℕ := 1285411
def PbQ : ℕ := 18238903
def PbR : ℕ := 125882221
def PbS : ℕ := 114220543
def PbT : ℕ := 328070143
def PbU : ℕ := 9623162
def PbV : ℕ := 3471847
def PbW : ℕ := 26147686076527
def PbX : ℕ := 1023410041
def PbY : ℕ := 1820165887
def PbZ : ℕ := 1073733344
def Pca : ℕ := 63963008
def Pcb : ℕ := 36803071
def Pcc : ℕ := 99615751
def Pcd : ℕ := 57260023
def Pce : ℕ := 63926143
def Pcf : ℕ := 31545343
def Pcg : ℕ := 4294148101
def Pch : ℕ := 63918661
def Pci : ℕ := 33548286
def Pcj : ℕ := 103058112511
def Pck : ℕ := 627065224921
def Pcl : ℕ := 817117528063
def Pcm : ℕ := 137422045183
def Pcn : ℕ := 511705021
def Pco : ℕ := 442498807
def Pcp : ℕ := 255852511
def Pcq : ℕ := 255721472
def Pcr : ℕ := 397425151
def Pcs : ℕ := 794851327
def Pct : ℕ := 190167871
def Pcu : ℕ := 459182263
def Pcv : ℕ := 113011324927
def Pcw : ℕ := 164034943
def Ka : List ℕ := [Pt,Pk,Pf,Pq,Pb,Paz,Pg,Pd,Pu]
def Kb : List ℕ := [Py,PY,Pcj,274825478461,452045176831,Pck,Pcl]
def Kc : List ℕ := [1166654431,PH,3193438207,4666617727,6386876413,9333235447,9333235453]
def Kd : List ℕ := [PR,Py,PY,274825478461,452045176831,Pck,824464900087]
def Ke : List ℕ := [PR,Po,Pa,Pe,Pbd,Pas,PH,4028231071]
def Kf : List ℕ := [Pag,Pp,PbX,PH,11973278731,Pcm]
def Kg : List ℕ := [Pg,Pag,Pp,PH,11973278731,130996485247]
def Kh : List ℕ := [Pa,PaP,PaI,Paj,16374560767,Pcm]
def Ki : List ℕ := [73,PI,Pab,Pu,PaA,Pe,Ph,PaI]
def Kj : List ℕ := [PL,Pag,Pp,PbX,PbY,Pcm]
def Kk : List ℕ := [PR,Pq,Pd,PQ,Pag,Pax,Paj]
def Kl : List ℕ := [PL,Pg,Pag,Pp,PbY,130996485247]
def Km : List ℕ := [61,73,PL,PR,Po,Pam]
def Kn : List ℕ := [61,PL,PR,Pav,Pn,Pz]
def Ko : List ℕ := [Pg,Pag,PbX,PbY,226020926167]
def Kp : List ℕ := [Pl,Pav,Po,PI,Pa,Pi,Pb,PaA]
def Kq : List ℕ := [PP,PI,Pa,Pf,Pb,36457951,PaI]
def Kr : List ℕ := [73,Pav,Po,PI,Pt,Pd,PC,Pc]
def Ks : List ℕ := [73,PR,Po,Pa,Py,Paz,Pd,PU]
def Kt : List ℕ := [73,PL,PR,Py,Paz,Pd,Pc,PF]
def Ku : List ℕ := [PR,Pz,Pq,Pd,PQ,Pag,Pax]
def Kv : List ℕ := [73,PP,PM,PI,Pa,Pf,Pb,Pag]
def Kw : List ℕ := [73,PM,PV,PaR,Pu,PaA,Pe]
def Kx : List ℕ := [73,Pl,Po,PI,Pa,Pt,Pd,PaR]
def Ky : List ℕ := [Pav,Pq,Pd,PaP,Paj,Pcn]
def Kz : List ℕ := [73,PR,Po,Pa,Py,Pb,Paz,PT]
def KA : List ℕ := [Pl,PP,Pav,Po,PI,Pa,Pi,Pb]
def KB : List ℕ := [73,PL,PR,Po,Py,Paz,Pd,Pc]
def KC : List ℕ := [73,PL,PR,Po,Pa,Py,Paz,Pd]
def KD : List ℕ := [73,Po,Pa,Py,Pb,Paz,PaS]
def KE : List ℕ := [PP,PI,Pa,Pq,36457951,PaI]
def KF : List ℕ := [73,PP,PM,PI,Pa,Pq,Pag]
def KG : List ℕ := [Pl,PP,Pn,Pam,PV,Pa,Pi]
def KH : List ℕ := [Paq,Pz,Po,Pad,PI,Pa,Pk]
def KI : List ℕ := [PL,PR,Pav,Pz,Pa,Pg,PQ]
def KJ : List ℕ := [Pl,PP,Pn,Pad,PI,Pa,Pi]
def KK : List ℕ := [73,Pl,Pav,Po,PV,Pt,Pb]
def KL : List ℕ := [Paq,Pn,Pz,PM,Pad,PI,Pa]
def KM : List ℕ := [Paq,Pl,Pz,Po,Pad,PI,Pa]
def KN : List ℕ := [PL,Pl,PP,Pn,Pad,Pa,Pi]
def KO : List ℕ := [73,Pl,PP,Pn,Pam,PV,Pa]
def KP : List ℕ := [73,PL,PR,Po,Pam,Pa,Py]
def KQ : List ℕ := [73,Pl,PP,Pn,Pad,PI,Pa]
def KR : List ℕ := [61,PL,PR,Pav,Pz,Pa,Pg]
def KS : List ℕ := [Pl,PP,Pn,Pad,PV,Pi]
def KT : List ℕ := [73,PL,Pl,PP,Pn,Pad,Pa]
def KU : List ℕ := [61,Pav,Pn,Pz,PaS,Pc]
def KV : List ℕ := [Pl,PP,Pn,Pad,PI,Pi]
def KW : List ℕ := [Paq,Pn,Pz,PM,Pad,PV]
def KX : List ℕ := [Paq,Pl,Pz,Po,Pad,PV]
def KY : List ℕ := [PU,PbF,Pc,14349463]
def KZ : List ℕ := [61,73,PL,PR,Po,Pam,Pa]
def Kaa : List ℕ := [61,PR,Po,Pam,Pa,Pbl]
def Kab : List ℕ := [61,PL,PR,Pav,Pn,Pz,Pa]
def Kac : List ℕ := [Paq,Pn,Pz,PM,Pad,PI]
def Kad : List ℕ := [PL,PR,Pav,Pz,Pf,Py]
def Kae : List ℕ := [73,Pl,PP,Pn,Pad,PV]
def Kaf : List ℕ := [73,Pl,PP,Pn,Pad,PI]
def Kag : List ℕ := [61,PL,PR,Pav,Pz,Pq]
def Kah : List ℕ := [61,PL,PR,Pav,Pz,Pf]
def Kai : List ℕ := [73,PL,PR,Pn,Pam,PZ]
def Kaj : List ℕ := [73,PL,PP,Pav,Pn,PM]
def Kak : List ℕ := [73,PL,Pl,PP,Pav,Po]
def Kal : List ℕ := [73,PL,Pl,PP,Pn,Pam]
def s0 : Node := (n0 [71,73,487,6781] 43 6782)
def p0 : Plan := .next 7 [(Pn,.tail 6),(Pz,.tail 7),(15583,.tail 2)]
def s1 : Node := (n0 [71,73,487,3391,Pn] 55 PaZ)
def p1 : Plan := .next 5 [(Pz,.tail 4),(15583,.tail 5),(Po,.tail 4),(20731,.tail 2)]
def s2 : Node := (n0 [53,71,73,487,Pn] 49 PaZ)
def p2 : Plan := .tail 5
def s3 : Node := (n0 [61,Pf,Pb,Pr,Pj,Paf,Pp] 141 PaU)
def p3 : Plan := .next 5 [(Pbf,.tail 5),(210878341,.tail 2)]
def s4 : Node := (n0 [61,Pa,Pf,Pb,Pr,Pj,Paf] 132 PbU)
def p4 : Plan := .next 6 [(PaH,.tail 3),(Paa,.tail 6),(Pp,.exit),(Pbf,.tail 2)]
def s5 : Node := (n0 [Pa,Pf,Pr,Pj,PN,Pe,PaH] 155 31981568)
def p5 : Plan := .next 2 [(Paa,.next 1 [(Pp,.next 6 [(Pbn,.tail 6),(Pco,.tail 3)])]),(Pp,.tail 2)]
def s6 : Node := (n0 [61,Pa,Pf,Pr,Pj,PN,Pe] 136 PaL)
def p6 : Plan := .next 2 [(PaH,.exit),(Paa,.tail 2)]
def s7 : Node := (n0 [61,Pa,Pf,Pb,Pr,Pj,PN] 131 Pbp)
def p7 : Plan := .next 6 [(PQ,.tail 6),(Paf,.exit),(Pe,.exit),(PaH,.tail 3)]
def s8 : Node := (n0 [61,Pa,Pf,Pj,PJ,Px,Pe] 138 PaL)
def p8 : Plan := .next 6 [(PaH,.tail 6),(Paa,.tail 2)]
def s9 : Node := (n0 [61,Pa,Pf,Pb,Pj,PJ,Px] 133 Pbq)
def p9 : Plan := .next 4 [(PQ,.tail 4),(Pe,.exit),(PaH,.tail 3)]
def s10 : Node := (n0 [61,Pa,Pf,Pb,Pr,Pj,PJ] 130 Pbi)
def p10 : Plan := .next 5 [(Pc,.tail 4),(Px,.exit),(PN,.exit),(PQ,.tail 5)]
def s11 : Node := (n0 [61,PaC,Pf,Pb,Pj,Pc,Px] 133 Pbq)
def p11 : Plan := .next 5 [(PQ,.next 7 [(9623167,.tail 5),(Pbg,.tail 7),(Pe,.tail 3)]),(9623167,.tail 5),(Pe,.tail 3)]
def s12 : Node := (n0 [61,PaC,Pf,Pb,Pr,Pj,Pc] 130 PO)
def p12 : Plan := .next 5 [(Px,.exit),(PQ,.tail 5),(9623167,.tail 2)]
def s13 : Node := (n0 [61,PaC,Pa,Pf,Pb,Pr,Pj] 125 PaY)
def p13 : Plan := .next 5 [(PJ,.exit),(Pc,.exit),(Px,.tail 5),(PQ,.tail 3)]
def s14 : Node := (n0 [Ps,Pf,Pb,Px,PQ,Paf,Pah] 152 PbZ)
def p14 : Plan := .tail 5
def s15 : Node := (n0 [Ps,Pf,Pb,Px,PQ,Paf,Ph] 147 PaM)
def p15 : Plan := .next 3 [(Pah,.exit),(1231764607,.tail 3),(PbL,.tail 2),(PaD,.tail 3),(PH,.tail 3)]
def s16 : Node := (n0 [Ps,Pf,Pb,Pc,Px,PQ,Paf] 144 PbU)
def p16 : Plan := .next 4 [(Ph,.exit),(Pbf,.tail 4)]
def s17 : Node := (n0 [Ps,Pf,Pb,Pc,Px,PN,PQ] 143 7995392)
def p17 : Plan := .next 7 [(Paf,.exit),(Pbg,.tail 7),(Pe,.tail 3)]
def s18 : Node := (n0 [61,Ps,Pf,Pb,Pc,Px,PN] 126 Pbp)
def p18 : Plan := .next 5 [(PQ,.exit),(Paf,.tail 5),(Pe,.tail 3)]
def s19 : Node := (n0 [61,Ps,Pf,Pb,PJ,Pc,Px] 125 Pbq)
def p19 : Plan := .next 3 [(PN,.exit),(PQ,.tail 3)]
def s20 : Node := (n0 [61,Ps,Pf,Pb,Pr,PJ,Pc] 122 PO)
def p20 : Plan := .next 6 [(Px,.exit),(PN,.tail 6)]
def s21 : Node := (n0 [61,Ps,Pa,Pf,Pb,Pr,PJ] 117 Pbi)
def p21 : Plan := .next 6 [(Pc,.exit),(Px,.tail 6),(PN,.tail 4)]
def s22 : Node := (n0 [61,Ps,PaC,Pf,Pr,Pd,Pc] 118 PO)
def p22 : Plan := .next 6 [(PQ,.tail 3),(9623167,.tail 6),(31726381,.tail 3),(PaH,.tail 2)]
def s23 : Node := (n0 [61,Ps,PaC,Pa,Pf,Pr,Pd] 113 Pat)
def p23 : Plan := .next 3 [(Pc,.exit),(Px,.next 8 [(PQ,.tail 8),(9623167,.tail 3),(31726381,.tail 2)]),(PQ,.tail 3)]
def s24 : Node := (n0 [61,Ps,PaC,Pa,Pf,Pb,Pr] 112 Pbv)
def p24 : Plan := .next 4 [(Pd,.exit),(Pj,.exit),(PJ,.exit),(Pc,.tail 4)]
def s25 : Node := (n0 [61,Ps,283,PaC,Pa,Pf,Pb] 101 PW)
def p25 : Plan := .next 4 [(Pr,.exit),(Pd,.next 4 [(Pj,.next 8 [(2209663,.tail 8),(PJ,.tail 5)]),(2209663,.tail 4),(PJ,.tail 3)]),(Pj,.tail 4),(2209663,.tail 2)]
def s26 : Node := (n0 [283,Pa,Pq,Pb,Pj,PJ,PQ] 137 7995392)
def p26 : Plan := .next 3 [(Paa,.next 5 [(Pp,.tail 5),(Pcp,.tail 4)]),(Pp,.tail 3)]
def s27 : Node := (n0 [61,283,Pa,Pq,Pb,Pj,PJ] 120 Pbi)
def p27 : Plan := .next 4 [(PQ,.exit),(Pe,.tail 4),(PaH,.tail 2)]
def s28 : Node := (n0 [61,283,PaC,Pq,Pb,Pj,Pc] 120 PO)
def p28 : Plan := .next 7 [(PQ,.tail 7),(9623167,.tail 4),(Pe,.tail 2)]
def s29 : Node := (n0 [61,283,PaC,Pa,Pq,Pb,Pj] 115 PaY)
def p29 : Plan := .next 4 [(2209663,.tail 4),(PJ,.exit),(Pc,.exit),(PQ,.tail 4)]
def s30 : Node := (n0 [Ps,283,Pq,Pc,PQ,Paf,Pe] 136 PaL)
def p30 : Plan := .tail 6
def s31 : Node := (n0 [Ps,283,Pq,Pb,Pc,PQ,Paf] 131 PbU)
def p31 : Plan := .next 4 [(Pbg,.tail 4),(Pe,.exit),(Ph,.tail 3)]
def s32 : Node := (n0 [Ps,283,Pq,Pb,Pc,PN,PQ] 130 7995392)
def p32 : Plan := .next 4 [(Paf,.exit),(Pbg,.tail 4),(Pe,.tail 2)]
def s33 : Node := (n0 [61,Ps,283,Pq,Pb,Pc,PN] 113 Pbp)
def p33 : Plan := .next 5 [(PQ,.exit),(Paf,.tail 5),(Pe,.tail 2)]
def s34 : Node := (n0 [61,Ps,283,Pq,Pb,PJ,Pc] 112 PO)
def p34 : Plan := .next 3 [(PN,.exit),(PQ,.tail 3)]
def s35 : Node := (n0 [61,Ps,283,Pa,Pq,Pb,PJ] 107 Pbi)
def p35 : Plan := .next 5 [(Pc,.exit),(PN,.tail 5)]
def s36 : Node := (n0 [61,Ps,283,PaC,Pa,Pq,Pb] 102 PW)
def p36 : Plan := .next 8 [(Pd,.tail 4),(Pj,.exit),(2209663,.tail 8),(PJ,.exit),(Pc,.tail 3)]
def s37 : Node := (n0 [61,Pq,Pr,Pj,Paf,Pp] 123 PaU)
def p37 : Plan := .next 1 [(Pbf,.next 7 [(Pac,.tail 7),(PbD,.tail 3),(PbE,.tail 3),(2046820351,.tail 2)])]
def s38 : Node := (n0 [61,Pa,Pq,Pr,Pj,Paf] 114 PbU)
def p38 : Plan := .next 6 [(Paa,.tail 6),(Pp,.exit),(Pbf,.tail 2)]
def s39 : Node := (n0 [61,Pa,Pq,Pr,Pj,PN] 113 Pbp)
def p39 : Plan := .next 6 [(PQ,.tail 6),(Paf,.exit),(PaH,.tail 3)]
def s40 : Node := (n0 [61,Pa,Pq,Pr,Pj,PJ] 112 Pbi)
def p40 : Plan := .next 7 [(Pc,.tail 4),(Px,.tail 7),(PN,.exit),(PQ,.tail 2)]
def s41 : Node := (n0 [61,PaC,Pa,Pq,Pr,Pj] 107 PaY)
def p41 : Plan := .next 6 [(PJ,.exit),(Pc,.tail 6),(Px,.tail 4),(PQ,.tail 2)]
def s42 : Node := (n0 [61,Ps,Pq,Pr,PJ,Pc] 104 PO)
def p42 : Plan := .next 4 [(Px,.next 2 [(PN,.next 3 [(PQ,.next 7 [(Paf,.tail 7),(Pbg,.tail 2)]),(Paf,.tail 3)]),(PQ,.tail 2)]),(PN,.tail 4)]
def s43 : Node := (n0 [61,Ps,Pa,Pq,Pr,PJ] 99 Pbi)
def p43 : Plan := .next 5 [(Pc,.exit),(Px,.tail 5),(PN,.tail 3)]
def s44 : Node := (n0 [61,Ps,PaC,Pa,Pq,Pr] 94 Pbv)
def p44 : Plan := .next 3 [(Pj,.exit),(PJ,.exit),(Pc,.tail 3)]
def s45 : Node := (n0 [61,Ps,283,PaC,Pa,Pq] 83 524222)
def p45 : Plan := .next 3 [(Pb,.exit),(Pr,.exit),(Pj,.tail 3)]
def s46 : Node := (n0 [Pa,Pf,Py,Pr,PN,Paa] 130 55312352)
def p46 : Plan := .next 5 [(PK,.tail 4),(Pp,.tail 5)]
def s47 : Node := (n0 [Pa,Pf,Py,Pr,Pj,PN] 125 Pbp)
def p47 : Plan := .next 2 [(Paa,.exit),(PK,.next 2 [(Pp,.next 6 [(Paw,.tail 4),(Pbn,.tail 6)]),(Paw,.tail 2)]),(Pp,.tail 2)]
def s48 : Node := (n0 [Pa,Pf,Py,Pr,Pj,PJ] 124 Pbi)
def p48 : Plan := .next 1 [(Px,.next 6 [(Paa,.tail 3),(PK,.tail 6)]),(PN,.exit)]
def s49 : Node := (n0 [PaC,Pa,Pf,Py,Pr,Pj] 119 PaY)
def p49 : Plan := .next 7 [(PJ,.exit),(Pc,.tail 7),(Px,.tail 2)]
def s50 : Node := (n0 [Ps,Pf,Px,Paf,Ph,PK] 131 Pca)
def p50 : Plan := .next 5 [(Pbf,.next 4 [(Pbo,.tail 4),(Pah,.tail 4),(PbL,.tail 3),(PaD,.tail 3),(Pas,.tail 2)]),(Paw,.tail 5)]
def s51 : Node := (n0 [Ps,Pf,Py,Px,Paf,Ph] 124 PaM)
def p51 : Plan := .next 1 [(PK,.exit)]
def s52 : Node := (n0 [Ps,Pf,Py,Pc,Px,Paf] 121 PbU)
def p52 : Plan := .next 3 [(Ph,.exit),(PK,.tail 3)]
def s53 : Node := (n0 [Ps,Pf,Py,Pc,Px,PN] 120 Pbp)
def p53 : Plan := .next 1 [(Paf,.exit)]
def s54 : Node := (n0 [Ps,Pf,Py,PJ,Pc,Px] 119 Pbq)
def p54 : Plan := .next 1 [(PN,.exit)]
def s55 : Node := (n0 [Ps,Pf,Py,Pr,PJ,Pc] 116 PO)
def p55 : Plan := .next 2 [(Px,.exit),(PN,.tail 2)]
def s56 : Node := (n0 [Ps,Pa,Pf,Py,Pr,PJ] 111 Pbi)
def p56 : Plan := .next 3 [(Pc,.exit),(Px,.tail 3)]
def s57 : Node := (n0 [Ps,PaC,Pa,Pf,Py,Pr] 106 Pbv)
def p57 : Plan := .next 2 [(Pj,.exit),(PJ,.exit),(Pc,.tail 2)]
def s58 : Node := (n0 [Ps,283,Pf,Py,Pb,Pc,PN] 125 Pbp)
def p58 : Plan := .next 2 [(Paf,.next 7 [(Pe,.tail 7),(Ph,.tail 4),(PK,.tail 2)]),(Pe,.tail 2)]
def s59 : Node := (n0 [Ps,283,Pf,Py,Pb,PJ,Pc] 124 PO)
def p59 : Plan := .next 1 [(PN,.exit)]
def s60 : Node := (n0 [Ps,283,Pa,Pf,Py,Pb,PJ] 119 Pbi)
def p60 : Plan := .next 3 [(Pc,.exit),(PN,.tail 3)]
def s61 : Node := (n0 [283,PaC,Pa,Pf,Py,Pb,Pj] PD PaY)
def p61 : Plan := .next 9 [(PJ,.tail 8),(Pc,.tail 9)]
def s62 : Node := (n0 [Ps,283,PaC,Pa,Pf,Py,Pb] 114 PW)
def p62 : Plan := .next 5 [(Pd,.tail 5),(Pj,.exit),(PJ,.exit)]
def s63 : Node := (n0 [Ps,283,PaC,Pa,Pf,Py] 95 499712)
def p63 : Plan := .next 2 [(Pq,.next 8 [(Pj,.tail 8),(PJ,.tail 8)]),(Pb,.exit),(Pr,.exit),(Pj,.tail 2)]
def s64 : Node := (n0 [61,Ps,283,PaC,Pa,Pf] 82 Pbb)
def p64 : Plan := .next 3 [(Py,.exit),(Pq,.exit),(Pb,.exit),(Pr,.tail 3)]
def s65 : Node := (n0 [Pa,Pr,Pg,Pd,Paa,PK,Pbn] 164 153970592)
def p65 : Plan := .next 4 [(PbE,.tail 4),(1231764727,.tail 4),(Pas,.tail 4),(PY,.tail 2)]
def s66 : Node := (n0 [Pa,Pr,Pg,Pd,PN,Paa,PK] 159 Pca)
def p66 : Plan := .next 4 [(Paw,.tail 4),(Pbn,.exit),(Pco,.tail 4)]
def s67 : Node := (n0 [Py,Pr,Pg,Pd,Paa,Pp,Pbn] 166 153970592)
def p67 : Plan := .next 5 [(Pco,.tail 2),(Pac,.tail 4),(PbE,.tail 5),(1231764727,.tail 3),(PY,.tail 2)]
def s68 : Node := (n0 [Py,Pr,Pg,Pd,PN,Paa,Pp] 161 PaU)
def p68 : Plan := .next 5 [(Pbn,.exit),(Pco,.tail 5),(Pac,.tail 2)]
def s69 : Node := (n0 [Pa,Py,Pr,Pg,Pd,PN,Paa] 152 55312352)
def p69 : Plan := .next 1 [(PK,.exit),(Pp,.exit)]
def s70 : Node := (n0 [Pr,Pg,Pd,Pj,PK,Pbn,Pac] 171 536866808)
def p70 : Plan := .next 6 [(PbE,.tail 6),(1231764727,.tail 4),(Pas,.tail 3),(PY,.tail 2)]
def s71 : Node := (n0 [Pr,Pg,Pd,Pj,PK,Pp,Pbn] 168 153970592)
def p71 : Plan := .next 5 [(Pac,.exit),(PbE,.tail 5),(1231764727,.tail 4),(Pas,.tail 2)]
def s72 : Node := (n0 [Pr,Pg,Pd,Pj,PN,PK,Pp] 163 PaU)
def p72 : Plan := .next 7 [(Paw,.tail 7),(Pbn,.exit)]
def s73 : Node := (n0 [Pa,Pr,Pg,Pd,Pj,PN,PK] 154 Pca)
def p73 : Plan := .next 2 [(Pp,.exit),(Paw,.tail 2)]
def s74 : Node := (n0 [Pa,Py,Pr,Pg,Pd,Pj,PN] 147 Pbp)
def p74 : Plan := .next 2 [(Paa,.exit),(PK,.exit),(Pp,.tail 2)]
def s75 : Node := (n0 [Pg,Pd,Pj,PK,Pp,Pbo,1231764991] 181 1231764992)
def p75 : Plan := .next 8 [(Pas,.tail 8),(PY,.tail 3)]
def s76 : Node := (n0 [Pg,Pd,Pj,PJ,PK,Pp,Pbo] 172 593492864)
def p76 : Plan := .next 4 [(1231764991,.exit),(Pas,.tail 4),(PY,.tail 2)]
def s77 : Node := (n0 [Pg,Pd,Pj,PJ,Px,PK,Pp] 165 PaU)
def p77 : Plan := .next 5 [(Pac,.tail 5),(Pbo,.exit),(1231764991,.tail 4),(Pas,.tail 3),(PY,.tail 2)]
def s78 : Node := (n0 [Pa,Pg,Pd,Pj,PJ,Px,PK] 156 Pca)
def p78 : Plan := .next 2 [(Pp,.exit),(Paw,.tail 2)]
def s79 : Node := (n0 [Pa,Py,Pg,Pd,Pj,PJ,Px] 149 Pbq)
def p79 : Plan := .next 1 [(Paa,.next 4 [(PK,.tail 4),(Pp,.tail 4)]),(PK,.exit)]
def s80 : Node := (n0 [Pa,Py,Pr,Pg,Pd,Pj,PJ] 146 Pbi)
def p80 : Plan := .next 1 [(Px,.exit),(PN,.exit)]
def s81 : Node := (n0 [PaC,Pa,Py,Pr,Pg,Pd,Pj] 141 PaY)
def p81 : Plan := .next 7 [(Pu,.tail 6),(PJ,.exit),(Pc,.tail 7),(Px,.tail 2)]
def s82 : Node := (n0 [Ps,Pg,Pd,PK,Pbf,Pbo,Pah] 168 PbZ)
def p82 : Plan := .tail 6
def s83 : Node := (n0 [Ps,Pg,Pd,Ph,PK,Pbf,Pbo] 163 593492864)
def p83 : Plan := .next 5 [(Pah,.exit),(PaD,.tail 5),(Pas,.tail 3),(PY,.tail 2)]
def s84 : Node := (n0 [Ps,Pg,Pd,Px,Ph,PK,Pbf] 156 76985288)
def p84 : Plan := .next 5 [(442444633,.tail 4),(Pbo,.exit),(Pah,.tail 5),(PaD,.tail 4),(Pas,.tail 3),(PY,.tail 2)]
def s85 : Node := (n0 [Ps,Pg,Pd,Px,Paf,Ph,PK] 153 Pca)
def p85 : Plan := .next 1 [(Pbf,.exit),(Paw,.next 6 [(442444633,.tail 6),(Pbo,.tail 4)])]
def s86 : Node := (n0 [Ps,Py,Pg,Pd,Px,Paf,Ph] 146 PaM)
def p86 : Plan := .next 2 [(PK,.exit),(Pbf,.tail 2)]
def s87 : Node := (n0 [Ps,Py,Pg,Pd,Pc,Px,Paf] 143 PbU)
def p87 : Plan := .next 3 [(Ph,.exit),(PK,.tail 3)]
def s88 : Node := (n0 [Ps,Py,Pg,Pd,Pc,Px,PN] 142 Pbp)
def p88 : Plan := .next 1 [(Paf,.exit)]
def s89 : Node := (n0 [Ps,Py,Pg,Pd,PJ,Pc,Px] 141 Pbq)
def p89 : Plan := .next 1 [(PN,.exit)]
def s90 : Node := (n0 [Ps,Py,Pr,Pg,Pd,PJ,Pc] 138 PO)
def p90 : Plan := .next 2 [(Px,.exit),(PN,.tail 2)]
def s91 : Node := (n0 [Ps,Pa,Py,Pr,Pg,Pd,PJ] 133 Pbi)
def p91 : Plan := .next 3 [(Pc,.exit),(Px,.tail 3),(PN,.tail 2)]
def s92 : Node := (n0 [Ps,Pd,Pu,Paf,Pp,Paw,PbE] 164 1186985984)
def p92 : Plan := .tail 4
def s93 : Node := (n0 [Ps,Pr,Pd,Pu,Paf,Pp,Paw] 153 127926014)
def p93 : Plan := .next 6 [(978336103,.tail 3),(PbE,.exit),(1231764607,.tail 3),(PaD,.tail 4),(PY,.tail 6),(PH,.tail 2)]
def s94 : Node := (n0 [Ps,Pr,Pd,Pu,Paf,PK,Pp] 152 PaU)
def p94 : Plan := .next 6 [(Paw,.exit),(Pac,.tail 6)]
def s95 : Node := (n0 [Ps,Pa,Pr,Pd,Pu,Paf,PK] 143 Pca)
def p95 : Plan := .next 6 [(Pp,.exit),(Pbf,.tail 6)]
def s96 : Node := (n0 [Ps,Pa,Py,Pr,Pd,Pu,Paf] 136 PbU)
def p96 : Plan := .next 4 [(PK,.exit),(Pp,.tail 4)]
def s97 : Node := (n0 [Ps,Pa,Py,Pr,Pd,Pu,PN] 135 Pbp)
def p97 : Plan := .next 1 [(Paf,.exit)]
def s98 : Node := (n0 [Ps,Pa,Py,Pr,Pd,Pu,PJ] 134 Pbi)
def p98 : Plan := .next 3 [(Pc,.tail 3),(Px,.tail 2),(PN,.exit)]
def s99 : Node := (n0 [Ps,PaC,Pa,Py,Pr,Pd,Pu] 129 Pbr)
def p99 : Plan := .next 3 [(PJ,.exit),(Pc,.tail 3),(Px,.tail 2)]
def s100 : Node := (n0 [Ps,PaC,Pa,Py,Pr,Pg,Pd] 128 Pat)
def p100 : Plan := .next 2 [(Pj,.exit),(Pu,.exit),(PJ,.exit),(Pc,.tail 2)]
def s101 : Node := (n0 [Py,Pb,Pj,Pu,Px,PN,Ph] 158 PaM)
def p101 : Plan := .next 7 [(Paa,.tail 6),(PK,.tail 7)]
def s102 : Node := (n0 [Py,Pb,Pj,Pu,Pc,Px,PN] 155 Pbp)
def p102 : Plan := .next 5 [(Pe,.tail 3),(Ph,.exit),(Paa,.tail 5),(PK,.tail 3)]
def s103 : Node := (n0 [Py,Pb,Pj,Pu,PJ,Pc,Px] 154 Pbq)
def p103 : Plan := .next 2 [(PN,.exit),(Pe,.tail 2)]
def s104 : Node := (n0 [Py,Pb,Pr,Pj,Pu,PJ,Pc] 151 PO)
def p104 : Plan := .next 1 [(Px,.exit),(PN,.next 7 [(Paf,.tail 7),(Pe,.tail 2)])]
def s105 : Node := (n0 [Pa,Py,Pb,Pr,Pj,Pu,PJ] 146 Pbi)
def p105 : Plan := .next 8 [(Pc,.exit),(Px,.tail 8),(PN,.tail 2)]
def s106 : Node := (n0 [PaC,Pa,Py,Pb,Pr,Pj,Pu] 141 Pbr)
def p106 : Plan := .next 3 [(PJ,.exit),(Pc,.tail 3)]
def s107 : Node := (n0 [PaC,Pa,Py,Pb,Pr,Pg,Pj] 140 PaY)
def p107 : Plan := .next 5 [(Pu,.exit),(PJ,.tail 5),(Pc,.tail 2)]
def s108 : Node := (n0 [Ps,PaC,Pa,Py,Pb,Pr,Pg] PD Pbs)
def p108 : Plan := .next 6 [(Pd,.exit),(Pj,.exit),(Pu,.tail 6),(PJ,.tail 3)]
def s109 : Node := (n0 [Ps,Pn,PaC,Pa,Py,Pb,Pr] 120 Pbv)
def p109 : Plan := .next 7 [(Pg,.exit),(Pd,.tail 7),(Pj,.tail 3)]
def s110 : Node := (n0 [Ps,283,Pn,PaC,Pa,Py,Pb] 109 PW)
def p110 : Plan := .next 6 [(Pr,.exit),(Pg,.tail 6),(Pd,.tail 2)]
def s111 : Node := (n0 [Ps,283,Pn,PaC,Pa,Py] 90 499712)
def p111 : Plan := .next 4 [(Pb,.exit),(Pr,.tail 4)]
def s112 : Node := (n0 [61,Ps,283,Pn,PaC,Pa] 77 PaT)
def p112 : Plan := .next 1 [(Pf,.exit),(Py,.exit),(Pb,.next 5 [(Pr,.next 2 [(Pg,.next 2 [(Pd,.next 6 [(Pj,.tail 6),(Pu,.tail 3)]),(Pj,.tail 2)]),(Pd,.tail 2)]),(Pg,.tail 5)])]
def s113 : Node := (n0 [61,Ps,283,Pn,PaC] 60 75182)
def p113 : Plan := .next 6 [(102967,.next 6 [(Pf,.tail 6),(Pb,.next 7 [(Pr,.tail 7),(Pg,.tail 3)])]),(Pa,.exit),(Pf,.tail 6),(Py,.tail 2)]
def s114 : Node := (n0 [61,Ps,283,Pn,37591] 59 37592)
def p114 : Plan := .next 8 [(PaC,.exit),(102967,.tail 8),(Pa,.tail 5)]
def s115 : Node := (n0 [37,PD,Pby,Pq,Pb,Px,Pah] 126 PbZ)
def p115 : Plan := .tail 5
def s116 : Node := (n0 [37,PD,Pby,Pq,Pb,Px,Ph] 121 PaM)
def p116 : Plan := .next 3 [(Pah,.exit),(2130434143,.tail 3),(PH,.tail 2)]
def s117 : Node := (n0 [37,PD,Pby,Pq,Pb,Pc,Px] 118 Pbq)
def p117 : Plan := .next 2 [(Ph,.exit),(153976831,.tail 2)]
def s118 : Node := (n0 [37,PD,Pby,Pq,Pb,Pr,Pc] 115 PO)
def p118 : Plan := .next 1 [(Px,.exit)]
def s119 : Node := (n0 [37,PD,Pby,Pa,Pq,Pb,Pr] 110 Pbv)
def p119 : Plan := .next 3 [(Pc,.exit),(Px,.tail 3)]
def s120 : Node := (n0 [37,PD,283,Pby,Pa,Pq,Pb] 99 PW)
def p120 : Plan := .next 3 [(Pr,.exit),(Pd,.tail 3)]
def s121 : Node := (n0 [37,PD,283,Pby,Pa,Pq] 80 524222)
def p121 : Plan := .next 1 [(Pb,.exit)]
def s122 : Node := (n0 [37,PD,283,Pby,Pa,Pf] 79 Pbb)
def p122 : Plan := .next 5 [(Pq,.exit),(Pb,.tail 5)]
def s123 : Node := (n0 [37,PD,283,Pn,Pby,Pa] 74 PaT)
def p123 : Plan := .next 4 [(Pf,.exit),(Pb,.tail 4)]
def s124 : Node := (n0 [37,PD,283,Pn,Pby] 57 25742)
def p124 : Plan := .next 5 [(Pbh,.tail 5),(Pa,.exit),(Pf,.tail 4)]
def s125 : Node := (n0 [37,Ps,Pn,PZ,Pbh] 66 71882)
def p125 : Plan := .next 5 [(Pa,.next 6 [(Pb,.tail 6),(Pg,.tail 4)]),(Pf,.tail 5)]
def s126 : Node := (n0 [37,PD,Ps,283,Pn,PZ] 65 31232)
def p126 : Plan := .next 6 [(53593,.next 3 [(Pf,.tail 3),(Pb,.next 6 [(Pr,.tail 6),(Pg,.tail 4)]),(Pr,.tail 2)]),(Pbh,.exit),(Pa,.tail 6),(Pf,.tail 2)]
def s127 : Node := (n0 [37,61,PD,Ps,283,Pn] 56 PaZ)
def p127 : Plan := .next 7 [(Pby,.exit),(PZ,.exit),(37591,.exit),(53593,.tail 7),(Pbh,.tail 5),(72223,.tail 2),(102967,.tail 2)]
def s128 : Node := (n0 [61,Pa,150343,Pb,Pj,Px] 111 Pbq)
def p128 : Plan := .next 5 [(Pe,.tail 4),(PaH,.tail 5),(Paa,.tail 2)]
def s129 : Node := (n0 [61,Pa,150343,Pb,Pr,Pj] 108 PaY)
def p129 : Plan := .next 7 [(Pc,.tail 3),(Px,.exit),(PQ,.tail 7)]
def s130 : Node := (n0 [61,Ps,Pa,150343,Pb,Pr] 95 Pbv)
def p130 : Plan := .next 6 [(1202743,.tail 6),(Pj,.exit),(Pc,.tail 6),(Px,.tail 2)]
def s131 : Node := (n0 [61,Ps,283,Pa,150343,Pb] 84 PW)
def p131 : Plan := .next 5 [(Pr,.exit),(Pd,.next 3 [(1202743,.next 7 [(Pj,.tail 7),(2209663,.tail 3),(Pc,.tail 4)]),(Pj,.tail 3)]),(1202743,.tail 5),(Pj,.tail 2)]
def s132 : Node := (n0 [61,Ps,283,Pa,150343] 65 150344)
def p132 : Plan := .next 5 [(Py,.tail 4),(Pb,.exit),(Pr,.tail 5),(1202743,.tail 3)]
def s133 : Node := (n0 [61,Ps,283,18793,Pa] 62 PaT)
def p133 : Plan := .next 4 [(150343,.exit),(Py,.tail 4),(Pb,.tail 2)]
def s134 : Node := (n0 [61,Ps,283,18793] 45 18794)
def p134 : Plan := .next 5 [(102967,.tail 4),(Pa,.exit),(150343,.tail 5)]
def s135 : Node := (n0 [61,Ps,283,9397] 44 9398)
def p135 : Plan := .next 9 [(18793,.exit),(Pby,.tail 9),(PZ,.tail 2)]
def s136 : Node := (n0 [PD,PL,Pl,4603,Pz] 61 9344)
def p136 : Plan := .tail 6
def s137 : Node := (n0 [73,PD,PL,4603,PM] 57 15608)
def p137 : Plan := .next 2 [(PI,.next 6 [(Pai,.tail 5),(PV,.tail 6),(Pa,.tail 3)]),(Pai,.tail 2),(Pa,.tail 2)]
def s138 : Node := (n0 [PD,1151,Pn,Pz,PM,PV,Pa,Pb] 119 PW)
def p138 : Plan := .next 3 [(584707,.tail 2),(Pg,.next 7 [(Pd,.tail 7),(1178623,.tail 4),(Pu,.tail 2)]),(Pd,.tail 3),(1178623,.tail 2)]
def s139 : Node := (n0 [PD,1151,Pn,Pz,PM,PV,Pa] 100 PaT)
def p139 : Plan := .next 4 [(Pf,.tail 3),(Pab,.next 6 [(Pb,.tail 6),(584707,.tail 2),(Pg,.tail 6)]),(Pb,.exit),(584707,.tail 4),(Pg,.tail 3)]
def s140 : Node := (n0 [PD,1151,Pn,Pz,PM,PV] 83 107774)
def p140 : Plan := .next 5 [(Pa,.exit),(Pf,.next 5 [(Pab,.tail 5),(Pq,.tail 4),(Pb,.tail 3)]),(Pab,.tail 5),(Pb,.tail 2)]
def s141 : Node := (n0 [PD,1151,Pn,Pz,PM,PI] 82 53888)
def p141 : Plan := .next 5 [(PV,.exit),(Pa,.next 4 [(Pf,.next 6 [(Pab,.tail 6),(Pq,.tail 4),(Pb,.tail 2)]),(Pab,.tail 4),(Pb,.tail 2)]),(Pf,.tail 5),(Pab,.tail 2)]
def s142 : Node := (n0 [PD,PL,1151,Pn,Pz,PM] 75 15608)
def p142 : Plan := .next 2 [(PI,.exit),(Pa,.tail 2)]
def s143 : Node := (n0 [PD,PL,1151,Pl,Pn,Pz] 72 9344)
def p143 : Plan := .next 2 [(PM,.exit),(Po,.next 2 [(PI,.next 4 [(PV,.next 3 [(Pa,.next 7 [(Pk,.tail 7),(Pb,.tail 3)]),(Pk,.tail 3),(Pb,.tail 2)]),(Pa,.tail 4),(Pk,.tail 2)]),(Pa,.tail 2)]),(PI,.tail 2)]
def s144 : Node := (n0 [1151,PM,Po,Pal,PI,Pa] 94 PaT)
def p144 : Plan := .next 5 [(Pab,.next 1 [(Pb,.next 6 [(Pd,.tail 6),(1178623,.tail 6),(PaJ,.tail 3)])]),(Pb,.tail 5)]
def s145 : Node := (n0 [1151,PM,Po,Pal,PI] 77 53888)
def p145 : Plan := .next 2 [(PV,.next 4 [(Pab,.next 10 [(Pb,.tail 10),(1178623,.tail 3)]),(Pb,.tail 4)]),(Pa,.exit),(Pab,.tail 2)]
def s146 : Node := (n0 [PL,1151,PM,Po,Pal] 70 18542)
def p146 : Plan := .next 1 [(PI,.exit)]
def s147 : Node := (n0 [73,PD,PL,1151,PM,Po] 69 16382)
def p147 : Plan := .next 4 [(Pal,.exit),(PI,.tail 4)]
def s148 : Node := (n0 [73,PD,PL,1151,Pn,PM] 68 15608)
def p148 : Plan := .next 4 [(Po,.exit),(Pal,.tail 4),(PI,.tail 2)]
def s149 : Node := (n0 [73,PD,PL,1151,Pl,Pn] 65 PaZ)
def p149 : Plan := .next 4 [(Pz,.exit),(PM,.exit),(Po,.tail 4)]
def s150 : Node := (n0 [61,73,PD,PL,4603,Pn] 62 PaZ)
def p150 : Plan := .tail 3
def s151 : Node := (n0 [PL,Pal,63463,Pa,Pr,Pd] 104 Pat)
def p151 : Plan := .next 4 [(PaJ,.tail 4),(PU,.next 2 [(Pc,.next 2 [(Px,.next 6 [(Ph,.tail 6)]),(9492991,.tail 2)]),(Px,.tail 2)]),(Pc,.tail 3)]
def s152 : Node := (n0 [PL,Pal,63463,Pa,Pb,Pr] 103 Pbv)
def p152 : Plan := .next 6 [(PT,.tail 6),(Pd,.exit),(PaJ,.tail 5),(PU,.tail 3)]
def s153 : Node := (n0 [283,PL,Pal,63463,Pa,Pb] 92 PW)
def p153 : Plan := .next 7 [(Pr,.exit),(PT,.tail 7),(Pd,.tail 4)]
def s154 : Node := (n0 [283,PL,Pal,63463,Pa] 73 PaT)
def p154 : Plan := .next 6 [(Pb,.exit),(Pr,.tail 6)]
def s155 : Node := (n0 [283,PL,Pal,63463] 56 63464)
def p155 : Plan := .next 1 [(Pa,.exit)]
def s156 : Node := (n0 [283,PL,7933,Pal] 53 18542)
def p156 : Plan := .next 1 [(PI,.next 3 [(PV,.tail 3),(Pa,.next 4 [(Pb,.next 8 [(PaJ,.tail 8),(Pc,.tail 3)]),(Pr,.tail 4),(1015423,.tail 4)]),(Pb,.tail 3)]),(63463,.exit)]
def s157 : Node := (n0 [73,PD,283,PL,7933] 52 7934)
def p157 : Plan := .next 3 [(Pal,.exit),(PI,.next 6 [(63463,.tail 6),(Pbh,.tail 4),(Pai,.tail 3),(PV,.tail 2)]),(63463,.tail 3)]
def s158 : Node := (n0 [PL,Po,Pai,Pr,Pak,Pc,Pe] 134 PaL)
def p158 : Plan := .tail 7
def s159 : Node := (n0 [PL,Po,Pai,Pb,Pr,Pak,Pc] 129 PO)
def p159 : Plan := .next 5 [(Pbk,.tail 5),(Pe,.exit),(PF,.tail 3),(Ph,.tail 2)]
def s160 : Node := (n0 [PL,Po,Pai,Pa,Pb,Px,Pbk] 130 16248824)
def p160 : Plan := .next 3 [(Pe,.next 7 [(PF,.tail 6),(Pax,.tail 7),(62448613,.tail 4),(Pp,.tail 3)]),(PF,.tail 3),(Pax,.tail 2)]
def s161 : Node := (n0 [PL,Po,Pai,Pa,Pb,Pak,Px] PD Pbq)
def p161 : Plan := .next 4 [(Pbk,.exit),(Pe,.tail 4),(PF,.tail 2)]
def s162 : Node := (n0 [PL,Po,Pai,Pa,Pb,Pr,Pak] 124 2031104)
def p162 : Plan := .next 6 [(PU,.tail 6),(Pc,.exit),(Px,.exit),(Pbk,.tail 2)]
def s163 : Node := (n0 [PaB,Pai,PU,Px,Pe,PF,Ph] 155 PaM)
def p163 : Plan := .next 6 [(519962623,.tail 6),(Pbo,.tail 5),(607576063,.tail 3)]
def s164 : Node := (n0 [PaB,Pai,PU,Pc,Px,Pe,PF] 152 33548288)
def p164 : Plan := .next 1 [(Ph,.exit)]
def s165 : Node := (n0 [PaB,Po,Pai,PU,Pc,Px,Pe] 141 PaL)
def p165 : Plan := .next 1 [(PF,.exit)]
def s166 : Node := (n0 [PaB,Po,Pai,Pb,PU,Pc,Px] 136 Pbq)
def p166 : Plan := .next 2 [(Pe,.exit),(PF,.tail 2)]
def s167 : Node := (n0 [PaB,Po,Pai,Pb,Pr,PU,Pc] 133 PO)
def p167 : Plan := .next 1 [(Px,.exit)]
def s168 : Node := (n0 [PaB,Po,Pai,Pa,Pb,Pr,PU] 128 3448832)
def p168 : Plan := .next 2 [(Pc,.exit),(Px,.tail 2)]
def s169 : Node := (n0 [PL,PaB,Po,Pai,Pa,Pb,Pr] 115 Pbv)
def p169 : Plan := .next 3 [(Pak,.exit),(PU,.exit),(Pc,.tail 3)]
def s170 : Node := (n0 [283,Po,Pai,Pb,PS,Pc,Pbk] 133 16248824)
def p170 : Plan := .tail 6
def s171 : Node := (n0 [283,Po,Pai,Pb,PS,Pak,Pc] 130 PO)
def p171 : Plan := .next 7 [(Pbk,.exit),(Pe,.tail 7),(PF,.tail 2)]
def s172 : Node := (n0 [283,Po,Pai,Pa,Pb,PS,Pak] 125 2031104)
def p172 : Plan := .next 2 [(Pc,.exit),(Pbk,.tail 2)]
def s173 : Node := (n0 [283,PaB,Po,Pai,Pa,Pb,PS] 116 1724414)
def p173 : Plan := .next 1 [(Pak,.exit)]
def s174 : Node := (n0 [283,PaB,Po,Pai,Pa,Pb,PT] 115 862208)
def p174 : Plan := .next 5 [(Pd,.tail 5),(PS,.exit),(Pak,.tail 2)]
def s175 : Node := (n0 [283,PL,PaB,Po,Pai,Pa,Pb] 104 PW)
def p175 : Plan := .next 4 [(Pr,.exit),(PT,.exit),(Pd,.tail 4),(Pak,.tail 2)]
def s176 : Node := (n0 [283,PL,PaB,Po,Pai,Pa] 85 PaT)
def p176 : Plan := .next 3 [(Pb,.exit),(Pr,.next 7 [(PT,.tail 7),(Pak,.tail 2)]),(PT,.tail 3)]
def s177 : Node := (n0 [283,PL,PaB,Po,Pai] 68 74168)
def p177 : Plan := .next 2 [(PaG,.next 6 [(Pb,.tail 6),(Pr,.tail 4)]),(Pa,.exit),(Pb,.tail 2)]
def s178 : Node := (n0 [PD,283,Po,PaG,Pi,PT,Pe,Ph] 141 PaM)
def p178 : Plan := .next 8 [(66572383,.tail 8),(151895047,.tail 2),(219000577,.tail 3),(259979263,.tail 2)]
def s179 : Node := (n0 [PD,283,Po,PaG,Pi,PT,Pc,Pe] 138 PaL)
def p179 : Plan := .next 4 [(PF,.tail 4),(Ph,.exit)]
def s180 : Node := (n0 [PD,283,Po,PaG,Pi,Pb,PT,Pc] 133 PO)
def p180 : Plan := .next 7 [(Pbz,.tail 7),(Pe,.exit),(PF,.tail 3),(Ph,.tail 2)]
def s181 : Node := (n0 [PD,283,Po,PaG,Pa,Pi,Pb,PT] 128 862208)
def p181 : Plan := .next 6 [(Pc,.exit),(4600447,.tail 6),(Pbz,.tail 3),(Pe,.tail 2)]
def s182 : Node := (n0 [PL,Po,Pi,Pd,Pc,4600447,Pbz] 137 16248704)
def p182 : Plan := .next 6 [(PF,.tail 5),(Ph,.tail 6),(Pax,.tail 2)]
def s183 : Node := (n0 [PL,Po,PaG,Pi,Pd,Pc,4600447] 130 4600448)
def p183 : Plan := .next 5 [(Pbz,.exit),(PF,.tail 5),(Ph,.tail 2)]
def s184 : Node := (n0 [PD,283,PL,Po,PaG,Pi,Pd,Pc] 123 PO)
def p184 : Plan := .next 3 [(4600447,.exit),(Pbz,.tail 3)]
def s185 : Node := (n0 [PD,283,Po,PaG,Pa,Pi,Pd,PU] 131 3448832)
def p185 : Plan := .next 6 [(Pc,.tail 4),(4600447,.tail 6),(Pbz,.tail 3)]
def s186 : Node := (n0 [PD,283,PL,Po,PaG,Pa,Pi,Pd] 118 Pat)
def p186 : Plan := .next 2 [(PU,.exit),(Pc,.exit),(4600447,.tail 2)]
def s187 : Node := (n0 [PD,283,PL,Po,PaG,Pa,Pi,Pb] 117 PW)
def p187 : Plan := .next 3 [(PT,.exit),(Pd,.exit),(PU,.tail 3),(Pc,.tail 2)]
def s188 : Node := (n0 [PD,Po,PaG,Pa,Pi,Pr,PT] 120 862208)
def p188 : Plan := .next 3 [(Pc,.next 2 [(Px,.next 6 [(Pbz,.tail 4),(PF,.tail 6),(Ph,.tail 2)]),(Pbz,.tail 2)]),(Px,.tail 3)]
def s189 : Node := (n0 [PD,PL,Po,PaG,Pa,Pi,Pr] 109 Pbv)
def p189 : Plan := .next 3 [(PT,.exit),(PU,.tail 3)]
def s190 : Node := (n0 [PD,283,PL,Po,PaG,Pa,Pi] 98 PbI)
def p190 : Plan := .next 4 [(Pb,.exit),(Pr,.exit),(PT,.tail 4)]
def s191 : Node := (n0 [73,PD,283,PL,Po,PaG,Pa] 87 PaT)
def p191 : Plan := .next 6 [(Pi,.exit),(Pbl,.tail 6),(Pb,.tail 4)]
def s192 : Node := (n0 [73,PD,283,PL,Po,PaG] 70 126944)
def p192 : Plan := .next 5 [(Pa,.exit),(Pi,.tail 5),(Pbl,.tail 2)]
def s193 : Node := (n0 [PaB,PT,Pd,Pcb,Pp,PbJ] 139 153064064)
def p193 : Plan := .tail 5
def s194 : Node := (n0 [73,PaB,Po,PT,Pd,Pcb,Pp] 132 PaU)
def p194 : Plan := .next 4 [(PbR,.tail 4),(PbJ,.exit),(519962623,.tail 3),(Pac,.tail 2)]
def s195 : Node := (n0 [73,PaB,Po,Pa,PT,Pd,Pcb] 123 36803072)
def p195 : Plan := .next 1 [(Pp,.exit)]
def s196 : Node := (n0 [73,PaB,Po,Pbh,Pa,PT,Pd] 114 Pat)
def p196 : Plan := .next 6 [(PF,.tail 6),(Pcb,.exit),(37067647,.tail 3),(PG,.tail 4),(Pp,.tail 2)]
def s197 : Node := (n0 [73,PaB,Po,Pbh,Pb,PS,Pc] 119 PO)
def p197 : Plan := .next 5 [(Pe,.next 6 [(PF,.tail 6),(Ph,.tail 4),(Pcb,.tail 3)]),(PF,.tail 5),(Ph,.tail 3),(Pcb,.tail 2)]
def s198 : Node := (n0 [73,PaB,Po,Pbh,Pa,Pb,PS] 114 1724414)
def p198 : Plan := .next 1 [(Pc,.exit)]
def s199 : Node := (n0 [73,PaB,Po,Pbh,Pa,Pb,PT] 113 862208)
def p199 : Plan := .next 1 [(Pd,.exit),(PS,.exit),(Pak,.next 1 [(Pc,.next 5 [(Pbk,.next 5 [(Pe,.tail 5),(PF,.tail 4),(Ph,.tail 3)]),(Pe,.tail 5),(PF,.tail 3)])])]
def s200 : Node := (n0 [73,PL,Po,Pbh,Pa,Pd,Pak] 112 2031104)
def p200 : Plan := .next 6 [(PU,.next 1 [(Pc,.next 5 [(Pbk,.tail 5),(PF,.tail 4),(Ph,.tail 3)])]),(PbF,.tail 6)]
def s201 : Node := (n0 [73,PL,PaB,Po,Pbh,Pa,Pd] 103 Pat)
def p201 : Plan := .next 2 [(Pak,.exit),(PU,.tail 2),(PbF,.tail 2)]
def s202 : Node := (n0 [73,PL,PaB,Po,Pbh,Pa,Pb] 102 PW)
def p202 : Plan := .next 3 [(PT,.exit),(Pd,.exit),(Pak,.tail 3)]
def s203 : Node := (n0 [73,PL,PaB,Po,Pbh,Pa] 83 PaT)
def p203 : Plan := .next 3 [(Pbl,.tail 2),(Pb,.exit),(PT,.tail 3)]
def s204 : Node := (n0 [73,PL,Po,Pbh,PaG] 71 126944)
def p204 : Plan := .next 2 [(Pb,.next 2 [(PT,.next 1 [(PS,.next 6 [(Pbz,.tail 6),(Pe,.tail 4),(PF,.tail 3)])]),(Pd,.tail 2)]),(PT,.tail 2)]
def s205 : Node := (n0 [73,PL,PaB,Po,Pbh] 66 71882)
def p205 : Plan := .next 5 [(PaG,.exit),(Pa,.exit),(Pi,.tail 5),(Pbl,.tail 2)]
def s206 : Node := (n0 [73,PD,283,PL,PaB,Po] 65 16382)
def p206 : Plan := .next 6 [(PI,.tail 5),(Pbh,.exit),(Pai,.exit),(PaG,.exit),(Pa,.tail 6),(Pi,.tail 2)]
def s207 : Node := (n0 [Pal,PI,Pa,Pr,Pd,Pak,Pu] 137 Pbr)
def p207 : Plan := .next 1 [(Pp,.next 2 [(151887871,.next 6 [(303775741,.tail 6),(Pac,.tail 3)]),(Pac,.tail 2)])]
def s208 : Node := (n0 [Pal,PI,Pa,Pr,Pg,Pd,Pak] 136 2031104)
def p208 : Plan := .next 6 [(Pu,.exit),(PaJ,.tail 5),(Pc,.tail 6),(Px,.tail 3)]
def s209 : Node := (n0 [PaB,Pal,PI,Pa,Pr,Pg,Pd] PD Pat)
def p209 : Plan := .next 5 [(Pak,.exit),(Pu,.tail 5),(PaJ,.tail 4),(Pc,.tail 3)]
def s210 : Node := (n0 [Pal,PI,Pa,Pb,Pr,Pak,Pu] 136 Pbr)
def p210 : Plan := .next 5 [(PaJ,.next 6 [(Pc,.tail 4),(Px,.tail 6),(4746493,.tail 3)]),(Pc,.tail 5),(Px,.tail 2)]
def s211 : Node := (n0 [Pal,PI,Pa,Pb,Pr,Pg,Pak] 135 2031104)
def p211 : Plan := .next 6 [(Pu,.exit),(PaJ,.tail 6),(Pc,.tail 2)]
def s212 : Node := (n0 [PaB,Pal,PI,Pa,Pb,Pr,Pg] 126 Pbs)
def p212 : Plan := .next 6 [(Pd,.exit),(Pak,.exit),(Pu,.tail 6),(PaJ,.tail 4)]
def s213 : Node := (n0 [PaB,Pn,Pal,PI,Pa,Pb,Pr] 119 Pbv)
def p213 : Plan := .next 7 [(Pg,.exit),(Pd,.tail 7),(Pak,.tail 4)]
def s214 : Node := (n0 [283,PaB,Pn,Pal,PI,Pa,Pb] 108 PW)
def p214 : Plan := .next 7 [(Pr,.exit),(Pg,.tail 7),(Pd,.tail 2)]
def s215 : Node := (n0 [283,Pal,PI,Pa,Pf,Pb,Pak] 122 2031104)
def p215 : Plan := .next 4 [(Pc,.next 7 [(Pbk,.tail 7),(Pe,.tail 6),(Ph,.tail 2)]),(9492991,.tail 4),(Pbk,.tail 2)]
def s216 : Node := (n0 [283,PaB,Pal,PI,Pa,Pf,Pb] 113 PW)
def p216 : Plan := .next 6 [(Pak,.exit),(PaJ,.tail 6),(Pc,.tail 2)]
def s217 : Node := (n0 [PaB,Pal,PI,Pa,Pf,Pr] 105 Pbv)
def p217 : Plan := .next 4 [(Pak,.next 6 [(PaJ,.tail 5),(Pc,.tail 6),(Px,.tail 3)]),(PaJ,.tail 4),(Pc,.tail 3)]
def s218 : Node := (n0 [283,PaB,Pal,PI,Pa,Pf] 94 Pbb)
def p218 : Plan := .next 2 [(Pq,.next 9 [(Pak,.tail 9),(PaJ,.tail 4)]),(Pb,.exit),(Pr,.exit),(Pak,.tail 2)]
def s219 : Node := (n0 [283,PaB,Pn,Pal,PI,Pa] 89 PaT)
def p219 : Plan := .next 4 [(Pf,.exit),(Pb,.exit),(Pr,.tail 4)]
def s220 : Node := (n0 [PaB,Pn,Pal,PV,Pb,Pr] 103 Pbv)
def p220 : Plan := .next 6 [(Pg,.tail 5),(Pd,.tail 2),(Pak,.tail 6),(PaJ,.tail 3)]
def s221 : Node := (n0 [283,PaB,Pn,Pal,PV,Pb] 92 PW)
def p221 : Plan := .next 4 [(Pr,.exit),(Pg,.next 6 [(Pd,.tail 6),(Pak,.tail 5),(Pu,.tail 2)]),(Pd,.tail 4)]
def s222 : Node := (n0 [283,PaB,Pn,Pal,PV] 73 107774)
def p222 : Plan := .next 7 [(Pf,.tail 4),(Pb,.exit),(Pr,.tail 7)]
def s223 : Node := (n0 [283,Pn,Pal,PI,PaG,Pb] 96 PW)
def p223 : Plan := .next 4 [(Pr,.next 4 [(Pg,.next 6 [(Pd,.tail 4),(Pu,.tail 6),(PaJ,.tail 3)]),(Pd,.tail 4)]),(Pg,.tail 4)]
def s224 : Node := (n0 [283,Pn,Pal,PI,PaG] 77 126944)
def p224 : Plan := .next 7 [(Pf,.tail 7),(Pb,.exit),(Pr,.tail 2)]
def s225 : Node := (n0 [283,PaB,Pn,Pal,PI] 72 53888)
def p225 : Plan := .next 5 [(PV,.exit),(PaG,.exit),(Pa,.exit),(Pf,.tail 5)]
def s226 : Node := (n0 [283,PL,PaB,Pn,Pal] 65 18542)
def p226 : Plan := .next 8 [(PI,.exit),(PaG,.tail 8),(Pa,.tail 3)]
def s227 : Node := (n0 [73,PD,283,PL,PaB,Pn] 64 PaZ)
def p227 : Plan := .next 3 [(Po,.exit),(Pal,.exit),(PI,.next 7 [(Pbh,.tail 7),(Pai,.tail 5),(PV,.tail 4),(PaG,.tail 3)]),(Pbh,.tail 3),(Pai,.tail 2),(PaG,.tail 2)]
def s228 : Node := (n0 [PD,283,PL,PaB,Pz] 58 9344)
def p228 : Plan := .tail 6
def s229 : Node := (n0 [73,283,PL,7873] 45 7874)
def p229 : Plan := .next 1 [(Pn,.next 2 [(Pz,.next 7 [(Po,.tail 7),(PI,.tail 4)]),(Po,.tail 2)])]
def s230 : Node := (n0 [31,73,PD,283,PL,Pn] 57 PaZ)
def p230 : Plan := .tail 6
def s231 : Node := (n0 [61,73,PD,191,317,Pn] 57 PaZ)
def p231 : Plan := .next 5 [(Pz,.tail 5),(15493,.tail 3),(Po,.tail 4),(Pal,.tail 2)]
def s232 : Node := (n0 [73,Pl,PB,Pap,Pd,Pp,Pba] 135 198712832)
def p232 : Plan := .next 5 [(PbK,.next 3 [(PX,.next 7 [(397425661,.tail 7),(PbB,.tail 3),(Pac,.tail 2)]),(397425661,.tail 3),(Pac,.tail 2)]),(PX,.tail 5),(397425661,.tail 3)]
def s233 : Node := (n0 [73,Pl,PB,PA,Pap,Pd,Pp] 126 PaU)
def p233 : Plan := .next 6 [(Pba,.exit),(PbK,.tail 6),(226656823,.tail 3),(PX,.tail 4)]
def s234 : Node := (n0 [Pl,PB,Pa,Pap,Pd,PG,Pba] 145 198712832)
def p234 : Plan := .next 5 [(PbK,.tail 5),(PX,.tail 5)]
def s235 : Node := (n0 [Pl,PB,Pa,PA,Pap,Pd,PG] 136 38273024)
def p235 : Plan := .next 6 [(Pba,.exit),(PbK,.tail 6),(PX,.tail 3)]
def s236 : Node := (n0 [73,Pl,PB,Pa,PA,Pap,Pd] 117 Pat)
def p236 : Plan := .next 3 [(PG,.exit),(Pp,.exit),(Pba,.tail 3),(PbK,.tail 2)]
def s237 : Node := (n0 [73,Pl,PB,Pa,Pb,Pan,PbV] 122 3471848)
def p237 : Plan := .next 6 [(PC,.tail 5),(Pc,.tail 6),(Pbt,.tail 3)]
def s238 : Node := (n0 [73,Pl,PB,Pa,Pap,Pb,Pan] 119 3104888)
def p238 : Plan := .next 5 [(PbV,.exit),(PC,.tail 5),(Pc,.tail 4)]
def s239 : Node := (n0 [73,Pl,PB,Pa,PA,Pap,Pb] 116 PW)
def p239 : Plan := .next 6 [(Pd,.exit),(Pan,.exit),(PbV,.tail 6),(PC,.tail 2)]
def s240 : Node := (n0 [73,Pl,PB,Pa,PA,Pap] 97 433982)
def p240 : Plan := .next 4 [(Pb,.exit),(Pae,.tail 4)]
def s241 : Node := (n0 [73,Pl,PB,Pa,Pau,PA] 96 Pbw)
def p241 : Plan := .next 7 [(Pap,.exit),(Pb,.tail 7)]
def s242 : Node := (n0 [Pd,Pbu,Ph,Pcc,PbS,PX] 158 Pcq)
def p242 : Plan := .next 5 [(PbB,.tail 3),(796926007,.tail 5),(913764343,.tail 5),(Pah,.tail 3),(PY,.tail 2)]
def s243 : Node := (n0 [Pl,Pd,Pbu,Ph,Pcc,PbS] 141 114220544)
def p243 : Plan := .next 5 [(PX,.exit),(796926007,.tail 5),(913764343,.tail 2)]
def s244 : Node := (n0 [Pl,Pao,Pd,Pbu,Ph,Pcc] 132 99615752)
def p244 : Plan := .next 3 [(PbS,.exit),(PX,.tail 3)]
def s245 : Node := (n0 [PD,Pl,PB,Pao,Pd,Pbu,Ph] 129 PaM)
def p245 : Plan := .next 3 [(Pcc,.exit),(PbS,.tail 3)]
def s246 : Node := (n0 [PD,Pl,PB,Pao,Pd,Pc,Pbu] 126 6943712)
def p246 : Plan := .next 2 [(Ph,.exit),(Pcc,.tail 2)]
def s247 : Node := (n0 [PD,Pl,PB,Pau,Pao,Pd,Pc] 121 PO)
def p247 : Plan := .next 3 [(Pbu,.exit),(7928863,.tail 3)]
def s248 : Node := (n0 [PD,Pl,PB,Pa,Pau,Pao,Pd] 116 Pat)
def p248 : Plan := .next 8 [(PC,.tail 8),(Pc,.exit),(Pbu,.tail 4)]
def s249 : Node := (n0 [PD,Pl,PB,Pa,Pau,Pao,Pb] 115 PW)
def p249 : Plan := .next 3 [(Pd,.exit),(PC,.tail 3),(Pc,.tail 3)]
def s250 : Node := (n0 [PD,Pl,PB,Pa,Pau,Pao] 96 223088)
def p250 : Plan := .next 4 [(Pap,.tail 4),(Pb,.exit)]
def s251 : Node := (n0 [73,PD,191,PB,Pa,Pk,Pap] 100 433982)
def p251 : Plan := .next 2 [(892351,.next 3 [(PbV,.next 5 [(33292033,.tail 4),(Pp,.tail 5),(Pcc,.tail 4),(111099103,.tail 2)]),(Pc,.tail 3)]),(PbV,.tail 2)]
def s252 : Node := (n0 [73,PD,191,PB,Pa,Pau,Pk] 99 Pbj)
def p252 : Plan := .next 6 [(PA,.tail 6),(Pap,.exit),(Pb,.tail 6)]
def s253 : Node := (n0 [73,PD,191,Pl,PB,Pa,Pau] 92 216992)
def p253 : Plan := .next 7 [(Pao,.exit),(Pk,.exit),(PA,.exit),(Pap,.tail 7),(Pb,.tail 3)]
def s254 : Node := (n0 [Pl,6781,PB,Pa,Pi,PA,Pd] 122 Pat)
def p254 : Plan := .next 3 [(PC,.tail 3),(Pc,.next 4 [(55549951,.next 5 [(Pba,.tail 4),(PX,.tail 5)]),(Pba,.tail 4)])]
def s255 : Node := (n0 [Pl,6781,PB,Pa,Pi,PA,Pb] 121 PW)
def p255 : Plan := .next 6 [(Pd,.exit),(Pan,.tail 6),(PC,.tail 2)]
def s256 : Node := (n0 [Pl,6781,PB,Pa,Pi,PA] 102 Pbw)
def p256 : Plan := .next 2 [(Pb,.exit),(Pae,.tail 2)]
def s257 : Node := (n0 [PD,191,Pl,6781,PB,Pa,Pi] 98 PbI)
def p257 : Plan := .next 4 [(Pau,.tail 4),(Pk,.tail 3),(PA,.exit),(Pb,.tail 3)]
def s258 : Node := (n0 [73,PD,191,Pl,6781,PB,Pa] 87 PaT)
def p258 : Plan := .next 8 [(Pi,.exit),(Pau,.exit),(Pao,.tail 8),(Pk,.tail 5),(PA,.tail 3),(Pb,.tail 2)]
def s259 : Node := (n0 [Pl,PB,Pi,Pau,PA] 90 Pbw)
def p259 : Plan := .next 3 [(Pap,.next 7 [(Pb,.tail 7)]),(Pb,.tail 3)]
def s260 : Node := (n0 [PD,191,Pl,PB,Pi,Pau] 86 216992)
def p260 : Plan := .next 9 [(Pk,.tail 9),(PA,.exit),(Pap,.tail 3)]
def s261 : Node := (n0 [PD,191,Pl,6781,PB,Pi] 81 PbI)
def p261 : Plan := .next 5 [(Pau,.exit),(Pk,.tail 5),(PA,.tail 3)]
def s262 : Node := (n0 [73,PD,191,Pl,6781,PB] 70 98048)
def p262 : Plan := .next 3 [(Pa,.exit),(Pi,.exit),(Pau,.next 6 [(Pao,.tail 5),(Pk,.tail 6),(PA,.tail 4),(Pap,.tail 3)]),(Pao,.tail 3),(Pk,.tail 3)]
def s263 : Node := (n0 [191,Pai,Pap,Pb,Pc,PE,PX] 145 Pcq)
def p263 : Plan := .tail 5
def s264 : Node := (n0 [191,Pl,Pai,Pap,Pb,Pc,PE] 128 Pbc)
def p264 : Plan := .next 5 [(PbK,.tail 5),(PX,.exit),(381584383,.tail 3)]
def s265 : Node := (n0 [191,Pw,Pl,Pai,Pap,Pb,Ph] 115 PaM)
def p265 : Plan := .next 5 [(56663587,.tail 3),(PbK,.tail 5),(PX,.tail 3)]
def s266 : Node := (n0 [191,Pw,Pl,Pai,Pap,Pb,Pc] 112 PO)
def p266 : Plan := .next 4 [(PE,.exit),(Ph,.exit),(56663587,.tail 4)]
def s267 : Node := (n0 [191,Pw,Pl,Pai,Pa,Pap,Pb] 107 PW)
def p267 : Plan := .next 6 [(PC,.tail 6),(Pc,.exit),(Pe,.tail 4)]
def s268 : Node := (n0 [191,Pw,Pl,Pai,Pa,Pap] 88 433982)
def p268 : Plan := .next 4 [(Pb,.exit),(Pm,.tail 4),(PbV,.tail 2)]
def s269 : Node := (n0 [191,Pw,Pai,Pau,Pk,Pc] 99 PO)
def p269 : Plan := .next 2 [(Pbu,.next 7 [(13887421,.tail 6),(PE,.tail 7),(Ph,.tail 2)]),(PE,.tail 2)]
def s270 : Node := (n0 [191,Pw,Pai,Pa,Pau,Pk] 94 Pbj)
def p270 : Plan := .next 2 [(Pc,.exit),(Pbu,.tail 2)]
def s271 : Node := (n0 [191,Pw,Pl,Pai,Pa,Pau] 87 216992)
def p271 : Plan := .next 7 [(Pk,.exit),(Pap,.exit),(Pb,.tail 7)]
def s272 : Node := (n0 [191,Pw,Pl,6781,Pai,Pa] 82 PaT)
def p272 : Plan := .next 4 [(Pau,.exit),(Pk,.tail 4)]
def s273 : Node := (n0 [191,Pw,Pl,6781,Pai] 65 74168)
def p273 : Plan := .next 6 [(PB,.next 2 [(Pau,.next 1 [(Pb,.next 4 [(56663587,.tail 4),(74907907,.tail 4),(PX,.tail 4)])]),(Pk,.tail 2),(Pb,.tail 2)]),(Pa,.exit),(Pau,.tail 6),(Pk,.tail 2)]
def s274 : Node := (n0 [Pw,Pa,Pi,Pk,Pap,Pb,Pan] 129 3104888)
def p274 : Plan := .next 5 [(Pbt,.tail 5),(Pe,.tail 5),(PE,.tail 2)]
def s275 : Node := (n0 [Pw,Pa,Pi,Pk,PA,Pap,Pb] 126 PW)
def p275 : Plan := .next 6 [(Pan,.exit),(PbV,.tail 6),(Pc,.tail 4)]
def s276 : Node := (n0 [Pw,Pa,Pi,Pk,PA,Pap] 107 433982)
def p276 : Plan := .next 4 [(Pb,.exit),(Pae,.tail 3),(Pm,.tail 4),(Pan,.tail 2)]
def s277 : Node := (n0 [Pw,Pa,Pi,Pau,Pk,Pb,Pae] 126 776222)
def p277 : Plan := .next 4 [(Pd,.next 2 [(Pc,.next 1 [(Pbu,.next 7 [(13887421,.tail 7),(PE,.tail 3)])]),(Pbu,.tail 2)]),(Pm,.tail 4)]
def s278 : Node := (n0 [Pw,Pa,Pi,Pau,Pk,PA,Pb] 125 PW)
def p278 : Plan := .next 7 [(Pae,.exit),(Pd,.tail 7),(Pm,.tail 3)]
def s279 : Node := (n0 [Pw,Pa,Pi,Pau,Pk,PA] 106 Pbw)
def p279 : Plan := .next 2 [(Pap,.exit),(Pb,.exit),(Pae,.tail 2)]
def s280 : Node := (n0 [PD,191,Pw,Pa,Pi,Pau,Pk] 102 Pbj)
def p280 : Plan := .next 6 [(PA,.exit),(Pap,.tail 6),(Pb,.tail 2)]
def s281 : Node := (n0 [PD,191,Pw,Pl,Pa,Pi,Pau] 95 216992)
def p281 : Plan := .next 3 [(Pk,.exit),(PA,.next 3 [(Pap,.next 1 [(Pb,.next 6 [(Pae,.tail 6),(Pd,.tail 5)])]),(Pb,.tail 3)]),(Pap,.tail 3)]
def s282 : Node := (n0 [PD,191,Pw,Pl,6781,Pa,Pi] 90 PbI)
def p282 : Plan := .next 5 [(Pau,.exit),(Pk,.tail 5),(PA,.tail 2)]
def s283 : Node := (n0 [73,PD,191,Pw,Pl,6781,Pa] 79 PaT)
def p283 : Plan := .next 3 [(Pi,.exit),(Pau,.next 6 [(Pao,.tail 5),(Pk,.tail 6),(PA,.tail 3),(Pap,.tail 2)]),(Pao,.tail 3),(Pk,.tail 3)]
def s284 : Node := (n0 [73,PD,191,Pw,Pl,6781] 62 6782)
def p284 : Plan := .next 7 [(Pai,.exit),(PB,.exit),(Pa,.exit),(Pi,.tail 7),(Pau,.tail 4),(Pao,.tail 2),(Pk,.tail 2)]
def s285 : Node := (n0 [Pv,Pg,Pe,Ph,PaV,Pcr,3664641901] 180 3664641902)
def p285 : Plan := .tail 4
def s286 : Node := (n0 [Pv,Pg,Pe,PE,PaV,Pcr,4898908381] 180 4898908382)
def p286 : Plan := .tail 4
def s287 : Node := (n0 [73,Pv,Pg,Pe,PE,Ph,PaV,Pcr] 179 397425152)
def p287 : Plan := .next 3 [(3179401207,.tail 2),(3664641901,.exit),(4055595007,.tail 3),(4898908381,.exit),(8588877823,.tail 3),(12717604831,.tail 3)]
def s288 : Node := (n0 [73,Pv,Pae,Pg,Pe,PE,Ph,PaV] 170 127860224)
def p288 : Plan := .next 3 [(Pcr,.exit),(Pah,.tail 3),(PH,.tail 2)]
def s289 : Node := (n0 [73,Pv,Pk,Pae,Pg,Pe,PE,Ph] 161 PaM)
def p289 : Plan := .next 4 [(99356287,.tail 4),(PaV,.exit),(Pcr,.tail 2)]
def s290 : Node := (n0 [73,Pv,Pk,Pae,Pg,Pc,Pe,PE] 158 Pbc)
def p290 : Plan := .next 6 [(Ph,.exit),(PG,.tail 4),(PaQ,.tail 6),(PbG,.tail 3),(99356287,.tail 2)]
def s291 : Node := (n0 [73,Pw,Pv,Pk,Pae,Pg,Pc,Pe] 142 PaL)
def p291 : Plan := .next 5 [(PE,.exit),(Ph,.tail 5),(PG,.tail 3),(PbG,.tail 2)]
def s292 : Node := (n0 [73,Pv,Pk,Pb,Pae,Pg,Pc,PE] 153 Pbc)
def p292 : Plan := .next 6 [(Ph,.tail 6),(PG,.tail 4),(PaQ,.tail 3)]
def s293 : Node := (n0 [73,Pw,Pv,Pk,Pb,Pae,Pg,Pc] 137 PO)
def p293 : Plan := .next 3 [(PaN,.tail 2),(Pe,.exit),(PE,.exit),(Ph,.tail 3)]
def s294 : Node := (n0 [73,Pw,Pv,Pa,Pk,Pb,Pae,Pg] 132 Pbs)
def p294 : Plan := .next 2 [(Pc,.exit),(PaN,.tail 2),(Pe,.tail 2)]
def s295 : Node := (n0 [73,Pn,Pv,Pk,Pae,Pd,Pc,PE] 147 Pbc)
def p295 : Plan := .next 4 [(Ph,.next 6 [(PG,.tail 6),(PaQ,.tail 4),(PbG,.tail 3)]),(PG,.tail 4),(PaQ,.tail 3)]
def s296 : Node := (n0 [73,Pw,Pn,Pv,Pk,Pae,Pd,Pc] 131 PO)
def p296 : Plan := .next 3 [(PE,.exit),(Ph,.tail 3)]
def s297 : Node := (n0 [73,Pw,Pn,Pv,Pa,Pk,Pae,Pd] 126 Pat)
def p297 : Plan := .next 1 [(Pc,.exit)]
def s298 : Node := (n0 [73,Pw,Pn,Pv,Pa,Pk,Pb,Pae] 125 776222)
def p298 : Plan := .next 3 [(Pg,.exit),(Pd,.exit),(Pm,.tail 3),(Pc,.tail 2)]
def s299 : Node := (n0 [Pv,Pa,Pk,PA,Pg,Pd,Pm,PG] 163 38273024)
def p299 : Plan := .next 4 [(Pay,.next 3 [(Pp,.next 6 [(PaV,.tail 5),(Pba,.tail 6)]),(PaV,.tail 3)]),(Pp,.tail 4)]
def s300 : Node := (n0 [73,Pv,Pa,Pk,PA,Pg,Pd,Pm] 144 PaO)
def p300 : Plan := .next 7 [(PG,.exit),(Pay,.tail 7),(PbG,.tail 3),(Pp,.tail 2)]
def s301 : Node := (n0 [73,Pw,Pv,Pa,Pk,Pg,Pd,Pan] 135 3104888)
def p301 : Plan := .next 6 [(Pc,.tail 6),(Pbt,.tail 4)]
def s302 : Node := (n0 [73,Pw,Pv,Pa,Pk,PA,Pg,Pd] 132 Pat)
def p302 : Plan := .next 4 [(Pm,.exit),(Pu,.tail 4),(Pan,.exit),(Pc,.tail 2)]
def s303 : Node := (n0 [73,Pv,Pa,Pk,Pb,Pm,Pu,Pbt] 148 6209774)
def p303 : Plan := .next 5 [(Pe,.tail 5),(PG,.tail 4),(Pay,.tail 5),(PbG,.tail 3),(Pp,.tail 2)]
def s304 : Node := (n0 [73,Pv,Pa,Pk,Pb,Pm,Pu,Pan] 147 3104888)
def p304 : Plan := .next 3 [(Pbt,.exit),(Pe,.tail 3)]
def s305 : Node := (n0 [73,Pv,Pa,Pk,PA,Pb,Pm,Pu] 144 Pbr)
def p305 : Plan := .next 4 [(Pan,.exit),(Pc,.tail 4)]
def s306 : Node := (n0 [73,Pv,Pa,Pk,PA,Pb,Pg,Pm] 143 PaO)
def p306 : Plan := .next 6 [(Pu,.exit),(Pan,.tail 6)]
def s307 : Node := (n0 [73,Pw,Pv,Pa,Pk,PA,Pb,Pg] 131 Pbs)
def p307 : Plan := .next 6 [(Pd,.exit),(Pm,.exit),(Pu,.tail 6),(Pan,.tail 4)]
def s308 : Node := (n0 [73,Pw,Pn,Pv,Pa,Pk,PA,Pb] 124 PW)
def p308 : Plan := .next 5 [(Pae,.exit),(Pg,.exit),(Pd,.tail 5),(Pm,.tail 3)]
def s309 : Node := (n0 [73,Pw,Pn,Pv,Pa,Pk,PA] 105 Pbw)
def p309 : Plan := .next 5 [(Pb,.exit),(Pae,.tail 5),(Pg,.tail 4)]
def s310 : Node := (n0 [PD,191,Pv,Pk,Pf,Pd,Pcd,Pah] 150 PbZ)
def p310 : Plan := .next 5 [(PbM,.tail 5),(PY,.tail 3),(PH,.tail 3)]
def s311 : Node := (n0 [PD,191,Pv,Pk,Pf,Pd,Ph,Pcd] 145 57260024)
def p311 : Plan := .next 4 [(Pah,.exit),(PbM,.tail 4),(PY,.tail 3),(PH,.tail 2)]
def s312 : Node := (n0 [PD,191,Pv,Pk,Pf,Pd,PaN,Ph] 142 PaM)
def p312 : Plan := .next 7 [(Pcd,.exit),(99356671,.tail 7)]
def s313 : Node := (n0 [PD,191,Pv,Pk,Pf,Pd,Pc,PaN] 139 7157504)
def p313 : Plan := .next 3 [(Ph,.exit),(Pcd,.tail 3),(99356671,.tail 2)]
def s314 : Node := (n0 [73,PD,191,Pv,Pk,Pf,Pd,Pc,PE] 147 Pbc)
def p314 : Plan := .next 4 [(Ph,.tail 4),(PG,.tail 3),(PaQ,.tail 2)]
def s315 : Node := (n0 [73,PD,191,Pw,Pv,Pk,Pf,Pd,Pc] 131 PO)
def p315 : Plan := .next 2 [(PaN,.exit),(14203171,.tail 2),(PE,.exit),(Ph,.tail 2)]
def s316 : Node := (n0 [73,PD,191,Pw,Pv,Pa,Pk,Pf,Pd] 126 Pat)
def p316 : Plan := .next 2 [(Pc,.exit),(PaN,.tail 2),(PE,.tail 2)]
def s317 : Node := (n0 [73,PD,191,Pw,Pv,Pa,Pk,Pf,Pb] 125 PW)
def p317 : Plan := .next 6 [(892351,.tail 6),(Pd,.exit),(Pm,.tail 3),(Pc,.tail 2)]
def s318 : Node := (n0 [73,Pv,Pa,Pk,Pf,PA,Pm] 122 PaO)
def p318 : Plan := .next 7 [(PG,.next 6 [(Pay,.tail 6),(Pp,.tail 4)]),(Pay,.tail 7),(PbG,.tail 3),(Pp,.tail 2)]
def s319 : Node := (n0 [73,Pw,Pv,Pa,Pk,Pf,PA] 110 Pbw)
def p319 : Plan := .next 2 [(Pm,.exit),(Pan,.next 6 [(Pc,.tail 6),(Pbt,.tail 4)]),(Pc,.tail 2)]
def s320 : Node := (n0 [73,PD,191,Pw,Pv,Pa,Pk,Pf] 106 Pbb)
def p320 : Plan := .next 6 [(PA,.exit),(Pq,.tail 6),(Pb,.exit),(892351,.tail 2)]
def s321 : Node := (n0 [73,PD,191,Pw,Pn,Pv,Pa,Pk] 101 Pbj)
def p321 : Plan := .next 2 [(Pf,.exit),(PA,.exit),(Pb,.next 6 [(892351,.tail 6),(Pg,.tail 4),(Pd,.tail 2)]),(892351,.tail 2)]
def s322 : Node := (n0 [73,Pv,Pq,Pb,Pan,PC,Pc,PE] 158 Pbc)
def p322 : Plan := .next 5 [(Ph,.tail 5),(PG,.tail 2),(PaQ,.tail 2)]
def s323 : Node := (n0 [73,Pw,Pv,Pq,Pb,Pan,PC,Pc] 142 PO)
def p323 : Plan := .next 5 [(Pe,.tail 5),(PE,.exit),(Ph,.tail 2)]
def s324 : Node := (n0 [73,Pw,Pv,Pa,Pq,Pb,Pan,PC] 137 3995648)
def p324 : Plan := .next 3 [(Pc,.exit),(Pbt,.next 6 [(PaN,.tail 2),(Pe,.tail 6),(PE,.tail 4)]),(PaN,.tail 3),(Pe,.tail 3)]
def s325 : Node := (n0 [73,Pw,Pl,Pv,Pq,Pc,Pbt,Pe] 137 PaL)
def p325 : Plan := .next 3 [(PE,.next 5 [(Ph,.tail 5),(PG,.tail 3),(PaQ,.tail 2)]),(Ph,.tail 3),(PG,.tail 2)]
def s326 : Node := (n0 [73,Pw,Pl,Pv,Pq,Pb,Pc,Pbt] 132 6209774)
def p326 : Plan := .next 5 [(PaN,.tail 5),(Pe,.exit),(PE,.tail 5),(Ph,.tail 2)]
def s327 : Node := (n0 [73,Pw,Pl,Pv,Pq,Pb,Pan,Pc] 131 PO)
def p327 : Plan := .next 4 [(Pbt,.exit),(PaN,.tail 4),(Pe,.tail 4),(PE,.tail 2)]
def s328 : Node := (n0 [73,Pw,Pl,Pv,Pa,Pq,Pb,Pan] 126 3104888)
def p328 : Plan := .next 3 [(PC,.exit),(Pc,.exit),(Pbt,.tail 3)]
def s329 : Node := (n0 [73,Pv,PA,Pq,Pb,Pc,Pay,PbB] 163 511442942)
def p329 : Plan := .tail 6
def s330 : Node := (n0 [73,Pv,PA,Pq,Pb,Pc,Pay,PX] 162 Pcq)
def p330 : Plan := .next 3 [(PbB,.exit),(Pcs,.tail 3),(1224734431,.tail 2),(PH,.tail 2)]
def s331 : Node := (n0 [73,Pl,Pv,Pq,Pb,Pc,Pay,Pba] 154 198712832)
def p331 : Plan := .tail 5
def s332 : Node := (n0 [73,Pl,Pv,PA,Pq,Pb,Pc,Pay] 145 50200544)
def p332 : Plan := .next 3 [(Pba,.exit),(226656823,.tail 3),(PX,.exit),(Pcs,.tail 3)]
def s333 : Node := (n0 [Pl,Pv,PA,Pq,Pb,Pm,Pc,PG] 159 38273024)
def p333 : Plan := .tail 5
def s334 : Node := (n0 [73,Pl,Pv,PA,Pq,Pb,Pm,Pc] 140 PO)
def p334 : Plan := .next 5 [(PG,.exit),(Pay,.exit),(PbG,.tail 5),(105849553,.tail 4),(Pba,.tail 5),(226656823,.tail 2)]
def s335 : Node := (n0 [73,Pl,Pv,Pa,PA,Pq,Pb,Pm] 135 PaO)
def p335 : Plan := .next 4 [(PC,.tail 4),(Pc,.exit),(Pe,.tail 3)]
def s336 : Node := (n0 [73,Pw,Pl,Pv,Pa,PA,Pq,Pb] 123 PW)
def p336 : Plan := .next 5 [(Pm,.exit),(Pan,.exit),(PC,.tail 5),(Pc,.tail 2)]
def s337 : Node := (n0 [73,Pw,Pl,Pv,Pa,PA,Pq] 104 524222)
def p337 : Plan := .next 4 [(Pb,.exit),(Pae,.tail 4),(Pm,.tail 4)]
def s338 : Node := (n0 [73,Pv,Pf,Pae,Pd,PC,Pc,PE] 156 Pbc)
def p338 : Plan := .next 6 [(Ph,.tail 6),(PG,.tail 4),(PaQ,.tail 5),(PbG,.tail 2)]
def s339 : Node := (n0 [73,Pw,Pv,Pf,Pae,Pd,PC,Pc] 140 PO)
def p339 : Plan := .next 4 [(PE,.exit),(Ph,.tail 4),(PG,.tail 2)]
def s340 : Node := (n0 [73,Pw,Pv,Pa,Pf,Pae,Pd,PC] 135 3995648)
def p340 : Plan := .next 1 [(Pc,.exit)]
def s341 : Node := (n0 [73,Pw,Pl,Pv,Pa,Pf,Pae,Pd] 124 Pat)
def p341 : Plan := .next 3 [(PC,.exit),(Pc,.tail 3)]
def s342 : Node := (n0 [73,Pw,Pl,Pv,Pa,Pf,Pb,Pae] 123 776222)
def p342 : Plan := .next 4 [(Pd,.exit),(Pm,.tail 4),(PC,.tail 3),(Pc,.tail 2)]
def s343 : Node := (n0 [73,Pw,Pl,Pv,Pa,Pf,PA,Pb] 122 PW)
def p343 : Plan := .next 4 [(Pae,.exit),(Pd,.next 7 [(Pm,.tail 7),(Pan,.tail 5),(PC,.tail 3)]),(Pm,.tail 4),(Pan,.tail 3)]
def s344 : Node := (n0 [73,Pw,Pl,Pv,Pa,Pf,PA] 103 Pbw)
def p344 : Plan := .next 2 [(Pq,.exit),(Pb,.exit),(Pae,.tail 2)]
def s345 : Node := (n0 [73,PD,191,Pw,Pl,Pv,Pa,Pq] 100 524222)
def p345 : Plan := .next 1 [(Pb,.next 5 [(892351,.tail 5),(Pd,.tail 4)])]
def s346 : Node := (n0 [73,PD,191,Pw,Pl,Pv,Pa,Pf] 99 Pbb)
def p346 : Plan := .next 4 [(PA,.exit),(Pq,.exit),(Pb,.tail 4)]
def s347 : Node := (n0 [PD,191,Pl,Pv,Pa,Pi,Pd,Pu,PE] 149 Pbc)
def p347 : Plan := .next 4 [(33292033,.tail 3),(PaQ,.tail 4),(Pp,.tail 3),(99356671,.tail 2)]
def s348 : Node := (n0 [PD,191,Pw,Pl,Pv,Pa,Pi,Pd,Pu] 133 Pbr)
def p348 : Plan := .next 4 [(7928863,.tail 4),(PE,.exit),(Pp,.tail 2)]
def s349 : Node := (n0 [PD,191,Pw,Pl,Pv,Pa,Pi,Pg,Pd] 132 Pat)
def p349 : Plan := .next 6 [(Pu,.exit),(PC,.tail 6),(Pc,.tail 4)]
def s350 : Node := (n0 [PD,191,Pl,Pv,Pi,Pb,Pm,Pu,Pc] 149 PO)
def p350 : Plan := .next 5 [(7928863,.tail 4),(Pe,.tail 5),(Ph,.tail 2)]
def s351 : Node := (n0 [PD,191,Pl,Pv,Pa,Pi,Pb,Pm,Pu] 144 Pbr)
def p351 : Plan := .next 5 [(PC,.tail 5),(Pc,.exit),(7928863,.tail 2)]
def s352 : Node := (n0 [PD,191,Pl,Pv,Pa,Pi,Pb,Pg,Pm] 143 PaO)
def p352 : Plan := .next 3 [(Pu,.exit),(PC,.tail 3),(Pc,.tail 2)]
def s353 : Node := (n0 [PD,191,Pw,Pl,Pv,Pa,Pi,Pb,Pg] 131 Pbs)
def p353 : Plan := .next 3 [(Pd,.exit),(Pm,.exit),(Pu,.tail 3),(PC,.tail 2),(Pc,.tail 2)]
def s354 : Node := (n0 [PD,191,Pw,Pl,Pn,Pv,Pa,Pi,Pb] 124 PW)
def p354 : Plan := .next 4 [(Pg,.exit),(Pd,.tail 4),(Pm,.tail 3)]
def s355 : Node := (n0 [Pl,Pv,Pa,Pi,PA,Pg,Pm] 128 PaO)
def p355 : Plan := .tail 7
def s356 : Node := (n0 [Pw,Pl,Pv,Pa,Pi,PA,Pu] 117 Pbr)
def p356 : Plan := .next 7 [(Pan,.tail 7),(PC,.tail 3),(Pc,.tail 5)]
def s357 : Node := (n0 [Pw,Pl,Pv,Pa,Pi,PA,Pg] 116 Pbs)
def p357 : Plan := .next 7 [(Pm,.exit),(Pu,.exit),(Pan,.tail 7),(PC,.tail 2)]
def s358 : Node := (n0 [Pw,Pl,Pn,Pv,Pa,Pi,PA] 109 Pbw)
def p358 : Plan := .next 7 [(Pae,.tail 7),(Pg,.exit),(Pm,.tail 5),(Pan,.tail 3)]
def s359 : Node := (n0 [PD,191,Pw,Pl,Pv,Pa,Pi,Pf] 110 Pbb)
def p359 : Plan := .next 6 [(PC,.tail 6),(Pc,.tail 4)]
def s360 : Node := (n0 [PD,191,Pw,Pl,Pn,Pv,Pa,Pi] 105 PbI)
def p360 : Plan := .next 6 [(Pk,.tail 6),(Pf,.exit),(PA,.exit),(Pb,.exit),(Pg,.tail 4)]
def s361 : Node := (n0 [PD,Pv,Pa,Pao,Pq,Pm,PC] PD 3995648)
def p361 : Plan := .next 6 [(Pp,.tail 6),(PbS,.tail 3)]
def s362 : Node := (n0 [PD,Pl,Pv,Pa,Pao,Pq,Pm] 116 PaO)
def p362 : Plan := .next 6 [(PC,.exit),(Pc,.tail 6),(7928863,.tail 2)]
def s363 : Node := (n0 [PD,Pw,Pl,Pv,Pa,Pao,Pq] 104 524222)
def p363 : Plan := .next 2 [(Pm,.exit),(PC,.tail 2),(Pc,.tail 2)]
def s364 : Node := (n0 [PD,Pv,Pa,Pao,Pf,Pb,Pm,PC] 145 3995648)
def p364 : Plan := .tail 5
def s365 : Node := (n0 [PD,Pl,Pv,Pa,Pao,Pf,Pb,Pm] 134 PaO)
def p365 : Plan := .next 6 [(PC,.exit),(Pc,.tail 6),(7928863,.tail 5),(Pe,.tail 2)]
def s366 : Node := (n0 [PD,Pw,Pl,Pv,Pa,Pao,Pf,Pb] 122 PW)
def p366 : Plan := .next 3 [(Pm,.exit),(PC,.tail 3),(Pc,.tail 2)]
def s367 : Node := (n0 [PD,Pw,Pl,Pv,Pa,Pao,Pf] 103 Pbb)
def p367 : Plan := .next 2 [(Pq,.exit),(Pb,.exit),(Pm,.tail 2)]
def s368 : Node := (n0 [PD,Pn,Pv,Pao,Pk,Pm,Pe,Pp] 150 PaU)
def p368 : Plan := .tail 4
def s369 : Node := (n0 [PD,Pn,Pv,Pa,Pao,Pk,Pm,Pe] 141 PaL)
def p369 : Plan := .next 6 [(Pp,.exit),(PbS,.tail 6)]
def s370 : Node := (n0 [PD,Pn,Pv,Pa,Pao,Pk,Pb,Pm] 136 PaO)
def p370 : Plan := .next 4 [(Pe,.exit),(33292033,.tail 4),(Pay,.tail 4),(Pp,.tail 3)]
def s371 : Node := (n0 [PD,Pw,Pn,Pv,Pa,Pao,Pk,Pb] 124 PW)
def p371 : Plan := .next 2 [(Pm,.exit),(Pc,.tail 2)]
def s372 : Node := (n0 [PD,Pw,Pn,Pv,Pa,Pao,Pk] 105 Pbj)
def p372 : Plan := .next 4 [(Pb,.exit),(Pg,.tail 4)]
def s373 : Node := (n0 [PD,Pw,Pl,Pn,Pv,Pa,Pao] 98 223088)
def p373 : Plan := .next 7 [(Pk,.exit),(Pf,.exit),(Pb,.tail 7)]
def s374 : Node := (n0 [73,PD,191,Pw,Pl,Pn,Pv,Pa] 94 PaT)
def p374 : Plan := .next 4 [(Pi,.exit),(Pao,.exit),(Pk,.exit),(Pf,.exit),(PA,.next 1 [(Pb,.next 6 [(Pae,.tail 6),(Pg,.tail 4)])]),(Pb,.tail 4)]
def s375 : Node := (n0 [Pv,Pi,Pq,Pd,PC,Pcs,205621428223] 169 205621428224)
def p375 : Plan := .tail 5
def s376 : Node := (n0 [Pv,Pi,Pq,Pd,Pm,PC,Pcs] 152 794851328)
def p376 : Plan := .next 4 [(205621428223,.exit),(227557118167,.tail 3),(274842779647,.tail 4),(406963879423,.tail 3)]
def s377 : Node := (n0 [Pv,Pi,PA,Pq,Pd,Pm,PC] 141 3995648)
def p377 : Plan := .next 4 [(Pcs,.exit),(PY,.tail 4)]
def s378 : Node := (n0 [Pl,Pv,Pi,PA,Pq,Pd,Pm] 130 PaO)
def p378 : Plan := .next 1 [(PC,.exit)]
def s379 : Node := (n0 [Pw,Pl,Pv,Pi,PA,Pq,Pd] 118 Pat)
def p379 : Plan := .next 5 [(Pm,.exit),(Pan,.tail 5)]
def s380 : Node := (n0 [Pw,Pl,Pv,Pi,PA,Pq,Pb] 117 PW)
def p380 : Plan := .next 4 [(Pae,.tail 3),(Pd,.exit),(Pm,.tail 4),(Pan,.tail 2)]
def s381 : Node := (n0 [Pw,Pl,Pv,Pi,PA,Pq] 98 524222)
def p381 : Plan := .next 2 [(Pb,.exit),(Pae,.tail 2)]
def s382 : Node := (n0 [Pw,Pl,Pv,Pi,Pf,PA] 97 Pbw)
def p382 : Plan := .next 5 [(Pq,.exit),(Pb,.tail 5)]
def s383 : Node := (n0 [PD,191,Pw,Pl,Pv,Pi,Pf] 93 Pbb)
def p383 : Plan := .next 4 [(PA,.exit),(Pq,.tail 4),(Pb,.tail 2)]
def s384 : Node := (n0 [Pw,Pn,Pv,Pi,Pk,PA] 99 Pbw)
def p384 : Plan := .next 3 [(Pb,.next 8 [(Pae,.tail 5),(Pg,.tail 8),(Pd,.tail 2)]),(Pae,.tail 3),(Pg,.tail 2)]
def s385 : Node := (n0 [PD,191,Pw,Pn,Pv,Pi,Pk] 95 Pbj)
def p385 : Plan := .next 5 [(Pf,.tail 5),(PA,.exit),(Pb,.tail 4)]
def s386 : Node := (n0 [PD,191,Pw,Pl,Pn,Pv,Pi] 88 PbI)
def p386 : Plan := .next 6 [(Pk,.exit),(Pf,.exit),(PA,.tail 6),(Pb,.tail 2)]
def s387 : Node := (n0 [73,PD,191,Pn,Pv,PB,Pk,Pb] 111 PW)
def p387 : Plan := .next 7 [(892351,.tail 7),(Pg,.tail 4)]
def s388 : Node := (n0 [73,PD,191,Pn,Pv,PB,Pk] 92 Pbj)
def p388 : Plan := .next 7 [(PA,.tail 7),(Pb,.exit),(892351,.tail 3)]
def s389 : Node := (n0 [73,PD,191,Pl,Pv,PB,Pf] 90 Pbb)
def p389 : Plan := .tail 5
def s390 : Node := (n0 [73,Pl,Pn,Pv,PB,PA] 89 Pbw)
def p390 : Plan := .next 2 [(Pb,.next 6 [(Pae,.tail 6),(Pg,.tail 5)]),(Pae,.tail 2)]
def s391 : Node := (n0 [73,PD,191,Pl,Pn,Pv,PB] 85 98048)
def p391 : Plan := .next 5 [(Pa,.tail 3),(Pi,.tail 4),(Pao,.tail 5),(Pk,.exit),(Pf,.exit),(PA,.exit),(Pb,.tail 4)]
def s392 : Node := (n0 [191,Pw,Pl,Pn,Pv,Pai] 80 74168)
def p392 : Plan := .next 9 [(Pk,.tail 2),(Pf,.tail 3),(Pb,.tail 9),(Pg,.tail 2)]
def s393 : Node := (n0 [73,PD,191,Pw,Pn,Pv,Pk] 84 Pbj)
def p393 : Plan := .next 4 [(Pf,.next 6 [(PA,.tail 6),(Pq,.tail 4),(Pb,.tail 2)]),(PA,.tail 4),(Pb,.tail 2)]
def s394 : Node := (n0 [73,PD,191,Pw,Pl,Pn,Pv] 77 27128)
def p394 : Plan := .next 7 [(Pai,.exit),(PB,.exit),(Pa,.exit),(Pi,.exit),(Pao,.tail 7),(Pk,.exit),(Pf,.tail 5),(PA,.tail 2)]
def s395 : Node := (n0 [191,Pw,Pl,3391,Pg,PaJ] 89 2373248)
def p395 : Plan := .next 4 [(PC,.tail 4),(4746493,.next 8 [(PE,.tail 8)])]
def s396 : Node := (n0 [191,Pw,Pl,3391,Pal,Pg] 82 Pbs)
def p396 : Plan := .next 6 [(Pm,.tail 4),(1736191,.tail 3),(Pu,.tail 4),(PaJ,.exit),(2590723,.tail 6),(PC,.tail 3)]
def s397 : Node := (n0 [191,Pl,3391,Pn,Pal,Pm] 87 PaO)
def p397 : Plan := .next 7 [(1736191,.tail 7),(PaJ,.tail 6),(2590723,.tail 3)]
def s398 : Node := (n0 [191,Pw,Pl,3391,Pn,Pal] 75 18542)
def p398 : Plan := .next 5 [(Pg,.exit),(Pm,.exit),(1736191,.tail 5),(PaJ,.tail 4)]
def s399 : Node := (n0 [73,PD,191,Pw,Pl,3391,Pn] 74 PaZ)
def p399 : Plan := .next 7 [(Pal,.exit),(Pv,.exit),(Pai,.tail 7),(PB,.next 4 [(Pa,.next 5 [(Pi,.tail 5),(Pao,.tail 3),(Pk,.tail 3),(Pf,.tail 2)]),(Pi,.tail 4)]),(Pa,.tail 5)]
def s400 : Node := (n0 [3391,Pz,PA,Pab,Pb,PE] 115 Pbc)
def p400 : Plan := .next 5 [(PaQ,.next 5 [(Pce,.next 6 [(111116287,.tail 6),(Pba,.tail 3)]),(111116287,.tail 5)]),(Pce,.tail 5)]
def s401 : Node := (n0 [Pw,3391,Pz,PA,Pab,Pb] 99 PW)
def p401 : Plan := .next 2 [(Pe,.next 6 [(Pce,.tail 6),(111116287,.tail 5)]),(20780047,.tail 2),(PE,.exit)]
def s402 : Node := (n0 [Pw,3391,Pz,PA,Pab] 80 499424)
def p402 : Plan := .next 8 [(Pb,.exit),(Pae,.tail 8),(Pm,.tail 4),(1736191,.tail 2)]
def s403 : Node := (n0 [Pw,3391,Pz,PM,PA,Pb] 94 PW)
def p403 : Plan := .next 4 [(Pae,.tail 4),(Pd,.next 8 [(Pm,.tail 8),(1736191,.tail 7),(Pan,.tail 2)]),(Pm,.tail 4),(1736191,.tail 2)]
def s404 : Node := (n0 [Pw,3391,Pz,PM,PA] 75 Pbw)
def p404 : Plan := .next 3 [(Pab,.exit),(Pb,.exit),(Pae,.tail 3)]
def s405 : Node := (n0 [PD,191,Pw,3391,Pz,PM] 71 15608)
def p405 : Plan := .next 5 [(PA,.exit),(Pab,.tail 5),(Pb,.tail 4)]
def s406 : Node := (n0 [PD,191,Pw,Pl,3391,Pz] 68 9344)
def p406 : Plan := .next 7 [(PM,.exit),(Pv,.tail 7),(PB,.tail 2)]
def s407 : Node := (n0 [191,Pw,3391,PM,Pal] 65 18542)
def p407 : Plan := .next 2 [(Pv,.next 3 [(PB,.next 2 [(Pa,.next 4 [(Pab,.next 1 [(Pb,.next 7 [(Pd,.tail 7),(PaJ,.tail 7)])]),(Pb,.tail 4)]),(Pab,.tail 2)]),(Pa,.tail 3)]),(PB,.tail 2)]
def s408 : Node := (n0 [73,PD,191,Pw,3391,PM] 64 15608)
def p408 : Plan := .next 4 [(Pal,.exit),(Pv,.tail 4)]
def s409 : Node := (n0 [53,73,PD,191,Pw,Pl,Pn] 68 PaZ)
def p409 : Plan := .next 7 [(Pz,.tail 7),(13567,.tail 5),(PM,.tail 4),(Po,.tail 2)]
def s410 : Node := (n0 [61,73,PD,191,Pw,6781] 57 6782)
def p410 : Plan := .tail 5
def s411 : Node := (n0 [61,73,PD,191,Pw,3391,Pn] 69 PaZ)
def p411 : Plan := .tail 4
def s412 : Node := (n0 [53,61,73,PD,191,Pw,Pn] 63 PaZ)
def p412 : Plan := .tail 4
def s413 : Node := (n0 [53,73,191,487,PR,Pn] 60 PaZ)
def p413 : Plan := .next 6 [(13567,.next 3 [(Pa,.next 5 [(Pi,.tail 5),(Pao,.tail 4),(Pf,.tail 5),(284407,.tail 2)]),(Pi,.tail 3),(Pf,.tail 3),(284407,.tail 2)]),(15583,.tail 6),(Po,.tail 4)]
def s414 : Node := (n0 [73,191,487,PP,6781] 57 6782)
def p414 : Plan := .next 2 [(Pn,.next 6 [(Pz,.tail 6),(15583,.next 1 [(Po,.next 5 [(Pa,.next 9 [(Pi,.tail 9),(Pt,.tail 6),(Pau,.tail 4)]),(Pi,.tail 5),(Pt,.tail 4),(Pau,.tail 2)])])]),(Pz,.tail 2)]
def s415 : Node := (n0 [73,191,487,3391,PP,Pn] 69 PaZ)
def p415 : Plan := .tail 7
def s416 : Node := (n0 [73,191,487,Paq,6781] 55 6782)
def p416 : Plan := .tail 5
def s417 : Node := (n0 [73,191,487,Paq,3391,Pn] 67 PaZ)
def p417 : Plan := .tail 5
def s418 : Node := (n0 [53,73,191,487,PP,Pn] 63 PaZ)
def p418 : Plan := .tail 5
def s419 : Node := (n0 [73,PD,191,487,3391,Pav] 63 6144)
def p419 : Plan := .tail 4
def s420 : Node := (n0 [73,PR,PZ,Pg,Pj,Pe,Ph,PaQ] 155 50200574)
def p420 : Plan := .tail 6
def s421 : Node := (n0 [73,PR,PZ,Pg,Pj,Pe,PE,Ph] 154 PaM)
def p421 : Plan := .next 5 [(PG,.tail 3),(PaQ,.exit),(Paa,.tail 5)]
def s422 : Node := (n0 [73,PR,PZ,Pg,Pj,Pc,Pe,PE] 151 Pbc)
def p422 : Plan := .next 4 [(Ph,.exit),(PG,.tail 4),(PaQ,.tail 4),(Paa,.tail 2)]
def s423 : Node := (n0 [73,Pw,PR,PZ,Pg,Pj,Pc,Pe] 135 PaL)
def p423 : Plan := .next 4 [(PbQ,.tail 3),(PE,.exit),(Ph,.tail 4),(PG,.tail 3),(Paa,.tail 2)]
def s424 : Node := (n0 [PR,PZ,Pb,Pg,Pj,Pc,PaN] 138 7157504)
def p424 : Plan := .next 5 [(Paa,.tail 5),(Pcd,.tail 3)]
def s425 : Node := (n0 [73,PR,PZ,Pb,Pg,Pj,Pc,PE] 146 Pbc)
def p425 : Plan := .next 6 [(Ph,.tail 6),(PG,.tail 4),(PaQ,.tail 3),(Paa,.tail 2)]
def s426 : Node := (n0 [73,Pw,PR,PZ,Pb,Pg,Pj,Pc] 130 PO)
def p426 : Plan := .next 7 [(PaN,.exit),(Pe,.exit),(PbQ,.tail 7),(PE,.exit),(Ph,.tail 4),(PG,.tail 2)]
def s427 : Node := (n0 [73,Pw,PR,PZ,Pa,Pb,Pg,Pj] 125 PaY)
def p427 : Plan := .next 2 [(Pc,.exit),(PaN,.tail 2),(Pe,.tail 2)]
def s428 : Node := (n0 [73,Ps,PR,PZ,Pg,Pm,Pe,Ph] 137 PaM)
def p428 : Plan := .next 5 [(95067163,.tail 5),(442444633,.tail 2)]
def s429 : Node := (n0 [73,Ps,PR,PZ,Pg,Pm,Pc,Pe] 134 PaL)
def p429 : Plan := .next 4 [(Pcf,.tail 3),(Ph,.exit),(PG,.tail 4),(Pay,.tail 4)]
def s430 : Node := (n0 [73,Ps,PR,PZ,Pb,Pg,Pm,Ph] 132 PaM)
def p430 : Plan := .tail 6
def s431 : Node := (n0 [73,Ps,PR,PZ,Pb,Pg,Pm,Pc] 129 PO)
def p431 : Plan := .next 5 [(Pe,.exit),(PbQ,.tail 5),(Pcf,.tail 4),(Ph,.exit),(PG,.tail 3),(Pay,.tail 2)]
def s432 : Node := (n0 [73,Ps,PR,PZ,Pa,Pb,Pg,Pm] 124 PaO)
def p432 : Plan := .next 2 [(Pc,.exit),(Pe,.tail 2)]
def s433 : Node := (n0 [73,Ps,Pw,PR,PZ,Pg,Pd,Pac] 125 536866808)
def p433 : Plan := .next 4 [(Pbe,.tail 4),(765534271,.tail 3)]
def s434 : Node := (n0 [73,Ps,Pw,PR,PZ,Pg,Pd,Pp] 122 PaU)
def p434 : Plan := .next 6 [(331010047,.tail 5),(442444633,.tail 6),(Pac,.exit),(Pbe,.tail 2)]
def s435 : Node := (n0 [73,Ps,Pw,PR,PZ,Pa,Pg,Pd] 113 Pat)
def p435 : Plan := .next 4 [(52717927,.tail 4),(Pp,.exit),(95067163,.tail 4),(200800771,.tail 2)]
def s436 : Node := (n0 [73,Ps,Pw,PR,PZ,Pu,Pc,Pe] 123 PaL)
def p436 : Plan := .next 5 [(PbQ,.tail 4),(PE,.tail 5),(Pcf,.tail 2),(Ph,.tail 3),(PG,.tail 2)]
def s437 : Node := (n0 [73,Ps,Pw,PR,PZ,Pb,Pu,Pc] 118 PO)
def p437 : Plan := .next 7 [(PaN,.tail 7),(Pe,.exit),(PbQ,.tail 3),(PE,.tail 5),(Ph,.tail 2)]
def s438 : Node := (n0 [73,Ps,Pw,PR,PZ,Pa,Pb,Pu] 113 Pbr)
def p438 : Plan := .next 2 [(Pc,.exit),(Pe,.tail 2)]
def s439 : Node := (n0 [73,Ps,Pw,PR,PZ,Pa,Pb,Pg] 112 Pbs)
def p439 : Plan := .next 2 [(Pd,.exit),(Pm,.exit),(Pj,.exit),(Pu,.exit),(Pc,.tail 2)]
def s440 : Node := (n0 [PR,Pn,PZ,Pd,Pc,PaN,Paa] 137 55312352)
def p440 : Plan := .next 4 [(Pco,.tail 4),(PY,.tail 3)]
def s441 : Node := (n0 [PR,Pn,PZ,Pd,Pj,Pc,PaN] 132 7157504)
def p441 : Plan := .next 3 [(Paa,.exit),(Pcd,.tail 3)]
def s442 : Node := (n0 [73,PR,Pn,PZ,Pd,Pj,Pc,PE] 140 Pbc)
def p442 : Plan := .next 5 [(Ph,.tail 5),(PG,.tail 4),(PaQ,.tail 3),(Paa,.tail 2)]
def s443 : Node := (n0 [73,Pw,PR,Pn,PZ,Pd,Pj,Pc] 124 PO)
def p443 : Plan := .next 6 [(PaN,.exit),(PbQ,.tail 6),(PE,.exit),(Ph,.tail 4),(PG,.tail 2)]
def s444 : Node := (n0 [73,Pw,PR,Pn,PZ,Pa,Pd,Pj] 119 PaY)
def p444 : Plan := .next 1 [(Pc,.exit)]
def s445 : Node := (n0 [73,Ps,PR,Pn,PZ,Pd,Pm,Ph] 126 PaM)
def p445 : Plan := .tail 5
def s446 : Node := (n0 [73,Ps,PR,Pn,PZ,Pd,Pm,Pc] 123 PO)
def p446 : Plan := .next 4 [(PbQ,.tail 3),(Pcf,.tail 4),(Ph,.exit),(PG,.tail 3),(Pay,.tail 2)]
def s447 : Node := (n0 [73,Ps,PR,Pn,PZ,Pa,Pd,Pm] 118 PaO)
def p447 : Plan := .next 1 [(Pc,.exit)]
def s448 : Node := (n0 [73,Ps,Pw,PR,Pn,PZ,Pa,Pd] 106 Pat)
def p448 : Plan := .next 2 [(Pm,.exit),(Pj,.exit),(Pc,.tail 2)]
def s449 : Node := (n0 [73,Ps,Pw,PR,Pn,PZ,Pa,Pb] 105 PW)
def p449 : Plan := .next 5 [(Pg,.exit),(Pd,.exit),(Pm,.tail 5),(Pj,.tail 3)]
def s450 : Node := (n0 [73,Ps,Pw,PR,PZ,Pf,Pp] 100 PaU)
def p450 : Plan := .next 4 [(331010047,.tail 4),(401554051,.tail 4),(Pac,.tail 3)]
def s451 : Node := (n0 [73,Ps,Pw,PR,PZ,Pa,Pf] 91 Pbb)
def p451 : Plan := .next 3 [(52717927,.tail 3),(Pp,.exit),(95067163,.tail 2)]
def s452 : Node := (n0 [73,Ps,Pw,PR,Pn,PZ,Pa] 86 PaT)
def p452 : Plan := .next 5 [(Pf,.exit),(PaE,.tail 2),(Pb,.exit),(Pg,.tail 5),(Pm,.tail 2)]
def s453 : Node := (n0 [Ps,Pw,PR,Pn,PZ,Pi] 80 PbI)
def p453 : Plan := .next 7 [(Pf,.tail 2),(PaE,.tail 3),(Pb,.tail 7),(Pg,.tail 3)]
def s454 : Node := (n0 [73,Ps,Pw,PR,Pn,PZ] 69 31232)
def p454 : Plan := .next 6 [(PB,.tail 3),(Pa,.exit),(Pi,.exit),(Pf,.tail 6),(PaE,.tail 4)]
def s455 : Node := (n0 [61,73,Ps,PR,Pn,PB] 68 98048)
def p455 : Plan := .next 8 [(102967,.tail 8),(Pa,.next 6 [(Pi,.tail 6),(Pbm,.tail 4),(Pf,.tail 3)]),(Pi,.tail 4)]
def s456 : Node := (n0 [61,73,Ps,Pw,PR,Pn] 60 PaZ)
def p456 : Plan := .next 6 [(Pby,.tail 6),(PZ,.exit),(PB,.exit),(102967,.tail 6),(Pa,.next 5 [(Pi,.tail 5),(Pbm,.tail 3),(Pf,.tail 2)]),(Pi,.tail 4)]
def s457 : Node := (n0 [61,Ps,Pw,PR,Pz] 54 9344)
def p457 : Plan := .next 5 [(Pby,.tail 5),(PZ,.tail 5),(PB,.tail 3),(102967,.tail 2)]
def s458 : Node := (n0 [Pl,Pi,Pb,Pj,Pu,Pc,PaF,PE] 169 Pbc)
def p458 : Plan := .next 7 [(PaQ,.tail 6),(Paa,.tail 7)]
def s459 : Node := (n0 [Pw,Pl,Pi,Pb,Pj,Pu,Pc,PaF] 153 24948608)
def p459 : Plan := .next 6 [(PE,.exit),(Ph,.tail 6)]
def s460 : Node := (n0 [Pw,Pl,Pi,Pt,Pj,Pu,Pe,Ph] 154 PaM)
def p460 : Plan := .tail 5
def s461 : Node := (n0 [Pw,Pl,Pi,Pt,Pj,Pu,Pc,Pe] 151 PaL)
def p461 : Plan := .next 7 [(PaF,.tail 7),(PE,.tail 4),(Ph,.exit),(Paa,.tail 2)]
def s462 : Node := (n0 [Pw,Pl,Pi,Pt,Pb,Pj,Pu,Pc] 146 PO)
def p462 : Plan := .next 7 [(Pe,.exit),(PaF,.exit),(PE,.tail 7),(Ph,.tail 2)]
def s463 : Node := (n0 [Pw,Pa,Pi,Pb,Pj,Pu,PC,PaF] 159 24948608)
def p463 : Plan := .tail 7
def s464 : Node := (n0 [Pw,Pa,Pi,Pt,Pb,Pj,Pu,PC] 152 3995648)
def p464 : Plan := .next 6 [(Pe,.tail 5),(PaF,.exit),(PE,.tail 6),(Paa,.tail 2)]
def s465 : Node := (n0 [Pw,Pl,Pa,Pi,Pt,Pb,Pj,Pu] 141 Pbr)
def p465 : Plan := .next 4 [(PC,.exit),(Pc,.exit),(Pe,.tail 4)]
def s466 : Node := (n0 [Pw,Pl,Pa,Pi,Pt,Pb,Pg,Pj] 140 PaY)
def p466 : Plan := .next 7 [(Pu,.exit),(PC,.tail 7)]
def s467 : Node := (n0 [Ps,Pl,Pi,Pb,Pm,Pu,Pc,PaF] 152 24948608)
def p467 : Plan := .next 5 [(252361063,.tail 4),(PX,.tail 5)]
def s468 : Node := (n0 [Ps,Pl,Pi,Pt,Pb,Pm,Pu,Pc] 145 PO)
def p468 : Plan := .next 7 [(PaF,.exit),(Ph,.tail 7),(Pay,.tail 4)]
def s469 : Node := (n0 [Ps,Pl,Pa,Pi,Pt,Pb,Pm,Pu] 140 Pbr)
def p469 : Plan := .next 5 [(PC,.tail 5),(Pc,.exit),(Pe,.tail 2)]
def s470 : Node := (n0 [Ps,Pl,Pa,Pi,Pt,Pb,Pg,Pm] 139 PaO)
def p470 : Plan := .next 6 [(Pj,.next 6 [(Pe,.tail 6),(PaF,.tail 3),(Pay,.tail 2)]),(Pu,.exit),(PbO,.tail 6),(PC,.tail 5)]
def s471 : Node := (n0 [Ps,Pw,Pl,Pa,Pi,Pt,Pg,Pd] 128 Pat)
def p471 : Plan := .next 5 [(PbO,.tail 5),(PC,.tail 5),(Pc,.tail 5)]
def s472 : Node := (n0 [Ps,Pw,Pl,Pa,Pi,Pt,Pb,Pg] PD Pbs)
def p472 : Plan := .next 6 [(Pd,.exit),(Pm,.exit),(Pj,.exit),(Pu,.tail 6),(PbO,.tail 2),(PC,.tail 2)]
def s473 : Node := (n0 [Ps,Pw,Pl,Pn,Pa,Pi,Pt,Pd] 121 Pat)
def p473 : Plan := .next 6 [(Pm,.tail 5),(Pj,.tail 6),(PbO,.tail 2),(PC,.tail 2)]
def s474 : Node := (n0 [Ps,Pw,Pl,Pn,Pa,Pi,Pt,Pb] 120 PW)
def p474 : Plan := .next 4 [(Pg,.exit),(Pd,.exit),(Pm,.tail 4),(Pj,.tail 3)]
def s475 : Node := (n0 [Pw,Pn,Pi,Pc,82252441,PaV] 123 127860224)
def p475 : Plan := .next 6 [(PH,.tail 6),(3212444671,.tail 3),(9796632583,.tail 2)]
def s476 : Node := (n0 [Pw,Pn,Pi,Pk,Pc,82252441] 114 82252442)
def p476 : Plan := .next 4 [(PaV,.exit),(200777791,.tail 4)]
def s477 : Node := (n0 [Ps,Pw,Pn,Pi,Pt,Pk,Pc] 113 PO)
def p477 : Plan := .next 5 [(82252441,.exit),(105384793,.tail 2),(PaV,.tail 5),(200777791,.tail 2)]
def s478 : Node := (n0 [Ps,Pw,Pn,Pa,Pi,Pt,Pk] 108 Pbj)
def p478 : Plan := .next 2 [(Pc,.exit),(PaF,.tail 2)]
def s479 : Node := (n0 [Ps,Pw,Pl,Pn,Pa,Pi,Pt] 101 194912)
def p479 : Plan := .next 6 [(Pk,.exit),(Pf,.next 5 [(PbO,.tail 5),(PC,.tail 4),(Pc,.tail 5)]),(PaE,.tail 3),(Pb,.exit),(Pg,.tail 6),(Pm,.tail 2)]
def s480 : Node := (n0 [PP,Pi,Pk,Pg,Pd,Pm,Pj,Pc] 160 PO)
def p480 : Plan := .next 4 [(PaA,.next 6 [(Ph,.tail 6),(Pay,.tail 6),(Paa,.tail 3)]),(Ph,.tail 4),(Pay,.tail 2)]
def s481 : Node := (n0 [PP,Pa,Pi,Pk,Pg,Pd,Pm,Pj] 155 PaY)
def p481 : Plan := .next 1 [(Pc,.exit)]
def s482 : Node := (n0 [Ps,PP,Pa,Pi,Pk,Pg,Pd,Pm] 142 PaO)
def p482 : Plan := .next 6 [(Pj,.exit),(Pu,.tail 6),(PbC,.tail 2)]
def s483 : Node := (n0 [Ps,Pw,PP,Pa,Pi,Pk,Pg,Pd] 130 Pat)
def p483 : Plan := .next 8 [(Pm,.exit),(Pj,.tail 8),(Pu,.tail 3),(PbC,.tail 2)]
def s484 : Node := (n0 [Ps,Pw,PP,Pa,Pi,Pk,Pb,Pg] 129 Pbs)
def p484 : Plan := .next 5 [(Pd,.exit),(Pm,.tail 5),(Pj,.tail 3),(Pu,.tail 2)]
def s485 : Node := (n0 [Ps,Pw,PP,Pn,Pa,Pi,Pk,Pb] 122 PW)
def p485 : Plan := .next 4 [(Pg,.exit),(Pd,.tail 4),(Pm,.tail 2)]
def s486 : Node := (n0 [Ps,Pw,PP,Pa,Pi,Pk,Pf] 108 Pbb)
def p486 : Plan := .next 2 [(Pm,.next 2 [(Pj,.next 6 [(Pc,.tail 6)]),(PbC,.tail 2)]),(Pj,.tail 2),(PbC,.tail 2)]
def s487 : Node := (n0 [Ps,Pw,PP,Pn,Pa,Pi,Pk] 103 Pbj)
def p487 : Plan := .next 9 [(Pf,.exit),(PaE,.tail 9),(Pb,.exit),(Pg,.tail 4)]
def s488 : Node := (n0 [Pw,Pl,PP,Pa,Pi,Pq,Pd,Pj] 135 PaY)
def p488 : Plan := .tail 6
def s489 : Node := (n0 [Ps,Pw,Pl,PP,Pa,Pi,Pq,Pd] 122 Pat)
def p489 : Plan := .next 6 [(Pm,.tail 4),(Pj,.exit),(PbC,.tail 5),(PbO,.tail 6),(PC,.tail 5),(Pc,.tail 2)]
def s490 : Node := (n0 [Ps,Pl,PP,Pa,Pi,Pq,Pb,Pm] 133 PaO)
def p490 : Plan := .next 5 [(Pj,.next 6 [(PC,.tail 6),(Pc,.tail 6)]),(PbC,.tail 5),(PbO,.tail 3),(PC,.tail 3)]
def s491 : Node := (n0 [Ps,Pw,Pl,PP,Pa,Pi,Pq,Pb] 121 PW)
def p491 : Plan := .next 4 [(Pd,.exit),(Pm,.exit),(Pj,.tail 4),(PbC,.tail 3),(PC,.tail 2)]
def s492 : Node := (n0 [Ps,Pw,Pl,PP,Pa,Pi,Pq] 102 524222)
def p492 : Plan := .next 2 [(Pb,.exit),(Pm,.tail 2)]
def s493 : Node := (n0 [Ps,Pw,Pl,PP,Pa,Pi,Pf] 101 Pbb)
def p493 : Plan := .next 1 [(PaE,.next 5 [(Pq,.tail 5),(Pb,.tail 5)]),(Pq,.exit),(Pb,.next 5 [(Pd,.tail 5),(Pm,.tail 2)])]
def s494 : Node := (n0 [Ps,Pw,Pl,PP,Pn,Pa,Pi] 96 PbI)
def p494 : Plan := .next 6 [(Pt,.exit),(Pk,.exit),(Pf,.exit),(PaE,.tail 6),(Pb,.tail 5)]
def s495 : Node := (n0 [73,Pw,Pt,Pk,Pf,Pd,Pah,PaD] 158 1769996288)
def p495 : Plan := .tail 6
def s496 : Node := (n0 [73,Ps,Pw,Pt,Pf,Pd,Pah,PbM] 148 2045763584)
def p496 : Plan := .tail 4
def s497 : Node := (n0 [73,Ps,Pw,Pt,Pk,Pf,Pd,Pah] 135 PbZ)
def p497 : Plan := .next 5 [(1510233343,.tail 4),(PbL,.tail 5),(PaD,.exit),(PbM,.exit),(PY,.tail 3),(PH,.tail 2)]
def s498 : Node := (n0 [Ps,Pw,Pt,Pk,Pf,Ph,Pbe] 133 612366632)
def p498 : Plan := .tail 5
def s499 : Node := (n0 [73,Pw,Pt,Pk,Pf,Pd,Ph,PaD] 153 1769996288)
def p499 : Plan := .tail 5
def s500 : Node := (n0 [73,Ps,Pt,Pk,Pd,Ph,401554051] 132 401554052)
def p500 : Plan := .tail 4
def s501 : Node := (n0 [73,Ps,Pw,Pt,Pf,Pd,Ph,PbM] 143 2045763584)
def p501 : Plan := .tail 4
def s502 : Node := (n0 [73,Ps,Pw,Pt,Pk,Pf,Pd,Ph] 130 PaM)
def p502 : Plan := .next 5 [(331010047,.tail 3),(401554051,.exit),(Pbe,.exit),(Pah,.exit),(1510233343,.tail 4),(PbL,.tail 5),(PaD,.exit),(PbM,.exit),(PY,.tail 3),(PH,.tail 2)]
def s503 : Node := (n0 [Ps,Pw,Pt,Pk,Pf,Pd,Pc,PG] 146 38273024)
def p503 : Plan := .next 5 [(331010047,.tail 4),(401554051,.tail 5),(PaD,.tail 2)]
def s504 : Node := (n0 [73,Ps,Pw,Pt,Pk,Pf,Pd,Pc] PD PO)
def p504 : Plan := .next 5 [(Pcf,.tail 5),(Ph,.exit),(PG,.exit),(82252441,.tail 4),(105384793,.tail 2),(PaV,.tail 2)]
def s505 : Node := (n0 [73,Ps,Pw,Pa,Pt,Pk,Pf,Pd] 122 Pat)
def p505 : Plan := .next 5 [(Pc,.exit),(PaN,.tail 5),(PaF,.tail 4),(PE,.tail 2)]
def s506 : Node := (n0 [73,Pa,Pt,Pk,Pf,Pb,Pm,Pj] 146 PaY)
def p506 : Plan := .next 7 [(PaV,.tail 7)]
def s507 : Node := (n0 [73,Ps,Pa,Pt,Pk,Pf,Pb,Pm] 133 PaO)
def p507 : Plan := .next 5 [(Pj,.exit),(Pc,.tail 5)]
def s508 : Node := (n0 [73,Ps,Pw,Pa,Pt,Pk,Pf,Pb] 121 PW)
def p508 : Plan := .next 2 [(Pd,.exit),(Pm,.exit),(Pj,.next 1 [(Pc,.next 5 [(PaN,.tail 5),(Pe,.tail 5),(PaF,.tail 2)])]),(Pc,.tail 2)]
def s509 : Node := (n0 [73,Ps,Pw,Pa,Pt,Pk,Pf] 102 Pbb)
def p509 : Plan := .next 5 [(PaE,.tail 5),(Pq,.next 6 [(Pm,.tail 6),(Pj,.tail 4),(Pc,.tail 2)]),(Pb,.exit),(Pm,.tail 2)]
def s510 : Node := (n0 [73,Pn,Pa,Pt,Pk,PaE] 99 323252)
def p510 : Plan := .next 1 [(Pb,.next 2 [(Pg,.next 6 [(Pd,.tail 6),(Pu,.tail 6)]),(Pd,.tail 2)])]
def s511 : Node := (n0 [73,Ps,Pw,Pn,Pa,Pt,Pk] 97 Pbj)
def p511 : Plan := .next 2 [(Pf,.exit),(PaE,.exit),(Pb,.next 6 [(Pg,.tail 6),(Pd,.tail 3)]),(Pg,.tail 2)]
def s512 : Node := (n0 [73,Ps,Pw,Pl,Pa,Pt,Pf] 95 Pbb)
def p512 : Plan := .next 6 [(PaE,.tail 6),(Pq,.next 1 [(Pb,.next 5 [(Pd,.tail 5),(Pm,.tail 3)])]),(Pb,.tail 4)]
def s513 : Node := (n0 [73,Ps,Pw,Pl,Pn,Pa,Pt] 90 194912)
def p513 : Plan := .next 4 [(Pk,.exit),(Pf,.exit),(PaE,.tail 4),(Pb,.tail 3)]
def s514 : Node := (n0 [73,Ps,Pw,PP,Pn,Pa,Pk] 92 Pbj)
def p514 : Plan := .next 4 [(Pf,.next 9 [(PaE,.tail 9),(Pq,.tail 5),(Pb,.tail 4)]),(PaE,.tail 4),(Pb,.tail 2)]
def s515 : Node := (n0 [73,Ps,Pw,Pl,PP,Pn,Pa] 85 PaT)
def p515 : Plan := .next 5 [(Pi,.exit),(Pt,.exit),(Pk,.exit),(Pf,.tail 5),(PaE,.tail 2)]
def s516 : Node := (n0 [73,Ps,PB,Pf,PaA,Pe,PX,Pac] 162 536866808)
def p516 : Plan := .tail 3
def s517 : Node := (n0 [73,Ps,PB,Pf,PaA,Pe,Pp,PbB] 160 511442942)
def p517 : Plan := .tail 4
def s518 : Node := (n0 [73,Ps,PB,Pf,PaA,Pe,Pp,PX] 159 Pcq)
def p518 : Plan := .next 3 [(PbB,.exit),(Pac,.exit),(916151167,.tail 3),(PbL,.tail 2),(PaD,.tail 3),(PH,.tail 2)]
def s519 : Node := (n0 [73,Ps,Pl,PB,Pf,PaA,Pe,Pac] 145 536866808)
def p519 : Plan := .next 5 [(916151167,.tail 5),(1022757121,.tail 3),(PbL,.tail 2),(PaD,.tail 3),(PH,.tail 2)]
def s520 : Node := (n0 [73,Ps,Pl,PB,Pf,PaA,Pe,Pp] 142 PaU)
def p520 : Plan := .next 5 [(PX,.exit),(Pac,.exit),(916151167,.tail 5),(1022757121,.tail 2),(PaD,.tail 2)]
def s521 : Node := (n0 [73,Ps,Pl,PB,Pa,Pf,PaA,Pe] 133 PaL)
def p521 : Plan := .next 2 [(Pp,.exit),(PX,.tail 2)]
def s522 : Node := (n0 [73,Ps,Pl,PB,Pa,Pf,Pb,PaA] 128 12474368)
def p522 : Plan := .next 2 [(Pe,.exit),(Pcf,.tail 2),(PG,.tail 2)]
def s523 : Node := (n0 [73,Ps,Pl,PP,PB,Pa,Pf,Pb] 117 PW)
def p523 : Plan := .next 3 [(PaA,.exit),(Pe,.tail 3)]
def s524 : Node := (n0 [73,Ps,Pl,PP,PB,Pa,Pf] 98 Pbb)
def p524 : Plan := .next 4 [(Pq,.tail 4),(Pb,.exit),(Pj,.tail 3),(PbC,.tail 2)]
def s525 : Node := (n0 [73,PP,PB,Pk,Pg,Pj,Pc] 125 PO)
def p525 : Plan := .next 8 [(PaA,.tail 8),(Ph,.tail 4),(PG,.tail 2)]
def s526 : Node := (n0 [73,PP,PB,Pa,Pk,Pg,Pj] 120 PaY)
def p526 : Plan := .next 1 [(Pc,.exit)]
def s527 : Node := (n0 [73,Ps,PP,PB,Pa,Pk,Pg] 107 Pbs)
def p527 : Plan := .next 6 [(Pj,.exit),(Pu,.tail 6),(PbC,.tail 2)]
def s528 : Node := (n0 [73,Ps,PP,Pn,PB,Pa,Pk] 100 Pbj)
def p528 : Plan := .next 2 [(Pg,.exit),(Pj,.tail 2)]
def s529 : Node := (n0 [73,Ps,Pl,PP,Pn,PB,Pa,Pb] 112 PW)
def p529 : Plan := .next 3 [(Pg,.next 3 [(Pd,.next 5 [(Pj,.tail 5),(Pu,.tail 4),(PbC,.tail 3)]),(Pj,.tail 3),(Pu,.tail 3)]),(Pd,.tail 3)]
def s530 : Node := (n0 [73,Ps,Pl,PP,Pn,PB,Pa] 93 PaT)
def p530 : Plan := .next 2 [(Pt,.next 5 [(Pj,.tail 5),(PbO,.tail 5),(PC,.tail 4)]),(Pk,.exit),(Pf,.exit),(Pb,.exit),(Pg,.tail 2)]
def s531 : Node := (n0 [73,Ps,Pn,PB,Pt,Pk] 88 Pbj)
def p531 : Plan := .next 2 [(Pb,.next 7 [(Pg,.tail 7),(Pd,.tail 2)]),(Pg,.tail 2)]
def s532 : Node := (n0 [73,Ps,Pl,Pn,PB,Pt] 81 194912)
def p532 : Plan := .next 4 [(Pk,.exit),(Pf,.next 7 [(Pq,.tail 7),(Pb,.tail 4)]),(Pb,.tail 4)]
def s533 : Node := (n0 [Ps,Pl,PP,PB,Pi,Pf] 92 Pbb)
def p533 : Plan := .next 5 [(Pq,.tail 4),(Pb,.tail 5)]
def s534 : Node := (n0 [Ps,Pl,PP,Pn,PB,Pi] 87 PbI)
def p534 : Plan := .next 9 [(Pt,.tail 9),(Pk,.tail 5),(Pf,.exit),(Pb,.tail 5)]
def s535 : Node := (n0 [73,Ps,Pl,PP,Pn,PB] 76 98048)
def p535 : Plan := .next 7 [(Pa,.exit),(Pi,.exit),(Pt,.exit),(Pk,.tail 7),(Pf,.tail 4)]
def s536 : Node := (n0 [Ps,Pw,Pn,Pi,Pt,Pk] 91 Pbj)
def p536 : Plan := .next 7 [(Pf,.tail 7),(PaE,.tail 5),(Pb,.tail 6)]
def s537 : Node := (n0 [Ps,Pw,Pl,Pn,Pi,Pt] 84 194912)
def p537 : Plan := .next 3 [(Pk,.exit),(Pf,.next 5 [(PaE,.tail 5),(Pq,.tail 5),(Pb,.tail 3)]),(PaE,.tail 3)]
def s538 : Node := (n0 [Ps,Pw,Pl,PP,Pn,Pi] 79 PbI)
def p538 : Plan := .next 7 [(Pt,.exit),(Pk,.tail 7),(Pf,.tail 4)]
def s539 : Node := (n0 [73,Ps,Pw,Pl,PP,Pn] 68 PaZ)
def p539 : Plan := .next 7 [(PB,.exit),(Pa,.exit),(Pi,.exit),(Pt,.tail 7),(Pk,.tail 5),(Pf,.tail 3)]
def s540 : Node := (n0 [Ps,Pw,Pl,PP,Pz] 62 9344)
def p540 : Plan := .tail 6
def s541 : Node := (n0 [Paq,Pz,PM,Pq,Pm,Pj,Pc,Pe] 153 PaL)
def p541 : Plan := .tail 7
def s542 : Node := (n0 [Paq,Pz,PM,Pq,Pb,Pm,Pj,Pc] 148 PO)
def p542 : Plan := .next 5 [(Pe,.exit),(PbA,.tail 5),(Ph,.tail 4),(Pay,.tail 3)]
def s543 : Node := (n0 [Paq,Pz,PM,Pa,Pq,Pb,Pm,Pj] 143 PaY)
def p543 : Plan := .next 3 [(Pc,.exit),(Pe,.tail 3)]
def s544 : Node := (n0 [Ps,Paq,Pz,PM,Pa,Pq,Pb,Pm] 130 PaO)
def p544 : Plan := .next 1 [(Pj,.exit)]
def s545 : Node := (n0 [Ps,Pz,PM,Pq,Pd,Pc,4666471] PD 4666472)
def p545 : Plan := .next 1 [(9332941,.next 6 [(Paj,.tail 6),(1166529607,.tail 4),(PaD,.tail 3),(PY,.tail 2)])]
def s546 : Node := (n0 [Ps,Pw,Paq,Pz,PM,Pq,Pd,Pc] 124 PO)
def p546 : Plan := .next 3 [(4666471,.exit),(20566591,.tail 2),(PbA,.tail 3)]
def s547 : Node := (n0 [Ps,Pw,Paq,Pz,PM,Pa,Pq,Pd] 119 Pat)
def p547 : Plan := .next 2 [(Pc,.exit),(4666471,.tail 2)]
def s548 : Node := (n0 [Pw,Pz,PM,Pa,Pq,Pb,PbP] 120 1285412)
def p548 : Plan := .next 1 [(Pm,.next 6 [(Pe,.tail 6),(41133151,.tail 3),(Pay,.tail 2)])]
def s549 : Node := (n0 [Ps,Pw,Paq,Pz,PM,Pa,Pq,Pb] 118 PW)
def p549 : Plan := .next 5 [(Pd,.exit),(1166617,.next 1 [(Pj,.next 5 [(Pe,.tail 5),(37331743,.tail 5),(Paa,.tail 2)])]),(PbP,.exit),(Pm,.exit),(Pj,.tail 5),(Pc,.tail 2)]
def s550 : Node := (n0 [Ps,Pw,Paq,Pz,PM,Pa,Pq] 99 524222)
def p550 : Plan := .next 2 [(Pb,.exit),(1166617,.tail 2),(PbP,.tail 2),(Pm,.tail 2)]
def s551 : Node := (n0 [Ps,Pz,Pf,Pab,Pd,Pc,4666471] 131 4666472)
def p551 : Plan := .tail 5
def s552 : Node := (n0 [Ps,Pw,Paq,Pz,Pf,Pab,Pd,Pc] 128 PO)
def p552 : Plan := .next 5 [(4666471,.exit),(20566591,.tail 5),(PbA,.tail 5),(PE,.tail 4)]
def s553 : Node := (n0 [Ps,Pw,Paq,Pz,Pa,Pf,Pab,Pd] 123 Pat)
def p553 : Plan := .next 2 [(Pc,.exit),(4666471,.tail 2)]
def s554 : Node := (n0 [Ps,Paq,Pz,Pa,Pf,Pab,Pb,Pm] 134 PaO)
def p554 : Plan := .next 3 [(Pj,.next 6 [(Pe,.tail 6),(PbA,.tail 4),(Pay,.tail 2)]),(Pc,.tail 3)]
def s555 : Node := (n0 [Ps,Pw,Paq,Pz,Pa,Pf,Pab,Pb] 122 PW)
def p555 : Plan := .next 6 [(Pd,.exit),(1166617,.tail 3),(PbP,.tail 3),(Pm,.exit),(Pj,.tail 6),(Pc,.tail 2)]
def s556 : Node := (n0 [Ps,Pw,Paq,Pz,Pa,Pf,Pab] 103 499424)
def p556 : Plan := .next 2 [(Pq,.next 6 [(1166617,.tail 2),(PbP,.tail 3),(Pm,.tail 6),(Pj,.tail 4),(Pc,.tail 2)]),(Pb,.exit),(1166617,.tail 2),(PbP,.tail 2),(Pm,.tail 2)]
def s557 : Node := (n0 [Paq,Pz,PM,Pf,PaE,Pb,Pc] 124 PO)
def p557 : Plan := .next 3 [(Pe,.next 6 [(Ph,.tail 6)]),(PbA,.tail 3)]
def s558 : Node := (n0 [Paq,Pz,PM,Pa,Pf,PaE,Pb] 119 PW)
def p558 : Plan := .next 1 [(Pc,.exit)]
def s559 : Node := (n0 [Paq,Pz,PM,Pa,Pf,PaE] 100 323252)
def p559 : Plan := .next 4 [(Pq,.tail 4),(Pb,.exit)]
def s560 : Node := (n0 [Ps,Pw,Paq,Pz,PM,Pa,Pf] 98 Pbb)
def p560 : Plan := .next 5 [(PaE,.exit),(Pab,.exit),(Pq,.exit),(Pb,.tail 5)]
def s561 : Node := (n0 [Ps,Pw,Paq,Pn,Pz,Pa,Pab] 98 499424)
def p561 : Plan := .next 2 [(Pb,.next 3 [(Pg,.next 5 [(Pd,.tail 5),(1166617,.tail 3),(PbP,.tail 3),(Pm,.tail 3),(Pj,.tail 2)]),(Pd,.tail 3)]),(Pg,.tail 2)]
def s562 : Node := (n0 [Ps,Pw,Paq,Pn,Pz,PM,Pa] 93 PaT)
def p562 : Plan := .next 6 [(Pf,.exit),(PaE,.tail 6),(Pab,.exit),(Pb,.tail 5),(Pg,.tail 2)]
def s563 : Node := (n0 [Ps,Paq,Pn,Pz,PM,PB] 84 98048)
def p563 : Plan := .next 7 [(Pf,.tail 5),(Pab,.tail 7),(Pb,.tail 5),(Pg,.tail 2)]
def s564 : Node := (n0 [Ps,Pw,Paq,Pn,Pz,PM] 76 15608)
def p564 : Plan := .next 3 [(PB,.exit),(Pa,.exit),(Pf,.next 5 [(PaE,.tail 5),(Pab,.tail 5),(Pq,.tail 4)]),(PaE,.tail 3),(Pab,.tail 2)]
def s565 : Node := (n0 [Ps,Po,PB,Pa,Pe,Paj,PH,48682974973] 183 48682974974)
def p565 : Plan := .tail 5
def s566 : Node := (n0 [Ps,Po,PB,Pa,Pe,Paj,PH,24341487487] 182 24341487488)
def p566 : Plan := .next 3 [(48682974973,.exit),(51395453023,.tail 3)]
def s567 : Node := (n0 [Ps,Po,PB,Pa,Pe,Pct,Paj,PH] 175 2147483648)
def p567 : Plan := .next 2 [(24341487487,.exit),(28314755071,.tail 2),(51395453023,.tail 2)]
def s568 : Node := (n0 [Ps,Po,PB,Pa,Pe,Pct,Paj] 144 306151424)
def p568 : Plan := .next 2 [(PH,.exit),(Pcg,.tail 2)]
def s569 : Node := (n0 [Ps,Pz,Po,PB,Pa,Pe,Pct] 129 190167872)
def p569 : Plan := .next 4 [(Paj,.exit),(380335741,.tail 4),(PaD,.tail 2)]
def s570 : Node := (n0 [Ps,Paq,Pz,Po,PB,Pa,Pe,PbB] 141 511442942)
def p570 : Plan := .tail 5
def s571 : Node := (n0 [Ps,Paq,Pz,Po,PB,Pa,Pe,PX] 140 Pcq)
def p571 : Plan := .next 5 [(Paj,.tail 5),(PbB,.exit),(597302323,.tail 3),(PaD,.tail 2)]
def s572 : Node := (n0 [Ps,Paq,Pl,Pz,Po,PB,Pa,Pe] 123 PaL)
def p572 : Plan := .next 5 [(Pct,.exit),(PX,.exit),(Paj,.tail 5),(597302323,.tail 2)]
def s573 : Node := (n0 [Pl,Pz,PB,Pb,PF,Pp,82266367] 146 82266368)
def p573 : Plan := .next 7 [(164532733,.tail 7),(PX,.tail 5),(Paj,.tail 2)]
def s574 : Node := (n0 [Ps,Paq,Pl,Pz,PB,Pb,PF,Pp] 138 PaU)
def p574 : Plan := .next 5 [(82266367,.exit),(Pct,.tail 4),(PX,.tail 5),(Paj,.tail 3)]
def s575 : Node := (n0 [Ps,Paq,Pl,Pz,PB,Pa,Pb,PF] 129 33548288)
def p575 : Plan := .next 5 [(Pp,.exit),(82266367,.tail 5)]
def s576 : Node := (n0 [Pl,Pz,Po,PB,Pb,20566591,Pp] 133 PaU)
def p576 : Plan := .next 5 [(PX,.tail 2),(Paj,.tail 5),(Pac,.tail 3)]
def s577 : Node := (n0 [Pl,Pz,Po,PB,Pa,Pb,20566591] 124 20566592)
def p577 : Plan := .next 3 [(Pch,.tail 3),(Pp,.exit),(PX,.tail 3)]
def s578 : Node := (n0 [Ps,Pl,Pz,Po,PB,Pb,PbA,Pp] 141 PaU)
def p578 : Plan := .next 6 [(PX,.tail 6),(Paj,.tail 3),(Pac,.tail 2)]
def s579 : Node := (n0 [Ps,Pl,Pz,Po,PB,Pa,Pb,PbA] 132 24952832)
def p579 : Plan := .next 2 [(Pch,.tail 2),(Pp,.exit),(PX,.tail 2)]
def s580 : Node := (n0 [Ps,Paq,Pl,Pz,Po,PB,Pa,Pb] 118 PW)
def p580 : Plan := .next 5 [(Pe,.exit),(20566591,.exit),(PbA,.exit),(PF,.exit),(Pch,.tail 5),(Pp,.tail 3)]
def s581 : Node := (n0 [Ps,Paq,Pl,Pz,Po,PB,Pa] 99 PaT)
def p581 : Plan := .next 3 [(Pb,.exit),(PbP,.tail 3),(Pj,.tail 3)]
def s582 : Node := (n0 [Ps,Paq,Pl,Pz,Po,PB] 82 98048)
def p582 : Plan := .next 4 [(Pa,.exit),(Pk,.tail 4),(Pb,.tail 3)]
def s583 : Node := (n0 [Ps,Pw,Paq,Pl,Pz,Po] 74 16382)
def p583 : Plan := .next 3 [(PB,.exit),(Pa,.next 4 [(Pk,.tail 4),(PaE,.tail 2),(Pb,.tail 3)]),(Pk,.tail 3)]
def s584 : Node := (n0 [Ps,Pw,Paq,Pl,Pn,Pz] 73 9344)
def p584 : Plan := .next 2 [(PM,.exit),(Po,.exit),(PB,.tail 2)]
def s585 : Node := (n0 [73,Ps,Pw,Paq,Pl,Pn] 66 PaZ)
def p585 : Plan := .next 5 [(Pz,.exit),(PM,.tail 5)]
def s586 : Node := (n0 [73,PD,Ps,Pl,2297,Pn] 65 PaZ)
def p586 : Plan := .next 6 [(9187,.tail 6),(Pz,.tail 4),(PM,.tail 3),(Po,.tail 2)]
def s587 : Node := (n0 [73,PD,Pw,Pl,2531,Pn] 66 PaZ)
def p587 : Plan := .tail 4
def s588 : Node := (n0 [73,PD,Ps,Pw,Pl,Pav] 62 6144)
def p588 : Plan := .tail 5
def s589 : Node := (n0 [73,PL,PR,46831] 49 46832)
def p589 : Plan := .next 2 [(PI,.next 9 [(PV,.tail 9),(Pa,.tail 4)]),(Pa,.tail 2)]
def s590 : Node := (n0 [61,73,PR,5051,Po] 57 16382)
def p590 : Plan := .next 3 [(Pa,.next 3 [(Pi,.next 3 [(Py,.next 1 [(Pb,.next 1 [(Pd,.next 7 [(Pc,.tail 7)])])]),(Pb,.tail 3)]),(Pbm,.tail 3),(Py,.tail 2),(Pb,.tail 2)]),(Pi,.tail 3)]
def s591 : Node := (n0 [61,73,PR,5051,Pn] 56 PaZ)
def p591 : Plan := .next 3 [(Po,.exit),(PZ,.tail 3)]
def s592 : Node := (n0 Kd 224 PbW)
def p592 : Plan := .jump 25520163566649342 1 [67070075076607,70368542818303,209182087184383,321057395159551,1073121201225727,4292484804902911] []
def s593 : Node := (n0 Kb 251 PbW)
def p593 : Plan := .jump 108064263384334302 1 [211063014422527,321057395159551,1073121201225727,3377008230760447,4292484804902911,34339878439223263,41095346580422527] []
def s594 : Node := (n0 Ks 136 Ph)
def p594 : Plan := .jump 26147686076526 1 [Pbd,PY,PH,PbN,3640054771,Pcg,7280109541,14560219087,Pbx,74708793343,Pcj,116502196207,137412739231,167971865023,206114652481,274825478461,313532612461,389406792703,452045176831,466012340077,612712684543,Pck,817115190271,Pcl,824464900087,1099500093463,1099503239167,1343774920183,1648627872127,1807849619551,1864035139327,2508253724671,3065486536687,3616333824007,4397207655391,6535693411243,7456197441247,8796067856383,9803402952703,10031206498303,11182006492927,13073843044351] [((n0 Kb 251 PbW),.exit),((n0 Kd 224 PbW),.exit)]
def s595 : Node := (n0 KB 128 Ph)
def p595 : Plan := .jump 103058112510 1 [Ph,PG,Pax,62941183,PK,Paw,PbJ,PaW,PbT,Pcu,Pbe,Pah,1224512503,Pbd,Pas,PY,PH,PbN,3640054771,4898908381,5987280127,7063207903,7280109541,12767360923,14560219087,16374529663,19592200063,36757650871,74708793343] []
def s596 : Node := (n0 Kt 139 Ph)
def p596 : Plan := .jump 113011324926 1 [Pax,62941183,PK,Paw,PaW,PbT,Pcu,Pbe,Pbd,Pas,PY,PH,PbN,4898049901,5987280127,7063207903,9796099801,12767360923,16374529663,36757650871,74708793343,78368798407,Pcj,107713705471] [((n0 [PR,Pc,PF,PaW,Pbe,Pbd,Pas] 184 Pcv),.jump 4191879624702 1 [137437872127,Pcl] []),((n0 [PR,Pc,PF,PK,PaW,Pbe,Pbd,PH] 210 Pcv),.jump 817117528062 1 [137437872127,194703393307] []),((n0 [PR,Pc,PF,Pbe,Pas,PH,7063207903,Pcj] 226 Pcv),.jump 4191879624702 1 [137437872127,Pcl,824464900087] [])]
def s597 : Node := (n0 KC 123 PS)
def p597 : Plan := .jump 33554166 1 [PU,PbF,Pc,PaP,PF] [((n0 Ks 136 Ph),.exit),((n0 [PR,Po,Pa,Py,Paz,Pd,PbF] 130 Ph),.jump 16374529662 1 [PK,Pp,Paw,Pac,Pbd,Pas,PY,PH,PbN,Pcg] []),((n0 [73,Po,Py,Paz,Pd,Pc,PaP] 134 Ph),.jump 41992976382 1 [Pcu,Pbe,Pbd,PY,PH] []),((n0 Kt 139 Ph),.exit),((n0 KB 128 Ph),.exit)]
def s598 : Node := (n0 Ke 198 Pbx)
def p598 : Plan := .tail 5
def s599 : Node := (n0 Kz 133 PS)
def p599 : Plan := .jump 68718952446 4 [Pe,PF,PG,PK,Pp,PbR,Paw,PbJ,Pcu,Pac,1224512503,1224734431,1595929627,Pbd,Pas,PH,PbN,3640054771,4028231071,Pcg,4898049901,4898937727,7280109541,9796099801,14560219087,16374529663,19592200063] [((n0 Ke 198 Pbx),.exit),((n0 [PR,Pe,PbR,Pbd,Pas,PH,Pcg] 194 Pbx),.tail 4)]
def s600 : Node := (n0 KD 124 PS)
def p600 : Plan := .jump 1224512502 1 [Pc,Par,Pe,PF,Ph,PG,PK,Pp,Paw,PbJ,Pcw,Pcu,Pac,Pah] []
def s601 : Node := (n0 KP 98 Pb)
def p601 : Plan := .jump 1724412 1 [Pb,Paz,PT,Pd,PaS] [((n0 Kz 133 PS),.exit),((n0 KC 123 PS),.exit),((n0 KD 124 PS),.exit),((n0 [73,PL,PR,Po,Pa,Py,Pb,Paz] 122 PS),.jump Pci 1 [PU,PbF,Pc,Pe,PaP] []),((n0 [73,PR,Po,Pam,Pa,Py,PT,Pd] 129 PS),.jump 536866806 1 [Pc,14349463,PF,Ph,PG,PK,Pp,PbR,Paw,PbJ] []),((n0 [73,PR,Po,Pam,Pa,Py,Pb,PT] 128 PS),.jump Pci 1 [PS,Pc,14349463,Pe] []),((n0 [73,Po,Pam,Pa,Py,Pd,PaS] 120 PS),.jump Pci 1 [Pc,Par,14349463] []),((n0 [73,PL,PR,Po,Pam,Pa,Py,Pd] 118 PS),.jump 20504382 1 KY [])]
def s602 : Node := (n0 KZ 85 Pb)
def p602 : Plan := .jump 153064062 5 [Pb,569983,Paz,PT,Pd,PaS,PS,PbH,PU,PbF,Pc,PQ,Par,14349463,Pbg,Pe,PaP,23767543,31975711,PaH,PF,Ph,PG,47962591,52594687,54219727,Pax,62941183,Pp,PbR] [((n0 [PR,Po,569983,Paz,PT,Pe,Ph] 140 PbJ),.tail 5)]
def s603 : Node := (n0 Kaa 88 Pb)
def p603 : Plan := .jump 255850590 1 [Pb,Paz,Pd,PbH,Pc,PQ,Pbg,Pe,23767543,31975711,PaH,PF,Ph,47962591,Pp,191850367] []
def s604 : Node := (n0 Km 68 Pad)
def p604 : Plan := .jump 524286 1 [Pa,Pi,Pbm,Pbl,Py] [((n0 [73,PL,Po,Pam,Pa,Pbm] 87 Pb),.jump Pci 1 KY []),((n0 [PR,Po,Pam,Pa,Pbl,Py] 101 Pb),.jump 536866806 1 [Pc,PF,Ph,PK,Pp,Paw] []),((n0 Kaa 88 Pb),.exit),((n0 KP 98 Pb),.exit),((n0 KZ 85 Pb),.exit),((n0 [PL,Po,Pam,Pi,Pbm] 81 Pb),.jump 1610283006 1 [Pb,Paz,PT,Pd,PS,PU,Pe,PF,Pax,PaW,380278783] []),((n0 [PL,PR,Po,Pam,Pi,Py] 92 Pb),.jump 55181310 1 [Pb,Paz,PT,Pd,PaS,PS,PU,Par,Pe,PaP,PF] []),((n0 [61,PL,PR,Po,Pam,Pi] 79 Pb),.jump 10252182 1 [Pb,Paz,PT,Pd,PaS,PS,PbH,PU,PQ] []),((n0 [Po,Pam,Pbm,Pbl] 73 Pb),.jump Pci 1 [Pb,Paz,Pd,Pe] []),((n0 [73,PL,Po,Pam,Pbm] 70 Pb),.jump 3933822 1 [Pb,Paz,PT,Pd,PS,PU] []),((n0 Km 68 Pb),.jump 2970942 1 [Pb,569983,Paz,PT,Pd,PaS,PS] [])]
def s605 : Node := (n0 Kh 176 PaK)
def p605 : Plan := .tail 4
def s606 : Node := (n0 Kf 191 PaK)
def p606 : Plan := .tail 4
def s607 : Node := (n0 Kj 166 PaK)
def p607 : Plan := .tail 3
def s608 : Node := (n0 Kl 156 PaK)
def p608 : Plan := .tail 3
def s609 : Node := (n0 Ko 152 PaK)
def p609 : Plan := .tail 3
def s610 : Node := (n0 Kg 181 PaK)
def p610 : Plan := .tail 3
def s611 : Node := (n0 KI 113 Par)
def p611 : Plan := .jump 412199034942 1 [PaP,Pag,Pax,Pp,PaI,PaW,Pcp,Paj,PbT,Pcn,Pac,598377343,PbX,PbY,PH,3191472667,PbN,3220676611,6382945333,6441353221,7063207903,8588877823,10593087487,11973278731,12882804607,16374560767,21186174973,32749121311,41992976383,42372349951,51063562663,51063562687,51530825767,Pbx,69058761943,84744699901,87353742577,102127125343,Pcv,128889749503,130996485247,Pcm,191572459711,226020926167,261992970493,261992970751] [((n0 Kh 176 PaK),.exit),((n0 Kl 156 PaK),.exit),((n0 Kj 166 PaK),.exit),((n0 Ko 152 PaK),.exit),((n0 Kg 181 PaK),.exit),((n0 Kf 191 PaK),.exit)]
def s612 : Node := (n0 KU 96 Par)
def p612 : Plan := .jump 1534865406 1 [Par,23982271,Pag,PaH,Ph,47964541,PaI,Pcw,Paj,612228103,625383223,Pah] []
def s613 : Node := (n0 KR 96 Par)
def p613 : Plan := .jump 220725246 1 [PaP,23982271,Pag,PaH,47964541,52594687,Pax,Pp,PaI] []
def s614 : Node := (n0 Kab 89 Pb)
def p614 : Plan := .jump 10252182 1 [Pg,PaS,PaR,Pu,PbH,PU,Pc,PQ] [((n0 KI 113 Par),.exit),((n0 KR 96 Par),.exit),((n0 KU 96 Par),.exit),((n0 [Pav,Pn,Pz,Pa,PaS,PQ] 108 Par),.jump 255852510 1 [Par,Pbg,Pag,Pp,PaI,Pcw] []),((n0 [61,Pav,Pn,Pz,Pa,PaS] 91 Par),.jump 67108350 1 [Par,23982271,Pag,PaH,47964541] []),((n0 [PR,Pn,Pz,Pa,PaR,PU,PQ] PD Par),.jump 1820165886 1 [Pbg,Pp,Pcp,Paj,Pcn,Pac,612228103,PbX] []),((n0 [PL,PR,Pn,Pz,PaR,Pc,PQ] 119 Par),.jump 612228102 1 [Pbg,PaP,Ph,Pax,PaW,Pcp,Paj,PbT,Pcn] []),((n0 [61,PL,PR,Pn,Pz,PaR,Pc] 102 Par),.jump 191858052 1 [PaP,PaH,Ph,52594687,Pax] [])]
def s615 : Node := (n0 Kk 159 PbD)
def p615 : Plan := .tail 4
def s616 : Node := (n0 Ku 144 PbD)
def p616 : Plan := .tail 4
def s617 : Node := (n0 Ky 142 PbD)
def p617 : Plan := .tail 4
def s618 : Node := (n0 Kag 78 Pb)
def p618 : Plan := .jump 1023279390 1 [Pb,PT,Pd,PaS,PaR,PS,PbH,PU,PQ,Par,Pbg,Pe,PaP,23767543,23982271,Pag,PaH,47964541,52594687,Pax,PaI,Pcw,191858053,PaW,Pcp,Paj,PbT,511703623,Pcn,598377343,625383223] [((n0 Ky 142 PbD),.exit),((n0 Kk 159 PbD),.exit),((n0 Ku 144 PbD),.exit)]
def s619 : Node := (n0 Kad 90 Pb)
def p619 : Plan := .jump 2624559102 1 [Pb,PT,Pd,PaS,PaR,PS,PU,Par,Pe,PaP,Pag,Pax,PK,PaI,Paw,Pcw,PaW,Paj,PbT,598377343,PaX,1595929627,PbY,Pas,PY,PH] []
def s620 : Node := (n0 Kah 77 Pb)
def p620 : Plan := .jump 100646910 4 [Pb,PT,Pd,PaS,PaR,PS,PbH,PU,PQ,Par,Pbg,Pe,PaP,23767543,23982271,Pag,PaH,47964541,52594687,Pax] [((n0 [Pav,Pz,Pf,Pd,PS,PbH] 115 PaI),.tail 4)]
def s621 : Node := (n0 Kn 72 Pad)
def p621 : Plan := .jump 524286 1 [Pa,Pbm,Pf,Py,Pq] [((n0 Kab 89 Pb),.exit),((n0 [PL,Pav,Pn,Pz,Pbm] 74 Pb),.jump 220725246 1 [Pb,PT,Pg,Pd,PaR,PS,Pu,PU,Pe,Pag,Pax,PaI] [((n0 [PL,Pz,Pbm,Pb,Pu,Pag] 113 PaW),.jump 7063207902 1 [PaW,Paj,380278783,PH] [])]),((n0 [PL,PR,Pav,Pz,Py,Pq] 91 Pb),.jump 127926012 1 [PaS,PaR,PU,Par,PaP,Pag,Pax,PK,PaI] []),((n0 Kad 90 Pb),.exit),((n0 Kag 78 Pb),.exit),((n0 Kah 77 Pb),.exit),((n0 [PL,PR,Pav,Pn,Pz,Py] 85 Pb),.jump 25161726 1 [Pb,PT,Pg,Pd,PaS,PaR,PS,Pu,PU,Par,Pe,PaP] []),((n0 Kn 72 Pb),.jump 7995390 1 [Pb,PT,Pg,Pd,PaS,PaR,PS,Pu,PbH,PU] [])]
def s622 : Node := (n0 [73,PR,Pn,Pam,PZ,PV] 84 107774)
def p622 : Plan := .next 5 [(Pa,.next 6 [(Pi,.tail 2),(Pf,.tail 6),(Pb,.tail 5)]),(Pi,.tail 5),(Pf,.tail 4)]
def s623 : Node := (n0 [73,PR,Pn,Pam,PZ,PI] 83 53888)
def p623 : Plan := .next 4 [(PV,.exit),(Pa,.next 9 [(Pi,.tail 9),(Pf,.tail 4)]),(Pi,.tail 4)]
def s624 : Node := (n0 Kai 76 Pad)
def p624 : Plan := .next 3 [(Pad,.composite),(PI,.exit),(Pa,.tail 3)]
def s625 : Node := (n0 [61,73,PL,PR,Pav,Po] 66 Pad)
def p625 : Plan := .jump 524286 1 [51361,PI,PV,Pa,Pi,Pbm,Pbl,Py] []
def s626 : Node := (n0 [61,73,PL,PR,Pn,Pam] 67 Pad)
def p626 : Plan := .next 6 [(Pad,.composite),(51361,.tail 3),(PI,.tail 6),(Pa,.tail 2)]
def s627 : Node := (n0 [61,73,PL,PR,Pav] 52 6144)
def p627 : Plan := .jump 49140 6 [Pn,Pz,Po,Pam,PZ] [((n0 Kn 72 Pad),.exit),((n0 Km 68 Pad),.exit),((n0 [73,PL,PR,Pav,Po,PZ] 75 Pad),.jump 3933822 1 [PI,PV,Pa,Pi,Pbl,Pb,PT,Pd,PaS,PaR,PS,PU] []),((n0 [61,73,PL,PR,Pav,Po] 66 Pad),.exit),((n0 Kai 76 Pad),.exit),((n0 [61,73,PL,PR,Pn,Pam] 67 Pad),.exit),((n0 [61,73,PL,PR,Pav,Pn] 65 Pad),.tail 3),((n0 [PL,PR,Pz,Pam,PZ] 70 Pad),.next 3 [(Pad,.composite),(PI,.tail 3)]),((n0 [61,PL,PR,Pz,Pam] 61 Pad),.tail 6)]
def s628 : Node := (n1 [61,73,PL,PR,Pn] 54 PaZ)
def p628 : Plan := .next 3 [(Pz,.next 6 [(10103,.jump 3810180 1 [Po,PZ,Pa,Pbm,Pf,Py,Pq,Pb,Pg,Pd,Pu,PbH] []),(Po,.tail 6),(PZ,.tail 3),(36527,.tail 2)]),(10103,.jump 262110 1 [Po,PZ,Pa,Pi,Pbm] []),(Po,.tail 3)]
def s629 : Node := (n0 [73,Pl,5051,PP,Pn] 64 PaZ)
def p629 : Plan := .tail 4
def s630 : Node := (n0 [Pl,5051,PP,Pz] 58 9344)
def p630 : Plan := .next 1 [(PM,.next 4 [(Pa,.next 10 [(Pab,.tail 10),(Pb,.tail 2)]),(Pt,.tail 4),(Pab,.tail 2)])]
def s631 : Node := (n0 Kv 136 PaX)
def p631 : Plan := .jump 3270080724990 1 [1224734431,2014080511,PH,2449165183,3193438207,4898937727,6386876413,8056322047,16112644087,26912461087,37332942847,48671865343,51095011327,Pbx,130904524063,204354316927,257802305503,274842779713,306520158313,313532612461,408756972031,451980014623,549686607871,597327085567,Pck,817520180863,1099503239167,1254128058367,1864967912887,2389308342271] []
def s632 : Node := (n0 KF 118 PaX)
def p632 : Plan := .jump 257802305502 1 [2014080511,PH,3193438207,6386876413,8056322047,16112644087,26912461087,37332942847,48671865343,51095011327,56497394053,Pbx] []
def s633 : Node := (n0 Kw 135 PaX)
def p633 : Plan := .jump 261809672406 1 [12882796543,16112494591,37332942847,56504090623,64449978367,128899956727] []
def s634 : Node := (n0 Kq 143 PaX)
def p634 : Plan := .jump 12882804606 1 Kc []
def s635 : Node := (n0 KE 125 PaX)
def p635 : Plan := .jump 12882804606 1 Kc []
def s636 : Node := (n0 Ki 170 PaX)
def p636 : Plan := .jump 8056322046 1 [Pah,2014080511,PH,4898342047,4898908381] []
def s637 : Node := (n0 Kaj 76 Pad)
def p637 : Plan := .jump 882789846 1 [PI,PV,Pa,Pi,Pt,Pbl,Pf,Pab,Pq,Pb,PT,Pg,Pd,PaR,PS,Pu,PU,PbF,Pc,9114487,PaA,Pe,PaF,Pag,Ph,36457951,PG,Pax,62941183,Pce,Pp,PaI,PbR,210257503,PaW,229600621,251764297,291663583,459201241,Pac,Pbe,798355423] [((n0 Kw 135 PaX),.exit),((n0 KF 118 PaX),.exit),((n0 KE 125 PaX),.exit),((n0 Kv 136 PaX),.exit),((n0 Kq 143 PaX),.exit),((n0 Ki 170 PaX),.exit)]
def s638 : Node := (n0 [73,Pl,Pav,Po,PV,Pe,PaF] 118 24948608)
def p638 : Plan := .tail 6
def s639 : Node := (n0 [73,Pl,Pav,PV,Pt,Pe,PF] 122 33548288)
def p639 : Plan := .tail 5
def s640 : Node := (n0 [73,Pl,Pav,Po,PV,Pt,Pe] 111 PaL)
def p640 : Plan := .next 5 [(PaF,.exit),(Pag,.tail 4),(PF,.exit),(PG,.tail 5),(Pch,.tail 2),(PaI,.tail 2)]
def s641 : Node := (n0 [73,Pl,Pav,Po,PV,Pb,PaF] 113 24948608)
def p641 : Plan := .next 7 [(Pag,.tail 4),(PF,.tail 7),(PG,.tail 3),(Pch,.tail 2),(PaI,.tail 2)]
def s642 : Node := (n0 KK 106 Pe)
def p642 : Plan := .next 6 [(Pe,.exit),(PaF,.exit),(Pag,.tail 6),(PF,.tail 3),(PG,.tail 2)]
def s643 : Node := (n0 Kp 139 Pe)
def p643 : Plan := .next 7 [(Pe,.tail 7),(Pag,.tail 4),(PF,.tail 3),(Pch,.tail 2)]
def s644 : Node := (n0 Kx 131 Pe)
def p644 : Plan := .tail 5
def s645 : Node := (n0 KA 128 Pe)
def p645 : Plan := .tail 5
def s646 : Node := (n0 Kr 139 Pe)
def p646 : Plan := .tail 6
def s647 : Node := (n0 Kak 74 Pad)
def p647 : Plan := .jump 16777182 4 [PI,PV,Pa,Pi,Pt,Pbl,Pk,Pb,PT,Pd,PaR,1642741,PS,PU,PbF,PC,Pc,PaA] [((n0 [Pav,Po,PV,Pi,PC,PaA] 115 Pe),.tail 3),((n0 KK 106 Pe),.exit),((n0 [73,Pav,Po,PV,Pk,Pd,PaA] 120 Pe),.tail 4),((n0 Kp 139 Pe),.exit),((n0 KA 128 Pe),.exit),((n0 Kx 131 Pe),.exit),((n0 Kr 139 Pe),.exit)]
def s648 : Node := (n0 KG 111 Pt)
def p648 : Plan := .jump 511442940 1 [Pt,Pk,Pf,Pq,Pb,Paz,Pg,Pd,Pu,PC,Pc,PaA,Pe,PaF,Ph,Pp,95876041,PaV,PX] []
def s649 : Node := (n0 KO 100 Pt)
def p649 : Plan := .jump 12474366 1 [Pt,Pk,Pf,Pq,Pb,Paz,Pg,Pd,Pu,PC,Pc] []
def s650 : Node := (n0 KS 95 Pt)
def p650 : Plan := .composite
def s651 : Node := (n0 Kae 84 Pt)
def p651 : Plan := .composite
def s652 : Node := (n0 KJ 111 Pt)
def p652 : Plan := .composite
def s653 : Node := (n0 KQ 100 Pt)
def p653 : Plan := .composite
def s654 : Node := (n0 KV 94 Pt)
def p654 : Plan := .composite
def s655 : Node := (n0 Kaf 83 Pt)
def p655 : Plan := .composite
def s656 : Node := (n0 KN 104 Pt)
def p656 : Plan := .composite
def s657 : Node := (n0 KT 93 Pt)
def p657 : Plan := .composite
def s658 : Node := (n0 Kal 75 Pad)
def p658 : Plan := .jump 194910 1 [Pad,PI,PV,Pa,Pi] [((n0 KS 95 Pt),.exit),((n0 Kae 84 Pt),.exit),((n0 KJ 111 Pt),.exit),((n0 KQ 100 Pt),.exit),((n0 KV 94 Pt),.exit),((n0 Kaf 83 Pt),.exit),((n0 KN 104 Pt),.exit),((n0 KT 93 Pt),.exit),((n0 [PL,Pl,PP,Pn,Pad,Pi] 87 Pt),.composite),((n0 [73,PL,Pl,PP,Pn,Pad] 76 Pt),.composite),((n0 KG 111 Pt),.exit),((n0 KO 100 Pt),.exit),((n0 [Pl,PP,Pn,Pam,PV,Pi] 94 Pt),.jump 12474366 1 [Pt,Pk,Pf,Pq,Pb,Paz,Pg,Pd,Pu,PC] []),((n0 [73,Pl,PP,Pn,Pam,PV] 83 Pt),.jump 3995646 1 Ka []),((n0 [Pl,PP,Pn,Pam,PI,Pa,Pi] 110 Pt),.jump 3995646 1 Ka []),((n0 [73,Pl,PP,Pn,Pam,PI,Pa] 99 Pt),.jump 3995646 1 Ka []),((n0 [Pl,PP,Pn,Pam,PI,Pi] 93 Pt),.jump 1048446 1 [Pt,Pk,Pf,Pq,Pb,Paz] []),((n0 [73,PL,Pl,PP,Pn,Pam,Pa] 92 Pt),.jump 524220 1 [Pt,Pbl,Pk,Pf] [])]
def s659 : Node := (n0 [73,PL,Pl,PP,Pav] 60 6144)
def p659 : Plan := .jump 49140 5 [Pn,Pz,PM,Po,Pam] [((n0 Kaj 76 Pad),.exit),((n0 Kak 74 Pad),.exit),((n0 Kal 75 Pad),.exit),((n0 [73,PL,Pl,PP,Pav,Pn] 73 Pad),.tail 5),((n0 [PL,PP,Pz,PM,Pam] 72 Pad),.jump 210257502 1 [Pt,Pab,Pb,Paz,PT,Pd,PS,PU,PaA,Pe,PaF,Pax,Pce] []),((n0 [PL,PP,Pav,Pz,PM] 70 Pad),.jump 12474366 1 [PI,PV,Pa,Pt,Pab,Pb,PT,Pd,PaR,PS,PU,Pc] []),((n0 [PL,Pl,PP,Pz,Pam] 69 Pad),.jump 3448830 1 [Pad,PI,PV,Pa,Pt,Pk,Pb,Paz,PT,Pd,1572511,1642741,PS] []),((n0 [73,PL,PP,PM,Pam] 65 Pad),.tail 5)]
def s660 : Node := (n1 [Pz,PM,Po,PI,Pt] 85 194912)
def p660 : Plan := .tail 5
def s661 : Node := (n1 [PP,Pz,PM,Po,PI] 80 53888)
def p661 : Plan := .next 5 [(Pa,.tail 5),(Pt,.exit),(292367,.jump Pci 1 [Pab,Pb,Pd,Pe,18711487] []),(393143,.jump 63926142 1 [Pab,Pb,Pd,PaA,Pe] []),(Pab,.tail 4),(Pb,.tail 3)]
def s662 : Node := (n1 [PL,PP,Pz,PM,Po,Pa] 90 PaT)
def p662 : Plan := .next 3 [(Pt,.next 5 [(393143,.tail 5),(Pab,.tail 5),(Pb,.tail 2)]),(292367,.tail 3),(393143,.tail 3),(Pab,.tail 2)]
def s663 : Node := (n1 [PL,PP,Pz,PM,Po] 73 16382)
def p663 : Plan := .next 2 [(PI,.exit),(73091,.jump 2903915700 1 [Pa,292363,Pab,Pb,PT,Pd,PS,PU,Pc,Pe,PF,Ph,Pax,Pce,Pp,123085243,210257503,PaW,Paj,Pac,Pah,1166529607,PY,PH] []),(80831,.jump 4194270 1 [Pa,Pt,Pab,Pb,Pd] []),(Pa,.exit),(Pt,.tail 2)]
def s664 : Node := (n1 [PL,PP,Pn,Pz,PM] 72 15608)
def p664 : Plan := .next 4 [(Po,.exit),(PI,.tail 4)]
def s665 : Node := (n1 [PL,Pl,PP,Pn,Pz] 69 9344)
def p665 : Plan := .next 5 [(10103,.tail 3),(PM,.exit),(Po,.tail 5)]
def s666 : Node := (n1 [73,PL,Pl,PP,Pn] 62 PaZ)
def p666 : Plan := .next 8 [(Pz,.exit),(10103,.tail 8),(PM,.tail 5),(Po,.tail 2)]
def s667 : Node := (n0 KW 92 Pf)
def p667 : Plan := .composite
def s668 : Node := (n0 KL 108 Pf)
def p668 : Plan := .composite
def s669 : Node := (n0 Kac 91 Pf)
def p669 : Plan := .composite
def s670 : Node := (n0 KX 90 Pf)
def p670 : Plan := .composite
def s671 : Node := (n0 KH 113 Pf)
def p671 : Plan := .composite
def s672 : Node := (n0 KM 106 Pf)
def p672 : Plan := .composite
def s673 : Node := (n0 [73,PL,Paq,Pl,Pav] 58 6144)
def p673 : Plan := .jump 262110 1 [Pn,Pz,PM,Po,Pam,Pad,PI,PV,Pa,Pi,Pbl,Pk] [((n0 [Paq,Pav,Pz,PM,Po,PV] 90 Pf),.jump 99793050 1 [PbA,Pag,PF] []),((n0 [Paq,Pav,Pz,PM,Po,PI,Pa] 106 Pf),.jump 24952830 1 [PaR,Pc] []),((n0 KW 92 Pf),.exit),((n0 KL 108 Pf),.exit),((n0 Kac 91 Pf),.exit),((n0 [Paq,Pn,Pz,PM,Pam,PV,Pa] 108 Pf),.jump 24952830 1 [Pf,Pab,Pq,Pb,Paz,Pg,Pd,Pu,Pc,Pe] []),((n0 KX 90 Pf),.exit),((n0 KH 113 Pf),.exit),((n0 KM 106 Pf),.exit)]
def s674 : Node := (n1 [73,PL,Paq,Pl,Pn] 60 PaZ)
def p674 : Plan := .next 4 [(9137,.jump 131070 1 [Pz,PM,Po,PI,PV] []),(Pz,.tail 4),(10103,.tail 3),(PM,.tail 2)]
def s675 : Node := (n1 [73,PD,PL,Pl,Pav] 56 6144)
def p675 : Plan := .tail 4
def s676 : Node := (n0 [73,487,PR,2531,Pn] 58 PaZ)
def p676 : Plan := .tail 8
def s677 : Node := (n0 [73,Ps,487,PR,Pav] 54 6144)
def p677 : Plan := .jump 49140 1 [Pn,Pz,15583,Po,Pam] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c0 : validate [] 2 s0 p0=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c1 : validate [] 2 s1 p1=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c2 : validate [] 1 s2 p2=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c3 : validate [] 2 s3 p3=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c4 : validate [s3] 2 s4 p4=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c5 : validate [] 4 s5 p5=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c6 : validate [s5] 2 s6 p6=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c7 : validate [s4,s6] 2 s7 p7=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c8 : validate [] 2 s8 p8=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c9 : validate [s8] 2 s9 p9=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c10 : validate [s7,s9] 2 s10 p10=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c11 : validate [] 3 s11 p11=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c12 : validate [s11] 2 s12 p12=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c13 : validate [s10,s12] 2 s13 p13=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c14 : validate [] 1 s14 p14=true := by decide +kernel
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
theorem c18 : validate [s17] 2 s18 p18=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c19 : validate [s18] 2 s19 p19=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c20 : validate [s19] 2 s20 p20=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c21 : validate [s20] 2 s21 p21=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c22 : validate [] 2 s22 p22=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c23 : validate [s22] 3 s23 p23=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c24 : validate [s13,s21,s23] 2 s24 p24=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c25 : validate [s24] 4 s25 p25=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c26 : validate [] 3 s26 p26=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c27 : validate [s26] 2 s27 p27=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c28 : validate [] 2 s28 p28=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c29 : validate [s27,s28] 2 s29 p29=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c30 : validate [] 1 s30 p30=true := by decide +kernel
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
theorem c34 : validate [s33] 2 s34 p34=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c35 : validate [s34] 2 s35 p35=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c36 : validate [s29,s35] 2 s36 p36=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c37 : validate [] 3 s37 p37=true := by decide +kernel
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
theorem c42 : validate [] 5 s42 p42=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c43 : validate [s42] 2 s43 p43=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c44 : validate [s41,s43] 2 s44 p44=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c45 : validate [s36,s44] 2 s45 p45=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c46 : validate [] 2 s46 p46=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c47 : validate [s46] 4 s47 p47=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c48 : validate [s47] 3 s48 p48=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c49 : validate [s48] 2 s49 p49=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c50 : validate [] 3 s50 p50=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c51 : validate [s50] 2 s51 p51=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c52 : validate [s51] 2 s52 p52=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c53 : validate [s52] 2 s53 p53=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c54 : validate [s53] 2 s54 p54=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c55 : validate [s54] 2 s55 p55=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c56 : validate [s55] 2 s56 p56=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c57 : validate [s49,s56] 2 s57 p57=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c58 : validate [] 3 s58 p58=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c59 : validate [s58] 2 s59 p59=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c60 : validate [s59] 2 s60 p60=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c61 : validate [] 2 s61 p61=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c62 : validate [s60,s61] 2 s62 p62=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c63 : validate [s57,s62] 3 s63 p63=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c64 : validate [s25,s45,s63] 2 s64 p64=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c65 : validate [] 2 s65 p65=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c66 : validate [s65] 2 s66 p66=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c67 : validate [] 2 s67 p67=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c68 : validate [s67] 2 s68 p68=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c69 : validate [s66,s68] 2 s69 p69=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c70 : validate [] 2 s70 p70=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c71 : validate [s70] 2 s71 p71=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c72 : validate [s71] 2 s72 p72=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c73 : validate [s72] 2 s73 p73=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c74 : validate [s69,s73] 2 s74 p74=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c75 : validate [] 2 s75 p75=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c76 : validate [s75] 2 s76 p76=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c77 : validate [s76] 2 s77 p77=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c78 : validate [s77] 2 s78 p78=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c79 : validate [s78] 3 s79 p79=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c80 : validate [s74,s79] 2 s80 p80=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c81 : validate [s80] 2 s81 p81=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c82 : validate [] 1 s82 p82=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c83 : validate [s82] 2 s83 p83=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c84 : validate [s83] 2 s84 p84=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c85 : validate [s84] 3 s85 p85=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c86 : validate [s85] 2 s86 p86=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c87 : validate [s86] 2 s87 p87=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c88 : validate [s87] 2 s88 p88=true := by decide +kernel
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
theorem c92 : validate [] 1 s92 p92=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c93 : validate [s92] 2 s93 p93=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c94 : validate [s93] 2 s94 p94=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c95 : validate [s94] 2 s95 p95=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c96 : validate [s95] 2 s96 p96=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c97 : validate [s96] 2 s97 p97=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c98 : validate [s97] 2 s98 p98=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c99 : validate [s98] 2 s99 p99=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c100 : validate [s81,s91,s99] 2 s100 p100=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c101 : validate [] 2 s101 p101=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c102 : validate [s101] 2 s102 p102=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c103 : validate [s102] 2 s103 p103=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c104 : validate [s103] 3 s104 p104=true := by decide +kernel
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
theorem c108 : validate [s100,s107] 2 s108 p108=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c109 : validate [s108] 2 s109 p109=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c110 : validate [s109] 2 s110 p110=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c111 : validate [s110] 2 s111 p111=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c112 : validate [s64,s111] 6 s112 p112=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c113 : validate [s112] 4 s113 p113=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c114 : validate [s113] 2 s114 p114=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c115 : validate [] 1 s115 p115=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c116 : validate [s115] 2 s116 p116=true := by decide +kernel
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
theorem c121 : validate [s120] 2 s121 p121=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c122 : validate [s121] 2 s122 p122=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c123 : validate [s122] 2 s123 p123=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c124 : validate [s123] 2 s124 p124=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c125 : validate [] 3 s125 p125=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c126 : validate [s125] 4 s126 p126=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c127 : validate [s114,s124,s126] 2 s127 p127=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c128 : validate [] 2 s128 p128=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c129 : validate [s128] 2 s129 p129=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c130 : validate [s129] 2 s130 p130=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c131 : validate [s130] 4 s131 p131=true := by decide +kernel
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
theorem c136 : validate [] 1 s136 p136=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c137 : validate [] 3 s137 p137=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c138 : validate [] 3 s138 p138=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c139 : validate [s138] 3 s139 p139=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c140 : validate [s139] 3 s140 p140=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c141 : validate [s140] 4 s141 p141=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c142 : validate [s141] 2 s142 p142=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c143 : validate [s142] 6 s143 p143=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c144 : validate [] 4 s144 p144=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c145 : validate [s144] 4 s145 p145=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c146 : validate [s145] 2 s146 p146=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c147 : validate [s146] 2 s147 p147=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c148 : validate [s147] 2 s148 p148=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c149 : validate [s143,s148] 2 s149 p149=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c150 : validate [] 1 s150 p150=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c151 : validate [] 5 s151 p151=true := by decide +kernel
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
theorem c155 : validate [s154] 2 s155 p155=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c156 : validate [s155] 5 s156 p156=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c157 : validate [s156] 3 s157 p157=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c158 : validate [] 1 s158 p158=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c159 : validate [s158] 2 s159 p159=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c160 : validate [] 3 s160 p160=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c161 : validate [s160] 2 s161 p161=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c162 : validate [s159,s161] 2 s162 p162=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c163 : validate [] 2 s163 p163=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c164 : validate [s163] 2 s164 p164=true := by decide +kernel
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
theorem c169 : validate [s162,s168] 2 s169 p169=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c170 : validate [] 1 s170 p170=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c171 : validate [s170] 2 s171 p171=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c172 : validate [s171] 2 s172 p172=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c173 : validate [s172] 2 s173 p173=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c174 : validate [s173] 2 s174 p174=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c175 : validate [s169,s174] 2 s175 p175=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c176 : validate [s175] 3 s176 p176=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c177 : validate [s176] 3 s177 p177=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c178 : validate [] 2 s178 p178=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c179 : validate [s178] 2 s179 p179=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c180 : validate [s179] 2 s180 p180=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c181 : validate [s180] 2 s181 p181=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c182 : validate [] 2 s182 p182=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c183 : validate [s182] 2 s183 p183=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c184 : validate [s183] 2 s184 p184=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c185 : validate [] 2 s185 p185=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c186 : validate [s184,s185] 2 s186 p186=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c187 : validate [s181,s186] 2 s187 p187=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c188 : validate [] 4 s188 p188=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c189 : validate [s188] 2 s189 p189=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c190 : validate [s187,s189] 2 s190 p190=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c191 : validate [s190] 2 s191 p191=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c192 : validate [s191] 2 s192 p192=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c193 : validate [] 1 s193 p193=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c194 : validate [s193] 2 s194 p194=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c195 : validate [s194] 2 s195 p195=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c196 : validate [s195] 2 s196 p196=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c197 : validate [] 3 s197 p197=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c198 : validate [s197] 2 s198 p198=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c199 : validate [s196,s198] 5 s199 p199=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c200 : validate [] 4 s200 p200=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c201 : validate [s200] 2 s201 p201=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c202 : validate [s199,s201] 2 s202 p202=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c203 : validate [s202] 2 s203 p203=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c204 : validate [] 5 s204 p204=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c205 : validate [s203,s204] 2 s205 p205=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c206 : validate [s177,s192,s205] 2 s206 p206=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c207 : validate [] 4 s207 p207=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c208 : validate [s207] 2 s208 p208=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c209 : validate [s208] 2 s209 p209=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c210 : validate [] 3 s210 p210=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c211 : validate [s210] 2 s211 p211=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c212 : validate [s209,s211] 2 s212 p212=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c213 : validate [s212] 2 s213 p213=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c214 : validate [s213] 2 s214 p214=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c215 : validate [] 3 s215 p215=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c216 : validate [s215] 2 s216 p216=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c217 : validate [] 3 s217 p217=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c218 : validate [s216,s217] 3 s218 p218=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c219 : validate [s214,s218] 2 s219 p219=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c220 : validate [] 2 s220 p220=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c221 : validate [s220] 3 s221 p221=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c222 : validate [s221] 2 s222 p222=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c223 : validate [] 4 s223 p223=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c224 : validate [s223] 2 s224 p224=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c225 : validate [s219,s222,s224] 2 s225 p225=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c226 : validate [s225] 2 s226 p226=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c227 : validate [s206,s226] 3 s227 p227=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c228 : validate [] 1 s228 p228=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c229 : validate [] 4 s229 p229=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c230 : validate [] 1 s230 p230=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c231 : validate [] 2 s231 p231=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c232 : validate [] 4 s232 p232=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c233 : validate [s232] 2 s233 p233=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c234 : validate [] 2 s234 p234=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c235 : validate [s234] 2 s235 p235=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c236 : validate [s233,s235] 2 s236 p236=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c237 : validate [] 2 s237 p237=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c238 : validate [s237] 2 s238 p238=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c239 : validate [s236,s238] 2 s239 p239=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c240 : validate [s239] 2 s240 p240=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c241 : validate [s240] 2 s241 p241=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c242 : validate [] 2 s242 p242=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c243 : validate [s242] 2 s243 p243=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c244 : validate [s243] 2 s244 p244=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c245 : validate [s244] 2 s245 p245=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c246 : validate [s245] 2 s246 p246=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c247 : validate [s246] 2 s247 p247=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c248 : validate [s247] 2 s248 p248=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c249 : validate [s248] 2 s249 p249=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c250 : validate [s249] 2 s250 p250=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c251 : validate [] 4 s251 p251=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c252 : validate [s251] 2 s252 p252=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c253 : validate [s241,s250,s252] 2 s253 p253=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c254 : validate [] 4 s254 p254=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c255 : validate [s254] 2 s255 p255=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c256 : validate [s255] 2 s256 p256=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c257 : validate [s256] 2 s257 p257=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c258 : validate [s253,s257] 2 s258 p258=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c259 : validate [] 3 s259 p259=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c260 : validate [s259] 2 s260 p260=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c261 : validate [s260] 2 s261 p261=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c262 : validate [s258,s261] 3 s262 p262=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c263 : validate [] 1 s263 p263=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c264 : validate [s263] 2 s264 p264=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c265 : validate [] 2 s265 p265=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c266 : validate [s264,s265] 2 s266 p266=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c267 : validate [s266] 2 s267 p267=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c268 : validate [s267] 2 s268 p268=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c269 : validate [] 3 s269 p269=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c270 : validate [s269] 2 s270 p270=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c271 : validate [s268,s270] 2 s271 p271=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c272 : validate [s271] 2 s272 p272=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c273 : validate [s272] 5 s273 p273=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c274 : validate [] 2 s274 p274=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c275 : validate [s274] 2 s275 p275=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c276 : validate [s275] 2 s276 p276=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c277 : validate [] 5 s277 p277=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c278 : validate [s277] 2 s278 p278=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c279 : validate [s276,s278] 2 s279 p279=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c280 : validate [s279] 2 s280 p280=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c281 : validate [s280] 5 s281 p281=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c282 : validate [s281] 2 s282 p282=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c283 : validate [s282] 3 s283 p283=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c284 : validate [s262,s273,s283] 2 s284 p284=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c285 : validate [] 1 s285 p285=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c286 : validate [] 1 s286 p286=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c287 : validate [s285,s286] 2 s287 p287=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c288 : validate [s287] 2 s288 p288=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c289 : validate [s288] 2 s289 p289=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c290 : validate [s289] 2 s290 p290=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c291 : validate [s290] 2 s291 p291=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c292 : validate [] 2 s292 p292=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c293 : validate [s291,s292] 2 s293 p293=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c294 : validate [s293] 2 s294 p294=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c295 : validate [] 3 s295 p295=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c296 : validate [s295] 2 s296 p296=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c297 : validate [s296] 2 s297 p297=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c298 : validate [s294,s297] 2 s298 p298=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c299 : validate [] 4 s299 p299=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c300 : validate [s299] 2 s300 p300=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c301 : validate [] 2 s301 p301=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c302 : validate [s300,s301] 2 s302 p302=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c303 : validate [] 2 s303 p303=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c304 : validate [s303] 2 s304 p304=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c305 : validate [s304] 2 s305 p305=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c306 : validate [s305] 2 s306 p306=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c307 : validate [s302,s306] 2 s307 p307=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c308 : validate [s298,s307] 2 s308 p308=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c309 : validate [s308] 2 s309 p309=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c310 : validate [] 2 s310 p310=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c311 : validate [s310] 2 s311 p311=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c312 : validate [s311] 2 s312 p312=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c313 : validate [s312] 2 s313 p313=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c314 : validate [] 2 s314 p314=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c315 : validate [s313,s314] 2 s315 p315=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c316 : validate [s315] 2 s316 p316=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c317 : validate [s316] 2 s317 p317=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c318 : validate [] 3 s318 p318=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c319 : validate [s318] 3 s319 p319=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c320 : validate [s317,s319] 2 s320 p320=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c321 : validate [s309,s320] 3 s321 p321=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c322 : validate [] 2 s322 p322=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c323 : validate [s322] 2 s323 p323=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c324 : validate [s323] 3 s324 p324=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c325 : validate [] 3 s325 p325=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c326 : validate [s325] 2 s326 p326=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c327 : validate [s326] 2 s327 p327=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c328 : validate [s324,s327] 2 s328 p328=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c329 : validate [] 1 s329 p329=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c330 : validate [s329] 2 s330 p330=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c331 : validate [] 1 s331 p331=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c332 : validate [s330,s331] 2 s332 p332=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c333 : validate [] 1 s333 p333=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c334 : validate [s332,s333] 2 s334 p334=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c335 : validate [s334] 2 s335 p335=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c336 : validate [s328,s335] 2 s336 p336=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c337 : validate [s336] 2 s337 p337=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c338 : validate [] 2 s338 p338=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c339 : validate [s338] 2 s339 p339=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c340 : validate [s339] 2 s340 p340=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c341 : validate [s340] 2 s341 p341=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c342 : validate [s341] 2 s342 p342=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c343 : validate [s342] 3 s343 p343=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c344 : validate [s337,s343] 2 s344 p344=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c345 : validate [] 3 s345 p345=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c346 : validate [s344,s345] 2 s346 p346=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c347 : validate [] 2 s347 p347=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c348 : validate [s347] 2 s348 p348=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c349 : validate [s348] 2 s349 p349=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c350 : validate [] 2 s350 p350=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c351 : validate [s350] 2 s351 p351=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c352 : validate [s351] 2 s352 p352=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c353 : validate [s349,s352] 2 s353 p353=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c354 : validate [s353] 2 s354 p354=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c355 : validate [] 1 s355 p355=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c356 : validate [] 2 s356 p356=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c357 : validate [s355,s356] 2 s357 p357=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c358 : validate [s357] 2 s358 p358=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c359 : validate [] 2 s359 p359=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c360 : validate [s354,s358,s359] 2 s360 p360=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c361 : validate [] 2 s361 p361=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c362 : validate [s361] 2 s362 p362=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c363 : validate [s362] 2 s363 p363=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c364 : validate [] 1 s364 p364=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c365 : validate [s364] 2 s365 p365=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c366 : validate [s365] 2 s366 p366=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c367 : validate [s363,s366] 2 s367 p367=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c368 : validate [] 1 s368 p368=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c369 : validate [s368] 2 s369 p369=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c370 : validate [s369] 2 s370 p370=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c371 : validate [s370] 2 s371 p371=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c372 : validate [s371] 2 s372 p372=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c373 : validate [s367,s372] 2 s373 p373=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c374 : validate [s321,s346,s360,s373] 4 s374 p374=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c375 : validate [] 1 s375 p375=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c376 : validate [s375] 2 s376 p376=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c377 : validate [s376] 2 s377 p377=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c378 : validate [s377] 2 s378 p378=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c379 : validate [s378] 2 s379 p379=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c380 : validate [s379] 2 s380 p380=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c381 : validate [s380] 2 s381 p381=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c382 : validate [s381] 2 s382 p382=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c383 : validate [s382] 2 s383 p383=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c384 : validate [] 3 s384 p384=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c385 : validate [s384] 2 s385 p385=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c386 : validate [s383,s385] 2 s386 p386=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c387 : validate [] 2 s387 p387=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c388 : validate [s387] 2 s388 p388=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c389 : validate [] 1 s389 p389=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c390 : validate [] 3 s390 p390=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c391 : validate [s388,s389,s390] 2 s391 p391=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c392 : validate [] 2 s392 p392=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c393 : validate [] 3 s393 p393=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c394 : validate [s374,s386,s391,s392,s393] 2 s394 p394=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c395 : validate [] 3 s395 p395=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c396 : validate [s395] 2 s396 p396=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c397 : validate [] 2 s397 p397=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c398 : validate [s396,s397] 2 s398 p398=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c399 : validate [s394,s398] 4 s399 p399=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c400 : validate [] 4 s400 p400=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c401 : validate [s400] 3 s401 p401=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c402 : validate [s401] 2 s402 p402=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c403 : validate [] 3 s403 p403=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c404 : validate [s402,s403] 2 s404 p404=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c405 : validate [s404] 2 s405 p405=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c406 : validate [s405] 2 s406 p406=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c407 : validate [] 7 s407 p407=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c408 : validate [s407] 2 s408 p408=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c409 : validate [] 2 s409 p409=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c410 : validate [] 1 s410 p410=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c411 : validate [] 1 s411 p411=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c412 : validate [] 1 s412 p412=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c413 : validate [] 4 s413 p413=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c414 : validate [] 6 s414 p414=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c415 : validate [] 1 s415 p415=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c416 : validate [] 1 s416 p416=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c417 : validate [] 1 s417 p417=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c418 : validate [] 1 s418 p418=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c419 : validate [] 1 s419 p419=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c420 : validate [] 1 s420 p420=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c421 : validate [s420] 2 s421 p421=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c422 : validate [s421] 2 s422 p422=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c423 : validate [s422] 2 s423 p423=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c424 : validate [] 2 s424 p424=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c425 : validate [] 2 s425 p425=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c426 : validate [s423,s424,s425] 2 s426 p426=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c427 : validate [s426] 2 s427 p427=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c428 : validate [] 2 s428 p428=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c429 : validate [s428] 2 s429 p429=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c430 : validate [] 1 s430 p430=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c431 : validate [s429,s430] 2 s431 p431=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c432 : validate [s431] 2 s432 p432=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c433 : validate [] 2 s433 p433=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c434 : validate [s433] 2 s434 p434=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c435 : validate [s434] 2 s435 p435=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c436 : validate [] 2 s436 p436=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c437 : validate [s436] 2 s437 p437=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c438 : validate [s437] 2 s438 p438=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c439 : validate [s427,s432,s435,s438] 2 s439 p439=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c440 : validate [] 2 s440 p440=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c441 : validate [s440] 2 s441 p441=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c442 : validate [] 2 s442 p442=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c443 : validate [s441,s442] 2 s443 p443=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c444 : validate [s443] 2 s444 p444=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c445 : validate [] 1 s445 p445=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c446 : validate [s445] 2 s446 p446=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c447 : validate [s446] 2 s447 p447=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c448 : validate [s444,s447] 2 s448 p448=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c449 : validate [s439,s448] 2 s449 p449=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c450 : validate [] 2 s450 p450=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c451 : validate [s450] 2 s451 p451=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c452 : validate [s449,s451] 2 s452 p452=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c453 : validate [] 2 s453 p453=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c454 : validate [s452,s453] 2 s454 p454=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c455 : validate [] 3 s455 p455=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c456 : validate [s454,s455] 3 s456 p456=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c457 : validate [] 2 s457 p457=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c458 : validate [] 2 s458 p458=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c459 : validate [s458] 2 s459 p459=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c460 : validate [] 1 s460 p460=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c461 : validate [s460] 2 s461 p461=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c462 : validate [s459,s461] 2 s462 p462=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c463 : validate [] 1 s463 p463=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c464 : validate [s463] 2 s464 p464=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c465 : validate [s462,s464] 2 s465 p465=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c466 : validate [s465] 2 s466 p466=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c467 : validate [] 2 s467 p467=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c468 : validate [s467] 2 s468 p468=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c469 : validate [s468] 2 s469 p469=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c470 : validate [s469] 3 s470 p470=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c471 : validate [] 2 s471 p471=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c472 : validate [s466,s470,s471] 2 s472 p472=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c473 : validate [] 2 s473 p473=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c474 : validate [s472,s473] 2 s474 p474=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c475 : validate [] 2 s475 p475=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c476 : validate [s475] 2 s476 p476=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c477 : validate [s476] 2 s477 p477=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c478 : validate [s477] 2 s478 p478=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c479 : validate [s474,s478] 3 s479 p479=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c480 : validate [] 3 s480 p480=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c481 : validate [s480] 2 s481 p481=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c482 : validate [s481] 2 s482 p482=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c483 : validate [s482] 2 s483 p483=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c484 : validate [s483] 2 s484 p484=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c485 : validate [s484] 2 s485 p485=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c486 : validate [] 4 s486 p486=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c487 : validate [s485,s486] 2 s487 p487=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c488 : validate [] 1 s488 p488=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c489 : validate [s488] 2 s489 p489=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c490 : validate [] 3 s490 p490=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c491 : validate [s489,s490] 2 s491 p491=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c492 : validate [s491] 2 s492 p492=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c493 : validate [s492] 3 s493 p493=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c494 : validate [s479,s487,s493] 2 s494 p494=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c495 : validate [] 1 s495 p495=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c496 : validate [] 1 s496 p496=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c497 : validate [s495,s496] 2 s497 p497=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c498 : validate [] 1 s498 p498=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c499 : validate [] 1 s499 p499=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c500 : validate [] 1 s500 p500=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c501 : validate [] 1 s501 p501=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c502 : validate [s497,s498,s499,s500,s501] 2 s502 p502=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c503 : validate [] 2 s503 p503=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c504 : validate [s502,s503] 2 s504 p504=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c505 : validate [s504] 2 s505 p505=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c506 : validate [] 2 s506 p506=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c507 : validate [s506] 2 s507 p507=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c508 : validate [s505,s507] 4 s508 p508=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c509 : validate [s508] 3 s509 p509=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c510 : validate [] 4 s510 p510=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c511 : validate [s509,s510] 3 s511 p511=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c512 : validate [] 4 s512 p512=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c513 : validate [s511,s512] 2 s513 p513=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c514 : validate [] 3 s514 p514=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c515 : validate [s494,s513,s514] 2 s515 p515=true := by decide +kernel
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
theorem c519 : validate [] 2 s519 p519=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c520 : validate [s518,s519] 2 s520 p520=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c521 : validate [s520] 2 s521 p521=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c522 : validate [s521] 2 s522 p522=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c523 : validate [s522] 2 s523 p523=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c524 : validate [s523] 2 s524 p524=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c525 : validate [] 2 s525 p525=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c526 : validate [s525] 2 s526 p526=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c527 : validate [s526] 2 s527 p527=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c528 : validate [s527] 2 s528 p528=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c529 : validate [] 4 s529 p529=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c530 : validate [s524,s528,s529] 3 s530 p530=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c531 : validate [] 3 s531 p531=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c532 : validate [s531] 3 s532 p532=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c533 : validate [] 2 s533 p533=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c534 : validate [s533] 2 s534 p534=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c535 : validate [s530,s532,s534] 2 s535 p535=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c536 : validate [] 2 s536 p536=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c537 : validate [s536] 3 s537 p537=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c538 : validate [s537] 2 s538 p538=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c539 : validate [s515,s535,s538] 2 s539 p539=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c540 : validate [] 1 s540 p540=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c541 : validate [] 1 s541 p541=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c542 : validate [s541] 2 s542 p542=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c543 : validate [s542] 2 s543 p543=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c544 : validate [s543] 2 s544 p544=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c545 : validate [] 3 s545 p545=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c546 : validate [s545] 2 s546 p546=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c547 : validate [s546] 2 s547 p547=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c548 : validate [] 3 s548 p548=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c549 : validate [s544,s547,s548] 4 s549 p549=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c550 : validate [s549] 2 s550 p550=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c551 : validate [] 1 s551 p551=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c552 : validate [s551] 2 s552 p552=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c553 : validate [s552] 2 s553 p553=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c554 : validate [] 3 s554 p554=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c555 : validate [s553,s554] 2 s555 p555=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c556 : validate [s555] 3 s556 p556=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c557 : validate [] 3 s557 p557=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c558 : validate [s557] 2 s558 p558=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c559 : validate [s558] 2 s559 p559=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c560 : validate [s550,s556,s559] 2 s560 p560=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c561 : validate [] 4 s561 p561=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c562 : validate [s560,s561] 2 s562 p562=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c563 : validate [] 2 s563 p563=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c564 : validate [s562,s563] 3 s564 p564=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c565 : validate [] 1 s565 p565=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c566 : validate [s565] 2 s566 p566=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c567 : validate [s566] 2 s567 p567=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c568 : validate [s567] 2 s568 p568=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c569 : validate [s568] 2 s569 p569=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c570 : validate [] 1 s570 p570=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c571 : validate [s570] 2 s571 p571=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c572 : validate [s569,s571] 2 s572 p572=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c573 : validate [] 2 s573 p573=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c574 : validate [s573] 2 s574 p574=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c575 : validate [s574] 2 s575 p575=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c576 : validate [] 2 s576 p576=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c577 : validate [s576] 2 s577 p577=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c578 : validate [] 2 s578 p578=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c579 : validate [s578] 2 s579 p579=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c580 : validate [s572,s575,s577,s579] 2 s580 p580=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c581 : validate [s580] 2 s581 p581=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c582 : validate [s581] 2 s582 p582=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c583 : validate [s582] 3 s583 p583=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c584 : validate [s564,s583] 2 s584 p584=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c585 : validate [s584] 2 s585 p585=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c586 : validate [] 2 s586 p586=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c587 : validate [] 1 s587 p587=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c588 : validate [] 1 s588 p588=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c589 : validate [] 3 s589 p589=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c590 : validate [] 7 s590 p590=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c591 : validate [s590] 2 s591 p591=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c592 : validate [] 1 s592 p592=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c593 : validate [] 1 s593 p593=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c594 : validate [s592,s593] 2 s594 p594=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c595 : validate [] 1 s595 p595=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c596 : validate [] 2 s596 p596=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c597 : validate [s594,s595,s596] 2 s597 p597=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c598 : validate [] 1 s598 p598=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c599 : validate [s598] 2 s599 p599=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c600 : validate [] 1 s600 p600=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c601 : validate [s597,s599,s600] 2 s601 p601=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c602 : validate [] 2 s602 p602=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c603 : validate [] 1 s603 p603=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c604 : validate [s601,s602,s603] 2 s604 p604=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c605 : validate [] 1 s605 p605=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c606 : validate [] 1 s606 p606=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c607 : validate [] 1 s607 p607=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c608 : validate [] 1 s608 p608=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c609 : validate [] 1 s609 p609=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c610 : validate [] 1 s610 p610=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c611 : validate [s605,s606,s607,s608,s609,s610] 2 s611 p611=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c612 : validate [] 1 s612 p612=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c613 : validate [] 1 s613 p613=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c614 : validate [s611,s612,s613] 2 s614 p614=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c615 : validate [] 1 s615 p615=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c616 : validate [] 1 s616 p616=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c617 : validate [] 1 s617 p617=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c618 : validate [s615,s616,s617] 2 s618 p618=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c619 : validate [] 1 s619 p619=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c620 : validate [] 2 s620 p620=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c621 : validate [s614,s618,s619,s620] 3 s621 p621=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c622 : validate [] 3 s622 p622=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c623 : validate [s622] 3 s623 p623=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c624 : validate [s623] 2 s624 p624=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c625 : validate [] 1 s625 p625=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c626 : validate [] 2 s626 p626=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c627 : validate [s604,s621,s624,s625,s626] 3 s627 p627=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c628 : validate [] 3 s628 p628=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c629 : validate [] 1 s629 p629=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c630 : validate [] 4 s630 p630=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c631 : validate [] 1 s631 p631=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c632 : validate [] 1 s632 p632=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c633 : validate [] 1 s633 p633=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c634 : validate [] 1 s634 p634=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c635 : validate [] 1 s635 p635=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c636 : validate [] 1 s636 p636=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c637 : validate [s631,s632,s633,s634,s635,s636] 2 s637 p637=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c638 : validate [] 1 s638 p638=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c639 : validate [] 1 s639 p639=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c640 : validate [s638,s639] 2 s640 p640=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c641 : validate [] 2 s641 p641=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c642 : validate [s640,s641] 2 s642 p642=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c643 : validate [] 2 s643 p643=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c644 : validate [] 1 s644 p644=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c645 : validate [] 1 s645 p645=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c646 : validate [] 1 s646 p646=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c647 : validate [s642,s643,s644,s645,s646] 2 s647 p647=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c648 : validate [] 1 s648 p648=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c649 : validate [] 1 s649 p649=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c650 : validate [] 1 s650 p650=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c651 : validate [] 1 s651 p651=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c652 : validate [] 1 s652 p652=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c653 : validate [] 1 s653 p653=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c654 : validate [] 1 s654 p654=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c655 : validate [] 1 s655 p655=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c656 : validate [] 1 s656 p656=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c657 : validate [] 1 s657 p657=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c658 : validate [s648,s649,s650,s651,s652,s653,s654,s655,s656,s657] 2 s658 p658=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c659 : validate [s637,s647,s658] 2 s659 p659=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c660 : validate [] 1 s660 p660=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c661 : validate [s660] 2 s661 p661=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c662 : validate [] 3 s662 p662=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c663 : validate [s661,s662] 2 s663 p663=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c664 : validate [s663] 2 s664 p664=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c665 : validate [s664] 2 s665 p665=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c666 : validate [s665] 2 s666 p666=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c667 : validate [] 1 s667 p667=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c668 : validate [] 1 s668 p668=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c669 : validate [] 1 s669 p669=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c670 : validate [] 1 s670 p670=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c671 : validate [] 1 s671 p671=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c672 : validate [] 1 s672 p672=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c673 : validate [s667,s668,s669,s670,s671,s672] 2 s673 p673=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c674 : validate [] 2 s674 p674=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c675 : validate [] 1 s675 p675=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c676 : validate [] 1 s676 p676=true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem c677 : validate [] 1 s677 p677=true := by decide +kernel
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
theorem x1 : Dead s1 := closePlan 2 p1 knownNil c1
theorem x2 : Dead s2 := closePlan 1 p2 knownNil c2
theorem x3 : Dead s3 := closePlan 2 p3 knownNil c3
theorem x4 : Dead s4 := closePlan 2 p4 (prepend x3 knownNil) c4
theorem x5 : Dead s5 := closePlan 4 p5 knownNil c5
theorem x6 : Dead s6 := closePlan 2 p6 (prepend x5 knownNil) c6
theorem x7 : Dead s7 := closePlan 2 p7 (prepend x4 (prepend x6 knownNil)) c7
theorem x8 : Dead s8 := closePlan 2 p8 knownNil c8
theorem x9 : Dead s9 := closePlan 2 p9 (prepend x8 knownNil) c9
theorem x10 : Dead s10 := closePlan 2 p10 (prepend x7 (prepend x9 knownNil)) c10
theorem x11 : Dead s11 := closePlan 3 p11 knownNil c11
theorem x12 : Dead s12 := closePlan 2 p12 (prepend x11 knownNil) c12
theorem x13 : Dead s13 := closePlan 2 p13 (prepend x10 (prepend x12 knownNil)) c13
theorem x14 : Dead s14 := closePlan 1 p14 knownNil c14
theorem x15 : Dead s15 := closePlan 2 p15 (prepend x14 knownNil) c15
theorem x16 : Dead s16 := closePlan 2 p16 (prepend x15 knownNil) c16
theorem x17 : Dead s17 := closePlan 2 p17 (prepend x16 knownNil) c17
theorem x18 : Dead s18 := closePlan 2 p18 (prepend x17 knownNil) c18
theorem x19 : Dead s19 := closePlan 2 p19 (prepend x18 knownNil) c19
theorem x20 : Dead s20 := closePlan 2 p20 (prepend x19 knownNil) c20
theorem x21 : Dead s21 := closePlan 2 p21 (prepend x20 knownNil) c21
theorem x22 : Dead s22 := closePlan 2 p22 knownNil c22
theorem x23 : Dead s23 := closePlan 3 p23 (prepend x22 knownNil) c23
theorem x24 : Dead s24 := closePlan 2 p24 (prepend x13 (prepend x21 (prepend x23 knownNil))) c24
theorem x25 : Dead s25 := closePlan 4 p25 (prepend x24 knownNil) c25
theorem x26 : Dead s26 := closePlan 3 p26 knownNil c26
theorem x27 : Dead s27 := closePlan 2 p27 (prepend x26 knownNil) c27
theorem x28 : Dead s28 := closePlan 2 p28 knownNil c28
theorem x29 : Dead s29 := closePlan 2 p29 (prepend x27 (prepend x28 knownNil)) c29
theorem x30 : Dead s30 := closePlan 1 p30 knownNil c30
theorem x31 : Dead s31 := closePlan 2 p31 (prepend x30 knownNil) c31
theorem x32 : Dead s32 := closePlan 2 p32 (prepend x31 knownNil) c32
theorem x33 : Dead s33 := closePlan 2 p33 (prepend x32 knownNil) c33
theorem x34 : Dead s34 := closePlan 2 p34 (prepend x33 knownNil) c34
theorem x35 : Dead s35 := closePlan 2 p35 (prepend x34 knownNil) c35
theorem x36 : Dead s36 := closePlan 2 p36 (prepend x29 (prepend x35 knownNil)) c36
theorem x37 : Dead s37 := closePlan 3 p37 knownNil c37
theorem x38 : Dead s38 := closePlan 2 p38 (prepend x37 knownNil) c38
theorem x39 : Dead s39 := closePlan 2 p39 (prepend x38 knownNil) c39
theorem x40 : Dead s40 := closePlan 2 p40 (prepend x39 knownNil) c40
theorem x41 : Dead s41 := closePlan 2 p41 (prepend x40 knownNil) c41
theorem x42 : Dead s42 := closePlan 5 p42 knownNil c42
theorem x43 : Dead s43 := closePlan 2 p43 (prepend x42 knownNil) c43
theorem x44 : Dead s44 := closePlan 2 p44 (prepend x41 (prepend x43 knownNil)) c44
theorem x45 : Dead s45 := closePlan 2 p45 (prepend x36 (prepend x44 knownNil)) c45
theorem x46 : Dead s46 := closePlan 2 p46 knownNil c46
theorem x47 : Dead s47 := closePlan 4 p47 (prepend x46 knownNil) c47
theorem x48 : Dead s48 := closePlan 3 p48 (prepend x47 knownNil) c48
theorem x49 : Dead s49 := closePlan 2 p49 (prepend x48 knownNil) c49
theorem x50 : Dead s50 := closePlan 3 p50 knownNil c50
theorem x51 : Dead s51 := closePlan 2 p51 (prepend x50 knownNil) c51
theorem x52 : Dead s52 := closePlan 2 p52 (prepend x51 knownNil) c52
theorem x53 : Dead s53 := closePlan 2 p53 (prepend x52 knownNil) c53
theorem x54 : Dead s54 := closePlan 2 p54 (prepend x53 knownNil) c54
theorem x55 : Dead s55 := closePlan 2 p55 (prepend x54 knownNil) c55
theorem x56 : Dead s56 := closePlan 2 p56 (prepend x55 knownNil) c56
theorem x57 : Dead s57 := closePlan 2 p57 (prepend x49 (prepend x56 knownNil)) c57
theorem x58 : Dead s58 := closePlan 3 p58 knownNil c58
theorem x59 : Dead s59 := closePlan 2 p59 (prepend x58 knownNil) c59
theorem x60 : Dead s60 := closePlan 2 p60 (prepend x59 knownNil) c60
theorem x61 : Dead s61 := closePlan 2 p61 knownNil c61
theorem x62 : Dead s62 := closePlan 2 p62 (prepend x60 (prepend x61 knownNil)) c62
theorem x63 : Dead s63 := closePlan 3 p63 (prepend x57 (prepend x62 knownNil)) c63
theorem x64 : Dead s64 := closePlan 2 p64 (prepend x25 (prepend x45 (prepend x63 knownNil))) c64
theorem x65 : Dead s65 := closePlan 2 p65 knownNil c65
theorem x66 : Dead s66 := closePlan 2 p66 (prepend x65 knownNil) c66
theorem x67 : Dead s67 := closePlan 2 p67 knownNil c67
theorem x68 : Dead s68 := closePlan 2 p68 (prepend x67 knownNil) c68
theorem x69 : Dead s69 := closePlan 2 p69 (prepend x66 (prepend x68 knownNil)) c69
theorem x70 : Dead s70 := closePlan 2 p70 knownNil c70
theorem x71 : Dead s71 := closePlan 2 p71 (prepend x70 knownNil) c71
theorem x72 : Dead s72 := closePlan 2 p72 (prepend x71 knownNil) c72
theorem x73 : Dead s73 := closePlan 2 p73 (prepend x72 knownNil) c73
theorem x74 : Dead s74 := closePlan 2 p74 (prepend x69 (prepend x73 knownNil)) c74
theorem x75 : Dead s75 := closePlan 2 p75 knownNil c75
theorem x76 : Dead s76 := closePlan 2 p76 (prepend x75 knownNil) c76
theorem x77 : Dead s77 := closePlan 2 p77 (prepend x76 knownNil) c77
theorem x78 : Dead s78 := closePlan 2 p78 (prepend x77 knownNil) c78
theorem x79 : Dead s79 := closePlan 3 p79 (prepend x78 knownNil) c79
theorem x80 : Dead s80 := closePlan 2 p80 (prepend x74 (prepend x79 knownNil)) c80
theorem x81 : Dead s81 := closePlan 2 p81 (prepend x80 knownNil) c81
theorem x82 : Dead s82 := closePlan 1 p82 knownNil c82
theorem x83 : Dead s83 := closePlan 2 p83 (prepend x82 knownNil) c83
theorem x84 : Dead s84 := closePlan 2 p84 (prepend x83 knownNil) c84
theorem x85 : Dead s85 := closePlan 3 p85 (prepend x84 knownNil) c85
theorem x86 : Dead s86 := closePlan 2 p86 (prepend x85 knownNil) c86
theorem x87 : Dead s87 := closePlan 2 p87 (prepend x86 knownNil) c87
theorem x88 : Dead s88 := closePlan 2 p88 (prepend x87 knownNil) c88
theorem x89 : Dead s89 := closePlan 2 p89 (prepend x88 knownNil) c89
theorem x90 : Dead s90 := closePlan 2 p90 (prepend x89 knownNil) c90
theorem x91 : Dead s91 := closePlan 2 p91 (prepend x90 knownNil) c91
theorem x92 : Dead s92 := closePlan 1 p92 knownNil c92
theorem x93 : Dead s93 := closePlan 2 p93 (prepend x92 knownNil) c93
theorem x94 : Dead s94 := closePlan 2 p94 (prepend x93 knownNil) c94
theorem x95 : Dead s95 := closePlan 2 p95 (prepend x94 knownNil) c95
theorem x96 : Dead s96 := closePlan 2 p96 (prepend x95 knownNil) c96
theorem x97 : Dead s97 := closePlan 2 p97 (prepend x96 knownNil) c97
theorem x98 : Dead s98 := closePlan 2 p98 (prepend x97 knownNil) c98
theorem x99 : Dead s99 := closePlan 2 p99 (prepend x98 knownNil) c99
theorem x100 : Dead s100 := closePlan 2 p100 (prepend x81 (prepend x91 (prepend x99 knownNil))) c100
theorem x101 : Dead s101 := closePlan 2 p101 knownNil c101
theorem x102 : Dead s102 := closePlan 2 p102 (prepend x101 knownNil) c102
theorem x103 : Dead s103 := closePlan 2 p103 (prepend x102 knownNil) c103
theorem x104 : Dead s104 := closePlan 3 p104 (prepend x103 knownNil) c104
theorem x105 : Dead s105 := closePlan 2 p105 (prepend x104 knownNil) c105
theorem x106 : Dead s106 := closePlan 2 p106 (prepend x105 knownNil) c106
theorem x107 : Dead s107 := closePlan 2 p107 (prepend x106 knownNil) c107
theorem x108 : Dead s108 := closePlan 2 p108 (prepend x100 (prepend x107 knownNil)) c108
theorem x109 : Dead s109 := closePlan 2 p109 (prepend x108 knownNil) c109
theorem x110 : Dead s110 := closePlan 2 p110 (prepend x109 knownNil) c110
theorem x111 : Dead s111 := closePlan 2 p111 (prepend x110 knownNil) c111
theorem x112 : Dead s112 := closePlan 6 p112 (prepend x64 (prepend x111 knownNil)) c112
theorem x113 : Dead s113 := closePlan 4 p113 (prepend x112 knownNil) c113
theorem x114 : Dead s114 := closePlan 2 p114 (prepend x113 knownNil) c114
theorem x115 : Dead s115 := closePlan 1 p115 knownNil c115
theorem x116 : Dead s116 := closePlan 2 p116 (prepend x115 knownNil) c116
theorem x117 : Dead s117 := closePlan 2 p117 (prepend x116 knownNil) c117
theorem x118 : Dead s118 := closePlan 2 p118 (prepend x117 knownNil) c118
theorem x119 : Dead s119 := closePlan 2 p119 (prepend x118 knownNil) c119
theorem x120 : Dead s120 := closePlan 2 p120 (prepend x119 knownNil) c120
theorem x121 : Dead s121 := closePlan 2 p121 (prepend x120 knownNil) c121
theorem x122 : Dead s122 := closePlan 2 p122 (prepend x121 knownNil) c122
theorem x123 : Dead s123 := closePlan 2 p123 (prepend x122 knownNil) c123
theorem x124 : Dead s124 := closePlan 2 p124 (prepend x123 knownNil) c124
theorem x125 : Dead s125 := closePlan 3 p125 knownNil c125
theorem x126 : Dead s126 := closePlan 4 p126 (prepend x125 knownNil) c126
theorem x127 : Dead s127 := closePlan 2 p127 (prepend x114 (prepend x124 (prepend x126 knownNil))) c127
theorem x128 : Dead s128 := closePlan 2 p128 knownNil c128
theorem x129 : Dead s129 := closePlan 2 p129 (prepend x128 knownNil) c129
theorem x130 : Dead s130 := closePlan 2 p130 (prepend x129 knownNil) c130
theorem x131 : Dead s131 := closePlan 4 p131 (prepend x130 knownNil) c131
theorem x132 : Dead s132 := closePlan 2 p132 (prepend x131 knownNil) c132
theorem x133 : Dead s133 := closePlan 2 p133 (prepend x132 knownNil) c133
theorem x134 : Dead s134 := closePlan 2 p134 (prepend x133 knownNil) c134
theorem x135 : Dead s135 := closePlan 2 p135 (prepend x134 knownNil) c135
theorem x136 : Dead s136 := closePlan 1 p136 knownNil c136
theorem x137 : Dead s137 := closePlan 3 p137 knownNil c137
theorem x138 : Dead s138 := closePlan 3 p138 knownNil c138
theorem x139 : Dead s139 := closePlan 3 p139 (prepend x138 knownNil) c139
theorem x140 : Dead s140 := closePlan 3 p140 (prepend x139 knownNil) c140
theorem x141 : Dead s141 := closePlan 4 p141 (prepend x140 knownNil) c141
theorem x142 : Dead s142 := closePlan 2 p142 (prepend x141 knownNil) c142
theorem x143 : Dead s143 := closePlan 6 p143 (prepend x142 knownNil) c143
theorem x144 : Dead s144 := closePlan 4 p144 knownNil c144
theorem x145 : Dead s145 := closePlan 4 p145 (prepend x144 knownNil) c145
theorem x146 : Dead s146 := closePlan 2 p146 (prepend x145 knownNil) c146
theorem x147 : Dead s147 := closePlan 2 p147 (prepend x146 knownNil) c147
theorem x148 : Dead s148 := closePlan 2 p148 (prepend x147 knownNil) c148
theorem x149 : Dead s149 := closePlan 2 p149 (prepend x143 (prepend x148 knownNil)) c149
theorem x150 : Dead s150 := closePlan 1 p150 knownNil c150
theorem x151 : Dead s151 := closePlan 5 p151 knownNil c151
theorem x152 : Dead s152 := closePlan 2 p152 (prepend x151 knownNil) c152
theorem x153 : Dead s153 := closePlan 2 p153 (prepend x152 knownNil) c153
theorem x154 : Dead s154 := closePlan 2 p154 (prepend x153 knownNil) c154
theorem x155 : Dead s155 := closePlan 2 p155 (prepend x154 knownNil) c155
theorem x156 : Dead s156 := closePlan 5 p156 (prepend x155 knownNil) c156
theorem x157 : Dead s157 := closePlan 3 p157 (prepend x156 knownNil) c157
theorem x158 : Dead s158 := closePlan 1 p158 knownNil c158
theorem x159 : Dead s159 := closePlan 2 p159 (prepend x158 knownNil) c159
theorem x160 : Dead s160 := closePlan 3 p160 knownNil c160
theorem x161 : Dead s161 := closePlan 2 p161 (prepend x160 knownNil) c161
theorem x162 : Dead s162 := closePlan 2 p162 (prepend x159 (prepend x161 knownNil)) c162
theorem x163 : Dead s163 := closePlan 2 p163 knownNil c163
theorem x164 : Dead s164 := closePlan 2 p164 (prepend x163 knownNil) c164
theorem x165 : Dead s165 := closePlan 2 p165 (prepend x164 knownNil) c165
theorem x166 : Dead s166 := closePlan 2 p166 (prepend x165 knownNil) c166
theorem x167 : Dead s167 := closePlan 2 p167 (prepend x166 knownNil) c167
theorem x168 : Dead s168 := closePlan 2 p168 (prepend x167 knownNil) c168
theorem x169 : Dead s169 := closePlan 2 p169 (prepend x162 (prepend x168 knownNil)) c169
theorem x170 : Dead s170 := closePlan 1 p170 knownNil c170
theorem x171 : Dead s171 := closePlan 2 p171 (prepend x170 knownNil) c171
theorem x172 : Dead s172 := closePlan 2 p172 (prepend x171 knownNil) c172
theorem x173 : Dead s173 := closePlan 2 p173 (prepend x172 knownNil) c173
theorem x174 : Dead s174 := closePlan 2 p174 (prepend x173 knownNil) c174
theorem x175 : Dead s175 := closePlan 2 p175 (prepend x169 (prepend x174 knownNil)) c175
theorem x176 : Dead s176 := closePlan 3 p176 (prepend x175 knownNil) c176
theorem x177 : Dead s177 := closePlan 3 p177 (prepend x176 knownNil) c177
theorem x178 : Dead s178 := closePlan 2 p178 knownNil c178
theorem x179 : Dead s179 := closePlan 2 p179 (prepend x178 knownNil) c179
theorem x180 : Dead s180 := closePlan 2 p180 (prepend x179 knownNil) c180
theorem x181 : Dead s181 := closePlan 2 p181 (prepend x180 knownNil) c181
theorem x182 : Dead s182 := closePlan 2 p182 knownNil c182
theorem x183 : Dead s183 := closePlan 2 p183 (prepend x182 knownNil) c183
theorem x184 : Dead s184 := closePlan 2 p184 (prepend x183 knownNil) c184
theorem x185 : Dead s185 := closePlan 2 p185 knownNil c185
theorem x186 : Dead s186 := closePlan 2 p186 (prepend x184 (prepend x185 knownNil)) c186
theorem x187 : Dead s187 := closePlan 2 p187 (prepend x181 (prepend x186 knownNil)) c187
theorem x188 : Dead s188 := closePlan 4 p188 knownNil c188
theorem x189 : Dead s189 := closePlan 2 p189 (prepend x188 knownNil) c189
theorem x190 : Dead s190 := closePlan 2 p190 (prepend x187 (prepend x189 knownNil)) c190
theorem x191 : Dead s191 := closePlan 2 p191 (prepend x190 knownNil) c191
theorem x192 : Dead s192 := closePlan 2 p192 (prepend x191 knownNil) c192
theorem x193 : Dead s193 := closePlan 1 p193 knownNil c193
theorem x194 : Dead s194 := closePlan 2 p194 (prepend x193 knownNil) c194
theorem x195 : Dead s195 := closePlan 2 p195 (prepend x194 knownNil) c195
theorem x196 : Dead s196 := closePlan 2 p196 (prepend x195 knownNil) c196
theorem x197 : Dead s197 := closePlan 3 p197 knownNil c197
theorem x198 : Dead s198 := closePlan 2 p198 (prepend x197 knownNil) c198
theorem x199 : Dead s199 := closePlan 5 p199 (prepend x196 (prepend x198 knownNil)) c199
theorem x200 : Dead s200 := closePlan 4 p200 knownNil c200
theorem x201 : Dead s201 := closePlan 2 p201 (prepend x200 knownNil) c201
theorem x202 : Dead s202 := closePlan 2 p202 (prepend x199 (prepend x201 knownNil)) c202
theorem x203 : Dead s203 := closePlan 2 p203 (prepend x202 knownNil) c203
theorem x204 : Dead s204 := closePlan 5 p204 knownNil c204
theorem x205 : Dead s205 := closePlan 2 p205 (prepend x203 (prepend x204 knownNil)) c205
theorem x206 : Dead s206 := closePlan 2 p206 (prepend x177 (prepend x192 (prepend x205 knownNil))) c206
theorem x207 : Dead s207 := closePlan 4 p207 knownNil c207
theorem x208 : Dead s208 := closePlan 2 p208 (prepend x207 knownNil) c208
theorem x209 : Dead s209 := closePlan 2 p209 (prepend x208 knownNil) c209
theorem x210 : Dead s210 := closePlan 3 p210 knownNil c210
theorem x211 : Dead s211 := closePlan 2 p211 (prepend x210 knownNil) c211
theorem x212 : Dead s212 := closePlan 2 p212 (prepend x209 (prepend x211 knownNil)) c212
theorem x213 : Dead s213 := closePlan 2 p213 (prepend x212 knownNil) c213
theorem x214 : Dead s214 := closePlan 2 p214 (prepend x213 knownNil) c214
theorem x215 : Dead s215 := closePlan 3 p215 knownNil c215
theorem x216 : Dead s216 := closePlan 2 p216 (prepend x215 knownNil) c216
theorem x217 : Dead s217 := closePlan 3 p217 knownNil c217
theorem x218 : Dead s218 := closePlan 3 p218 (prepend x216 (prepend x217 knownNil)) c218
theorem x219 : Dead s219 := closePlan 2 p219 (prepend x214 (prepend x218 knownNil)) c219
theorem x220 : Dead s220 := closePlan 2 p220 knownNil c220
theorem x221 : Dead s221 := closePlan 3 p221 (prepend x220 knownNil) c221
theorem x222 : Dead s222 := closePlan 2 p222 (prepend x221 knownNil) c222
theorem x223 : Dead s223 := closePlan 4 p223 knownNil c223
theorem x224 : Dead s224 := closePlan 2 p224 (prepend x223 knownNil) c224
theorem x225 : Dead s225 := closePlan 2 p225 (prepend x219 (prepend x222 (prepend x224 knownNil))) c225
theorem x226 : Dead s226 := closePlan 2 p226 (prepend x225 knownNil) c226
theorem x227 : Dead s227 := closePlan 3 p227 (prepend x206 (prepend x226 knownNil)) c227
theorem x228 : Dead s228 := closePlan 1 p228 knownNil c228
theorem x229 : Dead s229 := closePlan 4 p229 knownNil c229
theorem x230 : Dead s230 := closePlan 1 p230 knownNil c230
theorem x231 : Dead s231 := closePlan 2 p231 knownNil c231
theorem x232 : Dead s232 := closePlan 4 p232 knownNil c232
theorem x233 : Dead s233 := closePlan 2 p233 (prepend x232 knownNil) c233
theorem x234 : Dead s234 := closePlan 2 p234 knownNil c234
theorem x235 : Dead s235 := closePlan 2 p235 (prepend x234 knownNil) c235
theorem x236 : Dead s236 := closePlan 2 p236 (prepend x233 (prepend x235 knownNil)) c236
theorem x237 : Dead s237 := closePlan 2 p237 knownNil c237
theorem x238 : Dead s238 := closePlan 2 p238 (prepend x237 knownNil) c238
theorem x239 : Dead s239 := closePlan 2 p239 (prepend x236 (prepend x238 knownNil)) c239
theorem x240 : Dead s240 := closePlan 2 p240 (prepend x239 knownNil) c240
theorem x241 : Dead s241 := closePlan 2 p241 (prepend x240 knownNil) c241
theorem x242 : Dead s242 := closePlan 2 p242 knownNil c242
theorem x243 : Dead s243 := closePlan 2 p243 (prepend x242 knownNil) c243
theorem x244 : Dead s244 := closePlan 2 p244 (prepend x243 knownNil) c244
theorem x245 : Dead s245 := closePlan 2 p245 (prepend x244 knownNil) c245
theorem x246 : Dead s246 := closePlan 2 p246 (prepend x245 knownNil) c246
theorem x247 : Dead s247 := closePlan 2 p247 (prepend x246 knownNil) c247
theorem x248 : Dead s248 := closePlan 2 p248 (prepend x247 knownNil) c248
theorem x249 : Dead s249 := closePlan 2 p249 (prepend x248 knownNil) c249
theorem x250 : Dead s250 := closePlan 2 p250 (prepend x249 knownNil) c250
theorem x251 : Dead s251 := closePlan 4 p251 knownNil c251
theorem x252 : Dead s252 := closePlan 2 p252 (prepend x251 knownNil) c252
theorem x253 : Dead s253 := closePlan 2 p253 (prepend x241 (prepend x250 (prepend x252 knownNil))) c253
theorem x254 : Dead s254 := closePlan 4 p254 knownNil c254
theorem x255 : Dead s255 := closePlan 2 p255 (prepend x254 knownNil) c255
theorem x256 : Dead s256 := closePlan 2 p256 (prepend x255 knownNil) c256
theorem x257 : Dead s257 := closePlan 2 p257 (prepend x256 knownNil) c257
theorem x258 : Dead s258 := closePlan 2 p258 (prepend x253 (prepend x257 knownNil)) c258
theorem x259 : Dead s259 := closePlan 3 p259 knownNil c259
theorem x260 : Dead s260 := closePlan 2 p260 (prepend x259 knownNil) c260
theorem x261 : Dead s261 := closePlan 2 p261 (prepend x260 knownNil) c261
theorem x262 : Dead s262 := closePlan 3 p262 (prepend x258 (prepend x261 knownNil)) c262
theorem x263 : Dead s263 := closePlan 1 p263 knownNil c263
theorem x264 : Dead s264 := closePlan 2 p264 (prepend x263 knownNil) c264
theorem x265 : Dead s265 := closePlan 2 p265 knownNil c265
theorem x266 : Dead s266 := closePlan 2 p266 (prepend x264 (prepend x265 knownNil)) c266
theorem x267 : Dead s267 := closePlan 2 p267 (prepend x266 knownNil) c267
theorem x268 : Dead s268 := closePlan 2 p268 (prepend x267 knownNil) c268
theorem x269 : Dead s269 := closePlan 3 p269 knownNil c269
theorem x270 : Dead s270 := closePlan 2 p270 (prepend x269 knownNil) c270
theorem x271 : Dead s271 := closePlan 2 p271 (prepend x268 (prepend x270 knownNil)) c271
theorem x272 : Dead s272 := closePlan 2 p272 (prepend x271 knownNil) c272
theorem x273 : Dead s273 := closePlan 5 p273 (prepend x272 knownNil) c273
theorem x274 : Dead s274 := closePlan 2 p274 knownNil c274
theorem x275 : Dead s275 := closePlan 2 p275 (prepend x274 knownNil) c275
theorem x276 : Dead s276 := closePlan 2 p276 (prepend x275 knownNil) c276
theorem x277 : Dead s277 := closePlan 5 p277 knownNil c277
theorem x278 : Dead s278 := closePlan 2 p278 (prepend x277 knownNil) c278
theorem x279 : Dead s279 := closePlan 2 p279 (prepend x276 (prepend x278 knownNil)) c279
theorem x280 : Dead s280 := closePlan 2 p280 (prepend x279 knownNil) c280
theorem x281 : Dead s281 := closePlan 5 p281 (prepend x280 knownNil) c281
theorem x282 : Dead s282 := closePlan 2 p282 (prepend x281 knownNil) c282
theorem x283 : Dead s283 := closePlan 3 p283 (prepend x282 knownNil) c283
theorem x284 : Dead s284 := closePlan 2 p284 (prepend x262 (prepend x273 (prepend x283 knownNil))) c284
theorem x285 : Dead s285 := closePlan 1 p285 knownNil c285
theorem x286 : Dead s286 := closePlan 1 p286 knownNil c286
theorem x287 : Dead s287 := closePlan 2 p287 (prepend x285 (prepend x286 knownNil)) c287
theorem x288 : Dead s288 := closePlan 2 p288 (prepend x287 knownNil) c288
theorem x289 : Dead s289 := closePlan 2 p289 (prepend x288 knownNil) c289
theorem x290 : Dead s290 := closePlan 2 p290 (prepend x289 knownNil) c290
theorem x291 : Dead s291 := closePlan 2 p291 (prepend x290 knownNil) c291
theorem x292 : Dead s292 := closePlan 2 p292 knownNil c292
theorem x293 : Dead s293 := closePlan 2 p293 (prepend x291 (prepend x292 knownNil)) c293
theorem x294 : Dead s294 := closePlan 2 p294 (prepend x293 knownNil) c294
theorem x295 : Dead s295 := closePlan 3 p295 knownNil c295
theorem x296 : Dead s296 := closePlan 2 p296 (prepend x295 knownNil) c296
theorem x297 : Dead s297 := closePlan 2 p297 (prepend x296 knownNil) c297
theorem x298 : Dead s298 := closePlan 2 p298 (prepend x294 (prepend x297 knownNil)) c298
theorem x299 : Dead s299 := closePlan 4 p299 knownNil c299
theorem x300 : Dead s300 := closePlan 2 p300 (prepend x299 knownNil) c300
theorem x301 : Dead s301 := closePlan 2 p301 knownNil c301
theorem x302 : Dead s302 := closePlan 2 p302 (prepend x300 (prepend x301 knownNil)) c302
theorem x303 : Dead s303 := closePlan 2 p303 knownNil c303
theorem x304 : Dead s304 := closePlan 2 p304 (prepend x303 knownNil) c304
theorem x305 : Dead s305 := closePlan 2 p305 (prepend x304 knownNil) c305
theorem x306 : Dead s306 := closePlan 2 p306 (prepend x305 knownNil) c306
theorem x307 : Dead s307 := closePlan 2 p307 (prepend x302 (prepend x306 knownNil)) c307
theorem x308 : Dead s308 := closePlan 2 p308 (prepend x298 (prepend x307 knownNil)) c308
theorem x309 : Dead s309 := closePlan 2 p309 (prepend x308 knownNil) c309
theorem x310 : Dead s310 := closePlan 2 p310 knownNil c310
theorem x311 : Dead s311 := closePlan 2 p311 (prepend x310 knownNil) c311
theorem x312 : Dead s312 := closePlan 2 p312 (prepend x311 knownNil) c312
theorem x313 : Dead s313 := closePlan 2 p313 (prepend x312 knownNil) c313
theorem x314 : Dead s314 := closePlan 2 p314 knownNil c314
theorem x315 : Dead s315 := closePlan 2 p315 (prepend x313 (prepend x314 knownNil)) c315
theorem x316 : Dead s316 := closePlan 2 p316 (prepend x315 knownNil) c316
theorem x317 : Dead s317 := closePlan 2 p317 (prepend x316 knownNil) c317
theorem x318 : Dead s318 := closePlan 3 p318 knownNil c318
theorem x319 : Dead s319 := closePlan 3 p319 (prepend x318 knownNil) c319
theorem x320 : Dead s320 := closePlan 2 p320 (prepend x317 (prepend x319 knownNil)) c320
theorem x321 : Dead s321 := closePlan 3 p321 (prepend x309 (prepend x320 knownNil)) c321
theorem x322 : Dead s322 := closePlan 2 p322 knownNil c322
theorem x323 : Dead s323 := closePlan 2 p323 (prepend x322 knownNil) c323
theorem x324 : Dead s324 := closePlan 3 p324 (prepend x323 knownNil) c324
theorem x325 : Dead s325 := closePlan 3 p325 knownNil c325
theorem x326 : Dead s326 := closePlan 2 p326 (prepend x325 knownNil) c326
theorem x327 : Dead s327 := closePlan 2 p327 (prepend x326 knownNil) c327
theorem x328 : Dead s328 := closePlan 2 p328 (prepend x324 (prepend x327 knownNil)) c328
theorem x329 : Dead s329 := closePlan 1 p329 knownNil c329
theorem x330 : Dead s330 := closePlan 2 p330 (prepend x329 knownNil) c330
theorem x331 : Dead s331 := closePlan 1 p331 knownNil c331
theorem x332 : Dead s332 := closePlan 2 p332 (prepend x330 (prepend x331 knownNil)) c332
theorem x333 : Dead s333 := closePlan 1 p333 knownNil c333
theorem x334 : Dead s334 := closePlan 2 p334 (prepend x332 (prepend x333 knownNil)) c334
theorem x335 : Dead s335 := closePlan 2 p335 (prepend x334 knownNil) c335
theorem x336 : Dead s336 := closePlan 2 p336 (prepend x328 (prepend x335 knownNil)) c336
theorem x337 : Dead s337 := closePlan 2 p337 (prepend x336 knownNil) c337
theorem x338 : Dead s338 := closePlan 2 p338 knownNil c338
theorem x339 : Dead s339 := closePlan 2 p339 (prepend x338 knownNil) c339
theorem x340 : Dead s340 := closePlan 2 p340 (prepend x339 knownNil) c340
theorem x341 : Dead s341 := closePlan 2 p341 (prepend x340 knownNil) c341
theorem x342 : Dead s342 := closePlan 2 p342 (prepend x341 knownNil) c342
theorem x343 : Dead s343 := closePlan 3 p343 (prepend x342 knownNil) c343
theorem x344 : Dead s344 := closePlan 2 p344 (prepend x337 (prepend x343 knownNil)) c344
theorem x345 : Dead s345 := closePlan 3 p345 knownNil c345
theorem x346 : Dead s346 := closePlan 2 p346 (prepend x344 (prepend x345 knownNil)) c346
theorem x347 : Dead s347 := closePlan 2 p347 knownNil c347
theorem x348 : Dead s348 := closePlan 2 p348 (prepend x347 knownNil) c348
theorem x349 : Dead s349 := closePlan 2 p349 (prepend x348 knownNil) c349
theorem x350 : Dead s350 := closePlan 2 p350 knownNil c350
theorem x351 : Dead s351 := closePlan 2 p351 (prepend x350 knownNil) c351
theorem x352 : Dead s352 := closePlan 2 p352 (prepend x351 knownNil) c352
theorem x353 : Dead s353 := closePlan 2 p353 (prepend x349 (prepend x352 knownNil)) c353
theorem x354 : Dead s354 := closePlan 2 p354 (prepend x353 knownNil) c354
theorem x355 : Dead s355 := closePlan 1 p355 knownNil c355
theorem x356 : Dead s356 := closePlan 2 p356 knownNil c356
theorem x357 : Dead s357 := closePlan 2 p357 (prepend x355 (prepend x356 knownNil)) c357
theorem x358 : Dead s358 := closePlan 2 p358 (prepend x357 knownNil) c358
theorem x359 : Dead s359 := closePlan 2 p359 knownNil c359
theorem x360 : Dead s360 := closePlan 2 p360 (prepend x354 (prepend x358 (prepend x359 knownNil))) c360
theorem x361 : Dead s361 := closePlan 2 p361 knownNil c361
theorem x362 : Dead s362 := closePlan 2 p362 (prepend x361 knownNil) c362
theorem x363 : Dead s363 := closePlan 2 p363 (prepend x362 knownNil) c363
theorem x364 : Dead s364 := closePlan 1 p364 knownNil c364
theorem x365 : Dead s365 := closePlan 2 p365 (prepend x364 knownNil) c365
theorem x366 : Dead s366 := closePlan 2 p366 (prepend x365 knownNil) c366
theorem x367 : Dead s367 := closePlan 2 p367 (prepend x363 (prepend x366 knownNil)) c367
theorem x368 : Dead s368 := closePlan 1 p368 knownNil c368
theorem x369 : Dead s369 := closePlan 2 p369 (prepend x368 knownNil) c369
theorem x370 : Dead s370 := closePlan 2 p370 (prepend x369 knownNil) c370
theorem x371 : Dead s371 := closePlan 2 p371 (prepend x370 knownNil) c371
theorem x372 : Dead s372 := closePlan 2 p372 (prepend x371 knownNil) c372
theorem x373 : Dead s373 := closePlan 2 p373 (prepend x367 (prepend x372 knownNil)) c373
theorem x374 : Dead s374 := closePlan 4 p374 (prepend x321 (prepend x346 (prepend x360 (prepend x373 knownNil)))) c374
theorem x375 : Dead s375 := closePlan 1 p375 knownNil c375
theorem x376 : Dead s376 := closePlan 2 p376 (prepend x375 knownNil) c376
theorem x377 : Dead s377 := closePlan 2 p377 (prepend x376 knownNil) c377
theorem x378 : Dead s378 := closePlan 2 p378 (prepend x377 knownNil) c378
theorem x379 : Dead s379 := closePlan 2 p379 (prepend x378 knownNil) c379
theorem x380 : Dead s380 := closePlan 2 p380 (prepend x379 knownNil) c380
theorem x381 : Dead s381 := closePlan 2 p381 (prepend x380 knownNil) c381
theorem x382 : Dead s382 := closePlan 2 p382 (prepend x381 knownNil) c382
theorem x383 : Dead s383 := closePlan 2 p383 (prepend x382 knownNil) c383
theorem x384 : Dead s384 := closePlan 3 p384 knownNil c384
theorem x385 : Dead s385 := closePlan 2 p385 (prepend x384 knownNil) c385
theorem x386 : Dead s386 := closePlan 2 p386 (prepend x383 (prepend x385 knownNil)) c386
theorem x387 : Dead s387 := closePlan 2 p387 knownNil c387
theorem x388 : Dead s388 := closePlan 2 p388 (prepend x387 knownNil) c388
theorem x389 : Dead s389 := closePlan 1 p389 knownNil c389
theorem x390 : Dead s390 := closePlan 3 p390 knownNil c390
theorem x391 : Dead s391 := closePlan 2 p391 (prepend x388 (prepend x389 (prepend x390 knownNil))) c391
theorem x392 : Dead s392 := closePlan 2 p392 knownNil c392
theorem x393 : Dead s393 := closePlan 3 p393 knownNil c393
theorem x394 : Dead s394 := closePlan 2 p394 (prepend x374 (prepend x386 (prepend x391 (prepend x392 (prepend x393 knownNil))))) c394
theorem x395 : Dead s395 := closePlan 3 p395 knownNil c395
theorem x396 : Dead s396 := closePlan 2 p396 (prepend x395 knownNil) c396
theorem x397 : Dead s397 := closePlan 2 p397 knownNil c397
theorem x398 : Dead s398 := closePlan 2 p398 (prepend x396 (prepend x397 knownNil)) c398
theorem x399 : Dead s399 := closePlan 4 p399 (prepend x394 (prepend x398 knownNil)) c399
theorem x400 : Dead s400 := closePlan 4 p400 knownNil c400
theorem x401 : Dead s401 := closePlan 3 p401 (prepend x400 knownNil) c401
theorem x402 : Dead s402 := closePlan 2 p402 (prepend x401 knownNil) c402
theorem x403 : Dead s403 := closePlan 3 p403 knownNil c403
theorem x404 : Dead s404 := closePlan 2 p404 (prepend x402 (prepend x403 knownNil)) c404
theorem x405 : Dead s405 := closePlan 2 p405 (prepend x404 knownNil) c405
theorem x406 : Dead s406 := closePlan 2 p406 (prepend x405 knownNil) c406
theorem x407 : Dead s407 := closePlan 7 p407 knownNil c407
theorem x408 : Dead s408 := closePlan 2 p408 (prepend x407 knownNil) c408
theorem x409 : Dead s409 := closePlan 2 p409 knownNil c409
theorem x410 : Dead s410 := closePlan 1 p410 knownNil c410
theorem x411 : Dead s411 := closePlan 1 p411 knownNil c411
theorem x412 : Dead s412 := closePlan 1 p412 knownNil c412
theorem x413 : Dead s413 := closePlan 4 p413 knownNil c413
theorem x414 : Dead s414 := closePlan 6 p414 knownNil c414
theorem x415 : Dead s415 := closePlan 1 p415 knownNil c415
theorem x416 : Dead s416 := closePlan 1 p416 knownNil c416
theorem x417 : Dead s417 := closePlan 1 p417 knownNil c417
theorem x418 : Dead s418 := closePlan 1 p418 knownNil c418
theorem x419 : Dead s419 := closePlan 1 p419 knownNil c419
theorem x420 : Dead s420 := closePlan 1 p420 knownNil c420
theorem x421 : Dead s421 := closePlan 2 p421 (prepend x420 knownNil) c421
theorem x422 : Dead s422 := closePlan 2 p422 (prepend x421 knownNil) c422
theorem x423 : Dead s423 := closePlan 2 p423 (prepend x422 knownNil) c423
theorem x424 : Dead s424 := closePlan 2 p424 knownNil c424
theorem x425 : Dead s425 := closePlan 2 p425 knownNil c425
theorem x426 : Dead s426 := closePlan 2 p426 (prepend x423 (prepend x424 (prepend x425 knownNil))) c426
theorem x427 : Dead s427 := closePlan 2 p427 (prepend x426 knownNil) c427
theorem x428 : Dead s428 := closePlan 2 p428 knownNil c428
theorem x429 : Dead s429 := closePlan 2 p429 (prepend x428 knownNil) c429
theorem x430 : Dead s430 := closePlan 1 p430 knownNil c430
theorem x431 : Dead s431 := closePlan 2 p431 (prepend x429 (prepend x430 knownNil)) c431
theorem x432 : Dead s432 := closePlan 2 p432 (prepend x431 knownNil) c432
theorem x433 : Dead s433 := closePlan 2 p433 knownNil c433
theorem x434 : Dead s434 := closePlan 2 p434 (prepend x433 knownNil) c434
theorem x435 : Dead s435 := closePlan 2 p435 (prepend x434 knownNil) c435
theorem x436 : Dead s436 := closePlan 2 p436 knownNil c436
theorem x437 : Dead s437 := closePlan 2 p437 (prepend x436 knownNil) c437
theorem x438 : Dead s438 := closePlan 2 p438 (prepend x437 knownNil) c438
theorem x439 : Dead s439 := closePlan 2 p439 (prepend x427 (prepend x432 (prepend x435 (prepend x438 knownNil)))) c439
theorem x440 : Dead s440 := closePlan 2 p440 knownNil c440
theorem x441 : Dead s441 := closePlan 2 p441 (prepend x440 knownNil) c441
theorem x442 : Dead s442 := closePlan 2 p442 knownNil c442
theorem x443 : Dead s443 := closePlan 2 p443 (prepend x441 (prepend x442 knownNil)) c443
theorem x444 : Dead s444 := closePlan 2 p444 (prepend x443 knownNil) c444
theorem x445 : Dead s445 := closePlan 1 p445 knownNil c445
theorem x446 : Dead s446 := closePlan 2 p446 (prepend x445 knownNil) c446
theorem x447 : Dead s447 := closePlan 2 p447 (prepend x446 knownNil) c447
theorem x448 : Dead s448 := closePlan 2 p448 (prepend x444 (prepend x447 knownNil)) c448
theorem x449 : Dead s449 := closePlan 2 p449 (prepend x439 (prepend x448 knownNil)) c449
theorem x450 : Dead s450 := closePlan 2 p450 knownNil c450
theorem x451 : Dead s451 := closePlan 2 p451 (prepend x450 knownNil) c451
theorem x452 : Dead s452 := closePlan 2 p452 (prepend x449 (prepend x451 knownNil)) c452
theorem x453 : Dead s453 := closePlan 2 p453 knownNil c453
theorem x454 : Dead s454 := closePlan 2 p454 (prepend x452 (prepend x453 knownNil)) c454
theorem x455 : Dead s455 := closePlan 3 p455 knownNil c455
theorem x456 : Dead s456 := closePlan 3 p456 (prepend x454 (prepend x455 knownNil)) c456
theorem x457 : Dead s457 := closePlan 2 p457 knownNil c457
theorem x458 : Dead s458 := closePlan 2 p458 knownNil c458
theorem x459 : Dead s459 := closePlan 2 p459 (prepend x458 knownNil) c459
theorem x460 : Dead s460 := closePlan 1 p460 knownNil c460
theorem x461 : Dead s461 := closePlan 2 p461 (prepend x460 knownNil) c461
theorem x462 : Dead s462 := closePlan 2 p462 (prepend x459 (prepend x461 knownNil)) c462
theorem x463 : Dead s463 := closePlan 1 p463 knownNil c463
theorem x464 : Dead s464 := closePlan 2 p464 (prepend x463 knownNil) c464
theorem x465 : Dead s465 := closePlan 2 p465 (prepend x462 (prepend x464 knownNil)) c465
theorem x466 : Dead s466 := closePlan 2 p466 (prepend x465 knownNil) c466
theorem x467 : Dead s467 := closePlan 2 p467 knownNil c467
theorem x468 : Dead s468 := closePlan 2 p468 (prepend x467 knownNil) c468
theorem x469 : Dead s469 := closePlan 2 p469 (prepend x468 knownNil) c469
theorem x470 : Dead s470 := closePlan 3 p470 (prepend x469 knownNil) c470
theorem x471 : Dead s471 := closePlan 2 p471 knownNil c471
theorem x472 : Dead s472 := closePlan 2 p472 (prepend x466 (prepend x470 (prepend x471 knownNil))) c472
theorem x473 : Dead s473 := closePlan 2 p473 knownNil c473
theorem x474 : Dead s474 := closePlan 2 p474 (prepend x472 (prepend x473 knownNil)) c474
theorem x475 : Dead s475 := closePlan 2 p475 knownNil c475
theorem x476 : Dead s476 := closePlan 2 p476 (prepend x475 knownNil) c476
theorem x477 : Dead s477 := closePlan 2 p477 (prepend x476 knownNil) c477
theorem x478 : Dead s478 := closePlan 2 p478 (prepend x477 knownNil) c478
theorem x479 : Dead s479 := closePlan 3 p479 (prepend x474 (prepend x478 knownNil)) c479
theorem x480 : Dead s480 := closePlan 3 p480 knownNil c480
theorem x481 : Dead s481 := closePlan 2 p481 (prepend x480 knownNil) c481
theorem x482 : Dead s482 := closePlan 2 p482 (prepend x481 knownNil) c482
theorem x483 : Dead s483 := closePlan 2 p483 (prepend x482 knownNil) c483
theorem x484 : Dead s484 := closePlan 2 p484 (prepend x483 knownNil) c484
theorem x485 : Dead s485 := closePlan 2 p485 (prepend x484 knownNil) c485
theorem x486 : Dead s486 := closePlan 4 p486 knownNil c486
theorem x487 : Dead s487 := closePlan 2 p487 (prepend x485 (prepend x486 knownNil)) c487
theorem x488 : Dead s488 := closePlan 1 p488 knownNil c488
theorem x489 : Dead s489 := closePlan 2 p489 (prepend x488 knownNil) c489
theorem x490 : Dead s490 := closePlan 3 p490 knownNil c490
theorem x491 : Dead s491 := closePlan 2 p491 (prepend x489 (prepend x490 knownNil)) c491
theorem x492 : Dead s492 := closePlan 2 p492 (prepend x491 knownNil) c492
theorem x493 : Dead s493 := closePlan 3 p493 (prepend x492 knownNil) c493
theorem x494 : Dead s494 := closePlan 2 p494 (prepend x479 (prepend x487 (prepend x493 knownNil))) c494
theorem x495 : Dead s495 := closePlan 1 p495 knownNil c495
theorem x496 : Dead s496 := closePlan 1 p496 knownNil c496
theorem x497 : Dead s497 := closePlan 2 p497 (prepend x495 (prepend x496 knownNil)) c497
theorem x498 : Dead s498 := closePlan 1 p498 knownNil c498
theorem x499 : Dead s499 := closePlan 1 p499 knownNil c499
theorem x500 : Dead s500 := closePlan 1 p500 knownNil c500
theorem x501 : Dead s501 := closePlan 1 p501 knownNil c501
theorem x502 : Dead s502 := closePlan 2 p502 (prepend x497 (prepend x498 (prepend x499 (prepend x500 (prepend x501 knownNil))))) c502
theorem x503 : Dead s503 := closePlan 2 p503 knownNil c503
theorem x504 : Dead s504 := closePlan 2 p504 (prepend x502 (prepend x503 knownNil)) c504
theorem x505 : Dead s505 := closePlan 2 p505 (prepend x504 knownNil) c505
theorem x506 : Dead s506 := closePlan 2 p506 knownNil c506
theorem x507 : Dead s507 := closePlan 2 p507 (prepend x506 knownNil) c507
theorem x508 : Dead s508 := closePlan 4 p508 (prepend x505 (prepend x507 knownNil)) c508
theorem x509 : Dead s509 := closePlan 3 p509 (prepend x508 knownNil) c509
theorem x510 : Dead s510 := closePlan 4 p510 knownNil c510
theorem x511 : Dead s511 := closePlan 3 p511 (prepend x509 (prepend x510 knownNil)) c511
theorem x512 : Dead s512 := closePlan 4 p512 knownNil c512
theorem x513 : Dead s513 := closePlan 2 p513 (prepend x511 (prepend x512 knownNil)) c513
theorem x514 : Dead s514 := closePlan 3 p514 knownNil c514
theorem x515 : Dead s515 := closePlan 2 p515 (prepend x494 (prepend x513 (prepend x514 knownNil))) c515
theorem x516 : Dead s516 := closePlan 1 p516 knownNil c516
theorem x517 : Dead s517 := closePlan 1 p517 knownNil c517
theorem x518 : Dead s518 := closePlan 2 p518 (prepend x516 (prepend x517 knownNil)) c518
theorem x519 : Dead s519 := closePlan 2 p519 knownNil c519
theorem x520 : Dead s520 := closePlan 2 p520 (prepend x518 (prepend x519 knownNil)) c520
theorem x521 : Dead s521 := closePlan 2 p521 (prepend x520 knownNil) c521
theorem x522 : Dead s522 := closePlan 2 p522 (prepend x521 knownNil) c522
theorem x523 : Dead s523 := closePlan 2 p523 (prepend x522 knownNil) c523
theorem x524 : Dead s524 := closePlan 2 p524 (prepend x523 knownNil) c524
theorem x525 : Dead s525 := closePlan 2 p525 knownNil c525
theorem x526 : Dead s526 := closePlan 2 p526 (prepend x525 knownNil) c526
theorem x527 : Dead s527 := closePlan 2 p527 (prepend x526 knownNil) c527
theorem x528 : Dead s528 := closePlan 2 p528 (prepend x527 knownNil) c528
theorem x529 : Dead s529 := closePlan 4 p529 knownNil c529
theorem x530 : Dead s530 := closePlan 3 p530 (prepend x524 (prepend x528 (prepend x529 knownNil))) c530
theorem x531 : Dead s531 := closePlan 3 p531 knownNil c531
theorem x532 : Dead s532 := closePlan 3 p532 (prepend x531 knownNil) c532
theorem x533 : Dead s533 := closePlan 2 p533 knownNil c533
theorem x534 : Dead s534 := closePlan 2 p534 (prepend x533 knownNil) c534
theorem x535 : Dead s535 := closePlan 2 p535 (prepend x530 (prepend x532 (prepend x534 knownNil))) c535
theorem x536 : Dead s536 := closePlan 2 p536 knownNil c536
theorem x537 : Dead s537 := closePlan 3 p537 (prepend x536 knownNil) c537
theorem x538 : Dead s538 := closePlan 2 p538 (prepend x537 knownNil) c538
theorem x539 : Dead s539 := closePlan 2 p539 (prepend x515 (prepend x535 (prepend x538 knownNil))) c539
theorem x540 : Dead s540 := closePlan 1 p540 knownNil c540
theorem x541 : Dead s541 := closePlan 1 p541 knownNil c541
theorem x542 : Dead s542 := closePlan 2 p542 (prepend x541 knownNil) c542
theorem x543 : Dead s543 := closePlan 2 p543 (prepend x542 knownNil) c543
theorem x544 : Dead s544 := closePlan 2 p544 (prepend x543 knownNil) c544
theorem x545 : Dead s545 := closePlan 3 p545 knownNil c545
theorem x546 : Dead s546 := closePlan 2 p546 (prepend x545 knownNil) c546
theorem x547 : Dead s547 := closePlan 2 p547 (prepend x546 knownNil) c547
theorem x548 : Dead s548 := closePlan 3 p548 knownNil c548
theorem x549 : Dead s549 := closePlan 4 p549 (prepend x544 (prepend x547 (prepend x548 knownNil))) c549
theorem x550 : Dead s550 := closePlan 2 p550 (prepend x549 knownNil) c550
theorem x551 : Dead s551 := closePlan 1 p551 knownNil c551
theorem x552 : Dead s552 := closePlan 2 p552 (prepend x551 knownNil) c552
theorem x553 : Dead s553 := closePlan 2 p553 (prepend x552 knownNil) c553
theorem x554 : Dead s554 := closePlan 3 p554 knownNil c554
theorem x555 : Dead s555 := closePlan 2 p555 (prepend x553 (prepend x554 knownNil)) c555
theorem x556 : Dead s556 := closePlan 3 p556 (prepend x555 knownNil) c556
theorem x557 : Dead s557 := closePlan 3 p557 knownNil c557
theorem x558 : Dead s558 := closePlan 2 p558 (prepend x557 knownNil) c558
theorem x559 : Dead s559 := closePlan 2 p559 (prepend x558 knownNil) c559
theorem x560 : Dead s560 := closePlan 2 p560 (prepend x550 (prepend x556 (prepend x559 knownNil))) c560
theorem x561 : Dead s561 := closePlan 4 p561 knownNil c561
theorem x562 : Dead s562 := closePlan 2 p562 (prepend x560 (prepend x561 knownNil)) c562
theorem x563 : Dead s563 := closePlan 2 p563 knownNil c563
theorem x564 : Dead s564 := closePlan 3 p564 (prepend x562 (prepend x563 knownNil)) c564
theorem x565 : Dead s565 := closePlan 1 p565 knownNil c565
theorem x566 : Dead s566 := closePlan 2 p566 (prepend x565 knownNil) c566
theorem x567 : Dead s567 := closePlan 2 p567 (prepend x566 knownNil) c567
theorem x568 : Dead s568 := closePlan 2 p568 (prepend x567 knownNil) c568
theorem x569 : Dead s569 := closePlan 2 p569 (prepend x568 knownNil) c569
theorem x570 : Dead s570 := closePlan 1 p570 knownNil c570
theorem x571 : Dead s571 := closePlan 2 p571 (prepend x570 knownNil) c571
theorem x572 : Dead s572 := closePlan 2 p572 (prepend x569 (prepend x571 knownNil)) c572
theorem x573 : Dead s573 := closePlan 2 p573 knownNil c573
theorem x574 : Dead s574 := closePlan 2 p574 (prepend x573 knownNil) c574
theorem x575 : Dead s575 := closePlan 2 p575 (prepend x574 knownNil) c575
theorem x576 : Dead s576 := closePlan 2 p576 knownNil c576
theorem x577 : Dead s577 := closePlan 2 p577 (prepend x576 knownNil) c577
theorem x578 : Dead s578 := closePlan 2 p578 knownNil c578
theorem x579 : Dead s579 := closePlan 2 p579 (prepend x578 knownNil) c579
theorem x580 : Dead s580 := closePlan 2 p580 (prepend x572 (prepend x575 (prepend x577 (prepend x579 knownNil)))) c580
theorem x581 : Dead s581 := closePlan 2 p581 (prepend x580 knownNil) c581
theorem x582 : Dead s582 := closePlan 2 p582 (prepend x581 knownNil) c582
theorem x583 : Dead s583 := closePlan 3 p583 (prepend x582 knownNil) c583
theorem x584 : Dead s584 := closePlan 2 p584 (prepend x564 (prepend x583 knownNil)) c584
theorem x585 : Dead s585 := closePlan 2 p585 (prepend x584 knownNil) c585
theorem x586 : Dead s586 := closePlan 2 p586 knownNil c586
theorem x587 : Dead s587 := closePlan 1 p587 knownNil c587
theorem x588 : Dead s588 := closePlan 1 p588 knownNil c588
theorem x589 : Dead s589 := closePlan 3 p589 knownNil c589
theorem x590 : Dead s590 := closePlan 7 p590 knownNil c590
theorem x591 : Dead s591 := closePlan 2 p591 (prepend x590 knownNil) c591
theorem x592 : Dead s592 := closePlan 1 p592 knownNil c592
theorem x593 : Dead s593 := closePlan 1 p593 knownNil c593
theorem x594 : Dead s594 := closePlan 2 p594 (prepend x592 (prepend x593 knownNil)) c594
theorem x595 : Dead s595 := closePlan 1 p595 knownNil c595
theorem x596 : Dead s596 := closePlan 2 p596 knownNil c596
theorem x597 : Dead s597 := closePlan 2 p597 (prepend x594 (prepend x595 (prepend x596 knownNil))) c597
theorem x598 : Dead s598 := closePlan 1 p598 knownNil c598
theorem x599 : Dead s599 := closePlan 2 p599 (prepend x598 knownNil) c599
theorem x600 : Dead s600 := closePlan 1 p600 knownNil c600
theorem x601 : Dead s601 := closePlan 2 p601 (prepend x597 (prepend x599 (prepend x600 knownNil))) c601
theorem x602 : Dead s602 := closePlan 2 p602 knownNil c602
theorem x603 : Dead s603 := closePlan 1 p603 knownNil c603
theorem x604 : Dead s604 := closePlan 2 p604 (prepend x601 (prepend x602 (prepend x603 knownNil))) c604
theorem x605 : Dead s605 := closePlan 1 p605 knownNil c605
theorem x606 : Dead s606 := closePlan 1 p606 knownNil c606
theorem x607 : Dead s607 := closePlan 1 p607 knownNil c607
theorem x608 : Dead s608 := closePlan 1 p608 knownNil c608
theorem x609 : Dead s609 := closePlan 1 p609 knownNil c609
theorem x610 : Dead s610 := closePlan 1 p610 knownNil c610
theorem x611 : Dead s611 := closePlan 2 p611 (prepend x605 (prepend x606 (prepend x607 (prepend x608 (prepend x609 (prepend x610 knownNil)))))) c611
theorem x612 : Dead s612 := closePlan 1 p612 knownNil c612
theorem x613 : Dead s613 := closePlan 1 p613 knownNil c613
theorem x614 : Dead s614 := closePlan 2 p614 (prepend x611 (prepend x612 (prepend x613 knownNil))) c614
theorem x615 : Dead s615 := closePlan 1 p615 knownNil c615
theorem x616 : Dead s616 := closePlan 1 p616 knownNil c616
theorem x617 : Dead s617 := closePlan 1 p617 knownNil c617
theorem x618 : Dead s618 := closePlan 2 p618 (prepend x615 (prepend x616 (prepend x617 knownNil))) c618
theorem x619 : Dead s619 := closePlan 1 p619 knownNil c619
theorem x620 : Dead s620 := closePlan 2 p620 knownNil c620
theorem x621 : Dead s621 := closePlan 3 p621 (prepend x614 (prepend x618 (prepend x619 (prepend x620 knownNil)))) c621
theorem x622 : Dead s622 := closePlan 3 p622 knownNil c622
theorem x623 : Dead s623 := closePlan 3 p623 (prepend x622 knownNil) c623
theorem x624 : Dead s624 := closePlan 2 p624 (prepend x623 knownNil) c624
theorem x625 : Dead s625 := closePlan 1 p625 knownNil c625
theorem x626 : Dead s626 := closePlan 2 p626 knownNil c626
theorem x627 : Dead s627 := closePlan 3 p627 (prepend x604 (prepend x621 (prepend x624 (prepend x625 (prepend x626 knownNil))))) c627
theorem x628 : Dead s628 := closePlan 3 p628 knownNil c628
theorem x629 : Dead s629 := closePlan 1 p629 knownNil c629
theorem x630 : Dead s630 := closePlan 4 p630 knownNil c630
theorem x631 : Dead s631 := closePlan 1 p631 knownNil c631
theorem x632 : Dead s632 := closePlan 1 p632 knownNil c632
theorem x633 : Dead s633 := closePlan 1 p633 knownNil c633
theorem x634 : Dead s634 := closePlan 1 p634 knownNil c634
theorem x635 : Dead s635 := closePlan 1 p635 knownNil c635
theorem x636 : Dead s636 := closePlan 1 p636 knownNil c636
theorem x637 : Dead s637 := closePlan 2 p637 (prepend x631 (prepend x632 (prepend x633 (prepend x634 (prepend x635 (prepend x636 knownNil)))))) c637
theorem x638 : Dead s638 := closePlan 1 p638 knownNil c638
theorem x639 : Dead s639 := closePlan 1 p639 knownNil c639
theorem x640 : Dead s640 := closePlan 2 p640 (prepend x638 (prepend x639 knownNil)) c640
theorem x641 : Dead s641 := closePlan 2 p641 knownNil c641
theorem x642 : Dead s642 := closePlan 2 p642 (prepend x640 (prepend x641 knownNil)) c642
theorem x643 : Dead s643 := closePlan 2 p643 knownNil c643
theorem x644 : Dead s644 := closePlan 1 p644 knownNil c644
theorem x645 : Dead s645 := closePlan 1 p645 knownNil c645
theorem x646 : Dead s646 := closePlan 1 p646 knownNil c646
theorem x647 : Dead s647 := closePlan 2 p647 (prepend x642 (prepend x643 (prepend x644 (prepend x645 (prepend x646 knownNil))))) c647
theorem x648 : Dead s648 := closePlan 1 p648 knownNil c648
theorem x649 : Dead s649 := closePlan 1 p649 knownNil c649
theorem x650 : Dead s650 := closePlan 1 p650 knownNil c650
theorem x651 : Dead s651 := closePlan 1 p651 knownNil c651
theorem x652 : Dead s652 := closePlan 1 p652 knownNil c652
theorem x653 : Dead s653 := closePlan 1 p653 knownNil c653
theorem x654 : Dead s654 := closePlan 1 p654 knownNil c654
theorem x655 : Dead s655 := closePlan 1 p655 knownNil c655
theorem x656 : Dead s656 := closePlan 1 p656 knownNil c656
theorem x657 : Dead s657 := closePlan 1 p657 knownNil c657
theorem x658 : Dead s658 := closePlan 2 p658 (prepend x648 (prepend x649 (prepend x650 (prepend x651 (prepend x652 (prepend x653 (prepend x654 (prepend x655 (prepend x656 (prepend x657 knownNil)))))))))) c658
theorem x659 : Dead s659 := closePlan 2 p659 (prepend x637 (prepend x647 (prepend x658 knownNil))) c659
theorem x660 : Dead s660 := closePlan 1 p660 knownNil c660
theorem x661 : Dead s661 := closePlan 2 p661 (prepend x660 knownNil) c661
theorem x662 : Dead s662 := closePlan 3 p662 knownNil c662
theorem x663 : Dead s663 := closePlan 2 p663 (prepend x661 (prepend x662 knownNil)) c663
theorem x664 : Dead s664 := closePlan 2 p664 (prepend x663 knownNil) c664
theorem x665 : Dead s665 := closePlan 2 p665 (prepend x664 knownNil) c665
theorem x666 : Dead s666 := closePlan 2 p666 (prepend x665 knownNil) c666
theorem x667 : Dead s667 := closePlan 1 p667 knownNil c667
theorem x668 : Dead s668 := closePlan 1 p668 knownNil c668
theorem x669 : Dead s669 := closePlan 1 p669 knownNil c669
theorem x670 : Dead s670 := closePlan 1 p670 knownNil c670
theorem x671 : Dead s671 := closePlan 1 p671 knownNil c671
theorem x672 : Dead s672 := closePlan 1 p672 knownNil c672
theorem x673 : Dead s673 := closePlan 2 p673 (prepend x667 (prepend x668 (prepend x669 (prepend x670 (prepend x671 (prepend x672 knownNil)))))) c673
theorem x674 : Dead s674 := closePlan 2 p674 knownNil c674
theorem x675 : Dead s675 := closePlan 1 p675 knownNil c675
theorem x676 : Dead s676 := closePlan 1 p676 knownNil c676
theorem x677 : Dead s677 := closePlan 1 p677 knownNil c677
theorem frontier2 : Known [s0,s1,s2,s127,s135,s136,s137,s149,s150,s157,s227,s228,s229,s230] := (prepend x0 (prepend x1 (prepend x2 (prepend x127 (prepend x135 (prepend x136 (prepend x137 (prepend x149 (prepend x150 (prepend x157 (prepend x227 (prepend x228 (prepend x229 (prepend x230 knownNil))))))))))))))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route2 : ElevenQ53Quarter.route [s0,s1,s2,s127,s135,s136,s137,s149,s150,s157,s227,s228,s229,s230] 48 ⟨[37,31,53],[2],140609583,28,54⟩ [(6121,false),(1531,false)] = true := by decide +kernel
theorem close2 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,false),(1531,false)] R) : False :=
  ElevenQ53Quarter.route_sound ha [s0,s1,s2,s127,s135,s136,s137,s149,s150,s157,s227,s228,s229,s230] (fun n hn U => frontier2 n hn ha U) 48 r sat route2
theorem frontier11 : Known [s231,s284,s399,s406,s408,s409,s410,s411,s412,s413,s414,s415,s416,s417,s418,s419,s456,s457,s539,s540,s585,s586,s587,s588,s589,s591,s627,s628,s629,s630,s659,s666,s673,s674,s675,s676,s677] := (prepend x231 (prepend x284 (prepend x399 (prepend x406 (prepend x408 (prepend x409 (prepend x410 (prepend x411 (prepend x412 (prepend x413 (prepend x414 (prepend x415 (prepend x416 (prepend x417 (prepend x418 (prepend x419 (prepend x456 (prepend x457 (prepend x539 (prepend x540 (prepend x585 (prepend x586 (prepend x587 (prepend x588 (prepend x589 (prepend x591 (prepend x627 (prepend x628 (prepend x629 (prepend x630 (prepend x659 (prepend x666 (prepend x673 (prepend x674 (prepend x675 (prepend x676 (prepend x677 knownNil)))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem route11 : ElevenQ53Quarter.route [s231,s284,s399,s406,s408,s409,s410,s411,s412,s413,s414,s415,s416,s417,s418,s419,s456,s457,s539,s540,s585,s586,s587,s588,s589,s591,s627,s628,s629,s630,s659,s666,s673,s674,s675,s676,s677] 48 ⟨[37,31,53],[1,1],140609583,28,54⟩ [(6121,false),(1531,false)] = true := by decide +kernel
theorem close11 {a : ℕ} (ha : 262≤a) (R : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R) (sat : ElevenQ53Quarter.Honors [(6121,false),(1531,false)] R) : False :=
  ElevenQ53Quarter.route_sound ha [s231,s284,s399,s406,s408,s409,s410,s411,s412,s413,s414,s415,s416,s417,s418,s419,s456,s457,s539,s540,s585,s586,s587,s588,s589,s591,s627,s628,s629,s630,s659,s666,s673,s674,s675,s676,s677] (fun n hn U => frontier11 n hn ha U) 48 r sat route11

end OMA.ElevenQ53Window

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H1_R1.H4 := by
  intro a R ha prime balance unused budget first second
  have sat : OMA.ElevenQ53Quarter.Honors [(6121,false),(1531,false)] R := by
    intro t present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · simp [first]
    · simp [second]
  obtain one | two := OMA.ElevenQ53Window.q53_realizes ha prime balance unused budget
  · exact OMA.ElevenQ53Window.close2 ha R one sat
  · exact OMA.ElevenQ53Window.close11 ha R two sat
