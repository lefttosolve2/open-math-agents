import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1

/-! Complete the minimum-71 case of CBaquero’s reduction 82796 using the certified dyadic forest of PR 67114. -/
/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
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

/-- A proper gcd is a certificate of compositeness. Values without a detected factor
in the smaller interval may be retained as candidates. Larger values use the Fermat tests. -/
private def wheel : Nat := 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
def excludesComposite (p : ℕ) : Bool :=
  let g := Nat.gcd p wheel
  if 1<g ∧ g<p then true else
  if g=1 ∧ p<16752649 then false else
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  unfold excludesComposite at h
  dsimp only at h
  split at h
  · rename_i proper
    intro prime
    rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p wheel) with one|whole <;> omega
  · split at h
    · contradiction
    · simp only [Bool.or_eq_true] at h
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

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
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
      have empty := rapid_smooth_empty shape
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

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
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

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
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
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! Checked dyadic rows used in the minimum-71 branch after 23 and 31.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.Rows283
open ElevenCensusReplay Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%128))-2) (survivors (v%128) (2*d) (v/128)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def rr32 : Cache := (r 1147 2155905187 (r 283 131122 (r 71 1048881 (r 23 4503599627637813 (r 3 581641668016049 (l 1 147573952727157844928) (l 9 136848041)) (r 37 176 (l 31 11545409628333) (l 69 34939251876))) (r 137 16777508 (r 111 177033196327 (l 93 35194088269354) (l 127 2147483705)) (r 213 4466799608871 (l 191 39) (l 279 34360001697)))) (r 733 33554470 (r 383 17592190517542 (r 367 2147485861 (l 333 147994) (l 381 8732713379)) (r 639 1076364445 (l 443 69662) (l 713 16847129))) (r 991 131621 (r 851 1048611 (l 849 138412706) (l 887 1342509341)) (r 1103 25 (l 1101 2097690) (l 1143 137472771103))))) (r 2971 42951780895 (r 2199 16528 (r 1531 2281842851 (r 1487 281750932815914 (l 1471 524330) (l 1523 1074790685)) (r 1697 4296032284 (l 1633 35652132) (l 2139 18448))) (r 2553 132377 (r 2207 86973154344 (l 2201 4294971681) (l 2293 40)) (r 2851 667 (l 2627 86167851042) (l 2921 65570)))) (r 4393 131097 (r 3441 136315676 (r 3061 153 (l 2973 536891424) (l 3407 4362080543)) (r 3937 524454 (l 3547 2147516448) (l 3967 8423593))) (r 4569 164495 (r 4413 805307428 (l 4397 268436506) (l 4461 524305)) (r 4593 34619673 (l 4583 267283) .nil)))))
def rr33 : Cache := (r 11811 268472349 (r 7927 2281701410 (r 6603 2105371 (r 6091 570558489 (r 5701 134219812 (l 4899 33563166) (l 5921 16)) (r 6143 299067164082477 (l 6121 33693855) (l 6509 278562))) (r 7067 68157469 (r 6791 268435482 (l 6621 33428) (l 6879 37749911)) (r 7873 131610 (l 7103 71468255806763) (l 7881 671219869)))) (r 9017 4261162 (r 8763 1246479 (r 8191 149533581387945 (l 7933 8743) (l 8553 275)) (r 8803 535 (l 8773 532) (l 8831 68736258339))) (r 10221 141714 (r 9727 18 (l 9397 32930) (l 10211 69652)) (r 11377 19 (l 10471 131101) (l 11743 536870939))))) (r 17103 73753 (r 13579 536871448 (r 13063 536879133 (r 11903 16406 (l 11901 537002143) (l 12241 42478241)) (r 13241 4377 (l 13239 22) (l 13561 167780374))) (r 14171 4294971421 (r 13757 65557 (l 13627 2156396705) (l 14097 17189111837)) (r 15761 17 (l 14207 68786606367) (l 16381 131110)))) (r 21309 13 (r 18793 550 (r 18371 286265624 (l 18273 6358290) (l 18429 100671641)) (r 20401 2193 (l 19527 20495) (l 20441 23))) (r 23643 1183763 (r 22807 524445 (l 22793 4211736) (l 23619 4849811)) (r 23781 4119 (l 23767 134217878) .nil)))))
def rr16 : Cache := (r 4699 2097831 rr32 rr33)
def rr34 : Cache := (r 36723 67174677 (r 31453 532 (r 27051 17367448 (r 24573 1077936667 (r 24481 2654245 (l 23801 1048856) (l 24571 536873121)) (r 26381 20 (l 26057 4120) (l 26409 410261))) (r 28191 35684894 (r 27253 34 (l 27121 11282688539) (l 27497 65809)) (r 28411 8796227242149 (l 28351 8351) (l 31413 553931032)))) (r 35229 2098320 (r 35029 33554451 (r 34201 136445973 (l 34131 2961) (l 34211 15)) (r 35213 83902486 (l 35051 268435482) (l 35227 2062))) (r 35433 4260634 (r 35323 8224 (l 35311 2718) (l 35327 290)) (r 36551 4375 (l 36067 549890588708) (l 36667 8390688))))) (r 47491 526872 (r 40881 526477 (r 39191 268439574 (r 37591 34897141923 (l 36857 17196975133) (l 39189 67518486)) (r 40811 273 (l 40801 8519704) (l 40847 18))) (r 45613 33554465 (r 42291 2064 (l 40883 16860183) (l 45601 8211)) (r 47213 262163 (l 45631 8396828) (l 47237 1131539)))) (r 52043 4362077215 (r 49141 2717919265 (r 48767 4121 (l 47533 23) (l 48991 134250528)) (r 50623 8719 (l 49143 1610613277) (l 51309 163860))) (r 54101 24 (r 52817 16 (l 52739 67109914) (l 52963 25)) (r 55019 17180132380 (l 54427 524319) .nil)))))
def rr35 : Cache := (r 81437 1304 (r 70183 8213 (r 62789 278551 (r 56767 34835 (r 56647 557077 (l 56379 33554590) (l 56701 2068)) (r 56827 8388635 (l 56821 10771013667) (l 60421 2580))) (r 68333 1074009113 (r 63463 33 (l 62983 24) (l 63487 32)) (r 68421 32910 (l 68417 1041) (l 70097 1130519)))) (r 73443 135191 (r 70423 8589942816 (r 70361 25 (l 70351 33562650) (l 70403 20497)) (r 70607 88097050 (l 70457 66575) (l 70621 36541343902))) (r 75181 137472518175 (r 73713 270938141 (l 73483 2097684) (l 73719 524815)) (r 81153 8206 (l 78361 131607) .nil)))) (r 103861 33428 (r 91241 26 (r 81761 15 (r 81659 262170 (l 81581 284) (l 81759 138446998)) (r 85053 1295 (l 84613 2228757) (l 85233 25875))) (r 95231 28 (r 95071 8421912 (l 94207 35) (l 95203 131609)) (r 98047 25 (l 97927 134250525) (l 102603 20749)))) (r 108201 2621588 (r 105933 4112 (r 105577 8388755 (l 104441 65816) (l 105617 18)) (r 108077 1048595 (l 105969 262161) (l 108133 18))) (r 108701 4294967578 (r 108389 67125268 (l 108203 266265) (l 108631 536870935)) (r 109987 32782 (l 109927 8388634) .nil)))))
def rr17 : Cache := (r 56351 22 rr34 rr35)
def rr8 : Cache := (r 23799 526878 rr16 rr17)
def rr36 : Cache := (r 163281 168827031 (r 141241 32922 (r 131071 570460194 (r 113257 34834 (r 112757 335560732 (l 110063 262165) (l 112773 1380196377)) (r 126059 17430 (l 113647 35) (l 126943 2236450))) (r 140093 262159 (r 136839 142754331 (l 136803 16) (l 136841 282)) (r 140783 1090584858 (l 140207 16655) (l 140863 33554455)))) (r 146779 44040726 (r 144271 2199056810019 (r 141307 2155905051 (l 141289 524445) (l 141311 16842782)) (r 146203 131094 (l 145669 8519836) (l 146301 33687699))) (r 158217 5133 (r 150343 544 (l 147423 535) (l 156697 31)) (r 162803 25 (l 162689 16) (l 163243 29))))) (r 190391 16777236 (r 182431 2129952 (r 169137 16411 (r 163517 4366 (l 163369 35782804) (l 168127 524447)) (r 181079 1046 (l 169941 8207) (l 182321 268435484))) (r 188849 16398 (r 186817 8390683 (l 182459 67108890) (l 188393 268435482)) (r 189281 15 (l 188949 132111) (l 190389 134348949)))) (r 207721 20 (r 195967 25 (r 190461 16846871 (l 190433 1048856) (l 195071 268439585)) (r 202421 17 (l 196583 1074005017) (l 207391 22))) (r 211821 34089238 (r 211153 14 (l 210937 134744091) (l 211269 145)) (r 216401 15 (l 216131 65562) .nil)))))
def rr37 : Cache := (r 291337 19 (r 279527 1053722 (r 240833 4371 (r 225527 65554 (r 218111 16781344 (l 218047 26) (l 225367 524308)) (r 226477 143163541 (l 225543 21) (l 227291 24))) (r 253921 536870940 (r 251021 19 (l 244311 134220566) (l 251267 20)) (r 262111 137573171362 (l 253951 10745817247) (l 273723 271893)))) (r 282487 156 (r 281543 22 (r 280453 538 (l 280289 262177) (l 280961 69654)) (r 282427 2074 (l 281657 1304) (l 282481 33554970))) (r 291211 2097684 (r 282621 271063706 (l 282577 25) (l 285693 4206612)) (r 291307 524315 (l 291301 8396948) .nil)))) (r 333629 25 (r 324609 37766803 (r 311583 262417 (r 293521 131096 (l 293299 2621468) (l 303067 32803)) (r 313323 291341 (l 312187 17) (l 313421 284))) (r 326737 145 (r 325747 17 (l 325711 139276) (l 326561 1048854)) (r 326761 2065 (l 326747 67125269) (l 327071 4108)))) (r 380829 8206 (r 376763 1074003997 (r 362077 32912 (l 336253 137438953507) (l 364687 154)) (r 380287 17 (l 379927 32785) (l 380777 1073746208))) (r 404771 23 (r 393143 27 (l 391711 8598454429) (l 393213 68769873950)) (r 417763 131608 (l 416293 8589934619) .nil)))))
def rr18 : Cache := (r 216967 524311 rr36 rr37)
def rr38 : Cache := (r 558983 1130514 (r 453631 2097172 (r 434431 24 (r 432461 269 (r 423723 70672 (l 422589 131084) (l 432239 1052)) (r 432813 4366291229 (l 432689 19) (l 433273 131091))) (r 451029 1077970969 (r 436153 131098 (l 434803 16) (l 437007 33043)) (r 452917 150 (l 451103 327702) (l 452953 15)))) (r 504381 16908830 (r 501757 32784 (r 483367 2064 (l 483331 2097812) (l 489843 1053454)) (r 504199 33301 (l 503809 2065) (l 504313 131097))) (r 524287 34359740579 (r 507901 33554464 (l 507811 33556499) (l 524221 8623489059)) (r 547293 17171741 (l 546963 4369) (l 547377 622615))))) (r 582583 18 (r 565133 20972571 (r 563063 1140850971 (r 561877 524307 (l 560451 526998) (l 562817 4276244)) (r 563393 1049617 (l 563243 272629785) (l 564973 29))) (r 565247 17039382 (r 565183 33562651 (l 565179 24589) (l 565241 1048601)) (r 579583 8590066207 (l 571383 16399) (l 581561 27)))) (r 623163 263187 (r 587901 8430354 (r 585213 4118 (l 582601 131731) (l 587263 27)) (r 589749 18445 (l 589711 32919) (l 606097 524312))) (r 627071 269 (r 626887 23 (l 626819 67108893) (l 627001 21)) (r 648393 603983895 (l 632811 2228241) .nil)))))
def rr39 : Cache := (r 786431 29 (r 730111 34836 (r 654333 67125269 (r 653453 268501014 (r 651653 262163 (l 649217 65553) (l 652831 133142)) (r 653503 18 (l 653473 8206) (l 654141 32781))) (r 724027 32922 (r 679727 4370 (l 667187 67114005) (l 681873 197651)) (r 726403 17 (l 724153 2236948) (l 729373 20)))) (r 761853 67118359 (r 761623 8213 (r 761087 69907 (l 755903 65553) (l 761567 4121)) (r 761731 33587220 (l 761701 22) (l 761763 15))) (r 783487 19 (r 780287 16793625 (l 780161 4380) (l 783421 33554968)) (r 786333 270540827 (l 786271 2156003362) .nil)))) (r 864593 268501014 (r 843341 17 (r 833753 16 (r 830887 2064 (l 829541 268505110) (l 832687 557084)) (r 840673 8210 (l 838581 32786) (l 841359 12722328))) (r 847281 1050640 (r 843859 524305 (l 843823 15) (l 844971 8462353)) (r 847423 20 (l 847283 16402) (l 847443 15)))) (r 902081 268435744 (r 878881 8203 (r 867871 131606 (l 866263 13) (l 869111 4115)) (r 879897 1050642 (l 879379 2097169) (l 880303 525))) (r 909127 134217753 (r 905833 533 (l 905797 2080) (l 908287 557082)) (r 909201 67605 (l 909151 551936852002) .nil)))))
def rr19 : Cache := (r 648919 2138129 rr38 rr39)
def rr9 : Cache := (r 422437 2064 rr18 rr19)
def rr4 : Cache := (r 110001 9056790 rr8 rr9)
def rr40 : Cache := (r 1175743 21 (r 1118077 32917 (r 1008361 20 (r 979683 2237457 (r 964109 15 (l 963331 8212) (l 966661 33300)) (r 1003801 133138 (l 1000887 1043) (l 1007491 137573179424))) (r 1040257 8388640 (r 1008759 33726492 (l 1008697 34836) (l 1015423 542)) (r 1048573 537002018 (l 1048447 8913062) (l 1094641 653)))) (r 1130243 29 (r 1122661 2069 (r 1121537 16404 (l 1120901 16781331) (l 1121641 10526869)) (r 1126793 4194328 (l 1126627 145) (l 1129951 134349337))) (r 1165201 17 (r 1163051 32 (l 1130289 2069) (l 1163263 8223)) (r 1173343 35660316 (l 1165321 131211) (l 1174231 19))))) (r 1306507 17 (r 1253289 2130961 (r 1179639 21 (r 1179383 4112 (l 1175807 18) (l 1179421 2193)) (r 1214313 16785938 (l 1202743 535) (l 1248879 1164))) (r 1298439 8208 (r 1296717 1045 (l 1253683 8592031772) (l 1296797 5133)) (r 1302991 15 (l 1299819 17) (l 1306243 20)))) (r 1352387 15 (r 1307099 13 (r 1306951 32919 (l 1306883 1310737) (l 1307021 16777234)) (r 1334303 1090539551 (l 1308459 2066) (l 1334479 559637))) (r 1449993 65549 (r 1360847 262160 (l 1353309 32783) (l 1448053 2105364)) (r 1459649 23 (l 1457761 2230296) .nil)))))
def rr41 : Cache := (r 1730629 565391 (r 1572861 33718423 (r 1523371 40974 (r 1517221 8336 (r 1513143 8720 (l 1511777 16) (l 1515203 67108884)) (r 1521983 5244179 (l 1519711 2097170) (l 1523107 26))) (r 1568767 8390684 (r 1564481 18 (l 1523703 268772886) (l 1566847 26)) (r 1572607 524327 (l 1572511 10274) (l 1572663 4630511644)))) (r 1687237 140 (r 1666303 33563159 (r 1641879 4195345 (l 1619297 4210705) (l 1659001 131222)) (r 1672063 33554459 (l 1667647 15) (l 1681353 65551))) (r 1689871 2194 (r 1689189 2107538 (l 1687681 2621978) (l 1689729 2392082)) (r 1729163 17 (l 1695399 26123) .nil)))) (r 1816063 24 (r 1744683 65552 (r 1738151 15 (r 1732243 2097170 (l 1731251 285) (l 1735807 146)) (r 1738749 2115087 (l 1738469 274877908005) (l 1744541 65556))) (r 1804289 20 (r 1761451 131218 (l 1758721 133259) (l 1761789 14)) (r 1812667 20 (l 1804379 16) (l 1814431 8519702)))) (r 2016943 18 (r 1880457 9770001 (r 1818217 19 (l 1816543 17) (l 1818291 10682386)) (r 2001561 17301650 (l 1925591 69907) (l 2010431 273))) (r 2080387 526367 (r 2029567 2075 (l 2017181 268435487) (l 2031103 546)) (r 2172081 17 (l 2096893 28) .nil)))))
def rr20 : Cache := (r 1460201 65553 rr40 rr41)
def rr42 : Cache := (r 2359293 1123092 (r 2259871 2149580826 (r 2243341 524437 (r 2189251 17 (r 2189171 16 (l 2188817 1048852) (l 2189183 266256)) (r 2242913 19 (l 2189669 21) (l 2243281 131096))) (r 2252251 2065 (r 2245039 133138 (l 2243623 18) (l 2252101 2105359)) (r 2253253 2105368 (l 2252321 16) (l 2259847 22)))) (r 2340483 4268304 (r 2318053 22 (r 2260967 327697 (l 2259967 25) (l 2285559 794639)) (r 2330611 2099217 (l 2330371 144) (l 2339263 2105871))) (r 2358813 2102294 (r 2348131 662 (l 2340861 33038) (l 2349019 22)) (r 2358911 20 (l 2358841 2097685) (l 2358999 9178262))))) (r 2690047 157 (r 2602987 20 (r 2507081 16777236 (r 2492661 2062 (l 2405791 557205) (l 2506583 65552)) (r 2593589 262160 (l 2507933 12) (l 2596871 4378))) (r 2613881 30 (r 2612459 19 (l 2605651 524814) (l 2612977 134742038)) (r 2616287 65553 (l 2613901 134742037) (l 2668961 17)))) (r 2991103 131607 (r 2899983 528 (r 2896489 17 (l 2717391 2687250) (l 2899357 8388626)) (r 2919689 16405 (l 2911411 145) (l 2920417 13))) (r 3034441 21 (r 3014633 65816 (l 3006097 2070) (l 3026277 19)) (r 3046269 1073741849 (l 3036041 1114135) .nil)))))
def rr43 : Cache := (r 3485659 2097300 (r 3342103 8724 (r 3137153 1118225 (r 3120771 1704467 (r 3120517 147 (l 3047423 19) (l 3120643 20)) (r 3128771 15 (l 3121087 25) (l 3135487 2065))) (r 3145721 4119 (r 3145341 16785554 (l 3145327 32797) (l 3145719 655514)) (r 3318001 34078742 (l 3238523 1301) (l 3318233 22)))) (r 3461131 524435 (r 3374473 131095 (r 3362703 66573 (l 3362669 262162) (l 3373003 131087)) (r 3390729 131727 (l 3379741 147) (l 3457889 4210710))) (r 3471487 34842 (r 3462457 14 (l 3461257 32783) (l 3464203 17)) (r 3478361 19 (l 3471613 16) .nil)))) (r 4002909 139286 (r 3608323 19 (r 3520029 1038 (r 3489153 16794901 (l 3489011 65812) (l 3489789 37782039)) (r 3608197 524318 (l 3523547 81934) (l 3608229 36175893))) (r 3636991 33554455 (r 3628927 8388758 (l 3623299 524301) (l 3633151 22)) (r 3866647 2191 (l 3864317 262163) (l 3918729 523)))) (r 4344159 16 (r 4034717 1049617 (r 4033591 532496 (l 4003511 275) (l 4034291 65558)) (r 4063201 156 (l 4035047 327703) (l 4194271 2097700))) (r 4472431 35653651 (r 4378993 527 (l 4378471 163987) (l 4472401 525)) (r 4484497 524303 (l 4483607 15) .nil)))))
def rr21 : Cache := (r 3047411 21 rr42 rr43)
def rr10 : Cache := (r 2187851 1048593 rr20 rr21)
def rr44 : Cache := (r 5016189 8940181 (r 4696891 2623509 (r 4521343 131092 (r 4505873 279 (r 4486681 133650 (l 4486529 16398) (l 4502819 262166)) (r 4507241 4117 (l 4506511 32790) (l 4507577 18))) (r 4636663 8218 (r 4571109 13 (l 4521409 8389138) (l 4635823 23)) (r 4693061 16 (l 4660633 19) (l 4696261 151)))) (r 4811581 2197 (r 4717821 557201 (r 4717533 33566740 (l 4700351 269) (l 4717631 16)) (r 4718583 1552 (l 4717989 8522899) (l 4811263 36))) (r 4994921 65553 (r 4849627 8388635 (l 4811647 23) (l 4977003 13)) (r 5014091 274 (l 5013097 524434) (l 5015081 18))))) (r 5810491 8204 (r 5225917 8388625 (r 5193753 1312015 (r 5063043 268443670 (l 5016553 21) (l 5193743 16777235)) (r 5211937 12 (l 5211931 528) (l 5224991 20))) (r 5337851 19 (r 5228359 2576 (l 5227693 15) (l 5233623 13324)) (r 5380093 33554456 (l 5338027 20) (l 5792851 148)))) (r 6004003 25 (r 5836927 32786 (r 5835007 19 (l 5814889 2708) (l 5835457 15)) (r 5840873 16403 (l 5840767 22) (l 5978143 8212))) (r 6090751 18 (r 6047201 12 (l 6028553 21) (l 6087713 262164)) (r 6240907 8388626 (l 6093309 663568) .nil)))))
def rr45 : Cache := (r 7044393 9484 (r 6761401 2106001 (r 6478111 526 (r 6290679 163991 (r 6267367 2071 (l 6241161 33421) (l 6290047 154)) (r 6291437 16846870 (l 6290681 4294967322) (l 6450419 1040))) (r 6749947 19 (r 6688697 4195350 (l 6566451 131211) (l 6745877 267286)) (r 6756753 131085 (l 6749983 22) (l 6759413 1048590)))) (r 6928123 2236434 (r 6915823 18 (r 6779541 528656 (l 6761441 23) (l 6912229 20)) (r 6924991 8519703 (l 6922261 10766) (l 6925003 19))) (r 6970541 1048847 (r 6952817 67108887 (l 6942967 524308) (l 6953593 15)) (r 7042423 521 (l 6971317 32785) .nil)))) (r 8062849 8421909 (r 7257853 15 (r 7217373 65548 (r 7216267 524312 (l 7047057 262161) (l 7217029 15)) (r 7246663 19 (l 7217627 20504) (l 7250779 133650))) (r 7733293 8206 (r 7273571 1048852 (l 7273087 24) (l 7702363 17)) (r 8005747 22 (l 7837377 12) (l 8059801 19)))) (r 8126401 149 (r 8070141 16 (r 8068937 263189 (l 8067739 8398866) (l 8070107 4195351)) (r 8123383 35 (l 8117281 16) (l 8125441 16))) (r 8756941 17 (r 8755237 2190 (l 8126431 2191526554) (l 8755267 8945685)) (r 8943721 16 (l 8757097 16) .nil)))))
def rr22 : Cache := (r 6241033 23 rr44 rr45)
def rr46 : Cache := (r 9437171 65555 (r 9103323 66064 (r 9037663 25 (r 9004927 14 (r 8972653 529 (l 8968867 524310) (l 9003991 10255)) (r 9012953 71368981 (l 9009353 22020114) (l 9014143 13))) (r 9042289 22 (r 9039607 21 (l 9039487 27) (l 9042127 8421403)) (r 9043899 296976 (l 9043871 4115) (l 9043967 65551)))) (r 9395077 524310 (r 9363261 1114640 (r 9306041 277 (l 9233407 21) (l 9361929 540686)) (r 9386743 33554972 (l 9363443 13) (l 9392521 8914964))) (r 9435641 16 (r 9406461 8590 (l 9396187 146) (l 9435263 4476944)) (r 9436023 1037 (l 9435981 65549) (l 9437157 4194449))))) (r 10387483 25 (r 10026309 13 (r 9698107 2197 (r 9623161 533014 (l 9621943 24) (l 9623167 524310)) (r 9988591 2575 (l 9954003 135182) (l 10026193 8210))) (r 10032797 16400 (r 10032377 71303188 (l 10028111 17) (l 10032383 16398)) (r 10370693 1048595 (l 10342499 16) (l 10376761 19)))) (r 10456977 1040 (r 10449983 1327122 (r 10423843 537 (l 10404817 22) (l 10449799 33556629)) (r 10452019 8423958 (l 10451797 2189) (l 10455349 8721))) (r 10675831 2703 (r 10674353 270 (l 10570641 521) (l 10674991 32786)) (r 11585701 14 (l 10886781 35214) .nil)))))
def rr47 : Cache := (r 13522731 4107 (r 12189647 1049627 (r 12057083 65811 (r 12007273 16 (r 11681723 16793622 (l 11669443 536) (l 11964289 8396956)) (r 12048961 41943192 (l 12010533 12299) (l 12050431 154))) (r 12130831 19 (r 12058601 28 (l 12058531 2097174) (l 12094337 1064978)) (r 12189603 136211 (l 12189503 67108885) (l 12189623 280)))) (r 12954589 16 (r 12580093 23 (r 12534271 2156396573 (l 12484543 26) (l 12535807 32793)) (r 12582813 8606736411 (l 12581357 19) (l 12952601 17))) (r 13493419 11 (r 13330423 8209 (l 13330409 26) (l 13375903 8716)) (r 13517761 141 (l 13501447 158) .nil)))) (r 14433791 65806 (r 13956611 15 (r 13909989 263311 (r 13850041 32785 (l 13522801 524310) (l 13907469 524820)) (r 13942783 33554455 (l 13940231 268) (l 13956043 14))) (r 14088783 17 (r 13959103 8589934619 (l 13957393 12) (l 14088749 15)) (r 14433169 21 (l 14432927 15) (l 14433789 2147485723)))) (r 15345301 8719 (r 14493307 16 (r 14434941 139 (l 14434743 131085) (l 14435327 16)) (r 14548881 1051151 (l 14546291 17825813) (l 14976527 1041))) (r 16014081 32783 (r 15457231 16 (l 15402841 2097298) (l 16014043 13)) (r 16080343 526 (l 16031101 524941) .nil)))))
def rr23 : Cache := (r 11592951 264 rr46 rr47)
def rr11 : Cache := (r 8967089 4211730 rr22 rr23)
def rr5 : Cache := (r 4486021 15 rr10 rr11)
def rr2 : Cache := (r 909247 32794 rr4 rr5)
def rr48 : Cache := (r 18084233 65812 (r 17513471 69646 (r 16249951 8552466 (r 16140279 1170 (r 16123903 17 (l 16121887 557197) (l 16137661 2062)) (r 16248703 8589942811 (l 16233571 20) (l 16248823 24))) (r 16252897 145 (r 16252801 15 (l 16250851 8388634) (l 16252861 23)) (r 16777183 35 (l 16646017 32923) (l 17378553 140307)))) (r 17945989 2572 (r 17889727 32910 (r 17517329 262156 (l 17514163 18) (l 17889601 8205)) (r 17934431 4117 (l 17934429 14) (l 17937607 557072))) (r 18023491 148 (r 18006511 524 (l 17960029 655) (l 18018683 278543)) (r 18075391 33685530 (l 18030521 17) (l 18077537 16777234))))) (r 19396177 2074 (r 18785047 24 (r 18284351 14 (r 18087743 15 (l 18085659 32786) (l 18087913 22)) (r 18609881 4115 (l 18466303 535) (l 18714103 22))) (r 18870141 8718 (r 18792373 535 (l 18792337 2067) (l 18812921 18)) (r 18874311 131085 (l 18872037 262287) (l 18874343 1073741851)))) (r 20249841 168078 (r 20052623 267277 (r 19398619 524315 (l 19396213 21) (l 19900519 2130456)) (r 20056577 21 (l 20056363 2097169) (l 20066091 133263))) (r 20833331 16 (r 20775009 2573 (l 20774973 1041) (l 20775011 69646)) (r 20890591 131089 (l 20839991 16) .nil)))))
def rr49 : Cache := (r 24952831 16 (r 24096451 34078740 (r 21652881 270 (r 21352129 8388756 (r 20912681 4109 (l 20910473 262420) (l 21351661 2129941)) (r 21444607 32788 (l 21444571 8396818) (l 21517757 66575))) (r 23354729 15 (r 23168737 34836 (l 21773559 540686) (l 23192303 16396)) (r 23928577 524434 (l 23363551 2067) (l 23928823 17)))) (r 24370149 131092 (r 24117179 22 (r 24100861 8388637 (l 24097921 23) (l 24114281 16)) (r 24188547 18446 (l 24179403 1292) (l 24369727 15))) (r 24379293 131090 (r 24379203 8212 (l 24374401 142) (l 24379247 262159)) (r 24379391 65555 (l 24379361 4109) .nil)))) (r 27113087 21 (r 26660581 131086 (r 25079311 524303 (r 24966167 66576 (l 24966041 13) (l 25034561 15)) (r 25100287 145 (l 25083391 2067) (l 25161727 23))) (r 26755049 1073758232 (r 26736823 131093 (l 26660863 22) (l 26750173 20)) (r 26901267 10 (l 26788999 17) (l 26986889 15)))) (r 27811481 16 (r 27700097 81945 (r 27691969 131088 (l 27663089 4195346) (l 27700031 14)) (r 27713341 14 (l 27700221 13) (l 27803647 22))) (r 27918123 526 (r 27819983 266254 (l 27815503 2097684) (l 27906737 1041)) (r 28068613 16 (l 27918311 20) .nil)))))
def rr24 : Cache := (r 20904001 32786 rr48 rr49)
def rr50 : Cache := (r 33554167 2077 (r 30688969 20 (r 28985503 15 (r 28865829 8206 (r 28188561 142 (l 28177563 65549) (l 28865791 688655)) (r 28869483 1036 (l 28865957 270) (l 28870619 18))) (r 29094283 15 (r 29092027 32789 (l 28986577 2065) (l 29092351 2074)) (r 29094431 17 (l 29094321 133134) (l 29097947 4117)))) (r 32493697 32783 (r 32247967 21 (r 30809419 14 (l 30805681 26) (l 31271529 134219415)) (r 32251903 17 (l 32251777 524308) (l 32280557 15))) (r 32505793 16 (r 32505727 24 (l 32501857 145) (l 32505763 18)) (r 33292033 22 (l 33288097 21) (l 33548287 29))))) (r 36151293 1179923 (r 36011551 524820 (r 35875087 11 (r 35032577 16 (l 35021243 12) (l 35868229 8211)) (r 35910403 23 (l 35875849 35651603) (l 35924869 2066))) (r 36051811 8391190 (r 36037481 15 (l 36020353 12) (l 36046981 136348181)) (r 36061153 17 (l 36060971 21) (l 36143941 2070)))) (r 36568509 131723 (r 36169961 15 (r 36157951 27 (l 36152867 26) (l 36167753 21237781)) (r 36175803 4259857 (l 36171249 262158) (l 36175871 16))) (r 37224163 2097687 (r 37093093 24 (l 36568941 536936984) (l 37219691 4118)) (r 37453629 18 (l 37224377 4194326) .nil)))))
def rr51 : Cache := (r 46715369 16 (r 40129511 11 (r 38489509 2097173 (r 37740279 278546 (r 37570651 2065 (l 37561633 16) (l 37602813 526)) (r 37744071 131085 (l 37741007 271) (l 37748439 4194322))) (r 39984787 149 (r 38797201 8726 (l 38792539 2130067) (l 38857803 525)) (r 40124443 13 (l 40113083 4194323) (l 40127993 14)))) (r 43032887 10 (r 42699967 14 (r 41877309 16 (l 41695447 16) (l 42697411 8388627)) (r 42704131 26 (l 42703327 16) (l 42704257 524434))) (r 46518379 2097170 (r 43633729 41943189 (l 43040731 32917) (l 46371693 268)) (r 46696891 163861 (l 46680041 4109) .nil)))) (r 49938051 4112 (r 48732419 16406 (r 48228539 21 (r 47857153 19 (l 47848901 16777235) (l 48228331 131089)) (r 48667951 2230801 (l 48550081 524816) (l 48709567 32788))) (r 48758491 15 (r 48746469 17 (l 48740287 145) (l 48752553 4334609)) (r 48758783 262156 (l 48758583 527) (l 49930303 18)))) (r 51824887 19 (r 50200573 13 (r 50063201 16777235 (l 49938431 20) (l 50138623 17)) (r 50320351 165912 (l 50317313 19) (l 50331549 3225419929))) (r 54226173 1049614 (r 53577961 2190 (l 53510143 22) (l 54091207 32783)) (r 54252699 264208 (l 54248833 14) .nil)))))
def rr25 : Cache := (r 37453631 14 rr50 rr51)
def rr12 : Cache := (r 28160229 131084 rr24 rr25)
def rr52 : Cache := (r 65011447 34842 (r 58195857 2191 (r 56377011 2061 (r 55829643 9229 (r 55622891 16 (l 55400377 12) (l 55825241 1048595)) (r 56348099 15 (l 55836601 13) (l 56355141 11))) (r 58182907 144 (r 57741311 4109 (l 56377119 2193) (l 57973339 14)) (r 58188531 2129935 (l 58186459 32916) (l 58188639 8388753)))) (r 64548017 65547 (r 64056387 266381 (r 62703077 1115161 (l 61866331 32781) (l 64056287 17)) (r 64502791 2097171 (l 64224323 266256) (l 64503427 524441))) (r 64979203 2097178 (r 64930057 2191 (l 64549721 13) (l 64946143 2097174)) (r 65003683 527 (l 64983427 524308) (l 65003713 8207))))) (r 72336931 2129936 (r 71737663 131089 (r 67108351 2097692 (r 66576067 2072 (l 66572383 23) (l 66584449 22)) (r 70011217 2061 (l 69506211 1057040) (l 70056323 4194577))) (r 72095033 4210709 (r 71780491 651 (l 71751571 13) (l 72072031 131090)) (r 72315391 524306 (l 72302583 17825814) (l 72334721 16)))) (r 74551831 8391186 (r 74177413 20 (r 72349183 2097171 (l 72343423 15) (l 73858247 11)) (r 74448683 17436 (l 74439737 65813) (l 74546401 33299))) (r 75150811 16 (r 75093943 33554452 (l 74582401 2575) (l 75093979 16)) (r 75485181 10 (l 75196463 1048590) .nil)))))
def rr53 : Cache := (r 100138817 4456466 (r 85767961 528 (r 80265147 271 (r 80210469 12 (r 77585041 32789 (l 76985287 20) (l 77585077 21)) (r 80246009 278545 (l 80226521 4113) (l 80250519 527))) (r 83710661 13 (r 83390743 28 (l 82701631 33685528) (l 83650793 4198418)) (r 85395391 32780 (l 85394753 16) (l 85408513 8205)))) (r 97517181 22 (r 93404671 34079383 (r 93354073 131084 (l 86081461 163857) (l 93389377 14)) (r 96468233 5242900 (l 96075043 131083) (l 97473157 144))) (r 99864291 4616 (r 97517289 32910 (l 97517183 16) (l 99856417 19)) (r 99876737 19 (l 99876099 655379) .nil)))) (r 110667881 14 (r 100663097 278552 (r 100644861 4118 (r 100335583 131091 (l 100278271 33587219) (l 100628483 1048591)) (r 100650623 16782357 (l 100646911 137438961695) (l 100662501 18875026))) (r 107019151 20 (r 106643249 262163 (l 102811763 16396) (l 106999033 8205)) (r 108453879 525 (l 108112651 527) (l 110659049 16399)))) (r 111655097 65555 (r 111541421 269 (r 110854213 14 (l 110800127 16) (l 111087583 2097170)) (r 111632383 17 (l 111618757 2191) (l 111648281 17825810))) (r 115445399 19 (r 111673131 131087 (l 111659073 4194324) (l 111673343 274)) (r 115462177 12 (l 115459129 13) .nil)))))
def rr26 : Cache := (r 76974319 524 rr52 rr53)
def rr54 : Cache := (r 143503777 12 (r 128112393 262160 (r 116377099 163853 (r 116013019 11 (r 115480219 11 (l 115474369 131603) (l 115482623 4117)) (r 116365813 12 (l 116354243 65808) (l 116372917 18))) (r 116391603 65550 (r 116377617 33804 (l 116377277 1037) (l 116391047 16394)) (r 116391713 11 (l 116391677 271) (l 123657811 14)))) (r 129891361 524301 (r 129121151 270 (r 129006853 19 (l 128958721 526479) (l 129102991 2623504)) (r 129122193 273 (l 129121711 20) (l 129860113 131083))) (r 133168771 131099 (r 130022401 10252 (l 129950473 527) (l 133152769 2684487705)) (r 140115809 4194325 (l 140084801 18) (l 143473423 528))))) (r 150339583 2097170 (r 147734401 526356 (r 144671081 10 (r 144208313 4108 (l 144099257 20) (l 144605171 15)) (r 147707477 1048600 (l 144702463 12) (l 147730423 27))) (r 148897663 27 (r 148373221 25 (l 148354543 18) (l 148879403 81937)) (r 150187903 525 (l 149790909 524302) (l 150338983 26)))) (r 155188027 18 (r 150964223 4108 (r 150961053 8721 (l 150951939 524) (l 150964031 12)) (r 153976831 33554451 (l 153970591 533) (l 155170303 8213))) (r 166717301 11 (r 160450841 1052692 (l 159166613 16398) (l 160530429 4458513)) (r 170811161 9 (l 167475723 524) .nil)))))
def rr55 : Cache := (r 200555743 531 (r 195011049 270348 (r 192127363 131084 (r 186809341 537010205 (r 185350783 2097168 (l 171556531 35659795) (l 185484589 524301)) (r 186837809 18 (l 186834943 17) (l 186907913 278543))) (r 194921743 16 (r 192805441 2583 (l 192413329 146) (l 194060887 32785)) (r 194950281 524305 (l 194946313 13) (l 194975743 531)))) (r 199728201 524431 (r 195034351 10251 (r 195033983 16396 (l 195032063 4111) (l 195034341 205067)) (r 199717149 262290 (l 199708897 524307) (l 199721089 2066))) (r 200519821 2228239 (r 199753471 524306 (l 199753347 270) (l 200277443 1038)) (r 200548351 33554451 (l 200523871 2105359) .nil)))) (r 223346049 16523 (r 213286783 531 (r 201325053 262416 (r 201281407 2072 (l 201261061 15) (l 201325001 275)) (r 212222641 131097 (l 201326143 21) (l 212352001 19))) (r 222148111 40969 (r 216915473 66831 (l 214038943 14) (l 221304689 19)) (r 222559823 4194579 (l 222514693 24) (l 223223887 147)))) (r 232755231 13 (r 231892579 15 (r 223655493 2113552 (l 223346191 655) (l 230893687 144)) (r 232731739 141 (l 232024927 8390686) (l 232755123 65549))) (r 247314817 139 (r 232783871 4114 (l 232783169 4195345) (l 246475577 4109)) (r 256181987 335560728 (l 256092211 15) .nil)))))
def rr27 : Cache := (r 171525451 524815 rr54 rr55)
def rr13 : Cache := (r 115468527 262542 rr26 rr27)
def rr6 : Cache := (r 55391431 32781 rr12 rr13)
def rr56 : Cache := (r 320841281 4369 (r 295460863 16 (r 286949441 268435479 (r 260045791 8554516 (r 258244383 1035 (l 257950081 14) (l 259979263 8209)) (r 266305411 8388753 (l 260046847 22) (l 280214013 65548))) (r 288288233 1040 (r 287364709 523 (l 287124163 13) (l 288092407 16)) (r 288463423 19 (l 288375847 17) (l 289342139 18)))) (r 300565171 2576 (r 297793241 280 (r 296746159 2097170 (l 296710501 141) (l 297758947 2064)) (r 298212637 10 (l 297793303 530) (l 300560671 16))) (r 307848133 24 (r 301006749 1036 (l 300677947 557070) (l 301940733 66574)) (r 310339423 33554454 (l 307945471 8208) (l 310377607 24))))) (r 385565281 533016 (r 341636059 524304 (r 341622251 15 (r 341581567 143 (l 331962887 17) (l 341599673 66578)) (r 341626937 13 (l 341626591 12) (l 341635969 2129940))) (r 373719169 655380 (r 344323517 16648 (l 344284111 523) (l 373561921 8204)) (r 384302371 16 (l 373720169 262159) (l 384303103 25)))) (r 402497551 133137 (r 399506313 67085 (r 389853209 14 (l 385875209 18) (l 399456529 532496)) (r 401023261 11 (l 399506567 65549) (l 401285281 8211))) (r 402651967 134250518 (r 402603647 262157 (l 402513931 14) (l 402650111 65551)) (r 426335743 14 (l 424724969 16) .nil)))))
def rr57 : Cache := (r 519825433 8212 (r 465416971 526479 (r 446692989 18444 (r 445865947 32783 (r 443203203 14 (l 443199487 13) (l 445811557 13)) (r 446593337 16395 (l 445865983 2097178) (l 446638209 24589))) (r 461928127 32784 (r 451016949 524 (l 446693371 34830) (l 461928091 524)) (r 463768027 11 (l 461930493 4111) (l 465400591 2097175)))) (r 494628163 139276 (r 465510909 32787 (r 465463477 17 (l 465463441 649) (l 465510209 14)) (r 465564081 12297 (l 465534463 15) (l 465567743 20498))) (r 516486811 8388757 (r 516484603 131597 (l 516026527 149) (l 516484607 1041)) (r 519568417 13 (l 519503011 2105362) .nil)))) (r 578416323 2109458 (r 536866807 8388636 (r 520029463 9 (r 519962623 131607 (l 519958657 144) (l 520022017 2061)) (r 532610821 8914963 (l 520092673 2097680) (l 532672417 18))) (r 574367461 10 (r 560428023 1035 (l 560337121 2064) (l 574366753 8716)) (r 576760193 16 (l 574802149 535) (l 576976601 65556)))) (r 593492863 16 (r 578807743 15 (r 578713601 268 (l 578527231 33562646) (l 578719721 12)) (r 590938111 10389 (l 590813527 138) (l 593420719 131601))) (r 601202011 136316950 (r 596425147 11 (l 596414647 10) (l 601131007 18)) (r 601355857 14 (l 601354783 8207) .nil)))))
def rr28 : Cache := (r 427789183 2097686 rr56 rr57)
def rr58 : Cache := (r 802193407 22 (r 741399583 12 (r 669152321 274 (r 620677663 526 (r 615778171 12 (l 603844221 133131) (l 615902629 524)) (r 636667923 16401 (l 620755771 8398866) (l 668789467 141))) (r 683244431 10 (r 683157953 65553 (l 670036987 32782) (l 683163133 17)) (r 683253211 163858 (l 683244857 272) (l 683271811 8203)))) (r 771226177 20 (r 747344131 14 (r 747126691 148 (l 747122371 21) (l 747237367 15)) (r 768604009 2060 (l 765202303 131603) (l 771129091 8207))) (r 780137373 1048591 (r 771649537 13 (l 771610601 16777238) (l 771745841 273)) (r 798916233 279309 (l 798835969 2060) (l 799014911 65547))))) (r 858746803 8205 (r 805300211 20 (r 805169153 271 (r 802668511 2066 (l 802224127 15) (l 804978721 11)) (r 805300003 2097171 (l 805203967 8388625) (l 805300007 65556))) (r 852671779 10 (r 849464519 14 (l 805304831 4112) (l 852566593 529)) (r 855580601 11 (l 855578623 20) (l 856162303 131087)))) (r 930955231 529 (r 893186603 16 (r 886799743 131599 (l 886402553 11) (l 891731857 145)) (r 923544399 541710 (l 893241343 33554451) (l 923682049 40977))) (r 931135487 262158 (r 931018269 279570 (l 930983899 525) (l 931132821 8390674)) (r 1031669641 8854 (l 1024903589 16400) .nil)))))
def rr59 : Cache := (r 1231764607 17 (r 1157101409 14 (r 1073602561 147 (r 1039603783 15 (r 1039135843 16 (l 1038999817 17) (l 1039587403 13)) (r 1039917313 12 (l 1039786243 9) (l 1040179177 12))) (r 1156604641 2188 (r 1120673633 11 (l 1073733343 2097186) (l 1153953131 16)) (r 1156695843 2097168 (l 1156606111 141) (l 1156840001 65550)))) (r 1191172963 17 (r 1181876221 131085 (r 1157439487 2060 (l 1157368073 17) (l 1181867207 4105)) (r 1186985983 8214 (l 1186978693 13) (l 1191032383 16))) (r 1202190091 525 (r 1191179993 65553 (l 1191178927 19) (l 1201503223 526)) (r 1231674187 13 (l 1202711899 32779) .nil)))) (r 1542443527 12 (r 1377296383 15 (r 1241286619 145 (r 1231764991 524303 (l 1231764727 17) (l 1231805221 145)) (r 1283352761 13 (l 1241504179 15) (l 1377128567 13))) (r 1531428991 131215 (r 1494292321 32779 (l 1377301949 1035) (l 1530404737 526479)) (r 1537022569 523 (l 1531442327 1039) (l 1542265537 11)))) (r 1604452351 8388628 (r 1543492073 4114 (r 1543204867 16 (l 1542450883 20) (l 1543221247 147)) (r 1597832339 10 (l 1559887869 14) (l 1604445943 16))) (r 1610407423 8215 (r 1610251231 2069 (l 1610147873 12) (l 1610283007 16)) (r 1610416127 4194576 (l 1610409967 14) .nil)))))
def rr29 : Cache := (r 1032056737 147 rr58 rr59)
def rr14 : Cache := (r 601522651 32784 rr28 rr29)
def rr60 : Cache := (r 2147477503 2097185 (r 1862256763 139792 (r 1786118143 131089 (r 1712180473 12 (r 1711159873 131602 (l 1610600421 8206) (l 1711161131 10)) (r 1777401343 17 (l 1772806081 2099218) (l 1783463713 16))) (r 1786771967 20 (r 1786482617 17 (l 1786409983 9) (l 1786547201 4111)) (r 1861651507 32913 (l 1847712511 19) (l 1861852987 15)))) (r 2079833983 131089 (r 2064113347 16 (r 1862268607 559117 (l 1862267313 262157) (l 2063585281 140)) (r 2065938431 21 (l 2064113473 10) (l 2079453283 13))) (r 2130434143 17 (r 2080358881 8206 (l 2079846529 8) (l 2080366303 8220)) (r 2147074051 144 (l 2130702241 17) (l 2147205121 8207))))) (r 2382346423 16 (r 2314200611 15 (r 2307906617 11 (r 2241380073 17 (l 2147483647 27) (l 2295574657 144)) (r 2313387273 9 (l 2313212221 2062) (l 2314139647 17))) (r 2315231231 271 (r 2314878953 65547 (l 2314760197 11) (l 2314993663 8718)) (r 2382060223 531 (l 2381928377 65551) (l 2382345857 1038)))) (r 2463624613 8204 (r 2463057067 32783 (r 2405423539 11 (l 2403007291 10377) (l 2462768683 15)) (r 2463314479 19 (l 2463217303 13) (l 2463319051 14))) (r 2567214521 4116 (r 2483008987 20 (l 2482573237 32783) (l 2546670221 17825810)) (r 2744905087 8390801 (l 2679724029 2097681) .nil)))))
def rr61 : Cache := (r 4159700983 14 (r 3221200029 132109 (r 3086984191 13 (r 3084522247 14 (r 3060809473 8206 (l 3060809347 20) (l 3062857981 13)) (r 3086442493 16 (l 3084529603 14) (l 3086983363 8204))) (r 3220545541 2061 (r 3208749151 131213 (l 3118635283 10) (l 3220289603 16397)) (r 3220695041 13 (l 3220676611 32913) (l 3220827647 1038)))) (r 4128227329 32781 (r 3572744921 17 (r 3410271973 529 (l 3221219327 4363) (l 3455972827 11)) (r 3723935707 32790 (l 3573539979 8719) (l 3724534589 19))) (r 4159168771 8715 (r 4156522561 523 (l 4156023049 140) (l 4158645193 11)) (r 4159689091 2062 (l 4159668223 19) .nil)))) (r 4830849021 12 (r 4592059777 2060 (r 4261412863 23 (r 4260888607 13 (l 4260632449 15) (l 4261379209 131220)) (r 4294434817 17 (l 4294148101 526353) (l 4591214211 11))) (r 4726900757 83211 (r 4629472361 276 (l 4615812737 17039380) (l 4629569023 538)) (r 4747942789 14 (l 4727500831 164374) (l 4764692921 14)))) (r 5509213531 524309 (r 4965421303 18 (r 4926724939 2062 (l 4926104737 10) (l 4927244527 12)) (r 5466172837 14 (l 4966041727 26) (l 5508537911 12))) (r 6237487843 11 (r 5978658841 16 (l 5977899007 2067) (l 6169772641 33293)) (r 6391302429 16 (l 6390684577 8) .nil)))))
def rr30 : Cache := (r 2988583921 15 rr60 rr61)
def rr62 : Cache := (r 9528287233 11 (r 7449026961 8 (r 6442432511 267 (r 6441353221 33296 (r 6440609921 4109 (l 6440345761 657421) (l 6441005023 21)) (r 6442431487 142 (l 6441383939 18) (l 6442432509 32784))) (r 7145930681 15 (r 6820543663 14 (l 6442450941 34832) (l 7145924609 9)) (r 7447119041 268435735 (l 7388588587 11) (l 7447641847 32915)))) (r 8522760703 15 (r 8318329609 14 (r 8256453769 11 (l 7449083903 15) (l 8318158873 10)) (r 8522758417 13 (l 8321465311 654) (l 8522760577 18))) (r 8965432507 524431 (r 8588861443 15 (l 8588345347 15) (l 8588877823 19)) (r 9494165221 16 (l 9454982741 21) (l 9495829261 32780))))) (r 12882804607 2064 (r 12782157697 524307 (r 11958919201 18 (r 11018436607 14 (l 10931182411 12) (l 11955863551 146)) (r 12347805697 12 (l 12297675139 524430) (l 12347936561 11))) (r 12879905251 8202 (r 12784238589 16399 (l 12784213319 17) (l 12835070047 18)) (r 12882255877 14 (l 12881223937 13) (l 12882796543 131089)))) (r 17176674313 131089 (r 14895283693 17 (r 12884862973 2097173 (l 12883310591 10) (l 12884877307 15)) (r 16638545953 8204 (l 16633644163 12) (l 16642930621 16))) (r 18910003201 13 (r 17933697021 32779 (l 17930970737 16) (l 18909744241 524304)) (r 19055411203 524 (l 18910019551 131598) .nil)))))
def rr63 : Cache := (r 68718821377 32781 (r 34355273761 10 (r 25764036607 138 (r 23911595647 13 (r 19864071859 8205 (l 19861798783 15) (l 19864184671 32785)) (r 24695866889 23 (l 24679236193 131085) (l 25764019711 15))) (r 33277345663 13 (r 25769730047 268 (l 25764487183 13) (l 33272825881 8203)) (r 33285865471 131086 (l 33285860863 524) (l 34355150881 12)))) (r 51528073213 13 (r 44073016963 2097168 (r 38117543297 273 (l 37815016081 145) (l 39728133691 11)) (r 49392123881 268435478 (l 49385287747 32782) (l 51528039391 524818))) (r 66571993057 14 (r 59583644689 144 (l 51539607551 18) (l 66571722487 32782)) (r 68710170691 524302 (l 68182084489 16) .nil)))) (r 137437872127 524310 (r 98782916611 13 (r 76235067353 19 (r 74051485567 13 (l 68718952447 17) (l 75639554047 13)) (r 79456894939 527 (l 79456667611 131083) (l 98716384321 11))) (r 136364134561 8421403 (r 103058112511 2228752 (l 103056078847 8388625) (l 103078920187 524432)) (r 137422045183 525 (l 137421905953 15) (l 137437511683 526)))) (r 272729642881 33562650 (r 176270883913 2097168 (r 152471338937 17 (l 152470902713 1065234) (l 157672275931 16)) (r 206156857341 65547 (l 199715176447 15) (l 206158430111 12))) (r 549683986633 14 (r 274842255427 32778 (l 272730423169 16) (l 274842779647 17)) (r 1099503239167 14 (l 549686607871 524308) .nil)))))
def rr31 : Cache := (r 19706628481 8204 rr62 rr63)
def rr15 : Cache := (r 6392106723 4107 rr30 rr31)
def rr7 : Cache := (r 1610600063 14 rr14 rr15)
def rr3 : Cache := (r 256224667 32781 rr6 rr7)
def rr1 : Cache := (r 16121761 32795 rr2 rr3)

def table := rr1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate rr32=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate rr33=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate rr16=true := checked_node (by decide +kernel) verified32 verified33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate rr34=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate rr35=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate rr17=true := checked_node (by decide +kernel) verified34 verified35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate rr8=true := checked_node (by decide +kernel) verified16 verified17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate rr36=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate rr37=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate rr18=true := checked_node (by decide +kernel) verified36 verified37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate rr38=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate rr39=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate rr19=true := checked_node (by decide +kernel) verified38 verified39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate rr9=true := checked_node (by decide +kernel) verified18 verified19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate rr4=true := checked_node (by decide +kernel) verified8 verified9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate rr40=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate rr41=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate rr20=true := checked_node (by decide +kernel) verified40 verified41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate rr42=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate rr43=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate rr21=true := checked_node (by decide +kernel) verified42 verified43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate rr10=true := checked_node (by decide +kernel) verified20 verified21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate rr44=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate rr45=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate rr22=true := checked_node (by decide +kernel) verified44 verified45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate rr46=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate rr47=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate rr23=true := checked_node (by decide +kernel) verified46 verified47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate rr11=true := checked_node (by decide +kernel) verified22 verified23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate rr5=true := checked_node (by decide +kernel) verified10 verified11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate rr2=true := checked_node (by decide +kernel) verified4 verified5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate rr48=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate rr49=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate rr24=true := checked_node (by decide +kernel) verified48 verified49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate rr50=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate rr51=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate rr25=true := checked_node (by decide +kernel) verified50 verified51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate rr12=true := checked_node (by decide +kernel) verified24 verified25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate rr52=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate rr53=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate rr26=true := checked_node (by decide +kernel) verified52 verified53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate rr54=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate rr55=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate rr27=true := checked_node (by decide +kernel) verified54 verified55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate rr13=true := checked_node (by decide +kernel) verified26 verified27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate rr6=true := checked_node (by decide +kernel) verified12 verified13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate rr56=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate rr57=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate rr28=true := checked_node (by decide +kernel) verified56 verified57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate rr58=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate rr59=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate rr29=true := checked_node (by decide +kernel) verified58 verified59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate rr14=true := checked_node (by decide +kernel) verified28 verified29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate rr60=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate rr61=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate rr30=true := checked_node (by decide +kernel) verified60 verified61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate rr62=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate rr63=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate rr31=true := checked_node (by decide +kernel) verified62 verified63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate rr15=true := checked_node (by decide +kernel) verified30 verified31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate rr7=true := checked_node (by decide +kernel) verified14 verified15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate rr3=true := checked_node (by decide +kernel) verified6 verified7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate rr1=true := checked_node (by decide +kernel) verified2 verified3
theorem all_checked : validate table=true := verified1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.Rows283

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-! A checked memo table for the five parent tests used by a forest cut. -/
namespace OMA.ElevenMemo
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks

inductive Table where
  | empty
  | node (key value : Nat) (left right : Table)

def lookup (p : Nat) : Table → Nat
  | .empty => multFloor p
  | .node key value left right =>
    if p=key then value else if p<key then lookup p left else lookup p right

def correct : Table → Bool
  | .empty => true
  | .node key value left right =>
    value == multFloor key && correct left && correct right

theorem lookup_correct {t : Table} (h : correct t=true) (p : Nat) :
    lookup p t = multFloor p := by
  induction t with
  | empty => rfl
  | node key value l r hl hr =>
    simp only [correct,Bool.and_eq_true,beq_iff_eq] at h
    by_cases eq : p=key
    · subst p; simpa [lookup] using h.1.1
    · simp only [lookup,if_neg eq,hl h.1.2,hr h.2,ite_self]

theorem correct_node {k v l r} (h : v=multFloor k)
    (hl : correct l=true) (hr : correct r=true) : correct (.node k v l r)=true := by
  simp [correct,h,hl,hr]

def priced (t : Table) (on : Bool) (p : Nat) : Nat :=
  if on then shifted p (lookup p t) else p

private theorem price_eq {t : Table} (ok : correct t=true) (s : Node) (p : Nat) :
    priced t (enabled s) p = effect s p := by simp [priced,effect,lookup_correct ok]

def floors (t : Table) (s : Node) (ps : List Nat) (c : Nat) : Prices :=
  let on := enabled s
  let stages := ps.map (fun p => (spent s p,priced t on p))
  let start := s.openPrimes.map (fun r => (r,c+1))
  let first := stages.foldl (fun acc item => match item.1 with
    | [r] => lowerAt acc r item.2 | _ => acc) start
  stages.foldl (fun acc item => match item.1 with
    | _::_::_ => match bestSlot item.1 acc with
      | some (r,_) => lowerAt acc r item.2
      | none => acc
    | _ => acc) first

theorem floors_eq {t : Table} (ok : correct t=true) (s : Node) (xs : List Nat) (c : Nat) :
    floors t s xs c = prices s xs c := by
  simp only [floors,prices,price_eq ok] <;> rfl

def validMemo (t : Table) (s : Node) (xs : List Nat) (c : Nat) (ps : Prices) (rich : Bool) : Bool :=
  let on := enabled s
  ps.map Prod.fst == s.openPrimes && ps.all (fun (_,l) => 2 ≤ l && l ≤ c+1) &&
  xs.all (fun p => (spent s p).isEmpty ||
    ps.any (fun (r,l) => (p+1)%r==0 && (l ≤ p || (rich && l ≤ priced t on p))))

def loss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps := x::xs
  let prices := if codes.isEmpty then floors t s ps scan else s.openPrimes.zip (codes.map (decode scan ps))
  let v := upper s ps x scan prices
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    validMemo t s ps scan prices rich

theorem loss_eq {t : Table} (ok : correct t=true) : loss t = ElevenParentRapid.GuidedFull.failure := by
  funext s c rich codes x xs
  simp only [loss,ElevenParentRapid.GuidedFull.failure,getPrices,validMemo,
    ElevenParentRapid.GuidedFull.valid,floors_eq ok,price_eq ok] <;> rfl

def test (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || loss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => test t pool side refs k (after s p) node)

theorem test_eq {t : Table} (ok : correct t=true) (pool : Pool) (side : Bool)
    (refs : List Point) (k : Nat) (s : Node) (tree : Tree) :
    test t pool side refs k s tree = checkWith pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids =>
      simp only [test,checkWith,loss_eq ok,ih] <;> rfl

end OMA.ElevenMemo

/-! In a sorted list of positive prime slots, a partial product that already
exceeds the horizon cannot acquire any later prime. The original dyadic row
for the current product is still required. -/
namespace OMA.ElevenSortedCatalogue
open ElevenCensusReplay Rows283.RowCache

def orderedFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | c::cs => lo≤c && orderedFrom c cs

private theorem lower {lo : Nat} {xs : List Nat} (ok : orderedFrom lo xs=true) :
    ∀c∈xs, lo≤c := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [orderedFrom,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro c mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    · exact ok.1.trans (ih ok.2 c tail)

private theorem only_row (emit : Nat→List Nat) (h d : Nat) (xs : List Nat)
    (large : ∀x∈xs,h<x*d) : Fast.walk emit h xs d=emit d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [Fast.walk,if_neg (Nat.not_le_of_gt (large x List.mem_cons_self))]
      using ih (fun y hy=>large y (List.mem_cons_of_mem _ hy))

def walk (emit : Nat→List Nat) (h : Nat) : List Nat→Nat→List Nat
  | [],d => emit d
  | x::xs,d =>
    let next := x*d
    if next≤h then walk emit h xs d ++ walk emit h xs next else emit d

theorem walk_eq (emit : Nat→List Nat) (h : Nat) {lo : Nat} (xs : List Nat) (d : Nat)
    (sorted : orderedFrom lo xs=true) : walk emit h xs d=Fast.walk emit h xs d := by
  induction xs generalizing lo d with
  | nil => rfl
  | cons x xs ih =>
    have tail := (Bool.and_eq_true_iff.mp sorted).2
    by_cases small : x*d≤h
    · simp only [walk,Fast.walk,if_pos small,ih d tail,ih (x*d) tail]
    · simp only [walk,Fast.walk,if_neg small]
      apply Eq.symm
      apply only_row
      intro y mem
      exact (Nat.lt_of_not_ge small).trans_le (Nat.mul_le_mul_right d (lower tail y mem))

def choices (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if orderedFrom 1 s.openPrimes then
    (walk (Fast.emit side s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)
  else Rows283.choices side s lo hi

theorem choices_eq_reference (side : Bool) (s : Node) (lo hi : Nat) :
    choices side s lo hi=ElevenCensusReplay.choices side s lo hi := by
  rw [←Rows283.choices_eq_reference]
  unfold choices
  split
  · rename_i sorted
    have no : ¬s.openPrimes.contains 0=true := by
      intro yes
      have := lower sorted 0 (List.contains_iff_mem.mp yes)
      omega
    simp only [Rows283.choices,Fast.choices,if_neg no,walk_eq _ _ _ _ sorted]
  · rfl
end OMA.ElevenSortedCatalogue

/-! The Mersenne contribution is constant between consecutive known Mersenne
primes below the dynamic threshold. The normalized tails have at most one
remaining factor of three. Both specializations equal the original bounds. -/
namespace OMA.ElevenFastBounds
open ElevenCensusReplay ElevenMemo ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks

def tail (x : Nat) : Ratio :=
  if x>2305843009213693951 then mersenneTail x else
  if x≤127 then mersenneTail x else
  if x≤8191 then ⟨3213876088517980551083924184682325205044405987565585670602752,3213030163139858352141563117046548855032549601362634908500000⟩ else
  if x≤131071 then ⟨392318858461667547739736838950479151006397215279002157056,392311375230751935548420405011788626988101294427672150000⟩ else
  if x≤524287 then ⟨2993155353253689176481146537402947624255349848014848,2993143932484565007617459411091696246189832108245000⟩ else
  if x≤2147483647 then ⟨5708990770823839524233143877797980545530986496,5708990765506927531189960081123082146366357500⟩ else
  ⟨2658455991569831745807614120560689152,2658455991569831741195928102133301250⟩
private theorem tail_eq (x : Nat) : tail x=mersenneTail x := by
  by_cases large : x>2305843009213693951
  · simp only [tail,if_pos large]
  by_cases small : x≤127
  · simp only [tail,if_neg large,if_pos small]
  by_cases upto4 : x≤8191
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : x≤8191 := by omega
    have k5 : x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto5 : x≤131071
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto6 : x≤524287
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : ¬x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto7 : x≤2147483647
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : ¬x≤131071 := by omega
    have k6 : ¬x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  have k0 : ¬x≤3 := by omega
  have k1 : ¬x≤7 := by omega
  have k2 : ¬x≤31 := by omega
  have k3 : ¬x≤127 := by omega
  have k4 : ¬x≤8191 := by omega
  have k5 : ¬x≤131071 := by omega
  have k6 : ¬x≤524287 := by omega
  have k7 : ¬x≤2147483647 := by omega
  have k8 : x≤2305843009213693951 := by omega
  simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl

def upperBound (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start := P.foldl (fun v x=>includePath v x.2) (tail first)
  if s.parts=[] then start else
  if s.parts=[1] then smoothCap ps s C start 1 else
  [1,2,3,4,5].foldl (smoothCap ps s C) start

private theorem upper_eq (s : Node) (ps : List Nat) (x C : Nat) (P : Prices) :
    upperBound s ps x C P=ElevenParentRapid.upper s ps x C P := by
  unfold upperBound ElevenParentRapid.upper
  rw [tail_eq]
  by_cases empty : s.parts=[]
  · simp [empty,smoothCap]
  by_cases one : s.parts=[1]
  · simp [one,smoothCap]
  · simp only [if_neg empty,if_neg one]
def quickLoss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps := x::xs
  let prices := if codes.isEmpty then floors t s ps scan else s.openPrimes.zip (codes.map (decode scan ps))
  let v := upperBound s ps x scan prices
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    validMemo t s ps scan prices rich

private theorem quickLoss_eq (t : Table) : quickLoss t=ElevenMemo.loss t := by
  funext s c rich codes x xs
  simp only [quickLoss,ElevenMemo.loss,upper_eq]
def quickTest (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || quickLoss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => quickTest t pool side refs k (after s p) node)

theorem quickTest_eq (t : Table) (pool : Pool) (side : Bool) (refs : List Point) (k : Nat) (s : Node) (tree : Tree) :
    quickTest t pool side refs k s tree=ElevenMemo.test t pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids =>
      simp only [quickTest,ElevenMemo.test,quickLoss_eq,ih] <;> rfl

end OMA.ElevenFastBounds

/-! The frequently used multipliers from the minimum-71 forest.
Each stored multiplier is proved equal to the reference calculation. -/
namespace OMA.ElevenResidual283Memo
open ElevenMemo
private def l (p k : Nat) := Table.node p k .empty .empty
private abbrev n := Table.node
private def m8 := (n 963331 23 (n 253951 1 (n 56827 23 (n 24571 1 (n 9187 16 (n 3967 1 (n 2971 4 (l 1471 23) (l 3547 23)) (n 7933 4 (l 7927 23) (l 8803 4))) (n 13627 1 (n 12241 1 (l 11743 23) (l 13063 23)) (n 18793 4 (l 16381 23) (l 24481 23)))) (n 40801 23 (n 35311 1 (n 28351 1 (l 27253 23) (l 28411 1)) (n 36067 23 (l 35323 23) (l 37591 1))) (n 49141 16 (n 45631 23 (l 45613 23) (l 48991 23)) (n 56767 16 (l 52963 23) (l 56821 23))))) (n 126943 23 (n 75181 16 (n 70183 23 (n 63463 23 (l 62983 23) (l 63487 23)) (n 70423 23 (l 70351 23) (l 70621 1))) (n 98047 23 (n 95203 4 (l 94207 23) (l 97927 23)) (n 109987 23 (l 108631 23) (l 113647 23)))) (n 195967 23 (n 144271 23 (n 141241 1 (l 140863 23) (l 141307 23)) (n 168127 1 (l 150343 4) (l 182431 23))) (n 216967 23 (n 211153 23 (l 207721 23) (l 211867 16)) (n 251623 23 (l 218047 23) .empty))))) (n 587263 23 (n 417763 4 (n 325747 23 (n 282481 4 (n 281887 23 (l 262111 1) (l 282427 16)) (n 282577 23 (l 282487 1) (l 291337 23))) (n 364687 1 (n 326737 1 (l 326323 4) (l 336253 23)) (n 391711 1 (l 380287 23) (l 404983 23)))) (n 524221 23 (n 452953 23 (n 434431 23 (l 423883 23) (l 434803 23)) (n 483367 16 (l 453631 23) (l 507901 23))) (n 564973 23 (n 560827 23 (l 547363 23) (l 563131 23)) (n 579583 4 (l 565183 23) (l 582601 1))))) (n 783421 4 (n 680443 23 (n 653473 23 (n 626887 23 (l 589711 1) (l 652831 16)) (n 654067 23 (l 653503 23) (l 654127 23))) (n 755791 16 (n 729373 23 (l 724153 4) (l 730111 16)) (n 761623 23 (l 760567 1) (l 761731 23)))) (n 867871 4 (n 832687 23 (n 786271 23 (l 783487 23) (l 830887 16)) (n 845083 23 (l 843823 23) (l 847423 23))) (n 908287 23 (n 905833 4 (l 880303 4) (l 906943 23)) (n 909247 23 (l 909151 23) .empty)))))) (n 2613901 23 (n 1672063 23 (n 1175743 23 (n 1127263 23 (n 1048573 23 (n 1015423 4 (l 966661 4) (l 1048447 1)) (n 1095043 23 (l 1094671 16) (l 1126627 1))) (n 1165201 23 (n 1129951 4 (l 1127311 4) (l 1163263 23)) (n 1173343 4 (l 1169683 23) (l 1174231 23)))) (n 1519711 23 (n 1253683 23 (n 1202743 4 (l 1179421 1) (l 1247611 23)) (n 1306243 23 (l 1302991 23) (l 1448053 23))) (n 1572511 16 (n 1566847 23 (l 1523107 23) (l 1568767 16)) (n 1666303 4 (l 1572607 23) (l 1667647 23))))) (n 2243623 23 (n 2005903 23 (n 1814431 23 (n 1735807 1 (l 1729843 4) (l 1751851 1)) (n 1816543 23 (l 1816063 23) (l 1933471 23))) (n 2096893 23 (n 2029567 16 (l 2016943 23) (l 2031103 4)) (n 2236153 23 (l 2189281 23) (l 2243281 23)))) (n 2339263 4 (n 2259871 23 (n 2253253 23 (l 2252251 16) (l 2259847 23)) (n 2329687 23 (l 2259967 23) (l 2330641 4))) (n 2508283 23 (n 2405791 1 (l 2358841 4) (l 2508223 23)) (n 2610583 4 (l 2530873 23) .empty))))) (n 4380547 23 (n 3380731 23 (n 3120643 23 (n 2991103 4 (n 2718907 1 (l 2690047 1) (l 2897263 23)) (n 3044347 16 (l 3034441 23) (l 3047167 16))) (n 3318001 23 (n 3135487 16 (l 3121087 23) (l 3145327 23)) (n 3374473 23 (l 3342103 4) (l 3379741 1)))) (n 3624223 23 (n 3517441 16 (n 3471487 16 (l 3461257 23) (l 3471613 23)) (n 3523087 1 (l 3522901 23) (l 3608323 23))) (n 3866647 1 (n 3633151 23 (l 3628927 1) (l 3636991 23)) (n 4194271 4 (l 4033591 23) .empty)))) (n 5216767 23 (n 4660807 23 (n 4506511 23 (n 4486681 4 (l 4472431 16) (l 4505791 4)) (n 4636663 23 (l 4521343 23) (l 4660741 23))) (n 4811647 23 (n 4811263 23 (l 4696261 1) (l 4811581 1)) (n 5187547 16 (l 5016433 23) (l 5211523 23)))) (n 5840767 23 (n 5793223 23 (n 5233693 4 (l 5233147 1) (l 5380093 23)) (n 5835007 23 (l 5822821 23) (l 5836927 23))) (n 6090751 23 (n 6073021 4 (l 5978143 23) (l 6087931 23)) (n 6267367 16 (l 6241033 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok8 : correct m8=true := by decide +kernel
private def m9 := (n 20903593 23 (n 12058531 23 (n 8983423 23 (n 7246663 23 (n 6922261 4 (n 6749983 23 (n 6728041 23 (l 6479743 23) (l 6732247 16)) (n 6779743 23 (l 6759481 23) (l 6915823 23))) (n 6971317 23 (n 6925003 23 (l 6924991 23) (l 6942967 23)) (n 7042423 4 (l 6987523 4) (l 7046911 16)))) (n 8041723 23 (n 7702363 23 (n 7257853 23 (l 7255477 16) (l 7273087 23)) (n 7733293 23 (l 7733287 23) (l 8001841 23))) (n 8755267 23 (n 8126401 1 (l 8123383 23) (l 8126431 1)) (n 8757127 1 (l 8756941 23) (l 8976787 23))))) (n 9623167 23 (n 9039487 23 (n 9014287 23 (n 9004927 23 (l 8996863 23) (l 9014143 23)) (n 9018367 16 (l 9014527 16) (l 9037663 23))) (n 9386743 4 (n 9042127 23 (l 9039607 23) (l 9233407 23)) (n 9621943 23 (l 9392521 16) (l 9623161 4)))) (n 10674991 23 (n 10456063 23 (n 10026193 23 (l 9713083 23) (l 10387483 23)) (n 10465087 23 (l 10456351 4) (l 10466047 23))) (n 11629777 23 (n 11582653 23 (l 10675831 1) (l 11585701 23)) (n 12050431 1 (l 11638303 23) .empty))))) (n 16777183 23 (n 13956043 23 (n 13330423 23 (n 12534271 23 (n 12474367 23 (l 12092671 23) (l 12484543 23)) (n 12580093 23 (l 12535807 23) (l 12954091 23))) (n 13503667 23 (n 13452121 4 (l 13417171 4) (l 13501447 1)) (n 13522801 23 (l 13517983 23) (l 13942783 23)))) (n 16121887 1 (n 15467743 23 (n 14087167 23 (l 13959103 23) (l 15413311 4)) (n 16014043 23 (l 15625321 23) (l 16073983 23))) (n 16249951 23 (n 16248703 23 (l 16123903 23) (l 16248823 23)) (n 16252861 23 (l 16252801 23) .empty)))) (n 18771967 16 (n 18023167 23 (n 17519773 23 (n 17510473 23 (l 17497663 23) (l 17515741 16)) (n 17944831 4 (l 17889727 1) (l 17981503 23))) (n 18645127 23 (n 18075391 23 (l 18023491 1) (l 18466303 4)) (n 18714103 23 (l 18711487 23) (l 18726523 4)))) (n 20748751 23 (n 18870727 23 (n 18792373 4 (l 18785047 23) (l 18801403 23)) (n 20056363 23 (l 19396213 23) (l 20066161 23))) (n 20884663 4 (n 20845207 1 (l 20760967 1) (l 20865967 1)) (n 20899597 1 (l 20890591 23) .empty)))))) (n 36051811 4 (n 28985503 23 (n 25100287 1 (n 23928577 1 (n 21444607 23 (n 20932543 23 (l 20914027 23) (l 21351661 23)) (n 23360731 23 (l 21714733 23) (l 23363551 16))) (n 24351727 16 (n 24097921 23 (l 23928823 23) (l 24100861 23)) (n 24952831 23 (l 24369727 23) (l 25083391 16)))) (n 27125827 23 (n 26736823 23 (n 26588383 23 (l 25161727 23) (l 26660863 23)) (n 27035521 1 (l 27003931 4) (l 27115201 1))) (n 27815503 4 (n 27747583 23 (l 27126751 1) (l 27803647 23)) (n 28156927 23 (l 27882163 23) (l 28865791 4))))) (n 32505793 23 (n 32024833 23 (n 29092351 16 (n 29061667 23 (l 29003263 23) (l 29064703 23)) (n 30083551 23 (l 29094283 23) (l 30805681 23))) (n 32251903 23 (n 32121631 23 (l 32062201 16) (l 32243773 23)) (n 32278303 23 (l 32271103 23) (l 32505727 23)))) (n 35892991 23 (n 35029471 16 (n 33548287 23 (l 33292033 23) (l 33554167 16)) (n 35779207 1 (l 35031943 4) (l 35779453 4))) (n 35925151 1 (n 35913727 23 (l 35893447 23) (l 35920057 23)) (n 36046981 4 (l 35959393 23) .empty))))) (n 48228331 23 (n 41799193 23 (n 37429123 23 (n 36283123 4 (n 36157951 23 (l 36069493 23) (l 36171271 16)) (n 37224163 4 (l 36411043 23) (l 37286527 1))) (n 41496967 23 (n 37741567 23 (l 37741471 23) (l 39792943 23)) (n 41695447 23 (l 41691007 23) (l 41738911 4)))) (n 43502527 1 (n 42699967 23 (n 41864191 23 (l 41826871 1) (l 42697411 23)) (n 42704257 1 (l 42703327 23) (l 43278307 23))) (n 46519111 23 (n 46382311 23 (l 46350427 23) (l 46398073 23)) (n 47857153 23 (l 46648351 16) .empty)))) (n 51837823 23 (n 49930303 23 (n 48709567 23 (n 48370687 23 (l 48345343 23) (l 48406507 23)) (n 48748801 4 (l 48740287 1) (l 48758491 23))) (n 50200573 23 (n 50145301 4 (l 50138623 23) (l 50200543 23)) (n 51816367 23 (l 50320351 16) (l 51824887 23)))) (n 55623103 23 (n 53808487 1 (n 53176831 23 (l 53090623 23) (l 53510143 23)) (n 54091207 23 (l 54075871 1) (l 55378087 23))) (n 56320447 23 (n 56279071 23 (l 55760923 23) (l 56313343 23)) (n 57735163 23 (l 56339383 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok9 : correct m9=true := by decide +kernel
private def m4 := (n 6290047 1 m8 m9)
set_option maxRecDepth 100000 in
private theorem ok4 : correct m4=true := correct_node (by decide +kernel) ok8 ok9
private def m10 := (n 144052087 23 (n 93404671 1 (n 76985287 23 (n 71841247 23 (n 66572383 23 (n 64555471 1 (n 64186663 23 (l 58006231 23) (l 64502791 23)) (n 65003713 23 (l 64946143 23) (l 65011447 16))) (n 70061503 23 (n 70043647 23 (l 67108351 4) (l 70055287 23)) (n 71779327 23 (l 71737663 23) (l 71781223 23)))) (n 72343423 23 (n 72113563 23 (n 72072031 23 (l 71850301 23) (l 72080803 23)) (n 72315391 23 (l 72147967 16) (l 72336931 23))) (n 74580511 1 (n 74573053 23 (l 72349183 23) (l 74579551 16)) (n 75093943 23 (l 74907907 23) (l 75480511 16))))) (n 83616151 23 (n 82703923 23 (n 79969573 4 (n 79847167 23 (l 77585077 23) (l 79908727 23)) (n 80262943 4 (l 80209267 23) (l 81002611 4))) (n 82997293 23 (n 82994083 23 (l 82991197 23) (l 82995007 23)) (n 83335423 4 (l 83061631 23) (l 83390743 23)))) (n 85406647 23 (n 83647231 23 (n 83642791 23 (l 83641891 23) (l 83644543 23)) (n 83653741 16 (l 83650807 23) (l 85395391 23))) (n 87267457 23 (n 86081461 23 (l 85408513 23) (l 86944063 4)) (n 93355543 23 (l 92691583 23) .empty))))) (n 115463827 23 (n 107155921 4 (n 100278271 23 (n 97480573 23 (n 97385983 23 (l 96195103 23) (l 97452031 23)) (n 97492987 23 (l 97487743 23) (l 97509343 23))) (n 103206703 23 (n 100382767 23 (l 100335583 23) (l 100646911 23)) (n 107007223 23 (l 106947583 23) (l 107019151 23)))) (n 110800891 1 (n 107616967 23 (n 107606041 23 (l 107337367 23) (l 107606143 23)) (n 108151741 23 (l 107934031 23) (l 108451963 23))) (n 112496767 23 (n 111632383 23 (l 111087583 23) (l 112274353 4)) (n 112709917 16 (l 112558111 23) .empty)))) (n 129102991 16 (n 123306487 1 (n 116372917 23 (n 115956223 23 (l 115785727 23) (l 116365813 23)) (n 123237823 4 (l 122762407 23) (l 123306367 23))) (n 128248807 1 (n 125003167 1 (l 123732703 23) (l 128029471 1)) (n 128958847 16 (l 128642743 23) (l 129006853 23)))) (n 143473423 4 (n 140107711 1 (n 129121711 23 (l 129110941 23) (l 129860113 23)) (n 143099647 1 (l 140128327 23) (l 143117791 23))) (n 143570047 1 (n 143560981 23 (l 143558647 23) (l 143567911 16)) (n 143680231 1 (l 143573791 16) .empty)))))) (n 222524023 23 (n 186809341 23 (n 153976831 23 (n 149159041 23 (n 144286783 23 (n 144161791 23 (l 144081151 23) (l 144185311 16)) (n 147730423 23 (l 144702463 23) (l 148897663 23))) (n 150339583 23 (n 150300511 4 (l 150187903 4) (l 150338983 23)) (n 150966271 16 (l 150964027 23) (l 153970591 4)))) (n 166199743 23 (n 160483327 16 (n 159204151 16 (l 155170303 23) (l 159260383 23)) (n 165893347 23 (l 160504303 23) (l 166001503 23))) (n 185350783 23 (n 167307487 16 (l 166782691 4) (l 173287423 23)) (n 185596981 1 (l 185383423 23) (l 186076447 23))))) (n 200581207 23 (n 194946313 23 (n 193507393 23 (n 186908671 23 (l 186834943 23) (l 193384447 23)) (n 194232253 23 (l 194204287 16) (l 194522623 23))) (n 195034351 16 (n 194991487 23 (l 194975743 4) (l 195010273 23)) (n 200548351 23 (l 199753471 23) (l 200555743 4)))) (n 216331603 23 (n 201326143 23 (n 200800771 16 (l 200777791 4) (l 201281407 16)) (n 213286783 4 (l 210161551 16) (l 215233903 23))) (n 221512351 23 (n 217013371 23 (l 216904447 23) (l 221318143 4)) (n 222402031 23 (l 221520511 23) .empty))))) (n 286235623 4 (n 247482943 23 (n 230959087 1 (n 225357823 23 (n 223237513 23 (l 222618511 23) (l 223305223 23)) (n 230926327 23 (l 225501151 23) (l 230939647 23))) (n 239624431 23 (n 232024927 16 (l 231543187 23) (l 232479151 23)) (n 246474511 23 (l 245532073 23) (l 246475363 23)))) (n 260045791 16 (n 257917441 23 (n 257183743 4 (l 256899583 23) (l 257293411 4)) (n 258167647 23 (l 258149887 23) (l 259979263 23))) (n 280227967 23 (n 280167583 23 (l 260046847 23) (l 280225291 4)) (n 286194751 23 (l 280228063 23) .empty)))) (n 299423743 23 (n 288375847 23 (n 288092407 23 (n 287287621 16 (l 287113471 23) (l 287704063 23)) (n 288268927 23 (l 288127711 23) (l 288323071 23))) (n 295460863 23 (n 288416383 23 (l 288414487 23) (l 288463423 23)) (n 297793303 4 (l 297758947 16) (l 298330111 23)))) (n 319634911 23 (n 301932031 23 (n 300560671 23 (l 299425663 4) (l 300990463 23)) (n 310339423 23 (l 307945471 23) (l 310377607 23))) (n 331939627 16 (n 321056887 23 (l 320841967 23) (l 330957673 23)) (n 334340647 23 (l 332246527 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok10 : correct m10=true := by decide +kernel
private def m11 := (n 829030231 23 (n 519962623 4 (n 443199487 23 (n 389955583 23 (n 370701823 23 (n 334579711 23 (n 334464607 23 (l 334457503 4) (l 334475263 23)) (n 341626591 23 (l 341581567 1) (l 344284111 4))) (n 384826657 23 (n 373816831 23 (l 373139743 23) (l 384303103 23)) (n 388406593 23 (l 388400647 23) (l 388463143 23)))) (n 426335743 23 (n 401096887 23 (n 399458671 1 (l 390006271 23) (l 400504843 23)) (n 414540031 16 (l 402651967 23) (l 414595837 23))) (n 431790517 23 (n 429125737 23 (l 427789183 4) (l 431736127 23)) (n 442609423 23 (l 434028031 1) (l 442665451 16))))) (n 465416971 1 (n 446693371 16 (n 446165683 23 (n 443453641 23 (l 443203567 23) (l 445865983 23)) (n 446507791 23 (l 446447773 23) (l 446692381 23))) (n 461928127 23 (n 450839671 23 (l 450270367 1) (l 461787373 23)) (n 464052223 4 (l 461929471 1) (l 465042943 23)))) (n 512382007 16 (n 490985917 23 (n 465534463 23 (l 465463477 23) (l 465566707 23)) (n 494629633 23 (l 493225951 23) (l 494930431 4))) (n 516405151 1 (n 514565881 4 (l 512681101 23) (l 516299647 23)) (n 516484603 4 (l 516452863 23) .empty))))) (n 668704831 23 (n 590938111 1 (n 572455423 23 (n 559783423 23 (n 532610821 16 (l 520029463 23) (l 536866807 23)) (n 560513311 23 (l 560434717 23) (l 572398591 23))) (n 575359111 23 (n 574271647 23 (l 574243927 23) (l 574280191 23)) (n 578527231 23 (l 576324607 23) (l 578807743 23)))) (n 601131007 23 (n 596414647 23 (n 593492863 23 (l 593421001 23) (l 596371207 23)) (n 596659207 23 (l 596636167 23) (l 599163583 23))) (n 615794551 16 (n 602013487 16 (l 601354783 23) (l 603856831 23)) (n 664798207 16 (l 620677663 4) .empty)))) (n 747440383 4 (n 696040063 23 (n 670036987 23 (n 668930917 23 (l 668914711 4) (l 669135871 16)) (n 683253247 23 (l 683163133 23) (l 686143687 23))) (n 743742847 23 (n 741399583 23 (l 696077743 23) (l 741606847 23)) (n 747104647 23 (l 745320481 23) (l 747237367 23)))) (n 802193407 23 (n 775783171 4 (n 765202303 4 (l 747633631 1) (l 774044671 23)) (n 779255263 23 (l 776371201 23) (l 779353087 23))) (n 805300003 23 (n 802668511 16 (l 802224127 23) (l 805203967 23)) (n 825651367 23 (l 822494671 23) .empty)))))) (n 1157439487 16 (n 930841621 23 (n 886799743 4 (n 864901207 23 (n 856162303 23 (n 849449983 23 (l 848894161 23) (l 855578623 23)) (n 860848783 23 (l 857247367 16) (l 860851951 23))) (n 885343231 1 (n 867661891 23 (l 865459327 23) (l 885219583 4)) (n 886082047 23 (l 886049407 1) (l 886226827 23)))) (n 901675297 23 (n 892225843 23 (n 890239291 23 (l 887343103 4) (l 890239423 23)) (n 893379931 23 (l 893241343 23) (l 893384053 23))) (n 923836351 4 (n 923707387 23 (l 902028031 4) (l 923794951 23)) (n 927570463 23 (l 923858941 23) (l 930833941 23))))) (n 1039603783 23 (n 1003249231 23 (n 962672527 23 (n 930939913 23 (l 930926881 1) (l 930955231 4)) (n 985902583 23 (l 985898047 16) (l 989861503 23))) (n 1032810301 16 (n 1032053053 23 (l 1024505113 23) (l 1032670591 23)) (n 1032905443 4 (l 1032833023 23) (l 1032973621 23)))) (n 1148063743 23 (n 1120698367 16 (n 1073733343 23 (l 1039917313 23) (l 1112227387 23)) (n 1147787383 23 (l 1120862143 4) (l 1147803583 23))) (n 1152510847 23 (n 1149595807 16 (l 1148469247 23) (l 1149604831 4)) (n 1156606111 1 (l 1153657951 4) .empty))))) (n 1372203607 23 (n 1231764607 23 (n 1192821361 23 (n 1191032383 23 (n 1181876221 23 (l 1181627053 23) (l 1186985983 23)) (n 1191178927 23 (l 1191172963 23) (l 1192799743 23))) (n 1202404087 23 (n 1201503223 4 (l 1197556963 23) (l 1202260831 23)) (n 1202562973 23 (l 1202412901 23) (l 1231615141 23)))) (n 1329600703 23 (n 1283352703 23 (n 1231764991 23 (l 1231764727 23) (l 1274826703 23)) (n 1283367871 4 (l 1283365123 23) (l 1329598267 23))) (n 1337578933 23 (n 1336997887 16 (l 1332863743 23) (l 1336998463 23)) (n 1338411583 23 (l 1338284671 1) .empty)))) (n 1604452351 23 (n 1495245823 23 (n 1484684407 23 (n 1377296383 23 (l 1377294067 23) (l 1396194091 23)) (n 1493865223 23 (l 1493762047 1) (l 1494253381 23))) (n 1543221247 1 (n 1531428991 1 (l 1495263487 23) (l 1542443527 23)) (n 1597737187 23 (l 1560279103 23) (l 1604445943 23)))) (n 1714495681 23 (n 1610409967 23 (n 1610283007 23 (l 1610251231 16) (l 1610407423 23)) (n 1712115583 23 (l 1706294143 23) (l 1714494751 4))) (n 1772163583 23 (n 1727995903 23 (l 1727162071 23) (l 1770733567 23)) (n 1777399807 23 (l 1777393663 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok11 : correct m11=true := by decide +kernel
private def m5 := (n 334393567 23 m10 m11)
set_option maxRecDepth 100000 in
private theorem ok5 : correct m5=true := correct_node (by decide +kernel) ok10 ok11
private def m2 := (n 57987583 23 m4 m5)
set_option maxRecDepth 100000 in
private theorem ok2 : correct m2=true := correct_node (by decide +kernel) ok4 ok5
private def m12 := (n 3459037297 23 (n 2405426461 23 (n 2147205121 23 (n 1861569601 4 (n 1786769527 23 (n 1784672947 23 (n 1780478911 16 (l 1779932227 23) (l 1783463713 23)) (n 1786235587 16 (l 1786118143 23) (l 1786409983 23))) (n 1847672383 23 (n 1803366463 23 (l 1796389663 23) (l 1846509493 23)) (n 1847717887 23 (l 1847712511 23) (l 1855299583 23)))) (n 2049399073 23 (n 1963943671 23 (n 1862256763 4 (l 1862036431 4) (l 1862268607 16)) (n 1971805183 23 (l 1964198527 16) (l 1979854027 23))) (n 2077761823 23 (n 2064113473 23 (l 2063339281 16) (l 2065556707 23)) (n 2080366303 23 (l 2079833983 23) (l 2130434143 23))))) (n 2313212221 16 (n 2289868927 23 (n 2241777151 23 (n 2224302637 23 (l 2147477503 23) (l 2240358943 23)) (n 2241802327 23 (l 2241792031 23) (l 2241879427 16))) (n 2298883687 23 (n 2295574783 23 (l 2289884983 23) (l 2296997701 23)) (n 2307333631 23 (l 2298917671 23) (l 2313209281 23)))) (n 2382060223 4 (n 2314854403 23 (n 2314139647 23 (l 2313367747 23) (l 2314736191 1)) (n 2315230207 16 (l 2314993663 4) (l 2315251711 4))) (n 2386636831 23 (n 2385658591 23 (l 2382346423 23) (l 2386631497 16)) (n 2404521367 23 (l 2402705407 23) .empty))))) (n 2987522623 23 (n 2666487583 23 (n 2568016603 23 (n 2482573237 23 (n 2415427327 23 (l 2415376891 23) (l 2463610441 16)) (n 2559017311 23 (l 2547158227 23) (l 2567964067 23))) (n 2568459583 23 (n 2568290047 23 (l 2568288763 23) (l 2568396031 23)) (n 2665506121 23 (l 2663632417 23) (l 2665668847 23)))) (n 2679077887 23 (n 2675660023 23 (n 2675195647 23 (l 2668286671 23) (l 2675658847 23)) (n 2676609283 23 (l 2676569341 23) (l 2676919711 23))) (n 2754272887 1 (n 2744905087 1 (l 2732979427 23) (l 2754262387 23)) (n 2985494527 1 (l 2981284351 4) .empty)))) (n 3096166663 23 (n 3062857981 23 (n 2989467367 23 (n 2988506623 23 (l 2987524093 23) (l 2988589621 23)) (n 3060809473 23 (l 2990521087 23) (l 3062504923 23))) (n 3086442493 23 (n 3074694967 23 (l 3074031943 23) (l 3084522247 23)) (n 3086984191 23 (l 3086983363 23) (l 3096150271 23)))) (n 3209166847 1 (n 3195665947 1 (n 3120054271 4 (l 3108905983 23) (l 3195474367 16)) (n 3204439087 23 (l 3195669361 16) (l 3208880221 1))) (n 3397634047 23 (n 3212444671 23 (l 3210739711 4) (l 3220676611 1)) (n 3422313463 23 (l 3410065531 1) .empty)))))) (n 4591133311 23 (n 3959750371 23 (n 3606475363 23 (n 3571800223 23 (n 3470647567 23 (n 3470457181 23 (l 3460422421 1) (l 3470475067 16)) (n 3568896493 23 (l 3554803711 23) (l 3569314303 23))) (n 3572747263 23 (n 3572209033 23 (l 3572048707 23) (l 3572498431 23)) (n 3572892607 23 (l 3572883583 23) (l 3573519727 23)))) (n 3723303013 23 (n 3695424727 23 (n 3608112127 23 (l 3607451647 23) (l 3694992841 23)) (n 3715954687 23 (l 3695443903 23) (l 3720347647 23))) (n 3724530703 23 (n 3724083151 23 (l 3723707527 23) (l 3724087291 1)) (n 3945805207 23 (l 3943608901 1) (l 3959443447 23))))) (n 4131876823 23 (n 4116694591 4 (n 4099549087 16 (n 4097693407 23 (l 4002789067 23) (l 4097979103 23)) (n 4116567241 4 (l 4110356671 23) (l 4116694573 23))) (n 4127202943 23 (n 4126683103 23 (l 4126679071 4) (l 4127170561 23)) (n 4131113983 23 (l 4128178687 23) (l 4131295711 23)))) (n 4294148101 16 (n 4160716831 23 (n 4159668223 23 (l 4131888127 23) (l 4159700983 23)) (n 4260888607 23 (l 4160741383 23) (l 4261412863 23))) (n 4578489247 23 (n 4482696703 23 (l 4480717951 23) (l 4484088703 23)) (n 4579770367 23 (l 4579571257 23) .empty))))) (n 5094784831 23 (n 4727500831 4 (n 4612611727 23 (n 4594361311 16 (n 4591208707 23 (l 4591149313 23) (l 4594173151 1)) (n 4598417191 23 (l 4594934023 23) (l 4609655047 23))) (n 4629472381 23 (n 4626777487 23 (l 4612782847 1) (l 4627300351 23)) (n 4680769087 23 (l 4629569023 4) (l 4680843151 23)))) (n 4830753691 23 (n 4809616351 23 (n 4806014581 4 (l 4747365751 23) (l 4806017023 23)) (n 4810274761 23 (l 4809654271 1) (l 4810857511 16))) (n 4965146623 23 (n 4830920671 23 (l 4830855151 23) (l 4927221031 16)) (n 4966041727 23 (l 4965421303 23) .empty)))) (n 5508524491 1 (n 5351433727 23 (n 5135466463 23 (n 5134497343 23 (l 5114799103 23) (l 5134846741 1)) (n 5333330293 23 (l 5136918727 16) (l 5350375423 23))) (n 5353839583 23 (n 5353275391 4 (l 5352992767 23) (l 5353650751 23)) (n 5465595391 4 (l 5465594767 16) (l 5489810173 23)))) (n 5977920373 23 (n 5963274367 23 (n 5936736283 4 (l 5584822447 23) (l 5937229567 16)) (n 5970989053 23 (l 5970235903 4) (l 5977899007 16))) (n 6124998163 23 (n 5979566863 4 (l 5979523063 23) (l 6121618423 23)) (n 6169774111 16 (l 6125778943 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok12 : correct m12=true := by decide +kernel
private def m13 := (n 13689278983 23 (n 9188722687 23 (n 7211441023 4 (n 6820532743 23 (n 6420658807 23 (n 6408105007 23 (n 6241099231 1 (l 6241087483 23) (l 6391074847 23)) (n 6417809407 23 (l 6417498301 16) (l 6418333183 23))) (n 6441664507 16 (n 6441353221 4 (l 6441005023 23) (l 6441639871 1)) (n 6725169631 23 (l 6442431487 1) (l 6795599743 23)))) (n 7082105431 4 (n 6910920703 23 (n 6849292543 23 (l 6821371903 23) (l 6907910143 23)) (n 6941270563 23 (l 6918914971 16) (l 7081756663 23))) (n 7094397943 23 (n 7091220991 23 (l 7089813487 23) (l 7091224831 4)) (n 7109869567 1 (l 7098744823 23) (l 7119752767 23))))) (n 8319974911 16 (n 7447871191 4 (n 7424797663 23 (n 7390887871 4 (l 7212493207 23) (l 7410286591 23)) (n 7446962323 23 (l 7440687103 23) (l 7447641847 1))) (n 8254341631 4 (n 7855774687 23 (l 7448428543 23) (l 8253357127 23)) (n 8263753711 23 (l 8254406143 4) (l 8312046097 23)))) (n 8966893567 23 (n 8522760703 23 (n 8321465311 1 (l 8320475263 23) (l 8522758417 23)) (n 8961088963 23 (l 8588877823 23) (l 8966848507 23))) (n 9158377471 23 (n 8967108607 23 (l 8966897143 23) (l 9156014743 23)) (n 9187960021 23 (l 9159540223 23) .empty))))) (n 10707002377 23 (n 9618085471 23 (n 9260924923 23 (n 9254642521 4 (n 9229263871 23 (l 9224602753 23) (l 9229332031 23)) (n 9260908543 23 (l 9259710463 4) (l 9260920831 23))) (n 9546525991 23 (n 9528286303 23 (l 9261022207 23) (l 9542402047 23)) (n 9612025783 23 (l 9610821631 1) (l 9617520727 1)))) (n 10268853823 23 (n 9663663103 23 (n 9661710271 23 (l 9621714727 23) (l 9661841407 23)) (n 9854179921 1 (l 9853052191 23) (l 10189065727 1))) (n 10647528607 23 (n 10618714801 23 (l 10586102143 23) (l 10636804543 23)) (n 10702894687 1 (l 10702848511 1) .empty)))) (n 12475499263 23 (n 11955863551 1 (n 10979638783 23 (n 10932051967 23 (l 10932050431 23) (l 10932289663 23)) (n 11862393343 23 (l 11018436607 23) (l 11877475171 1))) (n 12314476543 23 (n 12251468143 23 (l 11962138087 23) (l 12296180551 23)) (n 12429805183 23 (l 12346452991 16) (l 12433948861 16)))) (n 12882796543 23 (n 12781635631 23 (n 12482052031 23 (l 12477530047 23) (l 12482197807 23)) (n 12842598721 23 (l 12782677447 23) (l 12879921631 23))) (n 12884877307 23 (n 12883279741 4 (l 12882804607 16) (l 12884862973 23)) (n 13650336331 4 (l 13591572031 23) .empty)))))) (n 18517889443 23 (n 14898167743 4 (n 14778976831 16 (n 13882295407 16 (n 13739183071 23 (n 13698557671 16 (l 13695876223 23) (l 13715957887 23)) (n 13775528743 4 (l 13773492223 23) (l 13825482751 16))) (n 14188795903 23 (n 14165152933 23 (l 13887934573 23) (l 14182381567 23)) (n 14294187871 23 (l 14277300703 23) (l 14360505637 1)))) (n 14893343071 23 (n 14849595391 23 (n 14780201983 23 (l 14779284991 4) (l 14842395487 23)) (n 14881390591 23 (l 14864580607 23) (l 14892556807 23))) (n 14895283693 23 (n 14895038623 23 (l 14894824117 16) (l 14895117823 23)) (n 14897119231 23 (l 14896291447 23) (l 14898054103 23))))) (n 17042530303 23 (n 16527552511 1 (n 15837790207 23 (n 15774436927 23 (l 15704475433 23) (l 15828242431 23)) (n 16396110607 23 (l 16050947503 23) (l 16398448543 23))) (n 16640704543 23 (n 16636749061 23 (l 16624123903 23) (l 16636772863 23)) (n 16642867327 23 (l 16640901127 16) (l 16642930621 23)))) (n 18377449471 23 (n 17930865013 4 (n 17922871807 16 (l 17043546271 23) (l 17930787871 1)) (n 17933786911 23 (l 17933772523 23) (l 17933794303 23))) (n 18456328447 23 (n 18443546623 23 (l 18442354687 23) (l 18456054271 23)) (n 18511291951 23 (l 18509201407 16) .empty))))) (n 21273542623 23 (n 19238617087 16 (n 18910019551 4 (n 18521391103 23 (n 18518254591 16 (l 18517889527 23) (l 18519949303 4)) (n 18907114873 23 (l 18522013687 23) (l 18907603027 1))) (n 19089652081 16 (n 19058862847 23 (l 19056481783 23) (l 19083577951 23)) (n 19221643261 23 (l 19220548063 23) (l 19238464351 1)))) (n 19861779967 1 (n 19706029201 23 (n 19705425367 23 (l 19260909631 16) (l 19705425631 23)) (n 19708097701 23 (l 19706880961 4) (l 19708239871 16))) (n 20542978303 23 (n 19864184671 23 (l 19861798783 23) (l 20533841983 23)) (n 21245216767 23 (l 21171177883 23) .empty)))) (n 23914348543 23 (n 22034183167 23 (n 21412347871 23 (n 21339687601 23 (l 21273611263 23) (l 21339812677 23)) (n 21436892527 23 (l 21413076991 23) (l 21959235967 23))) (n 23724786433 23 (n 22036854271 23 (l 22036831183 23) (l 22339531651 23)) (n 23911595647 23 (l 23908808191 23) (l 23911727101 23)))) (n 24935272447 23 (n 24503077231 16 (n 24486477823 23 (l 23924212771 16) (l 24502937023 4)) (n 24595350277 23 (l 24595328287 23) (l 24791368507 16))) (n 24954143743 23 (n 24939298303 23 (l 24936169471 23) (l 24947720191 23)) (n 24964349947 1 (l 24960335887 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok13 : correct m13=true := by decide +kernel
private def m6 := (n 6240108481 4 m12 m13)
set_option maxRecDepth 100000 in
private theorem ok6 : correct m6=true := correct_node (by decide +kernel) ok12 ok13
private def m14 := (n 56729798647 23 (n 37043830783 23 (n 29788476163 23 (n 27282175783 23 (n 25685392351 23 (n 25562751007 16 (n 25551699967 23 (l 24964496383 23) (l 25561195003 23)) (n 25632420031 23 (l 25568404027 16) (l 25667055487 1))) (n 25769730043 23 (n 25764019711 23 (l 25685917687 23) (l 25764036607 1)) (n 27181064191 23 (l 25769752831 16) (l 27278847703 23)))) (n 28381067047 16 (n 27694697983 23 (n 27631112191 23 (l 27557654191 23) (l 27643686271 23)) (n 28360412671 23 (l 28353585151 1) (l 28364899327 23))) (n 28849972831 23 (n 28531830793 4 (l 28483518463 23) (l 28577808541 23)) (n 29557560511 4 (l 28852054471 1) (l 29558349823 23))))) (n 35845750783 23 (n 32792159713 23 (n 29796108031 4 (n 29790568447 1 (l 29790430987 23) (l 29791467007 16)) (n 30809395711 23 (l 29796335551 23) (l 31675561471 16))) (n 33277345663 23 (n 33252180487 23 (l 33050365951 23) (l 33273350167 23)) (n 33285860863 4 (l 33279377503 23) (l 33285865471 23)))) (n 37018400767 23 (n 36750524287 23 (n 35868837247 23 (l 35861577727 16) (l 35875532911 23)) (n 36912693247 1 (l 36884185087 23) (l 37011348511 23))) (n 37036556287 23 (n 37027315711 1 (l 37025742847 23) (l 37036508671 16)) (n 37038063583 4 (l 37037244427 16) .empty))))) (n 47449800703 23 (n 39723559933 23 (n 38476931071 16 (n 38117533711 23 (n 37820006647 23 (l 37815278191 23) (l 38113127167 23)) (n 38448103423 23 (l 38167757311 4) (l 38448116647 23))) (n 39416496127 23 (n 38497400701 23 (l 38486933503 23) (l 38646837247 23)) (n 39417758857 23 (l 39417020287 1) (l 39723540991 23)))) (n 42803130367 16 (n 41080684543 23 (n 40794350383 4 (l 40746652927 23) (l 41067290623 23)) (n 42637676383 23 (l 41092620223 23) (l 42783930367 23))) (n 44068366051 23 (n 42857214793 23 (l 42825109471 23) (l 43722440191 23)) (n 44677490761 23 (l 44073708031 23) .empty)))) (n 51342474751 16 (n 49687852063 23 (n 47848425727 23 (n 47815925887 23 (l 47767912447 23) (l 47823317383 23)) (n 49352355967 23 (l 48972951583 23) (l 49358181127 23))) (n 51130435711 23 (n 49928699647 23 (l 49687859293 23) (l 49928994811 23)) (n 51136564207 23 (l 51130655167 23) (l 51342344191 16)))) (n 54571040767 23 (n 51528073213 23 (n 51371835391 1 (l 51364515967 23) (l 51528039391 4)) (n 51533242351 1 (l 51530825767 23) (l 51539509183 23))) (n 55301931007 23 (n 54794339983 23 (l 54757013503 23) (l 55269148303 23)) (n 56729794591 1 (l 56713152511 23) .empty)))))) (n 102273100507 23 (n 74054631421 23 (n 66496385407 23 (n 59581136893 23 (n 57176489983 23 (n 56975314831 16 (l 56876785663 4) (l 57159276673 23)) (n 57705060163 23 (l 57176624611 23) (l 59126972287 23))) (n 64207950847 23 (n 59592595423 23 (l 59582185471 23) (l 63312404863 23)) (n 66110560447 16 (l 66026856991 16) (l 66496305367 23)))) (n 73472958463 23 (n 71178830971 16 (n 66571722487 23 (l 66537655423 23) (l 68718952447 23)) (n 71723147263 4 (l 71436093823 4) (l 71735628037 23))) (n 74022791071 23 (n 73834594303 23 (l 73518944383 23) (l 73852780543 23)) (n 74051452927 23 (l 74036805631 23) (l 74051485567 23))))) (n 78832984063 23 (n 76226290687 1 (n 75637981183 23 (n 75630032161 1 (l 74077683703 23) (l 75630412111 23)) (n 75639554047 23 (l 75639501247 23) (l 75640078207 23))) (n 76943532031 4 (n 76896233311 23 (l 76342431007 1) (l 76934147701 23)) (n 76973412223 23 (l 76954468351 4) (l 78832934911 1)))) (n 88146799261 16 (n 85588852213 23 (n 79456738687 23 (l 78835534111 23) (l 85333284703 23)) (n 87836962783 23 (l 87458791807 23) (l 88136648311 4))) (n 98783492671 23 (n 98704523647 23 (l 95635232767 23) (l 98771621887 23)) (n 99446906113 23 (l 99359174143 23) .empty))))) (n 132053714047 1 (n 113322730783 23 (n 103066238971 23 (n 103043468053 23 (n 102741573631 23 (l 102680748031 23) (l 102743670751 23)) (n 103057457311 4 (l 103056078847 23) (l 103058112511 4))) (n 109919590783 23 (n 103078920187 1 (l 103066484701 23) (l 109580386303 23)) (n 110778785791 4 (l 110606339071 23) (l 111055612663 4)))) (n 119017570303 23 (n 114339020863 4 (n 114218074111 23 (l 114141365341 23) (l 114334819327 23)) (n 118234284031 4 (l 118231302271 23) (l 118254206467 23))) (n 119185341943 23 (n 119160942517 23 (l 119146744831 23) (l 119167289377 23)) (n 131131842943 23 (l 119185342207 23) .empty)))) (n 152443289623 23 (n 146945912863 23 (n 136348565503 23 (n 133110050911 23 (l 133009506823 4) (l 133143444991 23)) (n 137422045183 4 (l 137412739231 1) (l 137437872127 23))) (n 148143116287 1 (n 147648319537 23 (l 147603519487 23) (l 147706609663 23)) (n 151280156407 23 (l 148159594423 23) (l 151934205823 23)))) (n 158913486847 23 (n 153947108863 23 (n 152470173187 16 (l 152452508671 1) (l 153889386367 23)) (n 157655198047 23 (l 157646738047 16) (l 157665869821 23))) (n 170141436103 23 (n 164301729343 4 (l 164270724103 23) (l 164308572223 23)) (n 174917616127 23 (l 171212521471 16) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok14 : correct m14=true := by decide +kernel
private def m15 := (n 824627207167 23 (n 382585530367 16 (n 228707005951 23 (n 205367803903 23 (n 197432771551 23 (n 191346245263 23 (n 191214736903 23 (l 176294832127 23) (l 191292768223 23)) (n 197398126591 23 (l 196022902783 23) (l 197410160641 23))) (n 199715979247 23 (n 199604716081 23 (l 197530812691 1) (l 199715176447 23)) (n 204547555327 23 (l 204501909511 23) (l 205359945631 23)))) (n 206158036927 23 (n 206116487167 23 (n 206091064351 23 (l 205487273983 23) (l 206114652481 23)) (n 206157807103 23 (l 206132150143 23) (l 206157840373 4))) (n 227864606503 23 (n 221183053837 16 (l 218405373583 23) (l 227507437567 23)) (n 228283364863 23 (l 227957857123 23) (l 228639899647 23))))) (n 272729643007 23 (n 266218004677 23 (n 262375318783 23 (n 238368865663 23 (l 236507201023 23) (l 256176365443 23)) (n 264402700321 23 (l 264206557183 23) (l 265985982463 4))) (n 266286886903 4 (n 266286399487 16 (l 266285936767 16) (l 266286886783 23)) (n 266287972351 23 (l 266286891007 16) (l 272696870911 23)))) (n 307894216543 23 (n 296318664703 23 (n 274842779647 23 (l 274842255487 23) (l 274842779713 23)) (n 302502816127 23 (l 296319188863 4) (l 302559447457 23))) (n 349779525631 4 (n 315336163327 16 (l 307979597311 23) (l 328687652863 23)) (n 351347850967 23 (l 349825644031 23) .empty))))) (n 532504740241 23 (n 434922819103 23 (n 410738229247 16 (n 395133870463 23 (n 395083997701 23 (l 391783612543 23) (l 395086495711 4)) (n 409025929723 23 (l 395133943807 16) (l 410688096127 23))) (n 412249747423 23 (n 412224315127 23 (l 412199034943 23) (l 412224585727 23)) (n 412316045311 23 (l 412313713663 23) (l 434631968767 23)))) (n 476656959487 23 (n 452999783101 23 (n 438350446591 23 (l 436810747903 23) (l 442366951423 23)) (n 457311256663 23 (l 457246244863 23) (l 476620003423 23))) (n 528882532351 1 (n 524750637493 23 (l 524663393167 23) (l 528412073983 23)) (n 532373602687 23 (l 532344233983 23) .empty)))) (n 635650310143 23 (n 592407683071 23 (n 549686607871 23 (n 532573779967 16 (l 532571783173 23) (l 532574420743 23)) (n 592294445023 23 (l 590672887807 23) (l 592344567391 16))) (n 609883610851 23 (n 592437051391 23 (l 592415998501 23) (l 592584146911 23)) (n 630617014597 23 (l 615169654783 23) (l 635576958901 23)))) (n 765171064831 1 (n 702695702143 23 (n 657267359743 23 (l 635655159511 23) (l 699596275711 23)) (n 759193161823 23 (l 705179942911 23) (l 764709699583 23))) (n 824394138367 23 (n 818187075583 23 (l 765173807743 23) (l 824314984447 1)) (n 824464900087 23 (l 824395186753 23) .empty)))))) (n 2542601197951 23 (n 1579462146193 23 (n 1099503239167 23 (n 953298190303 23 (n 876642566143 23 (n 869836767103 23 (l 824632090591 1) (l 876534824287 16)) (n 914640748543 23 (l 907672420351 23) (l 953165571583 23))) (n 1065151889407 16 (n 1064883451903 23 (l 953326944223 23) (l 1065147564031 23)) (n 1099376361463 4 (l 1099374264577 23) (l 1099500093463 23)))) (n 1260945915181 23 (n 1210240212991 1 (n 1181187473407 23 (l 1147570356223 23) (l 1184674095361 23)) (n 1219768312831 23 (l 1219761373183 23) (l 1231096512511 16))) (n 1369700171743 23 (n 1271077497343 23 (l 1261241509207 16) (l 1271153917951 23)) (n 1567134316543 4 (l 1524314243071 4) (l 1568183287807 23))))) (n 2130295095223 23 (n 1906596380671 1 (n 1648787228293 23 (n 1642891968511 23 (l 1580535529471 4) (l 1648627872127 23)) (n 1648986424831 23 (l 1648898342911 16) (l 1649262722983 23))) (n 2113627455487 23 (n 1906830737407 23 (l 1906655081983 23) (l 2113111326727 23)) (n 2128155213823 23 (l 2127887859703 4) (l 2129733881983 23)))) (n 2370553510783 23 (n 2369211138043 23 (n 2199006445567 23 (l 2198746432261 16) (l 2369177779711 23)) (n 2369678999551 23 (l 2369647542271 1) (l 2369748205567 23))) (n 2439094658047 16 (n 2420480425471 23 (l 2420461112863 4) (l 2420482500607 16)) (n 2522448445567 23 (l 2439536771071 23) .empty))))) (n 9476710596607 23 (n 4363147845631 16 (n 3504455419903 23 (n 3158948052991 23 (n 3158550781951 23 (l 2820718198783 23) (l 3158923592191 4)) (n 3298509717487 23 (l 3297972849151 23) (l 3381877149823 23))) (n 4259466748423 23 (n 3813192625663 23 (l 3657969956863 23) (l 4258921712767 23)) (n 4260590256127 1 (l 4259499997183 23) (l 4260607557631 23)))) (n 8521180512223 23 (n 6321034231807 23 (n 5641434627967 23 (l 4879045541983 23) (l 6317847904261 16)) (n 7626385522687 23 (l 7566915905761 23) (l 8521164783583 23))) (n 8794949820703 23 (n 8521181560831 23 (l 8521180512253 23) (l 8727304620031 23)) (n 8796067856383 23 (l 8795010891703 23) .empty)))) (n 35184036545023 23 (n 19447578345343 23 (n 12242736971743 23 (n 10170462551551 16 (l 9478917952003 23) (l 10513366253827 16)) (n 14610094716703 23 (l 12635768635393 23) (l 15250246565887 16))) (n 30506045407231 23 (n 26380763136031 23 (l 19447611907231 16) (l 26383967320063 23)) (n 34909394288767 23 (l 34084721913343 4) (l 35177828993023 23)))) (n 70368542818303 23 (n 69806004408031 23 (n 39032551094527 23 (l 35184094183423 23) (l 61011983366143 23)) (n 70359751589887 16 (l 69818436895231 23) (l 70368206127103 23))) (n 281474439839743 23 (n 122028610813951 23 (l 81363860417407 23) (l 162707235405823 23)) (n 1125891048464383 23 (l 1125761394137983 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok15 : correct m15=true := by decide +kernel
private def m7 := (n 175673887447 23 m14 m15)
set_option maxRecDepth 100000 in
private theorem ok7 : correct m7=true := correct_node (by decide +kernel) ok14 ok15
private def m3 := (n 24964396927 1 m6 m7)
set_option maxRecDepth 100000 in
private theorem ok3 : correct m3=true := correct_node (by decide +kernel) ok6 ok7
private def m1 := (n 1777401343 23 m2 m3)
set_option maxRecDepth 100000 in
private theorem ok1 : correct m1=true := correct_node (by decide +kernel) ok2 ok3
def table := m1
theorem certified : correct table=true := ok1
end OMA.ElevenResidual283Memo

/-! The two passes constructing default prices only lower them. Each candidate
with an old divisor lowers a price belonging to one of its divisors. Its final
price therefore already satisfies the coverage test. -/
namespace OMA.ElevenDefaultCoverage
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenMemo

private abbrev Stage := List Nat × Nat
private def good (op : List Nat) (C : Nat) (P : Prices) :=
  P.map Prod.fst=op ∧ ∀ z∈P, 2≤z.2 ∧ z.2≤C+1
private def below (P Q : Prices) := ∀ z∈P, ∃ l≤z.2, (z.1,l)∈Q
private def covers (P : Prices) (e : Stage) := ∃ r∈e.1, ∃ l≤e.2, (r,l)∈P
private def fits (op : List Nat) (e : Stage) := 2≤e.2 ∧ ∀r∈e.1,r∈op
private def active (unary : Bool) (e : Stage) : Prop :=
  if unary then e.1.length=1 else 2≤e.1.length

private theorem below_refl (P : Prices) : below P P := fun z h => ⟨z.2,le_rfl,h⟩
private theorem below_trans {P Q R : Prices} (pq : below P Q) (qr : below Q R) : below P R := by
  intro z hz
  obtain ⟨l,le,mem⟩ := pq z hz
  obtain ⟨m,mle,mh⟩ := qr (z.1,l) mem
  exact ⟨m,mle.trans le,mh⟩
private theorem stays {P Q : Prices} {e : Stage} (pq : below P Q) (h : covers P e) : covers Q e := by
  obtain ⟨r,rh,l,le,mem⟩ := h
  obtain ⟨m,mle,mh⟩ := pq (r,l) mem
  exact ⟨r,rh,m,mle.trans le,mh⟩

private theorem lower_keys (P : Prices) (r n : Nat) : (lowerAt P r n).map Prod.fst=P.map Prod.fst := by
  induction P with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨t,l⟩
    by_cases h : r=t <;> simp [lowerAt,h,lowerAt] at ih ⊢ <;> exact ih

private theorem lowered {op C P} (ok : good op C P) {r n : Nat} (two : 2≤n) :
    good op C (lowerAt P r n) ∧ below P (lowerAt P r n) := by
  refine ⟨⟨(lower_keys ..).trans ok.1,?_⟩,?_⟩
  · intro z mem
    obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp mem
    have lim := ok.2 (t,l) ht
    by_cases h : r=t <;> simp [h] <;> omega
  · intro z hz
    rcases z with ⟨t,l⟩
    have mapped := List.mem_map_of_mem (f:=fun (q,L) => if r==q then (q,min L n) else (q,L)) hz
    by_cases h : r=t
    · exact ⟨min l n,min_le_left ..,by simpa [lowerAt,h] using mapped⟩
    · exact ⟨l,le_rfl,by simpa [lowerAt,h] using mapped⟩

private theorem lower_hit {op C P} (ok : good op C P) {e : Stage} {r : Nat}
    (inside : r∈op) (used : r∈e.1) : covers (lowerAt P r e.2) e := by
  rw [←ok.1] at inside
  obtain ⟨⟨t,l⟩,mem,eq⟩ := List.mem_map.mp inside
  change t=r at eq
  subst t
  have mapped := List.mem_map_of_mem (f:=fun (q,L) => if r==q then (q,min L e.2) else (q,L)) mem
  exact ⟨r,used,min l e.2,min_le_right ..,by simpa [lowerAt] using mapped⟩

private def pick (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat) :=
  if D.contains z.1 then match b with
    | none => some z | some y => if z.2<y.2 then some z else b
  else b
private theorem pick_ok (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat)
    (h : ∀v,b=some v → v.1∈D) : ∀v,pick D b z=some v → v.1∈D := by
  intro v hv
  by_cases m : z.1∈D
  · cases b with
    | none =>
      have eq : z=v := by simpa [pick,m] using hv
      exact eq ▸ m
    | some y =>
      by_cases le : z.2<y.2 <;> simp [pick,m,le] at hv <;> subst v
      · exact m
      · exact h _ rfl
  · exact h _ (by simpa [pick,m] using hv)
private theorem pick_some (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat) :
    pick D b z≠none ↔ b≠none ∨ z.1∈D := by
  by_cases m : z.1∈D <;> cases b with
    | none => simp [pick,m]
    | some y => by_cases le : z.2<y.2 <;> simp [pick,m,le]
private theorem best (D : List Nat) (P : Prices) (member : ∃z∈P,z.1∈D) :
    ∃v,bestSlot D P=some v ∧ v.1∈D := by
  have aux (xs : Prices) (b : Option (Nat×Nat)) (ok : ∀v,b=some v → v.1∈D)
      (hit : b≠none ∨ ∃z∈xs,z.1∈D) : ∃v,xs.foldl (pick D) b = some v ∧ v.1∈D := by
    induction xs generalizing b with
    | nil =>
      cases b with
      | none => simp at hit
      | some v => exact ⟨v,rfl,ok v rfl⟩
    | cons z xs ih =>
      apply ih (pick D b z) (pick_ok D b z ok)
      rcases hit with earlier|⟨x,hx,mem⟩
      · exact Or.inl ((pick_some ..).mpr (.inl earlier))
      · rcases List.mem_cons.mp hx with rfl|tail
        · exact Or.inl ((pick_some ..).mpr (.inr mem))
        · exact Or.inr ⟨x,tail,mem⟩
  exact aux P none (by simp) (.inr member)

private def stage (unary : Bool) (P : Prices) (e : Stage) : Prices :=
  if unary then match e.1 with | [r] => lowerAt P r e.2 | _ => P
  else match e.1 with
    | _::_::_ => match bestSlot e.1 P with | some (r,_) => lowerAt P r e.2 | none => P
    | _ => P

private theorem stage_ok {op C P} {e : Stage} (u : Bool) (ok : good op C P) (f : fits op e) :
    good op C (stage u P e) ∧ below P (stage u P e) ∧ (active u e → covers (stage u P e) e) := by
  rcases e with ⟨D,n⟩
  cases D with
  | nil => cases u <;> simpa [stage,active] using And.intro ok (below_refl P)
  | cons x xs => cases xs with
    | nil => cases u with
      | false => simpa [stage,active] using And.intro ok (below_refl P)
      | true =>
        obtain ⟨a,b⟩ := lowered (r:=x) ok f.1
        exact ⟨a,b,fun _=>lower_hit ok (f.2 x (by simp)) (by simp)⟩
    | cons y ys => cases u with
      | true => simpa [stage,active] using And.intro ok (below_refl P)
      | false =>
        have inP := f.2 x (by simp)
        rw [←ok.1] at inP
        obtain ⟨z,mem,eq⟩ := List.mem_map.mp inP
        obtain ⟨⟨r,l⟩,choice,hr⟩ := best (x::y::ys) P ⟨z,mem,by simp [eq]⟩
        simp only [stage, Bool.false_eq_true,if_false,choice]
        obtain ⟨a,b⟩ := lowered (r:=r) ok f.1
        exact ⟨a,b,fun _=>lower_hit ok (f.2 r hr) hr⟩

private theorem stages_ok (op : List Nat) (C : Nat) (u : Bool) (es : List Stage) (P : Prices)
    (ok : good op C P) (fs : ∀e∈es,fits op e) :
    good op C (es.foldl (stage u) P) ∧ below P (es.foldl (stage u) P) ∧
    ∀e∈es,active u e → covers (es.foldl (stage u) P) e := by
  induction es generalizing P with
  | nil => exact ⟨ok,below_refl _,by simp⟩
  | cons e es ih =>
    obtain ⟨good1,down1,hit⟩ := stage_ok u ok (fs e List.mem_cons_self)
    obtain ⟨last,down2,later⟩ := ih _ good1 (fun z h => fs z (List.mem_cons_of_mem _ h))
    refine ⟨last,below_trans down1 down2,?_⟩
    intro z hz act
    rcases List.mem_cons.mp hz with rfl|h
    · exact stays down2 (hit act)
    · exact later z h act

theorem default_valid (s : Node) (ps : List Nat) (C : Nat) (pos : 1≤C) (room : ∀p∈ps,2≤p) :
    valid s ps C (prices s ps C) true = true := by
  let es := ps.map (fun p=>(spent s p,effect s p))
  let base := s.openPrimes.map (fun r=>(r,C+1))
  have ok : good s.openPrimes C base := by
    refine ⟨by simp [base,Function.comp_def],?_⟩
    intro z mem
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    simp; omega
  have fs : ∀e∈es,fits s.openPrimes e := by
    intro e mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨(room p hp).trans (effect_ge s (room p hp)),fun _ h=>(List.mem_filter.mp h).1⟩
  obtain ⟨first,_,unary⟩ := stages_ok s.openPrimes C true es base ok fs
  obtain ⟨last,down,multi⟩ := stages_ok s.openPrimes C false es _ first fs
  change good s.openPrimes C (prices s ps C) at last
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  refine ⟨⟨last.1,?_⟩,?_⟩
  · intro z mem
    exact ⟨decide_eq_true (last.2 z mem).1,decide_eq_true (last.2 z mem).2⟩
  · intro p hp
    apply Bool.or_eq_true_iff.mpr
    by_cases empty : (spent s p)=[]
    · exact .inl (by simp [empty])
    · right
      let e : Stage := (spent s p,effect s p)
      have he : e∈es := List.mem_map_of_mem (f:=fun p=>(spent s p,effect s p)) hp
      have h : covers (prices s ps C) e := by
        by_cases one : (spent s p).length=1
        · exact stays down (unary _ he one)
        · apply multi _ he
          change 2≤(spent s p).length
          have := List.length_pos_iff.mpr empty
          omega
      obtain ⟨r,hr,l,le,mem⟩ := h
      apply List.any_eq_true.mpr
      exact ⟨(r,l),mem,Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp hr).2,
        Bool.or_eq_true_iff.mpr (.inr (by simpa using le))⟩⟩

end OMA.ElevenDefaultCoverage

/-! Each default price is already certified by the construction. Check explicit
price lists in full and use the construction theorem for default lists. -/
namespace OMA.ElevenCertifiedDefaults
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks
open ElevenMemo ElevenFastBounds ElevenDefaultCoverage

private def chosen (t : Table) (s : Node) (ps : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then floors t s ps C else s.openPrimes.zip (codes.map (decode C ps))

private theorem already_valid {t : Table} (ok : correct t=true) (s : Node) (ps : List Nat) (C : Nat)
    (pos : 1≤C) (room : ∀p∈ps,2≤p) : validMemo t s ps C (floors t s ps C) true=true := by
  have price (p : Nat) : priced t (enabled s) p = effect s p := by
    simp [priced,effect,lookup_correct ok]
  simpa only [validMemo,floors_eq ok,price,valid] using default_valid s ps C pos room

private def verifiedPrices (t : Table) (s : Node) (ps : List Nat) (C : Nat) (rich : Bool)
    (codes : List Nat) : Bool :=
  if rich=true ∧ codes=[] ∧ 1≤C ∧ ps.all (fun p=>2≤p)=true then true else
  validMemo t s ps C (chosen t s ps C codes) rich

private theorem verifiedPrices_eq {t : Table} (ok : correct t=true) (s : Node) (ps : List Nat)
    (C : Nat) (rich : Bool) (codes : List Nat) :
    verifiedPrices t s ps C rich codes=validMemo t s ps C (chosen t s ps C codes) rich := by
  unfold verifiedPrices
  split
  · rename_i h
    obtain ⟨rfl,rfl,pos,room⟩ := h
    exact (already_valid ok s ps C pos (fun q h => of_decide_eq_true (List.all_eq_true.mp room q h))).symm
  · rfl

def loss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) :=
  let ps := x::xs
  let v := upperBound s ps x scan (chosen t s ps scan codes)
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    verifiedPrices t s ps scan rich codes

private theorem loss_eq {t : Table} (ok : correct t=true) : loss t=quickLoss t := by
  funext s c rich codes x xs
  simp only [loss,quickLoss,verifiedPrices_eq ok,chosen] <;> rfl

def test (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || loss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => test t pool side refs k (after s p) node)

theorem test_eq {t : Table} (ok : correct t=true) (pool : Pool) (side : Bool) (refs : List Point)
    (k : Nat) (s : Node) (tree : Tree) : test t pool side refs k s tree=quickTest t pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids => simp only [test,quickTest,loss_eq ok,ih] <;> rfl

end OMA.ElevenCertifiedDefaults

/-! The successors in the minimum-71 equation of PR 82796 consume exactly two factors
of three. No remaining successor consumes two, so two different primes each consume one.
This gives the initial state of the dyadic forest of PR 67114. -/
namespace OMA.ElevenPair71
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenGuidedFullChunks

def origin : Node := ⟨[23,31,37,71],[1,1],4332366963,33,72⟩

private theorem counts11 {S : Finset ℕ} (total : ∑ r ∈ S,cost r = 2)
    (small : ∀r∈S,cost r≤2) (two : count S 2 = 0) (j : ℕ) (hj : 0<j) :
    ([1,1] : List ℕ).count j = count S j := by
  have large (k : ℕ) (hk : 2<k) : count S k=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hr
    exact (Nat.not_lt_of_ge (small r mem)) (by simpa only [eq] using hk)
  have h := (partition_value S (fun r hr => (small r hr).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5=2 at h
  rw [two,large 3 (by decide),large 4 (by decide),large 5 (by decide)] at h
  by_cases one : j=1
  · subst j
    have ones : count S 1=2 := by omega
    rw [ones]; decide
  by_cases also : j=2
  · subst j; rw [two]; decide
  rw [large j (by omega)]
  simp [Ne.symm one]

theorem finish {fuel : ℕ} (done : Closed true (fuel,origin)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H3 := by
  refine ⟨261,?_⟩
  intro a S _ ha _ pr bal blocked total small two _
  exfalso
  apply close done a S ha
  have ds : Disjoint ([23,31,37,71]:List ℕ).toFinset S := by
    apply Finset.disjoint_left.mpr
    intro r hr hs
    have old : ∀ q∈([23,31,37,71]:List ℕ), q≤71 := by decide
    exact (Nat.not_lt_of_ge (old r (List.mem_toFinset.mp hr))) (pr r hs).1
  have den : denominator 2 ([23,31,37,71]:List ℕ).toFinset=4332366963 := by decide
  have st : State a 33 2 ([23,31,37,71]:List ℕ).toFinset S :=
    ⟨by decide,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,
     ds,fun r hr=>(blocked r hr).2.2,total,by simpa only [den] using bal⟩
  refine ⟨st,den.symm,by decide,by decide,counts11 total small two,by decide,
    fun r hr=>(pr r hr).1,?_,by decide⟩
  exact Finset.disjoint_left.mpr (fun {r} hr hs => (pr r hs).2.2.2
    ((show (excluded true).toFinset ⊆ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr))

end OMA.ElevenPair71


/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/
namespace OMA.ElevenResidual283Trees
open ElevenCensusReplay ElevenGuidedFullChunks
private def codebook : Nat := 0x4014407a02003214413202006427624222003215ff3202004014405022003214413202007435604222003215233202004014407032003214413202009826804222003215ff3202004014405022003214413202006615604222003215233202004014407812003214413202006429c14222003215ff3202004014405022003214413202009265604222003215233202004014408c02003214413202007246804222003215ff3202004014405022003214413202006615604222003215233202004014407a02003214413202006427624222003215ff3202004014405022003214413202007435604222003215233202004014407032003214413202008256804222003215ff3202004014405022003214413202006615604222003215233202004014407812003214413202006428634222003215ff3202004014405022003214413202008445604222003215233202004014408a12003214413202007246804222003215ff3202004014405022003214413202006615604222003215233202004014407a02003214413202006427624222003215ff3202004014405022003214413202007435604222003215233202004014407032003214413202009456804222003215ff3202004014405022003214413202006615604222003215233202004014407812003214413202006429274222003215ff3202004014405022003214413202009045604222003215233202004014408c02003214413202007246804222003215ff3202004014405022003214413202006615604222003215233202004014407a02003214413202006427624222003215ff3202004014405022003214413202007435604222003215233202004014407032003214413202008256804222003215ff3202004014405022003214413202006615604222003215233202004014407812003214413202006428634222003215ff3202004014405022003214413202008445604222003215233202004014408a12003214413202007246804222003215ff320200401440502200321441320200661560422200321523320200
private def extra : List (Nat × Nat × Bool × List Nat) := [(1,2,false,[0,0,0,1,0,0,0]),(2,2,false,[13,0,1,0,0,0,0,0]),(2,2,false,[13,0,0,1,0,0,0,0]),(1,8,false,[25,0,7,19,0,0,0,0]),(0,4,false,[0,0,7,0,1,13,0])]
private def readTree : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let cell := (codebook >>> (12*(b%512))) % 4096
    let tail := b >>> (cell/256)
    let tag := cell%256
    let sym := if tag==255 then tail%256 else tag
    let t := if tag==255 then tail/256 else tail
    if sym==224 then readTree k (t/256) (.ref (t%256)::stack)
    else if sym==225 then
      let (n,scale,rich,codes) := extra[t%8]?.getD (0,1,false,[])
      readTree k (t/8) (.step scale rich codes (stack.take n)::stack.drop n)
    else
      let n := sym%32
      readTree k t (.step (1 <<< (sym/32)) true [] (stack.take n)::stack.drop n)
private def u (n b : Nat) := (readTree n b []).headD (.ref 0)
private def x0 : Box := ⟨(74,⟨[31,37,71,1471,48767,524287,1048447],[1],2475884767643729604517858071,92,1048448⟩),u 270 0xd522e91724eba0cdfe26c8117e1d4e927991e40af132de0e4343c341c9b4969a75b211c02b0000348f4c0802434107950ae5c2733c71df3d7f8b336ce750ee7a13da7680d024500602448aa5fc8d232bc1cb8000b2c954fd65ae8d2a093c001709008e72818500672bf78781601ce2ba5a4846056c2bb7fc232b1849c7b10205c5380a0⟩
private def x1 : Box := ⟨(75,⟨[31,37,71,1471,8191,48767,524287],[1],19342868196265323083194263,85,524288⟩),u 108 0x25cb4e21bb976f85840608f0a2929ea73a7c09c4d5eb4268a4d8e7ab96b98d92d5fae86d96d98038248f2859153f878301901060edce20c⟩
private def x2 : Box := ⟨(71,⟨[37,71,127,63487,2096893,4194271,12050431],[1,1],5192297522385760612087932445085007,113,12050432⟩),u 193 0x28914c9265b9af374f775cf1d19255eb37c9ef2aefc36af15a051cf8f131ff0a642ef3e47f05948424000a6493268671d1a6ef269a0cbd207989934c4bf8562df8194000600b47706ad4171005c5000f679cbf8ed0fa6876e2013d0c37df6cec4⟩
private def x3 : Box := ⟨(73,⟨[37,71,127,1471,63487,131071,2096893],[1,1],19807049527040287890250973487,95,2096894⟩),u 196 0x12e48d2ec04d79aa8104ce3b9df84863245def120f09246978ae2b8c05910b2389c50038854b0e7fcd6aa223de492edf9c78bf1a67189ff9473a898bfa8e8e6dd8c6b13007049a65ef89249270011e44924f60a0d04a809a00a39c2a1689ea09c9c0040128e⟩
private def x4 : Box := ⟨(73,⟨[127,1471,63487,131071,1048447,2690047],[1,1],10141210424246533402961621070153,104,2690048⟩),u 155 0x15f4ed0b249ae6cae4e786cbf0b690c5debff3e7961b124bdd1ee000aeaaf4fc480792e10ec1470e76720e4406f16c6fc16e22e3b1f8c983738943b672b02ead3bc11b51ce602143b0be6c⟩
private def x5 : Box := ⟨(74,⟨[37,71,127,1471,63487,131071,1048447],[1,1],9903529486472036826709785573,94,1048448⟩),u 237 0x12a45326bf849b79311bece2892549b3c9b7f9f3cfc7e3faae492402e61cf0db3b71022448b9e00038500586792d8cb67e3f2476ff0fc24002a92b8b611e401093080c05dce001015cbf281f19034e5d9767071e2bc483038132799246d4cb19c47f4777e0d89203c125dc000e095349838e74d8701c2199c6⟩
private def x6 : Box := ⟨(74,⟨[37,71,127,1471,63487,524221],[1,1],37779074917232293989009,76,524222⟩),u 188 0xba3ca9a417658b5dff490897229e408c0d5246c36675cee712d05160dc339184ce00512360b9006bb5f4ed06f86e797738b700886803509bef53f058b5c842b12c2eac0d9be76f77df301be7c6e671bae2347222f034f0f9c02fb6c6521⟩
private def x7 : Box := ⟨(75,⟨[37,71,1471,8191,63487,195071],[1],302232779600125852746249,79,195072⟩),u 248 0x14b2a59741cbb790451e70342a174164512f5995701cfce8fcf3cf2cae130005ab74b01657cedb2f8da748933c91e46cd06879574f583c484a24ae3a3417b131b84dce6426074005964a0020cb7049469d1a55cb6e5768134051e4ae5d3c1a0df061ea00ce1028f5c883068e08c2e676dac21140750029e02c29047dc7d⟩
private def x8 : Box := ⟨(75,⟨[37,71,127,1471,63487,262111],[1,1],18889573492154403981819,75,262112⟩),u 180 0x5b2b9a18cf016456e9815c80170593605c30330b67fe043c998bbf32a93e91f0507fb37f30672ed75a5631966934236830207acd4c4ee0c5bc825217e5064201c12272ef7842007c61924d7f28f20dc0830dc1f82c1593cce⟩
private def x9 : Box := ⟨(75,⟨[127,1471,8191,63487,168127],[1,1],37779066412933200219639,76,168128⟩),u 172 0x575274eaffd5ece6448936741fc2227bfbb1a20e69f4ea10b97ebbaf053e02bab872bee1e189dda88d805cbee5f8cfaca64922aaece5014f4e6bff91a1e59092149cc63e31727187cf0c5a1cdf1ac1b9c101066⟩
private def x10 : Box := ⟨(75,⟨[37,71,127,1471,8191,63487,131071],[1,1],77371397909186113983424869,87,131072⟩),u 146 0x16d0b20bee542c8ffec296471b8014b9091216c5c00b491c2d8b3faf1ee19db0cf4215b20c5c80d76ff7fef0cfc581c2348001c000050ce4610d80003824b9db7a41eba2b3803e⟩
private def x11 : Box := ⟨(71,⟨[31,37,71,127,70607,131071,2096893,16777183],[1],2596148612642564372802922284192747,112,16777184⟩),u 281 0xdb22e00ab27291bb2de35d8df1fb07075b3464a90d0af617eba0001275021c5b255e529b82b9de1edf7f303f0fe79659085dc781cece38f628841f89c9609322440188c0e21dc210e15f7f6e9ade62d5a1e126db97edc682fef99f9b63773d5f070d39f7ba81ae47aca24849d9c92484bd7e6c3913424bcf4e88f3e69af5324e2279403380b62421c49dc0⟩
private def x12 : Box := ⟨(71,⟨[31,37,127,131071,524287,2096893,10026193],[1],162259281778047901528490137141827,108,10026194⟩),u 97 0x13a49325e045de80781c400dc5b646a638ab5e0ec28d22252067000572e65ee24a9830723489530a00c058801580⟩
private def x13 : Box := ⟨(71,⟨[37,71,127,131071,524287,2096893,8755267],[1],324518558857649102556275596638033,109,8755268⟩),u 88 0x5524a97da3b81448b8348b4000059af7ed7facabe447cdf541c27469118400b5c80419241e58259a29812a004⟩
private def x14 : Box := ⟨(72,⟨[31,37,71,127,70607,131071,524287,2096893],[1],81129648980793268293236457849483,107,2096894⟩),u 247 0xab27cd724690340203482eae7802c09e257cb4c18a808960005c12299734495d9c5a02f9bf99e5e56cd86f3f844f012496fcc1cb392404480010203c12c297963bafa385e4ccdc92f43b4e26800e09095d9e43bd19d3b49e4cad00b09240196c2a9762bf3aebcca7e8c21124704693de2e7c967767202808024f1e262708730⟩
private def x15 : Box := ⟨(72,⟨[31,127,70607,131071,524287,1048447,2690047],[1],41538384646146966882721236951875277,116,2690048⟩),u 109 0x65492a5efcc549fc89ac66126e5ff095ff89fd8cc6a092a06eb413ed143b1b1a1d7a51dff77b6b47954177a28715db89275724804a0⟩
private def x16 : Box := ⟨(73,⟨[31,37,71,127,70607,131071,524287,1048447],[1],40564843835601415886379936660057,106,1048448⟩),u 238 0x29c997b400f04803824ad687fdc4fd9b7e2b972e5dd52c666e5ef294f192d5bdfffde48b38795bb5fad9e569d155e44b55fc5b56878c96fccdb36fecfe327c8422f747612df027d8ac1b23fffdcf15dfb2ab50c729bd395ba192aedb24186c44a70729b8400bd11c03ca419bc8cb27cc028240⟩
private def x17 : Box := ⟨(73,⟨[31,37,71,127,8191,70607,131071,1048573],[1],633825685003915297505281214859,100,1048574⟩),u 163 0x474995a264532fed740af1fba6b649ace5dbec35e39dee34d6b6c7943fb99bc5f1d57d607f9d3c5f725006281b27ebf84e0d0f0b1deb59253e4269204b9ff1c3dc1398036283b0001a814067857ee0389⟩
private def x18 : Box := ⟨(74,⟨[31,37,71,127,8191,70607,131071,524287],[1],316913144734460776296119938521,99,524288⟩),u 161 0x612edd54bece5ff2b67b718cd211e134ff3d069473f96968a0c7ffe6e2d5a1799d15b9a3f45b0bb6a3f04a58a7715880f048038249127e7ea9462aaaf2f8c8d62cf20dca020e43a0704742bcc02e48f47068⟩
private def x19 : Box := ⟨(72,⟨[37,71,127,253951,282427,524287,1048447],[1],10141212489535485748993017516627,104,1048448⟩),u 265 0x8f26a925c95d927380175f39926eb3756850fe50db1df34bfaf28a15d2a5b823cf3fde71d88002f140031a4afe398bf0abcab2d18016010372c04991b76f0a8a658f57f5cf8b719ae2f6b017a0186bb4377d8309d957fe309e37534201b314e0ad828d2e5750362fe5ef9e310817e1004c7b003d1755b418fc3405add452ce40d1⟩
private def x20 : Box := ⟨(74,⟨[37,71,127,70607,253951,262111],[1],1208929863199595023674393,81,262112⟩),u 173 0x8f2ffe05931687f0e101cd7dcb39caee7865b3670b2828913f293afed9071ae455c02a09db8a145f697d67dfedee794d3f92e45ceed00f6e795bee1636c6696ebc4a9c057503800cd22d5abccc6f9de1143f180412049⟩
private def x21 : Box := ⟨(74,⟨[31,37,71,127,262111,282427],[1],590298019130268058413,70,282428⟩),u 228 0x1aa5e062a42dd400fef354d6f87e914004d93248d94efa786c487b3db32aceb090aa4e32dc95f19de3eddfc5c3bb4eaed7efefeaf2bccf4579bf9e5d683f0b586eb496fc91b74eebad07e1648d1dfd0b59225ca72492439c93b9218037367e578402e4db8cb01e00a700e0503ae004⟩
private def x22 : Box := ⟨(75,⟨[37,71,127,8191,70607,253951],[1],37779202358801739869433,76,253952⟩),u 257 0x19e403c12d3d717185ca64512d3933b01421e40009f81c0dc030ce4fb8403f4e28f253dbb15d14fc8070495dae234b95d84817e278065696e31e1d67b3859501abf1d3dff3ddf6ef7e7bfe57dcd1faea0b36ff8bb5c773f1f6474daaabf8fb23e727f41c8bab94c95a16bf270a4a15dc2842fb800db39380002a8028e0d8c9249df3e9d51d621⟩
private def x23 : Box := ⟨(75,⟨[31,37,71,127,8191,70607,131071],[1],604465006255086958662183,80,131072⟩),u 219 0xdb210ed0dec68349c52c01aa388abf04055a8d27c661dfb5667403824afcb112babb308939731e79d3b7fbccfc3b583e24f182799ccf0dc0f2faffefcb8d31f275be66cd1c7af217d77efcba2cba8eaab24890939508883d613c3ddaea643fcd4e58c77dff84da7839152c3c80ea161⟩
private def x24 : Box := ⟨(75,⟨[31,127,8191,70607,168127],[1],295149425145564498573,69,168128⟩),u 124 0x5c8df8ced6f12d75a9a1225a3e7559091ae1b9009c005969c27f064af200003499a4ce6c0bee00701e655001a4d8d8ddd216ce783917000500849⟩
private def x25 : Box := ⟨(75,⟨[31,37,71,127,70607,262111],[1],147575027305218115833,68,262112⟩),u 92 0x12a401c122ea72029c1e76807805d4ebc01472f37f181efd15b54c95c0630c631e09e8038400014f22fdddc1211400⟩
private def x26 : Box := ⟨(75,⟨[31,37,71,8191,70607,195071],[],2361197340985255273843,72,195072⟩),u 82 0x2b8bf95d79f065e2cdd5eb89ef9bda19d2d8d794845c2af34af494fc977f7e1c9d7fce5a56166d07b4d3c7e⟩
private def x27 : Box := ⟨(75,⟨[31,37,8191,70607,144271],[1],73787283715900284399,67,144272⟩),u 79 0x33c91a4605967ff3f81778c00dc86196404e6f869e86f6279875ff2bb2c89981ee85005005e79449⟩
private def x28 : Box := ⟨(75,⟨[31,37,71,127,8191,282427],[1],18446883475687879053,65,282428⟩),u 75 0xa25d94ffca7bbdc083cc3e89f3773d145771140713edcea3c8bbae74b2d3671eee277edf42a481⟩
private def x29 : Box := ⟨(72,⟨[37,71,127,1471,95231,131071,262111,1048573],[1],1298074804157898166963663722870267,111,1048574⟩),u 254 0x13e4cabf7308612e5729923480ba4c40b597e98081e02a8ef42f6d4dfacd70403af1ac1864b932c9f67774ee065910842966314f2e3ddee80f7cadb340b5d1a4ebc5b08d1e069751cacd31fd34eabc021faf3c1ffd3415c340035fea3482a0007183902c06c5fd6c0092e1401f4927af7e482fbf3ea8a78d38e007100⟩
private def x30 : Box := ⟨(74,⟨[37,71,127,1471,95231,131071,262111],[1],1237944143286064171940021079,91,262112⟩),u 266 0x1224fcb7d40fa16d42573ffef8ffb8fb6fcdfb3adf4b1964cf22089c1705380020f54fa4a659c4c92687f3426ef6cb68c1d7e99fe13f13f5feb19f315dd9e2946cc01c127a4a64d6c98aa4a7ce6bc2c897277e0d19f4872b92801f9ba580c16c6d3d324e5cd8722007700d89b000a070bae3066e30e09c2a70060aa0ce29c1c173294426824⟩
private def x31 : Box := ⟨(75,⟨[37,71,127,1471,8191,95231,131071],[1],38685902070711079017518199,86,131072⟩),u 235 0x26491a40afecd1c89200c0d9ae285e85e9466fdc49e62aae577679fe37d452af1f5f8b2eb6a3f8557fc6599bf332fc4ecb59551add3a577e6f87abb187ab0070487ec27e7cdf5eb34cb176bf533a4bb54fbdff59fd155ef5a25fb3397276593f67bb7e0b5cc00021000a02958e25ba1eaeb3f7eb24999ad9f396560b09⟩
private def x32 : Box := ⟨(69,⟨[37,1471,253951,1048447,1048573,4194271,6924991],[1],340282453294522598973872933598568585197,129,6924992⟩),u 223 0x278393fbb9db474c6d2e9994e63a86e2746972d9ad0feb7e74ddbedb27cad32ce6c5b73cf125122992c5d75e792eb4fdf267bac8e0e37d93c2fd9a4f936ced7fface73380174c057e008c4077059be4f672a79dbafc1084401816c7698b6f74ffe35e713452a0fa2b0e75c177ecd7f2f924⟩
private def x33 : Box := ⟨(70,⟨[37,1471,108203,131071,253951,1048573,2096893],[1],332307052034972189133598080101890419,119,2096894⟩),u 261 0x14c97cba6ff0da728931d79b734007518181784915c872d7ecc1c97235783c3c51e5a7539e591a4dd015b18f8bd2aedf61dda1e09540502a86124d9f3edbf95f1312665912480032025df6cd0d0eabe7b1fb0860e5b08005967e2e201a14c60fdc12d748917e4ee9c2bc566e649893ea343b3ee0eca00c3d8bec7f3fdbaf1f1⟩
private def x34 : Box := ⟨(72,⟨[37,1471,108203,131071,253951,524287,1048447],[1],83076881856163239426717915789941019,117,1048448⟩),u 210 0x46944c807824a7db0aadebb63d7c5d2f9f2251eeb2a46ffbcbaaba7fdf9de7d9f2ff9eebcedd9e66892bedb31afe9bfc32ea95b77b974cc261db2eee7ad452556f0d6de27e98b2b6100e096722babe50df16bae2b7d3b1e7c657efd6e57edb3d4388d26e9b6ce74cc4e48ea3146108770⟩
private def x35 : Box := ⟨(73,⟨[37,1471,108203,131071,253951,262111],[1],39614106463660724881910661381,96,262112⟩),u 231 0x16ca7e157b5bf0abf3fdeca17f2dd46ea1f44a24aa3f3760e35fbf2c6593249fab65fb0bb5c82cbcf9af2fc3dc33496cda33341be1b9e763c6b539027bb89530a0358c6d82b8ffefcb5b0a2935a833cb562485c2f777682852b0ebaaa21ce2283616b6c26f260b8624198dd94a64519⟩
private def x36 : Box := ⟨(74,⟨[37,1471,8191,108203,131071,253951],[1],1237945549953435748624553061,91,253952⟩),u 264 0x46900f049a3b58c6ff8be44957b9b6a4dde7ff4b44955b61fae774ff41a5fe35e1642fbdc490c69f8ee00023e8830491d4609a788c0a490f4a1dbb2960c128030d579449c290a3e1427ddf3efd9228397083828d3aba553ec7e2962e51a0dbe152e5ce3fcf66f84adfe3fc5d76f9d965e97e5729cd81bdcb4652d8e65565b63f8b100e0967228071⟩
private def x37 : Box := ⟨(75,⟨[31,37,1471,8191,108203,131071],[1],151116995202052790527941,78,131072⟩),u 292 0x5b37a71127da6317fce2ee17eb3cb05777f20e4659be0f9b6fc63e25b1cf201c12069127699324bfd6569a3ba8ebc396941bf23efcb432affffd072fdc6156d6e7ca74325fb0ddbb7bf07608d2e2adf7294f852b71e5956e252c8bab4f58fbfe350c4d7c457fce75abfb4c62ffd85cf98f5f3e1344d0f0d855fefc01fc8fe7d630f5350f25c9dc3403db6eefeea4f9f2738bcf97c4b0⟩
private def x38 : Box := ⟨(70,⟨[37,1471,131071,144271,262111,1048573,12189647],[1],2658456001426006420230107418030476877,122,12189648⟩),u 170 0x44c9a406934c8363c3cc5cb974f0009c0a005c965731e07fd57d39740360300713822000680174ae45ae5ee81fdf496b02cf24ea7f0053c0d24b7ebbe078c6183b80080f159cdf0eed6f719de776879ee⟩
private def x39 : Box := ⟨(70,⟨[37,1471,253951,262111,524287,1731251,4194271],[1],10633826341701930468414182897372764899,124,4194272⟩),u 280 0xaa4de323495f892089ca0b492210ce00cf2fae5b344bcb41a0d0af2bc55028aee3c7850f2e5f1f87b1098064942caefbff6c0abd3dbb75dcb1b51e22000bf85cbf175e3ee230ff594706b1449562532572484b80356591a5b873ba2480678491080ae00019ffdbf3b32488322813d19da19c017ae02836677bb80801b071bf15d4d027fcc7187c960e4⟩
private def x40 : Box := ⟨(71,⟨[37,1471,131071,144271,253951,262111,1048573],[1,1],166153513719831859714359901213609623,118,1048574⟩),u 259 0x3449ae5122767b766fa4f000a7469172503e179f55fe7cc653d7acc909720c6b908c2eb24962bd8f1a3a7fa3d6fbbfbec98ee22c93b9e01fc6f9201c12cea7dcbf5c37101fddbf844e2555f4e1c0541477cfb4ccf893d88385deafad98c5dc03bf8128babc31c7f25a1e13e74890b706590003738077687dfac921fc6b0aa8450924847437a619f3e⟩
private def x41 : Box := ⟨(71,⟨[37,1471,131071,253951,262111,524287,1731251],[1],332307152406988897099285040604564099,119,1731252⟩),u 251 0x2a92b3e612ee27ddbb831b32fccfca39518bdf9f9003824da33ad70593499aecb2289139c92001b00033c8a44bd60af9f0caebf3bc483057270800670008392b9395e13171012493caa051ba8e83195117839793c0501a56ce06493673ba62eea38319aee7c682e4be711722ba005070eb1a49757877c1a0a7e321705e3024e⟩
private def x42 : Box := ⟨(71,⟨[37,1471,131071,144271,507901,524287,1048447],[1,1],664615281870957565310568957501772599,120,1048448⟩),u 231 0x2eaeb6289514b9ef9d7f3fcd71c9212aed4efc5f3e7c913449d578bb9e471fc9ec6242306443a01e0eaf2bfcdd8ebb6febc60a0d74690bda06a29a47381e609ce419244e08dd1a575a1e1a6829e2138cd8a7102813ca39e629281005c107050ac226851e618d8bb7fcc92339b80281c54076ce⟩
private def x43 : Box := ⟨(73,⟨[37,1471,131071,144271,253951,262111],[1,1],158456791963775397339393538851,98,262112⟩),u 270 0xc925d3adb3921d3f5c3da0266937e2f95e152420b6e03eba490ece671dff3689e00860304b6f61449ab4e894e7b8282bfa9e13e9c165e6e1a00d01fca62cd625a6cac7e493ccf8069322ffaaf1ee7232c6c56c1c589e03be45bf2e766953024282a7450a8f5850d8b35c0782401c12136a7b4220a7c766492d9cce2baa7c0d02bd06320833a77238a4⟩
private def x44 : Box := ⟨(73,⟨[8191,131071,144271,253951,326561],[1],9903556954714681265743023411,94,326562⟩),u 152 0x2c94e49c4438b88140063ff0d3bf7f56caf9c918c7e1ba7d7fecad8b2cf2129f9face9840d4309c16e47219c00f92e6e6c3005f9dcb064941c98c7d7409a26cad1d143e4f07bafe553c1⟩
private def x45 : Box := ⟨(74,⟨[37,1471,8191,131071,144271,253951],[1,1],4951793640767782655466472131,93,253952⟩),u 161 0x15c0b82403c12dcb9394cbd92897ff5fcf8b43cbfeff69c938000325fdefe78b0e04b7fdc2001bfe4791fdc51c888600c0918cb2ea691c4ce0b012400e093a7a1747611393b1d569d6ed0fa6fe2e68a4101e854060af54741f1⟩
private def x46 : Box := ⟨(73,⟨[31,1471,8191,131071,195071,336253],[1],2475888949511795295593418153,92,336254⟩),u 203 0x3757cfdb392a1dcb4663543f2d96c8d22afe789306885d424f2bd046dd180c66933c8b3c888f231b3f298926a2441091aea49de5e02fe82b351a74794eac488e0200610c0eddb3b81a2954f69182a52dac36b67a29363e6656fb98cac4ed5ff63c7f443f733e7079⟩
private def x47 : Box := ⟨(70,⟨[127,1471,168127,253951,524287,3145327,4194271],[1],42535304153157360116870604365293254381,126,4194272⟩),u 210 0x8d2f34eae4a8067edffe0eb43ec7ab7ddff00be74695342abcdfae795e3ddda1e6eafc2f9f171da1577e55aebc379babe59e34480660cc55db3be3ad8b613374c7153eed0f00571ddda1e000ae80001b0a12543843f73f4175cbf84f00cd6eaf4056c1b422e6af858⟩
private def x48 : Box := ⟨(72,⟨[127,1471,131071,168127,196583,253951,524287],[1],83076812144101696754973529178202549,117,524288⟩),u 241 0x6792eeb28ca9bdd61d5e63c973eea6e65cef502f5ede39e67e77ce446f3e77f0d54f7caeed62659f246f803825edea376b58390ef7ae7ca526a23e3b7652e5f95af8f098b64e1e8a45f3e53c211452335aa1fc6af9f2dff2eed333fefcbf3e7c8aeb1cef5ef554f2a5b4630cb735fd616ead2461c216ea664a92550c5181e⟩
private def x49 : Box := ⟨(71,⟨[31,127,1471,131071,196583,336253,1048573],[1],40564850090920297479702032462589,106,1048574⟩),u 244 0x14497d99a15b43c8ba34b389a2ca73e6d28b7791f76b0f975e4be7af35451cfbb73c402f5521aed057e5718a43e37c1b2c376af3c91f7f3cad148b7c287f1d3d6f82b8aeb3bbb343cd784fbb49f14e269e7ea0cd79f2775b895ae3c48a300e68dab4ef25924afdf441c8201f2a079f1a18d3653e6b8c6127eb21⟩
private def x50 : Box := ⟨(72,⟨[127,1471,131071,168127,253951,524221],[1,1],1267653164294669078170552057947,101,524222⟩),u 294 0xd746923c91e5c3f02cb4e2589f040e39c4182d00cb223aa00fc659509408d7744758cb257ee3280fca20cbf501e5a98b3764bf22eeecf74f07cf977f0ddbf19d1a46ece49029f94520ca065783929f3888449039fb73811a4afd9ab801e77a0b2489cb667005161f8db811df39eed1319ac9f375245a398bff4f60c677fd54dacb2a3ac5964da55783ee5d7d0ef96badd7df980bccb44e2c3ca1e⟩
private def x51 : Box := ⟨(72,⟨[127,1471,131071,168127,253951,262111,524287],[1,1],332307671180661194072878123333571799,119,524288⟩),u 241 0x2349964dd7d578addb31b395bbab2cb2dfde16edb62b7dc58ca449ee6f75ff1d5e08475f9af0efcefbb799edf97e7cff0aeb1cef5e661bef334bd62e5de955ee28806276a3ab437dfa2df7333153c0e38c3b8c08f46d88cb2ced569077e5b58bbf6c7dc77cf15a2260f299e05d611e109783975797c59226562441238c⟩
private def x52 : Box := ⟨(69,⟨[127,1471,253951,336253,524287,786431,1048447,4194271],[1],22300754127197623658962980271047725238651369,145,4194272⟩),u 188 0x24499b4e38aed5d1f636491005a72891dd4cdf2b37c07dda1f343b5bd7f3a49f8ee4c493120e0f43b9fd2f48bd76d45b90f716d8cb21c417fbaee1d8f79272e4e176bf9673d12e166e266005c0059b3a0e4d9dc46805097c2eb84140fece549828⟩
private def x53 : Box := ⟨(63,⟨[127,336253,1048573,2096893,12050431,260045791,1073733343],[1,1],730750819213544161375612409673399504800503719501,160,1073733344⟩),u 241 0x5725b08f109a6932cb226600700a716fc6895dc027570593001420099a0c4c51a45d5d42e804e171e53dc2ce0013ee1f540d39380325de802c0cb246969d40242abc524027575ee2497c38c2ef40398c16fd428a81d1d180efeb7cff2f8a15389ef2ba9d400adda1e62e4b003fbe75b15eee596664dec⟩
private def x54 : Box := ⟨(66,⟨[127,336253,1048573,2096893,4194271,8126431,12050431],[1,1],89202983945610722316596900382695566714758477,147,12050432⟩),u 289 0x9d1e45b2521a7e33005b71ba801481e34000aa45cf3b8055250f3c645fc4e760e0fe379f2d0807049224b657171269cb94030bf70045014d05efd0d859299673fca1897bf42f0e125b0720782ecb2559f72bcf9d4e0019cd014f8c593a1654c9670a4c9dc12cb253b56fa5c5cd82bf3f62ee01c0f8baf384d7c59b8dbefdd4fb7347764ac26ebc92aadeed7e1f3458c⟩
private def x55 : Box := ⟨(68,⟨[127,1471,253951,336253,1048573,2096893,4194271],[1,1],340282449054640311766682542063446543597,129,4194272⟩),u 198 0xa2574057be76808bb5b08b7dd8f8a95866e35ca79497da768591454f88280d700e09089cdb9a1fd5f5c5f89e16f04b6dc06867a205c003b67a681341a5dc07cc921765b1baf9e79aec7c8b97b892b1dc02e5d404c7f2405c2901b80adf32f949b931⟩
private def x56 : Box := ⟨(71,⟨[127,1471,131071,253951,336253,524287,1048447],[1,1],2658461070188480661496566470735768997,122,1048448⟩),u 290 0x6ba3c8be7f2ad76d06d25b7d829245023d1e144846d45237dd5a0a3bc3be3681e2400e0929ca958338845d54f06dd79385b8a9a1dda1ed9cf2cabf7dce95a16cd553177243011db262f0725757e7db502727dfabfc2595034677c7c93a8113c1baa8ea1c66558799245c693dc504baf72d79b876b1a8d2cc97273fd98d84aca2a22e13920030d6e320c3cc8949a949ea19⟩
private def x57 : Box := ⟨(71,⟨[127,1471,8191,131071,253951,336253,524287,786431],[1],5444526541609336194236370150648762051657,133,786432⟩),u 281 0x69d2a4932572e617120d3408a64dee6ebce83975c902e00001b960ccb6d3b34995fa299b388f5f875871cfc584924399650d237164149efceb805f70e50282c6c766a332c9ff95e39130f704f5305ded679d5100e09767f3b95866a29156ce2c47937f7461a897995cc5ebf9e721c483ddd8e3af45e343e6652ca947f9c465961d66fa4e5d65e61e2a71d708775c00efcc36e5f1e09⟩
private def x58 : Box := ⟨(72,⟨[127,1471,8191,131071,253951,336253,524287],[1,1],20769246920363017966877081971522341,115,524288⟩),u 227 0xd757dfae5a50bbbe1db63ffab6d3972f577b8d9c0036edcabe7d61d6672efcee4924ee78f315c9c9524ce5d8df9113013b7624a0f7fe68ad33a9957efdf8db2c92688dcd975473ed847d7f45b8844ac5c0e3ccabba8059bbcff2965f511924d84eddfed3e22a51fbaf2b5fdddcc332101e0900704b753dc6⟩
private def x59 : Box := ⟨(73,⟨[127,1471,131071,168127,253951,262111],[1,1],633827791230110977523528379177,100,262112⟩),u 194 0x11a59d9245cba5d8fcd101402aa0514a0a4b5d5c40156efbb7c9fa39266ced3e7dd4fdaaf20d821139397ff68784264917254001813e0bccaf8f15eb0be2e624a92caba9f39c9200fcbb90f8aa40750eddf91c93b6ac55cec054039803c1200e09328⟩
private def x60 : Box := ⟨(73,⟨[127,1471,8191,131071,168127,507901],[1,1],39614310091103582397986127387,96,507902⟩),u 188 0x33b2484d74b36b176bab9f14edd5148f0b203f26c4901126061b69d9e4912692a3fa34ad063b7c19646c450178ed01fb43b6e7b490ba8c1f06e216d58a3c82700ee2a01b812fd84e4883001844e33e7108dd8018a3ee719f2d07d6596c⟩
private def x61 : Box := ⟨(68,⟨[31,127,131071,336253,524221,1048573,24100861],[1,1],5316911988450416308288976906358952839,123,24100862⟩),u 283 0x1aa5fba808d2602c84004059cf31ceff9ac4cd08845b4106320f2233124db59f99738a01dc0e25526bfb7bc38f1549f9887abc60e026c95a66937b4fdea5f3f42787f1e910000170801e12f8c27669cd8928490a70243cc3ea8d3b313fb62801600292bc1276896724f3724bf3d01aebe1d7003a98a0d0a3cb611fec04009826df2b1675d38f0ec2c26⟩
private def x62 : Box := ⟨(72,⟨[31,127,1471,131071,336253,524221],[1,1],309485934100560181305645873,89,524222⟩),u 281 0x5765934496c5921582b9720e01f27e8e6491ce00102c14ed0560382b7c3b3ad79e532c57c5f733354803824ae09be794fce6f9727140058ea1109b10ecb5e3592a4e9fbaea79d7af26a5906debce090abf23487b8fe7c92c8032c8489341f8b6736f5e7125614846af0671fb139c861072cc2e485409edf736f38b39c0ddb42a1272e0121ce07bf656149a71b81⟩
private def x63 : Box := ⟨(74,⟨[31,1471,8191,131071,168127,195071],[1],1237948156342306559829160227,91,195072⟩),u 194 0xd70bab7a3f9edb930d7aeba9148a26be3f1eb4ec03b496db2a26491bb94c5444f7e6a875436dbf3172f9fb2af9472b7c55699c69f2b7c66b775cbe3a9f7af5defebfdd5e476977c236d915d24808dbff9665aedbaa3d76f9c3d6bfbcab32001c125fea6c⟩
private def x64 : Box := ⟨(74,⟨[127,1471,8191,131071,168127,253951],[1,1],19807194043614495450001033737,95,253952⟩),u 191 0x69c0b824ae4e6c8f2f07f3c49367a590a4ce54000efc568972eae1ce121c48bcc65093746914491a45521c2e5540029919c02886643bbcf1a02e48103c72c9e208f215c243fb8445805024aab502601e093df352933201c123656655a03d859ca807d62b3131⟩
private def x65 : Box := ⟨(70,⟨[37,131071,195071,253951,262111,524287,3342103],[1],85070604623513336089079208772711036647,127,3342104⟩),u 270 0x14c9a245224b6e4e356fa38f4dd185658a9e39c823c98212850e9d5e6f5e4eaf96ccdbfea4975c4be6e2789f764344fa5adbf00075eb7eafe6f594f247974e97fc5925c9c45a4911e125ac59167cfbb45681c633211ae8f2104b35793127fb39005500a1a24af5e1a0e46301a77ec51fc92e8008f2a49139ee2071ce0005cee000a02af2c085b9e133275c7230⟩
private def x66 : Box := ⟨(71,⟨[37,131071,195071,253951,262111,417763,524287],[1],10633828759715903975605179581393535987,124,524288⟩),u 287 0x48929f338ef66be2ff38795aefecbe796fc003824912479144bc1f95b2bafb43fcf2a7edffebff21cce268a4486e1009cc035f91a5f69edd18547f18ef90200a1254fc64939deaaf33301f1d76aaf32b2a74b95001799a75b41cbfeac5d00dd9a5d84757f8acf2b4c7c8b1c17000518269d70ba19de79ae2e500bb1540500d3287a762f8e2e2ecaa6278d61caac0c3f847aa4d1⟩
private def x67 : Box := ⟨(71,⟨[37,71,1471,131071,195071,262111,507901,524287],[1],5316916638553460306363429969025044859,123,524288⟩),u 252 0xa245724993ea271fc7e54cd58d868976990211502a8fa32dbcff15c80168053248730c6ba1242b427107036e263decf624c84d097c5492780938f5a124a3f6b35c164200dca035fae314eaf9fcf186125c4014a0936176e01629c36c1e8b0bab8ea33397270ca01394010800a034c66e7eb66570ce29c1c0c⟩
private def x68 : Box := ⟨(70,⟨[1471,131071,195071,253951,524221,524287,2690047],[1],5444520947651248964003204570458688360439,133,2690048⟩),u 259 0x23494d505f8cafe99b659645125573579cd6255e81e99e800975f7de1fcc2ec51c1402cdc5daea265bf58dd74af0175a24bbf5b7003ca3f0cddab1a5a0a1d63617a516dc4b4be7d7a3673edd5f865b8fd272eae4e2f1405726c2dcde1e017121d9a367f153ab8bc05ba81490ce6c6e7c0382d2f19954328e4d65dd490cb404c3bb8ef961c⟩
private def x69 : Box := ⟨(72,⟨[37,71,1471,131071,195071,253951,524221],[1],10141233645797934312490821357477,104,524222⟩),u 216 0x2ecf287933c9265e5c9503d1a45c93e7cc5c0061edad63e170dd822b2a1af0f323bbc3e77424c3a1b1384eba7ce1fc004f7164929c36f009dc78be660e54afc66360909ec46c75f336bbee79edf97c01c1266a1dd2f9b7f29fdbb3cb63f6bbecffd71d75616627ece6ea71c2861eb6fb8⟩
private def x70 : Box := ⟨(72,⟨[37,131071,195071,253951,262111,417763],[1],20282457432123825262890706009101,105,417764⟩),u 185 0x5d9250d2369fa89698f1a8e4d09430b99400d3d05d8146727c023e6bf234996461255e7f125cb6dbf7fcf49e893770189c42dcf53d5e13e97576343cf27f99191b44dd816babc2487eb324bb7e6f12c8be0dbd12df5e6bca9e0d9da1e3403b20070496⟩
private def x71 : Box := ⟨(73,⟨[37,71,1471,131071,195071,253951,262111],[1],5070626495569125160154365576407,103,262112⟩),u 168 0x34ed980b8245f1248f25b7028e86f4621b627c36eb95890e11736316177a6ed09a03c22fed8a38300d19c2801e094e900e092bddec5ce53736c51f717e726db77be795ced0f192feb61a8769eeeaa4bf34dac49cbf1b1e51f0451f0a030⟩
private def x72 : Box := ⟨(74,⟨[31,37,71,1471,131071,195071,196583],[],154743652772378281522813717,88,196584⟩),u 242 0x28e576a98fb9a1b54b5e33c2ce5ce53736c12b41eabc787205902f39e8d0f2776879bb7c9e289d735ec5ddc184bf6c6f5b2e9ceb697b7bded7461f2bfdeb366e51177b9c8eb41eb485e8f2e7ba079f7b19ee81e7d74ad278258fb35efda14bbb076aeaf1f0b6dd368753a51d4f96dbfdcf1ba6dd3679ff7b9e⟩
private def x73 : Box := ⟨(74,⟨[37,71,1471,8191,131071,195071,253951],[1],158457682528420036499133605367,98,253952⟩),u 201 0x1ae01c125689ac599da555335b492e9afeef7f961b6c75ff6b366eae75600b2d3abd72d8c39ebbdc7bb70677654855dbf22f2d91de27121136dcee727376ea23036e18b611db3b76c7551168ff476b19b67eaaa9c715137bd3a56b1965b6dbfa213daa1427d37152d6⟩
private def x74 : Box := ⟨(66,⟨[37,127,218111,524221,1048573,4194271,8126431,24100861],[1],356811937008700302259560823627730206760211147,149,24100862⟩),u 284 0x33c932461a4cd2576d2fc8004010e444876f1499d5f380331382728037af07f33a9dceb49753a5964d7108f3e596fdf800a71aca1aaf8b37e4b7c2df0f97b9def83f9e60e4d1ff958dff9ae8187bad06392c4b08718ed67da7c21c63ab3ed3e4893249f9dfd8d347765fb958113ce2210fa6284d5bb7fd87eb7b5e73d35bf6132beee2773db920c1a8f47f3c4e1f009⟩
private def x75 : Box := ⟨(68,⟨[37,127,1471,218111,524221,1048573,4194271,8126431],[1],21778075038057691989668500704451643206617,135,8126432⟩),u 203 0xcd2a0a24d12a4915382cb3df1ef9d9665b5c74c2930898c7bcccd948935f94affb3cd3e5649a1fcf17fbccddc5e92390e2d121fc8a46324e00e09434b8ab8c0c1c10b24b89cb24952160738e002897859c0b1344e938001c107b93efe79072e3fd75f9bf8b7c97f44497f54d0530e1⟩
private def x76 : Box := ⟨(69,⟨[37,127,1471,218111,253951,524221,1048573,4194271],[1],680564928686380151196546850935693571257,130,4194272⟩),u 262 0x25c97bc7ba7858affbe7aff3aedeebbeffcee56cf185dbbe2353bc9ce5cbab7d8d8afdca62a4739a3af3154b58ab10a0fea9b41c8ef0c5936ed7eb1bbe7879d79a296fcc77e4dbbce6a07f0807048d2c9b773766d6ebe7c6fdb39ed792aea7d343b293944870d83fc7f7a69c73a7fbd638e806b3023dd6836b3c4876c75e89f809b00c7074e1db36cb1ce490⟩
private def x77 : Box := ⟨(72,⟨[37,127,1471,131071,218111,253951,524221],[1],20282478274848891989245668168909,105,524222⟩),u 231 0xd96d9c5bee79be1a238f5e1b2b4384b31af83b3df31dfb4e276cc5cbaafb3c019fd7963b4154b9dc3e787584b3686edbe4d539d36dcce817353d4666a7adb4e6992ff35dd98201c127dfdd7a516eb4fdf53f646f7687ceacb3f23b1d7db7e2b2fe54f17fd78f97fdfd9c8b72c84c6e4eb6db7dbca09e0⟩
private def x78 : Box := ⟨(74,⟨[37,127,1471,8191,131071,218111,253951],[1],316915536671150667912791109039,99,253952⟩),u 288 0x35d6d77cb68e6ee154cba0d7aeff97eb71c7f2bcaf5ff875acc759d9d63fd2b42bc278393746aa8c74e259d1caeed093fe61677e7aa9f95332e894c8b254792e207f1624e5803e32d841f51d593c5121fccffde08d2210919a4046003fdda4fd2e5c27f755e348007703b1ce011caa09c994b00b0209f859660b9dc7c10c62c000e0917eea006b55f3f56fe1dfac2cfdcac03d89⟩
private def x79 : Box := ⟨(69,⟨[37,127,131071,417763,507901,524221,524287,786431],[1],21778080826935385557492916318387957156629,135,786432⟩),u 123 0x23c82893ec65efe171efe8ece944aa125423eb0bcdb141d1ef92a4512f07f04c171c1e278f623c94e3ae4a92010f70c25e83a0c2202d996cf1724d0000c⟩
private def x80 : Box := ⟨(72,⟨[37,127,131071,262111,417763,507901],[1,1],79228599503370249329656988661,97,507902⟩),u 215 0x5749d5c05915188f9fe2ef752c7e55d224be78cd2f047cb0704359e84f11164e6049330ee64931b75547724000e090bb324a1643a8a7c5b713f995fc97feebce90278f2ad4492f42a9317fc5dcf2b1c390f54d0f56e1177700700877c5df7039f292fb701f702cb27b6ef95b0aa8f418e⟩
private def x81 : Box := ⟨(73,⟨[71,127,131071,253951,262111,326561],[1],19807175632565833740705916437,95,326562⟩),u 159 0xae5cbabad8efe498d4132bbede7bd62e49015f38413f2a011001e7eb3747c82c94b594ba2ab9d5e8c4960165b0873abeecb639de8b639dc44e616413f7676feae7fa03081e6963ca75287825fb9f9e0⟩
private def x82 : Box := ⟨(74,⟨[37,71,127,1471,131071,253951,262111],[1,1],9903618143198305673415388677,94,262112⟩),u 268 0xd380f0489c5768a39115d7e3ee37fc09cfe6008dc49325cceaad06fba26abfbb0bc25bf9c4a48302672af427122f7007049459e9d7ae71fccf74926d740687cafb5bb587c9ec5b27611a6783e2d1e16ea5f85d98e3bdf38b1e90a9991fb39d668e7113971e87ece2ec0037cc15d5d4e576590500060c296e57062c0dbb24cc36753cb44e3db3a9fbbee48cf6ecae⟩
private def x83 : Box := ⟨(75,⟨[31,127,1471,8191,131071,168127],[1,1],2417879887663562494142697,82,168128⟩),u 301 0x69c138240d2d3abb5fd84ed7571c6b8a0d53840f3e1015fc1a00a380bea72ce2c385a86dfa68e450a0103e091214924892f8d40bd299b6d791451d6df8fe86572fc49c16412483f192feb297555e70fbf7a9e1fc602e09715380016403000078259d5c03824aeada8364b89457a69d16277fc26812c20c9287936851a42828124b288480eceef38babaf98f6faa06c5c0e07c498e763298397a23f0eac1f08f1⟩
private def x84 : Box := ⟨(75,⟨[31,37,71,1471,8191,131071,195071],[1],19343054992423818498344727,85,195072⟩),u 266 0x51201e090844eff95df87997c2f1cf32a58d2ed42de9b99f6fa94baba361a1e584efc3d5cad52fbb9955dc59d56f1da68517b455495cdf9aa66aa8759e5693d1527397e09dc2c5dc779bddb7f8f4eb754363bbee7daaff3803825a75a56db7fe36596fab67c76908ae97bb5cf7aaf33316a58a78f0dd5d7713d95c4db4f8f8903337a2131a5648ec⟩
private def x85 : Box := ⟨(75,⟨[31,37,1471,8191,131071,144271],[1,1],604469377414545571072611,80,144272⟩),u 237 0x6b82c8b897bb752739b833cb74d63bdb441f24bd1c9b75f55e095a1abcb678341e001c122ea72f0927e57c924af02b92ec92609b75a1ffc4802fab19e4f0b800374be1c8be721ba8045dd9baa3f3d87df2bafff1f13a3c8b87f3e32a804e0e1258486b39dcb3f0f655574c6067ace68b9698622b6c9⟩
private def x86 : Box := ⟨(75,⟨[37,127,1471,8191,131071,140863],[1,1],2417877104191827133301811,82,140864⟩),u 192 0xd3abdd539c4a9896d561cdfe6ceee87a116d8b4c155ea81b8abfd1ff53f4d477cd785c96004e5ee924bf72885625f3e6abc983c6415ad7e3fac4db7bfaf75e08b89af9644238819d9648f20dc9c41c06123e3e776a23b145c67c36559e⟩
private def x87 : Box := ⟨(76,⟨[37,71,127,1471,8191,63487],[1,1],590301423725966186139,70,63488⟩),u 282 0x464a9a448390a002618903e090b3e9d9644b21db879605c14e0ae9c311401eee5cdc60c00b82403c125b51169fc8b666f6b08f7e00c024cb7f2daef3385b9fcd9e5765964b6050e1400600a8a42f80cbd3a983e011a4cb658c927ef9faadc246910d205020e80c0f8c2403824227a7af7d6a7abfff7e77aeb5547333211377a62aaee03187756d8df3a7e7a9566616db875a0ae⟩
private def x88 : Box := ⟨(76,⟨[31,37,71,127,1471,8191,131071],[1,1],37779597952096799872197,76,131072⟩),u 282 0x1b640bc1204e0901f0480b824912ddbe2cef7c8edbfb3aa664efade51a4dfecffed513176f9f6dff5d2752cca59b751e833f181749257bf6fd911392a10338306fb18c70888a8024ba801a701e0969d6979999af376eaf9c9f0034175000989aa34e01c1216f9fba9f1b841358fccd2b3cd91db2f764c3f2db71db65bea6f7b7113800080157b1738ece61a7d4d945d59c56eae31f5052c9⟩
private def x89 : Box := ⟨(76,⟨[31,37,71,127,8191,70607],[1],4611737197817114073,63,70608⟩),u 245 0x5397f8df08370496c0b2e347c0de55c0135de14948a452ea7f2d3198d658bf3fdc4a804f105e090270480f8240b256b75eb2caed68f22a681041f69cb40c6dd557a6b98c923b0cebb4ffaf053c87cfff7d57dc2a0ad05941c869e6a9fe67e08b22960653b5f0e5e1caf5c6fcafcfd304f6cffa1bcb1f9ff0170480782401c12517164511243a710400280⟩
private def x90 : Box := ⟨(76,⟨[31,37,71,1471,8191,48767],[1],36893663577897836649,66,48768⟩),u 215 0x16c9b369d9649785d4ecede1fbc3cb3768ba56fe3085754f9c5be4f14ac7f927ec290a70c224c9ae2faf0900f6cff09765d2e01b61b1fb283170020f437d82519e456785f4e49d5c80101924ad402fd9c002826ff55e79617133d8c26201c12ddb66e3b4c3274953f01⟩
private def x91 : Box := ⟨(76,⟨[31,127,1471,8191,168127],[1,1],18447100332366141207,65,168128⟩),u 186 0x272f5bb7ccbbee0d3db7f86d9ff4672ea7f6b36bda08977dc2d3f9b66733fe6c82b7b711ab1a5f6dbf2c62d2b6d67e6a2d95db3678add5ec6c4b0ec0d428e16716fd736530e9a29138f42467b766bcaed44762b395ab19a2c7e1dbdeea66⟩
private def x92 : Box := ⟨(76,⟨[37,71,127,1471,8191,95231],[1],295152261527806143369,69,95232⟩),u 161 0x25c9a7007048bf953f2ab849f4fe673c40394050010c87b6ca2aea359a7a9250928390800572e00ae3e0000117c490d0eddf964005392c0151c9fd7f56881dc91f7693bedad93cd6573096a50617b850689⟩
private def x93 : Box := ⟨(77,⟨[31,37,71,127,1471,8191],[1,1],288237657087355707,59,8192⟩),u 304 0xa3206e0969c539eb87da95f07ca766757f6d7724c8cb74616c281c21bf12768000107b66612b2d98ccf02f0481382407c126b817049f29cbf66967d1b0a5b88f1fc60a0bb80d0e7430469583e0078245c4777e4c68ef5ece25f7ebbfe6c3d8577b2a9cddbc73d03b73e68b9f9c503b6fbeb7d9e2bff3800e0942c9f53aaf39cbb7e569b26a6ce3c6c4be2165d9ca9e0817ce5f8d31ce241c880672757ae8f66f4cbe7c63c4fc4ac4⟩
private def x94 : Box := ⟨(77,⟨[37,71,1471,7873],[1,1],70370174784933,47,7874⟩),u 204 0x6b97ba79e2aaf6207b73f09f4f0d211b00079e041c8f21cf52cca77c6c4e1706801de3008b4076240db3a87c9e667c7b4ea6e04b9c2ed0dc440501f0adf069e26c0b2dfd8548d1d867e04a80c925a5cf5c6cdb60954f91423e1f97cab50e7d8db3cc⟩
private def x95 : Box := ⟨(77,⟨[31,71,1471,9397],[1,1],70371624217131,47,9398⟩),u 138 0x27eb82c84b6df9957e5d14797acb6baa1c6ec7bd1ee9fc56680fc05cc18212aed7e6fb0926b8d3cc1cb704470259005000247fe3f1fbd8c564cafefc93abf3cccdfd57c584ba1e9⟩
private def x96 : Box := ⟨(77,⟨[37,127,1471,8803],[1,1],140742237914631,48,8804⟩),u 114 0x66936ea99b7c1e4b97ef1d9f7fe34848c9215fd5e9f3cdd9c0085d9a54b343d6fe1124c395df7fe6fac53429a187382c9fffa96b3f654b0b09561⟩
private def x97 : Box := ⟨(74,⟨[127,1487,8191,94207,131071,168127],[1],2475900821825393242940852691,92,168128⟩),u 127 0xb651dfff6b369bfe7cda638d68bf20d21334c702ed768863bf25fd6fc6d4df44a4c0482b9f7e7dbf14000babd31d66d9754c7042ce558706a0249ce490⟩
private def x98 : Box := ⟨(75,⟨[37,71,127,1487,8191,94207,131071],[1],38686180440591386566141191,86,131072⟩),u 233 0x5724690e2f6dbfb47ee9d5caf25c83902600702d8a8e9fad7e32bf13b0bb39540243400e69cd7be5709d8a102407210fa731af4fdf9eaf328ae8c0261d61080704b75e6eb6c5af3b7ad951046cb6db1bf7eb3f25d5da729dafc7bae6800362487089253d6df95b735f4e4095801ae0000127000⟩
private def x99 : Box := ⟨(76,⟨[23,37,71,1487,8191,48767],[],9223483315626732683,64,48768⟩),u 218 0x57ce45d823d59b09e164325df27f84a37dbff92355ff32738954a1b5195fbed46dd3c385ffcdf7f2d99a46e4fe04df7e13e65a129cc91c27553bbf2c2dddbb8fca9d7f42dec6b7ccb1de9cf5bffb7c9fb3abbb2cade6255f3bdf0a5e3560acf8ff13ff6eb58fda31af134d3ccafcfe⟩
private def x100 : Box := ⟨(76,⟨[23,71,1487,8191,37591],[1],576464192917992021,60,37592⟩),u 165 0x1549b5fdf1df9e5da007bf01e5a728951f0693c0dcd7e0383c11e45322f4f834068502348caeacdc4081c4b5631b83fac3d59962d7c34fb657e0e3f96d43ffc6d6abaf167f5656e7ce6ca00382b0317e1881⟩
private def x101 : Box := ⟨(76,⟨[23,37,1487,8191,36067],[1],288231772476633819,59,36068⟩),u 94 0x21e5e5428d3dd17bff9e96fd74edd17b6d8f0b297469049df83fafc000503646924ca8c45761181242c0a0521e7e4be⟩
private def x102 : Box := ⟨(77,⟨[23,37,71,127,1487,8191],[1],72059941010391969,57,8192⟩),u 259 0x33909a185740e7a196cd33ce149e9bf65598a799e8f6de9f207c1202e09357fcb7f8f13b67f9bf1be7807825d97719e5566af33f255255f1ada37efbfd6e00e095d3bae700dc184f54df6c245d7dc400a14a0c6ca588fd8b61114f460f9a65bd2b5fb7e7fbf3cbe13afe755fec9bae446a86176639c4687185b28316a7127033acacc111f109⟩
private def x103 : Box := ⟨(74,⟨[23,37,71,8191,36551,131071,253951],[],154743979613020001601183517,88,253952⟩),u 133 0x4a7ba1edaaa3be49de6fdce5f3fb15be4c1cb8d9c6879ee68e59faff8f972e5de85583b5b41b437662b5e7d9bef749a1c77ccadd47b8bc6fe9e6c8e3b5e9d6ded87a6131affe9d⟩
private def x104 : Box := ⟨(75,⟨[23,31,37,71,8191,36551,131071],[],18889720331889301674877,75,131072⟩),u 247 0x1aed6b65ef541b96c4bfd528dda3ff7f7aedfbba30d5dff684984dab4b5e368ef89e3fd0b2fffffa02e38e27e19bfeee58bed85d819f5861fcdfeb3a65b6b7bf6d0dbba6feb6acff29c43bd7ec6a4aeebe7725555a4f0df7399a55de8a47f0fe15409b593fca38fa957d4f6dadefdefbf63caf1d794aaf42b44f007048d9f9ee⟩
private def x105 : Box := ⟨(76,⟨[31,37,71,1523,8191,35327],[],9223557883003627399,64,35328⟩),u 261 0xd3aff94f54f96bb4313ee25769ff0b964309965fade4fd5daf24b7de8db65f70fcaaaa4f33523ebbba22f5e4befe79c627178493416e9f26bef3a0950f0dadf4dbb1e692c7abafc34cef75ab4a4b596b723f99fd79fdc5bb3296fc6df975c3b568b61bbfb7af3fc3bd6873e717b3e37f8d7439b60fd9a5f9f4fdb6e80475957b5d0e1fcafeee⟩
private def x106 : Box := ⟨(76,⟨[23,31,37,71,8191,36551],[],144118228531782787,58,36552⟩),u 214 0xb616fe4b68379c72fcd7fd5b08bd6e2af3998827a3a67caca7fb3bda6a7d6ca7cdad35dfd9c117424746c53ff9de38dd1744d25bb9e6fab74f51cde73f337b9ee989a2fcf9bad0ce949dc01c12aa69c2ce5cf9a1fb375662ce9b1ee7ecd0f1bed09fe7bcabbdd6f9f6b7b1d935eb3f3c6⟩
private def x107 : Box := ⟨(76,⟨[23,37,71,1523,8191,63487],[1],36894694757787691581,66,63488⟩),u 137 0x4692bb5d5db47bf01657780bb5cdc4a800afe630800011773adf172f9c9601500612227c85d7910b3801d7014047751d418d860be6bb755e62e5f2d36710936e10⟩
private def x108 : Box := ⟨(77,⟨[23,31,37,71,6091],[1],8796149057211,44,6092⟩),u 268 0x18c8b9802a97869fc70c4f243c070287259264910723578fc02a92b9e0040030474b922429c961df6eb43c3ccfcf4069e66c5ba25334f17e77999f74cf7f7b4e44f82364e0605b437ce26cea8c066001b002c9e8e881ec109876006dd3c06df312f917b8c57f18c1f80d9dd7b472af16bcf3e01781e1214b2f0038003b80c0⟩
private def x109 : Box := ⟨(77,⟨[23,31,37,71,1523,8191],[1],18015271433386653,55,8192⟩),u 190 0x4e9677e7391297679996532986bff64d57ffbfbb89b569b86bd8b59b3febee873b46877d473e81704807825bd34ffea755ff77dcb7ceddd7f3aafec391711b751da29797a51ecfa79f28c801c126fa1654d9b4f417e5df77ae86c7c65383cdf281dcfb23e6bd136e4849e⟩
private def x110 : Box := ⟨(76,⟨[37,71,127,2207,23801],[],4503959271104971,53,23802⟩),u 196 0x2ee1caeaf97f2f739e75378deb783b777fe675efc6fff8a9c5eb7a9d6e90ce653d61a38c74391a3fb754c37b34fffafdeb33e753d463fe56fd679ed5dbc6ccad535b82a9bbfc7af3dfb7ff5634d5bb4cb1ff98738eea3eedf31ddbf179679f6ab7e1f334f331e⟩
private def x111 : Box := ⟨(76,⟨[71,127,2207,3967,14207],[],288245215371738727,59,14208⟩),u 166 0x45da2dc7e61c1ebde2ea10591769b09af5ac0a9e475a1b8b9a1fedb378aaaf1e8efebd1a133a87153fb2f97dbe3f3f9ceed9ac7ffe39d36f50e2df3fcdfb7344ddcfa3b7da1fcd65ba2c7e7eb3f6d0a6deeffd46e7cd79⟩
private def x112 : Box := ⟨(70,⟨[37,71,127,8191,24571,131071,253951,282487,524287],[],85070849743675767660442425964129826617,127,524288⟩),u 221 0x19cb9b09be2db3bee6747a65ea8e6ba7eac253e5cdd97b1e6bc370d796947ff1bfe72f359b75e771152e5aee69b4f0ba6b3a7d7e3328cde96dff6fdb7dd7b297433676ee2a0281db2ed31bf0ed9d1ef38d311d9a9a61d9dd450ba652b467f75c42a2cf2a9c73c1db7f5557bf538dfb3be46df9⟩
private def x113 : Box := ⟨(71,⟨[37,71,127,24571,35311,131071,253951,262111],[],649040135139566006225417045895583,110,262112⟩),u 211 0x1751729fffe6cd555efda06cc7f1ab1f83a99b7ed0a290e213287a5b44de4777de830e3d7d151cb76bcb0e3ef7782442a17abc4d3a8e6fb7ed9dbaaf17af9c3c66299b379fdddbdde5eb36ea466adf7fba41bf674f3fe1faf9cf55e6cb6cd0b7fe9da2976074f8884c6f0e362d3fa64df56⟩
private def x114 : Box := ⟨(72,⟨[31,37,71,127,24571,35311,131071,262111],[],79228844105069663805174732223,97,262112⟩),u 244 0xb26bbece5f7672e5c727cbfecd0f3dbefd17ecedb2b1fcd3a3f095cb8f5e55faed0d4fbccd45619c1c8515b1b1f9f654313bf53cee3afcf5506b7195df0bcd8c6cfb66f86bccebf3c7f72b1daef3c68a4fc5988d9a83ed9acccf7a1fce16aa6554d9f7799fbf6d0555b3a7d7bd63335f6e2dff37bba96ff7dc8acf3faff65ccd06626⟩
private def x115 : Box := ⟨(72,⟨[31,127,8191,24571,35311,131071,168127],[],158457350268313377526464289163,98,168128⟩),u 183 0x2b97ea6b5e64b5bbb4fbeb73773e7dd0d6e9b757e42871eb7c21db42b5b61673b9d55c950c69cedd277b799efdf9ba5eed7125f739fad5f4c60bfdd78ff9866adfdcf73a7e97ae9eed9a22bc59141c8b86dbc9d2e62a0cdb2b6163bd6b617543be⟩
private def x116 : Box := ⟨(72,⟨[37,71,127,8191,24571,35311,131071,253951],[],20282581604465990198779871973823,105,253952⟩),u 127 0x1701e091b172eac8a8565fd165ee578ccdfdbb42ecfae387f7167a95d289f3e2adf83b18600e093684aab3f75e5bedcbd9daafe352ed9738b8c6659b7a63acdb9d6d5b6675be⟩
private def x117 : Box := ⟨(73,⟨[31,37,71,127,8191,24571,70621],[],37779154285129798880083,76,70622⟩),u 197 0x34f9dbb95a7e1a169b6bfe32ac9d53ee5ee84b7c96deffff5b58e29bc6fcd1369d6f2cfa9a155ec2e5c4daf5f3f8a6f98b3712d7eca595e52bd0abf27662f986fcf08cc3756691d1dcfd7f08427bff7f3eb8d64b37e65b344e5cd433997eb3591fd7e6⟩
private def x118 : Box := ⟨(73,⟨[31,37,71,127,8191,24571,35311,131071],[],2475910824286754910050269663,92,131072⟩),u 179 0x12259da35aebd25b2aaa31fbd9a98ebedd87c5af7475bf5e7baf07e66a5ae0165d96ef3c3c2ce473e568a4afdb361a1f0574a2ddbc47fa73bc18b1cce9ad79f69b640b82403c1200e0967510b9fac5eaf736fcd7b656ea6b9b7e57751d564cdba2ccdf79e⟩
private def x119 : Box := ⟨(73,⟨[37,71,127,2207,8191,49141,63487],[],4835762594995254438189887,83,63488⟩),u 286 0xbef0726de8217f9fda6776937ba376bb24bcab79fb1687707f2dbf2810f5f3f7e776f1bdd19fcbb248bfb5967deb1974ef8b661d1d5847ccecebf2df0bbeabc1eb58b5d08dbbd07a091da97f08cf5d5666d377ec7e9b23d78b3ec686daa0c547ddb4d586527ea99333675f169cdf444efc8e39b9fe6fc1da1a1fcb6fdfaf752d0af3423f0b7a08c1cd7f35d717cd2dd32eb58c8fbee4b3c6⟩
private def x120 : Box := ⟨(74,⟨[31,37,71,127,8191,24571,35311],[],18889844620753293329953,75,35312⟩),u 285 0x91264933d63636675325d49fb1fc386e17f94f19bcd3a1bdcfac03c1200e092d2d2b2361859d4f4cad1b91f67c5bf6d9dbb285a1dd4d0e5b6cf6fb7df711062a833cdedbfe11705917020871beb1aeb6879ff2a8b0ed0bdb3566c761141c9a1b72dac969faa26935fe4cff875a6d7bf8cda5550de5b6366fe5bbbd0ad91d7f757ced374ccb5d9695ef3f2db1dae6db6b3dcf77fc6⟩
private def x121 : Box := ⟨(74,⟨[31,71,2207,8191,24571,37591],[],9444938533250384110949,74,37592⟩),u 245 0x34ec92ceffe85bfd99ff75c34545cb316977196cac0b251fd652bbae04ed6cd1cedef223cd3bbdd27fb35fe1b13ff1b733ef75460e426f9b239badd0dced28d8f5bdae1dbfcc71d2b58d9bdff2d149a79bb78de339b349e5adb0efb623f8d66cc26ab2a58fcef7555e9a62ee3f51743ab35c296e59dda99b63bfe6d2b35ecffe9596feeee⟩
private def x122 : Box := ⟨(71,⟨[31,37,6143,8191,36067,131071,141241],[],9903561411175360618534729399,94,141242⟩),u 247 0x34e22f9caaf9966fcaa39f3f0391375e2adcdbfe1d59bfdabfe3afb85b558dcd6ab7c3dfd6fdb3d658d89c8889b2afcbf2373aabf7eaa936ed06a81a69534ead34a2db1f762af5be6b65fac5f88845c93f514a9598ad37ce7e6872b4b35b72fc441be95a9ac3d294f9f51c8b9b77e7f9bb6eb5e37e194fa7e7e8fed7ba2c73dff9e⟩
private def x123 : Box := ⟨(72,⟨[31,37,6143,8191,36067,70621,131071],[],4951815764676086562977755219,93,131072⟩),u 247 0x100704aedd6dd73a1d7af54fc8ed05444e2aa505f51df378e8bf6adebdf2d6ec3d334776c7e6fd66377397ce7baef6dd7687939f9b41951e875a0e973dd3cf36de79bb4f275ffd5df70b74f7c6dfe71a1e53aa23bc2cab9c9ea96a391a8054526a8e2f58f2cf5cab407a2bc65feede67ca7fcdb2872cbe6e8756b7a654666f88feac7639e⟩
private def x124 : Box := ⟨(73,⟨[31,37,6143,8191,36067,70621],[],37779644350589272706989,76,70622⟩),u 192 0x100704859d4ebbef47c75c66d34a22528f66b16cfce5d4b1cc2fac77e35fee552e8cd99d0a2f351a9a5f94c1d5a16ff32b4d0e65109d116eb5e0fe78a0bc7e7132af5d7cbffea64aaa65be6dbef36ebd9ab6e25336b165fd35fef2c132feb7e7f7f7d⟩
private def x125 : Box := ⟨(71,⟨[71,6143,8191,37591,70621,131071,253951],[],81130321209619237919792582457341,107,253952⟩),u 211 0x176ef6eccb5adad8e9aabbdb558bc54b2d916fbd7b685fbe2d6bf2df9979959b9f3dde2db6cc3a7765d0fd756e9bdaff1f6d97ed5a66b1dd951d1f1a9f6dc74a994b928e9dadde8c6dacaa2136df0dcacb4a38eb42d26755ef5f5e551bdd0ff9d3f7ea73896dbfef6dd53df31⟩
private def x126 : Box := ⟨(72,⟨[31,71,6143,8191,70621,75181],[],151116737225866649013041,78,75182⟩),u 255 0xba5eea9c7af951821763eb769f63f9f1ffd1e8fb73adce5dd0a68d78dfee794a6888bf0cb1ef361b3a9e9466ed16fb495e5fad4ff9aab7722dba9fafe7aa1bdfad755b2aa1a3f47987f743a9ea7bec730e4a7e3e7f816428390df9d07f2c8bbb63d35e7bebf38a7c7df4dfda69f16977bafdb40b23ffb5680efcaaff6fc743bd6f9e6⟩
private def x127 : Box := ⟨(72,⟨[31,71,6143,8191,37591,70621,131071],[],9903642661372455219761174621,94,131072⟩),u 213 0x5dadb1d2eea7c637ed66490b7a12f6edf7e0f7fb7e66a9b1d5f9fccbf29af35533195aa58d5e7acadfff5bfe1022dfffdf198bb0bf9747e58f659f7d304da1cc45c7b3aa812d148696ebc6de6c71fcdc45db5a7dc5b7eebc66e22dfdfcf9c199552f5f3ad94c9df5b7c01c127e6⟩
private def x128 : Box := ⟨(69,⟨[71,6143,35311,75181,131071,253951,524221],[],5192315302391351189653423804517951,113,524222⟩),u 272 0x29389f5d527757be565536c3f318c22f77bc0fe6f84bd73cfe93a97d876caaa6fed3686f6bfcce4ef5653b3cf3db8fe2df7e9bfaf34feaee36537c3ee39d8d16dd3675f75e743aff375ccdddc7ba5d53d0ab5a0f5a0db7422c2555dcf3d7683586bf87557fc753eb359ba6cdbaba05db0e32db7edf85abdecff0a5b9e2d1ca78db6396dab55a7f5ecd3ffbfc6⟩
private def x129 : Box := ⟨(67,⟨[71,6143,75181,131071,253951,524287,564973,1048447],[],87112382086030379879100537234247885954337,137,1048448⟩),u 181 0xaea2e7452693b6fe51cb22e6dd2db5b99e102cef59995e5b34a2f97e5d3eebd7b75fe545dcdab5acdb3c6fdbf177e13f7e09f8b36fed7facd8f4d67d15a5ceabe7eadda5e7efdb18e3b0bf2f7969b491d5b7b99a55258eebc66⟩
private def x130 : Box := ⟨(69,⟨[71,6143,8191,75181,131071,253951,282487,524287],[],340283669382094208409721611603634987859,129,524288⟩),u 234 0x8b8070485b9516716dbcbff67abc65b42ae925bedea7687ae563bbaf668578c165dc67e623932ad2f9b0d27c8efc74be5d78ae944be38a7e8a5c7aec8b8cd67f5addefeee2176faaf2f47af15f674522d66dbaaf1ba1cad2d1494fb56fa3ba6b6c2a3a6f5bf96b76c6fd6fa9fdfaf5ad555a4cde33d66969b6d0f6b53337ed6⟩
private def x131 : Box := ⟨(70,⟨[71,6143,35311,75181,131071,253951,262111],[],2596162603606302402367033306231541,112,262112⟩),u 269 0x53abfd9d55fddab6e7df1abfbe08a3977f7e3d1f969b45253e4775fca3a6f5bcfd3584252ad2b3a74c51ac3f5e49df9ddf6ed3f55470d3a7cbeb35474f8d566dd341bdf65bfaf7ec807049577ecab33d75dd96ddc2a877c3d1bbb994350bb1e139a8fd9fe24a8a45fddc9a2ccdaede337bbccd65e9f1b6b5357438f5e73a6b5bf6ddfd79debc6777fcbe2f185974a4be⟩
private def x132 : Box := ⟨(71,⟨[71,6143,8191,35311,75181,131071,253951],[],81130390888361125545239878568021,107,253952⟩),u 144 0x14e03c121095c75ef317a2bff96758e5ad4a97cb0a8bf539641bea6b8aba23fabde6db46fe79f7b29d6fea35fed99b43f2ea9b4201c126e876b4d74da686fd8f35e37cb7b1ea95b4c74d7bf67dce9⟩
private def x133 : Box := ⟨(73,⟨[31,71,6143,8191,35311,75181],[],75559438526537109971531,77,75182⟩),u 227 0x2e5c42ff1cf1c729b7c1d2252dfe1caf34ffaada2bffbdf9a55dd68b7c1d2dadf95beb7eff803825befbb24bb6e776a9685ac55665b596fd66eb53e0f4bfe7eaf98cda7efc5feeddafc6fd7869f5dfac7b67573adfaf0dd7566e7e0eeebf2bcdfd066db4ef5bdd3e6b6b7ad7e7dba262d6ad75befc57f77f1e⟩
private def x134 : Box := ⟨(74,⟨[31,71,6143,8191,35311,37591],[],37780221780118068407441,76,37592⟩),u 269 0xb97edd452ce6ddb1b2adf8b0eb2a711f67fcf5dbfc34fe11b173e2e7cf9bdfdfff44be6666d31f7fbdae569f7ecfff2ab3ec7fffe5bf6be3a7d9e5ba2aaf36ed67ab367abd68fed659ac5d52aa83d173afeb2ae05c1201e090edd696cb7a9a2cb084a71d51ef3595e3fbd7d17ef5d772b73a98b1a796db1eaee21ac2f79ebd3438edb6d0fe1db45cee72ff32b3d7ece30070495f3e⟩
private def x135 : Box := ⟨(75,⟨[31,37,71,127,2207,8191,24571],[],1180648723570630069361,71,24572⟩),u 249 0x1a702e09176a152af5e99bf7cbbdd5754651551331d73dcda9e9bd2a92996d1c7dbbd8aa363ada07b2bce71cbda968a46f33af076a497edb65ced7f700f0495c038244eb28fd76f56e0efcbb43ca7be5adf5d9e88768296362b545b9f72ef9eef19e8bdee615a3f755e5d57dfadfddaffb6a1fbb579b61f1af73e1ef33d6d8ed8df9315999a9ee⟩
private def x136 : Box := ⟨(75,⟨[31,37,71,127,6143,8191,35311],[],4722653351727136906349,73,35312⟩),u 235 0x4e21344bd995ae63aa2b4df16a58e4addbad57eb4cc71ba7e3d8392acde74171d93b663bf5956663acd96abb8ab9e77bfc613585eff579cf5fd6d674bbfad44c5bda555319975d72a597c03c12a7c01c125dc425ec7d96db6fffcebe76afa9d46fea73d2d2d9fcdadf3969dd4ff1fbd1a5af0e6e349efbdcbf5b370eefcbf5be⟩
private def x137 : Box := ⟨(73,⟨[31,71,6143,18793,35311,131071],[],302236161340619558497583,79,131072⟩),u 240 0x19d5ad755e79fff3dd7b37bbbb33ffbd992458e20bf37fbf2bcdb531cc215d6aefe7ebc95944ac74b7bf9eb6e151f6ebee0fb763355d8debc1ffd7af5bdbdac3c3d1f666b56e97a7cad48fccafcff29b6caddf18fcd545d31ba6399f9f6db6cff3373979d6554cefd0e9415a6fffa687ff536ffebc6b3af6d9⟩
private def x138 : Box := ⟨(73,⟨[31,71,9397,35311,49141],[],9223513750693376479,64,49142⟩),u 263 0x5d5a6635b3ee57f8e91172bfbb1fddb999442b613532227dfc86eefbe76879e7572cdb5d78dfd57fdd072dd7cad17e68e727a3795f6df9bdb6fd8aa4676150e5a66d6c9f6d541f9dfcfb6bd3945b668db6bd8772579bf7a3fa14774f543e577db762b31163fb4fcd6f9d4722142feaa8f4b63db0edf24713491dff6db43f9fba1d7b6ebc⟩
private def x139 : Box := ⟨(76,⟨[31,71,2207,6143,9397],[],72065141087529229,57,9398⟩),u 230 0x1bee5d4bee4adfefef579f4b5dfe2e5d8c2cdd3d9f28ff63fa3fba2d7dfab718ae265166ff3755f0a958cff4521fc8d3ce8b7fae46dac03c126ffdb1b7fedbfea538070497fd67c21776bac5cfea71a4f87b1d9a23e71fc97e7b30e21709a71f6caf57fbfb9c1a4a3e03e71f2266faaaf3793efebfc6c7f7541⟩
private def x140 : Box := ⟨(74,⟨[31,71,127,2207,16381,28411],[],73788069891428209943,67,28412⟩),u 212 0x1b29cb43baf9ece2645e677aeeb073de698ed6cedf76a2d7af43fb65a143f8e75b7eb3544cd2e68cc2f35e6bcaf99ef99a1e59a5dbe348d3df598e78edf1b3b5763b8ad94fd1762639f65edccc6f185dde4b64b7a8aadbb3f5a1e5dd0370e5839125aee7f95bc2936e9f0f2934c92db4cae⟩
private def x141 : Box := ⟨(66,⟨[71,127,56821,70621,253951,1048447,1048573,4194271],[],10889037555414412208676250549408259706379,134,4194272⟩),u 238 0xc92f8492f9fe7ea31b54ffd6efe175c59df0bb6feb19afd6cedbfac66adb1d0fbcaf5f755ba25fe14f1f9543f9aa97cf1e8f45d3156e897853e5f954f7dd154bfe7f8f47a2c765ac3bb5eefa9b6c3e5b1ffb9b2c1a4cb23891711925dbd40501e88e3b66649514bc440f5fcc0ea03a977437296174dbe50107b49⟩
private def x142 : Box := ⟨(69,⟨[71,127,8191,56821,70621,131071,253951,524287],[],1329231069591903460547404468472884153,121,524288⟩),u 276 0xde0e4200e0928b3b28fe7e276b4594f2eaa8542d7fcff92d6a7d3e77bad0f257953eb532dfb6ffd1ed2d79402c98ee0e5cde2856df330b398ab69a209279ce6ec47f6df9556d6e97693b92a273bcb32d911cdac69f666a6db2b739b2ea8b63bf5a24a8b3aad4e9bfaed0ec410c5755a7ff798cb6148fee6576c58c750ad4db587ceada92fdd0fe77dc3bac38fedd3d6666⟩
private def x143 : Box := ⟨(70,⟨[71,127,8191,56821,70621,131071,253951],[],2535311899001698421947148162119,102,253952⟩),u 141 0x3389925ea7f378c221d5777edfb7e7ff6ffdfcdf9e6f94041fe5459cd1fdcd95566169ef2ad0faa7cd4cfbf7e3da5350a216ec757e7cea2feabdc7cd8d656d6c99b5ec7cfd001c12⟩
private def x144 : Box := ⟨(72,⟨[31,71,127,8191,56821,70621],[],2361220517744341882009,72,70622⟩),u 298 0x6bb5e8dbc24bb7f951cfe374ddfef279abeeabbcc6baf9934213d27941d2be807049af4f9fc7a659b7f6d9f55dffbc6f1fbd756fc35cd7116efedf983ffb6e27c2907708b7261c7e5b30bb16963b434bfe7fd33b996ca5a3e9a87ecabcfc7f3995ff30fec93ffb0bf9955a47e6bcb7cdcc76ad4faeb75dea23ed7c5b7452e6656cdffedbff496c7551dbed37d355435e2b74d2d7fb3dfedb78c3fb6c755ed9⟩
private def x145 : Box := ⟨(73,⟨[31,8191,28411,35311,36067],[],2361230040976913450879,72,36068⟩),u 199 0x34eb7477499f36ca64b80aeb0b692a1fbfd75affcb58ffe2dec6ba521129cb9113ffcaffbdba52cab5fb49a9bd7112cd35a77dff0b39ff6cfb04abe659fd1e976dcaf7be9baf1ba75f6bdd3fff753ad5d369ee2aab5ff5fb36caf58e8f3eb35eed75e77f1e⟩
private def x146 : Box := ⟨(73,⟨[31,71,127,8191,35311,56821],[],1180626976424441118019,71,56822⟩),u 144 0x35e124af739e7c916e4ddbbdb7fe33abbb5924eab2b35699f5fb39b6db7efbb37a855eef2c75ba300704b3d3af3bad1485779fceb2dbbb929a59a991d6d03acf7ed40e6f30ff4c6ba6d9e75e69bfbd4d6⟩
private def x147 : Box := ⟨(75,⟨[31,71,127,2207,8191,28411],[],36896287191300193373,66,28412⟩),u 220 0xdc16403c1200e0928857459c77c95b72b16a7ffef6e2a263ee86b55a1df375fce8f0b7143bab482fe27b7fdf4ccebfa9be1676a3b68cdf86ebd148d94ea7b14e6ccda9eda1bdd33f0dbeed7a70eb2a9ec6fe9974d61dada9fcdf3daddac4f79f3fe6db3db75efeb7cf87a6eabdb3875aa696d6666e⟩
private def x148 : Box := ⟨(76,⟨[31,71,127,2207,7103,8191],[],9224396463334809529,64,8192⟩),u 259 0x44e03c1266935a492f3bb8e3b5bf1e3496fbf2a3a8dfb1fcaa6c6495d6addddff96db1ff9d7b32cdb63f6a592d9aa8dd4b73b452d31b39e9fbf66edff2da59bd97d5a4fb7cc4c70c86ab58b793edbf2a0db59b7ff5b58ec7df9475a97cde56ea75fc2238ffea5587a9900e096ebb8957d97bf4df2ee79fe6a3b4b26e7cab438f5bb7dfb3bf8cccc766⟩
private def x149 : Box := ⟨(70,⟨[37,71,7873,16381,131071,282481],[1],9671436115948780008369771,84,282482⟩),u 223 0x2badd37f9c5afa72f4f7fa9b503ccfcce73efe302741d6e2e8f22724915ffeb0ee434fca49362405fdc9e26fd949862d07676497b15f7527398953a904fc7e1063673248b8b3a8b3fe01fd333175b94f80337f0861bbf6f9e58ecc4bad74bb7ce7e6eeea0c0f2c8dd3939c064de31f8b1⟩
private def x150 : Box := ⟨(73,⟨[37,71,7873,16381,70621],[1],18447137101977454641,65,70622⟩),u 147 0x5c9f4ebe58d27171efeaf1bb366ddbe1b59b45801c126ab07fdc769a1f7eb775d4ea4a88bab8794bb43b75b8f535806c2cd4c259777f7d7e2ad95b99c4be713f3e2f9bcaf8c9a7e65fe7416c9⟩
private def x151 : Box := ⟨(75,⟨[71,2207,7873,8191,14207],[],36895496844781130329,66,14208⟩),u 211 0x1b97cedff6b1bbcdbffc37e475506c151c8dbb2569698e758e6e8bc6fb40b43f750679aa8ea85b1f085d77ed269f821311dc8a7acd4d0df6df8e88a8e59c7bd8f23fedecf34a767dfeb7dcd5efb7a47336dfb685ee5b7bf5b9e7985e5d0cc556d7c7fd94c7e5b34d6⟩
private def x152 : Box := ⟨(73,⟨[8803,16381,35311,37591],[1],147577240758039015453,68,37592⟩),u 214 0x1a7f7a4164a72e5ceab498c28c093b4b07f6671cff79e1b98c92849085e1711e31f8b04f13e9c1f7631e1cbf4c6ffcc3cfb5b6859c0b283910590aed3ff3aebdc424bf0aeac14a0b6edfefa1f07c2aaa031bfe6fb96cbf0438e085ec5ec23deed0f28720cef3ce66effffd652c9⟩
private def x153 : Box := ⟨(75,⟨[37,127,2207,8803,16381],[1],1153010516340360729,61,16382⟩),u 235 0x35f4e01c12edb954da3b25a5ffb076b16dcbb2496c4bada72752512f38fe70e33c992491269ccf3cf3cac380f311e4ae15a2414fc32178897ff8be79dc7f1f87b120406b80a00021080f02e201d016e51e8dc1b20e44d2924eeefff9dfefe5242493b31724b09052cdfb672591438bbf3baff1bcd4d9f249⟩
private def x154 : Box := ⟨(73,⟨[71,8191,18793,35311,63487],[1],18890375412471356510931,75,63488⟩),u 279 0x19cbab5ddafebea9f4b7f7f1b393b24abeed14bffe8768323b7db6832feef75f8fdb63f335553e2b5275ee16dd02ce6d4b2225734eb6166e43397fefff7e6e49ff5ca19f3e757271c129e940878cba0840c7da2c8ecbd34fccfc97dd7fd665b655445c9caf0bdd100ae000ebc75e13f94053c3337d43d1311da2973ea2bdb95b3c16b366dcf0211666cc1a39d1⟩
private def x155 : Box := ⟨(75,⟨[31,71,2207,9397,16381],[1],576509397438458229,60,16382⟩),u 254 0x67489034bb4e8d2d3efe7f9e35cb807094038538ee3d8bff8002240a6413d709ccf3e300a3bf8abb7ba8bad673f25b4b3c4fc5d5c59cbabe580a7179f14fe0009c10e317d07a29034a07bf6df3cf3445effcf9a0b7e5f6763913e53ec27cb2a75108bbf6a31fab1f95f344922278a25df098e444be2b28161⟩
private def x156 : Box := ⟨(75,⟨[31,71,8191,9397,13241],[],576501052136696699,60,13242⟩),u 200 0x37137b7fac29662d6d6dee1b62bac4f77c7f026dd75af49c3995f96d2bc89beb3f7f3b45253b7dfbefe6f0fa0ce8551363a7ed8b33feaa7efdd78d7bb4cfdf16e756edde39935ec5bac920f37cff9db3a9cc1c20286d8abbaf96c7e67eb36db78b5efd82833aaf9d⟩
private def x157 : Box := ⟨(76,⟨[37,127,2207,8191,8803],[1],576540451702820019,60,8804⟩),u 281 0xb65b095f9aec92024dd0004a002e603feff23b4ff6d6ed75ff87963f92e0b2f1a79137fcf6ccd839299ffd16eb40639628f30e644121d7e109b7cc5787dfbc75e555a47f685ada796ffc739f6fd9f3e7f3746c7ec1d4f33ac37d84775feb28944d336cce3ad4fea1a8e58ac746fe178feab593363f2df2b5ddafeafb143fbf8c01c12eb89b7cda6d464bf2540⟩
private def x158 : Box := ⟨(77,⟨[31,37,71,127,2207,6143],[],36036405019719043,56,6144⟩),u 301 0x15da22fd71fffcf338fe08bb5ebf96926d98db9d6855f8d6de3fe8ed06aabc596fd956a8367932be7cf95ea8f5dbbfcbe6cab93b3170ab5aeb7c7c4d70beb3efe5cbf15af085ea87f277dcf09dd435d18be357d576261159fd02e0900f0489b7a294249415ff7ba3b883e6d97d594fbda4b79fd2c27f7492da69fa61f23f6ed76ebffbe7b7ec2fdb7bfc6deea3a31c6b4bf2be9b15adaa674bf6ebc3007049b49⟩
private def x159 : Box := ⟨(77,⟨[37,71,2207,7873],[1],35193060446487,46,7874⟩),u 298 0x53c2c9577bbfe5a3aa02de9ad0f1fab7cf3fe7b7ffd11fd49d25773fcf2f99807824a5d136f857b514bcf9f7e36df2caa29d637e7a9bdfe25c9f3a994974deebaa3eaad66af7beaaab66f3f5b6fc2388f7f9beaad1afbedceaba9fbcd8aff1826f795f7704f0922ea73cdf41df8841c893afa96d926d9c05108ca01dc43bc7377bcc5ba6f85edd33753c122176ff1590b2c9e60070496a993d4e7797b80⟩
private def x160 : Box := ⟨(77,⟨[31,37,71,127,2207,8191],[1],144151486333966473,58,8192⟩),u 180 0x122407c122e275d9d4f10fc2ea8318df65b635544ab72a867e28956e136fc3f45b7edacd4fe7e47a6f8ec6db66205c1201e09765700e0935e9b65afd30aa94be108b336d6268b669424d123af77598f5efcb692fdd37cdbddd69afcf533364d1⟩
private def x161 : Box := ⟨(77,⟨[37,71,127,2207,3967],[1],2252074252570071,52,3968⟩),u 168 0x2a929eefb7effbda0c17ad7368eb4ff1b2a0e42509f2a0afe745e3139dafdadf29b68559254ed6ffcff7e7d0ef7bfd5a379bfe3f9edf9f7ef8ad2f3ff3700f04bf7babffe0cb37f0070495dd3e5dd476396c659e239cc0⟩
private def x162 : Box := ⟨(77,⟨[31,37,127,2207,3407],[],281497621023317,49,3408⟩),u 144 0x16ede1ddb1fc22713fedb062fed45c79ffb75fb7c2c96d3effba0e4a72dbb4cd5c7bdbfdd43fefca7cadda3ffdf8bedf7d2ee1ecfaf6535eff96df3fead36b613535aff8e7db6737cdf9⟩
private def x163 : Box := ⟨(74,⟨[23,71,127,2293,16381,24571],[1],147574588437960542223,68,24572⟩),u 192 0x344b7582c973074c512f6b28494e253c6879ddb5875b1baf3fff58f43f8497ce700100037002990eb57e12486706030f0177f268c28691a06415daf12d807be86926c91a4d3cee03fce7371250070140b03249830217e16c2f478771⟩
private def x164 : Box := ⟨(74,⟨[23,2293,8191,24571,36067],[1],295159011020430876903,69,36068⟩),u 259 0x2badb4e5a58c9211a825c73d8b38930726e87c2dc7c702d7b7ff5be4a349aaae87f34f59f31be875f3f4b2d72a8bbdb2bc71998efc272e8f2534523ca236e39a2a9bdff7df443ba7d5f5ed9ef9925c6cde59ae6c22aad608f75defd9869632d92d85d35a06a5097f47a0500ee64919bafa5b7538508672786fc97d4e82edd7bfa23d460fda2910⟩
private def x165 : Box := ⟨(75,⟨[23,71,127,2293,8191,24571],[1],73791798662800488453,67,24572⟩),u 196 0x15ca9d35eed199bdc6109bcfcdcfff1fc7bec16712f7674d3e92ffbd507fba3bf3ae7e47666ff83b2d66d07232f3ef329f6febafb3aaf566faeff447efdbc4bafe3007049b7d4a3aeeafbcdbbe75cdb1db3a9e4b54df53e4965932dbfa5d4be212796272490e1126256⟩
private def x166 : Box := ⟨(77,⟨[23,71,127,2293,6143],[1],2252313571901439,52,6144⟩),u 231 0x6ba5ca12576b98d8bda8d0df53325b2a415d076fcfb554dfeee4e900f04bcaaae24a12479b6de557a75b49575bb32dbe4afbffefafdff2ce744a7ff9659bf7fedf9e5ffd66917f9df3b920e55fdbd3347feb2ff33ca04f6ea7d57bf2f5bb61a5fb6796b588fe55f9911003c5c24000e090773c4063af9677f7e59d9c0⟩
private def x167 : Box := ⟨(76,⟨[37,127,2851,3407,8191],[1],288247865428890723,59,8192⟩),u 256 0x69d44df33148edf568281efab6889359a8ab295be6cfacafe0e60e43f0f4ac7a19ec21324877b3282d70000680c25aedef6d8d3fc896df47d7afb837c9f6860596fc1d800cc8067eea0fbca4eea3da1ae9b3969a7776e235283088930dbbc7f112dd7f467e7bff1efb25cbbf7aa79556ef746d679f12b4ce668a55fce82799471⟩
private def x168 : Box := ⟨(70,⟨[71,127,6143,131071,182431,1048573,155170303],[1],166153499814971015218509774593218719,118,155170304⟩),u 275 0x26cb4ed7dfcfda1a79896bb2888a90184605c4419a439e2d246089c727cf805d7d5c628908f257384b7d09c288b8a381f3832bf090aa5c05c9dae0b71a005a01abe82cd02b962b40601e3b81f8a19de8a663656cb67ab12aea752089d6215038efbf5cf8117f87905501427b7eb0096bce64b26bcabb5d8ebf306f5e5ac78166b980eef8c40⟩
private def x169 : Box := ⟨(67,⟨[37,127,8191,1163263,16777183,67108351,93404671,100646911],[1],365375412029297227601481876165071168225029402161,159,100646912⟩),u 218 0x26c96ccdf56c78a24a3874f9c000040400e521041c0096185ffee753caba1f1dc5527f4c95c88d3e34cb4e1c3057faa204a648926205f38001b8000032495c000154e0032480003cb5118376ac598f694b5dc8ffbfbc9b8c21f9b562cd5e7bb9924c922492127000⟩
private def x170 : Box := ⟨(69,⟨[37,127,6143,8191,182431,1163263,16777183,67108351],[1],43556144186414892401500933610032433155473,136,67108352⟩),u 271 0x12646da7d3ad9dfd6358002ff2d0722fdc789ec482bbf0dbe92c0359200e09176d9e7f3dc6fc83917693d9e70b7f3e13caa7f93364842ba1a3bbb1255fca295dcfc220056dcf12db2f3f9f8fc7e5f947913c492492474df1249dca0a075524ce5d83903c9322400300091213593d47bf6dff98aa5db724abf1b7925924921fa43400befc8e9f259244c01⟩
private def x171 : Box := ⟨(69,⟨[37,127,6143,8191,131071,1163263,16777183,93404671],[1],43556144369140424723189046238808764642353,136,93404672⟩),u 106 0x14c8a6426251d1ea8ae74637e38da16c5bab7b9bdcee84974b5c5baf1fdd3ad7155f09362003e6b6e00afd61f9b24b5d6a3760026e⟩
private def x172 : Box := ⟨(69,⟨[37,8191,131071,182431,1163263,16777183,49930303],[1],5444517995389764009039842142028196288559,133,49930304⟩),u 97 0x5b33c8a244c63c6de2f485cf9e56e277037ebf532bca3c9b40a34b4e315ae080002e467807f3c6e52776735c80030efc1⟩
private def x173 : Box := ⟨(70,⟨[37,127,6143,8191,131071,182431,1163263,16777183],[1],85070595381751912842518345730184326033,127,16777184⟩),u 214 0xca4dac9f21c5c3ad9e7f9a22b2dcb4fb9ad85af5e5a1e47f3e4c637124acb7418bbf775cfcefab7bcdcb66b836f78a035483cd3ac4e9100598de7be98a65e6f262493c59a44801156faf205c122ebf79b74387f226d0667ec62bd638a5601e090b3895fb7e2d77bf32921fac0038244e43b1c481⟩
private def x174 : Box := ⟨(71,⟨[37,71,127,6143,8191,131071,182431,1048573],[1],324518556417485507321772142551291,109,1048574⟩),u 234 0x9c944c9964c6a81fcbb900b8d07a7f69ca8a022f74800599cdd5eb9f060cf2d96ff0ada3bd65a6f4eebaaf12855ffac9a201c127749e5a5e1d4eaba1df595ff2d4521d137fe8fdffac476abc13d682d3f58df57abca4cbef66f14424be9b1e3135dd44805dbd662417e9232ce764623c8004001cfc06e0018⟩
private def x175 : Box := ⟨(71,⟨[37,71,127,8191,131071,182431,524287,1572607],[1],41538388421921053900502422742922921,116,1572608⟩),u 213 0x53265950fe44f768168d9e45d7041e55a4fd5894a97ac6326c9bfadf9f7d172277a36a82bf9df6fdd4b471897a2fc7ed8ffb8bb2c94f9c186e3cc925f756e183913f5510859e41242408cb0fa5601d2bf076a3b5a1867ab9c7f372875429f7e3fe573c96691383c05f2fde207d⟩
private def x176 : Box := ⟨(71,⟨[37,71,127,6143,131071,182431,524287,1048447],[1],20769187608338702359006403383716393,115,1048448⟩),u 145 0x3b496cb5452641da1c53a89ae0b7002a0030f169eaf6446a21f0ac2dcb9f331f98420f9aff637fcd99957c5be44b337e364e72492490082f11de6596493212ae10e3d89038⟩
private def x177 : Box := ⟨(72,⟨[37,71,127,6143,8191,131071,182431,524287],[1],162259432951691703083342744188329,108,524288⟩),u 260 0x2b901f0480b8249b21fcaaaf8c65b6d3c03c12512f96df960eb5aea6fd4ae7be629937b6d986b9b43f9e579df6c2efe89b2387de097abf40f4df8ff89f8d8911e207381bb33fbbff33082f8d51e3440382575b589872ae2a28979e2bd0d084f3cee00a2a222f40e2d173261c77d7ce2e8d25198da76f9fe1322f7e762c0cee76c2f8854f04eec06fe5e868e410⟩
private def x178 : Box := ⟨(70,⟨[37,71,127,5701,131071,524221,524287,1572607],[1],83076756801459749734212730676974521,117,1572608⟩),u 209 0x4a978e4df5b24f832932c99d7ff2ef115fdbf37479d7b9f679bb3f2ebcd14cc2919cdfc2cafeecdf0f8dafa5224aed000a1df37b85cfcd1e1b99cf9ffb9989df7dd942f516c73dbb59f1b7322b9ecc9401e36fb403f50051ae3ae03005baa1f7fc5577ba0298b7e158d04⟩
private def x179 : Box := ⟨(71,⟨[37,71,127,5701,6143,131071,524221,524287],[1],324518787612777536038736190636729,109,524288⟩),u 291 0x33245326691721dcbe30f1662a924496c3855225b6486e003106b366964caffb53d8c315b94924b8aabcae249b73557fd6d0a3c89530264180048b613f01627b0030030070494b9adebb757e698efcb7e56aee52ca34bc88c58ef7cab964931fc6496fe63477a2975d48b5f5b7e79e38a8f9f865734fd825d9e27890d1065248abf92b37884a5745ee93c7ecadd4622426b1ca7000710⟩
private def x180 : Box := ⟨(71,⟨[37,71,127,5701,6143,131071,262111,1048573],[1],324519097175939608712361588813081,109,1048574⟩),u 219 0x1448a24c92fb9fb761d7bb43c7f4acd6ce47208f22e265df286a29ef296d3cd594a59e74592ea7698cd56050729316c7fe39e91b4bf4d0a7d95a0d0af9e697a9d3dcf1b05072fb4422b930012e22eadeefeea101a08fcab772c3c613d7bf6acb22108803402e49073a65a7e3eee⟩
private def x181 : Box := ⟨(73,⟨[37,71,127,6143,8191,131071,182431],[1],309485897898844913345825367,89,182432⟩),u 227 0x48936d2cb74073a01c121296b1f9bfa7e33fc6c5cf0c8974dee6f5fbfa87f7e7f872f96c8d22fa717aaf31b05cd48c3ecfa06011e44108a592bf8afe782000962b924920c06b80003f6df8699413d24bc2e5d5ebc1842410006c301bf3755018c6493a67fb0a4b4385b3bc9573bc7760c9⟩
private def x182 : Box := ⟨(73,⟨[37,71,127,5701,6143,131071,262111],[1],309486413607769424458155597,89,262112⟩),u 203 0x11a4bdf51e403c12dfccd85d7cc6551c52d9aa34ce2756c2a788ad98d12932ceb4ebcd7b249a0d06878dd2f2d05d4eabe710ec9ff5bf56b3cfb3badb82d19b5e1e85dd437e6fc6d16faa8c600e0969f388e756a3dd0396baa5819812225923012af3e0b05cc09649e⟩
private def x183 : Box := ⟨(73,⟨[37,127,5701,6143,8191,131071,218111],[],9903557613264494224315545479,94,218112⟩),u 122 0xd11773aaa2dd580e989cb2791a5b63097ef3aa15be22e562df795f70ff4a3bd155a3fd8685a9679bae4759764929ccef41a98ab2d4cb250cc50de899ac274fbb13131⟩
private def x184 : Box := ⟨(73,⟨[127,5701,6143,8191,131071,168127],[1],618971507135649981016918257,90,168128⟩),u 111 0x16c8f22fe653f9279a33f6b5fd5fdd82bc3e739171c4a3b1e5b2bffd75df9d552cdd3625ff33018f13970434ee0f2580b2616f1248c15830⟩
private def x185 : Box := ⟨(74,⟨[37,71,127,5701,6143,8191,131071],[1],9671487323543229226307757,84,131072⟩),u 251 0xae5a71affdcaecbaa6fe4f99f0710547d1f8801f0480b824ac9255555a75471cab7e8aa3ecc6ce1cb6d9a6d157863316e79f475afaa39aad1f7e36c7ea5632add1a7699644e2ede793dba687353cbecee1135a84f4e65b5e51c584b4d8bce86d16fbe959b7f93e76a8d83ea1beedbf41d4a7553300f04803825edb7f49ccdfdcf0721573ee5961fb960⟩
private def x186 : Box := ⟨(74,⟨[127,5701,6143,8191,168127],[1],4722413860698781431567,73,168128⟩),u 212 0x34e0d257e060ae0aea72562141e08d2505fe596c5122aed5db1b63768f1db0bf7f480080009d924600005911a000c0ba80161dd46e969636c6d36fce272757e2d52c9e0512e7c2605ddcee4828108448d262915c5e06e01cac180673d4416733fbbf6a26e050⟩
private def x187 : Box := ⟨(75,⟨[37,71,127,5701,6143,8191],[1],73788155454244106067,67,8192⟩),u 302 0x552a2932d335faf99acb00f048b9b2d847913e9d9e47fd28d2069161533097403e00b718d02837935c03f90fbafffe64918f358002be7f2400ba001fc2538effff059d1a449dd78133b4faf00038bf76a060296403824b657bef9d6e391fcf2d691c7771a96632bb5ffab354c7f73b34bb7f9bfd7e87a3af86128845a637acc959faf33f55c9c4013b7f34ce2cf61c28909726b8876e11d7f16b08b50a0⟩
private def x188 : Box := ⟨(70,⟨[71,5701,131071,150343,524287,1048447],[1,1],10141224992573855302173836083491,104,1048448⟩),u 253 0xd7d397df7debcf16672fe54e7bf2c95e4f620d22cc925257a8a53e04f0925693e39d9a02b0c172e4847070a81108001d855cba9c4dfaf0d33c5df85490673aac6dffebc228f4799362fc4f825727b27c0dd4facc236e0367172f9c55ed9bbb32c925d5d4871eec002ed45f93bc617ffd67ff37ff59be0652b0b40cab492c⟩
private def x189 : Box := ⟨(71,⟨[71,18793,131071,182431,262111],[1,1],19342855800689411081927529,85,262112⟩),u 255 0x176d5149abd2f5f82eca6a266cc4a972893422270002ea0cbb5845740dc197402d9e5544256876e055403e0ea17459c003bae221543093ad1484dfa5f87b2a9e73ea25d965d7329fccb2ff7eb35c5e2ff8d24b7c377cf92ada067c9258a8a479dbcf2bcec2ec48280236aeec49c6ade9f0fb70f19f3520b3b7fc65fd6c259⟩
private def x190 : Box := ⟨(72,⟨[71,5701,8191,131071,150343],[1,1],151116460682401041985629,78,150344⟩),u 186 0x52c845867568797471334016c57d3a3491e4512687c92f89ee24a927d7f732480033fb68670017fd2a06cdbf639db94000704bb51485768a4224876ead6dfac7c8f9af415470e555e7df79f6e2117572affc5ffc924028387060a38173aaebc9⟩
private def x191 : Box := ⟨(73,⟨[71,5701,8191,150343],[1,1],1152935894914977699,61,150344⟩),u 278 0x5935c9f4fb98bf38d01bbbf9a08d254e2036c5dcea70f93c3c093e76bb4f1246596b94cb7f3c9e2102ad279bddf30337dc88b8ef6f3c6fc552421e7c56d1cbcf6c681e3e839672ea727659079ee9b451417000ce4fc007808d9924400a05a02d6c2cc25551d9c5f3af25f366bbfe6ba5988a2bbd94f87861799abcb0c17999545d9687433635b88f4f99⟩
private def x192 : Box := ⟨(73,⟨[71,5701,8191,18793,131071],[1,1],18889683228380189180979,75,131072⟩),u 173 0x14b201e092be7136bcd363f259fd7493af87767e780038246c2576b8958fe5b2fe9575a124dbedd0420054064935cc13923009a1401772c19dbb0bb2ee42994ce65698596fbb1d8be5bac108de2c4179f2bdebeebd96a0a1f5579⟩
private def x193 : Box := ⟨(74,⟨[71,5701,9397,16381],[1,1],144116816352514011,58,16382⟩),u 271 0x2bc1cb0e59cefe1822b95c8b9ef2b77bf0a64211057755e000ac6fcf67cf451eb124889e06b922800d60e575b1a736fe3a3be7c76e9ff0ff6d3b7ffaa39079ff7b472e3cd57709b7e424c14ccfd844036083376764905fdfb3f54be53f149852c1446c62fc02cd7484d4c6497822a076576b1caff0b8d201706007b6ea2238143ebbe7d62f953dec⟩
private def x194 : Box := ⟨(76,⟨[71,127,5701,7103],[1],281520032135721,49,7104⟩),u 251 0x2b4c96caec7598a7c050c23c28a4a71ca9da00037e84e5c1cec419e794446929778057598dde66b02e7827e6ba21000c09e685ad78b042520eddf1d9f1cff37da05558aabc29f6db67df9af6e87db89b41a776d87692da7b4d3fce6bb5c577cf65649021a001d8b192fd85dce97cf5d1c174088486ce88884f319⟩
private def x195 : Box := ⟨(76,⟨[37,71,127,5701,8191],[1,1],36035237890726407,56,8192⟩),u 252 0x17502e0923481a45cbfbefee30fca72ea5ca33ff7e6f24e9f140180b22eb788175300b264934c1b0005d4fc000a00aa033bf96685573b1540a0dcf9600f0480382426f96355a25b700a2c1db7ccb7c4e512571176eedfdc1849d7b8824205c77fef7c363ecdcb249520d55bdb74da49aafe57fe2ead2c222487968044c184f20d9e⟩
private def x196 : Box := ⟨(67,⟨[37,127,16381,45613,1163263,1572511,16777183],[1],83076753922418656551880300986621303,117,16777184⟩),u 255 0x6c90e16ca841e1548a65b8325c14053830d3be86931c26e68020123a41c98c935c0a0299170006b7816eb9720020009fcc0dadc284957c5ebe1f19c164614e60afe110d007f3c0ce0670024e21fd200891f8e6eeefce04690881b0000be0200064929e4724beae46916bee6ed2786700184a2138e93e474cc21⟩
private def x197 : Box := ⟨(69,⟨[37,71,127,16381,45613,49141,1048573],[1],9903526770286026709211689311,94,1048574⟩),u 163 0x8f26f92d8bf80e584e5126fe926bceff4f11c06690e2840060373b9da6329e56f343c896ebc0235cbdd3fc35e480113224d7f5004842580c92576b400d0324a88c926800cf9d21e59ebdf92859f1363c1240⟩
private def x198 : Box := ⟨(72,⟨[37,71,127,16381,24571,45613],[1],4722479170814116419717,73,45614⟩),u 261 0x14c9e7559d0a343f56d75a4523f2fb22585210bd63eebcf2bf88392bb2a4135b9599bdf3db2ebfbf880f0494755faf0eedceff8d2dd10924b943496df789344ee4b7f8f1b760fb4e5af47261752ffc6f837c09207734b9ffe79e756e61b003825d9f8d04286a7ce72513ffeaefee8a9064927eff334b7e5a0576b639c5fcd9ca9e0e3b8c0925823440⟩
private def x199 : Box := ⟨(75,⟨[37,71,127,2851,6143,16381],[1],73796593462464517647,67,16382⟩),u 301 0x575b14c846cbe39ed61312176493284cf3ce712f9f2db7b7bdffbcec30e6fef964ba89fbd14b3dff7f8f478b2400e092fade4a247ce9d5b1dd7b63fb14baf7a68c1c9fbaf6579e8492d24a93071ec43bba6e7ce3fb67ac3d799fb1ecea3f337cf387f6febd57bb543fc8eb37acbd76ffffadefc17ff87b5acb1e5eab6adddcba343f9196f358e4f956d2925f6fc48d7ddbf2ad7de7cbe5a6c3d468ee⟩
private def x200 : Box := ⟨(75,⟨[71,127,2851,6143,8191,14207],[],4722937864953532079029,73,14208⟩),u 262 0x2153ae55e1ba6acfda0fcf5d5fb32daf2d82512f2d04547b2c6f43ea3bad2bfadb2dba2d66ab2a431deeef5fec704349f2abd9fbd23b52cba1557b351c77fb3f66f9e783ff95e35ed7401ff87ecaa7f8ffc7dfd5cc75abcfeb6c4df3ef85cd26a667e6935339b7d4cfcf2aee55a466bfebe23b55beabe463657935554f5bd4d65fbe⟩
private def x201 : Box := ⟨(76,⟨[37,71,127,2851,6143,8191],[1],36900549236984730117,66,8192⟩),u 280 0x2d81a5db7245751b042a9fee93f8268d4d619f0845f3582a1572e1f05bb758e534847ce26ffdadee32b6867edb1554587f51f3a523596db3db599abf8164afcd6f99ad6365ffd2d6b2a63c2eb976df9bb9d57c13023400e1dcc8884153569f6edb0b64b972f99a9b02682407825bb4735fcd55933e00e091b35d5ba0c255108be1dd013334d8446dc926867aa89⟩
private def x202 : Box := ⟨(77,⟨[37,71,127,2851,6143],[1],4505011504942587,53,6144⟩),u 248 0x57113b54730a44ad0927bc5d5f0fe5ba7afc5ddb685b550fe294f32bd3e547ebf96934d9745e08d94d53ad7d4f6795664da97da3ff92657bb9979b1b3b61be55a55a1b1b7e66b3ea6be6d62b4d6bf33698ddcd5cf9deec3cc77552e3820629d767efa92d9bc76b0fe6aa6d7a736d649bf803824a25dee8bcb5a58784a96160d931⟩
private def x203 : Box := ⟨(77,⟨[37,127,2851,3407],[1],35190802762653,46,3408⟩),u 196 0x19325b424bb83f3a5c17007cf6e03e63aa001c120692ddfe5804dff6f75b75a31bdaee3985925db24e257ba10dd5bcf3120a2849dc2109d5593eabe9db754ff3b5d000570edc066dc00daedd27f2a534eff3c1dec5fef3cbc49136fbff0bf24dfcfcab0⟩
private def x204 : Box := ⟨(72,⟨[23,37,127,3407,63463,131071,262111],[1],618973777764461367427290207,90,262112⟩),u 234 0x3449adf8bdb707f5ff76aaaf37dfb2d4d7e16477ac56bfa53cf3fe578a93598a9dbdfee9be11098a22eeef793e63c1e703d20fb939f4d0fd34b0d9c7e6ff16b672e3825f3e47596647f5ababdd7bf0a24a76291134ebde8a9eebc99fddc76fdd0ce1daa04a00c1b64ae386920d7e136fdf2dbdeb189dc830⟩
private def x205 : Box := ⟨(73,⟨[23,37,127,3407,8191,63463,131071],[1],19343004351853615684183167,85,131072⟩),u 206 0xd92baf7db2a9b7e17bf4db7668cb2aaa907159e3df9aa596c55ddf06aaefb377ff2db3b3bd0881e6a88f579e66dff3692aebbf7acfcd2b35e6516ebd84041c3bb5541947f99bee7368490bb098bf7c914933970382815ebd19d982b27b89201c12f2e9f7f139524916⟩
private def x206 : Box := ⟨(74,⟨[23,37,127,3407,8191,63463],[1],147576537539605371777,68,63464⟩),u 239 0x12e4572f51b0d39a7684bf17ce487f140b01b9f369ca3fd2d12e213a8e8a3f3e12b64a9315d552329eb43c3ff79041ebe79ce0106592aa0e76e15d09df3e54092c20e979b6fcb7aa5a59ffe8493e31baf9cf4e80403824ab77c10053a07f6c56b4adcb2d37f7dce24dc5d5ebfb94400a01342b926b73a824⟩
private def x207 : Box := ⟨(74,⟨[37,127,3407,7933,8191,94207],[1],75559575763437137732163,77,94208⟩),u 146 0x5b14c9547d5fcabed686c6b6a47a0bdfa6ac63fea592349acb32ba349a4fb65eb6cdb663acd14b3ff0bbb88c212afc1e640e2724906b9b8bb2480002e0012200337c7711aec1402058⟩
private def x208 : Box := ⟨(74,⟨[23,3407,7933,8191,37591],[1],147574937129484579063,68,37592⟩),u 124 0x552f3ed80d2bb3a49062a029b16ca1ce13cf1786f033d0753fe846935b389df29cd2eafe01bccfca704ebe6aad071e1db7e395109d7ce8c819ea8153c1⟩
private def x209 : Box := ⟨(75,⟨[23,37,127,7933,13627],[1],9007937604854697,54,13628⟩),u 236 0x5325359d492ed5ced06b1d31f3ed0343f63f99fdddac9e4a9342a374f6d403c94e6132480000165e2bafbefffeeaa32b54b061015cb82014050f99c00bfbff6f73a6bda62dd4003bdbbefe572ed7fff7e78950204e10037dc010006aeaff2c3f934722ea76fbf3945e7700a2579f244fcbe312689⟩
private def x210 : Box := ⟨(75,⟨[23,37,127,3407,7933,8191],[1],18447357866815142907,65,8192⟩),u 213 0xbe420ad6d874087fe2d2ff9ec580b8259da6145a3e37c7f0dd5c296e29edf254b3438aabba960e77fda1fdd3438bdd35514c2ea17b75add389dc9d64575b7efea9fc65175d7737549f24a054f9f332b7a37b665bdf1a8e39ae7e476ba2fdbce87fc03c1200e0943c9be3771adcb66e04921⟩
private def x211 : Box := ⟨(72,⟨[23,3967,8191,27253,75181],[1],1180602652855469225493,71,75182⟩),u 292 0x2259ccaeae100b88800c0674e3f14481a44f09225c30801a4843706766cdc3e9d3ad8148004e750061e3f8cb2572770016dff4df95b79084e8d2dfcf179f82ecc24ee62481d701ac0008fd61001bdd69745af37a0e065e64515a7ff7f9ba227fd770b2ae93fcc7dd7b49ce2d3fada7cf458fae01720e469c3863d0002e8bdd1f340152424da9e8dceeefc0524⟩
private def x212 : Box := ⟨(72,⟨[3967,8191,27253,37591,94207],[1],2417880728140156319534007,82,94208⟩),u 277 0x34f092ce4e5d00019645a0d76b97370000a4918950037038abb5cbbf6ffae96b040cec9208050b6a7d4526fb59cc4308fe6cbe15aff0f95b2448bbf6dadff1534484fc480d7270800670011a45127e4b49d3b348e271c830b9ea7f6d80924d338b934ce01fbfab72a80c573715500927172eb72d01893d803d65955872dd3dfd4e978375444ac280c⟩
private def x213 : Box := ⟨(73,⟨[23,3967,8191,27253,37591],[1],590309178163231982223,70,37592⟩),u 167 0x8d201e090070495f4ff75bcc1a5acfcfab4bffe7e653eec15d5a1ffe4697f88449ec5c5965877d555e56d9d631625bb1f0dc77140e571c9561404e2480bcf3314dff269affcac55b184f4dfdb37542d4d6d52d03375c569e8cee⟩
private def x214 : Box := ⟨(74,⟨[23,37,127,3967,13627,16381],[1],73788813281940003543,67,16382⟩),u 177 0xa65e78fbf304f7a1b0dfda7d39fcb1721e05b33ed76c2bf67795b7120987180093432c96cd6aa82922dc9ec637da3eef651fbd17054b5a5e26a79c99acaabd8d55786cb70b7ba05784a96b3697ee8f7f78880092596449240⟩
private def x215 : Box := ⟨(74,⟨[23,37,127,3967,8191,27253],[1],73790610204278340147,67,27254⟩),u 137 0xaa4a3b4fe5bb765166b7fd99aa9965af37fd2f55577dd4de5f159777bdca389bd4def8ad54450c666fcb58f3201c1256ebcc7aeaada6a5f98fd75e666108bf128277242f9c9200800⟩
private def x216 : Box := ⟨(75,⟨[23,37,127,3967,8191,13627],[1],36896658909246722973,66,13628⟩),u 298 0x952ceaa5facab74b5584f9fcd55f9f59f5d1f9548e2ed850f3544ae5f5fd91d4ecdd8ac2cc5d1481df96b184d95ff3efda07b3976ffd5785a9e57e5a8113dedc74cde31e7e4078246d4d3d85f73be727ff8ffd4534f1aab34336675edd1a7c01c122c4212b53c3b696cb7fdbf5f75e71afe56a9d93531349f167eb37effd6af75f5eccdf9aa63f9e2e5f75aa6b2febdb3ccab52f8b67967dc49⟩
private def x217 : Box := ⟨(75,⟨[37,127,3407,3967,8191,8831],[],1180646035393809456107,71,8832⟩),u 146 0xde8a426b555b75e567fcb4d698388be6597ac7334fb5e554cdab63fb5ef7e6d6ce21eef87c179e35835eef759fc57f708455ab4f7f958fcb5cebf6d8a59bcb54fab5795552c7e6fd6afe⟩
private def x218 : Box := ⟨(76,⟨[23,37,127,3407,3967,6143],[],2306116556318174563,62,6144⟩),u 259 0x8b99a3f2bffe65ba33fc71cb7f5f9cef72e22ce67c72b7650309415e9ff913a140a9d4ccdc2abd3ac7184fd53b4baaaf2a58feeab366b939740b43c5383f273b41a1e6ed0f2bce7cf77c85bfe4f9bdd51fcbdf63247f355e4a96d5ac35e536ff73c7ed92d7389d6e38577ce738def92f47373dacf5bcbf335b6ef92b89f343be⟩
private def x219 : Box := ⟨(76,⟨[23,37,127,3407,3967,8191],[1],9224841630865457193,64,8192⟩),u 251 0xac900f0496ca529e657e2ad1cd1ef6c476857f75e8a426d1ffe5e6ebcd7fbf62b4f35e555a5b6dfbeaf3337556eb554275b248fec6df6a3f1f8b7c573e73449db9cbd8831900e09336ed5edb07547379957bf9fbfaf8a2546ca5655bcf9ace2ae696e87eb2a9f673e1d35b7ed5ef9d6f8a8efe3f29b1debe273d50ffdbbf2c909ee0b0⟩
private def x220 : Box := ⟨(76,⟨[23,127,3407,3967,7103],[],72067727712615079,57,7104⟩),u 235 0x45fdff37cbfb747ddff9e6bdf4735b1644fe57f957e8252d18b7d9c4ed1fbf3095b268aaf7d19fd6f36df8d6f7ce2fd710f418fa92eb5a78d2857bdfe76ede67ceac2bad1295f7fd9bee7dc3feb37fbd15e6eadb67f96bfcd9e7b2b7cbf30f4f4dedd79fd4ebfeae7babe6f74a5f3f247f2cef77ffffc3c3be6⟩
private def x221 : Box := ⟨(72,⟨[23,31,6143,8191,13627,18793,131071],[],309487474450846383015126773,89,131072⟩),u 210 0x57ceade82b1d810592b5fbf1bf3852f6f1a6d79a1ff6fbfb4eaedfd9f445f757edbe61bfa3852fbaafcd78e5b64d3776fd7878f5a4b77329e1ecd968ec7f5d7d3a2b54b56dbdf2c4473e72ec5533ddf6c068791df682b2de1488dd15dc1bff0de799d96472db6be3f851⟩
private def x222 : Box := ⟨(73,⟨[23,31,8191,9397,13627,24571],[],4722499208590374778219,73,24572⟩),u 188 0x576af359ff29c4414e4710b578227e50b5b7c55a3f9336cddad7e57f87f268b7efcc57766bceef591da1e1349bb337eca38632a95cfe995458723dd3585ad37c9ed426c0a8fe37c91d4ed8a6c7dcfaf3abaa0fc91fdbf3611539f37c2d96666⟩
private def x223 : Box := ⟨(71,⟨[23,31,3407,8191,18793,49141,131071],[],618982583432672529740170091,90,131072⟩),u 257 0x42ba21fb2f511ddfafc595cea542d342a8c1d56f1d3a2aa2ecbd44777ebf1669d753e51e8a4a59dc54473ae5f0e699999544df3d7caf7e570cbcbeddaf634b4eb6df9f3a3aabd5967fedb9d345217613d2bc309eb07a167a256ee03bf2dd7f9be75fbf4bbf6b69e238694b6d615a3cfdba2e9b51d4974fc63d2b555619dfcdb6dbff64d4eabfefd⟩
private def x224 : Box := ⟨(73,⟨[23,31,3407,8191,18793,24571],[],2361297233882826031451,72,24572⟩),u 301 0x165daeb7e5ad0b4b38756ad2dbbf7fbf9f0b7cfc93abb6097cff6e23065132a5a3eca63797df7e9b57950cbbe71f0d94d4ff534fab172ea6ca46905408e6b5378b1d6d3b62256bff37acfcf374fc894c66abec8ef9fb33357ac2ba6de35946ed55bce7db9bf9bfb7455e47dc3452e1058deaf6f20e3eaf33d7bd76967d37b9f00704969d57f1957b085748d95f7959dcbff6f5f2d43b6698fed8e9f3a1db31⟩
private def x225 : Box := ⟨(74,⟨[23,31,6143,8191,9397,13627],[],1180672851669475082927,71,13628⟩),u 235 0x13e72f4ad0f1ad83f2b1d1edf5d6ce932ab668fbf7e7d5710eb1565bf007824a727dfcc69f9b97211ea9fdb885e62cad78d5a651bffe7e5ffb29911108034ee77b54fdeed633c51ff8cdf9edff197b75da1e47faa163007048bab54cdb4fbf1baa2fcf66b49fbbdd3d5f530fff0ef6b76fb69ad1496efad996f6dbf26⟩
private def x226 : Box := ⟨(68,⟨[23,13627,16381,49141,75181,131071,253951],[],162259544994188347550596000868137,108,253952⟩),u 237 0xba21e9404ddc14ffaa1fceedf35b6aaf50d6cb6f46bed749c3a19b67bafaf1ff35a5271d98db3f356ef2f58cdb8eb7f8a93a9fcba63a7b2b0b9fd0fe9e8d27cf2ac2481ad618f7cbecaf2ebb3ee31c7f36e4e35a9e16bafa2786dc1e419be62abe36156cc30b361059bd783f98b74d5df7f3caf1674ca66⟩
private def x227 : Box := ⟨(72,⟨[23,31,13627,16381,24571,37591],[],37780702618860110066587,76,37592⟩),u 300 0x27dfcb6ad596ba67ba7b754f1f87e9b662ea3109ac77b34cb7964e6c5be666f39da4a93e2d5e797cd3edd9a4f95e6eb7a7e82fdb6feaabc1352edb3947f33a3b2a5cd151fc5af1adeccede6da07c76fac3403824b4adbd9b75555e52e70f1ef9eef12df278f477fa97b36595708958479e343fb75aba01b727feba05a4f963d0ef7cb7edf53f37dea6dfeca55b3dbaf3d5d7da1b58ab78f9a66⟩
private def x228 : Box := ⟨(74,⟨[23,31,37,127,6143,13627,16381],[],1180726416243986278019,71,16382⟩),u 253 0x3b1b35d7b09554ff3f7e5d0bba867067fbffe53c57bf1f67dc4a7d1a8efeba7f96cedf8392baeebe79e1b3e7ef2e9ef3598bd666fcb12855b1fc2b2b20a875b7ebb2ce7a1ebc9b13a9d995b1bdfa1be3757e89744f66b64a98f3a1d37c9655b1cba7a3a3f9d31b9adf17c01c12e62af23b5faa96a8dd53e6dfd614b7f3c6b7d7b518699⟩
private def x229 : Box := ⟨(76,⟨[23,31,37,127,3407,6143,8191],[],147610643331703353469,68,8192⟩),u 298 0x25381704955e8972a36b596bb4cb63a65ad85210fd7740b384ee201d14b35bfeeaf6fe856f61ee38a68f57adbaef77f9eef70b1c5c3a2cd98cf6bdff3e7f49d9b3b6c117b439af74569ac7e7beffd8d6ea7142ff8a8b9941397406878d68d29a2e75f96baf317cc078245403824b5da87a1daeead3a0d78d9a5a530ac75d776fbaab4d8bb7d5ffd75aef5fdfc7eb6bbb3fc7cc23749cb7d7b5f5a77a74cf876e74be⟩
private def x230 : Box := ⟨(77,⟨[23,37,127,3407,3967],[1],1126216778276823,51,3968⟩),u 280 0x4a90270480f82459202e09098efa9ff17b1e535ad67ffcb3df93a0f2fe5ae63fb4f66ecff6b17ce5c5c58496022c02d508c080f048982c000e092b4b9fd47b16dd47f6c1dadadb4fb2ff797ca7efb7ffdb73a4b75e4b972891a7975d40fffeec6dc30bba7336f42e26b76240fda0016ba5d4f076084a004dfc03f8574ddcbd3bf475adf8e92259f925b3cf76f1bfffe88ce7674538001841e0⟩
private def x231 : Box := ⟨(77,⟨[23,31,37,127,3407,6143],[],18021077198352259,55,6144⟩),u 183 0x4dbb9ee89460bdb33495e503aaf5fffcccbf2db027fa5d4fd4a6bca2dfdfaffa25e6442654bddef93adceab6094197f76c5b4bd656eb0e616ed063f6c33fe7afa855b9eecdc1c860fe5a3bd269be6b1803824db7bb6fd7b11cc3b473fde9ba8fdcd6⟩
private def x232 : Box := ⟨(77,⟨[23,31,37,127,3407,8191],[1],72087242388915849,57,8192⟩),u 145 0x5126aee25faebaf8a4c0e2fffff3e7af94b8251af7b94403da69fdcabbdd552472f6c56f3719f28e3b5bebb9e39d5375f33acdc6f7f4c5d8f54f955ae8d258c2524f1440918d95471e103e0e⟩
private def x233 : Box := ⟨(72,⟨[71,127,6143,7103,7933,8191,94207,131071],[],81130039999041545184343341968491,107,131072⟩),u 276 0x421760469e43521bbe7845432d9e7cb519ae33dd8e16861095c46db878b9761dc3b131122d75ebbf0711e7872cd59f94f9a64d32eaf8ffc5f1bf1bfaa75ee692f72fc226f9fb387fea7d5e5dd692d4ffd26b8dbb5973f63f5b64b6fb76ceea3b26e1363a5335aab8aaba7cdb7ca657c357cb6e27bb649293aa5accd7110f9cf3219e99777b4cf647e6dfdfe⟩
private def x234 : Box := ⟨(73,⟨[23,71,127,6143,7933,8191,113647],[],2417886444575360317889581,82,113648⟩),u 170 0x10845f4f5d8bf34e373f141e8ec56fd8dbfeaf3dcac7f6b1f9f315757aec4fcc67cacc5abcf13984dbe04c4d31fcaaf0fecb7e4b51d93d78392bfaefae87e37fcb4bb8876777d98592d99ce9ae887e3df34ade19cebd6⟩
private def x235 : Box := ⟨(73,⟨[127,3967,7103,8191,13063,24571],[],2417929000210922287470877,82,24572⟩),u 198 0xd8ba89a9e357dcde3ba8e9637e6adf39694f4bb3bc54693b75f176bd74248714fb73a799924a4afbaf3eabb65abcbae6f32d5418e17ae6d3337e5ad8e77cc2692d662e99b3e71c3df677cdee63ac137b9a4fda6d1d35359b6633f2b4d5523ad655559f7b7e5b6773e⟩
private def x236 : Box := ⟨(71,⟨[23,71,127,3967,16381,24571,28411,131071],[],316914131149930231289075669099,99,131072⟩),u 297 0x1b93ab9388deb4fabca5076c128fc3adf9ec2ebf557f7753aa1d60ed429b0e76bfd693a34b7282a4b6779acc7ce73ae79af371d60ffcb3e6baecad0de67dd43fe2b4b0b4ffef8e9dc47b08b67e999bf29b378a987f76579fa6c2361c44f7bf9e2b5d0739ea2a2de8776f779f328e8d737db897aea6f22073fc6bb73a9d7fe7eef8523665562d9dd4dcd4b26df6ca5f3dde876c7f2abdfbb41592d4b2471de⟩
private def x237 : Box := ⟨(68,⟨[23,71,127,16381,49141,113647,126943,131071,524287],[],42535335725038233284227531946059761359,126,524288⟩),u 300 0x6dd7557e59843a75c4639f7dcf071d8549d8d039b12d9ddf0bb6fc772e6ee7fdb93e7bb23496c51516113e6ea3a6eba3a19a2e3332df35a164def90591ec14f5ff31d68b11dd51cbe4c5daed6272aca3452073b4dfffbfb4cca6e51fdf3336d6a7def609e2fbefdd9c451dc96666a52fb938cd0cf30bb7dc2cb6d3c5cfb8ca67d29e3fee3cdb6d4ef36332ab2da91bfb4c59c44f911698f91e8d50ef36fc⟩
private def x238 : Box := ⟨(72,⟨[23,71,127,3967,7103,16381,49141],[],1208958643041642815371327,81,49142⟩),u 168 0x2f9fb0847bd6c29753177ee2a7b62f5f751eeb5ffd17bc2f9ba6557b2994a6bb6ffbf7eb22526dfaed09c6f9cd0f142706878db2af476bf1d34198d553e55a00e097b6cbfa56bf7d55eeed6c3e7966b1c58756bf6fdd78796⟩
private def x239 : Box := ⟨(61,⟨[71,127,94207,126943,524221,1048573,1572511,29092351,67108351],[],46768052778992033311647246954102956858935954739647,166,67108352⟩),u 215 0x19dae8d2649343dbb245e7da7339c185d4f2a5f3e6f94cffc58390fc60f450f41b1759d0de67cad1a3fcae213436e7f9fb5bb43cd557f0bae6ca023c6578b77986bd8bbdde6757b29fd58759a9d53d66ea5a99cf492682bf60cff7f874cd7e4aeee77f9ff37fc3b2afe91f75f3e7ceef96ae⟩
private def x240 : Box := ⟨(64,⟨[71,127,49141,56821,94207,126943,131071,524221,1048573],[],5575190165575893687206360916134924357861287,143,1048574⟩),u 250 0xa164c4f452bdf99d135c9f3f6088345aab496c74447cf2d67bce9cbe73effebc1ce769e6ced87d987ff7e675efcc6362f0720f34720ceb95f9bc77f5ff6f4527caf95f330eb698db5ab6cda636fccea3b7f8d3aa6c253f6c3522cbe6b99a95b0d43ab618765b75fdcf4766dd5b7f477d1f803825cccd3dedd3af2f445f85dbfd3f5bfee6e8a7c6⟩
private def x241 : Box := ⟨(72,⟨[23,3967,8191,24571,28411,36067],[],4835923895996002084681309,83,36068⟩),u 202 0x672fd9e99ad99a9f6df9ecd52d93addc4cb58c5d9698cdebda2cd4dd359b6bdb2aef75afdfb7f5fd36dbccf7ed61471fcb5bb72afff7fd03d52ffceb1efbd1c9becd2d8f88f74ff1d9e965f5d5595e375fccc48955bcdd2ff7b23fb29ac758f0723b9e6be87ff58b7c699⟩
private def x242 : Box := ⟨(74,⟨[23,71,127,3967,6143,7103,16381],[],151129056067333017537821,78,16382⟩),u 285 0xdd9245cbb2d6a8b5ba76842132c4069b0fd32b54c7deb00f04bea985c47bd6bf7c5f957ee9f3555074afb3ef2de9bdfd7ad1f88aee5d4e01072ba7f99aeb49f07be4d94e2014187aedeefe1fc9bd8e3f95c664038243aadfd3bc1c94ba884a7c8e0e6b8b2d9a47e749c69473f3f1b5867f6e9f0f3e5bd8fb4fe6db33f55516666b1bfef2bc666dd5bf622e7cc363d0bdb723de7f5b7f4be⟩
private def x243 : Box := ⟨(74,⟨[127,3967,6143,7103,8191,13063],[],604506851503630117290041,80,13064⟩),u 283 0x21313e635b07a3f4a7ffb43c42cf41e7393ff0e32bdb43ee9fb90fbbdf7dbaf22f747d28cfbaa29b55fb1ff55736403825b6555ed43d6bfbef794bc1cbaf9c9fc2e6d54d9a1dbece1ffe76aa589cf3cffb07273cf3fec99698e6e7c78e3f8fd8f43aa0383ad6ffff8fffd67baa95a18a568679a292b1b32abfaa5f6fefacfe9b638e2acd8f547a37172deb31d63238f4ce66⟩
private def x244 : Box := ⟨(75,⟨[23,71,127,6143,7103,7933],[],18449424062879183459,65,7934⟩),u 299 0x14fa70590a7f3a9437eb8e0a0d7b7ff1f1443d3dff3bd3debc8affc2dbfaf1ba38bf6365a59773fc221d7fe4cc8e3afdbeb0da9fe01e092f99eb745f900e091b1b29fd951f8ee8ebe578a5ed9b49666db2dadb3ca2ed75ad196f6b2ca3631d7c7473596bcbdf755544aaf2c4ae77cbea33dd287956f93e5459d4feac4ca2fffc6d9bcb58391ec4b3edb6b1eccdfedced7f6fdb7fe6d66fed3e74cb6b1⟩
private def x245 : Box := ⟨(72,⟨[71,6143,7933,8191,8831,75181],[],4835755677992810289082993,83,75182⟩),u 296 0x1749d964abcb31d59ed47a9d335335b1cce9b5b2fff9bedf4cd51f72cb59d3a5f37b1b7aa9bc627552c8ff7ae0ead216369fdba9db5be5f999b8efdf53a7eea86afeaee535274763f23b522eeafdba634fa533337bed7b4ad64ea5a10d0e33f9d6b445d9fef3feffdada375f4cbb9f7e4ed265398cd7cfb0ab5a3633d459fa8b3f65bfff336ffdf9a555fff3db5feda87f25ffd365ce9⟩
private def x246 : Box := ⟨(73,⟨[37,71,127,7933,8191,8831,24571],[],1208937958811432442999059,81,24572⟩),u 224 0x164aebd4dd1a5ae2a76971db59b4ce73650ed4c5876ff9bf6f2d77b2aa8827ac75a013ded1a5cbdea2dc8158f6edbad43a35b71a0f6ca39e5dd578b68fbcd5787b28bccb7ec44f9b7a1b7e17dcc5d01a159ae5b3bffc5c8d7bcc67b34c7f9f9df7cfe3fadbab034c1eb977dea9b4c869a837f5b9d⟩
private def x247 : Box := ⟨(71,⟨[71,7933,8191,9397,24571,94207,524287],[1],40564995210713801239446315244809,106,524288⟩),u 268 0x67967361cf1dda9bff8b7cfffd55f73a53ffaae2260b94496ddc26609a019a45cd843787e796402c923c88008cc696ea3b3bfcbfa01760010c020c09d9642003600086dc02ecb26bf6000649187a00b1b51cb8d0038550655dd9afef653e142496cd1227e08b195c9dc0014046910ee2c180a0575724aa1600a81b6ec0c10b0e45c8c0182d073e⟩
private def x248 : Box := ⟨(68,⟨[23,71,7933,9397,131071,524221,524287,786271],[1],2658456867972415697723498690272735401,122,786272⟩),u 286 0xa65d72c71df3a343cb3ee7bfa78b24db2e335f38c0700ba6f758cf287355f8314226c9ff25926fe75a64281884e400022a4b6278e756183c058003b70000f2cd2f29122ebe18f003001c80fb87631ebc1fb79267246bdd2147009d784dc923048970fc0ae81f450ee0f0cc3481104893e5764bfb584959481bbe6cc39670015401280302c3cad630e4e⟩
private def x249 : Box := ⟨(69,⟨[23,71,7933,9397,24571,131071,524221,524287],[1],83076882783353609771648816144422701,117,524288⟩),u 278 0x55225cbbaf1a1e6bfc2e5ff95b026af67fba9d0cc01c12ed5bb2c876782f378c3128a40932ce3f5fccfebedfe9aec44996ebc50cf24697a9c552240000a29011574eaec6b1c000adcefd63a29b3f4d89b0a0416d9fcb2876511dcef6f3b7286254edd9248e00ed50c92d3be2b71e214694e93c420512f333cb9aecf248d631278b900905b57334bdb2af544936c30022204086⟩
private def x250 : Box := ⟨(67,⟨[23,9397,131071,262111,524287,786271,1015423,1163263],[1],2787594244770080194803979803666475531912713,142,1163264⟩),u 155 0x479166943c8aa5dc6578a916d88d224a80704023f3c2b8af9cc030064f8f847804f9e37d4fe259350ff5e52cbb4e1070003706592d99a53be5a0ac98f3396dd90c79a293248580ce004e77341a0a0⟩
private def x251 : Box := ⟨(69,⟨[23,71,7933,9397,131071,262111,524287,786271],[1],1329230969612277743444089353929119491,121,786272⟩),u 186 0x9d68b4b65ae53229126b96f9fb343c1fcaf2a76b8273b92f6e80446ca7fe19d75a0cc6bc208212c0eae37f0e318d257ced0f3cb1ea9f00770933d3db7c4929e5a0d3735f8770f23c8d9c967afc49c165800704895d9daed76b122817230270f949⟩
private def x252 : Box := ⟨(70,⟨[23,71,7933,9397,24571,131071,262111,524287],[1],41538520630092266450326566178063791,116,524288⟩),u 171 0x289677418dd1da4b6d8b2b5650ecb56d2cd7f007049573ba18a637575e4dbb3ec75c264942c99e4f91a456cad7129d7d486008d050dd88d8ff2c014f0ff63e7c9258c00caec00e0e57e101008881d831b940ea8e⟩
private def x253 : Box := ⟨(71,⟨[23,71,7933,9397,24571,131071,262111],[1],79228591649406272614668237393,97,262112⟩),u 153 0xcf267900f04b76ce6d0e96d96d5d7d78e9913f226bb5d1e48d262b8806004e49da0007c65427cf9d7118f1f19318a813b5d439ebf30eb58323010c0e19e6d5aa3fbaf3f4d5cdb003824dfb649534e9⟩
private def x254 : Box := ⟨(71,⟨[23,71,7933,9397,24571,131071,196583],[],19807122723089623975350552643,95,196584⟩),u 80 0x145d8732956bd81d2abc677cebbe76867361a1f3967bc751b98e7f5239dd777deb37e1843b67c97baddfe6⟩
private def x255 : Box := ⟨(72,⟨[23,71,7933,8191,9397,24571,131071],[1],2475902935017175086077072433,92,131072⟩),u 258 0xb245d588687359b51cce63cb55d2cca92999f3effc72c2e167dfc7272dbf363d31b5518cb5e6dea87b7400f0485c2baaac1db294ce8eefcb63f2d5cea4ce0771ff98e9d16e75d2ed8a91f9cfe3affce7cfcd98aaab2f7eb5de99d8f7e39d6d97af475f8ffd4db57e3fffdf003824cd255754a59e337ff3bc2a6dba676cae9f7533cdf920c9⟩
private def x256 : Box := ⟨(73,⟨[23,71,6143,7933,8191,18793],[1],9444774038100311813871,74,18794⟩),u 253 0x2993068979667565fd6cf63f84ebfe57731996d95b91a48d2c5912352549faf1bfe5d16df33505c596e6bf8a0fd787cc11ee0469174891a72e701249e3864c12d716d5cfcbae2fe7b00161e122572a48006500b88e1802602ab5ab36fdf67b7de3635af1cdbf2b4afe8cd8dff8b07253ee5f75004000660b058e9⟩
private def x257 : Box := ⟨(73,⟨[23,71,7933,8191,9397,36857],[],9445020345589540616647,74,36858⟩),u 221 0x842561176eaf8996dd58ac519ffe7b5d6dd7b328843e73768795e68a4a6f75e556dbaf77fe9e6ffce9dbb34dfbaf0bdaaf7cde7a5df9472cfb5d5a3d7dffd6f58bb6fb7e62832cd55566f956a16abcab4acb36d61fdaf3f9d331d69e7baa579ceb6d8daab5fe63ffe6dff358cdeb7d557b6b1⟩
private def x258 : Box := ⟨(73,⟨[23,71,7933,8191,9397,24571],[1],18889784429943886031823,75,24572⟩),u 209 0xaa44ed122c93dbc9e7f299a051234fe18030c0002b935bf06b3d778ff8202512d38728023cbc21b7003ffe895cbbe1811c0cf74001eb3d76bac616e00a00c01e090e3b7dc2affaeabc679f900e090edaa29796af971a0d233996d8ebf8baf2ebcd9f3d2480601703850⟩
private def x259 : Box := ⟨(69,⟨[37,127,6143,16381,63463,131071,524287,1672063],[1],2658457279063446614213584052915732091,122,1672064⟩),u 268 0xae45c76692f32a584187d30cafb81717683914439854b0a60674ae45125b792493423c9aa7e973ae74bf3bf504330cb9c81d542e7ce48a5bf1b071cea74195f0e59c59c002e4274ed9cf013900d8ee6c01417bb619bad3399b71f1da76646913fd1cff0ffffcdb1224b6152b090b9ff3720b123ace5dcb027e6c2f884644ccf41962c45b9a74f70006⟩
private def x260 : Box := ⟨(69,⟨[37,127,13063,16381,63463,131071,524287,1572607],[1],5316914357024354868350519582607994659,123,1572608⟩),u 150 0x24c962ece7ed5e32fe8ec646badbc538676fc80b13e1a50f67ef34051255276c2a96471b0c5fb28803383d08e6c067029f1cae8d26f37e6828d21378817f7e089009eca050b33e98a9e00⟩
private def x261 : Box := ⟨(69,⟨[37,127,6143,13063,16381,63463,131071,1048573],[1],41538380213768276932762025430518889,116,1048574⟩),u 127 0x4f97ba608fb62f66d9ba93e4f5c195f2cc512869147d7cf3ed010ebdda13a1b63bf6204eac8fda1bf784be238e72449e95d7057268a40003fa633a09df05010e⟩
private def x262 : Box := ⟨(71,⟨[37,127,6143,13063,16381,63463,131071],[1],39614199692122796345854819293,96,131072⟩),u 299 0x29929d4975b67adfefb72ebeb7f96297fe48fe56ea4ba20b227c7f75e12a05722a904e49dc1a928d229978c6bb5c74f91f97701842f91e401721300493c49c93b800fd5b3e7e8bf1df2dec6cccdd7956418a4805c1201e0900704b3b5543eb65d2fd7af7bdb524bddfffa48fbefd954063e62eeae86b03309ad93fde69ebd1d5ac577503b388a007a6edb7fd4df089773d5b66f3e776fa92565ab99e⟩
private def x263 : Box := ⟨(70,⟨[7933,8191,13063,24571,75181,524287],[1],633828414034967571309724859103,100,524288⟩),u 296 0x35d545e5a7df9bff9ffff99d5785c42633da8514bc69ffe7ffc264932c8427bfdc6e409fc8b7202804e256f93c5fafcdce80777805c9d5f3f12230e44813dcaf4199fe813faad24600dede6dd54060a583d2f5f9f818577b7653976f3af3c8600dfb00eb6c4ebd6c9e57bbdda0cda787f1c755fe28ae972eaefc57a14e3d580b400700341c8880c034477160518af5419fe795a7ece⟩
private def x264 : Box := ⟨(68,⟨[37,127,8191,49141,63463,131071,524287,1672063],[1],10633829089835249678719197135646209987,124,1672064⟩),u 233 0x6593e68917572124170590b9c240c4039c0aa3e0015c9ca5e335bb43c63f98966318c68e44924848d52e0902c605d26403f14f5e4c4667b614900312512000001bf69274fb94001a802e8f26992d84000079af24f12f82f4051a73b8717a0706cc971801e276dbf28e45ae20801e37e0⟩
private def x265 : Box := ⟨(68,⟨[37,127,8191,13063,63463,131071,524287,1572511],[1],2658457171804341818642036487591632577,122,1572512⟩),u 170 0x23c8c5d5c4c113077361e036d3b1cca672798ff73c6b0f15c9c708f257b85fba7dcb68393fa33950024e73700e516004d76ff5d541f3337e74ed6acf7550f79ba95ffa3d363a63f6711f5887d17600500276e10⟩
private def x266 : Box := ⟨(69,⟨[37,127,13063,49141,63463,131071,1048447],[1],20282450846745011552590130008917,105,1048448⟩),u 169 0x234bafb9bfc89a4ff79572ed7299049d5c4072b86200ff8ee4b1264fe9669003000249a0d3e9fc6fbf9d3e7c93db83000ebd14b9850176bd5a7aa66165d78ab402cfeb3db8b7df38b9e906337194a384e8ed82663771⟩
private def x267 : Box := ⟨(70,⟨[37,127,8191,13063,49141,63463,131071],[1],158456798374823324047153318101,98,131072⟩),u 301 0x1264a7f7dc7b73c95cb4fcd7ffebfee33406993e29725762f3fcb10167e424b70038ad8d800001000089e248344bc7260e4492125d7017048078245f76965f97afcd3a372aa89a5fcf73195ddd4b36c8ed6eb4a1b9f2af652f8ea1bfb0725a679b4fc54e3f7fbf232f5f9a9d7b4bf3a9bec307257a7f96dcf94efde93166dda50fc7afcd3aeeddbf4c2b5da497d1baa5863d7151c84c2fc40e2c9d9ac8caa0201c1226⟩
private def x268 : Box := ⟨(72,⟨[7933,8191,13063,24571,37591],[1],604475072559876626515059,80,37592⟩),u 288 0x6935c468373d70572e4e200c4c1cb700df982f8b424b4ef8e700057d39e1724ac00500838aeb8ce5fae7e796dd8ba7027a2d0d1afc3efca348574362433f029a86ba9c97240dc2e98720057564900049d9ffbca9f0af05e76cf472f08200df3b589dbc600f16a6d0da4b6a5980382455ff712ed56f795bc4ce77c972e4eb0876bdf1655df7508ce618cfc8c338a4c4e10c9c3e⟩
private def x269 : Box := ⟨(72,⟨[37,127,7933,8191,13063,49141],[1],151119712991742160689321,78,49142⟩),u 168 0x15ca2401c125ddf3f32bade965e2b75f59e96db67b3a75deef3f6f92b3edd5ffadca5dbd6b7a4ade7cdb8fc37d4f9ece8d2cef8b926e7e73b34922c75be1a6b1abc8bb7f0fc1ce6ecb4078b249398cf8c1fc77246bbe662235d814024⟩
private def x270 : Box := ⟨(73,⟨[37,127,7933,8191,13063,24571],[1],75561394109197953446151,77,24572⟩),u 175 0x15c07824252e729e6769a2df39fbf04ab07207796e9e7eb6caae6be532b7649341c8eadbaf752836d8acd7bff1d3d7ec7bbed80aa7ebdd145abb76b7be15735c377fdb9df5867ad4ffbc7692a871fffc6bdfb7fdeccb43b880704a8a46c4dc859⟩
private def x271 : Box := ⟨(73,⟨[37,127,7933,8191,13063,36857],[],37781209592374601090239,76,36858⟩),u 147 0x7db7134ff6e4e61b3cdee93fabfd8e5a3b9ee960d3fe7f930ea8eb17abaf1d79d47dadeaff7d05d2b77577cefcd7365b5f99ff6ed6d16e8b5f62a45bebea94ba7e356b2bfdb3ef7b7e6⟩
private def x272 : Box := ⟨(71,⟨[23,71,127,8191,14207,49141,63463],[],19343137697822943957852877,85,63464⟩),u 290 0x675cea5c86fe9d5573e4707a3fbb73da6c7e56977fefdf9a9bcfd6dbffeba2116089bc1d957acc3d7ceaad24846dfd5cdef9649345fd42dd437fe58efb3a9983ad3876acbfa293f192ef7f7f56bcfa7dbb68baed25a0def9be92f41b8e6f30eb2a8e467cf54f71397269ef4df8f9ad75f3d1d197a9f8db7d4f476d477b85f7d55df7f747dfb275ee11984759997eea9b7574f0b59d37e4b1fe9f9⟩
private def x273 : Box := ⟨(72,⟨[23,71,127,7933,8191,14207,49141],[],2417930311470138733083007,82,49142⟩),u 280 0x2f072cffc216e274c6edbc9edfb503afcc5d2ad3bfdd76b5baabfc65984d385d858526a88f975e4c76cbe59add55f92be462dd9ea923a70e421345bff348fd45f1c292b5a18d820e5af294587109674a9f5e307474a1aaa66ed5f3cd6ed386cdd95491165537cd372c3b6d6abdd3e661db5e69b60070487557b2bfe13e5f1ffb5bd6cf5edbf33be563af59ba3dbabc1da6e9b26e⟩
private def x274 : Box := ⟨(73,⟨[23,71,127,7933,8191,14207,24571],[],1208989757699940554945617,81,24572⟩),u 248 0x13ab894bf30baee9773d675e54fbfab9cad35f8e758e555f9a2aaa47e4cd6a8a44f99ab661dfae7e5aac505b7baf491d597a5af7e1655ceab7ff09e96d377b1df349bb7651db1cb7e5b1d56aea6fef70070484236bbba9f7e5050f849ea8a82ff7791d4715ad9f5ee8f96fcf5f86bed479bfe55169b31abccfaaa9ad5a6f16e23adbafe⟩
private def x275 : Box := ⟨(68,⟨[37,16381,36067,49141,94207,524287,1015423],[1],41538401686149344553353136772721523,116,1015424⟩),u 163 0x8f28a92bf85c8000e312a45264b12eae40e19cf73fbcf9a493670606fcea3c4d77732c8849206765418e445c658fd99b1c65ae216fd94963f2a98699b9aef694f985beec58d10451062cb4ce539f75cf1⟩
private def x276 : Box := ⟨(70,⟨[37,7933,16381,36067,49141,94207],[1],618972209424938077658296359,90,94208⟩),u 201 0x4690e4a25749ccfc369fb9cfe7be2b4f33375fc5ee77f772b53d201c125b2348ae45ebceca02803a44acdcffee2512596cdeed39649280a02b82000282bed7951c83829e344872bd1991874e9c08b0276dfd0811ed14695732165840372037baf56d9d7d5e7efc0ca1⟩
private def x277 : Box := ⟨(70,⟨[71,7933,16381,37591,49141,94207],[1],1237945810341708004910503881,91,94208⟩),u 275 0x1449fadba9294e489171cfdfcf3c65af6d59fd78fdb7fc255dce73a67fcfce9f164cd25ba325b7e42c87f18c92e2ed737762d868c1289ea3822a9cd9ce5f845400c599c50c08d2a3a76bf5f79d6165783f3f2d7a5af2dfff95b6a1df39c7a339da6124d0369a566fed37e544223b0c18caa70089c05dae61245dbf681965807e655018284ce28031fb31d4a1e⟩
private def x278 : Box := ⟨(70,⟨[23,71,7933,16381,49141,75181],[1],604464103944838827584619,80,75182⟩),u 243 0x14c91a48f2e2007bf0d8080a7fdf9fffab452f6f816ab4eedf39f8de7ff1a7362fd1fcad8d6faf5e3f37bfaf19658b25bad1360b71871bc1c03f41b461c10bc2e0e00585d5d5d5c9d900ee10f2aea73154d243b843738a25e8938a800310db63ba9601a9823b82cbb3b4bf372e60037711ee713f66553821c6⟩
private def x279 : Box := ⟨(65,⟨[71,7933,16381,94207,524287,786271,2405791,4194271],[1],2787593839418123942239931460968723232805347,142,4194272⟩),u 232 0x32c8a24cd211fa06814993d686fb9e0ffd55e0b38b3920280a382cd724e61000770088bd02c215c9ff34164a941c9a0d0686fd82bce783901d70af3bee795e6fb9e578aeaf072d3fd003c3e09846805fc16ec80d00eda8e2727f33977e000a01550199cabd0617c7800dc925e903111a618⟩
private def x280 : Box := ⟨(66,⟨[71,16381,24571,94207,131071,524287,1015423,2405791],[1],348449413014725238941978070827223402537957,139,2405792⟩),u 200 0x18b268f5bd79bf9e53df72da1f5aed7ebc1f91a50d2a6b1fca1da14afb318fb50c6591a7924482e2b00a38012a5cd64ec4e2403c92e13015fdfcf3f7f3e5149afed927140060080dc2ea7a18b63f36ab4e9b111aa38186c007b6e94b25c9c951812c50⟩
private def x281 : Box := ⟨(67,⟨[71,16381,24571,75181,94207,131071,524287,1015423],[1],10889048682890599469736503853768462275487,134,1015424⟩),u 225 0x1448a24cb623c8bb2a4d533894c84c53e367710805f6e11fd3cfe579e5b6a10720ca0091264165072d381738802bad8b8002db92067ffa402d0b18f4152feb5dd16d62eae2b917120672a01cd9e376246db63f36d6df720ca56dde9f533beea3fe66995a7bad1efae8c01c1239c500e⟩
private def x282 : Box := ⟨(68,⟨[71,7933,16381,24571,75181,94207,131071,524287],[1],85070776613658667957510993026497539677,127,524288⟩),u 302 0x44c9d2ef74f27be97c957bfdaa1bcde8b0a5eca291ff3db2feb5d5c97137af89014f7e2bd033686d8ae00f049af5baefb9e0efdac6575ba9e5f79b16465b52fdfaf15fb7338ad01a8038efc1372390394e57cd6adf39be475ebd682c01c1265969d1a5ed98972e4001f9de7d9e258da5ad3db1b89e125ed7fbf7dda0d0a682bf9bbb7003b3806e0176d6d3553ef317af7d8fe36f6db64b92b41c1dc0b0a9e⟩
private def x283 : Box := ⟨(71,⟨[23,71,16381,24571,37591,63463],[1],1208949839985733215078669,81,63464⟩),u 295 0x10d24792a93fdb23e76ac1c9a0aa2dcdacfcfefb98ca69ef740af3b0ec657f99efff4d6e77cc3f2b8ebeffbfdbaa7cdb6845545fd3c62334eae8d22992b78d579cd6d66deb40164c557570b9000f0400111385ca644fb279ae20e03960f20a5c0e19c0e3f0cedcb9082810f25efe2124a737bb7df99eaee3b9090b15af9bc7685acc92ae2e6ce001681f7cde4c234035fdb6713b810⟩
private def x284 : Box := ⟨(71,⟨[23,71,7933,16381,37591,49141],[1],302236072031370111700209,79,49142⟩),u 188 0x28900f04803824532568f43747fdabbd8d88139cfe5465ceaf9beb76ff1fce9f95271fc849109361c88fbe18e7ba9bf2c45cbf5f35e283647591de7ce33c967deaa89ad27eb978a7a37e3a9b76ba00fe761fc7af962dac8d26dd36db58932d342664009268⟩
private def x285 : Box := ⟨(68,⟨[37,16381,49141,63463,94207,131071,144271],[1],2596150884397905009626704451299527,112,144272⟩),u 136 0x2349d7991a4b62cafb1f2ff9ed0ce952e26de1a67f9659537fff8e2400338032489c000f1b0e974532a3009b19a3faf3bd1dbb58a31b4df56ee76de9dfae48c08bc9cd4e⟩
private def x286 : Box := ⟨(68,⟨[37,71,16381,49141,63463,94207,131071,195071],[],83076978258733551666505514726639339,117,195072⟩),u 106 0x144e5cd8f6f44141cb9ff0874b6ac959477ebfe1f72d8b4f6cd8e89bbbd038fb3f63f7e72af616db8779ff52f7d73aabbad79a7e7cd5e674cf9⟩
private def x287 : Box := ⟨(70,⟨[37,71,127,16381,49141,63463,94207],[1],1237959235527870377810891199,91,94208⟩),u 273 0xaa5c57201e0923c92255e5f93624a4c8bfac7af3a724f1e009fe018beb9434dff2bfafe32ddce26773ffe72ab66167defcbddac3fdfc29000e097ef9c9f7dd4e1dac347253bb5d1f85ac2ebc50caf4cd8fbafdbdb405a2912dfd3df3d75dcfe1c1d57b42c3b5dd44473515db17f5d5536dfa5bef6b4ad65a9f7fdf2ae49a5b802fddb81a7692d7f6feff1724f0122002492c⟩
private def x288 : Box := ⟨(72,⟨[23,37,7933,16381,24571,36067],[1],75560470671555288940881,77,36068⟩),u 296 0x2d9a9be8ad803824b67fce9a265f2c396bd72ebf5e7de3fe3f95cf9ce1cb3fd5f9de0c69e7dd93c1dea52cd37fb607337455db5ebe710837f33992577efd5942877c3d35f9247ebf2acdb569e7b1f16e777509c071258cb2d3a4cb39e6a1aa4da370502e5d135ca6c371c7afd40fcedf70b1caa8f7343a3da75f1394c2bbf2db226d8ef8cb11bc309231dd1fef222c06bfd364c4d0482362480800⟩
private def x289 : Box := ⟨(72,⟨[23,71,7933,16381,24571,37591],[1],151121111208212999625279,78,37592⟩),u 215 0x5126aa7dacdf8ecc05c1201e0969d1a4512cec8eff369201c12deeb31abfdfff63ee87aad96cba7f467dd59beb696d5b42bb0084a5fb045c9dab3fe7ffe2eead26fe60c2e627051c8bbadd4fef25dd368729e0394195419ad5cdb6b261d4beefefee2e14035fd624e7008022e49600800⟩
private def x290 : Box := ⟨(72,⟨[23,37,71,7933,16381,24571,48767],[],2417952519847518147525217,82,48768⟩),u 184 0xcf9dbed5f9fc655859675a5f1a1fbb994f2b299116b9da4e71a1f07fe7d9f9dabcdfb343caf1fd1519d332fd6d9baec716b98fbb59c2eed743d67b6ffc7e777af55bafa1ebcf6de33e6b1f9ba6675f559d5bfab0ed46536d8ab5ec34ebe⟩
private def x291 : Box := ⟨(72,⟨[37,71,127,7933,16381,24571,35327],[],9671734628922236033542073,84,35328⟩),u 183 0x2bff37d84bfb9d69eeaf6dfd1eb8ab393e7118b30b8b1c7db31bbb43cb73b872e62d19acc76c66134d8331fd5550ec3b9c77c6af2b9d4f457cf97e4ad5e578baa7e4cd6aac6c7b662fff35e358b56fd6dfff61ffe98397f5bff5acbedf35ffb0fd⟩
private def x292 : Box := ⟨(73,⟨[23,37,71,127,7933,16381,24571],[1],18890641418621289277731,75,24572⟩),u 252 0x5f212fb6af558bcdf5e39dfa56551fafdbe7adbe3f08270480f82405c1256aff7ffbfe3e775fadbf532ccc03c122a9766b3f6fe954803825e5264dad7eaa1546dbf9ba17cc3fbf6d4b22258d77fc5f8f5c02682492b7506c549005b2da7dc95727723a161246080c0166912cec00496155e51a5a7e57a33952400a840b5c9340499c88d007ae10⟩
private def x293 : Box := ⟨(70,⟨[71,8191,35327,37591,49141,63463],[],618989986389874541905286387,90,63464⟩),u 298 0x155442a74fcdd8bca174c739d5c4d5dda3f83f9e5567e5adbb2bca1aa63953f19efcdfac5576cb3d6f7735e2aab775b630f755e6e5b5846cdbf1ba6fe9bb2f9336fa955d2b563e3f336db69cb7776ffcc2e629e6553a853669f8feeeb7b6df71876dd0fe3d116e36f37ebbb43c9d6af763aaf173931a5563ef74fe07f1f8ef776f93c6dbabb3be1a6dacada7ff6c38ff5be357bfadf9e⟩
private def x294 : Box := ⟨(74,⟨[37,71,127,6143,7933,8191,8831],[],302246790158260937582647,79,8832⟩),u 231 0x1ae03c122f768eed77cafd59273a2bcb5c5bb51f93dcaa7fb3249a9a19eb33755f44d5574251f16ab78d7fcb2aae8dd9f97abc353cddbdd1130f5cc4aa20a93df9be70d570e35484e729f73bcfdd7fbfaa2dd37cd5d761f95786fb8f32abb9666db59915daf5957da16ba9d62b5d2ccbff2fc807049966⟩
private def x295 : Box := ⟨(74,⟨[37,127,6143,7933,8191,13063],[1],18891117333962924912283,75,13064⟩),u 157 0x11a4b0722e84cf46b549cbb3755db783be3668ff7b6b2bb65efe2fadfb61ab9bfe2cd6d6f6cf589c18fca7e5d37f574395772fc26ebcee659a74dbe4fd638f44abf8edfd79b4e05c12f312473392400782401c125a7471⟩
private def x296 : Box := ⟨(74,⟨[71,127,6143,7933,8191,10211],[],9445356726476455586911,74,10212⟩),u 150 0x55b8bfb9b354dd5111b29b1e3e8ce5fcd4a05b5b7539b1e14d83cbfe6d6f355083f977fa3d8fe9b50b5d2fb2cec39171ddda1f5d055674df31b39e78bb6171fd543f9aa6d6fbff165b7ecb66⟩
private def x297 : Box := ⟨(74,⟨[23,37,71,127,6143,7933,16381],[1],4722852559301232348423,73,16382⟩),u 130 0x15c80382454d54dbdfb0eb35abbe6f1deb43df5cf2a2ddbdde7f9fbb3e5a3ad3416353696e954c599dd7935cd55a3ad52accfd7faee7c72bfb01f2fce76b6ead8ce1cc4926⟩
private def x298 : Box := ⟨(75,⟨[23,37,71,127,6143,7933,8191],[1],2361570436068395956653,72,8192⟩),u 287 0x5f208e0914c81f8240dc125eba8958dfbe133757f47adb9f5bf67cceaa9e8d5f635740f9b20bc12a6dbe2e67e9572e5c259092e4240511014004e0901f0484aead18af7eb7dc11e5ff8c74bf51f9fd13557ed0ff3377eb56bfe0ffcf71a8fe6bb7717fdd7fe57bbee7f8fecd14b9e9e66d6205c12aa1df36875987551d4b5ba74078249322adbe1d403824c8b9eab3c4bbaa66ec212ee1288cf2bee747893b9ae05a82c0⟩
private def x299 : Box := ⟨(73,⟨[71,3967,6143,8191,8831,18793],[],604473285756160940893471,80,18794⟩),u 284 0x678392aab492592febc3f6efcd4558fbf95eafbf754cff31cc26bad9d5373aa79b336f76651c2f77eb8f9d3335b0ff35c9eaccfcaaf0fbf97e3a2ff8b88f333b66e6c77a0a99a57ef9d73ff653f7e5ba2aabcefb93b1f7ea755462eb1a26a59e995b299df39b031bf6bf2699a2dfd6aa93ab80c731129148f9bfe6fda45f337e6dc427a29fec6e8bf59bf7468fbe⟩
private def x300 : Box := ⟨(72,⟨[37,71,127,3967,16381,24571,35323],[],4835929279334810434473823,83,35324⟩),u 236 0x33b5b51171d7f2a8ffc0ff5bdd9fe2edb5ff153f43f957f55e7dbf2c76b77ed61fc5b7635dc8e5bf7c6efd0e3f36aaab76b756292266e59fbb6dd4b3b1a2a6a1dbf4cc6e1e2dc75ad86abcaf53255aabdfff5faeebccf2f73fcf473edd7b7cfee0b151d7deeabf777eea3cfeaeab286496b35ee7b6fe826⟩
private def x301 : Box := ⟨(74,⟨[71,3967,6143,8191,8831,9397],[],302252725283384470897459,79,9398⟩),u 223 0x6dbb04a32a356eb2d96f9fb6fc74f9b6fe807048b97f742847072a75eb9ef9f927576d79e911e17f1dea742edbac09257dbe66de5b774f8eed26fe7e44763f709d1177e9319b6b6fb9b0bca8d0cfca8d7c546acd9bb4bf2a6bd9df3e76da85687eccda2d8be6af629876a4a2db636fc9⟩
private def x302 : Box := ⟨(71,⟨[3967,8191,13063,18793,24571,131071],[1],19807149970163547712743991953,95,131072⟩),u 269 0x35e82f4a1cbd8440e655d5cdb8e6be72ff4c7ddac3e7f7cfb8d0deef6064bdfe75e5d35d361202b9388b98803ffa0be2f09211897dd72006238672fc4ea0f4cb9c9d4af00065300b14b05df388bba9d2004636530a8b959f65f99bf25cbabb2c8b9232ae49000bb2480001001472a3917000ec03d503085d8a81d40ac3a9fde5f73afe9⟩
private def x303 : Box := ⟨(71,⟨[3967,8191,13063,24571,150343],[1],1208933675619076411536993,81,150344⟩),u 244 0x35c43eff3a716700b98029254923188e2b8e124841c81d4401ea03ff3d6a055c9c45c2d27bf2a7cbf53c972ec92db28677d95459acf8020e45c90839006e200f0d8b976729e0bf6e001d845403c568e819f2b6b72c266f875776f0ca608422f092d3999f6ef120067000420018da68132aa8e82cf9f366e5fe6b1⟩
private def x304 : Box := ⟨(72,⟨[3967,8191,13063,18793,36857],[],75559882340476414132327,77,36858⟩),u 184 0x1befb899102c9b740825afd8ef9fb32fee5f9faaf3e8eea7fdbdcabe5b7e5eef9ff36ff95739a8beadb736ebcab6ad7f4fb343cf7f452ba03df076932cdafd475ef1bf5f2ceaa56d5443953f9fb59bea556b450e949feea8fb66⟩
private def x305 : Box := ⟨(73,⟨[3967,6143,8191,13063,18793],[1],37780966211374768322019,76,18794⟩),u 163 0x35cbf5e88a65119787e5b1a38abbff329966e86908ec2279b8cf2ae5d5e271783918b970e39c164cb2bbb830bd685578b4c63225391c6bf3012000e836529f69f376ec5c9c80028533a8c40b82403c122af55e9076007048be⟩
private def x306 : Box := ⟨(67,⟨[23,71,3967,16381,18793,50320351,67108351],[1],5192296884075695654234756414301873,113,67108352⟩),u 264 0x8c914c95c9724005714003ca65e03489b800108c2e803f8d680ad037514aeb24f6ef12648d26519d5d90b21c98c1f00bf8301c36489359b3e51e5d7f037dc02700008560406fe6e00eb1b5c73b2aa46b79ede666fafcad3e2f9aa4d61d3b065d52585be1e3477ffb84d95e753586bcf3665a7dd5cdf90d2af3bb41eb14ddcf9f131b89⟩
private def x307 : Box := ⟨(68,⟨[23,71,3967,18793,131071,1572511,33548287],[1],649037113732690181051068602016251,110,33548288⟩),u 117 0x1992101bee4b325c9a79e74eaed02108348a259ce0095005604f83af3c1c8a8f3fd4db05e5f719f3219d6e863a3ff2bba6b08b9f92492470e⟩
private def x308 : Box := ⟨(69,⟨[23,71,3967,16381,18793,131071,1572511],[1],316912662636253167137790217713,99,1572512⟩),u 236 0x2d900f049ff6e3a7ecdf9d3a5036132484d62cab4cc59e7eb36f8e25fa8382b92944816c04e0000fe938b411a420ea01650f20a65c109209d8e000918367806caa766e501e783f0a9c6fd3554100e0917e33008580eaeaa7002c52407d3aaa84b3afe5ac2a53e12adfd344faeb85af9f7dd9388fc7ab8e0⟩
private def x309 : Box := ⟨(70,⟨[23,71,3967,16381,18793,49141,131071],[1],9903527005285251986356947003,94,131072⟩),u 197 0x8f200e0925c91e4390a6453484e232bf2f8952495702000200276fe25d49cb782f268360df7f2d471933972c4a788637339ae636fc0439ee224ef6ff23b19e4d5ff3f75e32c81641600edf2d08ffe134e4f9d66808812631381c00a603d45dbe3e78bb606e⟩
private def x310 : Box := ⟨(67,⟨[71,3967,16381,24571,94207,131071,150343,1048573],[1],170141336194488510537933427143573512151,128,1048574⟩),u 257 0x1a659c909f3b42bc1fc94491a4b6ce0324821f4034e2015cfa0020172758000b80075da4b49ced03c3d349e3c4b972c9270f45b1a699be0cf22edafc964e5c40110017309238039415f6ec038b4c31251239db9de27040e02498a249122beebcfadda6378f472e0e325fda6844a1d91a4280183b0799240398ae4e0001d700⟩
private def x311 : Box := ⟨(67,⟨[71,3967,16381,94207,131071,150343,524287,786271],[1],2722260513027961102910607616989141978969,132,786272⟩),u 189 0x289264bda0d8fe5265d859ae6692f59ba90a01a245c1ac9c6e24a05000b24227001007cf13ad55e49029936905b9e6ee7b5e12060a8002efa7c23495b05ff1b0b61531e71c0eb6c379946969c61739e820880e75b3886e008380⟩
private def x312 : Box := ⟨(67,⟨[3967,16381,24571,94207,131071,150343,524287,1163263],[1],1393797957158675283755932462295932819581957,141,1163264⟩),u 140 0x11a4b674f477eb6faf4c7caede2a0def99daed7ed3e9f4efc58c5e8124eeedc033950096fcf5c72153020871763f8db3cd84928939d28f2a35455378cdbfa2cfc7f89b9020712200⟩
private def x313 : Box := ⟨(68,⟨[71,3967,16381,24571,94207,131071,150343,524287],[1],85070749227187613761179720169051392669,127,524288⟩),u 206 0x15cb77bbf34ffebd00b824a253e45e1fb47b7e00f0491a48d2fbd4a4376f7e47614693f6c8d77a492c0091000070491e4d12dfb9bddf859e5d7e2bd81b17b716dbdf15e8976591a746934c6bc24a9b80911a4019d01674708c3880a0f1df72f8a162771f0da8c599245c8103700111806⟩
private def x314 : Box := ⟨(70,⟨[71,3967,16381,18793,24571,94207,131071],[1],20282620747705502205396758004237,105,131072⟩),u 174 0xae512ce6337ff77be7e778038245e8b6d26a6fce57cfe566b6fb67d595e7dbb9c59dbe78da061679518c8212be9c5b92498dc9fc25f0e776ac6586ffe884498283dfb33433493769276edbe6da9f2ada02aaa139f7f7911a24⟩
private def x315 : Box := ⟨(71,⟨[23,71,3967,16381,18793,49141],[1],75558491239749845399493,77,49142⟩),u 274 0x12658926b93976c9029866bdf49ca9c7061780038259fcfd6abb9ff1f8fda053223be214088b8b70e6711dc6800c57577c40cafa7f20d20690a203ae99b40f3c93ae1807d092edc003c4eff58b399a4c922b6eddee79655cdf770002411a4d724e5c84106015c6ba4c88780c0241805eb18e3ae15358318f7411da79430727a013e95b7456efa8fd325f8260⟩
private def x316 : Box := ⟨(71,⟨[71,3967,16381,18793,24571,94207],[1],154745296424880425154280947,88,94208⟩),u 212 0x69f7a226aeed0f37f3c53edb4163ed3aba34a9d2fab7ec937e75a58ae72bee994caa1ce66d38eba2494c600573e9e8971cce8e8efe9a0c2699c18fff311a4d2fd8b65b530856828057200ae0035c80029fc26ad4a66d0a10eb68c4ef0cccb76e3000e0917f2b08a204⟩
private def x317 : Box := ⟨(71,⟨[23,71,16381,18793,24571,126943],[1],1208950937631627623677707,81,126944⟩),u 173 0x2757fe5b2af62e5c1f8d9d8b08c26845bc265bdf7b77c61a5bfb1b7f96cdcdfb75e74fbf5c9af75f54c8ed7ff5fbaa14eabdbb4f3d1cf5131f75278af9995acdbfae75b45e0e5c56809ccb616fcd5e63119097a3f222540⟩
private def x318 : Box := ⟨(73,⟨[23,71,3967,6143,16381,18793],[1],9445387999547898909039,74,18794⟩),u 242 0x12242dff98a97c555f0acff9bf59ff2ae766dfcb6262bf18d8dbffa3e67fdc93263a00b82403c126b6aa211b5d02eb7e9bc83f9f7487ffd5deee7ba0343cdd4e408e3efb6f37dfdc7f2bcf7fd968f3ea2d92e4e5a62ac67f356a78db407a6eed0f84eb6d2ab4c66fb3d8fc24038250726e871fb393b813453e1d5b7c7b72f8be⟩
private def x319 : Box := ⟨(70,⟨[23,71,8191,18793,49141,95203],[],302236541966868650053769,79,95204⟩),u 245 0x1bf5c9d55afd9a7b3cebb43fc2357f7167b37c96ff1feceb5ed5a4ceaf08ccbf2d3954fd6d28edbfb7f5e54b79a8f5a1eba8969d7de1d65ddb3b8ccdb0f5db7e5d6f9be838e9facd7a2c396e4129e4d8d3df02ecf66a03353a39a6caedb77ab365b6dd79438ea3d34da10bfe9b43cb6df2acfc45b637768795e5bff59d53e⟩
private def x320 : Box := ⟨(74,⟨[23,71,3967,6143,8191,18793],[1],4722982302930031131429,73,18794⟩),u 211 0x4fe21094479f8b4bbf83f6a1edcbeedff9d59ad298589d43175dcf9f554d1bb117c53fe6f6df957a79bfe6f7d798eff3fe6bcfbd1f6b77a984cfccfcdcdbfd7dcab6dbe0de8dd2f37c403824df2b6dadebd56fbf1dbe46d9f6df9c596bb5aa6ebcdcebc97116c92d9d440⟩
private def x321 : Box := ⟨(75,⟨[23,71,3967,6143,8191,9397],[1],2361616809484036744641,72,9398⟩),u 264 0x1ae0b22fed905931adf0cb172edf3eb6f9cbf51c94e6c434e4bbe7ec19e0001a03405a0a6736dfb407638660d6d6ffae0f4b4472d7d6a6d87c817049897c536f1fd578be7f34bfad553bf33f37bff3e7775552def658c753ffe363ed89e74f86b80f049ef758bb1e3a3d5fa37e5ee6d9fc8393e6ddadbf1aad74b0fb4fb58d792ee99e135fd2fe92001c12e50⟩
private def x322 : Box := ⟨(75,⟨[37,71,127,3967,6143,8191,8831],[],151142445046996235899453,78,8832⟩),u 204 0x100f04baf9c03824ebcd6ebedbaff6b4526cd86bd6adcf5ab778bed07eebcacc77b75f76b2bde76318d5baa6daa1fc676ed6b1d57753902abce6bb95e3a7bfc6bff710ec71dac2ad4fc031c7f1b6d58c556a7203ed7401fc6d8eac635aaebad75728e5d79e7bca92aa49⟩
private def x323 : Box := ⟨(76,⟨[23,37,71,127,6143,7933],[1],288312835559564883,59,7934⟩),u 259 0x8f200e092895a89546cd0e35b6da1eb7acdb3ebdaeee634a399b670ecb7fdbb512af2dfccb1b56b7962db6ec6fe871ffb7bbc5b753c13889d9642b8d3657db3f0f1821fc2ce34018d6d3973600065d5680f85237388ba0033cf3f461140ad3ebffa1db755cbde4ab5b090b93d35eaf18b6f8b97ba5b09a053c7959206e01a589⟩
private def x324 : Box := ⟨(76,⟨[23,37,71,127,3967,6143,8191],[1],1180934062761039551247,71,8192⟩),u 192 0xa2403c1200e093fece3b5bbf9f7ef2a6f33f6febf6eabf779c479fe56ac6d9de549c479f225f11505bf99655af8e9fe3e5775633cd3408fe70a555bf66a3ac63bf6cbf516ed28fb196fdb7e5b7edbfce6c1e6ed0f2bc7e55be2f9ff1ecd90920961⟩
private def x325 : Box := ⟨(74,⟨[71,127,7103,7933,8191,8831],[],9445419970408539887851,74,8832⟩),u 286 0x2e25babb8ea92d266dff183e7bafcbfe6c7de7a9abe573f144ad476f8caa19d5a3bd1debaec7e7b1e75b4c5b6fd2f1eb3a7bec05929cd9bf336f7e97ffdade54c636e695bfd66a8bb8fd1e877f4dd0593f7edf19bc7e896a881da3f9ff56da9bff08847b1527ffc517fdebefce996c74fd1dba6cb5b6cabd7587331db64c7388ddbf4df02d7e3fa29bed56be659d17e157aad3cf1a76875be⟩
private def x326 : Box := ⟨(74,⟨[127,7103,7933,8191,13063],[1],590360403285385939839,70,13064⟩),u 203 0x12be9da65f47da56a332cbdb8f6cadaabc41edf7a6ff9fe7bff5eb9e578ffd9bef4a5f8d16a5f3d6117576590a9ed880fe6749bbbb49fae795e6ed60cfa33feb8e737620314b612ad848b3b6caa9c71ea204f124a86ebefbfbcaaf62463611553669b24⟩
private def x327 : Box := ⟨(71,⟨[71,7933,8191,18793,35323,131071],[1],309490565783973014103625587,89,131072⟩),u 195 0xafa75135ffbf0cd533f30f4520f7e5d0ed467db6d57c8e96cb7aea30417a69bf743ee7172ed756bf59b67bf74d3c2ba3d1383194df97af770699cefb30bb6750dba930cedbaac62ca89b647a7dc31ad6984b307e9396dfb6cad7f1990107e8f8fd66⟩
private def x328 : Box := ⟨(74,⟨[71,7933,8191,8831,9397],[1],295179517566368372661,69,9398⟩),u 283 0x95daf755c0b80141e57fef3e6e502482cbc970000ee069d6c512692a7ec3ba726dc04b0365730abca3440e182bac7c3d6c98ab8af9c4175003c45492bd63ba9ed3ddb8a784d255bde188bb83a79551783f1cfc9bcb4309ac52545ffcdafff8e14f7965d35dd6a8e8b6e8bfaf2e4b78f97edfb2dfb7c01c1253fd0ccc434b26dade4b9709a024401c76db8319⟩
private def x329 : Box := ⟨(77,⟨[23,37,71,127,7933],[1,1],140800668513543,48,7934⟩),u 234 0x9d1a45c03824d77dd96e9b2999bf3d5b9e1359764967f3cdd67c2cfb6589fd4719773a88aba0280a592f42e977f69241732f1da807e397e1c4d12d172b2c64aa7c2365f2c2e20f7e5d109f8436af59476711f602d6f5cb0f3c951283dadcde7f038ef9955245569618b3cc4aa4c713e476c66c07cd1b8⟩
private def x330 : Box := ⟨(77,⟨[23,37,71,127,3967,6143],[1],144174589520332017,58,6144⟩),u 189 0xa64206e0941c81782409c121e8a407c12dc5befbb568a43acadff6c08eab852696793eb0ee94747dffcff99fb59ad40b825b97a1ebc884799baddaf88ef91374b472fdd754496dbfe7efda6544bfcdfd566876e96f30ec76ac5fd743aab5c666e75e69d7ba6d66d634cf00f04803824df95a7cc8c0⟩
private def x331 : Box := ⟨(78,⟨[31,37,71,127,1471],[1,1],35189556475077,46,1472⟩),u 222 0x19724897fd33ef96dbaf804e7033c9ef5305fe6f35ecdd5afc9e612f96fa1db0953ad85fefbd96617f315589000869049b9c0007c1202e0900f04803824d76f93bb5476dd6c9f3fffffff7c2d9e255d5beff8926888f205917ba37f986ab76fbe6ee21b419968a3eb79332be59c4b6b189c5e4f1277249ec7b721⟩
private def x332 : Box := ⟨(78,⟨[23,31,37,71,1523],[1],2199398294883,42,1524⟩),u 200 0xc2403c12689334b71ef9d7e60b7f1d79b9de67a75e7d7f318e7b07ffca14edf09d9d4e6c5ad7ad0dda1e37b9ef2ff18f7f9a14a16e32bbfae17b0d4e8a8bcff579558cd6e00e0932c87a3d94cc6d67e79be1add56faa7dcecc3b4d67c7b775bf685f84b8ffe5d6d28b382100⟩
private def x333 : Box := ⟨(78,⟨[31,37,71,127,2207],[1],17598765270903,45,2208⟩),u 166 0x15481782409c1203e090a98aead77fbf17d5ee73761a4ffc79e3aaf3cadf977705a347dbffdfbc6f3ffff6816b7dd57b6d06a8496602e093fdd5abeadeb2aac2c73ffc97e66d601e0900704aeafdd2df7acfa1c3745fe5a99f969200a40⟩
private def x334 : Box := ⟨(78,⟨[23,37,71,127,3967],[1,1],70409208621357,47,3968⟩),u 162 0x6b81f04b3891e405c1201e0933c8a65dbeea5fb6e9ba41bf66337ed3edb669994e5d4f9cbf12c01100550070ddd0cf3dc6e2f9f72a42a0a78f09a49242f8046905900021b36dfd1e8d1003825a72eaade2300ad3e58bfac9e⟩
private def x335 : Box := ⟨(78,⟨[23,31,37,127,3407],[1],8800786520439,44,3408⟩),u 160 0x29901704807824b4a217f1351c8bd34e5ff2bf976ca7f9e6e5a1da4f339c4fca69eb3af6dd0bb8df39d7f3e6bbaff0e3eaf2d8ed4d5f4babb5111d7f9fb3cb1dbaf6beb33dbf3dbdaeecf35e77dc0184f003825e590⟩
private def x336 : Box := ⟨(78,⟨[37,71,127,2851],[1,1],2200070733327,42,2852⟩),u 150 0x15c138245d6c07c12135b4a2755a03144dec5ab7709798cf53fd97f5f9f6e9f98bbe6b6c92c240b82403c12201c12f1089f4e2108f2a184482a9062bb6b3f39f84403c4a960f9486e48f77ca0cce3b6cbee⟩
private def x337 : Box := ⟨(73,⟨[37,71,191,367,7933,8191,24571],[],75559632984738782542979,77,24572⟩),u 257 0x2b88a25072a496d85f1f167a8e725fb370a9552e719f87e8b7fc5eb4b0cf41a555b8e92d27692e74f751b966adfc64c5ebcf5cb6125f0a5f55f8c591a72ee4d8c4dba9c7638e8c6c20e4dafc7fde5a4b7cbbc1c9ff3fe1deecaa2a57d845a462b315aa8d297cdeea563a1b57fcdfde7bbddebfb7e55ebfafd5bff25a9fa74b216525a0a798ce876db656⟩
private def x338 : Box := ⟨(77,⟨[37,71,191,367,3967],[1],563217425166183,50,3968⟩),u 273 0xb66b49c1a4e99bbd9896b29e6ebff3383930b1b1d8f45ad5149a79bcb7be2ab5f93ccbdd69bee7cabbaa34b75aece6b8d516c5dc5ba63ac5efe9b9b7eb1fed8b00704bea9b2f5a3ee8f2558d4c409414183b3e7c8feef8b1f26c7bcb1df34715d6dff3c3b750de6a9b1fddd6df159d37abf7dd025763aadd1f1e3e2f4c5447a1bdcda1137cc90926d827044fa01⟩
private def x339 : Box := ⟨(77,⟨[31,37,71,191,383,1471],[],2252162401418467,52,1472⟩),u 256 0x349fae6c5fd6a6f727bea55ce3b7c9ba923b7c92b3a51fc86d74ea12ee26ff83af162d471f2ffb683f6ad0f1b6cb58db3e84db117f33b41a1e614994526878ebc9e55f6796fe97bfe67bbf6687b35e44216e630fbfd29231f38eafe91d5e9af1fddee90cdbe9d55ddadf35a7c7db74f4feee167edb2ef75bdf7e9d2d2f2df4d79aa7674fd53c6⟩
private def x340 : Box := ⟨(77,⟨[31,71,191,443,1471],[],70404907475011,47,1472⟩),u 195 0xed79f4f74418ff862f4ab3154f9c5aacf23aa7e976b4ff8ef4d0a71baf2befc5966be6cde7b1b2ba667ff141b222a54f1d362be5650dadd3aef6ebd82dfb2af53e3195fd7546aef65659c2934418c54fdee7f5f31fdfadd7ecdf6fb0c7dbfeaf33f63be⟩
private def x341 : Box := ⟨(78,⟨[23,31,37,71,191,383],[],35213960049371,46,384⟩),u 185 0xae01c125649154b3b3b0cddf8e5da3eb3a6b716d58fc971e803fe66b97fffacfff9526a491ea6c32d9b7f7eab147cbfa2a5f991e4c7ff6875d02490922ad0fbb4bcfbdd02beffc33d174397dff919f3dc2ecaa21be3a1fb5e5ceb30fb973bd4cddc6e⟩
private def x342 : Box := ⟨(73,⟨[283,367,8191,28351,253951,524287],[1],2475889182441393854338594527,92,524288⟩),u 254 0x34fa7add4cda2d8ebf3eb2d8b9c0de32d8f344484ca6bfdedf1a70ffb0723c0f2d880b22e2fa784f83800c497eedfafcf092012441c17cf428800703bb007bf18eb7bce72e3f8e6ead9f41df05664b8eadeb0b3d7f0f4c7c78c0557c767f0eb45a784aeae5d618457f3e6ecd638fe43d94f013ffd77bcccc4a842e5e9b492a5843870⟩
private def x343 : Box := ⟨(74,⟨[283,367,8191,28351,253951],[1],4722392854374405343521,73,253952⟩),u 159 0xa24aeae3e01b4f28215149b5e0137773e0421381ec6ba34bdfd509e8e43438ee013ffb0b9449a4c66fef9cea0140077ff9d7346eda4ee4c417b0b86cb6ba00006e07652608d6735265000e092ff51dcc⟩
private def x344 : Box := ⟨(74,⟨[31,283,367,8191,28351,131071],[1],75558006734712358550271,77,131072⟩),u 104 0x33c95f700077597f3a761cdda49768393dae52600666f995b0e78fffd85c5b1448efa6687c7962f9cde688779c13afc31b3d97fc263c4⟩
private def x345 : Box := ⟨(76,⟨[31,283,367,443,8191],[1],9007602728927493,54,8192⟩),u 240 0xa2557201e095df3cf2af969e56bf5b9b4c2b88dfdbab06763ef92ed6bf3de49d5c2e32494e2522805bd38207ddc02a49404038250f2ba150dc1a7ff52c8a245f8d800febbecf29f2bf04cc2404b10f1a76bff170fd56041bf2af437001c1bd6dd501daf785675fdc4fd72a381e7ac61b17db3af3174f9f13cd0e674b8490⟩
private def x346 : Box := ⟨(75,⟨[283,367,887,7927],[1],563040137891919,50,7928⟩),u 106 0xbaa5d5ebd4b33970b88ad1463815e888bfea6078ff3b91d409dad5ade7095cb9bb040bd50a0606ca71c795817aa7872b537c2d9⟩
private def x347 : Box := ⟨(77,⟨[31,37,283,733],[1,1],550337948829,40,734⟩),u 227 0x19e544165f4df369ef3f4e9fb52ed142e9effda7874ef5c7ee62d9f69def747bfb46d245aeb1ee7567d96c7e528ba6e945bd8ffceeb4ae6f84dd16f74967b6fca5c2937ccaf4fb68ef699fb67f728fbd12c90f37bf3e7b002bbed747bcb1bfccf1393d7bfaaa7cd6af37b33bfb5ff7d953776e4d1⟩
private def x348 : Box := ⟨(77,⟨[31,283,367,887],[1],2201872622007,42,888⟩),u 225 0x1a7d3ab94489d4e220d3e049c16405c280002543b702f07678d761bbe1c01db9c12e97016fd4b0867ce969b9f93bff96dbead9a5a3e900e095d1d44be022e60b3b97f00107acd9ed5a1e336e0d2154fe4d79e6bf31576daf5b62b4ccf6a1e68e477003118c91f95a5e35ffe6ed452fa4a90⟩
private def x349 : Box := ⟨(73,⟨[23,37,283,1531,2971,16381],[],4611767153087285461,63,16382⟩),u 270 0x5dbffcb6dbf14549217a85784a1d2d9689ceeed54ff3f3dbf03c748efb6391d5478691c39b92bfe7f8399fd14bcb4ce99a9446c6d4df0aaf353aaed70591c5b7e12fe794735f16b27cbdc293497f49ca395de6a5f92ad0f96b0ef7ca668e46df76793a3994db38b8c6ed0286be2f9ed793bbce6ef0b28b7f5d95e7756d6c23c1cbbc1d64b44548c5136fcefa6fc6d6⟩
private def x350 : Box := ⟨(76,⟨[23,37,283,743,1531],[],70406559642173,47,1532⟩),u 256 0xddee01c123636ec554446c13312db6c129daf651659d0da4ffacccbdbae5c81fc5c72c50b222e225d3af2f4881db6e749b16cf3295a21c7f3f7dda1e578b2b6836fbfcb353d74fb7529fbf32aaab67ccb52f5c63faa673a7dd8b4beec916e7d045df3d3ac2ead1df3efc2fc167eb83258ec9d5bf95b745e87af2958c6dbf6fcb61⟩
private def x351 : Box := ⟨(70,⟨[23,31,283,887,8191,24481,131071],[],1208941820510049489145301,81,131072⟩),u 252 0x144216fe6a39dad633d64446d8aa1a6f314b8b8719b7f6feb9aaf6e14b3f4d968b33557bb75633c968f4522dbbbfcff8f2cb769be0bd9e78bf7fdd31bf37ecdf17edd29dd710b71a39d7f0748beb2fdd31558f9ffded754be6ffcf537abf5cf3f28395e75c5e6f67f95e8edb6b3e35daeb6a85663f6e6f33dfde75cada97f4de9e⟩
private def x352 : Box := ⟨(71,⟨[23,31,283,887,8191,24481],[],9223564484211225131,64,24482⟩),u 189 0xb653e7f53cdec6d9b7f6176593cf61cf44b8be883314b19abb1ff3356565fefe6aff7fff97a627f28e4c733fbeffb3972ff9b6c6fd6511a86c1fdf9db28e8eafb7f596b74267eb2ba2b289a9fe7b6ec6fd61353fdf36f9ffb7efcfb7fd5fc01c12fe⟩
private def x353 : Box := ⟨(74,⟨[23,31,283,887,6121],[],281549712392381,49,6122⟩),u 295 0x6d6792997eeb7fc9bdff87900e0929f755a7ea56f6ffd6afe1e95d536cdca3b4f2d66df76eaa2fedd4bf5f331554fa66fd9fedbf2bfa9b5b6debb496f3e6dbfaf3bcb2484255fe1e866dc425261365acd6f5f6f73c352eed85b336db598eb4a2f6f3dd09687cec3e336d9b96aa6b1d79fadc6bbbabff6d6af628ed6b4567fedfffd55579cdf151c7add58e3b6cf33ff59acfab6cfaa999d⟩
private def x354 : Box := ⟨(74,⟨[23,31,283,3061,3547],[],563032684564501,50,3548⟩),u 255 0x7e9f75a5b9d71b2a9b01bf769379bfdce8ae8334396d974e9426dcd141c969d1fdfb3aedebefed2b35e5bccc75a0ca1ddcf988eb4e1094eca6ab534f6e2fd2d51fbb41a1f44d7547e32f6ee7f576ded6587adf39b1f6b1bafbd763cf9a8ad4db7477baad319acda94da1efee55ebdd56b6363745b1d568dd4ff1d53f3ded1e1db74ad3ed0f657f3ee⟩
private def x355 : Box := ⟨(76,⟨[23,31,283,887,1531],[],70421926102391,47,1532⟩),u 235 0x1736f5f74a1f2d7c7fd5bbbaf59a49f2201e095d10bfc76f1fff63372ebc0bd541f9f9d194ce12bdd525efffbaa1aca76f6ba4faffb5deebb6d75465b65314729efcd5be7d1d69631dbcdacc732aba3ff545b7e56ffacdd7a742b563e777acdbab6f5b63f16403824da5884b3d5a525aaaab2e4bd0f9de59acfcb5ce9f26⟩
private def x356 : Box := ⟨(69,⟨[37,283,991,1471,16381,131071,1048573,3135487],[1],83076762413065150095878857374563901,117,3135488⟩),u 222 0x972fdc14f6aff8b7f4444bf768795764911fcb7be78b800053236683592f9b31326c969d813d7007f1ae405d82002e84dd09178a0341a05e1247f4ef0436184debc9dee7ddc6257cfa3ac78216591200010d22d62ecd26fc3c0005c0009cf9c00dc0ad0e3ad0e22eb99b27a96dc98⟩
private def x357 : Box := ⟨(70,⟨[283,1471,1531,16381,131071,524287,1173343],[1],649037479169024984092719423876063,110,1173344⟩),u 278 0x5751d2bb4f758334ed12dc802c8dd86fe0c15cdc9ba252429ac3680c632ad04ebfab67a28c277f5cdfbf328fe73e269f7123a0aeb6567ea34b4fc3bf2ceea4dcc8495a0589c92cc07776dc07a19c280ddb6fcfa8edb59fb7ac1672ecb26595dd38688d03c38923603ce0a805d5c10f5e12011c09c880019befd8b0dc5871c608b671b895540a1b0be67d⟩
private def x358 : Box := ⟨(70,⟨[37,283,991,1471,1531,16381,131071,1048573],[1],40564838334332990312761791275313,106,1048574⟩),u 278 0x22a4cb249935a97e4ceb75e13eef8961468ac1240762dbdb41f8fe59a420216493212646e602ea0033484d846100610d9a0d0f2b0fe675f773610d396596e491d8fe1000ee016d664c01c122e93d3a7f2a4bde505ddfd6be326666682512a1c16fb975678b884b6734248ee000304280174706c0684031b7c5d471c1c1fc8f9c80e2ba39f3a381987c7b8e24⟩
private def x359 : Box := ⟨(70,⟨[1471,1531,16381,131071,579583,1173343],[1],2535303114361998027632025335949,102,1173344⟩),u 245 0x8be9d9a4a383141aff9fd0fff7711875fa12a4b34aed1aea6fc53eadf0f09d7da1ed036141c873cfcb2485e3d3e134609113c3f7ebbb4ef1f9b880c281031757a5934e6ffa0e45fc53ce22a1f327ae267118dfaf9e194f0aedf61c9b6444981400dcb830370dd772e6ca1ecbc58b40ffd61d681f1ba9c350f9⟩
private def x360 : Box := ⟨(71,⟨[37,283,991,1471,1531,16381,131071,524287],[1],20282438510044069885555837564347,105,524288⟩),u 298 0xdd2a492974c4693af3f6c7b7e7cdd7135a3072a46d9cf54550e19be6c36f4b2ddf93e6adf9bf18ca490eba5115d3ab47f95419b1abfdf4fc901e0900704aee71d2a4eb68694ff9fe6ff85d97b16d6a5faf3caa9657b1cd9efdb637edb7caedf74a1e66934bbf2cbae754d095b1f75540d76db7cc9230b75516194ce51c73eb611d99f19c081143c5c060264937c4e0214e0034152cdc8e1⟩
private def x361 : Box := ⟨(72,⟨[37,283,991,1471,1531,16381,131071],[1],38685755149458349883853381,86,131072⟩),u 195 0x35cbdafcab43fc5e95cf12dff8acb3ff9ff00f048a65b88f16e34fe6b1bc59c8fcdb347611f6ccaed87fc5eb750d3a39b5df282d9af3d961eaa9f0fd77fd547b7aa9f5e532d08070487dfa9a2f1acc7ee7edc2bc10992549202e4538014040c1470e7ca3ac3c18a00⟩
private def x362 : Box := ⟨(73,⟨[37,283,991,1471,8191,18371],[],590306184486953017387,70,18372⟩),u 222 0xdcbb502ede8d777e0c97740ec75bdeb43fd8df995596c575e7dffb7cc4dfffb3dbf3dacd55cf9f72beb7ed8542bf3cfcdd2ff7f3c9a97afc3d6f7f3c6493af6c89b9c88b6699fa5c692dfe23ff066e8b6fe9a1edf97edacd4d9baf6b6d0f5eb9e4eafb743fe7543b3db7edfde⟩
private def x363 : Box := ⟨(74,⟨[37,283,991,1471,1531,6143],[],36894643320513128611,66,6144⟩),u 179 0xa6a2628395d6f19bf7eb6b18a75dee811df32d46872d796bbc69daa62b25aaabb0bf9e1fe44fcf678ed60cff35b934a3b77de96c7f85237dfbbbdfafb923ff8d8e35afcf3cabeda0daa5c8333adbfa1fc6beabfcc6fcf6e98e3efefbc⟩
private def x364 : Box := ⟨(75,⟨[37,283,991,1471,1531],[1],18017895158967831,55,1532⟩),u 233 0x19a405c1233d52edf85a1692dd2ab518db6697bebc136db47f26524e9d68a4db3157f379e6321e5edf67f901e0929f51a4d7cf9a3b26a79144b84cb230838d99d476edc3ccd2b3f6db3fde8cb257365844ea221d40130bb1940337f8d7b6fc6a7d62bbf1c362100ee0080ee00782760189d8206e16e0001c12171e24⟩
private def x365 : Box := ⟨(66,⟨[23,37,283,991,6143,12241,131071,524221,1048573],[],332307302339146835626662182433644039,119,1048574⟩),u 116 0xd393d14b8eefaf74f70fe5111adb1b28343e599d51ebe7edc5dae880616ff923b5b09a7566fe88f9eea8ed70ed37cc43d639f64a98b3ed8bb05eb433be237adc6⟩
private def x366 : Box := ⟨(68,⟨[23,37,283,991,6143,12241,131071,524221],[],316913846092877496966507989843,99,524222⟩),u 301 0x9d1e42597d47e66b3a65924f45666fdd79ec2ddbf3e7f95dd9426ca7bffea655a79ecaee58d8227aee0f45bae00e0909ef6a2976f53779ffff0db7f3f76b23e6f7ca6ee8c2d77e30ee8bdeef37ff5b7eadf503e0ebbb43cdddfcde67ff2d0f3db89aefa851dbf16cefca92df37ecaff7ff9335dfb7f3fe6933a74f5d514dd3135934e89cfbe7ef05f5523635e73ada6dad4cb1d57cb1bf371⟩
private def x367 : Box := ⟨(68,⟨[23,37,283,991,6143,12241,131071,262111,524287],[],83077063290121179314786758531459631,117,524288⟩),u 237 0x32489c507260e157bd78cd6f453262e2edee89bdcd0fbd97cf2effb3ffecbff6577eb9b16879bad25d785d5794ccda92d8e57b17573c201b40f773796dc76398aef9f3f5d50b61af37e6b245ddcdb360f076dceb6a3d16dff6077ca8ed529ae1dafb2dba35289b2ab05b7f69476fc59d36a34371c77ed66dfd⟩
private def x368 : Box := ⟨(66,⟨[23,37,991,6143,8191,131071,524287,579583,783421],[],340283059293700560002513044217233857191,129,783422⟩),u 291 0xa3935d5d3df2fc5c63677adb15b4525db3fbe3e190ed2d9cdba2929c083b5f0a5d116edacd56fdd476d4e97f5ac22d477fe3d63fb0ac213f7f6991caaf5dfde51dd3f2cd54acb7cd5b6df8dbf328871de6dd3f1b7ec56d88685be1aece26bbaad27cb6924cdb79d92413cdfb37bbcd7daaf19dd7d6abc6ebc695febefbd149419abcaaf3555e7fb72f95eabde7decbdd5fd2fbf9d2d9a7ad9⟩
private def x369 : Box := ⟨(69,⟨[23,37,283,991,6143,12241,131071,262111],[],158457225317662233308830389713,98,262112⟩),u 282 0x1a7849059335ffb6dfd74bd3772d0cffe5d09af1d1eefadee9261cf63ad74bf6ffc665ffbffb835cb8deefdff5ecf66497acd257d9e3ff9aa8637435c887154f30af5ebfce7fec797dedfd30c26693e692becfaf15effd5e11cf514a77c5a85db7ec0f8a8a8707f3dd78de337ef7074176f6d0bf6ca7c3bbd53d5687cd1c392fd736f955f36cae148b596df8fdaf7dd0077acc40782401c12e⟩
private def x370 : Box := ⟨(69,⟨[23,37,283,991,6143,8191,131071,391711],[],158457425333748355936652364863,98,391712⟩),u 260 0x3b17100704b0a59f733eecaaeb6cd1d858db37e75bb41a6336f32e95bf9d1d9f44f7717d736f9f55322ce256674e85c291565b63f96e94dea71be7fbfc2a85d762f581ed9a0fe936ededb3d5d762bb329693758e3deef05d039f99b7c3b7a8a6bbab67529af9d7bba1ba1d53a98ca79a84ad3445bead0f0744517fe33f4b6dfbfb4fcdeb3a6d66d9⟩
private def x371 : Box := ⟨(69,⟨[37,283,6143,8191,12241,131071,364687],[],79228697678829088014778914727,97,364688⟩),u 187 0x22e4efd8e5fb7e9117dda499bf5996fd9136d258f5b9e7d36d06feaff337547ecae148a6af9e36fc6c6d8d639bbc9b672ea3740b8b55ff7f8eafb98e541bf2a22acfffb1b6fccc732eea4c38db2b4bff5b653d7bf47f537dba7eb1⟩
private def x372 : Box := ⟨(70,⟨[37,283,991,6143,8191,12241,94207],[],154743512494216830075700087,88,94208⟩),u 245 0xbb2c8f66786ca2f95a8341cbdad9a1dfe7ccf1b324a9ffac2e7af44b47c7fa1a9aabc6bfe7acd9577ecfe6fbe8767d8bcd9d8b8ed612a7daa2232f866cb51d8acb1e88a0e5b898db1f2f325d924db4d7e623eedf1fff8f96583b248b930e68e768283376f947d94d9bb6d9f5558c74db2db5b77a66fc6da9e31dbf07e⟩
private def x373 : Box := ⟨(70,⟨[23,37,283,991,6143,8191,12241,131071],[],4951807183128412592499474353,93,131072⟩),u 182 0x5702e090a0e54726b9fc6bf7c7ebecea5d153fdf55e93aebed49efb19bfabe6c2ff7f54bf6792ffcdff0a1cee68fccf3a9fafe9b337f445eeee150b58bb373551ddbd87f3c8891bdce8eedf5373f6dc3c7afa7569d7838e39cdef468a1db33d580782401c121d7c9⟩
private def x374 : Box := ⟨(72,⟨[23,37,283,991,6121,6143,8191],[],18891332596414384630583,75,8192⟩),u 221 0x5dd380f0489d924170b45fe29f2d8b7b530afd45f98658a976c9fcbcca93f9d5bd08ebe673aa66ca96dafcf9edbdd16e7f10cc7abd9a0d617a69a7b7dd7ce78746d130ab7131c56ac7fe5a268cebf6cdfd3a01c1216ea3aeedf7fb73d150f3cdacdb6dfff9bcdba8eab40e396c6db67d6af33333198ebe⟩
private def x375 : Box := ⟨(65,⟨[23,37,7927,24481,131071,524287,579583,2096893],[1],10633826270452691600893793801696404701,124,2096894⟩),u 179 0x9922d908f32961c96c8b5c00f39265cd7183051945937201711f7ed6f26e39d6985fb347b4e5428027c3120b2e260873f1824e57e3f3f9798c5750e6ad8f85e4e28d22c7222fc49e2b6e2494003fb692bc8ea9367218⟩
private def x376 : Box := ⟨(66,⟨[23,37,7927,8191,24481,131071,579583,1048573],[1],83076807366415957964267553046865373,117,1048574⟩),u 289 0xd32ced276d75a4b7c58840e4d9cb81c3af9f50ea9cd89be4efe19b7be13a3499e4c1df3bb43c31b73c54f03027a49354b3f51fb75a1e4d3aa80c6875785776879bb43c869244bae4dd0955619984a630ea1644b74b039c84dd7c3dbb03dc496691bb8931090926df8688c1aeb1391830030321e4d329d9d2e6dd8f222a1a7efcd7facbe6a74cb3f58a592f3090610841e8b6e383b80⟩
private def x377 : Box := ⟨(66,⟨[23,37,7927,24481,131071,524287,579583,1048447],[1],5316915670841246144120036372865563679,123,1048448⟩),u 248 0xdd2a293f2d7d7ba786f2dbf201c126d5f1b5999aecd2e001afa7299297f27bff3793e65aafad8be19924912133e4631e77cf33a90961c4b348924924977fe687e1c8008d21715800e0f7fd77bdfc58abec9ec59a8a4c9264ce2f9c276fefbf2c3c6ee5fae74abdddc0ceb2cb8ab927001caa581723ee3e9e2089b82cf2a25607d4400e⟩
private def x378 : Box := ⟨(67,⟨[23,37,283,7927,24481,131071,524287,1048447],[1],2596154709244530393034250993422779,112,1048448⟩),u 199 0x32649b2645baf7f3644cd2272b2f710d0f1ac3b919d9ff82f6f9e5125b6c6492d96d415f7fe687ff9c687977eff92777051338003a9fa932ea3913898b45f8e3890a0e6793348003000670000a297661c5ae200037000d7f9954e0ab9440c30⟩
private def x379 : Box := ⟨(69,⟨[23,37,283,7927,8191,24481,131071],[1],38685830492102084421954501,86,131072⟩),u 251 0x4892b3ae4e54b7661489ddbfffe4c15ecf876d78356dbf1f943a187c2b04a9356a8fd31d8e75265be769f5beb9e29962eebbb3f07568bfbedbde601704807825554ae873db7a41c83309b4b7ba25f767ae79ed57897b0eb6dbf8f7472b2d5ebf2636db84ae4ea7f3e3f68101ad0d2f6c08a80194f001c126690481023f63b30bea9947238520877f9d70⟩
private def x380 : Box := ⟨(71,⟨[23,37,283,7927,8191,12241],[1],147581885890406774091,68,12242⟩),u 267 0x23c8a24b62997d4795342cf953eefe88833114f47c84953e8ed848f68fa5ae55cbf01878fed3fee6255fbb0401601a79803824b74714edc7fa9b6cece5d964611a03c3a1f03634008600bb09f88458dacb4c6d8f2f94b19ea8e58bb8bb6eff71357763698bf3c59a7c579b44ac66d9a6333452ae6dacdef6dffeabcb1959b6cc67cd6e99b84acd06657992c⟩
private def x381 : Box := ⟨(73,⟨[23,283,991,6121,7103],[],72075098325598229,57,7104⟩),u 179 0x176b3dd6f99674eaaabe96ff1f3b82ca1a4281b1271254b2f0ae49efbca9154e5509d63d0e44bbb4dfb95d1fb5b66e997abbaaf5cefcd9be94943a3eecf7e67f3ad6328ebbabd5ae2d9fefa66df16255113cb17fd9336f555b4363f1affd31e⟩
private def x382 : Box := ⟨(73,⟨[23,37,283,991,6121,6143],[],2306352410745255113,62,6144⟩),u 179 0x1349c5fca42ad6bcc9c2538422e4e0968e1083fdefad47813076fcc6db359ea9e2926e4e312afff335e799d7c6eb631bfa3d687edbe6ffbb753317128db6f7b1ffeab3cdb6a5ff36d7ffd5d2c616ffcb6cbf337e4038255e6⟩
private def x383 : Box := ⟨(76,⟨[23,37,283,991,1531],[1],281720998406703,49,1532⟩),u 303 0x8f26ff6dee8db4786deeb5b5277faf67bcf7f3a663bf79b4e51202e096ffbab0de685baeed8a27e34dfcdb599baaabd6aa669c3201e0913abb7b8edbfae66201c12a12bb4fb2a38afdace632d60cb7e33b93ef7cff2f127a167cea1a23a7b1b7b693bcbea3017b6c531331f9f532e9ad6897c2addaf55ad8d0d1d755b7753295e5465066622ec48124b0774c75471c5e53dadda4f9e6dba35e6bdff0e22038499d⟩
private def x384 : Box := ⟨(72,⟨[283,1471,2293,6121,8191],[1],36899191164306760269,66,8192⟩),u 294 0x5d6bbf19a4a4bbe7fdb3dff2befbabb3484be781ce340573b000424d31610b7118f1400defc49397debebc1c75f8afa72757bad5bbfc9595c953c7828f25f2fca9da74effd2c7686125c4cafb8923196412efcd0493d79ec0583f0d4ce2efe8bb16c0d403d0dd5542198c56ccc7112caefeb3250f5b6dbcdf831fd8fff7b7b32d33889eef7773e87546fb06c96ffdb6fcccdc7bfc9⟩
private def x385 : Box := ⟨(70,⟨[37,283,1471,6143,7933,12241],[],2361395999696695984123,72,12242⟩),u 280 0x169a797afbb56effb68673c2a4fbff6fc75efcaddcea76aad5cdd51c4ef75dc1af8f373a85d0c6f2c75d79279adeb96b19ff3e133bb69f3fef5a9f72e7167336eed0feae6ade942d2edb70c6efa4e5d79b2eb5be4f37f9bb73db7b9b584ea96e84fdd01bbaeed0f3bb7f8f3deed27cbf6b0ffbbdebc65951dad32b7f336fbab54b7e4d4e87637edbf6dd794cc7cd7d⟩
private def x386 : Box := ⟨(65,⟨[37,1471,3967,8191,24481,24571,131071,524287,579583],[],10889049523737587390238017235966679312103,134,579584⟩),u 228 0xb8960e574091dd79f6459c99d57bbd319cfb8e6f3d9a0ccf949d8472fa9afba8d66f8429e3f3388fe6c51f3647aeaa1db34eeebf0925f58272b44db935185bb58e2cac73ed3d39ebef7c22e5ebbb16f767646f81b9ea91dbe174ebcf6ec2f351ab9965ff61ed4eefbf63c71c72beaa965bf5f3c6e9471ff9b66⟩
private def x387 : Box := ⟨(66,⟨[37,283,1471,3967,8191,24481,24571,131071,524287],[],5316927886459294408975692657960240803,123,524288⟩),u 269 0x6700e096fd842ea6813f5e9bbbc79b1c97bbc1dabfc7134963ff1b377fe7cd79355286ec25e2a4b30e2f6fe8d716fef60596e45ee8dfc427c775e6fd717d36be318ddb9afeaec230fd9a4f8cd25ae2c9237254fdf3092531d83766779cf9d41a4f9ebdd096f83d6b7fc5fda1eeb41f84755a1c7f23dd3d5434f419b71366517d644aa71be79ff43e3bbd14965bcfd3496dfd6cc6⟩
private def x388 : Box := ⟨(67,⟨[37,283,1471,8191,24481,24571,126943],[],2475891592260109725605280131,92,126944⟩),u 216 0x1026dd6b9a4931fbf692bfe3f736a661b5dff1ab1a292d158f66b64ff077ed6af1f3249fd566aff15b7e791d5b6cac6e8d22d7ee17716bfe2c93a9c987eaf33dde3e2963ff66ed7e67e7fffcd4ffdadbb7cc7c573a677a9b7ed1ff7d5ed55c839307ffbe44d22f8675d796ebca99fefd8f2bc⟩
private def x389 : Box := ⟨(71,⟨[37,283,1471,6121,6143,7933],[],1180794454222978197763,71,7934⟩),u 252 0x1472ea75a37d12aa8e83abe321eb95aef6fc5973b4eeb541b71c9d108937b9df5538c3a673adef61d5db3fbd96f8e16585cdbfc6b3fcf53ce73652bc0ba8a929d5517595e23cc66df3050727a3facbb8bf9d3e669d78e98d69543ef29fcff706910331d86849138492e127b2bd32cfbed336dbdd53eb36a79ea7feff9eefbad3a5e37accd4cc01c12⟩
private def x390 : Box := ⟨(69,⟨[283,1471,3967,7103,12241,16381],[],604496171956854692082721,80,16382⟩),u 208 0x6e26db512a83585b680db5bcff1756d75eeb587db7e6a685afb9fd56dcebf6568884dba78471d61f71ce6fe8dbfeda85f171e4eb63885258b77b334d559afc7e397f7757eb5e5d7f3a5dd776879ce5a1e4734f79eb56966993a9d6ffef37ad75bfdfdeb0dfffe3cf319f9⟩
private def x391 : Box := ⟨(63,⟨[37,1471,16381,24481,63463,131071,579583,1048573],[1],85070671178699209210256370848757238959,127,1048574⟩),u 275 0x1a728943c95d5bff4043f903653ef0922ed0564503b0d249d5da02f00400676f80ec61eadc991a577731e4d786c341a04f9c71e8cce29dc0c6aea296fd46266f187659363b4089fdee251768f107139f3dd1e7649174057a1475772de652463aaa7a46db7eb43f21df77cce276bdc7a79eba522884590e3550420f89e0e43b1d7bc7770a6db1d58fed37c4222780⟩
private def x392 : Box := ⟨(69,⟨[37,283,1471,7933,12241,16381],[1],18890783593210928007123,75,16382⟩),u 267 0xaeaed7e65937b9abbafb3de8d7e6f98dda1e77db35a7776bf31f2a8d26cfd5d39232cbe479125df023bcd61af28b18e9ed796addc2dbffba07cb76dd95b1aad0807e36df089bc98d89c42cec9225d33620337aa700d1b82d15b3b33ac3d3436dbf682895be4b36e1cdbd1475ccb5458dfd77536dd100e0917dc39e125aad7b1ea873fcddf7720a7e7a492c9⟩
private def x393 : Box := ⟨(72,⟨[283,1471,3967,6121,7103],[],18452644980906439021,65,7104⟩),u 291 0x6eaaab4c04b9fd5d79eddee579f6e9ad53b4af7075cd53d9d7c95ea7aa19b574c3eeea26aabd33e74399a3bf79aa3371df8d7f5742cefe1d6968a43bd57cf541b57b43a87f3fdee932cfcb6fd7b0bd57babcd15457d3429fb59b1db6fc7fad6ada0f9357403824c751d771e716735e6bfbaea0afffc6db1b9dddaab1ed78c731955f53a5f6dfdf6dbfadfba1eea830b7edba7f5f1⟩
private def x394 : Box := ⟨(72,⟨[37,283,1471,3967,6121,6143],[],590471650057047083137,70,6144⟩),u 242 0x7602e092ddddad62cb100f048d95fd6db1d9d00e0936b3b4f972a5f953e617753ecf61c560d22a7dfb612fb79f7a6266aad5a2579666fea85534c7c67adb6a396c76684af57ae5ad29764913db4963f098b7484637f567d76339b74db6bbd15dc4a19d0a51b6680fbdd01eb7c8e9ef5c9cca72d633d63d9a1e579bb4c6bcbe6d98fd⟩
private def x395 : Box := ⟨(77,⟨[31,37,283,383,1471],[1],140998884949803,48,1472⟩),u 280 0x1afeda7fcb5c5fd452e6aa8fabfb1eec37f8d7ba6f84a72e3d7968eb4ccb207c1267dff198493b5d96405c1256b56bc55be63f4db0b74d68a5efc562f0fdef901e092dd36dc4a76e71d9edacffde8ffc53de1dc4aa0c1b1d4cdb685be7b6cd2ba56f614eef46355fcaaf59ffbf736fd4071d2fae2ec3b74ff25729bfeb32a9a1f1875aa566f5be8070487678b1772c95fc67f4c5d6ee613d724961⟩
private def x396 : Box := ⟨(77,⟨[31,37,283,383,1103],[],35241733537193,46,1104⟩),u 228 0x3ddb4987df7f117f04dec0537398f3b73d9bc7c68e3f3e5d2f9966fa84215148a96cadd02db2b2add6fd94fff9fb29aefeda1ff9da4dd3d461d8f33b4ccfb7dee8b3fb3d42ffdbd53c6b4b8a0a1dea1eff9a96f955569b2db1a9ff6bbb491dfe75f5fb7ecf750edbfaae6d6a6dff79⟩
private def x397 : Box := ⟨(77,⟨[23,37,283,383,991],[1],70476252377379,47,992⟩),u 168 0xb628d201e0937fae26bdd05e48d85ff949f709bf66c7a0226bc52545b9bfb8eef71f9a625772761522f05b3d95b5f85a97579f9e1f7ef7e85a5ef33a6b5e54f33bfcf55887f097f3bc9f7dbb794fa3ebc23b649201c1200⟩
private def x398 : Box := ⟨(77,⟨[23,31,283,383,887],[],17616980860363,45,888⟩),u 154 0x6db9e44dbd9d6d2c5d4b9c45adefe9b7dd58c6b539da2d108758425a1cd46de8cf6aabc6d54734c6fc34ae99b94bafedf7df3dd33dd9f098bfaf73d1bfadeeeb4192e862247775523166dfbfadfb7e4c01c12⟩
private def x399 : Box := ⟨(77,⟨[23,37,283,383,743],[],17613136736089,45,744⟩),u 137 0x5a6bd94e25b6e796793433239539db12d97799e33422a64718e6d3883ff8bb4834e04f9a5bf5bc9e63da653afe649aa8d8e77740663367b4336afcafb615adfbff9bf33f201c12⟩
private def x400 : Box := ⟨(78,⟨[31,37,283,367],[1,1],275544375471,39,368⟩),u 282 0x2d96d9ff7f28dd0f25c97ecfaad0a9aaf205c1252e37d43e8f2dadba1d426eafb3efb4696b34217570596e5d5da67e2b8fe3f6172f74dee800a40dd4061b621e25a03d14dc400d6dda377d9b8ad1bfef1f96ef4c7ccdfc7cb6b631bfc47f3c56e3f807824d76adddf3b7d41977739b3cfb5b7ebab496cbf7fe3e74bbb43797e4f8ed21a0e5c48400e096ea725a851478c⟩
private def x401 : Box := ⟨(69,⟨[37,71,733,991,6143,48991,131071,524287,1048447],[],10633832822869117718833643362663099799,124,1048448⟩),u 149 0x13d0e6e93ad35f65891ebcb3b67e5b6fc88b93b22ce6c068ddffc3fdf3e59b3b6f924bdf742a8f4de87716fb8557f0eaebc7e4e6deba0ef9cef5e347dd78f29ef8b5e3a2bd77ad9cdd0e9b6fc⟩
private def x402 : Box := ⟨(69,⟨[37,71,733,991,6143,8191,48991,131071,1048573],[],166153637876372940934055946717791813,118,1048574⟩),u 129 0x67665276e7059176871f94a0deeffa3d6f855783a4f75be79ec8be71beacabe5beb1f5bf74523caa8f072077a5088fe19eee5c1dab1b976783f8b52bf25d5791b636dba1fc⟩
private def x403 : Box := ⟨(71,⟨[37,71,733,991,6143,8191,48991,131071],[],158456910369018600454194363881,98,131072⟩),u 271 0x13b3c9f65556cde596db62f36db7e0ef573d6ed0f1b1d5237b9692f7c01e0900704842ce79bdede5b4b352aefe688bcdcf9bebaa7ade1b73ad6d0714d8cd9dd8b59b4a260ea5f8b536fc6db1d695f4eba1c63afaff7fd2bbb54f8fe69eb7c70f755bdd561ffa5786b757edeb57987b6c8fcbd847c75e6e75b55e3ffe5ff6cdeb3585bbd6d5f96df91ebd58e61cf39d⟩
private def x404 : Box := ⟨(74,⟨[37,71,733,1531,7927],[1],18017829559362657,55,7928⟩),u 245 0x113b4fe8a9670251247969c1fe858b96103ed7cefe019e68a904d4671b9094791e13f86dc0e5006b2b3bf32227631adfd3c0a348ad4cec2680502601822bce93f2bffe21259fdab34e77dbb9e7fbeabae7ca9fdab66966ddc67f7d56e792b356309bdf9bf36caaf48f5ceb98ead359ccef77bcef6d8dbea0798e90⟩
private def x405 : Box := ⟨(68,⟨[37,733,3967,8191,12241,13627,131071],[],4951784261684438797286957573,93,131072⟩),u 252 0x10b2f74fc11b82fd77bf7e17edc4b9f5bd79b65077cbad7f7dd2f7ad4788fc26eb97affc492f85217ffacc7a1eabcb2bcccaad5a8e995a1f3d66fe8b6daee799c4196af3ee72e6e0265cbadd09ddbe1e09a1bb43cceb1f76878c7df7687daf185afb1a2df46f7ebcd05f6ab740538787ef7461af166f956ed19d6dbd5357d2c8fc6⟩
private def x406 : Box := ⟨(68,⟨[37,71,7933,8191,12241,70351],[],37779373295753650344247,76,70352⟩),u 289 0xaeafc69332c870595d3fbae9eb73a1bf273b2a3acfcdb9e64929cba7fe153e4164b54521f9626fca2ffca2af4b63995496fbcc0b268d2dca2a7e1515cb3bac6ffc9eba3a25ae8c5bf55c7cb6a7b77edfacfc6bf59345266b9adbd9f86638e633574da3366bdb654f77b968391fbf4c16efc2d0ac3b6fbb2a8abdab2d4f1a8796da6b07f6803addec76e2aa62fbd3efd7e4d3678edfee4fe⟩
private def x407 : Box := ⟨(63,⟨[37,71,733,6143,16381,63463,131071,524287,783421],[],170141244623483218927028408129752932791,128,783422⟩),u 134 0x35c9dbf7ea8fe4eddef5f8f76ded7e1839324b8979d9e29bac671566ebc6daf9e54f2a6d4f4a29f91ebdf99faf4fcaf37dd5d14eb7350e95f6ce67d43daa295586bebd1da8d0f1⟩
private def x408 : Box := ⟨(67,⟨[37,71,733,6143,12241,16381,63463],[],38686157215101354617571443,86,63464⟩),u 295 0x4ef55fdab73ac3072a6f7cf6d6156b3f750dbe185ca964db4e01c126d5550e97e874399ee2ba3be7af9f3d7cf8a73dc67ebe78ea9fd5341924a2649766359f83f97c47c3ab695f877178fc23beffdc5fd5fdcf59bdefbaa9c3c1d578d77ba057953b4d577ba407f355e0ed066150feeaa8f7f7631cf4ad4bf2fff9bd7636eb95471f606b3ddfbf337e3f13656db1b6b550fcb2b5a777cebfe⟩
private def x409 : Box := ⟨(62,⟨[37,71,733,8191,49141,63463,131071,391711,1048573],[],680565196472873175801687659467511423743,130,1048574⟩),u 104 0xd7109ba561a51d5a16cfadb7f6992574f1fd4841c942eab7fcb073fb2d0f943ee78f772fe77686f33f247db3fa397485ad3cb28e95e659⟩
private def x410 : Box := ⟨(63,⟨[37,71,733,8191,49141,63463,131071,391711,524287],[],340282922756139304294063854323202258517,129,524288⟩),u 262 0x33cb4ebfe7b39b77e73f556f91b1bf15b6fcf94925df73b6cbbf0af7cea3eb3fe7d072f37ec25ee3dcccc976bd57c7e37e57b7c39771507b49106a2b7533ff37f2d85bad1436dacbbb491d5efd3afff3e91cb24a8f8ffd7ca19bac97e56eb2da3a1fda4f50ee9d1dd5ad47b362b58b58807048bb6aeb76878bbf8ca7bfd5ebf4d034d79937631⟩
private def x411 : Box := ⟨(63,⟨[37,71,733,12241,49141,63463,131071,524287,1048447],[],1361133867622959547024270510561320641659,131,1048448⟩),u 164 0x37cf9f12454ebd9a7bcf9461b33f6fcd3668a5773d67a291e37c99da1c7f2b944d0336a4e7cefb1e4cb9c4f7702d8b4b7796df94493bfd73bdb397193b43c693e5783c70a4e779a934abbfb577425f9ed69f7b6deb40d1⟩
private def x412 : Box := ⟨(64,⟨[37,71,733,8191,49141,63463,131071,391711],[],649039405432786440049178893093291,110,391712⟩),u 276 0xae01c1227ce55d2b683faf9bf39e8113c8eab7cd78da727692ad55f8dac669a6ebc50f6d9571084c56b6b1a1b2ab77826c2f067f2dcbcd622f15edfffacadfb7ee9f8c24f9eeac4b4379dd5a79afbbdce8954ff99ffb6fc6bccf3f2dbf3df77ddfd6fdeead319daa5dda779aaf25aab5ab69d55e49a9f9aedb8dff31dd14af7f3fedf617b1ed0b7e51⟩
private def x413 : Box := ⟨(64,⟨[37,71,733,8191,12241,49141,63463,131071,524287],[],10633868483289724372978128367011186427,124,524288⟩),u 253 0x192425de9fbdcf2aa58df94dfd676b18d0f3af472ecd9634956ffb5eec7cf7b32aaba75e36fcf91df99b9ddc45d4fba638fe445579a155a874df9968b6b43efbb43caf35e2ba7b7e0d7edf0c7c1d8ebc39176e6bf561fe9d31d1d1b6b2b55adfcf956d0669b7e65a87a6febd51296d5a4d78af5bf1ff53a1d8b4c71fc7fc01c12⟩
private def x414 : Box := ⟨(65,⟨[37,71,733,8191,12241,49141,63463,131071],[],20282533198972555819576164137221,105,131072⟩),u 259 0x19a40b7a2dad8feb3514791751daf29adbe4b7e67345fb5bd636df9755ddbcd195f3bdaf3b069ada0b139cfd7fe7c49b6d9ff97a477e296a3f553f32d577b6c83934b3b9b6148454a855ef9e0fe7ae47dd95e6efecebd6fc6eb0a4a5a1e1d7ede66342253ee9d78aaa5a16ad437eff9b6ae9ed795fbb43f954b63a37fcb4722fdb1b65e9adf880f048038246⟩
private def x415 : Box := ⟨(66,⟨[37,71,733,8191,12241,49141,63463],[],154744628475960020291110651,88,63464⟩),u 238 0x34e5f4ed6f7fd79e63f6687be0691396fcf8fccab98d16cc5a665ab58b4eb6fd62c9257efdcf05d8f386ad7e28b6fe7cd1686f7eb7f09477b2f37e49b969df1dfd16b47bf2b007048d94eccc65be5bbfd41a877730d47eb84cb744b359f317166337ac7db51b65acf472ec58e4546fd45baf7eddd00be76f150f6099c49337d4a4c6⟩
private def x416 : Box := ⟨(68,⟨[37,71,733,7933,8191,12241,24571],[],9671888491367895792981271,84,24572⟩),u 286 0x5cb80704859c4e9f5d7adf6e1d14bdab3f57a98eb395d6ef95a5b1ee9066e5ebeeaca53f46bdb6867eca7bf154fd16d7e735b08edb680edb1db2ac4dd72a8b9579ee79b0c3aa99b7fbf6f379af3dbd5337f5b7ebfed858f54f7aaeafdf768795e0e5b1fdb7e56ecaa3b5aef77b3148d4fffd36eafe87f2be67defeb1fccd99f97cdf7097aebbaff9af67dadfcebfba998b31⟩
private def x417 : Box := ⟨(72,⟨[37,71,733,3967,6121,6143],[],73817998582534179887,67,6144⟩),u 284 0x15aa2100f04955b4ea94c77d2fb7574696ec9268087f436a0d0fe1c9644c5366842494ef19ea7e7d65b3b7fca6cf6fa8ffdde6ebf8e59b6c4b9baa7d83b43fad3bc9b19f3ba312be0dff276fac0fe6ed0f2bcfe1db222fa7dd5cd9900fbfe0ccd42fd6cdb7b3e881eba6c7f0bfae2e5c05e6ef5baf1aaf45687d311deb667ec56a82b1fb43eb6d8397bb9a9bf336403825edb25bafe⟩
private def x418 : Box := ⟨(73,⟨[37,71,3061,3967,4397],[],36047503428548621,56,4398⟩),u 197 0x295eb55cbe7bbe5b6623b6c109ff9ff75e79ed74589992e31a798e5d56da0aab40cf7d4faf76475ff9defc80704b7bb74ffa55473467bd96874b5bf9e5579eeb6c79776f83a7bf37f28bb5d178d58fe6accce6b53fcd6a743b74a4ee7caada59df69963ccfb743be⟩
private def x419 : Box := ⟨(74,⟨[31,37,733,3061,3407],[],2253388009372789,52,3408⟩),u 254 0x5ec2bb55bbda6b69ff373ae51369a1a394c743b1ff72ddd3887f6a633f32f88682de3fd04e2179f07176de79599539987912fbf07eca52d3f4403825bddf2c6fccdb4bdedbf555e51cf5b5d711fcdfa3ed67cdffbf0c2ebefe59dff97763a4f6e2ba61d85776dddb7e36fcdd8ead0f8daf8b195b7dcfa9ff553f9dfaebcf96dba7cd6⟩
private def x420 : Box := ⟨(76,⟨[37,71,383,733,991],[1],563496021274533,50,992⟩),u 229 0x6ba3495a8db5934b47f8efdb0a45fbf6fc6611701e095de6f96c6db1aaa410d93f9ac4ebffc77b0d0d534fb7c3d776f4dd7b6b3315577549f31af2a253e6ea4e5b83931d7fb60efc7fc3fbdf9b04aaa4b1af9bebd5edef7e6da4f5519ba65d6b1e75b6b3ecabf54516ff9ebddfb8bea7c01c12179b995b89⟩
private def x421 : Box := ⟨(76,⟨[31,37,71,733,1531],[1],70462055801721,47,1532⟩),u 222 0xd7362756b5b38ba7d4deeddbd75662dd6e2e25789955bfbe4312d702e093248078245c03824b55773aa80f7577aebb5e5ff935eb9cb7e85b7e2b7a2eeb5e56e070ee9ff08f5a63661eb3e7dfbb72ded9a0d9a65bf6c7b5e5eebd78391dfae7f57bf6fcd3d3cba6afdaf8e899beefe6f45c4d6e1dcb76fbc7b724⟩
private def x422 : Box := ⟨(77,⟨[31,71,367,383,443],[],35222625914611,46,444⟩),u 281 0x6feebc89abbf9e62e62d6e22515d14ff10d2d33ab0fe5bffce9f9e7fca5c459248d23c7d8de63f31cc4e1fe7fb59f97fcc97272fc11838c2fe2b8796195c379af3efc1d28e32977336b1be76e71168bb8af51ffaa19f1bad7e67ee8b272ad77e2726734c5167e5bf2ad5a238acfb4526f87cab2bcd67e674df796b53afa66bcfb63f974d55f6b2be333ffafcb6d9⟩
private def x423 : Box := ⟨(77,⟨[31,37,71,383,733],[1],17627019838053,45,734⟩),u 237 0x2449fbfeecddd5f7ef24ea7b79bf3d9b77667e5c6d91d97e1f6ee770bdebd7a6ea9e3f337ed6cb6fc2e2ba6eb6cf3374ff9b7a5bb8cef23b55b5bdd0ff736fe8f44aab7eb74d9fccc3aad5badb1b9d6d8e3f6e83e7cbf6b1dfd1b5f66928eea1d98b1fdd2978390322af59f9ef9667c4513a03c12f74d7cb007049409⟩
private def x424 : Box := ⟨(79,⟨[23,31,37,71,127],[1,1],550210604301,40,128⟩),u 304 0x13240fc1268935fda38fc6f87729ad3e375e3f63e06e0967135f3ff6fdd79e7e7fdbfaa2afd968ffff4976dbffe1e66376ec9b805e0902704a124b65b7af169efc53ac0b22afc4d0007cf222480eb7e10003e091712b33f24eae3924960735b2597081f00b82403c1200e0923c97e9eb7438e5f0eae46411a45dabd6a232fd36e8f639ea6daeed6f367fd6ac1c94950dc65d16db7e7df34e981e7b7320664985740bc059924d91d631⟩
private def x425 : Box := ⟨(79,⟨[23,31,37,71,191],[1],275827363311,39,192⟩),u 288 0x552489157375d386bfcaff9083e72edaf2ffe8bada1e3187fcbc3eb97433a5df92eaf4b8bc7fe37454e256659353b7be11cd2dfcc92249021bc3c553f1f1fc97fc05c12f3fc6cea2c3007825dbb3edf5f9954fe18984257dccdba1aedbe1b8bf9431ff2fdaf51a78d8dbe7fe36ffaef5d4f041e7972e4dce596ee3f4dab1f8e9acd844b2a5beedb9eda16df35ee3007048bf75fc2280500⟩
private def x426 : Box := ⟨(79,⟨[23,31,37,283],[1,1],17268448599,35,284⟩),u 254 0x2d8178245926c1caed7ffff942facd8196d9336ae9b756ff579f7b871ef3366d4d6dab15b69fd0e7763fa3d634d6ad2c6afc7e1cfbb683e776b26769981382407c1202e0900f04803825c0d217bff3eadb69b7ad3491faeb445b2b16df3eddbcff729f9f379ff2dd3e5faccd549145bee49521c2167248280c27856dc0b2044003b0002025c4780c3e9⟩
private def x427 : Box := ⟨(80,⟨[23,31,37,71],[1,1],4332366963,33,72⟩),u 276 0x23c8138245122d555a1f76879e53c3f15ba218b3622daff79a315dd5ddff633ebaf33fae9faff57fbe6bf997f9b5d7ec392fe70dc3e6a3fd7219a5ba7edd0eb639553b6a3fe6dbeff73c7fdfe48220689601f0480b8244e51201e0900704bebdfd359af711ffe1d55dc18ebccda551ccac7e67aebdd3fadad19c94ffc63d37ac76db7c95511dc80153e1117220002be34849cc12c⟩
private abbrev G (x : Box) (rs : List Box) :=
  ElevenCertifiedDefaults.test ElevenResidual283Memo.table ElevenSortedCatalogue.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (ok : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact ElevenSortedCatalogue.choices_eq_reference
    ((ElevenMemo.test_eq ElevenResidual283Memo.certified _ _ _ _ _ _).symm.trans ((ElevenFastBounds.quickTest_eq _ _ _ _ _ _ _).symm.trans ((ElevenCertifiedDefaults.test_eq ElevenResidual283Memo.certified _ _ _ _ _ _).symm.trans ok))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g0 : ((G x0 [] ∧ (G x1 [x0] ∧ G x2 [])) ∧ (G x3 [x2] ∧ (G x4 [] ∧ G x5 [x4,x3]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c0 := ticket x0 [] g0.1.1
private def c1 := ticket x1 [c0] g0.1.2.1
private def c2 := ticket x2 [] g0.1.2.2
private def c3 := ticket x3 [c2] g0.2.1
private def c4 := ticket x4 [] g0.2.2.1
private def c5 := ticket x5 [c4,c3] g0.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g6 : ((G x6 [] ∧ (G x7 [] ∧ G x8 [x6])) ∧ (G x9 [] ∧ (G x10 [x5] ∧ G x11 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c6 := ticket x6 [] g6.1.1
private def c7 := ticket x7 [] g6.1.2.1
private def c8 := ticket x8 [c6] g6.1.2.2
private def c9 := ticket x9 [] g6.2.1
private def c10 := ticket x10 [c5] g6.2.2.1
private def c11 := ticket x11 [] g6.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g12 : ((G x12 [] ∧ (G x13 [] ∧ G x14 [x11,x12,x13])) ∧ (G x15 [] ∧ (G x16 [x15,x14] ∧ G x17 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c12 := ticket x12 [] g12.1.1
private def c13 := ticket x13 [] g12.1.2.1
private def c14 := ticket x14 [c11,c12,c13] g12.1.2.2
private def c15 := ticket x15 [] g12.2.1
private def c16 := ticket x16 [c15,c14] g12.2.2.1
private def c17 := ticket x17 [] g12.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g18 : ((G x18 [x17,x16] ∧ (G x19 [] ∧ G x20 [])) ∧ (G x21 [] ∧ (G x22 [x19,x20] ∧ G x23 [x18]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c18 := ticket x18 [c17,c16] g18.1.1
private def c19 := ticket x19 [] g18.1.2.1
private def c20 := ticket x20 [] g18.1.2.2
private def c21 := ticket x21 [] g18.2.1
private def c22 := ticket x22 [c19,c20] g18.2.2.1
private def c23 := ticket x23 [c18] g18.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g24 : ((G x24 [] ∧ (G x25 [x21] ∧ G x26 [])) ∧ (G x27 [] ∧ (G x28 [] ∧ G x29 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c24 := ticket x24 [] g24.1.1
private def c25 := ticket x25 [c21] g24.1.2.1
private def c26 := ticket x26 [] g24.1.2.2
private def c27 := ticket x27 [] g24.2.1
private def c28 := ticket x28 [] g24.2.2.1
private def c29 := ticket x29 [] g24.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g30 : ((G x30 [x29] ∧ (G x31 [x30] ∧ G x32 [])) ∧ (G x33 [] ∧ (G x34 [x32,x33] ∧ G x35 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c30 := ticket x30 [c29] g30.1.1
private def c31 := ticket x31 [c30] g30.1.2.1
private def c32 := ticket x32 [] g30.1.2.2
private def c33 := ticket x33 [] g30.2.1
private def c34 := ticket x34 [c32,c33] g30.2.2.1
private def c35 := ticket x35 [] g30.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g36 : ((G x36 [x34,x35] ∧ (G x37 [x36] ∧ G x38 [])) ∧ (G x39 [] ∧ (G x40 [x38] ∧ G x41 [x39]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c36 := ticket x36 [c34,c35] g36.1.1
private def c37 := ticket x37 [c36] g36.1.2.1
private def c38 := ticket x38 [] g36.1.2.2
private def c39 := ticket x39 [] g36.2.1
private def c40 := ticket x40 [c38] g36.2.2.1
private def c41 := ticket x41 [c39] g36.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g42 : ((G x42 [] ∧ (G x43 [x41,x40] ∧ G x44 [])) ∧ (G x45 [x42,x44,x43] ∧ (G x46 [] ∧ G x47 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c42 := ticket x42 [] g42.1.1
private def c43 := ticket x43 [c41,c40] g42.1.2.1
private def c44 := ticket x44 [] g42.1.2.2
private def c45 := ticket x45 [c42,c44,c43] g42.2.1
private def c46 := ticket x46 [] g42.2.2.1
private def c47 := ticket x47 [] g42.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g48 : ((G x48 [x47] ∧ (G x49 [] ∧ G x50 [])) ∧ (G x51 [] ∧ (G x52 [] ∧ G x53 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c48 := ticket x48 [c47] g48.1.1
private def c49 := ticket x49 [] g48.1.2.1
private def c50 := ticket x50 [] g48.1.2.2
private def c51 := ticket x51 [] g48.2.1
private def c52 := ticket x52 [] g48.2.2.1
private def c53 := ticket x53 [] g48.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g54 : ((G x54 [x53] ∧ (G x55 [x54] ∧ G x56 [x55])) ∧ (G x57 [x52] ∧ (G x58 [x56,x57] ∧ G x59 [x51,x50]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c54 := ticket x54 [c53] g54.1.1
private def c55 := ticket x55 [c54] g54.1.2.1
private def c56 := ticket x56 [c55] g54.1.2.2
private def c57 := ticket x57 [c52] g54.2.1
private def c58 := ticket x58 [c56,c57] g54.2.2.1
private def c59 := ticket x59 [c51,c50] g54.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g60 : ((G x60 [] ∧ (G x61 [] ∧ G x62 [x61])) ∧ (G x63 [x46] ∧ (G x64 [x60,x58,x59] ∧ G x65 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c60 := ticket x60 [] g60.1.1
private def c61 := ticket x61 [] g60.1.2.1
private def c62 := ticket x62 [c61] g60.1.2.2
private def c63 := ticket x63 [c46] g60.2.1
private def c64 := ticket x64 [c60,c58,c59] g60.2.2.1
private def c65 := ticket x65 [] g60.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g66 : ((G x66 [x65] ∧ (G x67 [] ∧ G x68 [])) ∧ (G x69 [x68] ∧ (G x70 [x66] ∧ G x71 [x69,x67,x70]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c66 := ticket x66 [c65] g66.1.1
private def c67 := ticket x67 [] g66.1.2.1
private def c68 := ticket x68 [] g66.1.2.2
private def c69 := ticket x69 [c68] g66.2.1
private def c70 := ticket x70 [c66] g66.2.2.1
private def c71 := ticket x71 [c69,c67,c70] g66.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g72 : ((G x72 [] ∧ (G x73 [x71] ∧ G x74 [])) ∧ (G x75 [x74] ∧ (G x76 [x75] ∧ G x77 [x76]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c72 := ticket x72 [] g72.1.1
private def c73 := ticket x73 [c71] g72.1.2.1
private def c74 := ticket x74 [] g72.1.2.2
private def c75 := ticket x75 [c74] g72.2.1
private def c76 := ticket x76 [c75] g72.2.2.1
private def c77 := ticket x77 [c76] g72.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g78 : ((G x78 [x77] ∧ (G x79 [] ∧ G x80 [x79])) ∧ (G x81 [] ∧ (G x82 [x80,x81] ∧ G x83 [x62,x64,x49,x48,x63]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c78 := ticket x78 [c77] g78.1.1
private def c79 := ticket x79 [] g78.1.2.1
private def c80 := ticket x80 [c79] g78.1.2.2
private def c81 := ticket x81 [] g78.2.1
private def c82 := ticket x82 [c80,c81] g78.2.2.1
private def c83 := ticket x83 [c62,c64,c49,c48,c63] g78.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g84 : ((G x84 [x73,x72] ∧ (G x85 [x45] ∧ G x86 [])) ∧ (G x87 [x8,x7,x9,x10] ∧ (G x88 [x82,x78,x84,x83,x85,x86] ∧ G x89 [x28,x25,x22,x26,x24,x27,x23]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c84 := ticket x84 [c73,c72] g84.1.1
private def c85 := ticket x85 [c45] g84.1.2.1
private def c86 := ticket x86 [] g84.1.2.2
private def c87 := ticket x87 [c8,c7,c9,c10] g84.2.1
private def c88 := ticket x88 [c82,c78,c84,c83,c85,c86] g84.2.2.1
private def c89 := ticket x89 [c28,c25,c22,c26,c24,c27,c23] g84.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g90 : ((G x90 [x1] ∧ (G x91 [] ∧ G x92 [x31])) ∧ (G x93 [x91,x88,x37,x92,x89,x87,x90] ∧ (G x94 [] ∧ G x95 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c90 := ticket x90 [c1] g90.1.1
private def c91 := ticket x91 [] g90.1.2.1
private def c92 := ticket x92 [c31] g90.1.2.2
private def c93 := ticket x93 [c91,c88,c37,c92,c89,c87,c90] g90.2.1
private def c94 := ticket x94 [] g90.2.2.1
private def c95 := ticket x95 [] g90.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g96 : ((G x96 [] ∧ (G x97 [] ∧ G x98 [x97])) ∧ (G x99 [] ∧ (G x100 [] ∧ G x101 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c96 := ticket x96 [] g96.1.1
private def c97 := ticket x97 [] g96.1.2.1
private def c98 := ticket x98 [c97] g96.1.2.2
private def c99 := ticket x99 [] g96.2.1
private def c100 := ticket x100 [] g96.2.2.1
private def c101 := ticket x101 [] g96.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g102 : ((G x102 [x98,x99,x100,x101] ∧ (G x103 [] ∧ G x104 [x103])) ∧ (G x105 [] ∧ (G x106 [x104] ∧ G x107 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c102 := ticket x102 [c98,c99,c100,c101] g102.1.1
private def c103 := ticket x103 [] g102.1.2.1
private def c104 := ticket x104 [c103] g102.1.2.2
private def c105 := ticket x105 [] g102.2.1
private def c106 := ticket x106 [c104] g102.2.2.1
private def c107 := ticket x107 [] g102.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g108 : ((G x108 [] ∧ (G x109 [x107,x106,x105] ∧ G x110 [])) ∧ (G x111 [] ∧ (G x112 [] ∧ G x113 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c108 := ticket x108 [] g108.1.1
private def c109 := ticket x109 [c107,c106,c105] g108.1.2.1
private def c110 := ticket x110 [] g108.1.2.2
private def c111 := ticket x111 [] g108.2.1
private def c112 := ticket x112 [] g108.2.2.1
private def c113 := ticket x113 [] g108.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g114 : ((G x114 [] ∧ (G x115 [] ∧ G x116 [x112,x113])) ∧ (G x117 [] ∧ (G x118 [x114,x116,x115] ∧ G x119 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c114 := ticket x114 [] g114.1.1
private def c115 := ticket x115 [] g114.1.2.1
private def c116 := ticket x116 [c112,c113] g114.1.2.2
private def c117 := ticket x117 [] g114.2.1
private def c118 := ticket x118 [c114,c116,c115] g114.2.2.1
private def c119 := ticket x119 [] g114.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g120 : ((G x120 [x118,x117] ∧ (G x121 [] ∧ G x122 [])) ∧ (G x123 [x122] ∧ (G x124 [x123] ∧ G x125 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c120 := ticket x120 [c118,c117] g120.1.1
private def c121 := ticket x121 [] g120.1.2.1
private def c122 := ticket x122 [] g120.1.2.2
private def c123 := ticket x123 [c122] g120.2.1
private def c124 := ticket x124 [c123] g120.2.2.1
private def c125 := ticket x125 [] g120.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g126 : ((G x126 [] ∧ (G x127 [x125] ∧ G x128 [])) ∧ (G x129 [] ∧ (G x130 [x129] ∧ G x131 [x128]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c126 := ticket x126 [] g126.1.1
private def c127 := ticket x127 [c125] g126.1.2.1
private def c128 := ticket x128 [] g126.1.2.2
private def c129 := ticket x129 [] g126.2.1
private def c130 := ticket x130 [c129] g126.2.2.1
private def c131 := ticket x131 [c128] g126.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g132 : ((G x132 [x130,x131] ∧ (G x133 [x132] ∧ G x134 [x133,x127,x126])) ∧ (G x135 [x119,x121,x120] ∧ (G x136 [x134,x124] ∧ G x137 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c132 := ticket x132 [c130,c131] g132.1.1
private def c133 := ticket x133 [c132] g132.1.2.1
private def c134 := ticket x134 [c133,c127,c126] g132.1.2.2
private def c135 := ticket x135 [c119,c121,c120] g132.2.1
private def c136 := ticket x136 [c134,c124] g132.2.2.1
private def c137 := ticket x137 [] g132.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g138 : ((G x138 [] ∧ (G x139 [x138,x137] ∧ G x140 [])) ∧ (G x141 [] ∧ (G x142 [x141] ∧ G x143 [x142]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c138 := ticket x138 [] g138.1.1
private def c139 := ticket x139 [c138,c137] g138.1.2.1
private def c140 := ticket x140 [] g138.1.2.2
private def c141 := ticket x141 [] g138.2.1
private def c142 := ticket x142 [c141] g138.2.2.1
private def c143 := ticket x143 [c142] g138.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g144 : ((G x144 [x143] ∧ (G x145 [] ∧ G x146 [x144])) ∧ (G x147 [x146,x145] ∧ (G x148 [x147,x140] ∧ G x149 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c144 := ticket x144 [c143] g144.1.1
private def c145 := ticket x145 [] g144.1.2.1
private def c146 := ticket x146 [c144] g144.1.2.2
private def c147 := ticket x147 [c146,c145] g144.2.1
private def c148 := ticket x148 [c147,c140] g144.2.2.1
private def c149 := ticket x149 [] g144.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g150 : ((G x150 [x149] ∧ (G x151 [] ∧ G x152 [])) ∧ (G x153 [x152] ∧ (G x154 [] ∧ G x155 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c150 := ticket x150 [c149] g150.1.1
private def c151 := ticket x151 [] g150.1.2.1
private def c152 := ticket x152 [] g150.1.2.2
private def c153 := ticket x153 [c152] g150.2.1
private def c154 := ticket x154 [] g150.2.2.1
private def c155 := ticket x155 [] g150.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g156 : ((G x156 [] ∧ (G x157 [x153] ∧ G x158 [x139,x136,x135])) ∧ (G x159 [x150,x151] ∧ (G x160 [x154,x155,x156,x157] ∧ G x161 [x110,x111]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c156 := ticket x156 [] g156.1.1
private def c157 := ticket x157 [c153] g156.1.2.1
private def c158 := ticket x158 [c139,c136,c135] g156.1.2.2
private def c159 := ticket x159 [c150,c151] g156.2.1
private def c160 := ticket x160 [c154,c155,c156,c157] g156.2.2.1
private def c161 := ticket x161 [c110,c111] g156.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g162 : ((G x162 [] ∧ (G x163 [] ∧ G x164 [])) ∧ (G x165 [x164] ∧ (G x166 [x165,x163] ∧ G x167 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c162 := ticket x162 [] g162.1.1
private def c163 := ticket x163 [] g162.1.2.1
private def c164 := ticket x164 [] g162.1.2.2
private def c165 := ticket x165 [c164] g162.2.1
private def c166 := ticket x166 [c165,c163] g162.2.2.1
private def c167 := ticket x167 [] g162.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g168 : ((G x168 [] ∧ (G x169 [] ∧ G x170 [x169])) ∧ (G x171 [] ∧ (G x172 [] ∧ G x173 [x171,x170,x172]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c168 := ticket x168 [] g168.1.1
private def c169 := ticket x169 [] g168.1.2.1
private def c170 := ticket x170 [c169] g168.1.2.2
private def c171 := ticket x171 [] g168.2.1
private def c172 := ticket x172 [] g168.2.2.1
private def c173 := ticket x173 [c171,c170,c172] g168.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g174 : ((G x174 [x168] ∧ (G x175 [] ∧ G x176 [])) ∧ (G x177 [x175,x173,x174,x176] ∧ (G x178 [] ∧ G x179 [x178]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c174 := ticket x174 [c168] g174.1.1
private def c175 := ticket x175 [] g174.1.2.1
private def c176 := ticket x176 [] g174.1.2.2
private def c177 := ticket x177 [c175,c173,c174,c176] g174.2.1
private def c178 := ticket x178 [] g174.2.2.1
private def c179 := ticket x179 [c178] g174.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g180 : ((G x180 [] ∧ (G x181 [x177] ∧ G x182 [x180,x179])) ∧ (G x183 [] ∧ (G x184 [] ∧ G x185 [x182,x183,x181,x184]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c180 := ticket x180 [] g180.1.1
private def c181 := ticket x181 [c177] g180.1.2.1
private def c182 := ticket x182 [c180,c179] g180.1.2.2
private def c183 := ticket x183 [] g180.2.1
private def c184 := ticket x184 [] g180.2.2.1
private def c185 := ticket x185 [c182,c183,c181,c184] g180.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g186 : ((G x186 [] ∧ (G x187 [x186,x185] ∧ G x188 [])) ∧ (G x189 [] ∧ (G x190 [x188] ∧ G x191 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c186 := ticket x186 [] g186.1.1
private def c187 := ticket x187 [c186,c185] g186.1.2.1
private def c188 := ticket x188 [] g186.1.2.2
private def c189 := ticket x189 [] g186.2.1
private def c190 := ticket x190 [c188] g186.2.2.1
private def c191 := ticket x191 [] g186.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g192 : ((G x192 [x189,x190] ∧ (G x193 [] ∧ G x194 [])) ∧ (G x195 [x191,x192,x193] ∧ (G x196 [] ∧ G x197 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c192 := ticket x192 [c189,c190] g192.1.1
private def c193 := ticket x193 [] g192.1.2.1
private def c194 := ticket x194 [] g192.1.2.2
private def c195 := ticket x195 [c191,c192,c193] g192.2.1
private def c196 := ticket x196 [] g192.2.2.1
private def c197 := ticket x197 [] g192.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g198 : ((G x198 [x196,x197] ∧ (G x199 [x198] ∧ G x200 [])) ∧ (G x201 [x199,x200] ∧ (G x202 [x201] ∧ G x203 [x167]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c198 := ticket x198 [c196,c197] g198.1.1
private def c199 := ticket x199 [c198] g198.1.2.1
private def c200 := ticket x200 [] g198.1.2.2
private def c201 := ticket x201 [c199,c200] g198.2.1
private def c202 := ticket x202 [c201] g198.2.2.1
private def c203 := ticket x203 [c167] g198.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g204 : ((G x204 [] ∧ (G x205 [x204] ∧ G x206 [x205])) ∧ (G x207 [] ∧ (G x208 [] ∧ G x209 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c204 := ticket x204 [] g204.1.1
private def c205 := ticket x205 [c204] g204.1.2.1
private def c206 := ticket x206 [c205] g204.1.2.2
private def c207 := ticket x207 [] g204.2.1
private def c208 := ticket x208 [] g204.2.2.1
private def c209 := ticket x209 [] g204.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g210 : ((G x210 [x207,x206,x208] ∧ (G x211 [] ∧ G x212 [])) ∧ (G x213 [x212,x211] ∧ (G x214 [] ∧ G x215 [x213]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c210 := ticket x210 [c207,c206,c208] g210.1.1
private def c211 := ticket x211 [] g210.1.2.1
private def c212 := ticket x212 [] g210.1.2.2
private def c213 := ticket x213 [c212,c211] g210.2.1
private def c214 := ticket x214 [] g210.2.2.1
private def c215 := ticket x215 [c213] g210.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g216 : ((G x216 [x215,x214] ∧ (G x217 [] ∧ G x218 [])) ∧ (G x219 [x216,x217] ∧ (G x220 [] ∧ G x221 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c216 := ticket x216 [c215,c214] g216.1.1
private def c217 := ticket x217 [] g216.1.2.1
private def c218 := ticket x218 [] g216.1.2.2
private def c219 := ticket x219 [c216,c217] g216.2.1
private def c220 := ticket x220 [] g216.2.2.1
private def c221 := ticket x221 [] g216.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g222 : ((G x222 [] ∧ (G x223 [] ∧ G x224 [x223])) ∧ (G x225 [x222,x221] ∧ (G x226 [] ∧ G x227 [x226]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c222 := ticket x222 [] g222.1.1
private def c223 := ticket x223 [] g222.1.2.1
private def c224 := ticket x224 [c223] g222.1.2.2
private def c225 := ticket x225 [c222,c221] g222.2.1
private def c226 := ticket x226 [] g222.2.2.1
private def c227 := ticket x227 [c226] g222.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g228 : ((G x228 [x227] ∧ (G x229 [x228,x224,x225] ∧ G x230 [x219,x209,x210,x220,x218])) ∧ (G x231 [x229] ∧ (G x232 [] ∧ G x233 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c228 := ticket x228 [c227] g228.1.1
private def c229 := ticket x229 [c228,c224,c225] g228.1.2.1
private def c230 := ticket x230 [c219,c209,c210,c220,c218] g228.1.2.2
private def c231 := ticket x231 [c229] g228.2.1
private def c232 := ticket x232 [] g228.2.2.1
private def c233 := ticket x233 [] g228.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g234 : ((G x234 [] ∧ (G x235 [] ∧ G x236 [])) ∧ (G x237 [] ∧ (G x238 [x237] ∧ G x239 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c234 := ticket x234 [] g234.1.1
private def c235 := ticket x235 [] g234.1.2.1
private def c236 := ticket x236 [] g234.1.2.2
private def c237 := ticket x237 [] g234.2.1
private def c238 := ticket x238 [c237] g234.2.2.1
private def c239 := ticket x239 [] g234.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g240 : ((G x240 [x239] ∧ (G x241 [] ∧ G x242 [x238,x236])) ∧ (G x243 [x235] ∧ (G x244 [x234,x233] ∧ G x245 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c240 := ticket x240 [c239] g240.1.1
private def c241 := ticket x241 [] g240.1.2.1
private def c242 := ticket x242 [c238,c236] g240.1.2.2
private def c243 := ticket x243 [c235] g240.2.1
private def c244 := ticket x244 [c234,c233] g240.2.2.1
private def c245 := ticket x245 [] g240.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g246 : ((G x246 [] ∧ (G x247 [] ∧ G x248 [])) ∧ (G x249 [x248] ∧ (G x250 [] ∧ G x251 [x250]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c246 := ticket x246 [] g246.1.1
private def c247 := ticket x247 [] g246.1.2.1
private def c248 := ticket x248 [] g246.1.2.2
private def c249 := ticket x249 [c248] g246.2.1
private def c250 := ticket x250 [] g246.2.2.1
private def c251 := ticket x251 [c250] g246.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g252 : ((G x252 [x251] ∧ (G x253 [x252,x249] ∧ G x254 [])) ∧ (G x255 [x253,x254] ∧ (G x256 [] ∧ G x257 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c252 := ticket x252 [c251] g252.1.1
private def c253 := ticket x253 [c252,c249] g252.1.2.1
private def c254 := ticket x254 [] g252.1.2.2
private def c255 := ticket x255 [c253,c254] g252.2.1
private def c256 := ticket x256 [] g252.2.2.1
private def c257 := ticket x257 [] g252.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g258 : ((G x258 [x255,x247] ∧ (G x259 [] ∧ G x260 [])) ∧ (G x261 [] ∧ (G x262 [x259,x260,x261] ∧ G x263 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c258 := ticket x258 [c255,c247] g258.1.1
private def c259 := ticket x259 [] g258.1.2.1
private def c260 := ticket x260 [] g258.1.2.2
private def c261 := ticket x261 [] g258.2.1
private def c262 := ticket x262 [c259,c260,c261] g258.2.2.1
private def c263 := ticket x263 [] g258.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g264 : ((G x264 [] ∧ (G x265 [] ∧ G x266 [])) ∧ (G x267 [x266,x264,x265] ∧ (G x268 [x263] ∧ G x269 [x267]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c264 := ticket x264 [] g264.1.1
private def c265 := ticket x265 [] g264.1.2.1
private def c266 := ticket x266 [] g264.1.2.2
private def c267 := ticket x267 [c266,c264,c265] g264.2.1
private def c268 := ticket x268 [c263] g264.2.2.1
private def c269 := ticket x269 [c267] g264.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g270 : ((G x270 [x269,x268] ∧ (G x271 [] ∧ G x272 [])) ∧ (G x273 [x272] ∧ (G x274 [x273] ∧ G x275 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c270 := ticket x270 [c269,c268] g270.1.1
private def c271 := ticket x271 [] g270.1.2.1
private def c272 := ticket x272 [] g270.1.2.2
private def c273 := ticket x273 [c272] g270.2.1
private def c274 := ticket x274 [c273] g270.2.2.1
private def c275 := ticket x275 [] g270.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g276 : ((G x276 [x275] ∧ (G x277 [] ∧ G x278 [])) ∧ (G x279 [] ∧ (G x280 [] ∧ G x281 [x280]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c276 := ticket x276 [c275] g276.1.1
private def c277 := ticket x277 [] g276.1.2.1
private def c278 := ticket x278 [] g276.1.2.2
private def c279 := ticket x279 [] g276.2.1
private def c280 := ticket x280 [] g276.2.2.1
private def c281 := ticket x281 [c280] g276.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g282 : ((G x282 [x281,x279] ∧ (G x283 [] ∧ G x284 [x277,x278])) ∧ (G x285 [] ∧ (G x286 [] ∧ G x287 [x286,x285]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c282 := ticket x282 [c281,c279] g282.1.1
private def c283 := ticket x283 [] g282.1.2.1
private def c284 := ticket x284 [c277,c278] g282.1.2.2
private def c285 := ticket x285 [] g282.2.1
private def c286 := ticket x286 [] g282.2.2.1
private def c287 := ticket x287 [c286,c285] g282.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g288 : ((G x288 [x276] ∧ (G x289 [x282,x283,x284] ∧ G x290 [])) ∧ (G x291 [] ∧ (G x292 [x287,x290,x289,x288,x291] ∧ G x293 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c288 := ticket x288 [c276] g288.1.1
private def c289 := ticket x289 [c282,c283,c284] g288.1.2.1
private def c290 := ticket x290 [] g288.1.2.2
private def c291 := ticket x291 [] g288.2.1
private def c292 := ticket x292 [c287,c290,c289,c288,c291] g288.2.2.1
private def c293 := ticket x293 [] g288.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g294 : ((G x294 [x245,x246] ∧ (G x295 [x271,x270,x262] ∧ G x296 [])) ∧ (G x297 [x292] ∧ (G x298 [x293,x297,x274,x295,x296,x257,x258,x256,x294] ∧ G x299 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c294 := ticket x294 [c245,c246] g294.1.1
private def c295 := ticket x295 [c271,c270,c262] g294.1.2.1
private def c296 := ticket x296 [] g294.1.2.2
private def c297 := ticket x297 [c292] g294.2.1
private def c298 := ticket x298 [c293,c297,c274,c295,c296,c257,c258,c256,c294] g294.2.2.1
private def c299 := ticket x299 [] g294.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g300 : ((G x300 [] ∧ (G x301 [x299] ∧ G x302 [])) ∧ (G x303 [] ∧ (G x304 [] ∧ G x305 [x304,x303,x302]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c300 := ticket x300 [] g300.1.1
private def c301 := ticket x301 [c299] g300.1.2.1
private def c302 := ticket x302 [] g300.1.2.2
private def c303 := ticket x303 [] g300.2.1
private def c304 := ticket x304 [] g300.2.2.1
private def c305 := ticket x305 [c304,c303,c302] g300.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g306 : ((G x306 [] ∧ (G x307 [] ∧ G x308 [x306,x307])) ∧ (G x309 [x308] ∧ (G x310 [] ∧ G x311 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c306 := ticket x306 [] g306.1.1
private def c307 := ticket x307 [] g306.1.2.1
private def c308 := ticket x308 [c306,c307] g306.1.2.2
private def c309 := ticket x309 [c308] g306.2.1
private def c310 := ticket x310 [] g306.2.2.1
private def c311 := ticket x311 [] g306.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g312 : ((G x312 [] ∧ (G x313 [x312,x310,x311] ∧ G x314 [x313])) ∧ (G x315 [x309] ∧ (G x316 [x314] ∧ G x317 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c312 := ticket x312 [] g312.1.1
private def c313 := ticket x313 [c312,c310,c311] g312.1.2.1
private def c314 := ticket x314 [c313] g312.1.2.2
private def c315 := ticket x315 [c309] g312.2.1
private def c316 := ticket x316 [c314] g312.2.2.1
private def c317 := ticket x317 [] g312.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g318 : ((G x318 [x317,x316,x315] ∧ (G x319 [] ∧ G x320 [x319])) ∧ (G x321 [x320,x318,x305] ∧ (G x322 [x300,x301] ∧ G x323 [x298]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c318 := ticket x318 [c317,c316,c315] g318.1.1
private def c319 := ticket x319 [] g318.1.2.1
private def c320 := ticket x320 [c319] g318.1.2.2
private def c321 := ticket x321 [c320,c318,c305] g318.2.1
private def c322 := ticket x322 [c300,c301] g318.2.2.1
private def c323 := ticket x323 [c298] g318.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g324 : ((G x324 [x321,x322] ∧ (G x325 [] ∧ G x326 [])) ∧ (G x327 [] ∧ (G x328 [x327] ∧ G x329 [x328]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c324 := ticket x324 [c321,c322] g324.1.1
private def c325 := ticket x325 [] g324.1.2.1
private def c326 := ticket x326 [] g324.1.2.2
private def c327 := ticket x327 [] g324.2.1
private def c328 := ticket x328 [c327] g324.2.2.1
private def c329 := ticket x329 [c328] g324.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g330 : ((G x330 [x324,x323,x240,x241,x242,x243,x244] ∧ (G x331 [x95,x96,x93,x94] ∧ G x332 [x109,x108])) ∧ (G x333 [x160,x159,x148,x158,x161,x162] ∧ (G x334 [x329,x326,x325,x330] ∧ G x335 [x232,x231,x230]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c330 := ticket x330 [c324,c323,c240,c241,c242,c243,c244] g330.1.1
private def c331 := ticket x331 [c95,c96,c93,c94] g330.1.2.1
private def c332 := ticket x332 [c109,c108] g330.1.2.2
private def c333 := ticket x333 [c160,c159,c148,c158,c161,c162] g330.2.1
private def c334 := ticket x334 [c329,c326,c325,c330] g330.2.2.1
private def c335 := ticket x335 [c232,c231,c230] g330.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g336 : ((G x336 [x202,x195,x194,x187,x203] ∧ (G x337 [] ∧ G x338 [x337])) ∧ (G x339 [] ∧ (G x340 [] ∧ G x341 [x339]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c336 := ticket x336 [c202,c195,c194,c187,c203] g336.1.1
private def c337 := ticket x337 [] g336.1.2.1
private def c338 := ticket x338 [c337] g336.1.2.2
private def c339 := ticket x339 [] g336.2.1
private def c340 := ticket x340 [] g336.2.2.1
private def c341 := ticket x341 [c339] g336.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g342 : ((G x342 [] ∧ (G x343 [x342] ∧ G x344 [])) ∧ (G x345 [x343,x344] ∧ (G x346 [] ∧ G x347 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c342 := ticket x342 [] g342.1.1
private def c343 := ticket x343 [c342] g342.1.2.1
private def c344 := ticket x344 [] g342.1.2.2
private def c345 := ticket x345 [c343,c344] g342.2.1
private def c346 := ticket x346 [] g342.2.2.1
private def c347 := ticket x347 [] g342.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g348 : ((G x348 [x346] ∧ (G x349 [] ∧ G x350 [x349])) ∧ (G x351 [] ∧ (G x352 [x351] ∧ G x353 [x352]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c348 := ticket x348 [c346] g348.1.1
private def c349 := ticket x349 [] g348.1.2.1
private def c350 := ticket x350 [c349] g348.1.2.2
private def c351 := ticket x351 [] g348.2.1
private def c352 := ticket x352 [c351] g348.2.2.1
private def c353 := ticket x353 [c352] g348.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g354 : ((G x354 [] ∧ (G x355 [x353,x354] ∧ G x356 [])) ∧ (G x357 [] ∧ (G x358 [x356] ∧ G x359 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c354 := ticket x354 [] g354.1.1
private def c355 := ticket x355 [c353,c354] g354.1.2.1
private def c356 := ticket x356 [] g354.1.2.2
private def c357 := ticket x357 [] g354.2.1
private def c358 := ticket x358 [c356] g354.2.2.1
private def c359 := ticket x359 [] g354.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g360 : ((G x360 [x357,x358] ∧ (G x361 [x359,x360] ∧ G x362 [])) ∧ (G x363 [] ∧ (G x364 [x362,x361,x363] ∧ G x365 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c360 := ticket x360 [c357,c358] g360.1.1
private def c361 := ticket x361 [c359,c360] g360.1.2.1
private def c362 := ticket x362 [] g360.1.2.2
private def c363 := ticket x363 [] g360.2.1
private def c364 := ticket x364 [c362,c361,c363] g360.2.2.1
private def c365 := ticket x365 [] g360.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g366 : ((G x366 [x365] ∧ (G x367 [] ∧ G x368 [])) ∧ (G x369 [x367,x366] ∧ (G x370 [x368] ∧ G x371 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c366 := ticket x366 [c365] g366.1.1
private def c367 := ticket x367 [] g366.1.2.1
private def c368 := ticket x368 [] g366.1.2.2
private def c369 := ticket x369 [c367,c366] g366.2.1
private def c370 := ticket x370 [c368] g366.2.2.1
private def c371 := ticket x371 [] g366.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g372 : ((G x372 [] ∧ (G x373 [x370,x371,x369] ∧ G x374 [x373,x372])) ∧ (G x375 [] ∧ (G x376 [] ∧ G x377 [x375]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c372 := ticket x372 [] g372.1.1
private def c373 := ticket x373 [c370,c371,c369] g372.1.2.1
private def c374 := ticket x374 [c373,c372] g372.1.2.2
private def c375 := ticket x375 [] g372.2.1
private def c376 := ticket x376 [] g372.2.2.1
private def c377 := ticket x377 [c375] g372.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g378 : ((G x378 [] ∧ (G x379 [x378,x376,x377] ∧ G x380 [x379])) ∧ (G x381 [] ∧ (G x382 [x374] ∧ G x383 [x380,x381,x382]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c378 := ticket x378 [] g378.1.1
private def c379 := ticket x379 [c378,c376,c377] g378.1.2.1
private def c380 := ticket x380 [c379] g378.1.2.2
private def c381 := ticket x381 [] g378.2.1
private def c382 := ticket x382 [c374] g378.2.2.1
private def c383 := ticket x383 [c380,c381,c382] g378.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g384 : ((G x384 [] ∧ (G x385 [] ∧ G x386 [])) ∧ (G x387 [x386] ∧ (G x388 [] ∧ G x389 [x385]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c384 := ticket x384 [] g384.1.1
private def c385 := ticket x385 [] g384.1.2.1
private def c386 := ticket x386 [] g384.1.2.2
private def c387 := ticket x387 [c386] g384.2.1
private def c388 := ticket x388 [] g384.2.2.1
private def c389 := ticket x389 [c385] g384.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g390 : ((G x390 [] ∧ (G x391 [] ∧ G x392 [x391])) ∧ (G x393 [x390] ∧ (G x394 [x387,x388,x389] ∧ G x395 [x392,x393,x394,x384]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c390 := ticket x390 [] g390.1.1
private def c391 := ticket x391 [] g390.1.2.1
private def c392 := ticket x392 [c391] g390.1.2.2
private def c393 := ticket x393 [c390] g390.2.1
private def c394 := ticket x394 [c387,c388,c389] g390.2.2.1
private def c395 := ticket x395 [c392,c393,c394,c384] g390.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g396 : ((G x396 [] ∧ (G x397 [x383,x364] ∧ G x398 [x355])) ∧ (G x399 [x350] ∧ (G x400 [x348,x347,x345] ∧ G x401 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c396 := ticket x396 [] g396.1.1
private def c397 := ticket x397 [c383,c364] g396.1.2.1
private def c398 := ticket x398 [c355] g396.1.2.2
private def c399 := ticket x399 [c350] g396.2.1
private def c400 := ticket x400 [c348,c347,c345] g396.2.2.1
private def c401 := ticket x401 [] g396.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g402 : ((G x402 [] ∧ (G x403 [x402,x401] ∧ G x404 [])) ∧ (G x405 [] ∧ (G x406 [] ∧ G x407 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c402 := ticket x402 [] g402.1.1
private def c403 := ticket x403 [c402,c401] g402.1.2.1
private def c404 := ticket x404 [] g402.1.2.2
private def c405 := ticket x405 [] g402.2.1
private def c406 := ticket x406 [] g402.2.2.1
private def c407 := ticket x407 [] g402.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g408 : ((G x408 [x407] ∧ (G x409 [] ∧ G x410 [x409])) ∧ (G x411 [] ∧ (G x412 [x410] ∧ G x413 [x411]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c408 := ticket x408 [c407] g408.1.1
private def c409 := ticket x409 [] g408.1.2.1
private def c410 := ticket x410 [c409] g408.1.2.2
private def c411 := ticket x411 [] g408.2.1
private def c412 := ticket x412 [c410] g408.2.2.1
private def c413 := ticket x413 [c411] g408.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g414 : ((G x414 [x413,x412] ∧ (G x415 [x414] ∧ G x416 [x415])) ∧ (G x417 [x416,x408] ∧ (G x418 [x406] ∧ G x419 [x405]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c414 := ticket x414 [c413,c412] g414.1.1
private def c415 := ticket x415 [c414] g414.1.2.1
private def c416 := ticket x416 [c415] g414.1.2.2
private def c417 := ticket x417 [c416,c408] g414.2.1
private def c418 := ticket x418 [c406] g414.2.2.1
private def c419 := ticket x419 [c405] g414.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g420 : ((G x420 [x404,x403] ∧ (G x421 [x417,x418,x419] ∧ G x422 [])) ∧ (G x423 [x421,x420] ∧ (G x424 [x334,x335,x336,x166,x333,x332,x102,x331] ∧ G x425 [x340,x341,x338]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c420 := ticket x420 [c404,c403] g420.1.1
private def c421 := ticket x421 [c417,c418,c419] g420.1.2.1
private def c422 := ticket x422 [] g420.1.2.2
private def c423 := ticket x423 [c421,c420] g420.2.1
private def c424 := ticket x424 [c334,c335,c336,c166,c333,c332,c102,c331] g420.2.2.1
private def c425 := ticket x425 [c340,c341,c338] g420.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g426 : (G x426 [x395,x396,x397,x398,x399,x400] ∧ G x427 [x423,x422,x426,x425,x424]) := ⟨(by decide +kernel),(by decide +kernel)⟩
private def c426 := ticket x426 [c395,c396,c397,c398,c399,c400] g426.1
private def c427 := ticket x427 [c423,c422,c426,c425,c424] g426.2
theorem dead71 : Closed true (80,⟨[23,31,37,71],[1,1],4332366963,33,72⟩) := c427.property
end OMA.ElevenResidual283Trees

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.ElevenPair71.finish OMA.ElevenResidual283Trees.dead71
