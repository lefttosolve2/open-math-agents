import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1

/- Adapted finite-search lemmas from main, proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H2.R1.H1.lean (Apache-2.0). -/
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
      let r := modPow m a fuel (e/16)
      (r^16*(a^(e%16))) % m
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
    · have hh : e/16 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/16)
      have hr : r ≡ a^(e/16) [MOD m] := ih (e/16) hh
      simp only [modPow,if_neg he0]
      change (r^16*a^(e%16))%m ≡ a^e [MOD m]
      calc
        _ ≡ r^16*a^(e%16) [MOD m] := by simp [Nat.ModEq]
        _ ≡ (a^(e/16))^16*a^(e%16) [MOD m] := (hr.pow 16).mul (Nat.ModEq.refl _)
        _ = a^e := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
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

theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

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

def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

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

namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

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

def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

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
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def vals (d m : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j => if m.testBit j then (2^j*d-1)::vals d m n (j+1) else vals d m n (j+1)
private def R (d m : Nat) (l r : Cache) : Cache :=
  .node d (2^m.log2*d-2) (vals d m (m.log2-1) 1) l r
private def L (d m : Nat) : Cache := R d m .nil .nil
private def rt0 : Cache := (R 23799 33562664 (.node 16381 36022199949197310 [33548287] (.node 13707 941937867620350 [219311,438623,112287743,459930599423,919861198847,3679444795391,58871116726271] (R 11901 549764204546 (L 11811 20972096) (R 11903 8657043712 .nil (R 13389 137602 .nil (L 13577 1048832)))) (R 13809 2148022818 .nil (L 15111 67110436))) (R 18429 538443906 (R 18273 17465181204 (R 17851 1179680 (L 17103 5248) .nil) .nil) (R 21023 537133120 (R 18541 75670144 .nil (R 20147 1048592 .nil (L 20367 16384))) (R 23619 67184642 (L 22807 1056770) .nil)))) (.node 24571 6916121652757528574 [49141,786271,206116487167,844253131440127] (L 23801 8589950980) (.node 26473 454802676908030 [54216703] (.node 24573 6754574807334910 [196583,1610416127,412266528767,1688643701833727] .nil (R 25667 2118676 (L 25659 1214464) .nil)) (R 26493 132252 .nil (L 26777 33792)))))
private def rt1 : Cache := (.node 9343 10272737138311166 [306151423] (.node 8191 288195191779622910 [16381,262111,1048447,1125762467889151,18012199486226431] (.node 6143 211071872794622 [24571,1572607,25161727,100646911] (.node 6091 418570332798974 [194911,12474367,3193438207,51095011327,3270080724991] (R 5037 4399187362308 .nil (L 5701 16416)) .nil) (.node 7933 17035987779582 [63463,1015423] (R 6789 35663882 (L 6417 81988) (L 7873 68719478792)) .nil)) (.node 9271 318549134409726 [18541,74167,303792127,19909320900607] (R 8831 138512957508 (R 8763 272649236 (L 8553 12582916) .nil) (L 9137 8458320)) .nil)) rt0)
private def rt2 : Cache := (.node 4603 5061052022652926 [] (.node 1151 10367286342206881790 [4603,1178623] (.node 127 571957152676052990 [4261412863] (.node 93 6390911336446 [743,1487,11903,95231,3047423,24379391,48758783,1560281087,12482248703] .nil .nil) (.node 381 837827860365310 [761,1523,48767,195071,780287,49938431,799014911,51136954367] (.node 219 30821509949816830 [28031] (.node 207 14224931684350 [827,105983,847871,27131903,217055231,434110463] .nil .nil) (L 279 536875026)) (.node 657 1444758278897662 [21023,672767,43057151,352724189183,705448378367,45148696215551] .nil (.node 713 6124623364094 [2851,45631,730111,186908671] .nil .nil)))) (R 2851 33554442 (.node 1523 837278104551422 [6091,24952831,25551699967] .nil (.node 1679 29537280368574462 [26863,429823,1760559103,450703130623,7211250089983] .nil (.node 2263 155512175853566 [] (L 2139 537919776) .nil))) (.node 3937 1082194319638526 [7873,32251903] (.node 2921 200729591545854 [2991103] .nil (.node 3453 474576706338814 [14143487,14482931711,57931726847,3707630518271] .nil .nil)) (.node 3967 17447050509549566 [7933,126943,2031103,519962623] .nil (R 4569 436210186 (L 4463 50352196) .nil))))) rt1)
private def rt3 : Cache := (.node 73 5260204364768739326 [9343,149503,38273023] (.node 1 18446744073709551614 [1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951] .nil (.node 23 103582791429521406 [367,1471,94207,1618481116086271] (.node 3 432345564227567614 [5,11,23,47,191,383,6143,786431,51539607551,824633720831,26388279066623,108086391056891903] .nil (.node 9 40532396646334462 [17,71,1151,73727,294911,18874367,79164837199871] .nil .nil)) (.node 31 1090715534753790 [61,991,3967,63487,253951,260046847,266287972351,1065151889407,4260607557631] .nil (.node 69 19421773393035262 [137,1103,2207,8831,35327,141311,565247,9043967,36175871,578813951,37044092927,9483287789567] .nil .nil)))) rt2)
private def rt4 : Cache := (R 48767 1099578736704 (R 35327 1073741828 (R 28031 9663693888 (.node 28029 481534553358334 [896927,3587711,940497174527] (R 27813 134250496 (L 27617 12582976) .nil) .nil) (.node 35323 2427378076745726 [4521343] (.node 35029 75224204705790 [18365284351,293844549631,18806051176447] (L 34211 32768) (L 35051 4194304)) .nil)) (R 36551 67108932 (.node 35681 306497456177150 [2283583,9353560063] .nil (R 35703 68720525316 .nil (L 35709 134283392))) (R 45613 537395200 (L 36857 18522313744) (.node 45631 783934610735102 [5840767,5980946431] .nil (R 47237 4211984 (L 47213 69632) .nil))))) (R 62983 16777216 (R 49143 293601288 (.node 49141 844235951570942 [1572511,6290047,25764036607,412224585727,1648898342911] .nil .nil) (.node 54819 29430726524926 [438551,7016831,224538623,449077247,1839420407807,14715363262463] (R 52049 8388608 .nil (L 53553 148)) (R 55287 201326610 .nil (R 55623 2097280 .nil (R 60443 202379524 (L 60441 128) .nil))))) (.node 63487 4467500461607354366 [] (.node 63463 34071438688254 [] (L 63069 196608) .nil) (R 71397 68289056 (R 68447 4100 (L 68421 4610) (L 70621 4770)) (R 73091 8388612 (L 71403 34188) .nil)))))
private def rt5 : Cache := (.node 94207 6473855744868350 [] (R 80589 151060912 (.node 73727 324254775124164606 [18874111,1236933804031] (.node 73719 40527448844009470 [589751,603906047] .nil .nil) (R 74167 4297072640 .nil (R 79419 4297195784 .nil (L 79479 65568)))) (.node 84023 360876037111806 [22026125311] (R 82233 4108 .nil (L 82851 2359426)) (R 90551 33816644 (R 84087 604315680 .nil (L 84093 72)) (.node 91241 48984638881790 [] .nil .nil)))) (.node 111179 29844385562622 [] (R 105969 16781312 (R 105087 65538 (R 95231 4194304 (L 95203 2099208) (R 102649 524322 .nil (L 102667 4096))) (R 105869 8589934592 (L 105153 1096) .nil)) (R 107043 8421704 (R 105983 16778308 (R 105981 8192 (L 105971 8196) .nil) .nil) (R 110573 4210708 (L 107127 35787328) .nil))) (.node 126943 136304008364030 [16248703,259979263,4159668223] .nil .nil)))
private def rt6 : Cache := (.node 73713 648386404946018302 [4717631,9435263,150964223,301928447,2415427583,309174730751,5065518788640767] rt4 rt5)
private def rt7 : Cache := (R 147429 8589935104 (.node 146177 156956358606846 [584707,37421311,149685247,9579855871,38319423487,613110775807] (R 141289 536879106 (.node 140093 150423713349630 [573820927] (R 136839 395528 .nil (R 136893 196608 (L 136841 32772) .nil)) (R 140207 2097412 .nil (L 141241 514))) (.node 141307 19421086198267902 [72349183,18521391103,4741476122623,1213817887391743] .nil (R 141711 98880 (L 141311 268698624) (R 142693 8388608 .nil (L 142811 4194304))))) (R 146203 536872960 (L 146191 2097154) (R 147423 65544 (L 146301 10274) .nil))) (.node 149503 328760573774790654 [1254122061823] .nil (R 182459 17825792 (R 156147 86112 .nil (R 181079 32784 (L 165701 81920) (L 182431 98816))) .nil)))
private def rt8 : Cache := (.node 214889 3691764909080574 [3438223,880185343] (.node 194911 53576727720361982 [24948607,6540127895551,26788363860180991] (R 190391 1024 (R 188949 722960 (L 188821 8519680) (L 190389 526338)) (R 190433 1073758212 .nil (L 190461 17040448))) (R 205263 8192 (R 195071 272629824 .nil (L 196583 1090523152)) (R 213233 135331840 (R 210151 8224 (R 208123 512 (L 205297 8192) .nil) (R 210173 768 .nil (L 211943 4096))) (L 214209 408)))) (.node 253951 4362844959145982 [507901,8126431,32505727,33285865471,8521181560831,34084726243327,2181422479572991] (R 241771 142772234 (R 221181 131072 (R 219311 71319552 .nil (L 221139 2184)) (R 241767 33554464 (L 222501 270894) .nil)) (R 253921 545259520 (R 252069 16842792 .nil (L 252279 2097792)) .nil)) .nil))
private def rt9 : Cache := (.node 188393 3236567095181310 [790177513471] rt7 rt8)
private def rt10 : Cache := (.node 131071 2305825417027649534 [4194271,67108351,68718952447,1099503239167] rt6 rt9)
private def rt11 : Cache := (.node 393213 422209243840510 [402650111,103078428671,206156857343] (R 362203 8388608 (R 317907 35655746 (R 315261 17301578 (L 307947 36) (L 317607 8392704)) (R 328959 65568 (R 317949 2101264 (L 317943 9552) (R 325799 4096 (L 322351 65538) .nil)) (R 333537 8192 .nil (L 336019 67584)))) (R 380777 524356 (L 376763 4198400) (R 393143 805306368 (L 380829 131200) .nil))) (R 416173 384 (R 410679 65672 (R 410517 2360832 .nil (R 410671 8200 (L 410573 2112) .nil)) .nil) (R 420279 65970 .nil (R 423867 2052 (L 420621 2082) .nil))))
private def rt12 : Cache := (.node 294911 633316550115326 [] (R 287401 35651586 (.node 282621 9483187126270 [565241,2260967,9043871,18087743,2315231231,9260924927,1185398390783] (R 273761 4194372 (R 273723 528536 (L 271653 36932) .nil) (R 282577 67108864 (L 273769 10526754) .nil)) (R 285631 73866 (L 285609 135192) .nil)) (.node 289591 77736492138494 [37067647,9717061517311] .nil (R 292363 4294967296 (L 289633 2097152) (R 292367 262208 .nil (R 292381 532480 .nil (L 292601 1048576)))))) rt11)
private def rt13 : Cache := (R 423883 262144 rt12 (.node 444643 7459871653886 [] (.node 429823 3692151456137214 [3438583] (R 423931 539099136 (R 423921 4194336 (L 423887 576) .nil) (R 428079 270336 (R 426443 2048 (L 423933 1024) .nil) (L 428433 132480))) (R 438551 4194304 (L 438531 2107008) (R 441887 1052944 (L 438623 8455236) (R 442269 139274 .nil (L 442291 16908832))))) (.node 507901 17451345476845566 [266286399487] (.node 448509 15049464741886 [114818303,229636607,3762366185471] (R 448439 4263936 (L 445001 131140) .nil) (R 483551 4210688 (R 483529 2129920 .nil (L 483541 1081344)) (L 507811 131104))) .nil)))
private def rt14 : Cache := (.node 524221 1152774170048724990 [274842779647,70359751589887] rt13 (.node 524287 18014364149743614 [1048573,16777183,281474439839743] .nil (R 565241 4210688 (.node 565133 19417822023122942 [9042127,37036556287,148146225151,9708911011561471] (R 547537 8736 (R 547363 1572864 (R 547293 14356 (L 543237 2112) .nil) (R 547377 140800 .nil (L 547423 8192))) (R 547583 524304 .nil (L 560827 8519680))) (R 565179 7121928576 .nil (L 565183 4718720))) (R 571383 29360384 (.node 565247 2427717379162110 [2315251711,148176109567] .nil (R 571231 8192 (L 571167 42498) (R 571261 131720 .nil (L 571299 32816)))) (R 579109 8389130 (R 574801 1179650 (R 574729 73730 .nil (L 574771 8192)) .nil) .nil)))))
private def rt15 : Cache := (R 761567 16777280 (R 672767 17196646404 (R 644667 4202578 (R 639699 4227072 (R 635351 4456512 (R 630521 262144 (R 624557 8192 (L 624369 288) .nil) (L 635191 64)) (L 635813 3145728)) (L 644663 4112)) (R 644713 8390656 (L 644701 67714) (R 657933 2060 (R 651713 32768 .nil (L 657819 514)) (L 667001 1024)))) (R 730111 17179869728 .nil (R 755903 132096 (L 755791 4256) .nil))) (R 761853 9437332 (.node 761701 6389611102206 [] (L 761623 32896) (R 761731 34079232 .nil (L 761763 65536))) (.node 780161 104711436894206 [3120643,49930303] .nil .nil)))
private def rt16 : Cache := (.node 597943 321018203734014 [] (.node 584707 2511297442742270 [] .nil (R 589711 4194818 (R 584733 1315840 .nil (R 584767 16384 .nil (L 585213 131136))) (L 589751 67109888))) rt15)
private def rt17 : Cache := (.node 847863 28449561378814 [6782903,13565807,108526463,868211711,27782774783] (R 832753 16777216 (R 820663 2097152 .nil (R 821169 524816 .nil (R 821307 32 (L 821283 8208) .nil))) (R 840673 131200 (L 840557 16777216) (L 847711 67240480))) (R 884591 147456 (R 862203 39184 (R 847871 1048576 .nil (R 856343 1052676 .nil (R 856893 1168 (L 856827 512) .nil))) (R 868899 135936 (L 868773 147327040) (R 868961 525312 (L 868919 8192) (L 884537 131076)))) (R 896927 5242884 (R 884733 3670032 .nil (L 890003 17488)) (R 1000611 32832 .nil (L 1008057 8448)))))
private def rt18 : Cache := (.node 786431 1729380057887014910 [] (.node 786271 6754016461586430 [1610283007,103058112511,26382876803071] .nil (.node 786333 6596239294462 [100650623,25766559743,3298119647231] .nil .nil)) rt17)
private def rt19 : Cache := (R 780287 2147746048 rt16 rt18)
private def rt20 : Cache := (.node 1015423 34071942004734 [8123383] rt19 (.node 1048573 9223345648575709182 [2147477503,8796067856383] (.node 1048447 2305559335213727742 [2096893,8588877823,137422045183] (.node 1040257 1116967448608766 [136348565503] .nil .nil) .nil) (R 1130243 2097152 (R 1095013 262144 (R 1086609 1081344 (L 1086451 65538) (R 1094711 65600 (L 1086611 4096) .nil)) (R 1121537 524544 (R 1095137 4100 (L 1095043 67584) .nil) (L 1121641 142770818))) (R 1142567 34866496 (R 1142487 4460592 (R 1130289 16416 .nil (L 1142333 4112)) .nil) (R 1149601 4196360 (R 1142783 20496 .nil (L 1149457 65536)) (L 1158217 2097152))))))
private def rt21 : Cache := (R 584581 538968064 rt14 rt20)
private def rt22 : Cache := (.node 262111 9006065383374846 [524221,549686607871,562879086460927] rt10 rt21)
private def rt23 : Cache := (.node 26863 7384045214236670 [55015423] rt3 rt22)
private def rt24 : Cache := (.node 1345527 705443659774 [2691053,5382107,344454911,1377819647,22045114367,176360914943] (.node 1186561 19907190194174 [9720307711,155524923391,9953595097087] (.node 1179639 19791058305022 [] (R 1179421 4194338 (L 1179383 8256) (L 1179429 73728)) .nil) (R 1289423 525392 (R 1260837 790820 (L 1195813 25165952) (R 1271793 8264 (R 1271601 24586 .nil (L 1271763 16524)) (R 1289333 65616 (L 1271799 12832) (L 1289401 2050)))) (R 1315653 67588 (L 1289469 4430248472) (R 1333929 66048 (R 1315827 528450 (L 1315719 8194) (R 1315869 524296 .nil (L 1325661 81920))) (L 1345471 655360))))) (.node 1572511 844235414700030 [50320351,201281407] (R 1511681 524352 (R 1460201 67109888 (R 1450653 17664 (R 1448609 131072 .nil (R 1450587 4112 .nil (L 1450623 128))) (L 1459649 32768)) .nil) (R 1523703 12588184 (R 1523371 1573504 (R 1523107 131072 (L 1511777 8192) .nil) (L 1523433 4248)) .nil)) (.node 1572607 3458199364843864062 [12882796543] .nil .nil)))
private def rt25 : Cache := (R 1695537 524288 (.node 1572861 1688846639038462 [3145721,805304831,3221219327,824632147967,52776457469951] .nil (R 1695399 27934110104 (R 1642131 2099360 .nil (R 1681093 1024 (L 1664911 1160) .nil)) .nil)) (R 1754121 9176132 (R 1705841 33570816 (R 1695721 8396842 (L 1695549 4608) (R 1699389 32784 (R 1695723 65536 .nil (L 1695741 256)) .nil)) (R 1753743 16810240 (R 1724403 33808 (R 1713783 64 (L 1713519 32) (L 1724187 9072)) (R 1737327 512 .nil (L 1737473 131072))) .nil)) (R 1754199 8388608 .nil (R 1767487 4096 (L 1754491 4196352) (R 1769253 8192 (R 1769167 4202528 (L 1769111 32768) (L 1769247 12288)) (R 1780007 2048 (L 1780003 640) .nil))))))
private def rt26 : Cache := (.node 1793683 986087657522069502 [14349463,3673462783,61630478595129343] rt25 (.node 2031103 2180880239951870 [16248823] (R 1932529 67239976 (R 1793983 67108872 (L 1793829 196618) (L 1873691 3076)) (R 2016551 4194368 (R 1934167 131104 (R 1934001 264352 (L 1933989 80) .nil) .nil) (L 2018301 33685510))) (L 2080387 134225952)))
private def rt27 : Cache := (R 1572663 609222656 rt24 rt26)
private def rt28 : Cache := (R 2604713 4210944 (R 2557117 262146 (R 2461989 589824 (R 2373247 262146 (L 2359293 1066124) .nil) (R 2543193 4096 (R 2522087 131076 (R 2498259 131456 (L 2463921 133280) .nil) (L 2543179 1032)) (R 2543613 32776 (L 2543201 8404996) .nil))) (R 2578847 1054032 (R 2578579 2097184 (R 2558723 1028 (L 2558669 1024) .nil) (L 2578801 133120)) (R 2578943 131088 (L 2578871 131076) .nil))) (R 2690783 285212672 (R 2631653 16384 (R 2606319 33587202 .nil (R 2631303 8192 (R 2606697 8208 .nil (L 2631267 262658)) (L 2631429 67978))) (R 2690561 1310724 (R 2668223 263172 (L 2631731 262144) .nil) (L 2690781 8202))) (R 2691067 2105376 (L 2691053 336592900) (R 2919689 131328 (L 2897263 64) .nil))))
private def rt29 : Cache := (.node 2358999 4947179470846 [4717997,37743983,75487967,9662459903,19324919807,309198716927] (R 2285559 1152 (R 2283583 33554560 (R 2190333 537919552 (R 2189783 2113552 (L 2189669 1024) (L 2190313 32768)) (R 2260967 2102272 (L 2243281 34816) .nil)) (R 2285103 36864 (R 2284703 8454160 .nil (L 2285047 8396800)) (R 2285537 134217792 (R 2285193 2048 .nil (L 2285289 272)) .nil))) (R 2358813 1081424 (R 2339263 1605768 (L 2299177 24608) (R 2339327 131072 .nil (R 2340483 328836 .nil (L 2340861 66052)))) (R 2358841 16809992 .nil (L 2358911 4096)))) rt28)
private def rt30 : Cache := (R 2920417 69206016 rt29 (R 3047167 1048608 (.node 3014633 101154298003454 [12058531,3086984191] (.node 2991103 6423344781983742 [23928823,6125778943] .nil .nil) (R 3046269 524288 (R 3023183 32768 (L 3022727 8208) .nil) .nil)) (.node 3120517 418828701925374 [6241033] (R 3047423 33554432 (L 3047411 32768) .nil) (.node 3145341 27018273459535870 [6290681,402603647,824532271103,6596258168831] (R 3120771 288776 (L 3120643 8589934592) (R 3121087 134217728 .nil (L 3145327 134218240))) .nil))))
private def rt31 : Cache := (.node 2096893 36024347432845310 [] rt27 rt30)
private def rt32 : Cache := (.node 3438583 230759398899710 [] (R 3411601 67108864 (R 3362071 67108864 (R 3145721 134217792 .nil (R 3329749 8912936 (R 3284653 16384 (L 3281939 33040) (R 3285431 4096 (L 3285039 2050) .nil)) (L 3331063 134217728))) (R 3390867 86016 (R 3362669 16781312 (L 3362393 148) (L 3390729 6154)) (L 3391441 33556512))) (.node 3438569 7384270700019710 [880273663] (R 3438223 8390656 (L 3425371 262146) .nil) .nil)) (R 3587657 67113024 (.node 3535869 30372883435880446 [905182463,7241459711] (R 3448803 16512 (L 3448301 4096) (L 3474651 32772)) (R 3559937 5242900 (R 3559683 262144 (R 3538151 262148 (L 3538147 524288) .nil) .nil) (R 3587293 1048576 (L 3559991 2147484672) (L 3587439 16384)))) (.node 4063201 136338401656830 [8126401] (R 3868407 553648640 (R 3587711 524288 (L 3587707 2228256) (L 3867999 1152)) (R 4001787 2097154 .nil (R 4035951 33314 .nil (L 4036601 256)))) .nil)))
private def rt33 : Cache := (R 4531487 8388608 (R 4486021 17301504 (R 4482953 525392 (R 4379567 5136 (R 4342883 260 (L 4342073 8196) (R 4345827 9234 .nil (R 4346417 1024 .nil (L 4378947 146)))) (R 4380517 2097152 (L 4379959 512) (R 4380603 8272 .nil (L 4380641 2048)))) .nil) (R 4521343 1073743872 (R 4486633 16777216 (L 4486529 65792) .nil) (L 4521409 65544))) (R 4634551 1099512283680 (R 4632799 1048576 (R 4571109 1024 (R 4570087 2097184 (R 4535043 32768 .nil (L 4566017 528)) (R 4570113 1152 .nil (L 4570299 64))) (L 4597759 17026)) (L 4632871 1605642)) (R 4680839 8392704 (L 4634593 2097152) (R 4717631 2097152 (L 4717533 65728) (L 4717821 2105858)))))
private def rt34 : Cache := (.node 4194271 9007128387780606 [33554167,137437872127] rt32 rt33)
private def rt35 : Cache := (R 5381049 4429217794 (.node 4718583 79164686204926 [37748663,75497327,2473896443903] (L 4717997 1052672) (R 5087223 524288 (R 5043347 16384 (R 4746493 524416 .nil (L 4996703 80)) (R 5044153 163968 .nil (R 5087163 128 (L 5087051 1024) (L 5087169 37120)))) (R 5211981 2054 (L 5114233 4196352) (R 5262611 2052 (L 5212637 4100) (R 5263473 1160 (L 5263463 32) (L 5335643 5376)))))) (R 5840183 1048916 (R 5382107 1073741824 (R 5382071 1310720 (R 5381487 53312 .nil (L 5381561 262148)) .nil) (R 5795263 16779264 (L 5795137 16896) (R 5797587 20544 .nil (L 5802417 65536)))) (R 5840873 33554688 (L 5840767 1073741824) .nil)))
private def rt36 : Cache := (.node 6290679 52770040184830 [12581357,3220827647,12883310591] (R 6241033 16777216 (R 6047201 2113536 (R 6041741 65536 .nil (L 6042241 136315394)) (R 6093309 26752 (L 6047231 1064960) (R 6240907 655360 (L 6094073 1024) .nil))) (.node 6290047 432248738484846590 [12580093] (L 6241161 131594) .nil)) (R 6610223 4160 (R 6291437 4295230528 (L 6290681 262144) (L 6569513 512)) (R 6724441 8232 (R 6660593 69648 .nil (R 6661559 131088 .nil (L 6724349 16777216))) (R 6782903 263168 (R 6724463 20740 .nil (R 6782901 4104 (L 6724763 64) .nil)) (L 6782911 8396800)))))
private def rt37 : Cache := (.node 6028553 202284671696894 [] rt35 rt36)
private def rt38 : Cache := (R 8123383 8388608 (R 8003573 82176 (R 7736543 1048896 (R 7494901 65664 (R 7119743 1028 (L 7119741 320) (R 7494777 12322 (L 7120031 1024) .nil)) (R 7566057 128 (L 7565013 16384) (L 7735737 9216))) (R 7736831 32832 (L 7736759 262144) (L 7814139 4104))) (R 8062849 134349320 .nil (R 8071901 576 (R 8066207 262160 .nil (L 8071829 272)) (R 8073201 6182 (R 8072349 2072 (L 8072343 21504) (L 8073159 664)) (L 8073203 135444))))) (R 8125441 134217728 .nil (L 8126401 1048578)))
private def rt39 : Cache := (R 7077879 2097192 (.node 6877111 461515106811902 [55016887,3521080831,3605586771967] (R 6850749 532482 (R 6850741 65664 (L 6797149 384) .nil) (R 6850751 131072 .nil (R 6854103 256 .nil (L 6854607 96)))) (R 7070593 41943176 (R 7016831 32832 (R 7016483 1376516 (L 6951863 8192) .nil) (R 7070207 4194560 (L 7070191 16514) .nil)) (L 7076439 1051138))) rt38)
private def rt40 : Cache := (.node 8126431 17451377689100286 [16252861,65011447,260045791,266286891007,1065147564031,4260590256127,272677776392191,1090711105568767,4362844422275071] rt39 (R 9043967 134218752 (R 9042127 8520192 (R 8973309 196624 (R 8761251 2114 (R 8759067 256 .nil (L 8759887 2562)) (L 8761327 2097154)) (L 8973311 147456)) (R 9043899 70176 (R 9043871 32832 (L 9042289 16384) .nil) .nil)) (R 9266839 16512 (R 9138807 131396 (L 9061823 327952) (R 9196807 16416 (R 9142241 16384 (R 9141501 32 .nil (L 9142233 1024)) (L 9195517 131584)) (L 9265741 565256))) (R 9355789 1048576 .nil (L 9357311 65536)))))
private def rt41 : Cache := (R 6782953 65536 rt37 rt40)
private def rt42 : Cache := (R 4717989 52561970 rt34 rt41)
private def rt43 : Cache := (.node 3145719 1688845028425726 [6291437,6442432511,25769730047] rt31 rt42)
private def rt44 : Cache := (R 10314669 2099488 (R 10226789 589824 (R 10086673 8328 (R 10086213 16384 (R 9855117 16416 (R 9852399 64 (L 9845817 16448) (L 9853959 6152)) (R 9989247 272 .nil (L 9993407 16640))) .nil) (R 10163401 128 (R 10088329 33282 .nil (L 10088347 33280)) (R 10172187 1056 (L 10164481 33280) (R 10172807 2048 (L 10172803 2048) (L 10174103 2064))))) (R 10314097 139296 (R 10234803 14336 .nil (L 10235111 196)) (L 10314607 65536))) (R 10315707 532484 (R 10315411 16908416 (R 10315391 2098240 (L 10314671 524292) .nil) (R 10315703 16400 (L 10315483 4194312) .nil)) (R 10315749 659456 .nil (R 10423953 2048 (L 10315751 147456) (R 10425203 5120 .nil (L 10526687 4352))))))
private def rt45 : Cache := (R 10670921 1048576 rt44 (R 11964289 67240066 (R 10753793 524288 (R 10672819 8322 .nil (L 10672891 65544)) (R 11681723 67371264 (R 10762243 32768 (L 10762097 529408) (R 10764211 16416 (R 10763133 344256 (L 10762317 12308) .nil) (L 11604807 4096))) .nil)) (.node 12057083 6473097146269694 [48228331,12346452991] .nil .nil)))
private def rt46 : Cache := (.node 9568183 321054945837054 [] (R 9435977 65796 (.node 9427841 80984537533775870 [] (R 9361929 4352 .nil (R 9361931 8256 .nil (L 9363261 148488))) (R 9435263 83956032 .nil (L 9435641 4194304))) (.node 9437157 2533267542638590 [18874313,618473521151] (L 9436023 8978448) (R 9492991 8192 (R 9437163 1284 .nil (L 9437171 2098176)) .nil))) rt45)
private def rt47 : Cache := (R 13752689 5242880 (R 13565767 131072 (R 13563191 4194304 (R 13448927 327680 (L 13448859 20512) (R 13458063 131080 (L 13449613 1160) .nil)) (R 13564029 131584 (L 13563353 131332) (L 13564273 524288))) (R 13594461 4168 (L 13565807 589844) (R 13700353 262144 (L 13698497 132) (L 13701497 12288)))) (R 14143487 5259264 (R 13903779 65536 (R 13795247 4096 (R 13793277 2304 (L 13783933 512) .nil) (R 13898397 514 .nil (L 13898603 1044))) (L 14140381 65546)) (R 14153463 2625536 (R 14152599 2050 .nil (R 14152877 12288 (L 14152603 262144) (L 14153311 65536))) (R 14155727 66560 (L 14153991 160) .nil))))
private def rt48 : Cache := (R 13448261 134234112 (.node 12582813 13194035724286 [1610600063,3221200127,3298508931071] (L 12581357 537919488) (R 13324513 524288 (R 13220423 33024 (R 13138703 32768 (R 13026219 1042 .nil (L 13136841 1024)) (L 13141809 1168)) (L 13319507 65536)) (L 13445363 66816))) rt47)
private def rt49 : Cache := (.node 12580093 6753886001954814 [] (R 12084481 6154 (.node 12058601 12947824232628222 [] .nil (L 12081959 262400)) (.node 12474367 1674281196978174 [1635040231423,418570299244543] (R 12189603 18512 (R 12094337 768 (L 12092671 8192) (R 12189503 16384 (L 12187433 532) .nil)) (R 12189647 81936 (L 12189623 16388) .nil)) (R 12474893 524288 .nil (L 12484543 8589934592)))) rt48)
private def rt50 : Cache := (.node 12058531 404617158459390 [395133943807] rt46 rt49)
private def rt51 : Cache := (R 16252801 1179648 (R 16248703 1048704 (R 14350559 16384 (R 14349463 1073741824 (R 14229389 131328 .nil (R 14239747 262144 (L 14239479 128) (L 14240183 512))) .nil) (R 15460231 32768 (R 14351863 33554432 (L 14350631 524288) (L 15130041 1024)) (R 15473663 196608 (R 15473641 1073741824 (L 15473407 1056768) .nil) (R 16123903 2097152 (L 16009703 2068) (R 16146213 512 (L 16145847 2048) (R 16146401 8196 (L 16146321 4104) .nil)))))) (.node 16248823 69788163383492606 [] .nil (R 16250851 2228224 (L 16249951 18944) .nil))) (.node 16252897 34084795449342 [32505793] (.node 16252861 1090711038459902 [] .nil .nil) (.node 16646017 8936762327957502 [33292033,8522760703] .nil .nil)))
private def rt52 : Cache := (R 18087913 2097152 (R 18084233 8389636 (R 17522657 8192 (R 17519123 20800 (R 17385789 1050880 (R 17368291 1179648 .nil (L 17385769 2050)) (R 17385791 1028 .nil (L 17517329 16))) (R 17522619 32768 (R 17520549 2048 .nil (R 17521183 128 .nil (L 17522501 1028))) (L 17522653 32896))) (R 17946497 576 (R 17945989 33554472 (L 17943703 133120) .nil) (R 17946601 67108864 .nil (L 17946623 266256)))) (R 18085659 262656 .nil (L 18087743 131072))) (R 18280447 1026 (R 18279927 104865824 (R 18125917 131074 (L 18122011 512) (R 18279791 1024 (L 18277327 514) .nil)) .nil) (R 18538423 8390784 (R 18536233 524296 (L 18281041 384) .nil) (R 18711551 262208 (L 18711487 32768) .nil))))
private def rt53 : Cache := (R 18714103 2097152 rt52 (R 18874313 197700 (R 18872037 1052674 (R 18854531 1065984 (R 18723099 262160 (L 18722721 520) .nil) (R 18870727 4194304 (L 18870141 1048712) .nil)) (R 18874111 67108896 .nil (L 18874311 51200))) (.node 18874367 39582416502782 [75497467,19327351807] (L 18874343 4096) (L 18986881 33554440))))
private def rt54 : Cache := (.node 16777183 18014363076001790 [] rt51 rt53)
private def rt55 : Cache := (R 14228503 33554432 rt50 rt54)
private def rt56 : Cache := (R 20631503 8448 (R 20629321 98440 (R 20176703 33028 (R 19981779 8232 (R 19830669 672 (R 19695889 2080 (L 19695881 131072) .nil) .nil) (R 20176657 16416 (L 19984677 8198) .nil)) (R 20348859 1024 (R 20331263 65536 .nil (L 20346047 524288)) (R 20628121 256 (L 20348903 528) .nil))) (R 20630783 278532 (R 20630767 270532608 (L 20629327 8388642) .nil) (L 20631333 4112))) (R 21528503 262144 (R 21211779 528 (R 21053367 2066 (L 21050493 640) (R 21210573 256 (L 21053943 8192) (L 21210621 66050))) (R 21342791 3072 (R 21340691 2048 .nil (L 21342499 73736)) (R 21345637 16384 .nil (L 21526247 4096)))) (R 23354729 65536 (R 23014053 3344 .nil (R 23210487 1024 .nil (L 23210493 260))) (L 23360731 4194304))))
private def rt57 : Cache := (R 23363551 2097184 rt56 (.node 24114281 25892512065388542 [] (R 23928823 4295491584 (R 23928577 16785410 (L 23925911 524288) .nil) (R 24014007 560 (L 24010719 2304) .nil)) .nil))
private def rt58 : Cache := (.node 24117179 202309560696830 [] rt57 (.node 24948607 1674272674152446 [798355423] (R 24374401 1572866 (R 24162997 16777216 .nil (R 24369281 17408 (R 24184991 1064960 (L 24168961 131208) (R 24188897 32768 (L 24188547 32) .nil)) (R 24373247 131076 (R 24370149 6144 (L 24369727 32768) .nil) .nil))) (R 24379293 2623488 (R 24379203 16512 (L 24376323 98496) (L 24379247 69632)) (R 24379391 263168 (L 24379361 12582976) (L 24948263 33554436)))) (.node 24952831 107171593087614974 [209319517749247] .nil (R 24966041 512 .nil (L 24966167 132112)))))
private def rt59 : Cache := (R 27126381 32960 (.node 27108329 7276836656513022 [433733263] (R 26440823 768 (R 26440819 16416 (L 26277201 68) .nil) (R 26638991 81924 (L 26637991 8832) (R 26919933 8208 (L 26897851 524288) .nil))) .nil) (R 27290903 69636 (R 27131697 8210 (R 27126683 16384 (L 27126383 8388612) (R 27126751 73762 .nil (L 27126867 1028))) (R 27131903 262144 (L 27131901 2596) (L 27185469 770))) (R 28065931 8520224 (R 27590421 544 (R 27403007 65536 (L 27394951 8200) (R 27503699 768 .nil (L 27586551 640))) (R 27807743 65600 (R 27800517 80 (L 27590447 2320) (L 27804737 256)) .nil)) (R 28280761 524458 (L 28071871 40960) (L 28280831 65600)))))
private def rt60 : Cache := (.node 28281221 7591682455371774 [113124883] rt59 (R 30260019 6144 (R 28703743 75499520 (R 28283523 17399824 .nil (R 28478973 1024 (R 28305197 2101252 .nil (L 28311489 33280)) (L 28699439 262144))) (R 28704549 32800 .nil (R 29979567 1024 (L 29967741 640) .nil))) (R 30945833 4096 (R 30919313 67109888 (R 30680367 1024 (L 30264021 8228) .nil) (L 30944007 20480)) (R 30947247 37378 (R 30947121 5122 (L 30946963 8320) .nil) (R 32012763 6160 .nil (R 32014223 16452 .nil (L 32018029 2176)))))))
private def rt61 : Cache := (R 32019479 12288 rt60 (.node 32505727 17870212402906136574 [] (R 32251903 1048576 (.node 32251777 135273757278206 [264206557183] (L 32247967 1048576) .nil) (R 32493697 536871424 (R 32263681 8388608 (L 32261379 135296) (R 32287243 4096 (L 32285637 276) (R 32292803 128 (L 32289363 1024) .nil))) (L 32501857 8388610))) (R 32505763 2621440 .nil (L 32505793 524288))))
private def rt62 : Cache := (.node 25161727 422143728812030 [] rt58 rt61)
private def rt63 : Cache := (R 36175871 16777216 (R 36171249 36864 (R 35892991 2048 (R 35045169 2192 (R 35036527 131074 (R 35032577 2048 (L 35030783 768) .nil) (R 35036543 2304 .nil (L 35037533 144))) (R 35892867 34578 (L 35887279 24576) .nil)) (R 36169961 65536 (L 36167753 69696) .nil)) (R 36175803 67175424 (R 36175593 66568 (L 36171271 18464) .nil) .nil)) (R 36537313 526336 (R 36251833 262144 (L 36245877 8480) (L 36278013 4288)) (R 36555263 32784 (R 36555227 4096 .nil (L 36555247 4096)) (R 36783391 1058 (R 36559583 2048 .nil (L 36562051 4096)) .nil))))
private def rt64 : Cache := (R 37062967 16384 rt63 (.node 37421311 156956354412542 [1197481951] (R 37067647 40962 (L 37063681 32768) (R 37076773 524288 .nil (L 37417013 8448))) (R 37741471 41088 (R 37425151 32770 (R 37423101 2392192 .nil (L 37424679 64)) (R 37741007 16777220 (R 37740279 4352 (L 37453629 131072) .nil) .nil)) (R 37743983 8405248 (R 37741567 1073741824 .nil (L 37743907 8704)) (L 37744073 278528)))))
private def rt65 : Cache := (.node 33554167 4611649597104717822 [1073733343] (.node 33548287 1125693714857982 [] (L 33292033 8388608) .nil) rt64)
private def rt66 : Cache := (R 41254709 536870912 (R 40353293 66576 (R 40344783 21632 (R 39973539 16392 (R 39957499 4098 (L 39661269 2824) (L 39972113 2304)) (R 40336089 10240 (L 39973559 144) (L 40343701 4226))) (R 40346577 4098 .nil (L 40346783 49152))) (R 40692087 524368 (R 40656773 8192 .nil (R 40662463 524288 (L 40661377 16418) (L 40690841 131072))) (R 40912349 2048 (R 40692681 162 .nil (L 40692819 896)) (L 41101059 2178)))) (R 41263031 540672 (R 41261551 2105856 (R 41258653 32896 (R 41258067 2048 .nil (L 41258359 2560)) (R 41258687 1024 (L 41258683 2048) .nil)) (R 41261609 32768 .nil (L 41262827 32772))) (R 42421143 256 (R 41695839 1024 (L 41263087 65538) (R 41710959 16400 (L 41709601 128) (L 42106733 8192))) (R 42422407 65538 .nil (L 42674413 512)))))
private def rt67 : Cache := (R 42683611 8388618 rt66 (R 46420923 1052676 (R 43005829 16777226 (R 42685509 4106 .nil (L 42691213 8200)) (R 43051823 131072 (R 43048389 41945608 .nil (L 43048903 16384)) (R 43057151 4194304 .nil (R 46380673 8192 (R 46380623 65536 (L 46028097 256) .nil) (L 46380693 4224))))) (R 47857153 131072 (R 46715369 524288 (R 46702231 1026 (L 46420989 1024) .nil) .nil) (L 48228331 8390656))))
private def rt68 : Cache := (.node 38273023 5260204227329785854 [20066086682623,321057386921983] (.node 38272951 1284227131768830 [1224734431,4898937727,1254128058367,80264195735551] (R 38268133 33554432 (L 37748663 589824) .nil) .nil) rt67)
private def rt69 : Cache := (R 37748439 1114112 rt65 rt68)
private def rt70 : Cache := (.node 33288097 1116963187195902 [] rt62 rt69)
private def rt71 : Cache := (.node 19134103 642033957994494 [2449165183] rt55 rt70)
private def rt72 : Cache := (R 9361551 16810112 rt43 rt71)
private def rt73 : Cache := (R 53803049 4112 (.node 50331549 105552908648446 [100663097,3298528395263] .nil (R 52566903 8192 (R 52522409 1048576 (R 52521281 16384 (L 52104873 2192) .nil) (R 52557369 128 (R 52548169 262144 .nil (L 52548191 8192)) .nil)) (R 53298103 163976 (R 52881071 512 (L 52566911 260) .nil) (R 53795711 516 (L 53795527 8192) (L 53803021 514))))) (R 54253411 16898 (R 54216703 67108864 (R 53837967 3360 (L 53804521 162) (L 53839803 2048)) (R 54252699 1056 .nil (L 54253343 786500))) (R 54369787 4098 (R 54263071 4194432 (R 54256977 16384 (L 54253501 32768) .nil) (R 54263393 32768 (L 54263227 2097152) (L 54263739 2450))) (R 54587521 524416 (R 54377751 8192 (L 54375669 2560) .nil) .nil))))
private def rt74 : Cache := (R 50320351 134220320 (R 49891381 8390656 (R 48750817 16896 (R 48747841 2105344 (R 48746469 65536 (R 48371709 262402 (R 48319903 264 .nil (L 48370687 4096)) (R 48732419 8448 (L 48371711 512) (L 48746109 4224))) .nil) (L 48748801 67592)) (R 48758691 8320 (R 48758583 65544 (R 48752553 10384 .nil (R 48758403 1024 .nil (L 48758491 2097152))) .nil) (L 48758783 2101248))) (R 49938431 268435456 (R 49938051 1048640 (R 49930303 2097152 (R 49929161 8192 .nil (L 49929287 8256)) .nil) .nil) (L 50317313 524288))) rt73)
private def rt75 : Cache := (R 56561291 65536 (R 55604173 65664 (R 55016887 8388608 .nil (R 55601471 1048576 (L 55180919 256) .nil)) (R 56130817 524288 (R 55615269 4256 (R 55613473 131072 (L 55608699 256) .nil) (R 55615487 16388 .nil (L 56119649 8208))) (L 56131967 524288))) (R 56623031 524288 (R 56563593 4224 (R 56561663 201330688 (L 56561521 33280) .nil) (R 56610423 8192 (L 56564743 524288) (R 56622933 320 (L 56613343 32768) (L 56622939 512)))) (R 56958991 303106 (R 56623101 8256 .nil (L 56908213 8320)) (R 56960951 262208 (L 56960643 2048) (L 57394049 4096)))))
private def rt76 : Cache := (R 59945337 832 (R 57409463 4198660 (L 57402309 10248) (L 59908399 642)) (R 61893999 12312 (R 61840927 16384 (R 61360661 512 (R 60519969 512 .nil (L 60520167 3072)) (L 61369129 514)) (R 61887981 128 (R 61882903 8192 .nil (L 61887963 260)) (R 61888009 290 .nil (L 61893343 2048)))) (R 61894541 2048 (R 61894241 4100 (L 61894219 2105472) (L 61894493 256)) (R 61894583 8192 .nil (R 64039103 1024 (R 62513039 144 .nil (L 62513111 32)) (L 64502791 8192))))))
private def rt77 : Cache := (R 64503427 67117058 rt76 (R 65003683 2097160 (R 64979203 163840 (L 64585509 512) (L 64983427 4096)) (L 65003713 67108992)))
private def rt78 : Cache := (R 57397783 524296 rt75 rt77)
private def rt79 : Cache := (.node 55015423 29536180320075774 [] rt74 rt78)
private def rt80 : Cache := (R 72336931 16810496 (R 71771891 131072 (R 70090653 20804 (R 69468599 524288 .nil (R 70064187 256 (L 69543041 4096) (L 70090453 1024))) (R 71727247 8389120 (L 70090729 262152) .nil)) (R 71786369 262400 (R 71778241 2048 (R 71777733 4352 (L 71774789 512) .nil) (R 71785731 4640 .nil (L 71785733 4180))) (L 71786469 4325762))) (R 72349183 557056 (R 72342843 269041668 (L 72342521 8196) (R 72342911 49216 .nil (L 72343423 16777216))) (R 72351537 262146 .nil (R 72488991 2097314 (L 72351583 256) .nil))))
private def rt81 : Cache := (R 72493433 1280 rt80 (R 75483647 33792 (R 73573663 4096 (R 73110447 81920 (L 73073537 2097152) (R 73123203 12560 .nil (R 73137879 8704 (L 73124071 136) .nil))) (R 74841743 256 (R 74125879 524424 .nil (R 74135293 10240 (L 74125927 2097184) .nil)) (R 74858493 69704 (R 74845821 4224 (L 74844789 266) .nil) (L 74893297 8192)))) (R 75497327 17825796 (R 75487967 4194304 (R 75487823 331776 (L 75485181 2048) .nil) (L 75497251 16384)) (R 75497467 1048576 .nil (R 75938761 2097664 .nil (L 76528513 4104))))))
private def rt82 : Cache := (.node 67108351 288228172833488894 [536866807,2199006445567] (.node 66584449 1117101683113982 [558550841556991] (R 66576067 8589934624 (L 66572383 131072) .nil) .nil) rt81)
private def rt83 : Cache := (.node 65011447 8725688710332414 [2080366303,33285860863] rt79 rt82)
private def rt84 : Cache := (R 82517311 262152 (R 81324987 8392768 (R 80689577 8192 (R 79322457 768 (L 78783533 1040) (L 79322469 64)) (R 80693383 65664 (L 80693153 5120) .nil)) (R 81872709 4224 (R 81395703 98304 (L 81394839 128) (L 81395709 1282)) (R 82514527 131104 (L 81878551 4224) (R 82516111 2228352 .nil (L 82517261 4096))))) (R 84842283 16384 (R 82523131 8234 (R 82517353 8200 .nil (L 82523071 16512)) (R 84202101 544 (R 83391669 160 .nil (L 83414273 2097156)) (L 84215799 816))) (R 84843663 4260992 (L 84842493 1024) .nil)))
private def rt85 : Cache := (.node 76545829 82190458050052094 [612366631,2508253724671,40132059594751,41095229025026047] .nil rt84)
private def rt86 : Cache := (R 84844813 1048584 rt85 (.node 86039479 5774011694841854 [172078957,11277366591487] (R 85367221 163970 (L 85366217 524356) (R 86011657 262144 (L 85371017 69636) .nil)) (R 92724097 32768 (R 86113647 2080 (L 86097733 32768) (R 86114143 264320 .nil (L 92041101 1196))) (R 93404461 8192 (R 92724193 262272 .nil (R 92757939 512 .nil (R 92826873 128 .nil (L 92841759 1800)))) (R 93453623 49216 (L 93442927 1179648) .nil)))))
private def rt87 : Cache := (R 97517289 16898 (R 97481091 67256320 (R 96739837 32770 (R 96690701 16384 (L 96654149 266496) (L 96736027 8192)) (R 96755331 5120 (R 96743901 256 (R 96739933 8328 .nil (L 96743417 528)) (L 96747583 8200)) (L 96755709 24576))) (R 97517181 16777216 (R 97505137 131586 (L 97492987 2097152) (L 97505571 520)) (L 97517183 131072))) (R 99856417 8388608 (R 97517379 8592 (L 97517351 512) (R 99776671 2080 .nil (L 99793051 4096))) (R 99876737 2097152 (R 99876099 43008 (L 99864291 4168) .nil) (L 100628483 4096))))
private def rt88 : Cache := (R 100644861 4194368 rt87 (R 100662501 19169290 (R 100646911 268435584 .nil (L 100650623 17039440)) (R 106596073 2048 (R 104224201 16416 (L 100663097 16781568) (R 106584913 8192 (R 106556033 16384 (R 105759631 136 (L 105748457 256) (L 106551967 2048)) (L 106569487 65536)) (R 106594673 1049604 .nil (L 106595639 65792)))) (R 108432257 2375696 (R 107659297 131072 (L 107591423 512) (L 107664503 1040)) .nil))))
private def rt89 : Cache := (.node 96468233 404617095544830 [1580535529471,6322142117887] rt86 rt88)
private def rt90 : Cache := (R 108527613 69648 (R 108526463 262224 (R 108513747 25088 (R 108505531 67586 .nil (L 108506821 4096)) (R 108526111 8224 (L 108513931 65568) .nil)) (R 108527409 8200 (R 108526779 128 (L 108526591 10272) .nil) (L 108527603 1024))) (R 111202941 3200 (R 109610881 2560 (R 108755499 8464 (L 108737631 32896) (R 109163611 4608 (L 108755687 16) .nil)) (R 109611939 65570 .nil (R 110350173 16 (L 109665789 256) (L 111188821 2048)))) (R 112263743 1048640 (R 111209729 32768 (L 111206083 16384) (L 111230319 768)) .nil)))
private def rt91 : Cache := (R 112263933 65792 rt90 (R 113123327 8192 (R 112269303 296064 .nil (R 112287743 524288 (R 112286221 1026 (L 112274037 80) .nil) (R 113123047 8194 .nil (L 113123071 33440)))) (R 113220837 2050 (L 113124883 4194304) (R 113909729 8192 (R 113232213 576 (L 113231949 32896) (L 113245989 8976)) (R 114793303 65536 (L 113917981 262152) .nil)))))
private def rt92 : Cache := (R 128077843 2056 (R 114819069 4333568 (R 114818303 16656 (R 114804399 1638656 .nil (L 114806623 526336)) (L 114818853 4168)) (R 123788461 2048 (R 123764127 153092640 (R 122737047 256 (L 121970319 258) .nil) (R 123787633 2056 (L 123774201 262) .nil)) (R 128051093 8192 (L 128050833 512) (R 128056527 4096 .nil (L 128064501 582))))) (R 130022401 262304 (R 129017487 131332 (R 129006853 262144 (L 128967613 16384) .nil) (R 129166767 1040 (R 129155031 32 (R 129059311 32800 (L 129059263 4104) .nil) (L 129155469 136)) (L 129171453 128))) (L 133152769 2099232)))
private def rt93 : Cache := (R 114800311 34494611458 rt91 rt92)
private def rt94 : Cache := (R 144702463 98304 (R 143572943 5136 (R 143477261 65536 (R 140146107 1024 (R 139085623 8192 (L 138960043 520) (R 140106693 640 (L 139086313 520) .nil)) (R 140161633 1048704 .nil (L 140181311 2048))) (R 143543759 65552 (L 143540861 16384) (R 143571459 1026 (L 143567911 2099232) (L 143572937 268435456)))) (R 144685617 598016 (R 144671081 32768 (R 143572991 131072 .nil (L 144660611 8256)) (L 144684993 11716)) (R 144685823 1048576 (L 144685663 1024) .nil))) (R 146252451 136 (R 146239407 12816 (R 144703073 65600 (L 144703051 10752) (R 146238327 160 (L 144994169 1040) .nil)) (R 146246403 2240 (L 146242783 2048) (L 146246561 2048))) (R 148270519 131072 (R 146275749 69632 (R 146274047 4096 .nil (L 146274367 8224)) (L 147133561 16384)) (L 148289863 10240))))
private def rt95 : Cache := (R 148305631 264192 rt94 (.node 149685121 2511299607003134 [299370241,306555127807,1226220511231,19619528179711,78478112718847] (R 149674143 2621568 (L 149661961 10240) .nil) (R 149685247 1048576 .nil (R 149786467 544 .nil (R 149790909 2048 .nil (L 149815293 8192))))))
private def rt96 : Cache := (.node 133168771 4468402471043070 [272729643007] rt93 rt95)
private def rt97 : Cache := (R 108505513 2048 rt89 rt96)
private def rt98 : Cache := (.node 76536631 1314889308364079102 [39186755071] rt83 rt97)
private def rt99 : Cache := (R 165019409 528384 (R 162650109 4096 (R 162623639 16384 (R 159894309 640 (R 159854159 33040 (L 157567273 1024) (L 159854231 2048)) (R 162614761 4098 (L 161379109 74) .nil)) (L 162644357 262148)) (R 163622533 8192 (R 162791217 65536 (L 162785663 1048596) .nil) (R 163756721 5184 (L 163745291 68) (L 163762563 8200)))) (R 165050591 4100 (R 165046269 33282 (R 165046207 131104 (L 165034567 262146) (L 165046261 139264)) .nil) (R 166812519 272 (R 166701559 4098 (R 165050661 91712 .nil (L 165051247 65536)) (L 166783319 131328)) (R 168403959 104 (R 166844201 16384 .nil (R 168403383 128 (L 168402679 2056) .nil)) (R 168426927 100 .nil (L 169684989 2097664))))))
private def rt100 : Cache := (R 170734441 526336 rt99 (R 172078957 2105344 (R 172077953 196880 (L 170766199 512) .nil) (R 179725197 64 (R 172194433 1050624 (L 172193349 1032) (R 172206927 8480 (R 172195393 16384 .nil (L 172199393 1024)) .nil)) (R 186837809 262144 (R 185522761 4136 (L 185445527 4096) (R 185683623 128 (L 185522781 1026) (L 185683749 8))) (R 186885143 36864 .nil (L 186907223 4416))))))
private def rt101 : Cache := (R 157567227 5120 (R 153047683 131072 (R 150976367 16384 (R 150964223 16777280 (R 150964027 262144 .nil (L 150964031 16384)) (R 150966271 16777248 .nil (L 150975647 32772))) (R 150994647 10485764 .nil (R 151895047 1048576 (R 151868251 8192 .nil (L 151887871 2050)) .nil))) (.node 153073189 321017744457726 [4898342047] (L 153064063 18568) .nil)) rt100)
private def rt102 : Cache := (R 199728201 4202498 (R 195034341 17042564 (R 194961407 1088 (R 193351687 8192 (R 186908671 131584 .nil (L 193334189 20480)) (R 193510281 6148 (R 193472023 34824 .nil (L 193486847 1024)) .nil)) (R 195011049 36992 (R 194983043 16384 (L 194975743 2056) (L 194991457 4608)) (R 195033647 260 (R 195011139 2048 (L 195011111 512) .nil) (L 195033983 2304)))) (R 199621133 20800 (R 195034351 32928 .nil (R 195034547 524292 .nil (L 195034577 256))) (R 199721089 32800 (R 199717149 4098 (L 199708897 256) .nil) .nil))) (R 201261061 2685009920 (R 199753347 8196 .nil (L 199753471 17309696)) (R 201281407 1048608 .nil (L 201325001 524292))))
private def rt103 : Cache := (R 217028529 256 (R 215210561 2048 (R 213137297 1024 (R 211526561 68 (R 201326143 2097152 .nil (L 210192561 1024)) (R 213104179 24578 .nil (L 213112043 2048))) (R 215152393 16384 (L 213190441 65672) (R 215183147 32768 (L 215181741 134152) .nil))) (R 217010793 4096 (R 216840343 2621440 (L 215315673 8324) .nil) (R 217011071 32768 (R 217011049 264200 .nil (L 217011061 262144)) (R 217013761 2592 (L 217013371 2105472) (L 217027471 256))))) (R 220034833 65536 (R 217466973 131072 (R 217055231 524288 (R 217052911 6274 (L 217047549 528) (L 217054611 264)) .nil) (R 218350519 131074 (L 217480299 128) (R 219220611 36 (L 219188383 1050624) (L 219359223 336)))) (R 220068209 32768 .nil (R 224526721 66176 (R 222405879 896 (R 222369923 2048 .nil (L 222377637 130)) (R 222461003 320 .nil (L 222461879 512))) (R 224527871 32768 .nil (L 224534367 4342016))))))
private def rt104 : Cache := (R 201325053 25169924 rt102 rt103)
private def rt105 : Cache := (R 186907913 4198656 rt101 rt104)
private def rt106 : Cache := (R 229600621 33587234 (R 226492401 16450 (R 224575479 164352 (R 224538623 8192 .nil (L 224572441 16514)) (R 226455543 2320 (R 226246093 65536 (L 226246087 2048) (L 226267033 1048576)) (R 226491981 384 (R 226463469 2176 .nil (L 226491753 64)) (L 226492127 131072)))) (R 227797741 66088 (L 227693069 131072) (R 227835841 4096 (R 227816283 520 (L 227806939 544) .nil) (R 229566853 131072 (L 227839351 66) .nil)))) (R 245431183 2048 (R 229637487 1024 (R 229609893 134217728 (R 229601921 2112 .nil (L 229608871 40962)) (R 229636607 4416 (L 229610047 131584) .nil)) (R 229637851 32770 (L 229637633 32772) (L 242080149 130))) (R 258034971 4096 (R 247575193 512 (R 247528231 4736 (R 247337239 24576 (L 245474837 256) .nil) (L 247543581 18944)) (R 256101663 1172 (R 250052083 256 (L 247576853 532) .nil) (L 256101977 33028))) (R 258118437 2097664 .nil (L 259979263 1572992)))))
private def rt107 : Cache := (.node 260045791 558444083903725566 [8321465311,133143444991,532573779967,34084721917951,2181422202748927] rt106 (.node 266305411 1116965850578942 [532610821,34905182830591,139620731322367] (L 260046847 33554432) (R 286910441 524288 (R 280305937 16384 (R 277938421 2048 (L 277885057 16386) (R 278172291 544 (L 277943063 16) (L 278172579 1152))) (R 286908991 34078848 (R 280361881 2048 (R 280360869 136 (L 280328781 81926) .nil) (L 280362977 1024)) .nil)) (R 287144489 16777216 (R 287142809 1024 (L 286922539 96) (R 287142917 1024 .nil (L 287142931 514))) (L 287145967 262690)))))
private def rt108 : Cache := (R 299370241 34078722 (R 292297601 65536 (R 289404767 2048 (R 289404699 36866 (R 289371211 16904 (L 289363457 1024) (L 289371371 4160)) (L 289404743 4100)) (R 290015041 16384 (L 289959083 528) (R 292263071 786496 (L 290208081 64) .nil))) (R 294297823 131072 (R 292443273 8669376 (L 292298623 16384) (R 292493153 2064 .nil (L 292504871 2052))) (R 296613673 524288 (L 296503807 16416) (L 299317831 1152)))) (R 301689761 524288 (R 299569251 1152 (R 299423743 524288 (R 299389241 8196 .nil (L 299395909 133120)) (L 299425663 10248)) (R 299572807 131072 (L 299569583 8192) (R 299575681 24576 .nil (L 299630211 8224)))) .nil))
private def rt109 : Cache := (R 301895687 66560 rt108 (.node 306151423 10272737104756734 [] (R 301987503 49168 (R 301928447 524304 .nil (R 301932031 4202496 .nil (R 301934583 32768 .nil (L 301940733 1040)))) (R 303792127 268435456 (R 301989307 262144 .nil (L 301989503 8448)) .nil)) (.node 306181783 642109738582014 [] .nil (R 325300201 41088 (R 325246127 1028 (R 319788219 90 (L 312672603 36) .nil) (L 325296771 2568)) (R 325582839 514 (L 325529649 544) .nil)))))
private def rt110 : Cache := (R 289342139 65536 rt107 rt109)
private def rt111 : Cache := (R 224537463 53248 rt105 rt110)
private def rt112 : Cache := (R 333629187 1060 (R 330058039 66048 (R 330022789 139264 (R 327513569 1024 (R 327479533 1024 (L 327275947 512) (L 327490833 256)) (R 327514181 16384 .nil (L 327525761 1024))) (R 330037649 131328 .nil (L 330051103 512))) (R 330092849 1024 (R 330092537 81924 (R 330069133 4096 .nil (L 330069407 4096)) .nil) (R 333403117 65570 (R 330798551 32832 .nil (L 333367583 2048)) (R 333608823 320 (L 333566703 144) (L 333625007 256))))) (R 344046631 8200 (R 341468887 262144 (R 339374649 4096 (L 339369981 516) (L 341464867 8192)) (R 341701247 8208 (L 341484071 8192) (L 341729187 64))) (R 344413781 9216 (R 344387111 3072 (R 344387063 2052 (L 344377763 1040) .nil) (L 344413197 262146)) (R 344456559 4128 (R 344454911 3140 (L 344415167 1024) .nil) .nil))))
private def rt113 : Cache := (R 344457207 49188 rt112 (R 373814461 32768 (R 373722929 135440 (R 373683421 136 (R 370892959 65570 (L 368211141 96) (R 371367279 2568 (L 371354481 128) .nil)) (R 373719169 6144 .nil (L 373720169 1024))) (R 373771711 2050 (L 373769573 192) (L 373814423 50240))) (R 373816831 65536 (R 373815803 65536 .nil (L 373816631 16452)) (L 382858391 81984))))
private def rt114 : Cache := (R 399506313 2098200 (R 390000641 8192 (R 387022721 16384 (R 386699317 16896 .nil (R 387020559 1024 (R 386705377 514 .nil (L 386990209 8192)) (R 387020833 2056 .nil (L 387021197 64)))) (R 389990407 270338 (L 389982883 2097280) .nil)) (R 399195053 525312 (R 390067203 64 (L 390022067 8192) (L 390068663 5246976)) (R 399458307 262144 (R 399456401 128 (R 399450497 16400 (L 399434297 516) .nil) (L 399456529 4224)) .nil))) (R 402651967 1049088 (R 402650111 8389632 (R 402603647 135168 (R 402513931 131072 (L 399506567 1024) .nil) .nil) .nil) (R 420458921 128 (R 420434561 2048 (R 416896091 8196 (L 416895653 2052) .nil) (R 420438321 32832 .nil (L 420438527 192))) (R 426375991 512 (R 426208357 32770 (L 423054199 262146) (L 426233053 256)) (L 426383729 2048)))))
private def rt115 : Cache := (.node 385875209 12947823460876286 [] rt113 rt114)
private def rt116 : Cache := (R 434104553 16384 (R 433733263 536903808 (R 430365673 2048 (R 430364201 1024 (L 430363487 4096) .nil) (R 430631277 12304 (L 430424369 1280) (R 430718829 2186 .nil (L 433634821 264)))) (R 434049023 21233664 (R 434022143 2097152 .nil (R 434026721 8256 .nil (L 434028031 522))) (R 434056851 32812 (L 434054979 160) .nil))) (R 436654321 10240 (R 434110441 16384 (R 434107151 512 (L 434105821 139264) (L 434109199 2560)) (R 434110463 266500 .nil (L 435022117 2048))) (R 436700041 524288 (L 436698263 8192) (R 436701037 34930163746 .nil (L 438448097 512)))))
private def rt117 : Cache := (R 449077247 16384 (R 449055363 18432 (R 444833353 16392 (R 441083593 32776 (L 441047093 64) (R 444811557 96 (L 441447863 8208) .nil)) (R 449022429 65672 (L 448958207 768) .nil)) (R 449071157 1130496 (R 449055741 16416 .nil (L 449055743 4160)) (L 449077183 1024))) (R 452984801 256 (R 452588163 17412 (R 449149453 6152 (L 449144881 10248) (R 452507593 1024 (L 449149951 10240) (L 452536367 16384))) (R 452904961 1568 (L 452883159 16) .nil)) (R 455685141 2050 (R 455607881 1024 (L 455595409 66080) (R 455638789 1024 (R 455630081 4096 .nil (L 455632439 528640)) (L 455639297 768))) (R 459143049 2048 (L 459124363 8192) (L 459173431 4096)))))
private def rt118 : Cache := (R 440084369 32768 rt116 rt117)
private def rt119 : Cache := (R 495138807 1536 (R 459259903 2097152 (R 459219567 3584 (R 459201241 131072 (L 459192189 2064) (L 459218471 8192)) (L 459219713 2048)) (R 487933071 1156 (R 459275701 8232 (L 459274901 8192) (L 479267161 520)) (R 494726273 49216 (R 490949651 512 (L 490884193 128) .nil) (R 495058227 276 .nil (L 495138751 256))))) (R 516069947 1049600 (R 495155569 256 (R 495147007 65536 .nil (R 495151983 64 (L 495151919 64) (L 495152503 72))) (R 516026527 16386 (R 512203323 2064 .nil (L 512228663 32)) .nil)) (R 519958657 65538 (R 516236871 2112 (L 516233859 2048) (R 519825433 8320 (L 516685167 70) .nil)) .nil)))
private def rt120 : Cache := (R 519962623 4196360 rt119 (R 520092673 2129928 (R 520029463 33554432 (L 520022017 33554464) .nil) (L 532610821 8527904)))
private def rt121 : Cache := (R 459182263 32768 rt118 rt120)
private def rt122 : Cache := (R 426384823 4096 rt115 rt121)
private def rt123 : Cache := (R 578813951 8650752 (R 573915113 131072 (R 573814837 4096 (R 560723739 32776 (R 560655429 2050 .nil (R 560720033 512 .nil (L 560721669 104))) (R 560725831 65536 (L 560725303 8328) (R 560726013 272 (L 560725993 2048) (L 573810049 256)))) (R 573817961 65536 .nil (L 573820927 4194304))) (R 578713601 524292 (R 574291933 65672 (R 574210561 524288 .nil (R 574271647 1536 .nil (L 574285861 512))) (L 578626063 524288)) (R 578719721 8192 .nil (R 578807743 1048576 (L 578739971 540672) (L 578809397 131072))))) (R 593157193 32768 (R 584876291 2048 (L 584594051 65540) (R 585103053 4096 (R 584992537 2560 (R 584957663 524288 (L 584883647 1040) .nil) (R 585097441 2097152 (L 584994301 512) (L 585103023 2048))) (R 593006959 65536 (R 588593311 4264 (L 588587977 393216) .nil) (R 593078401 64 (L 593007031 4128) .nil)))) (R 598740481 545398786 (R 593229463 65664 (R 593159041 8192 .nil (L 593227273 2176)) .nil) .nil)))
private def rt124 : Cache := (R 560611223 2048 (.node 536866807 18446603026983550974 [70368206127103] .nil (R 560513427 164 (R 555770113 4096 (L 555748931 576) (L 560493463 1024)) (R 560584681 4096 (L 560580737 2052) .nil))) rt123)
private def rt125 : Cache := (R 650525633 1024 (R 650459113 2048 (R 645542453 1024 (R 639553777 512 (R 639312537 1312 (L 630269161 2048) .nil) (R 639578089 2080 (L 639576871 256) .nil)) (R 645646913 2048 (L 645545223 526336) (R 645653033 512 (L 645652687 8192) .nil))) (R 650468083 524288 .nil (L 650521029 557056))) (R 651142647 64 (R 650592391 2048 (L 650577427 1026) (R 650599297 262176 .nil (L 651086199 6160))) (R 654620429 4096 (R 651165693 4104 (L 651165677 3076) .nil) (R 655051703 2048 (R 654923743 256 .nil (L 655051557 64)) (L 660050773 2048)))))
private def rt126 : Cache := (R 660075271 65538 rt125 (R 667217637 128 (R 660204627 148 (R 660185047 1024 (R 660184831 6422664 (R 660138463 4096 .nil (L 660138487 4098)) (L 660185023 4096)) (L 660186089 65536)) (R 660209591 786432 (L 660208127 8192) (R 661595951 512 .nil (L 666806527 65536)))) (R 688232393 786432 (R 682972597 256 (L 678757361 1088) (L 683393223 4112)) (R 688774199 131072 .nil (L 688829679 80)))))
private def rt127 : Cache := (R 688831361 256 rt126 (R 747632549 8192 (R 747355031 3076 (R 741790871 4100 (R 736327129 128 (R 688912461 140 (L 688840703 32768) (L 736293549 136)) (R 741691711 2048 (L 736448017 256) (L 741785887 16384))) (R 741793513 1024 .nil (L 741793769 2048))) (R 747631721 201326596 (L 747542711 4096) .nil)) (R 765716759 4112 (R 747633631 74242 (L 747633239 8192) (L 765626231 8196)) (R 771649537 2228224 (L 771610601 16384) .nil))))
private def rt128 : Cache := (R 612366631 262144 (.node 603454337 20248567515971582 [2413817347] (R 603378371 263168 (R 603319813 32768 (R 599139137 17408 (R 598769663 2048 .nil (L 598867943 16400)) (R 599260413 66560 (L 599163267 128) .nil)) .nil) .nil) (R 603971551 167772160 (R 603897857 131328 (R 603783183 4294784 .nil (L 603856831 131072)) (R 603906047 5574676 (R 603902587 1048578 .nil (L 603905023 32768)) .nil)) (R 603975159 2097152 .nil (R 607551487 2097152 (R 603978587 32768 .nil (L 607501897 524288)) (L 607576063 65544))))) rt127)
private def rt129 : Cache := (R 598766591 512 rt124 rt128)
private def rt130 : Cache := (R 532672417 8388608 rt122 rt129)
private def rt131 : Cache := (R 327255569 512 rt111 rt130)
private def rt132 : Cache := (.node 150862721 20248451652517886 [] rt98 rt131)
private def rt133 : Cache := (R 798355423 1048584 (R 780137373 3227648 (R 779844761 512 (R 773211937 8194 (L 773209813 648) (R 773406817 262178 .nil (R 779810849 4096 (R 773410753 1024 .nil (L 774044671 1152)) .nil))) (R 779980813 262272 (R 779943551 256 .nil (L 779965951 1032)) (R 780137363 12304 (L 780013537 128) .nil))) (R 798353461 33280 (L 780140541 10816) .nil)) (R 805169153 131076 (R 798916233 2316 (R 798489101 16448 (L 798388583 8208) (R 798835969 544 .nil (L 798852227 4112))) (R 799014911 2098176 (R 799012499 8192 .nil (L 799013387 4096)) (L 804978721 512))) (R 805300211 65536 (R 805300007 132096 (R 805300003 32768 (L 805203967 4096) .nil) .nil) (L 805304831 131136))))
private def rt134 : Cache := (R 860731323 67592 (R 860690153 8192 (R 846106207 514 (R 840358199 128 (L 840357761 4096) (L 840917811 64)) (R 852464663 516 (R 852448241 512 (L 852416713 4096) .nil) (L 852555881 512))) (R 860726973 2320 (L 860725301 4160) .nil)) (R 868214097 576 (R 868048901 5120 (R 861433467 5124 (L 861262691 512) (L 868043161 4224)) (R 868113679 1152 (R 868056041 12582912 .nil (L 868056061 1154)) (L 868211711 8192))) (R 873393097 32768 (R 870045123 1024 (L 868219249 1024) (L 870045377 1280)) (L 873402073 4096))))
private def rt135 : Cache := (R 876717851 1024 rt134 (R 880176001 4194306 (R 880167059 32768 (R 876892803 4104 (R 876752381 4096 .nil (L 876789213 32)) .nil) .nil) (R 880185343 131080 .nil (L 880272763 262144))))
private def rt136 : Cache := (R 880273663 262152 rt135 (R 880279529 33619968 (L 880277873 213312) (R 898110337 131584 (R 897916289 36864 (R 889816033 262144 (L 881983007 5184) (R 889844231 516 (L 889841019 256) (L 897911813 128))) (L 897965311 32768)) (R 898110723 49300 .nil (R 904984351 10240 (L 898190773 64) .nil)))))
private def rt137 : Cache := (R 833792159 512 rt133 rt136)
private def rt138 : Cache := (R 1032056737 262146 (R 1000887561 4096 (R 989134067 65792 (L 981766707 128) (R 990191929 8736 (R 990112947 1040 (L 990112943 2064) .nil) (R 990314473 32768 (L 990303911 64) .nil))) (R 1031931007 1048576 (R 1024408289 2048 (R 1024406661 2048 (L 1024406651 512) .nil) (R 1031724523 520 .nil (L 1031921983 32768))) (R 1032052927 4098 .nil (L 1032053023 4096)))) (R 1039980547 4128 (R 1039786243 2048 (R 1032474551 65600 (L 1032139893 272) (R 1033140019 4232 .nil (L 1033191703 128))) (R 1039794337 512 .nil (L 1039917313 8192))) (L 1040179177 270336)))
private def rt139 : Cache := (R 981723053 589840 (R 910628791 32768 (R 905182463 4096 (R 905182081 35684352 (R 905069283 8448 (L 905035903 16384) .nil) .nil) (R 910622773 8192 (R 905822199 32770 .nil (L 905967921 131074)) .nil)) (R 918439061 8192 (R 918346789 32800 (R 911376381 786442 (R 911343847 1024 (L 910667189 16) .nil) .nil) (L 918396929 4112)) (R 918454269 4128 .nil (R 918550531 16386 (R 918545349 128 .nil (L 918545567 2048)) (R 975715361 64 (L 918550823 1024) .nil))))) rt138)
private def rt140 : Cache := (R 1157480671 2048 (R 1148350129 2088 (R 1121345921 4096 (R 1121222423 512 (R 1120988431 1184 .nil (L 1121168787 36)) .nil) (R 1121450493 1152 (R 1121447409 1792 (L 1121443383 64) .nil) (R 1121452001 512 .nil (L 1121452009 128)))) (R 1148583913 264320 (R 1148583809 524288 (L 1148575173 256) .nil) (R 1157439487 524320 (L 1157368073 512) (L 1157445637 1024)))) (R 1168936453 32768 (R 1159828399 1024 (R 1157625627 66052 .nil (L 1159804021 4098)) (R 1160060641 6272 .nil (L 1161062499 384))) (R 1177037119 532608 (R 1169971217 32768 (L 1169911937 64) (L 1169971221 256)) (R 1186028449 512 (L 1186007299 128) (L 1186155319 4096)))))
private def rt141 : Cache := (.node 1073733343 18014256221913086 [35184094183423] .nil rt140)
private def rt142 : Cache := (R 1073602561 524290 rt139 rt141)
private def rt143 : Cache := (R 904997921 1048576 rt137 rt142)
private def rt144 : Cache := (R 1206762497 131072 (R 1197480961 16809984 (R 1186463713 32768 (R 1186458853 4104 (R 1186312123 64 .nil (L 1186454473 384)) (L 1186461481 8192)) (R 1197335807 16384 .nil (L 1197338273 2048))) (R 1197481951 1048576 .nil (R 1197734413 640 (R 1197539327 4096 (L 1197539263 4104) (L 1197548773 1024)) (R 1198278527 2359296 (L 1198278401 8192) (L 1198326407 8192))))) (R 1206907523 1114116 .nil (R 1224579073 524296 (R 1215159241 16896 (R 1207805173 6144 (L 1207721987 512) (L 1207956031 4096)) (L 1224512503 16384)) .nil)))
private def rt145 : Cache := (R 1224734359 1048576 .nil (R 1301154853 98432 (R 1224734431 4194304 .nil (R 1300918249 2048 (R 1291295349 64 (L 1278833833 8192) .nil) (L 1300918271 512))) (R 1302331389 130 (R 1301199789 393216 .nil (R 1302319103 32772 (R 1302106889 768 .nil (L 1302147071 1024)) (R 1302329713 2048 (L 1302322167 592) (L 1302331323 144)))) (R 1310100503 832 (R 1310054657 256 (R 1309962963 1280 .nil (L 1309963217 128)) (R 1310100123 576 (L 1310056793 1024) (L 1310100377 1040))) (R 1320150541 1024 (L 1320149009 256) .nil)))))
private def rt146 : Cache := (R 1366129519 32768 (R 1323190751 4096 (R 1320369151 139272 (R 1320260993 1024 .nil (L 1320268673 256)) (R 1320417649 4224 (R 1320370147 4128 .nil (L 1320372223 1024)) .nil)) (R 1357513571 5124 (R 1334434671 196 (R 1323191941 96 .nil (L 1333180699 512)) (L 1334500059 512)) (R 1365731711 2048 .nil (L 1365943223 2052)))) (R 1377810103 32776 (R 1377563071 2048 (R 1376380763 1024 (L 1366786319 4096) (R 1377429147 256 .nil (L 1377548251 1024))) (L 1377658701 1024)) (R 1377828791 4160 (R 1377819647 132 (L 1377819643 264192) (L 1377824849 512)) (R 1377828827 4164 .nil (L 1483571743 2048)))))
private def rt147 : Cache := (R 1483578821 1024 rt146 (R 1495263487 16384 (R 1495263281 147456 (R 1495084709 2048 (R 1484182199 512 (L 1484125873 520) (L 1495078261 17056)) (R 1495245823 1048576 (L 1495085399 64) .nil)) .nil) (R 1531249541 16388 (L 1495267261 65544) (L 1531428991 34818))))
private def rt148 : Cache := (R 1320231301 18440 rt145 rt147)
private def rt149 : Cache := (R 1224596353 262144 rt144 rt148)
private def rt150 : Cache := (R 1543492073 4194368 (R 1543204867 393216 (L 1531442327 4112) (L 1543221247 1026)) (R 1559887869 2048 (R 1547894783 772 (R 1546489229 1024 (L 1546423873 16384) (R 1546815541 8192 .nil (L 1547776183 256))) (R 1548209841 10308 (R 1548085169 512 (L 1548079581 32) (L 1548091361 1088)) (R 1559836703 16384 (L 1559805943 128) (L 1559875971 516)))) (R 1560138113 2048 (R 1560020993 8464 (R 1559939077 8192 (L 1559930881 2048) .nil) (L 1560088389 512)) (R 1560278019 4098 (L 1560271871 147460) (R 1560281087 32772 (R 1560279103 4096 (L 1560278063 128) .nil) .nil)))))
private def rt151 : Cache := (R 1596516001 1048576 rt150 (R 1610283007 16777216 (R 1598017251 648 (R 1596976679 32768 (R 1596518101 8320 .nil (L 1596784781 512)) (R 1597832339 32768 (L 1597671811 64) (L 1597832463 266244))) (R 1610251231 4194336 (L 1610147873 32768) .nil)) (R 1610416127 196612 (R 1610407423 2176 .nil (L 1610409967 4096)) .nil)))
private def rt152 : Cache := (R 1736423407 524288 (R 1734916111 131104 (R 1705523497 32800 (R 1705333363 16392 (L 1705111739 272) (L 1705478113 512)) (R 1705539223 256 .nil (R 1721453883 200 .nil (L 1721462527 1026)))) (R 1736088391 32768 (R 1735878189 512 .nil (L 1736088383 260)) (R 1736219929 2056 (L 1736112121 131072) (L 1736223241 1024)))) (R 1746786121 65568 (R 1736441807 4096 (R 1736441741 4100 (R 1736438521 2080 (L 1736436773 272) .nil) .nil) (R 1736441853 528 (L 1736441851 4096) (R 1746591503 128 (L 1739731817 64) .nil))) (R 1746804079 32768 .nil (R 1753782153 36 .nil (L 1754847387 3136)))))
private def rt153 : Cache := (R 1705107841 4720680 (R 1610600421 335544448 .nil (R 1681734277 512 (R 1680691351 128 (L 1667582611 4106) (L 1680717793 1024)) (R 1692213151 128 (R 1692212413 1032 (L 1681833669 16) .nil) (L 1704896321 128)))) rt152)
private def rt154 : Cache := (R 1809959439 8194 (R 1760559103 65536 (R 1760352001 66048 .nil (L 1760554067 66560)) (R 1796219903 32768 (R 1779688389 1408 (R 1779247031 32 (L 1763898781 288) (L 1779331273 384)) (R 1779695551 1056 (R 1779693353 65536 .nil (L 1779695543 836)) (L 1796219647 512))) (R 1796302901 1024 (R 1796221443 640 .nil (L 1796222849 144)) (R 1796376401 512 .nil (L 1796590197 64))))) (R 1821053473 1024 (R 1810070657 16777216 (R 1809972991 4096 (R 1809969151 2048 (L 1809960161 256) .nil) (L 1809973183 2048)) (R 1810363011 262664 (R 1810135113 2064 .nil (L 1810352651 2048)) (R 1811718141 640 (L 1811644397 8192) .nil))) (R 1821556663 32768 (L 1821248311 1184) (R 1822381801 8706 .nil (L 1822381927 65538)))))
private def rt155 : Cache := (R 1760342513 16778260 rt153 rt154)
private def rt156 : Cache := (R 1610600063 524288 rt151 rt155)
private def rt157 : Cache := (R 1531433437 40960 rt149 rt156)
private def rt158 : Cache := (R 1186164079 65538 rt143 rt157)
private def rt159 : Cache := (R 1980628919 1024 (R 1963449337 128 (R 1837101061 2138112 (R 1836806071 4096 (R 1822686601 16384 (L 1822654461 1538) .nil) (R 1837092847 8192 (L 1836806143 4096) (L 1837099893 384))) (R 1963422991 32896 (R 1951404249 393472 (L 1936627359 512) (R 1951430699 8192 .nil (L 1951732281 514))) (L 1963446083 8452))) (R 1978908017 2425856 (L 1978268111 2048) (R 1980624383 65536 (R 1980346261 640 (L 1980225813 32) (L 1980528401 8192)) (L 1980625289 8448)))) (R 2064113473 4096 (R 2064113347 8192 (R 2063858077 288 (R 2048910271 1026 .nil (L 2049022673 13312)) (L 2064105727 512)) .nil) (R 2064874433 256 (R 2064529133 65552 (L 2064117919 4096) .nil) (R 2079584707 32768 (L 2079326563 512) (L 2079833983 2048)))))
private def rt160 : Cache := (R 2079846529 32768 rt159 (R 2080366303 4194432 (R 2080358881 32896 (L 2080112641 65544) .nil) (R 2130702241 524288 (L 2130434143 8192) .nil)))
private def rt161 : Cache := (R 2147074051 131074 rt160 (.node 2147477503 4611672822140370942 [70368542818303] (L 2147205121 131200) .nil))
private def rt162 : Cache := (R 2315251711 133128 (R 2314760197 4096 (R 2242895163 1048576 (R 2242334849 1024 (R 2225075133 512 .nil (L 2225372613 136)) (R 2242444861 16416 (L 2242338701 65536) .nil)) (R 2297164951 2568 (R 2296697591 65536 (L 2242895209 258) .nil) (R 2314749967 8224 (L 2314588207 512) .nil))) (R 2314878953 132096 (L 2314854403 4096) (R 2315231231 516 (R 2314993663 2184 (L 2314964329 8354) (L 2315230207 16416)) (R 2315237523 1024 .nil (L 2315251231 16512))))) (R 2372664193 4096 (R 2339940359 2048 (R 2338376203 65664 (R 2319647711 16384 (L 2319635811 392) (L 2337868303 4096)) (R 2339813367 20852 (L 2339542217 128) .nil)) (R 2372039881 96 (R 2354379721 16384 (L 2339942439 2048) (L 2354388919 512)) (R 2372635561 1152 (L 2372328157 33280) .nil))) (R 2372918071 131072 (L 2372890111 262144) (R 2372920699 2048 (L 2372918143 65536) .nil))))
private def rt163 : Cache := (R 2372922889 544 rt162 (R 2413523843 12582912 (R 2395080461 1028 (R 2395060383 1024 (L 2394525437 12292) (L 2395066269 2064)) (R 2413293061 6152 (R 2396582329 256 .nil (L 2397044733 2180)) .nil)) (R 2430031081 4098 (R 2415427583 2167808 (R 2413817347 2097184 .nil (R 2415427327 16384 (L 2415378047 8208) .nil)) (R 2415624187 8704 (L 2415616001 279552) (L 2415900021 1218))) (R 2449008643 8192 (R 2430318409 16384 (L 2430205951 2050) (L 2448903073 131072)) (R 2449165183 8192 (L 2449024951 258) .nil)))))
private def rt164 : Cache := (R 2640402689 1280 (R 2618051893 262280 (R 2582193969 32 (R 2582070401 256 (L 2582066089 512) (R 2582070459 384 .nil (L 2582180919 64))) (R 2601836521 64 (L 2582618089 2048) (L 2601872309 1040))) (R 2620107409 65536 (L 2619924529 65536) (L 2620109441 2112))) (R 2640739327 262144 (R 2640555263 1024 (R 2640501177 36 (R 2640464863 4096 (L 2640407153 272) .nil) (L 2640528003 2048)) (R 2640556029 8464 .nil (L 2640716417 32))) (R 2640832511 4096 (L 2640820969 520) (R 2640838583 512 (L 2640833619 32) .nil))))
private def rt165 : Cache := (R 2640838587 272 rt164 (R 2752373047 2048 (R 2715025991 16384 (R 2667223849 256 (L 2646383809 4104) (R 2694795577 64 (R 2668866689 128 .nil (L 2693748867 530)) (L 2714993763 36))) (R 2731755703 16384 (L 2731547509 557186) (L 2731886373 128))) (R 2755362807 4096 (R 2755093511 512 (L 2753247247 262144) (R 2755134391 2048 (L 2755127383 256) (L 2755353473 16388))) (R 2945309141 1024 (R 2755636047 130 (L 2755505633 192) (L 2755652399 4096)) (R 2966804773 1152 .nil (L 2967157619 128))))))
private def rt166 : Cache := (R 3096170211 10374 (R 3086983363 2097280 (R 3062513687 65536 (R 2970205101 96 (L 2967402201 1024) (R 2990526883 32768 (L 2990521087 32768) (L 3062504923 4096))) (R 3062881733 8192 (L 3062857981 262144) .nil)) (R 3093627391 10274 (R 3086984191 8388608 .nil (R 3093369869 327680 (L 3092981503 16384) .nil)) (R 3096070529 16777472 (L 3095548927 512) (L 3096166663 512)))) (R 3192837091 8388736 (R 3119814667 4096 (R 3119771777 16640 (R 3096178847 4160 .nil (L 3096182657 32)) .nil) (R 3120054241 6178 (L 3120035843 49152) (R 3120169313 1104 (L 3120054271 8200) (L 3120556037 16384)))) (R 3193432117 4096 (L 3193030111 2560) .nil)))
private def rt167 : Cache := (R 2967170977 256 rt165 rt166)
private def rt168 : Cache := (R 2449454191 2148016130 rt163 rt167)
private def rt169 : Cache := (R 3506871373 1152 (R 3472172713 640 (R 3443360057 1024 (R 3442760681 65536 .nil (L 3442919477 320)) (R 3469842583 16384 (R 3445050387 130 .nil (L 3445050641 65600)) (L 3472172621 2052))) (R 3472876881 4194 (R 3472187399 16384 (L 3472177129 16512) (R 3472439881 256 (R 3472213951 33288 .nil (L 3472224233 20480)) (L 3472835551 16384))) (R 3493572169 1536 (R 3480176033 516 (R 3479602669 544 (L 3479596259 1280) .nil) (L 3480181889 512)) (R 3506809359 1024 (L 3493586081 66560) .nil)))) (R 3520680193 1048576 (R 3510005769 520 (R 3507582047 128 (L 3507289217 1024) (L 3507583873 4104)) (R 3520668163 4096 (L 3520096709 128) .nil)) (R 3520960273 2097152 (L 3520683347 33024) (L 3521080831 532608))))
private def rt170 : Cache := (R 3442759553 512 (R 3220807683 1152 (R 3220545541 33554464 (R 3195664931 128 (R 3195539329 16384 (L 3193568039 8192) .nil) (R 3220289603 4352 (R 3196050503 2048 (L 3196035263 528) .nil) .nil)) (R 3220695041 32768 (L 3220676611 16898) .nil)) (R 3221219327 32836 (R 3221200029 10256 (L 3220827647 4112) (L 3221200127 256)) (R 3442757783 9296 (R 3410221937 256 (R 3363506361 256 (L 3361399967 65536) .nil) (R 3411029513 272 .nil (L 3442012927 1026))) .nil))) rt169)
private def rt171 : Cache := (R 3592442883 256 (R 3591715067 2048 (R 3559391159 16384 (R 3558662473 128 .nil (L 3559391139 2048)) (R 3591661061 4096 .nil (L 3591665537 768))) (R 3592007421 258 (R 3591855101 16384 .nil (L 3591860093 320)) (R 3592179431 2048 (L 3592173341 3072) (L 3592371137 512)))) (R 3620724871 131072 (R 3619941893 2048 (R 3592442891 263168 .nil (L 3592445853 64)) (R 3620287491 130 (L 3620271377 320) (L 3620722569 256))) (R 3644763853 1048576 (R 3623018507 20480 .nil (R 3644763601 24704 (L 3642070813 256) .nil)) (L 3645375361 270346))))
private def rt172 : Cache := (R 3645505463 131076 rt171 (R 3674203077 53504 (R 3673462783 8388608 (R 3673438213 16384 (L 3673385623 8320) .nil) (R 3673789059 197248 (L 3673737219 258) .nil)) (R 3957809033 512 (R 3926892143 132 (R 3902754813 388 (R 3674203293 1024 .nil (L 3674205607 16384)) (R 3926752751 128 (L 3903464559 64) .nil)) (L 3957792919 2184)) (R 3957819319 2048 (L 3957816011 1024) (R 3960759321 386 (R 3960693903 344 (L 3960451623 128) .nil) (L 3960766241 512))))))
private def rt173 : Cache := (R 3960787333 67592 rt172 (R 4159689091 524320 (R 4128231901 512 (R 4128227329 16896 (R 4097823797 4352 .nil (L 4128178687 131072)) .nil) (R 4159168771 2184 (R 4133486373 32 (R 4128235711 256 .nil (L 4129393207 32768)) (L 4158645193 128)) (R 4159189249 32768 .nil (L 4159668223 65536)))) (R 4160716831 256 (R 4159700983 4194304 .nil (R 4159971331 640 .nil (L 4160217091 1536))) (R 4260888607 134217728 (R 4160741383 18432 .nil (L 4260632449 512)) .nil))))
private def rt174 : Cache := (R 3531111357 256 rt170 rt173)
private def rt175 : Cache := (R 3193438207 2097154 rt168 rt174)
private def rt176 : Cache := (.node 2147483647 9223372032559808510 [] rt161 rt175)
private def rt177 : Cache := (R 1822548353 516 rt158 rt176)
private def rt178 : Cache := (R 4630476219 544 (R 4629004403 1048592 (R 4594192769 65536 (R 4485789911 2048 (R 4485789843 4096 (L 4449856529 2048) .nil) (R 4590543871 67108864 (L 4485790461 290) .nil)) (R 4594335617 768 (R 4594326981 96 (L 4594300311 128) (L 4594329833 256)) .nil)) (R 4629614601 2148 (R 4629472361 8196 (L 4629426187 1024) (L 4629569023 524296)) (R 4629938177 8448 (L 4629820933 65536) (R 4630345217 32 (L 4629978497 256) (L 4630475023 4096))))) (R 4745271049 256 (R 4679663607 8450 (R 4640242657 8192 (R 4640238751 64 (L 4630502507 128) .nil) (R 4676744351 3076 .nil (L 4678936601 512))) (R 4708640329 512 (R 4679890913 1024 (L 4679884837 1024) (R 4680062979 2048 .nil (L 4708194991 128))) (L 4745268859 32770))) (R 4745835631 131200 (L 4745319043 8320) (R 4789335037 16896 (L 4789176661 512) .nil))))
private def rt179 : Cache := (R 4294434817 2097152 (.node 4261412863 2287828610167341054 [] .nil (L 4294148101 73760)) rt178)
private def rt180 : Cache := (R 5281490359 130 (R 5280595963 4096 (R 5235894193 64 (R 5204065793 4112 .nil (R 5208422409 2048 (L 5204799167 2048) (L 5208477489 80))) (R 5239348043 2068 (R 5236089031 8192 .nil (L 5236961909 128)) (L 5240412237 132))) (R 5281046663 192 (R 5281027539 4229120 (R 5280814283 1024 .nil (L 5280894469 32)) (L 5281032503 512)) (R 5281112063 2048 (R 5281056003 256 .nil (L 5281102721 32)) (L 5281480703 17408)))) (R 5461740283 520 (R 5281670573 64 (R 5281665023 5120 (L 5281492481 324) .nil) (R 5334416543 256 (L 5281677309 8352) (R 5429993281 2176 (L 5429918973 1024) .nil))) (R 5510232071 8192 (R 5463213443 512 (L 5462917501 130) (L 5467145781 514)) (R 5511299323 128 (R 5510611079 4096 .nil (L 5511053311 131072)) (R 5511299679 2048 .nil (L 5511304871 17408))))))
private def rt181 : Cache := (R 5165236017 608 (R 4898909623 524288 (R 4898413441 32768 .nil (L 4898908381 8224)) (R 4898937727 262144 .nil (R 5115323523 1048584 .nil (L 5164132801 4096)))) rt180)
private def rt182 : Cache := (R 4898342047 524288 (R 4831801263 8650816 (R 4827605921 32768 (R 4826581519 131072 (L 4793179009 1024) .nil) (R 4830849021 8192 (R 4827630091 34824 .nil (L 4830322801 288)) (R 4830920671 1048576 (R 4830883847 16384 (L 4830855151 512) .nil) (L 4831800041 128)))) (R 4860673921 4196864 (R 4860608503 524288 (R 4860052891 512 (L 4859800051 32) (L 4860411901 16384)) (L 4860664777 4096)) (L 4897796803 1032))) rt181)
private def rt183 : Cache := (R 4790151221 4096 rt179 rt182)
private def rt184 : Cache := (R 6125778943 1048576 (R 5980946431 65538 (R 5980919809 262144 (R 5978658841 512 (R 5936724051 163840 (R 5890338249 72 .nil (L 5934804333 256)) (L 5941873149 4608)) (R 5980339201 512 (L 5979566863 16392) (L 5980900801 4098))) .nil) (R 5981077481 262144 (L 5981053193 33028) (R 6125024453 4160 (L 6124998037 1024) .nil))) (R 6241087487 131076 (R 6239539587 4096 (R 6192340421 256 (R 6192340419 530 (L 6191097727 64) .nil) (R 6193587399 1280 (R 6192357601 138 .nil (L 6192365441 516)) (R 6238531969 264 .nil (L 6238754121 24648)))) (R 6239830021 32768 (L 6239802563 8196) (R 6240588161 68 (L 6240337923 64) (L 6241076643 64)))) (R 6386090677 8192 (R 6241098909 131104 .nil (L 6241099231 1026)) (L 6386843383 1048576))))
private def rt185 : Cache := (R 6386858143 65536 rt184 (R 6440960011 16384 (R 6391330817 512 (R 6386876413 4194432 .nil (R 6387874733 4096 .nil (L 6391329851 512))) (R 6440345761 1056 (R 6440329381 24576 (R 6392106723 320 (L 6392101007 532) .nil) .nil) (L 6440609921 16448))) (R 6441664507 32800 (R 6441383939 16384 (R 6441005023 131072 .nil (R 6441271103 17408 (L 6441222153 208) (L 6441353221 4616))) (R 6441656321 512 (L 6441615363 384) .nil)) (R 6442432509 524800 (L 6442431487 65538) .nil))))
private def rt186 : Cache := (R 7346726923 133120 (R 7289527711 32768 (R 7241459711 16384 (R 7241443987 1024 .nil (L 7241452041 8192)) (R 7247701899 288 .nil (L 7289518441 64))) (R 7290812801 32772 (R 7290750721 1572992 (L 7290221441 192) .nil) (L 7346129953 524288))) (R 7347624833 524304 (R 7347224503 520 (R 7347025929 2208 .nil (L 7347219871 258)) (R 7347233441 2048 .nil (L 7347495549 2176))) (R 7913072513 80 (R 7853784401 1024 (R 7348406081 128 (L 7348362573 32) .nil) (L 7854155679 16384)) (R 7921584009 4352 (R 7920925489 64 (L 7915554761 64) .nil) (R 7922515761 2560 (L 7922352127 131072) .nil)))))
private def rt187 : Cache := (R 7240573831 288 (R 7183428983 16384 (R 7041482743 524288 (R 7041482729 2048 (R 7041480703 16384 (L 7041370051 512) .nil) .nil) (R 7042189303 262144 (L 7042181009 768) (R 7117992579 1024 (L 7116988051 128) (R 7183331201 1028 (L 7118754213 32) .nil)))) (R 7240281089 16400 (R 7239892991 16384 (R 7185198807 512 (L 7184879551 33408) (L 7185509431 256)) .nil) (L 7240571529 64))) rt186)
private def rt188 : Cache := (R 7041087793 4096 (.node 6442450941 432345564026241022 [206158430111,3298534881791,844424929738751] .nil (R 6943600801 2048 (R 6885515543 1024 (R 6768859081 512 (R 6670347713 16384 .nil (R 6722844823 128 .nil (L 6728542721 196))) (R 6821885713 512 .nil (L 6821971393 64))) (R 6885521281 262152 .nil (R 6938864503 264 (L 6886746089 8208) .nil))) (R 6945599489 65536 (R 6944354303 16448 (L 6944354281 96) (L 6944436713 512)) (R 6986958721 512 (R 6945712569 160 (L 6945671167 8192) (L 6945753761 128)) (R 6987218921 16793600 (L 6987144649 130) .nil))))) rt187)
private def rt189 : Cache := (R 6442432511 131076 rt185 rt188)
private def rt190 : Cache := (R 5511315091 8192 rt183 rt189)
private def rt191 : Cache := (R 8588877823 33554432 (L 8588861443 262144) (R 9259595297 144 (R 8970311173 128 (R 8901479159 64 (R 8893983841 65536 .nil (L 8899689913 64)) (L 8969779361 128)) (R 9187614721 640 (R 9186790237 16386 (L 8971579249 262176) .nil) (R 9188645199 32 (L 9188346241 512) (L 9259212821 256)))) (R 9260952573 128 (R 9259883881 4128 (L 9259710463 65544) (R 9260952553 16512 (L 9260924927 2064) .nil)) (R 9280477471 2048 (R 9278590847 32768 (L 9261022207 2097152) (L 9279298879 6144)) (R 9352382591 516 .nil (L 9353487551 512))))))
private def rt192 : Cache := (R 8588345347 512 (R 8321465311 1081354 (R 8258116459 32776 (R 8256453769 65536 (R 8255467741 1032 (R 8195659119 136 .nil (L 8255415229 32)) (L 8255471551 66)) (L 8257119141 514)) (R 8319926281 384 (R 8318374531 16930 (R 8317329793 512 (L 8259792823 8388608) (R 8318158873 1024 .nil (L 8318329609 256))) .nil) (R 8321304577 4096 (L 8320475263 131072) .nil))) (R 8522760577 32768 (L 8522758417 134217728) (L 8522760703 2097152))) rt191)
private def rt193 : Cache := (R 9663471617 4160 (R 9580314621 8228 (R 9491496961 512 (R 9359327213 2052 (L 9353560063 133120) (R 9359872007 1344 (L 9359781857 4416) (R 9490694113 520 (L 9416992441 18) .nil))) (R 9579855871 557064 (R 9578121451 16386 .nil (L 9578164501 416)) (L 9580296351 584))) (R 9660637411 384 (R 9654100993 65536 .nil (L 9660625127 4176)) (R 9661841407 131072 (R 9661636623 4224 .nil (L 9661710271 33280)) (R 9662496751 33280 (R 9662459903 3088 (L 9662423049 2048) .nil) .nil)))) (R 9796817539 262176 (R 9720152137 2048 (R 9663600087 1024 .nil (L 9719581561 128)) (R 9721320283 256 (L 9720307711 32768) (L 9796632583 2048))) (R 10407488177 512 (L 10328273349 256) (L 10561180933 2056))))
private def rt194 : Cache := (R 10927004287 514 (R 10563279799 1032 (R 10562880819 256 (R 10562040579 557192 (L 10561628543 4096) (L 10562065079 1024)) (R 10562977769 784 (L 10562953207 4610) (L 10563242303 64))) (R 10775145201 34 (R 10563330047 16384 .nil (L 10563341123 256)) (R 10859988863 260 (R 10859987713 4224 (L 10859825679 136) .nil) (R 10923480439 64 (L 10860422791 6144) .nil)))) (R 11011874689 262176 (R 10927013833 16384 .nil (L 10927023031 1024)) (R 11020373971 672 (R 11012978633 32768 .nil (L 11020314639 138)) (R 11020388279 2064 .nil (L 11020388349 4096)))))
private def rt195 : Cache := (R 11020537783 1024 rt194 (R 11960387041 256 (R 11022630623 8192 (R 11022407681 37749764 (R 11021413891 4264 (L 11021367177 64) .nil) (R 11022609879 1040 (L 11022609231 131072) .nil)) (R 11958919201 2048 (R 11868698623 8192 .nil (L 11869608781 1024)) (L 11959140329 16400))) (R 12346452991 262176 (R 11962131479 128 (R 11960677649 64 (L 11960506391 256) (L 11961892861 98304)) (R 12250048883 512 (L 11962138087 32768) (L 12251465591 1024))) (L 12347805697 8192))))
private def rt196 : Cache := (R 10561192049 64 rt193 rt195)
private def rt197 : Cache := (R 9353522081 2097152 rt192 rt196)
private def rt198 : Cache := (R 12782665821 33554560 (R 12479067273 32768 (R 12374314657 32802 (R 12371448373 512 .nil (L 12371912309 32)) (R 12384681987 128 (R 12384680837 68 (L 12384428417 256) (L 12384680843 52)) (R 12475491331 128 (L 12384682241 1024) (L 12477567747 2048)))) (R 12772175263 32896 (R 12479635471 2056 (R 12479102949 4224 .nil (L 12479406091 2048)) (R 12482198461 16384 (L 12482153441 65536) (L 12482224149 66))) (L 12782157697 73728))) (R 12880396651 2080 (R 12784238589 2097408 (R 12784137627 272 .nil (L 12784213319 1024)) .nil) (R 12881213699 8192 (R 12880634191 294912 (L 12880437601 160) .nil) (L 12881223937 2048))))
private def rt199 : Cache := (R 14084229121 65536 (R 14041243017 128 (R 13891345673 2048 (R 13888708607 128 .nil (L 13889759501 256)) (R 13891507501 1032 (L 13891428657 256) (L 13974437887 4096))) (R 14083921681 4096 (L 14082148723 6144) .nil)) (R 14479687043 1024 (R 14366860141 32768 (R 14237506893 18432 (L 14084432513 1024) (R 14366835697 4128 (L 14366662529 64) .nil)) (R 14370203297 128 (R 14369771567 65600 .nil (L 14369783711 4096)) (L 14371035781 64))) (R 14481141907 256 (L 14479744557 1280) (R 14582021763 32896 (R 14482931711 16384 .nil (L 14582003383 64)) .nil))))
private def rt200 : Cache := (R 13888707113 528 (R 13445663173 256 (R 12882804607 65568 (R 12882796543 2099200 (L 12882526211 2048) .nil) (R 12883304451 163972 .nil (R 12884862973 4096 (L 12883310591 16384) (L 12884877307 16384)))) (R 13783006851 64 (R 13770896639 4096 (R 13640862727 8192 .nil (R 13643744563 1152 .nil (L 13644277649 64))) (L 13771031063 512)) (R 13879449751 40968 (R 13879369181 16384 (R 13876355699 128 .nil (L 13877702533 2048)) .nil) (R 13888684037 8256 (L 13887013209 131072) .nil)))) rt199)
private def rt201 : Cache := (R 12882255877 1179648 rt198 rt200)
private def rt202 : Cache := (R 16510935451 128 (R 15345970569 131072 (R 14696725073 8256 (R 14694514753 64 (R 14694438851 1024 (L 14693542711 1024) .nil) (R 14696288897 1024 (L 14695240323 64) .nil)) (R 14696808439 1152 (L 14696728869 262144) (L 14696822527 2050))) (R 15826140469 384 (R 15706984141 8322 .nil (L 15718044129 128)) (R 15841806577 4096 (L 15829345039 264) (L 16385220849 96)))) (R 16640641057 256 (R 16636764673 2048 (R 16516231913 8192 .nil (L 16518994313 33856)) (R 16636772863 2048 .nil (L 16638673057 256))) (L 16642871017 65536)))
private def rt203 : Cache := (R 18362174729 1024 (R 17940587023 64 (R 17176674313 1024 (R 17043546271 8192 (L 17042530303 262144) .nil) (R 17939558699 2304 (R 17939557381 128 (L 17803049923 64) .nil) .nil)) (L 18361980577 262144)) (R 18521900069 64 (R 18519389701 128 (R 18377342953 16384 (R 18365249323 32 .nil (L 18377336829 2176)) (R 18517058383 2048 .nil (L 18518254591 1568))) (R 18521249797 270336 .nil (R 18521391103 131072 .nil (L 18521774081 1024)))) (R 18704828353 4096 (R 18521904853 1024 (L 18521900161 4096) (R 18522013687 24576 (L 18522011113 10240) (L 18560954911 1026))) (R 18707043011 8192 .nil (L 18707084447 512)))))
private def rt204 : Cache := (R 16642930621 32768 rt202 rt203)
private def rt205 : Cache := (R 19310537633 65600 (R 19159565567 9232 (R 18983342743 18432 (R 18723045377 1024 (R 18723014657 64 (L 18719707157 32) .nil) (L 18723118081 256)) (R 18983419831 8352 .nil (L 19158272031 512))) (R 19306229413 32768 (R 19160629239 328192 (L 19160574429 128) (R 19172456321 1024 .nil (L 19172716417 128))) (L 19307023363 1024))) (R 19327352823 2097152 (R 19327297527 16708 (R 19323645959 4096 (R 19323396101 1088 (L 19320988143 256) .nil) (R 19324657697 64 .nil (L 19324919807 4164))) (R 19327351807 16384 (L 19327297533 256) .nil)) (R 20011043139 256 (R 19595507713 8192 (R 19440295003 16384 .nil (L 19591271299 640)) .nil) (R 20837265399 642 (R 20814952183 8192 (L 20657252513 128) (R 20819187863 64 (L 20815825769 256) (L 20819196649 168))) (R 20944356343 128 (L 20944323779 32) (L 20944415143 131072))))))
private def rt206 : Cache := (R 18718618761 2048 rt204 rt205)
private def rt207 : Cache := (R 14692057453 1024 rt201 rt206)
private def rt208 : Cache := (R 12347936561 2097152 rt197 rt207)
private def rt209 : Cache := (R 8195253239 4096 rt190 rt208)
private def rt210 : Cache := (R 21868692991 1024 (R 21720843267 256 (R 21125820421 64 (R 21124448229 1546 (R 21124442109 256 (L 21123263379 258) .nil) .nil) (R 21719678973 64 (R 21125895953 262144 .nil (L 21335515969 1024)) (L 21720206777 128))) (R 21854027539 256 (R 21853900031 516 (L 21852849043 8) .nil) (R 21854027593 8192 .nil (L 21868583133 14596)))) (R 23562467037 1024 (R 22026125311 32800 (L 22023352553 8192) (R 22040776631 8192 (L 22038385151 32) (L 22041038263 256))) (R 23923740097 32 (R 23767492599 552 (R 23737304951 1028 .nil (L 23746012817 12288)) (L 23921135647 1056)) (R 23923961857 65568 .nil (L 23924212771 16416)))))
private def rt211 : Cache := (R 24692690977 262144 rt210 (R 25547179681 8194 (R 24695866889 4096 (L 24692858903 2048) (R 24959778843 68 (R 24769361307 2050 (R 24746957429 512 .nil (L 24748629313 1024)) (L 24769362577 32)) (R 24964395933 16388 (L 24964395647 4096) (L 24964396927 130)))) (R 25560154747 128 (R 25551649709 2048 (L 25547304661 512) (L 25551699967 8192)) (R 25568281731 2178 (R 25567904129 32768 (L 25564685507 2368) (L 25568275251 640)) (R 25568420161 16384 (L 25568282109 32784) (L 25760744161 256))))))
private def rt212 : Cache := (R 27541792127 9216 (R 25766559743 68 (R 25764487183 268435456 (R 25764036607 65538 (L 25763987467 256) .nil) (L 25765406753 2048)) (R 25769730047 2052 (R 25766633469 40976 (L 25766584329 26880) (L 25769730043 4096)) (R 27281773817 2052 (R 26891447201 512 (L 26885538419 32) .nil) (R 27288628663 1152 (L 27288483553 2048) (L 27288665399 128))))) (R 28165433353 8192 (R 27782680577 32768 (R 27542084873 576 (R 27542062103 1114176 .nil (L 27542075273 128)) (R 27758873029 258 (L 27560698117 16384) .nil)) (R 28164431761 32768 (R 28060644511 512 (L 27945875329 64) (L 28077981639 130)) (L 28165318679 2048))) (R 28468750459 72 (R 28167816499 18464 (L 28165716119 64) (R 28168890257 16640 .nil (L 28168891913 128))) (R 28740943863 4096 (R 28469681281 128 (L 28469299711 96) (L 28740889053 272)) (L 28745660941 264)))))
private def rt213 : Cache := (R 25761391237 33554432 rt211 rt212)
private def rt214 : Cache := (R 31686121737 65536 (R 29160315841 512 (R 28990973943 512 (R 28961147777 2064 .nil (L 28987490253 144)) (R 29139779233 64 .nil (R 29159278867 131584 (L 29141238869 128) .nil))) (R 29393458103 2048 (R 29390452617 8192 (R 29163002887 4128 (L 29160923133 20) .nil) (L 29392549763 260)) (R 31661349649 4096 .nil (L 31662528199 2080)))) (R 33025949569 2048 (R 33025815457 16777216 (R 32781041499 66 (L 31689166741 256) .nil) .nil) (R 33281218627 1536 (R 33038008193 8192 (L 33032466127 8192) (R 33273151843 512 .nil (L 33277345663 8192))) (L 33285408769 32768))))
private def rt215 : Cache := (R 33285611521 1056 rt214 (R 34355150881 4096 (R 33285860863 8388616 (L 33285733633 8320) (L 33285865471 1050624)) (R 37036508671 8224 (R 34355273761 2048 .nil (R 36724350463 32768 (L 35606095869 1074) (L 37033401079 128))) (R 37036556287 67117056 (L 37036509161 4096) (R 37038744079 2050 (R 37038119077 2048 (L 37038063583 1032) .nil) (L 37039570921 16))))))
private def rt216 : Cache := (R 38321258483 132 (R 37437308847 3072 (R 37405961893 2048 (R 37121795327 512 (L 37044092927 66560) (R 37121940353 1040 .nil (L 37121940481 1024))) (R 37414091777 2097168 .nil (R 37432703241 1664 (R 37414133213 256 .nil (L 37414167743 128)) (L 37437201819 98864)))) (R 37966436353 4096 (R 37957271479 256 (L 37437308927 65536) (R 37962150799 514 (L 37961607241 4096) .nil)) (R 38314599647 512 (L 37966765129 1056) (R 38319129983 8192 .nil (L 38319423487 1024))))) (R 38654107649 1040 (R 38620846217 5184 (R 38344912769 32 (R 38340752249 256 (L 38321310221 128) .nil) (R 38614078337 144 (L 38345367937 16) .nil)) (R 38646767631 74368 (R 38641902573 2048 (L 38621040727 8192) (L 38642611079 256)) (R 38649241667 1024 (R 38647255061 1024 .nil (L 38648389629 130)) .nil))) (R 39186380833 8320 (R 38881230721 544 (R 38654279681 4100 .nil (L 38880589933 16)) (R 38885086441 1024 (L 38884793929 1024) .nil)) (R 39187073953 16520 (L 39186755071 32768) .nil))))
private def rt217 : Cache := (R 37043809683 524288 rt215 rt216)
private def rt218 : Cache := (R 28959945733 134217728 rt213 rt217)
private def rt219 : Cache := (R 44090079233 20480 (R 43440507911 2048 (R 42244941841 66048 (R 41632500229 26624 (L 40922588181 2180) (R 41914784321 4096 (L 41895803249 1040) (L 42242907649 512))) (R 42252687363 260 (L 42248896457 8448) (L 42253418423 512))) (R 44052249473 1024 (R 44052166601 8192 (L 43708055113 512) .nil) (R 44089630723 4232 (R 44081548663 1032 .nil (L 44084888851 16514)) (L 44089923223 1152)))) (R 49385717783 272 (R 47848424969 8192 (R 47842590743 2048 (R 47534985207 320 (R 47474737537 64 (L 47474609879 16) .nil) (L 47841685057 18)) (R 47847829507 1536 (L 47847434563 64) .nil)) (R 49385287747 1536 (L 49006151543 36) .nil)) (R 49391982569 4096 (L 49391505409 133120) .nil)))
private def rt220 : Cache := (R 56109917893 64 (R 55511048389 2562 (R 55084124401 133248 (R 54577115633 80 (L 54576472553 3072) (L 55083583103 80)) (L 55120812161 8192)) (R 55517857663 16777216 (L 55517315551 262272) (L 55554834409 67584))) (R 57477907841 1327104 (R 56337330433 512 (R 56328836659 6176 .nil (L 56330416201 2568)) (R 56337446393 2048 .nil (R 57474816093 32 (L 57466351429 1024) .nil))) (R 57481887717 524352 (R 57479134081 8192 .nil (L 57481723287 128)) (R 57921070089 64 (R 57918688239 138 (L 57490755233 64) .nil) (R 58279945879 512 (L 57931612899 96) .nil)))))
private def rt221 : Cache := (R 54563450911 2048 (R 51521734027 66 (R 51095011327 8192 (R 49928791863 128 (R 49918773217 128 (L 49485813889 2048) (R 49920665633 512 .nil (L 49928613051 128))) (R 51088317121 65664 (R 49928792063 144 .nil (L 49928994623 2359616)) .nil)) (R 51135759491 132096 (R 51126526147 8192 (L 51102996341 516) (L 51129614849 128)) (R 51136954367 512 (L 51136564097 16640) .nil))) (R 51539607551 65536 (R 51527925793 8192 (L 51522757903 2048) (R 51528073213 16384 (L 51528039391 40968) (L 51539200463 128))) (L 53828278281 128))) rt220)
private def rt222 : Cache := (R 49392123881 524288 rt219 rt221)
private def rt223 : Cache := (R 68182084489 8192 (R 66570754051 1048576 (R 66555084961 8224 (R 58785265663 18432 (R 58326007681 16384 .nil (L 58767909121 256)) (R 66051769471 16384 (R 63324436937 32 (L 63322751873 512) .nil) (R 66064848233 80 (L 66056944001 516) .nil))) (R 66563350561 65536 (L 66562754689 2080) (L 66563596321 8224))) (R 66571802593 4104 (R 66571722487 134218240 (L 66571091971 16512) .nil) (L 66571993057 16384))) (R 68718952447 4194304 (R 68718821377 16896 (R 68710170691 2048 (L 68706353251 512) .nil) .nil) (R 73509371777 592 (R 71769966607 262656 (R 71209622167 2048 .nil (L 71212191737 49152)) (R 73449078761 256 .nil (L 73485510001 1024))) (R 74072232097 32768 (L 74064119683 65536) (R 74087305217 36880 .nil (L 74243444477 512))))))
private def rt224 : Cache := (R 98000437961 32768 (R 86879837199 270480 (R 83259807581 4096 (R 78382534039 4224 .nil (L 80674429079 272)) (R 84489644009 4112 (R 83843633303 512 (L 83843473537 2048) (L 84489078899 512)) (R 84503658367 66048 (L 84492919201 4096) .nil))) (R 94949228567 64 (R 87416182423 2048 (L 87416110153 512) (R 88104249179 32 (L 88093662281 64) .nil)) (R 95659954561 544 (R 95069970423 1028 (L 94987584597 130) .nil) (L 95673122609 131328)))) (R 98012495849 262144 (L 98011721807 2064) (R 98771046529 512 .nil (R 98772000791 32832 (L 98771621887 16384) .nil))))
private def rt225 : Cache := (R 78382479361 2048 (R 77241712001 128 (R 75932723203 16384 (R 74828175497 1344 (L 74827238401 1089536) (R 75925244833 1024 (L 74828337757 2050) .nil)) (R 76691325569 1048576 (R 76638700799 2064 (R 76629053117 528 .nil (L 76638131197 1024)) (L 76638846967 2080)) (L 77225373349 65544))) (R 77299752987 32768 (R 77293461549 16384 (R 77284173711 278528 (L 77242155103 8192) .nil) (R 77298851969 32768 (L 77294501887 8224) (L 77299417121 8))) (R 77308141571 32832 (L 77299900407 128) (R 78372612163 524288 .nil (L 78372986953 4104))))) rt224)
private def rt226 : Cache := (R 74819239133 128 rt223 rt225)
private def rt227 : Cache := (R 58289814029 256 rt222 rt226)
private def rt228 : Cache := (R 39191276911 655360 rt218 rt227)
private def rt229 : Cache := (R 103057457311 32776 (R 99857596413 4112 (R 99840100609 33685504 (R 99077446371 8320 (R 98995491811 640 (L 98971580893 72) .nil) (R 99816519689 128 .nil (L 99834005857 512))) (L 99857582589 262656)) (R 102206018573 8192 (R 102189303457 2048 (L 102176439331 43008) (L 102189821653 512)) (R 103057326241 514 (R 102273100889 256 (L 102272997377 1024) .nil) (L 103057432741 512)))) (R 109154219513 1088 (R 103065452643 64 (R 103058112511 100360 .nil (L 103062235169 1024)) (R 103078297601 16777280 .nil (L 103078428671 4096))) (R 111034536961 32768 (L 110173478083 64) (R 111794755201 2082 (R 111109668861 32898 .nil (L 111783538561 266)) (L 111795500183 2048)))))
private def rt230 : Cache := (R 133143207937 1536 (R 117573793793 32 (R 115844497423 32768 (R 112674921329 512 (R 112670701873 4096 (L 112242275331 4104) .nil) (R 114958124287 1024 (L 114934735967 2048) .nil)) (R 117549873313 32 (R 115945241463 256 (L 115844594561 16) (L 116643085249 32776)) (L 117550659511 1024))) (R 132103798753 1024 (R 117573830733 132160 .nil (L 126734825523 72)) (R 133126439011 256 (R 133125445891 512 (L 133093392739 128) .nil) (L 133126447171 64)))) (R 136364134561 4608 (R 133143444991 100352 .nil (L 136347525247 66)) (L 137420996737 32768)))
private def rt231 : Cache := (R 112217885679 256 rt229 rt230)
private def rt232 : Cache := (R 148150587649 130 (R 137422045183 65544 (L 137421905953 8192) (R 137437872127 139264 (L 137437511683 65544) (R 148146225151 131106 (R 142395407173 1032 .nil (L 143545274907 2048)) .nil))) (R 154483295233 65664 (R 151866740119 41000 (R 148176371643 164880 (R 148170704911 4224 (L 148152900229 35330) .nil) (R 149730955767 256 .nil (L 151848222793 512))) (R 153277255421 1024 (L 153258837119 1280) (R 153285245453 320 .nil (L 154449830701 288)))) (R 156764809219 524288 (R 156745971841 524320 (R 155521542271 32 (L 154597630211 4096) (L 155541272737 512)) (L 156749220769 256)) (L 156765857719 33587200))))
private def rt233 : Cache := (R 137421389857 65538 rt231 rt232)
private def rt234 : Cache := (R 199674536101 1056 (R 176207674369 262658 (R 166553572989 28824 (R 166517534213 4096 (L 165252373203 1028) (L 166547680261 32768)) (R 176187240539 512 (R 166553573353 1032 .nil (L 174831199097 512)) .nil)) (R 197541998851 258 (R 191393702153 516 (R 176327093249 2048 (L 176326213631 256) (L 189896219521 8192)) (R 196023443591 49152 (L 195998974207 512) .nil)) (R 197544189929 2048 .nil (L 197919108427 2048)))) (R 206116487167 66048 (R 204378412003 18560 (R 199715167461 134 (R 199715165183 512 (L 199715165087 262144) .nil) (L 204353853217 512)) (R 204546253467 96 (R 204388638721 160 .nil (L 204505941889 32)) (L 206110671211 4128))) (L 206123172097 131072)))
private def rt235 : Cache := (R 266218701313 8192 (R 222219336233 1024 (R 206158430111 16384 (R 206156857341 5120 (L 206156853887 16384) (L 206156857343 1104)) (R 218300315953 16384 (L 215313584159 1024) (L 220336498111 130))) (R 231651481211 2048 (R 225350611201 256 (R 223591006081 512 (L 223566993289 32808) .nil) (L 226013148617 32768)) (R 235112358913 128 (R 233134300033 1024 .nil (L 235109464321 1024)) (R 264206520481 4096 (L 253515376663 72) .nil)))) (R 266286399487 32800 (R 266254409857 2097152 (R 266218828417 512 .nil (L 266254164097 32)) (R 266286161923 4096 (L 266281682977 512) .nil)) (R 266286886903 32776 (L 266286886783 18432) (R 266286891007 2080 .nil (L 266287972351 4096)))))
private def rt236 : Cache := (R 206123247881 16 rt234 rt235)
private def rt237 : Cache := (R 311044868311 32768 (R 306554278909 512 (R 299313920897 2048 (R 299312489473 16384 (R 296305800457 32770 (L 296304505961 256) .nil) (L 299312705441 131072)) (R 306499691521 2560 (R 303701007361 1026 (L 303658171759 40) .nil) (L 306517528061 516))) (R 308930053153 16384 (R 306759303167 4096 (R 306555127807 41472 (L 306554803069 128) .nil) (L 308899739653 384)) (R 309174730751 32768 .nil (L 309235280831 81924)))) (R 311083138999 4194304 .nil (R 313493741641 1024 (R 313491794179 256 (L 313441645441 1152) .nil) (R 313494331393 4096 .nil (L 313496582281 128)))))
private def rt238 : Cache := (R 296304320489 2048 (R 272730423169 32768 (R 272729642881 16512 .nil (L 272729643007 24576)) (R 274842779647 65536 (R 274842255427 4608 (R 274841862403 4096 .nil (L 274842181897 96)) (L 274842517603 16384)) (R 294037487547 65536 (R 294028243009 1024 (L 294001313883 16384) .nil) (R 296292450301 139264 (L 296291885171 17472) .nil)))) rt237)
private def rt239 : Cache := (R 272696870911 32768 rt236 rt238)
private def rt240 : Cache := (R 156766306231 8388610 rt233 rt239)
private def rt241 : Cache := (R 412266135503 16384 (R 395129688097 4640 (R 349664738177 262164 (R 337959743489 128 (R 337958538679 4096 (L 333107146751 4096) .nil) (R 337991162753 2048 .nil (L 338027347967 8192))) (R 382787705857 32768 (R 352657208983 1024 .nil (L 382787404283 512)) (R 395086495711 16777224 (L 392046861313 64) .nil))) (R 409009283707 128 (R 399430334973 144 (R 395133943807 2080 .nil (L 399430330367 276)) (L 408756965941 18)) (R 412231663777 1024 (R 412224585727 2048 (L 412197593377 66) .nil) (R 412232163493 128 .nil (L 412249747423 163840))))) (R 455600220357 2048 (R 444438675453 2056 (R 412266135549 2048 .nil (L 412315549697 4096)) (R 450703130623 8192 (R 450646634881 264 .nil (L 450700792579 4096)) .nil)) (R 528412073983 4096 (R 470298918693 65536 (R 463746295169 1048576 (L 459855101943 32) .nil) (L 491071058199 256)) (R 532508074243 64 (R 528608148353 64 (L 528455617409 16400) (L 532507279747 32)) (L 532571275273 16384)))))
private def rt242 : Cache := (R 532573779967 16416 rt241 (R 617933694857 196608 (R 549687132289 258 (R 549684503041 1152 (L 549683986633 8192) (L 549686607871 24576)) (R 613034300029 64 (R 598623800323 2048 (L 592511998451 32768) (R 612975852913 512 (L 607466960767 128) .nil)) (R 617858927683 2129920 (R 613526925217 256 (L 613105951967 320) .nil) .nil))) (R 617937895423 32768 (L 617936716801 2560) (R 618349461501 4096 (L 618347888801 4096) (R 626988081079 1026 .nil (L 626993323393 8192))))))
private def rt243 : Cache := (R 824633720831 1048576 (R 798860660709 256 (R 666078751859 4112 (R 627065224921 33280 .nil (L 661009492811 128)) (R 798698218117 524288 (R 765574799849 32784 (L 704836009951 4256) .nil) (L 798860660349 384))) (R 824462541283 2048 (R 824459437357 64 (R 818191269507 262 (L 818188929021 66) .nil) (L 824459658487 32768)) (R 824532271103 4096 (R 824528338941 2060 (L 824464900087 16384) .nil) (R 824630312963 512 (L 824627417087 16) .nil)))) (R 933249416997 32768 (R 901399368953 32832 (R 860524110871 512 .nil (L 888877350903 64)) (R 926905664513 4112 (R 926717084833 4224 (L 919515698303 132) .nil) (L 933134604933 4112))) (R 940406448133 4194304 (L 940380896641 526848) .nil)))
private def rt244 : Cache := (R 940444147639 128 rt243 (R 1099376361463 32776 (R 1090787483521 4096 (R 1065014051593 256 (R 1056826094497 8192 (R 940597813247 2048 .nil (L 940597837383 4100)) .nil) (R 1065139437601 16384 (L 1065139314721 4608) (R 1065147564031 262144 .nil (L 1065151889407 8224)))) (R 1099373216131 65538 (L 1099364566081 4096) (L 1099373740291 1024))) (R 1235723748481 32896 (R 1185132821251 4096 (L 1099503239167 262144) (R 1214933920951 4096 (L 1185410973673 128) (L 1227053858689 1026))) (R 1235872254979 6815744 (L 1235867077793 256) (L 1236947041727 320)))))
private def rt245 : Cache := (R 627056097313 2048 rt242 rt244)
private def rt246 : Cache := (R 2130253400329 2097152 (R 1839385948289 256 (R 1636336062089 8192 (R 1580535906281 17408 (R 1410720412931 8196 .nil (L 1410896756079 1536)) (R 1597396264237 2080 .nil (L 1597721339901 1152))) (R 1648993239811 67584 (L 1648919292421 258) (L 1649061658883 512))) (R 1880581560301 524288 (R 1853510780161 33282 (L 1853435741057 768) (L 1853813686269 776)) (R 2129750623369 1024 (L 2114076038509 1024) .nil))) (R 2429867842999 8704 (R 2199006445567 2048 (R 2198745383689 256 (R 2130295095223 2048 .nil (L 2198724937891 32)) (R 2199001759777 2560 .nil (L 2199002152993 256))) (R 2351817546913 4224 (R 2350731350017 128 (L 2296724399547 8708) .nil) (L 2370410815489 96))) (R 2471753677697 4194304 (R 2471446318339 32 (L 2451998506723 2048) (L 2471746605953 8192)) (R 2488665047551 16928 (L 2473848070409 256) .nil))))
private def rt247 : Cache := (R 4260590256127 8706 (R 3272697970687 1048576 (R 3160691965687 16384 (R 2704198106859 8192 (R 2680877583799 512 .nil (L 2703668608951 524288)) (R 2821219344399 64 .nil (L 3136374759433 32768))) (R 3161037410569 264 (L 3160707039209 256) (R 3270055721437 16 (L 3161071058921 128) (L 3272089872241 162)))) (R 3525382791169 64 (R 3298534881791 2048 (R 3297380756323 1024 (L 3272765078783 4096) (L 3298129084389 512)) (R 3492935022737 128 (L 3492060858367 8704) .nil)) (R 3707171245443 1040 (L 3605625043313 12308) (R 4052803609399 1024 (L 3762391351223 32) .nil)))) (R 4943464268833 1024 (R 4397999325283 256 (R 4397476016137 16384 (L 4397207525377 128) (L 4397484213313 256)) (R 4740679204841 516 .nil (R 4741476122623 2048 .nil (L 4859735683807 4096)))) (R 6123851426711 512 (R 5016483397633 512 (L 4947697394177 65796) (R 5594635810831 2097152 (L 5462388403273 512) .nil)) (R 6322076422657 1024 (R 6124598396009 256 .nil (L 6321383931881 192)) (R 6389585130661 65664 .nil (L 6390877257761 4096))))))
private def rt248 : Cache := (R 2664857167823 2048 rt246 rt247)
private def rt249 : Cache := (R 9887006326783 524288 (R 8519043254401 2208 (R 7154912196977 4352 (R 7050767923201 131072 (L 6595573452931 16384) (L 7154031971153 512)) (R 7289603528997 4096 (R 7211250089983 4104 (L 7211250086603 256) .nil) (R 7465995142653 128 (L 7464476352517 1026) (L 7523553148927 2048)))) (R 8795010891703 32896 (R 8519067627649 2048 .nil (R 8794951649443 256 (L 8521156132963 1024) .nil)) (R 8796067856383 1048576 .nil (L 9481273883101 40)))) (R 13191354314797 32770 (R 11277366591487 32768 (R 10657260005173 32768 (L 10031809298359 128) .nil) (R 12249196797583 32768 (L 12158410828197 256) (R 13080322893877 32 .nil (L 13191145857289 256)))) (R 15046503563191 256 (R 13966538325631 512 (L 13192428048411 640) (R 14212571594729 64 .nil (L 14422500173251 16384))) (R 17452599738241 514 (L 17042330091649 1024) (L 17589988227073 1024)))))
private def rt250 : Cache := (R 52765820690437 131072 (R 26388279066623 1024 (R 25285656313649 1024 (R 20063522390083 1024 (R 19167755610321 128 .nil (L 19438942743919 32)) (R 20066086682623 32776 (L 20063939713921 264) .nil)) (R 26382708629593 1024 (R 25336738730371 128 .nil (L 26176793870209 648)) .nil)) (R 39574062944391 16908 (R 35183993553691 2050 (R 29661018980349 1024 .nil (L 30093982995091 256)) (R 39547712972041 130 (L 36747590392749 16392) .nil)) (R 45109466365879 16 (R 39577284145233 1040 .nil (L 45109465187329 131584)) (R 52314904698883 512 (L 51127082285567 512) .nil)))) (R 104707175456773 8192 (R 70368206127103 32768 (R 57687853209361 128 (R 55886960388977 512 (L 52767517903369 66048) .nil) (R 57690000719863 640 .nil (L 70359549280897 1024))) (R 79148125888779 128 (L 76623986697481 128) (L 104694293962597 4096))) (R 281472829095937 8192 (R 136337294297089 8192 (R 136336904232961 40960 (L 104726335013249 64) .nil) (R 158297462071311 6208 .nil (L 227401145516009 128))) (R 632763566666761 42 (R 314121526370319 64 (L 303401149240331 64) (L 562876393198729 64)) (R 817866887264773 64 (L 721751461855159 8194) .nil)))))
private def rt251 : Cache := (R 17590038552577 2048 rt249 rt250)
private def rt252 : Cache := (R 6594780907009 16384 rt248 rt251)
private def rt253 : Cache := (R 1352109391869 176 rt245 rt252)
private def rt254 : Cache := (R 313532612461 131074 rt240 rt253)
private def rt255 : Cache := (R 98782916611 65536 rt228 rt254)
private def rt256 : Cache := (R 21121597873 512 rt209 rt255)
private def rt257 : Cache := (R 4261379209 34818 rt177 rt256)
private def rt258 : Cache := (R 771745841 2097156 rt132 rt257)
private def rt259 : Cache := (.node 48228539 12946249858678782 [] rt72 rt258)
private def rt260 : Cache := (.node 1178623 5183638773056929790 [617937895423,9887006326783] rt23 rt259)
def table : Cache := rt260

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

private theorem joinRow {d H : Nat} {xs : List Nat} {l r : Cache}
    (ok : (0 < d && xs == scan 0 H (fun p => !excludesComposite p) 128 (2*d)) = true)
    (vl : validate l=true) (vr : validate r=true) : validate (.node d H xs l r)=true := by
  simp only [validate,ok,vl,vr,Bool.true_and]
private theorem vrt0 : validate rt0=true := by decide +kernel
private theorem vrt1 : validate rt1=true := joinRow (by decide +kernel) (by decide +kernel) vrt0
private theorem vrt2 : validate rt2=true := joinRow (by decide +kernel) (by decide +kernel) vrt1
private theorem vrt3 : validate rt3=true := joinRow (by decide +kernel) (by decide +kernel) vrt2
private theorem vrt4 : validate rt4=true := by decide +kernel
private theorem vrt5 : validate rt5=true := by decide +kernel
private theorem vrt6 : validate rt6=true := joinRow (by decide +kernel) vrt4 vrt5
private theorem vrt7 : validate rt7=true := by decide +kernel
private theorem vrt8 : validate rt8=true := by decide +kernel
private theorem vrt9 : validate rt9=true := joinRow (by decide +kernel) vrt7 vrt8
private theorem vrt10 : validate rt10=true := joinRow (by decide +kernel) vrt6 vrt9
private theorem vrt11 : validate rt11=true := by decide +kernel
private theorem vrt12 : validate rt12=true := joinRow (by decide +kernel) (by decide +kernel) vrt11
private theorem vrt13 : validate rt13=true := joinRow (by decide +kernel) vrt12 (by decide +kernel)
private theorem vrt14 : validate rt14=true := joinRow (by decide +kernel) vrt13 (by decide +kernel)
private theorem vrt15 : validate rt15=true := by decide +kernel
private theorem vrt16 : validate rt16=true := joinRow (by decide +kernel) (by decide +kernel) vrt15
private theorem vrt17 : validate rt17=true := by decide +kernel
private theorem vrt18 : validate rt18=true := joinRow (by decide +kernel) (by decide +kernel) vrt17
private theorem vrt19 : validate rt19=true := joinRow (by decide +kernel) vrt16 vrt18
private theorem vrt20 : validate rt20=true := joinRow (by decide +kernel) vrt19 (by decide +kernel)
private theorem vrt21 : validate rt21=true := joinRow (by decide +kernel) vrt14 vrt20
private theorem vrt22 : validate rt22=true := joinRow (by decide +kernel) vrt10 vrt21
private theorem vrt23 : validate rt23=true := joinRow (by decide +kernel) vrt3 vrt22
private theorem vrt24 : validate rt24=true := by decide +kernel
private theorem vrt25 : validate rt25=true := by decide +kernel
private theorem vrt26 : validate rt26=true := joinRow (by decide +kernel) vrt25 (by decide +kernel)
private theorem vrt27 : validate rt27=true := joinRow (by decide +kernel) vrt24 vrt26
private theorem vrt28 : validate rt28=true := by decide +kernel
private theorem vrt29 : validate rt29=true := joinRow (by decide +kernel) (by decide +kernel) vrt28
private theorem vrt30 : validate rt30=true := joinRow (by decide +kernel) vrt29 (by decide +kernel)
private theorem vrt31 : validate rt31=true := joinRow (by decide +kernel) vrt27 vrt30
private theorem vrt32 : validate rt32=true := by decide +kernel
private theorem vrt33 : validate rt33=true := by decide +kernel
private theorem vrt34 : validate rt34=true := joinRow (by decide +kernel) vrt32 vrt33
private theorem vrt35 : validate rt35=true := by decide +kernel
private theorem vrt36 : validate rt36=true := by decide +kernel
private theorem vrt37 : validate rt37=true := joinRow (by decide +kernel) vrt35 vrt36
private theorem vrt38 : validate rt38=true := by decide +kernel
private theorem vrt39 : validate rt39=true := joinRow (by decide +kernel) (by decide +kernel) vrt38
private theorem vrt40 : validate rt40=true := joinRow (by decide +kernel) vrt39 (by decide +kernel)
private theorem vrt41 : validate rt41=true := joinRow (by decide +kernel) vrt37 vrt40
private theorem vrt42 : validate rt42=true := joinRow (by decide +kernel) vrt34 vrt41
private theorem vrt43 : validate rt43=true := joinRow (by decide +kernel) vrt31 vrt42
private theorem vrt44 : validate rt44=true := by decide +kernel
private theorem vrt45 : validate rt45=true := joinRow (by decide +kernel) vrt44 (by decide +kernel)
private theorem vrt46 : validate rt46=true := joinRow (by decide +kernel) (by decide +kernel) vrt45
private theorem vrt47 : validate rt47=true := by decide +kernel
private theorem vrt48 : validate rt48=true := joinRow (by decide +kernel) (by decide +kernel) vrt47
private theorem vrt49 : validate rt49=true := joinRow (by decide +kernel) (by decide +kernel) vrt48
private theorem vrt50 : validate rt50=true := joinRow (by decide +kernel) vrt46 vrt49
private theorem vrt51 : validate rt51=true := by decide +kernel
private theorem vrt52 : validate rt52=true := by decide +kernel
private theorem vrt53 : validate rt53=true := joinRow (by decide +kernel) vrt52 (by decide +kernel)
private theorem vrt54 : validate rt54=true := joinRow (by decide +kernel) vrt51 vrt53
private theorem vrt55 : validate rt55=true := joinRow (by decide +kernel) vrt50 vrt54
private theorem vrt56 : validate rt56=true := by decide +kernel
private theorem vrt57 : validate rt57=true := joinRow (by decide +kernel) vrt56 (by decide +kernel)
private theorem vrt58 : validate rt58=true := joinRow (by decide +kernel) vrt57 (by decide +kernel)
private theorem vrt59 : validate rt59=true := by decide +kernel
private theorem vrt60 : validate rt60=true := joinRow (by decide +kernel) vrt59 (by decide +kernel)
private theorem vrt61 : validate rt61=true := joinRow (by decide +kernel) vrt60 (by decide +kernel)
private theorem vrt62 : validate rt62=true := joinRow (by decide +kernel) vrt58 vrt61
private theorem vrt63 : validate rt63=true := by decide +kernel
private theorem vrt64 : validate rt64=true := joinRow (by decide +kernel) vrt63 (by decide +kernel)
private theorem vrt65 : validate rt65=true := joinRow (by decide +kernel) (by decide +kernel) vrt64
private theorem vrt66 : validate rt66=true := by decide +kernel
private theorem vrt67 : validate rt67=true := joinRow (by decide +kernel) vrt66 (by decide +kernel)
private theorem vrt68 : validate rt68=true := joinRow (by decide +kernel) (by decide +kernel) vrt67
private theorem vrt69 : validate rt69=true := joinRow (by decide +kernel) vrt65 vrt68
private theorem vrt70 : validate rt70=true := joinRow (by decide +kernel) vrt62 vrt69
private theorem vrt71 : validate rt71=true := joinRow (by decide +kernel) vrt55 vrt70
private theorem vrt72 : validate rt72=true := joinRow (by decide +kernel) vrt43 vrt71
private theorem vrt73 : validate rt73=true := by decide +kernel
private theorem vrt74 : validate rt74=true := joinRow (by decide +kernel) (by decide +kernel) vrt73
private theorem vrt75 : validate rt75=true := by decide +kernel
private theorem vrt76 : validate rt76=true := by decide +kernel
private theorem vrt77 : validate rt77=true := joinRow (by decide +kernel) vrt76 (by decide +kernel)
private theorem vrt78 : validate rt78=true := joinRow (by decide +kernel) vrt75 vrt77
private theorem vrt79 : validate rt79=true := joinRow (by decide +kernel) vrt74 vrt78
private theorem vrt80 : validate rt80=true := by decide +kernel
private theorem vrt81 : validate rt81=true := joinRow (by decide +kernel) vrt80 (by decide +kernel)
private theorem vrt82 : validate rt82=true := joinRow (by decide +kernel) (by decide +kernel) vrt81
private theorem vrt83 : validate rt83=true := joinRow (by decide +kernel) vrt79 vrt82
private theorem vrt84 : validate rt84=true := by decide +kernel
private theorem vrt85 : validate rt85=true := joinRow (by decide +kernel) (by decide +kernel) vrt84
private theorem vrt86 : validate rt86=true := joinRow (by decide +kernel) vrt85 (by decide +kernel)
private theorem vrt87 : validate rt87=true := by decide +kernel
private theorem vrt88 : validate rt88=true := joinRow (by decide +kernel) vrt87 (by decide +kernel)
private theorem vrt89 : validate rt89=true := joinRow (by decide +kernel) vrt86 vrt88
private theorem vrt90 : validate rt90=true := by decide +kernel
private theorem vrt91 : validate rt91=true := joinRow (by decide +kernel) vrt90 (by decide +kernel)
private theorem vrt92 : validate rt92=true := by decide +kernel
private theorem vrt93 : validate rt93=true := joinRow (by decide +kernel) vrt91 vrt92
private theorem vrt94 : validate rt94=true := by decide +kernel
private theorem vrt95 : validate rt95=true := joinRow (by decide +kernel) vrt94 (by decide +kernel)
private theorem vrt96 : validate rt96=true := joinRow (by decide +kernel) vrt93 vrt95
private theorem vrt97 : validate rt97=true := joinRow (by decide +kernel) vrt89 vrt96
private theorem vrt98 : validate rt98=true := joinRow (by decide +kernel) vrt83 vrt97
private theorem vrt99 : validate rt99=true := by decide +kernel
private theorem vrt100 : validate rt100=true := joinRow (by decide +kernel) vrt99 (by decide +kernel)
private theorem vrt101 : validate rt101=true := joinRow (by decide +kernel) (by decide +kernel) vrt100
private theorem vrt102 : validate rt102=true := by decide +kernel
private theorem vrt103 : validate rt103=true := by decide +kernel
private theorem vrt104 : validate rt104=true := joinRow (by decide +kernel) vrt102 vrt103
private theorem vrt105 : validate rt105=true := joinRow (by decide +kernel) vrt101 vrt104
private theorem vrt106 : validate rt106=true := by decide +kernel
private theorem vrt107 : validate rt107=true := joinRow (by decide +kernel) vrt106 (by decide +kernel)
private theorem vrt108 : validate rt108=true := by decide +kernel
private theorem vrt109 : validate rt109=true := joinRow (by decide +kernel) vrt108 (by decide +kernel)
private theorem vrt110 : validate rt110=true := joinRow (by decide +kernel) vrt107 vrt109
private theorem vrt111 : validate rt111=true := joinRow (by decide +kernel) vrt105 vrt110
private theorem vrt112 : validate rt112=true := by decide +kernel
private theorem vrt113 : validate rt113=true := joinRow (by decide +kernel) vrt112 (by decide +kernel)
private theorem vrt114 : validate rt114=true := by decide +kernel
private theorem vrt115 : validate rt115=true := joinRow (by decide +kernel) vrt113 vrt114
private theorem vrt116 : validate rt116=true := by decide +kernel
private theorem vrt117 : validate rt117=true := by decide +kernel
private theorem vrt118 : validate rt118=true := joinRow (by decide +kernel) vrt116 vrt117
private theorem vrt119 : validate rt119=true := by decide +kernel
private theorem vrt120 : validate rt120=true := joinRow (by decide +kernel) vrt119 (by decide +kernel)
private theorem vrt121 : validate rt121=true := joinRow (by decide +kernel) vrt118 vrt120
private theorem vrt122 : validate rt122=true := joinRow (by decide +kernel) vrt115 vrt121
private theorem vrt123 : validate rt123=true := by decide +kernel
private theorem vrt124 : validate rt124=true := joinRow (by decide +kernel) (by decide +kernel) vrt123
private theorem vrt125 : validate rt125=true := by decide +kernel
private theorem vrt126 : validate rt126=true := joinRow (by decide +kernel) vrt125 (by decide +kernel)
private theorem vrt127 : validate rt127=true := joinRow (by decide +kernel) vrt126 (by decide +kernel)
private theorem vrt128 : validate rt128=true := joinRow (by decide +kernel) (by decide +kernel) vrt127
private theorem vrt129 : validate rt129=true := joinRow (by decide +kernel) vrt124 vrt128
private theorem vrt130 : validate rt130=true := joinRow (by decide +kernel) vrt122 vrt129
private theorem vrt131 : validate rt131=true := joinRow (by decide +kernel) vrt111 vrt130
private theorem vrt132 : validate rt132=true := joinRow (by decide +kernel) vrt98 vrt131
private theorem vrt133 : validate rt133=true := by decide +kernel
private theorem vrt134 : validate rt134=true := by decide +kernel
private theorem vrt135 : validate rt135=true := joinRow (by decide +kernel) vrt134 (by decide +kernel)
private theorem vrt136 : validate rt136=true := joinRow (by decide +kernel) vrt135 (by decide +kernel)
private theorem vrt137 : validate rt137=true := joinRow (by decide +kernel) vrt133 vrt136
private theorem vrt138 : validate rt138=true := by decide +kernel
private theorem vrt139 : validate rt139=true := joinRow (by decide +kernel) (by decide +kernel) vrt138
private theorem vrt140 : validate rt140=true := by decide +kernel
private theorem vrt141 : validate rt141=true := joinRow (by decide +kernel) (by decide +kernel) vrt140
private theorem vrt142 : validate rt142=true := joinRow (by decide +kernel) vrt139 vrt141
private theorem vrt143 : validate rt143=true := joinRow (by decide +kernel) vrt137 vrt142
private theorem vrt144 : validate rt144=true := by decide +kernel
private theorem vrt145 : validate rt145=true := by decide +kernel
private theorem vrt146 : validate rt146=true := by decide +kernel
private theorem vrt147 : validate rt147=true := joinRow (by decide +kernel) vrt146 (by decide +kernel)
private theorem vrt148 : validate rt148=true := joinRow (by decide +kernel) vrt145 vrt147
private theorem vrt149 : validate rt149=true := joinRow (by decide +kernel) vrt144 vrt148
private theorem vrt150 : validate rt150=true := by decide +kernel
private theorem vrt151 : validate rt151=true := joinRow (by decide +kernel) vrt150 (by decide +kernel)
private theorem vrt152 : validate rt152=true := by decide +kernel
private theorem vrt153 : validate rt153=true := joinRow (by decide +kernel) (by decide +kernel) vrt152
private theorem vrt154 : validate rt154=true := by decide +kernel
private theorem vrt155 : validate rt155=true := joinRow (by decide +kernel) vrt153 vrt154
private theorem vrt156 : validate rt156=true := joinRow (by decide +kernel) vrt151 vrt155
private theorem vrt157 : validate rt157=true := joinRow (by decide +kernel) vrt149 vrt156
private theorem vrt158 : validate rt158=true := joinRow (by decide +kernel) vrt143 vrt157
private theorem vrt159 : validate rt159=true := by decide +kernel
private theorem vrt160 : validate rt160=true := joinRow (by decide +kernel) vrt159 (by decide +kernel)
private theorem vrt161 : validate rt161=true := joinRow (by decide +kernel) vrt160 (by decide +kernel)
private theorem vrt162 : validate rt162=true := by decide +kernel
private theorem vrt163 : validate rt163=true := joinRow (by decide +kernel) vrt162 (by decide +kernel)
private theorem vrt164 : validate rt164=true := by decide +kernel
private theorem vrt165 : validate rt165=true := joinRow (by decide +kernel) vrt164 (by decide +kernel)
private theorem vrt166 : validate rt166=true := by decide +kernel
private theorem vrt167 : validate rt167=true := joinRow (by decide +kernel) vrt165 vrt166
private theorem vrt168 : validate rt168=true := joinRow (by decide +kernel) vrt163 vrt167
private theorem vrt169 : validate rt169=true := by decide +kernel
private theorem vrt170 : validate rt170=true := joinRow (by decide +kernel) (by decide +kernel) vrt169
private theorem vrt171 : validate rt171=true := by decide +kernel
private theorem vrt172 : validate rt172=true := joinRow (by decide +kernel) vrt171 (by decide +kernel)
private theorem vrt173 : validate rt173=true := joinRow (by decide +kernel) vrt172 (by decide +kernel)
private theorem vrt174 : validate rt174=true := joinRow (by decide +kernel) vrt170 vrt173
private theorem vrt175 : validate rt175=true := joinRow (by decide +kernel) vrt168 vrt174
private theorem vrt176 : validate rt176=true := joinRow (by decide +kernel) vrt161 vrt175
private theorem vrt177 : validate rt177=true := joinRow (by decide +kernel) vrt158 vrt176
private theorem vrt178 : validate rt178=true := by decide +kernel
private theorem vrt179 : validate rt179=true := joinRow (by decide +kernel) (by decide +kernel) vrt178
private theorem vrt180 : validate rt180=true := by decide +kernel
private theorem vrt181 : validate rt181=true := joinRow (by decide +kernel) (by decide +kernel) vrt180
private theorem vrt182 : validate rt182=true := joinRow (by decide +kernel) (by decide +kernel) vrt181
private theorem vrt183 : validate rt183=true := joinRow (by decide +kernel) vrt179 vrt182
private theorem vrt184 : validate rt184=true := by decide +kernel
private theorem vrt185 : validate rt185=true := joinRow (by decide +kernel) vrt184 (by decide +kernel)
private theorem vrt186 : validate rt186=true := by decide +kernel
private theorem vrt187 : validate rt187=true := joinRow (by decide +kernel) (by decide +kernel) vrt186
private theorem vrt188 : validate rt188=true := joinRow (by decide +kernel) (by decide +kernel) vrt187
private theorem vrt189 : validate rt189=true := joinRow (by decide +kernel) vrt185 vrt188
private theorem vrt190 : validate rt190=true := joinRow (by decide +kernel) vrt183 vrt189
private theorem vrt191 : validate rt191=true := by decide +kernel
private theorem vrt192 : validate rt192=true := joinRow (by decide +kernel) (by decide +kernel) vrt191
private theorem vrt193 : validate rt193=true := by decide +kernel
private theorem vrt194 : validate rt194=true := by decide +kernel
private theorem vrt195 : validate rt195=true := joinRow (by decide +kernel) vrt194 (by decide +kernel)
private theorem vrt196 : validate rt196=true := joinRow (by decide +kernel) vrt193 vrt195
private theorem vrt197 : validate rt197=true := joinRow (by decide +kernel) vrt192 vrt196
private theorem vrt198 : validate rt198=true := by decide +kernel
private theorem vrt199 : validate rt199=true := by decide +kernel
private theorem vrt200 : validate rt200=true := joinRow (by decide +kernel) (by decide +kernel) vrt199
private theorem vrt201 : validate rt201=true := joinRow (by decide +kernel) vrt198 vrt200
private theorem vrt202 : validate rt202=true := by decide +kernel
private theorem vrt203 : validate rt203=true := by decide +kernel
private theorem vrt204 : validate rt204=true := joinRow (by decide +kernel) vrt202 vrt203
private theorem vrt205 : validate rt205=true := by decide +kernel
private theorem vrt206 : validate rt206=true := joinRow (by decide +kernel) vrt204 vrt205
private theorem vrt207 : validate rt207=true := joinRow (by decide +kernel) vrt201 vrt206
private theorem vrt208 : validate rt208=true := joinRow (by decide +kernel) vrt197 vrt207
private theorem vrt209 : validate rt209=true := joinRow (by decide +kernel) vrt190 vrt208
private theorem vrt210 : validate rt210=true := by decide +kernel
private theorem vrt211 : validate rt211=true := joinRow (by decide +kernel) vrt210 (by decide +kernel)
private theorem vrt212 : validate rt212=true := by decide +kernel
private theorem vrt213 : validate rt213=true := joinRow (by decide +kernel) vrt211 vrt212
private theorem vrt214 : validate rt214=true := by decide +kernel
private theorem vrt215 : validate rt215=true := joinRow (by decide +kernel) vrt214 (by decide +kernel)
private theorem vrt216 : validate rt216=true := by decide +kernel
private theorem vrt217 : validate rt217=true := joinRow (by decide +kernel) vrt215 vrt216
private theorem vrt218 : validate rt218=true := joinRow (by decide +kernel) vrt213 vrt217
private theorem vrt219 : validate rt219=true := by decide +kernel
private theorem vrt220 : validate rt220=true := by decide +kernel
private theorem vrt221 : validate rt221=true := joinRow (by decide +kernel) (by decide +kernel) vrt220
private theorem vrt222 : validate rt222=true := joinRow (by decide +kernel) vrt219 vrt221
private theorem vrt223 : validate rt223=true := by decide +kernel
private theorem vrt224 : validate rt224=true := by decide +kernel
private theorem vrt225 : validate rt225=true := joinRow (by decide +kernel) (by decide +kernel) vrt224
private theorem vrt226 : validate rt226=true := joinRow (by decide +kernel) vrt223 vrt225
private theorem vrt227 : validate rt227=true := joinRow (by decide +kernel) vrt222 vrt226
private theorem vrt228 : validate rt228=true := joinRow (by decide +kernel) vrt218 vrt227
private theorem vrt229 : validate rt229=true := by decide +kernel
private theorem vrt230 : validate rt230=true := by decide +kernel
private theorem vrt231 : validate rt231=true := joinRow (by decide +kernel) vrt229 vrt230
private theorem vrt232 : validate rt232=true := by decide +kernel
private theorem vrt233 : validate rt233=true := joinRow (by decide +kernel) vrt231 vrt232
private theorem vrt234 : validate rt234=true := by decide +kernel
private theorem vrt235 : validate rt235=true := by decide +kernel
private theorem vrt236 : validate rt236=true := joinRow (by decide +kernel) vrt234 vrt235
private theorem vrt237 : validate rt237=true := by decide +kernel
private theorem vrt238 : validate rt238=true := joinRow (by decide +kernel) (by decide +kernel) vrt237
private theorem vrt239 : validate rt239=true := joinRow (by decide +kernel) vrt236 vrt238
private theorem vrt240 : validate rt240=true := joinRow (by decide +kernel) vrt233 vrt239
private theorem vrt241 : validate rt241=true := by decide +kernel
private theorem vrt242 : validate rt242=true := joinRow (by decide +kernel) vrt241 (by decide +kernel)
private theorem vrt243 : validate rt243=true := by decide +kernel
private theorem vrt244 : validate rt244=true := joinRow (by decide +kernel) vrt243 (by decide +kernel)
private theorem vrt245 : validate rt245=true := joinRow (by decide +kernel) vrt242 vrt244
private theorem vrt246 : validate rt246=true := by decide +kernel
private theorem vrt247 : validate rt247=true := by decide +kernel
private theorem vrt248 : validate rt248=true := joinRow (by decide +kernel) vrt246 vrt247
private theorem vrt249 : validate rt249=true := by decide +kernel
private theorem vrt250 : validate rt250=true := by decide +kernel
private theorem vrt251 : validate rt251=true := joinRow (by decide +kernel) vrt249 vrt250
private theorem vrt252 : validate rt252=true := joinRow (by decide +kernel) vrt248 vrt251
private theorem vrt253 : validate rt253=true := joinRow (by decide +kernel) vrt245 vrt252
private theorem vrt254 : validate rt254=true := joinRow (by decide +kernel) vrt240 vrt253
private theorem vrt255 : validate rt255=true := joinRow (by decide +kernel) vrt228 vrt254
private theorem vrt256 : validate rt256=true := joinRow (by decide +kernel) vrt209 vrt255
private theorem vrt257 : validate rt257=true := joinRow (by decide +kernel) vrt177 vrt256
private theorem vrt258 : validate rt258=true := joinRow (by decide +kernel) vrt132 vrt257
private theorem vrt259 : validate rt259=true := joinRow (by decide +kernel) vrt72 vrt258
private theorem vrt260 : validate rt260=true := joinRow (by decide +kernel) vrt23 vrt259
theorem all_checked : validate table=true := vrt260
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

def quickWalk (row : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => row d
  | c::cs,d => if c*d≤H then quickWalk row H cs d ++ quickWalk row H cs (c*d) else row d
private theorem exceeds (row : Nat → List Nat) (H d : Nat) (xs : List Nat)
    (high : ∀q∈xs,H<q*d) : walk row H xs d = row d := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have no := high c List.mem_cons_self
    simpa only [walk,if_neg (Nat.not_le_of_gt no)] using ih (fun q h=>high q (List.mem_cons_of_mem c h))
private theorem quickWalk_eq (row : Nat → List Nat) (H : Nat) (xs : List Nat)
    (sorted : xs.Pairwise (·≤·)) (d : Nat) : quickWalk row H xs d = walk row H xs d := by
  induction xs generalizing d with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases alive : c*d≤H
    · simp only [quickWalk,walk,if_pos alive,ih tail]
    · rw [quickWalk,walk,if_neg alive,if_neg alive]
      exact (exceeds row H d cs (fun q h => (Nat.lt_of_not_ge alive).trans_le (Nat.mul_le_mul_right d (head q h)))).symm
private def increasing : List Nat → Bool
  | [] | [_] => true
  | x::y::ys => x≤y && increasing (y::ys)
private theorem increasing_ok : ∀ xs : List Nat, increasing xs=true → xs.Pairwise (·≤·)
  | [],_ => .nil
  | [x],_ => by simp
  | x::y::ys,h => by
    have cond : x≤y ∧ increasing (y::ys)=true := by simpa only [increasing,Bool.and_eq_true,decide_eq_true_eq] using h
    have tail := increasing_ok (y::ys) cond.2
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact cond.1
    · exact cond.1.trans ((List.pairwise_cons.mp tail).1 z hz)
def dispatch (row : Nat → List Nat) (H : Nat) (xs : List Nat) (d : Nat) :=
  if increasing xs then quickWalk row H xs d else walk row H xs d
theorem dispatch_eq (row : Nat → List Nat) (H : Nat) (xs : List Nat) (d : Nat) :
    dispatch row H xs d=walk row H xs d := by
  unfold dispatch
  split
  · rename_i h
    exact quickWalk_eq row H xs (increasing_ok xs h) d
  · rfl
def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (dispatch (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  simp only [dispatch_eq]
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
    choices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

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

private theorem twoVal (k f v : Nat) (odd : v%2=1) (lt : k<f) :
    valuation 2 f (2^k*v)=k := by
  induction k generalizing f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => simp [valuation,odd]
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f =>
      have shape : 2^(k+1)*v=2*(2^k*v) := by rw [pow_succ]; ac_rfl
      rw [shape,valuation]
      simp [ih f (by omega),Nat.add_comm]
def vTwo (p : Nat) : Nat :=
  let n:=p+1
  let k:=(n ^^^ p).log2
  let v:=n/2^k
  if k<128 && n==2^k*v && v%2==1 then k else valuation 2 128 n
theorem vTwo_eq (p : Nat) : vTwo p=valuation 2 128 (p+1) := by
  unfold vTwo
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ((congrArg (valuation 2 128) h.1.2).trans (twoVal _ _ _ h.2 h.1.1)).symm
  · rfl

def after (s : Node) (p : ℕ) : Node :=
  let k := vTwo p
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
  · rw [choices_eq_reference]
    apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter] at hp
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

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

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
  simpa only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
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
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,vTwo_eq,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,vTwo_eq,v2,dEq,r.den] using denStep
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
  rw [choices_eq_reference] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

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

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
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
namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def rawFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)

private inductive FloorTree where
  | nil
  | branch (p m : Nat) (l r : FloorTree)
private def getFloor (p : Nat) : FloorTree → Option Nat
  | .nil => none
  | .branch q m l r => if p < q then getFloor p l else if q < p then getFloor p r else some m
private def floorsOK : FloorTree → Bool
  | .nil => true
  | .branch p m l r => m == rawFloor p && floorsOK l && floorsOK r
private theorem getFloor_ok {t : FloorTree} (h : floorsOK t = true) {p m : Nat}
    (e : getFloor p t = some m) : m = rawFloor p := by
  induction t with
  | nil => simp [getFloor] at e
  | branch q u l r il ir =>
    simp only [floorsOK, Bool.and_eq_true, beq_iff_eq] at h
    unfold getFloor at e
    split at e
    · exact il h.1.2 e
    split at e
    · exact ir h.2 e
    have : p=q := by omega
    subst q
    exact (Option.some.inj e).symm.trans h.1.1
private theorem floorJoin {p m : Nat} {l r : FloorTree}
    (eq : m = rawFloor p) (x : floorsOK l=true) (y : floorsOK r=true) :
    floorsOK (.branch p m l r)=true := by simp [floorsOK,eq,x,y]
private def mt0 : FloorTree := (.branch 282577 23 (.branch 149503 23 (.branch 131071 16 (.branch 94207 23 .nil .nil) (.branch 141307 23 .nil .nil)) (.branch 253951 1 (.branch 194911 23 .nil .nil) (.branch 262111 1 .nil .nil))) (.branch 524221 23 (.branch 429823 4 (.branch 423931 23 .nil .nil) (.branch 507901 23 .nil .nil)) (.branch 565183 23 (.branch 524287 1 .nil .nil) (.branch 571261 4 .nil .nil))))
private def mt1 : FloorTree := (.branch 1048447 1 (.branch 761623 23 (.branch 589711 1 (.branch 584767 23 .nil .nil) (.branch 730111 16 .nil .nil)) (.branch 786271 23 (.branch 761731 23 .nil .nil) (.branch 1015423 4 .nil .nil))) (.branch 1179421 1 (.branch 1158217 23 (.branch 1048573 23 .nil .nil) (.branch 1178623 23 .nil .nil)) (.branch 1523107 23 (.branch 1345471 23 .nil .nil) (.branch 1572511 16 .nil .nil))))
private def mt2 : FloorTree := (.branch 584707 23 mt0 mt1)
private def mt3 : FloorTree := (.branch 2283583 23 (.branch 1934167 16 (.branch 1769167 16 (.branch 1754491 23 .nil .nil) (.branch 1793983 4 .nil .nil)) (.branch 2096893 23 (.branch 2031103 4 .nil .nil) (.branch 2243281 23 .nil .nil))) (.branch 2691067 16 (.branch 2339263 4 (.branch 2285047 23 .nil .nil) (.branch 2373247 1 .nil .nil)) (.branch 3047167 16 (.branch 2991103 4 .nil .nil) (.branch 3120643 23 .nil .nil))))
private def mt4 : FloorTree := (.branch 4521343 23 (.branch 3438583 23 (.branch 3391441 16 (.branch 3145327 23 .nil .nil) (.branch 3438223 23 .nil .nil)) (.branch 3587707 16 (.branch 3538147 23 .nil .nil) (.branch 4194271 4 .nil .nil))) (.branch 5114233 23 (.branch 4632871 1 (.branch 4570087 16 .nil .nil) (.branch 4746493 23 .nil .nil)) (.branch 5840767 23 (.branch 5795263 23 .nil .nil) (.branch 6241033 23 .nil .nil))))
private def mt5 : FloorTree := (.branch 3121087 23 mt3 mt4)
private def mt6 : FloorTree := (.branch 1572607 23 mt2 mt5)
private def mt7 : FloorTree := (.branch 10315483 4 (.branch 8126431 1 (.branch 8123383 23 (.branch 6782911 23 .nil .nil) (.branch 8126401 1 .nil .nil)) (.branch 9196807 16 (.branch 9042127 23 .nil .nil) (.branch 9492991 23 .nil .nil))) (.branch 12058531 23 (.branch 10762243 23 (.branch 10672891 4 .nil .nil) (.branch 10764211 16 .nil .nil)) (.branch 12474367 23 (.branch 12084481 1 .nil .nil) (.branch 12484543 23 .nil .nil))))
private def mt8 : FloorTree := (.branch 16248823 23 (.branch 14351863 23 (.branch 14239747 23 (.branch 13565767 23 .nil .nil) (.branch 14349463 23 .nil .nil)) (.branch 16123903 23 (.branch 15460231 23 .nil .nil) (.branch 16248703 23 .nil .nil))) (.branch 18711487 23 (.branch 16252861 23 (.branch 16252801 23 .nil .nil) (.branch 16777183 23 .nil .nil)) (.branch 18870727 23 (.branch 18714103 23 .nil .nil) (.branch 18874111 16 .nil .nil))))
private def mt9 : FloorTree := (.branch 12580093 23 mt7 mt8)
private def mt10 : FloorTree := (.branch 25161727 23 (.branch 23928577 1 (.branch 21345637 23 (.branch 20630767 23 .nil .nil) (.branch 23363551 16 .nil .nil)) (.branch 24948607 16 (.branch 23928823 23 .nil .nil) (.branch 24952831 23 .nil .nil))) (.branch 32251903 23 (.branch 28071871 23 (.branch 28065931 16 .nil .nil) (.branch 28703743 23 .nil .nil)) (.branch 32505793 23 (.branch 32505727 23 .nil .nil) (.branch 33292033 23 .nil .nil))))
private def mt11 : FloorTree := (.branch 37743907 23 (.branch 37067647 1 (.branch 36251833 23 (.branch 33554167 16 .nil .nil) (.branch 37062967 23 .nil .nil)) (.branch 37741471 23 (.branch 37421311 16 .nil .nil) (.branch 37741567 23 .nil .nil))) (.branch 41263087 1 (.branch 40662463 23 (.branch 38273023 23 .nil .nil) (.branch 41261551 23 .nil .nil)) (.branch 48228331 23 (.branch 47857153 23 .nil .nil) (.branch 48748801 4 .nil .nil))))
private def mt12 : FloorTree := (.branch 33548287 23 mt10 mt11)
private def mt13 : FloorTree := (.branch 20176657 16 mt9 mt12)
private def mt14 : FloorTree := (.branch 6290047 1 mt6 mt13)
private def mt15 : FloorTree := (.branch 55016887 23 (.branch 54253411 1 (.branch 50320351 16 (.branch 49930303 23 .nil .nil) (.branch 54216703 23 .nil .nil)) (.branch 54263227 23 (.branch 54263071 23 .nil .nil) (.branch 55015423 23 .nil .nil))) (.branch 61893343 23 (.branch 56958991 1 (.branch 56564743 23 .nil .nil) (.branch 61840927 23 .nil .nil)) (.branch 65003713 23 (.branch 64502791 23 .nil .nil) (.branch 65011447 16 .nil .nil))))
private def mt16 : FloorTree := (.branch 75497251 23 (.branch 72349183 23 (.branch 72336931 23 (.branch 71727247 23 .nil .nil) (.branch 72343423 23 .nil .nil)) (.branch 74125927 16 (.branch 73573663 23 .nil .nil) (.branch 74135293 23 .nil .nil))) (.branch 82523131 1 (.branch 82517311 4 (.branch 75497467 23 .nil .nil) (.branch 82523071 23 .nil .nil)) (.branch 85367221 1 (.branch 84844813 4 .nil .nil) (.branch 86011657 23 .nil .nil))))
private def mt17 : FloorTree := (.branch 67108351 4 mt15 mt16)
private def mt18 : FloorTree := (.branch 108526591 16 (.branch 100646911 23 (.branch 97492987 23 (.branch 96675847 23 .nil .nil) (.branch 97509343 23 .nil .nil)) (.branch 107606143 23 (.branch 106569487 23 .nil .nil) (.branch 108526111 16 .nil .nil))) (.branch 114806623 23 (.branch 113123071 16 (.branch 109163611 23 .nil .nil) (.branch 113124883 23 .nil .nil)) (.branch 129059263 4 (.branch 129006853 23 .nil .nil) (.branch 129059311 16 .nil .nil))))
private def mt19 : FloorTree := (.branch 151895047 23 (.branch 149685247 23 (.branch 146274367 16 (.branch 144702463 23 .nil .nil) (.branch 148305631 23 .nil .nil)) (.branch 150966271 16 (.branch 150964027 23 .nil .nil) (.branch 151887871 1 .nil .nil))) (.branch 172078957 23 (.branch 165046207 16 (.branch 153064063 4 .nil .nil) (.branch 170734441 23 .nil .nil)) (.branch 194991487 23 (.branch 186908671 23 .nil .nil) (.branch 195034351 16 .nil .nil))))
private def mt20 : FloorTree := (.branch 143567911 16 mt18 mt19)
private def mt21 : FloorTree := (.branch 86114143 23 mt17 mt20)
private def mt22 : FloorTree := (.branch 260045791 16 (.branch 224572441 1 (.branch 201326143 23 (.branch 201281407 16 .nil .nil) (.branch 217052911 1 .nil .nil)) (.branch 229637851 1 (.branch 229600621 1 .nil .nil) (.branch 259979263 23 .nil .nil))) (.branch 296503807 16 (.branch 286908991 23 (.branch 260046847 23 .nil .nil) (.branch 292298623 23 .nil .nil)) (.branch 299423743 23 (.branch 299370241 1 .nil .nil) (.branch 299425663 4 .nil .nil))))
private def mt23 : FloorTree := (.branch 344046631 4 (.branch 330051103 23 (.branch 303792127 23 (.branch 301989307 23 .nil .nil) (.branch 306151423 23 .nil .nil)) (.branch 341464867 23 (.branch 333403117 1 .nil .nil) (.branch 341468887 23 .nil .nil))) (.branch 426378691 23 (.branch 389990407 1 (.branch 373816831 23 .nil .nil) (.branch 402651967 23 .nil .nil)) (.branch 433733263 23 (.branch 426384823 23 .nil .nil) (.branch 434028031 1 .nil .nil))))
private def mt24 : FloorTree := (.branch 301932031 23 mt22 mt23)
private def mt25 : FloorTree := (.branch 536866807 23 (.branch 495147007 23 (.branch 459182263 23 (.branch 449149951 23 .nil .nil) (.branch 459259903 23 .nil .nil)) (.branch 520029463 23 (.branch 519962623 4 .nil .nil) (.branch 532610821 16 .nil .nil))) (.branch 603905023 23 (.branch 574271647 23 (.branch 573820927 23 .nil .nil) (.branch 603856831 23 .nil .nil)) (.branch 607576063 4 (.branch 603971551 23 .nil .nil) (.branch 612366631 23 .nil .nil))))
private def mt26 : FloorTree := (.branch 880185343 4 (.branch 747633631 1 (.branch 660185047 23 (.branch 660185023 23 .nil .nil) (.branch 666806527 23 .nil .nil)) (.branch 805203967 23 (.branch 798355423 4 .nil .nil) (.branch 805300003 23 .nil .nil))) (.branch 1039917313 23 (.branch 905035903 23 (.branch 880273663 4 .nil .nil) (.branch 1032053053 23 .nil .nil)) (.branch 1157439487 16 (.branch 1073733343 23 .nil .nil) (.branch 1197480961 23 .nil .nil))))
private def mt27 : FloorTree := (.branch 660184831 4 mt25 mt26)
private def mt28 : FloorTree := (.branch 436701037 1 mt24 mt27)
private def mt29 : FloorTree := (.branch 199753471 23 mt21 mt28)
private def mt30 : FloorTree := (.branch 48758491 23 mt14 mt29)
private def mt31 : FloorTree := (.branch 1495263487 23 (.branch 1320369151 4 (.branch 1224734431 23 (.branch 1207956031 23 .nil .nil) (.branch 1320150541 23 .nil .nil)) (.branch 1320372607 23 (.branch 1320372223 23 .nil .nil) (.branch 1495245823 23 .nil .nil))) (.branch 1560279103 23 (.branch 1531428991 1 (.branch 1495266523 23 .nil .nil) (.branch 1546813633 23 .nil .nil)) (.branch 1610283007 23 (.branch 1610251231 16 .nil .nil) (.branch 1610407423 23 .nil .nil))))
private def mt32 : FloorTree := (.branch 2080366303 23 (.branch 1822381927 1 (.branch 1760352001 23 (.branch 1736088391 23 .nil .nil) (.branch 1760559103 23 .nil .nil)) (.branch 2064113473 23 (.branch 1836806143 23 .nil .nil) (.branch 2079833983 23 .nil .nil))) (.branch 2147483647 23 (.branch 2147205121 23 (.branch 2130434143 23 .nil .nil) (.branch 2147477503 23 .nil .nil)) (.branch 2314854403 23 (.branch 2296700143 23 .nil .nil) (.branch 2314969687 23 .nil .nil))))
private def mt33 : FloorTree := (.branch 1734916111 16 mt31 mt32)
private def mt34 : FloorTree := (.branch 2415427327 23 (.branch 2372328157 23 (.branch 2315251711 4 (.branch 2315230207 16 .nil .nil) (.branch 2338376203 23 .nil .nil)) (.branch 2372918143 23 (.branch 2372890111 23 .nil .nil) (.branch 2413817347 16 .nil .nil))) (.branch 2640740191 23 (.branch 2449165183 23 (.branch 2415624187 23 .nil .nil) (.branch 2640739327 23 .nil .nil)) (.branch 2753247247 23 (.branch 2752373047 23 .nil .nil) (.branch 2990521087 23 .nil .nil))))
private def mt35 : FloorTree := (.branch 3472835551 23 (.branch 3086984191 23 (.branch 3062857981 23 (.branch 3062504923 23 .nil .nil) (.branch 3086983363 23 .nil .nil)) (.branch 3193438207 1 (.branch 3092981503 23 .nil .nil) (.branch 3220676611 1 .nil .nil))) (.branch 3644763601 23 (.branch 3593197567 23 (.branch 3521080831 23 .nil .nil) (.branch 3642723583 23 .nil .nil)) (.branch 3674205607 23 (.branch 3673462783 23 .nil .nil) (.branch 4128178687 23 .nil .nil))))
private def mt36 : FloorTree := (.branch 2990526883 23 mt34 mt35)
private def mt37 : FloorTree := (.branch 2314993663 4 mt33 mt36)
private def mt38 : FloorTree := (.branch 4629569023 4 (.branch 4260888607 23 (.branch 4160716831 23 (.branch 4159700983 23 .nil .nil) (.branch 4160741383 23 .nil .nil)) (.branch 4294148101 16 (.branch 4261412863 23 .nil .nil) (.branch 4590543871 23 .nil .nil))) (.branch 4830920671 23 (.branch 4830855151 23 (.branch 4827630091 4 .nil .nil) (.branch 4830908287 1 .nil .nil)) (.branch 4898342047 23 (.branch 4860608503 23 .nil .nil) (.branch 4898908381 16 .nil .nil))))
private def mt39 : FloorTree := (.branch 6441005023 23 (.branch 6125778943 23 (.branch 5979566863 4 (.branch 5463437887 23 .nil .nil) (.branch 5980946431 1 .nil .nil)) (.branch 6386876413 23 (.branch 6386843383 23 .nil .nil) (.branch 6391074847 23 .nil .nil))) (.branch 6945693631 23 (.branch 6442431487 1 (.branch 6441664507 16 .nil .nil) (.branch 6945671167 23 .nil .nil)) (.branch 7041370051 23 (.branch 6987202687 23 .nil .nil) (.branch 7041480703 23 .nil .nil))))
private def mt40 : FloorTree := (.branch 4898937727 23 mt38 mt39)
private def mt41 : FloorTree := (.branch 8522758417 23 (.branch 7290750721 23 (.branch 7184879551 23 (.branch 7042189303 23 .nil .nil) (.branch 7289527711 23 .nil .nil)) (.branch 8320475263 23 (.branch 7922352127 23 .nil .nil) (.branch 8321465311 1 .nil .nil))) (.branch 9260908543 23 (.branch 8588877823 23 (.branch 8522760703 23 .nil .nil) (.branch 9259710463 4 .nil .nil)) (.branch 9261022207 23 (.branch 9260920831 23 .nil .nil) (.branch 9353560063 23 .nil .nil))))
private def mt42 : FloorTree := (.branch 10562957311 16 (.branch 9662459647 23 (.branch 9661710271 23 (.branch 9579855871 4 .nil .nil) (.branch 9661841407 23 .nil .nil)) (.branch 9720307711 23 (.branch 9662496751 23 .nil .nil) (.branch 9796632583 23 .nil .nil))) (.branch 12251468143 23 (.branch 11022480823 23 (.branch 10927004287 1 .nil .nil) (.branch 11962138087 23 .nil .nil)) (.branch 12882796543 23 (.branch 12346452991 16 .nil .nil) (.branch 12882804607 16 .nil .nil))))
private def mt43 : FloorTree := (.branch 9491670823 23 mt41 mt42)
private def mt44 : FloorTree := (.branch 7041482743 23 mt40 mt43)
private def mt45 : FloorTree := (.branch 4159668223 23 mt37 mt44)
private def mt46 : FloorTree := (.branch 16642930621 23 (.branch 14696822527 1 (.branch 13974437887 23 (.branch 13891346431 23 .nil .nil) (.branch 14696822431 16 .nil .nil)) (.branch 16640901127 16 (.branch 16640704543 23 .nil .nil) (.branch 16642867327 23 .nil .nil))) (.branch 18518254591 16 (.branch 17043546271 23 (.branch 17042530303 23 .nil .nil) (.branch 18365284351 23 .nil .nil)) (.branch 18522013687 23 (.branch 18521391103 23 .nil .nil) (.branch 19172716543 23 .nil .nil))))
private def mt47 : FloorTree := (.branch 25551699967 23 (.branch 23924212771 16 (.branch 19592200063 23 (.branch 19327351807 23 .nil .nil) (.branch 22026125311 16 .nil .nil)) (.branch 24748629313 23 (.branch 24503077231 16 .nil .nil) (.branch 24964496383 23 .nil .nil))) (.branch 25769752831 16 (.branch 25764036607 1 (.branch 25764019711 23 .nil .nil) (.branch 25769730043 23 .nil .nil)) (.branch 29163002887 16 (.branch 28165480207 16 .nil .nil) (.branch 31662343351 23 .nil .nil))))
private def mt48 : FloorTree := (.branch 19307039743 23 mt46 mt47)
private def mt49 : FloorTree := (.branch 38646837247 23 (.branch 37036556287 23 (.branch 33285865471 23 (.branch 33285860863 4 .nil .nil) (.branch 37036508671 16 .nil .nil)) (.branch 38319423487 23 (.branch 37966690303 23 .nil .nil) (.branch 38621040727 23 .nil .nil))) (.branch 47848425727 23 (.branch 44051955967 23 (.branch 39186755071 23 .nil .nil) (.branch 44089630723 4 .nil .nil)) (.branch 51095011327 23 (.branch 51094359361 23 .nil .nil) (.branch 51103302463 23 .nil .nil))))
private def mt50 : FloorTree := (.branch 66571722487 23 (.branch 55517746057 23 (.branch 55084124527 23 (.branch 51539509183 23 .nil .nil) (.branch 55084170247 23 .nil .nil)) (.branch 56337783871 16 (.branch 55517857663 23 .nil .nil) (.branch 58785265663 23 .nil .nil))) (.branch 87415600123 23 (.branch 77242155103 23 (.branch 68718952447 23 .nil .nil) (.branch 77294501887 16 .nil .nil)) (.branch 98771621887 23 (.branch 95673069823 23 .nil .nil) (.branch 98783492671 23 .nil .nil))))
private def mt51 : FloorTree := (.branch 51528039391 4 mt49 mt50)
private def mt52 : FloorTree := (.branch 33277345663 23 mt48 mt51)
private def mt53 : FloorTree := (.branch 148146225151 1 (.branch 133143444991 23 (.branch 103058112511 4 (.branch 103057457311 4 .nil .nil) (.branch 115844497423 23 .nil .nil)) (.branch 137422045183 4 (.branch 136348565503 23 .nil .nil) (.branch 137437872127 23 .nil .nil))) (.branch 264206557183 23 (.branch 155524923391 23 (.branch 148176109567 23 .nil .nil) (.branch 206116487167 23 .nil .nil)) (.branch 266286886783 23 (.branch 266286399487 16 .nil .nil) (.branch 266286886903 4 .nil .nil))))
private def mt54 : FloorTree := (.branch 313498161247 23 (.branch 274842779647 23 (.branch 272696870911 23 (.branch 266287972351 23 .nil .nil) (.branch 272729643007 23 .nil .nil)) (.branch 306555127807 23 (.branch 274842779713 23 .nil .nil) (.branch 313496591623 23 .nil .nil))) (.branch 412249747423 23 (.branch 395133943807 16 (.branch 313532612461 1 .nil .nil) (.branch 412224585727 23 .nil .nil)) (.branch 532573779967 16 (.branch 450703130623 23 .nil .nil) (.branch 549686607871 23 .nil .nil))))
private def mt55 : FloorTree := (.branch 266286891007 16 mt53 mt54)
private def mt56 : FloorTree := (.branch 1099503239167 23 (.branch 1065147564031 23 (.branch 617937895423 23 (.branch 613110775807 23 .nil .nil) (.branch 817520180863 23 .nil .nil)) (.branch 1099374264577 23 (.branch 1065151889407 16 .nil .nil) (.branch 1099376361463 4 .nil .nil))) (.branch 1254128058367 23 (.branch 1236933804031 23 (.branch 1226220511231 23 .nil .nil) (.branch 1254122061823 23 .nil .nil)) (.branch 2488665047551 16 (.branch 2199006445567 23 .nil .nil) (.branch 4260590256127 1 .nil .nil))))
private def mt57 : FloorTree := (.branch 19619528179711 1 (.branch 8796067856383 23 (.branch 7211250089983 4 (.branch 6540127895551 1 .nil .nil) (.branch 8521181560831 23 .nil .nil)) (.branch 9954660190207 23 (.branch 9887006326783 23 .nil .nil) (.branch 11277366591487 23 .nil .nil))) (.branch 70368206127103 23 (.branch 26383967320063 23 (.branch 20066086682623 4 .nil .nil) (.branch 34084721917951 23 .nil .nil)) (.branch 105531641429503 23 (.branch 70368542818303 23 .nil .nil) (.branch 321057386921983 23 .nil .nil))))
private def mt58 : FloorTree := (.branch 4260607557631 23 mt56 mt57)
private def mt59 : FloorTree := (.branch 607466960767 23 mt55 mt58)
private def mt60 : FloorTree := (.branch 103056078847 23 mt52 mt59)
private def mt61 : FloorTree := (.branch 12884877307 23 mt45 mt60)
private def mt62 : FloorTree := (.branch 1197481951 23 mt30 mt61)
private theorem vmt0 : floorsOK mt0=true := by decide +kernel
private theorem vmt1 : floorsOK mt1=true := by decide +kernel
private theorem vmt2 : floorsOK mt2=true := floorJoin (by decide +kernel) vmt0 vmt1
private theorem vmt3 : floorsOK mt3=true := by decide +kernel
private theorem vmt4 : floorsOK mt4=true := by decide +kernel
private theorem vmt5 : floorsOK mt5=true := floorJoin (by decide +kernel) vmt3 vmt4
private theorem vmt6 : floorsOK mt6=true := floorJoin (by decide +kernel) vmt2 vmt5
private theorem vmt7 : floorsOK mt7=true := by decide +kernel
private theorem vmt8 : floorsOK mt8=true := by decide +kernel
private theorem vmt9 : floorsOK mt9=true := floorJoin (by decide +kernel) vmt7 vmt8
private theorem vmt10 : floorsOK mt10=true := by decide +kernel
private theorem vmt11 : floorsOK mt11=true := by decide +kernel
private theorem vmt12 : floorsOK mt12=true := floorJoin (by decide +kernel) vmt10 vmt11
private theorem vmt13 : floorsOK mt13=true := floorJoin (by decide +kernel) vmt9 vmt12
private theorem vmt14 : floorsOK mt14=true := floorJoin (by decide +kernel) vmt6 vmt13
private theorem vmt15 : floorsOK mt15=true := by decide +kernel
private theorem vmt16 : floorsOK mt16=true := by decide +kernel
private theorem vmt17 : floorsOK mt17=true := floorJoin (by decide +kernel) vmt15 vmt16
private theorem vmt18 : floorsOK mt18=true := by decide +kernel
private theorem vmt19 : floorsOK mt19=true := by decide +kernel
private theorem vmt20 : floorsOK mt20=true := floorJoin (by decide +kernel) vmt18 vmt19
private theorem vmt21 : floorsOK mt21=true := floorJoin (by decide +kernel) vmt17 vmt20
private theorem vmt22 : floorsOK mt22=true := by decide +kernel
private theorem vmt23 : floorsOK mt23=true := by decide +kernel
private theorem vmt24 : floorsOK mt24=true := floorJoin (by decide +kernel) vmt22 vmt23
private theorem vmt25 : floorsOK mt25=true := by decide +kernel
private theorem vmt26 : floorsOK mt26=true := by decide +kernel
private theorem vmt27 : floorsOK mt27=true := floorJoin (by decide +kernel) vmt25 vmt26
private theorem vmt28 : floorsOK mt28=true := floorJoin (by decide +kernel) vmt24 vmt27
private theorem vmt29 : floorsOK mt29=true := floorJoin (by decide +kernel) vmt21 vmt28
private theorem vmt30 : floorsOK mt30=true := floorJoin (by decide +kernel) vmt14 vmt29
private theorem vmt31 : floorsOK mt31=true := by decide +kernel
private theorem vmt32 : floorsOK mt32=true := by decide +kernel
private theorem vmt33 : floorsOK mt33=true := floorJoin (by decide +kernel) vmt31 vmt32
private theorem vmt34 : floorsOK mt34=true := by decide +kernel
private theorem vmt35 : floorsOK mt35=true := by decide +kernel
private theorem vmt36 : floorsOK mt36=true := floorJoin (by decide +kernel) vmt34 vmt35
private theorem vmt37 : floorsOK mt37=true := floorJoin (by decide +kernel) vmt33 vmt36
private theorem vmt38 : floorsOK mt38=true := by decide +kernel
private theorem vmt39 : floorsOK mt39=true := by decide +kernel
private theorem vmt40 : floorsOK mt40=true := floorJoin (by decide +kernel) vmt38 vmt39
private theorem vmt41 : floorsOK mt41=true := by decide +kernel
private theorem vmt42 : floorsOK mt42=true := by decide +kernel
private theorem vmt43 : floorsOK mt43=true := floorJoin (by decide +kernel) vmt41 vmt42
private theorem vmt44 : floorsOK mt44=true := floorJoin (by decide +kernel) vmt40 vmt43
private theorem vmt45 : floorsOK mt45=true := floorJoin (by decide +kernel) vmt37 vmt44
private theorem vmt46 : floorsOK mt46=true := by decide +kernel
private theorem vmt47 : floorsOK mt47=true := by decide +kernel
private theorem vmt48 : floorsOK mt48=true := floorJoin (by decide +kernel) vmt46 vmt47
private theorem vmt49 : floorsOK mt49=true := by decide +kernel
private theorem vmt50 : floorsOK mt50=true := by decide +kernel
private theorem vmt51 : floorsOK mt51=true := floorJoin (by decide +kernel) vmt49 vmt50
private theorem vmt52 : floorsOK mt52=true := floorJoin (by decide +kernel) vmt48 vmt51
private theorem vmt53 : floorsOK mt53=true := by decide +kernel
private theorem vmt54 : floorsOK mt54=true := by decide +kernel
private theorem vmt55 : floorsOK mt55=true := floorJoin (by decide +kernel) vmt53 vmt54
private theorem vmt56 : floorsOK mt56=true := by decide +kernel
private theorem vmt57 : floorsOK mt57=true := by decide +kernel
private theorem vmt58 : floorsOK mt58=true := floorJoin (by decide +kernel) vmt56 vmt57
private theorem vmt59 : floorsOK mt59=true := floorJoin (by decide +kernel) vmt55 vmt58
private theorem vmt60 : floorsOK mt60=true := floorJoin (by decide +kernel) vmt52 vmt59
private theorem vmt61 : floorsOK mt61=true := floorJoin (by decide +kernel) vmt45 vmt60
private theorem vmt62 : floorsOK mt62=true := floorJoin (by decide +kernel) vmt30 vmt61
def multFloor (p : Nat) := (getFloor p mt62).getD (rawFloor p)
private theorem floor_eq (p : Nat) : multFloor p = rawFloor p := by
  unfold multFloor
  cases e : getFloor p mt62 with
  | none => rfl
  | some m => exact getFloor_ok vmt62 e

def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def gain (s : Node) (p : Nat) := if enabled s then multFloor p else min (multFloor p) 3
def effect (s : Node) (p : Nat) : Nat := shifted p (gain s p)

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
  rw [floor_eq]
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := (floor_eq p).trans_le (default_hi _)
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := (floor_eq p).trans_le <| item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes true a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · exact Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed)) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes true a s S) (en : enabled s=true)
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

theorem gain_pos (s : Node) (p : Nat) : 1 ≤ gain s p := by
  unfold gain
  split
  · exact multi_pos _
  · exact le_min (multi_pos _) (by decide)
theorem edge_gain {a s S r p} (st : Realizes true a s S)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*gain s r*r ≤ p+1 := by
  unfold gain
  split
  · rename_i en
    exact edge_mult st en hr hp dv
  · obtain ⟨rp,rb⟩ := st.state.future _ hr
    obtain ⟨pp,pb⟩ := st.state.future _ hp
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k,form⟩ := ((Nat.coprime_primes Nat.prime_two rp).mpr (by omega)).mul_dvd_of_dvd_of_dvd even dv
    have kp : 0<k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
    have low : min (multFloor r) 3 ≤ k := by
      by_cases big : 3≤k
      · exact (min_le_right _ _).trans big
      · have mem : k∈factors := by simp [factors] <;> omega
        have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
        exact (min_le_left _ _).trans (first_le mem (e ▸ parent_possible st hp))
    rw [form,mul_right_comm 2 r k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 low)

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
  exact shifted_ge hp (gain_pos _ _)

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

end OMA.ElevenRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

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

namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes true a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    have mp := gain_pos s p
    have step := shifted_cap (p:=p) (by omega) mp
    have h : 2 ≤ 2*gain s p*p-1 := by rw [Nat.mul_assoc]; have := Nat.mul_le_mul_right p mp; omega
    change AW p ≤ _
    exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    have m := edge_gain r hx hp dvd
    have t := gain_pos s x
    have h : 2 ≤ 2*gain s x*x-1 := by rw [Nat.mul_assoc]; have := Nat.mul_le_mul_right x t; omega
    have hB := B_anti h (show 2*gain s x*x-1 ≤ p by omega)
    exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)

theorem root_old {a s S} (st : Realizes true a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes true a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW (effect s p)) ≤ mers) :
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
    have leM : (∏p∈EM,wt p) ≤ mers := boundM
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

end OMA.ElevenRapid

namespace OMA.ElevenRapid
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

private def massWeight (b : Bool) (p : Nat) := shifted p (if b then multFloor p else min (multFloor p) 3)
private def mass (b : Bool) (ms : List Nat) : Ratio :=
  ms.foldl (fun v p => includePath v (massWeight b p)) ⟨2^60,2^60-1⟩
private def mass0 (b : Bool) : Ratio := if b then ⟨8363331652158050033157238457131779158207231461181259665387814912000,3887313530324227687983133908384629477586441919918299598320688680000⟩ else ⟨3198860859432424545949260090891489381686438522791679254349695942656,1483463572144863115906541161339304086213393456472289879371184000000⟩
private theorem mval0 (b : Bool) : mass0 b = mass b [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass1 (b : Bool) : Ratio := if b then ⟨1393888608693008338859539742855296526367871910196876610897969152000,971828382581056921995783477096157369396610479979574899580172170000⟩ else ⟨533143476572070757658210015148581563614406420465279875724949323776,370865893036215778976635290334826021553348364118072469842796000000⟩
private theorem mval1 (b : Bool) : mass1 b = mass b [7,31,127,8191,131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass2 (b : Bool) : Ratio := if b then ⟨174236076086626042357442467856912065795983988774609576362246144000,161971397096842820332630579516026228232768413329929149930028695000⟩ else ⟨66642934571508844707276251893572695451800802558159984465618665472,61810982172702629829439215055804336925558060686345411640466000000⟩
private theorem mval2 (b : Bool) : mass2 b = mass b [31,127,8191,131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass3 (b : Bool) : Ratio := if b then ⟨5444877377707063823670077120528502056124499649206549261320192000,5399046569894760677754352650534207607758947110997638331000956500⟩ else ⟨2082591705359651397102382871674146732868775079942499514550583296,2060366072423420994314640501860144564185268689544847054682200000⟩
private theorem mval3 (b : Bool) : mass3 b = mass b [127,8191,131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass4 (b : Bool) : Ratio := if b then ⟨22223989296763525810898273961340824718875508772271629638041600,22218298641542225011334784570099619785016243255134314119345500⟩ else ⟨10846831798748184359908244123302847567024870208033851638284288,10844031960123268391129686851895497706238256260762352919380000⟩
private theorem mval4 (b : Bool) : mass4 b = mass b [8191,131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass5 (b : Bool) : Ratio := if b then ⟨2712889318452578834338168208171487392440858004427689164800,2712856976989282663166640362649526225276708578160477914450⟩ else ⟨1324076147308127973621611831457867134646590601566632280064,1324057626388677459234393999010439280370971460410543702000⟩
private theorem mval5 (b : Bool) : mass5 b = mass b [131071,524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass6 (b : Bool) : Ratio := if b then ⟨10995688762103974231580226440872911696278247283097600,10995646811537253266510108027486619401172614322090450⟩ else ⟨6734599544820800647082579709156632154574537158033408,6734573850180958156080658774454692534159544776917000⟩
private theorem mval6 (b : Bool) : mass6 b = mass b [524287,2147483647,2305843009213693951] := by cases b <;> rfl
private def mass7 (b : Bool) : Ratio := if b then ⟨20972611927230785811577275163408110992962355200,20972611917040037816211205386919771653587191575⟩ else ⟨12845229234353638929524573725045456227444719616,12845229226378270936245977909871124794786709500⟩
private theorem mval7 (b : Bool) : mass7 b = mass b [2147483647,2305843009213693951] := by cases b <;> rfl
private def mass8 (b : Bool) : Ratio := if b then ⟨5095373983842177512413619896205705216,5095373983842177505688244452665764525⟩ else ⟨3987683987354747618711421180841033728,3987683987354747612946813657806798850⟩
private theorem mval8 (b : Bool) : mass8 b = mass b [2305843009213693951] := by cases b <;> rfl
private def mass9 (b : Bool) : Ratio := if b then ⟨1152921504606846976,1152921504606846975⟩ else ⟨1152921504606846976,1152921504606846975⟩
private theorem mval9 (b : Bool) : mass9 b = mass b [] := by cases b <;> rfl
private def massAt (b : Bool) (x : Nat) : Ratio :=
  if x≤3 then mass0 b else if x≤7 then mass1 b else if x≤31 then mass2 b else if x≤127 then mass3 b else if x≤8191 then mass4 b else if x≤131071 then mass5 b else if x≤524287 then mass6 b else if x≤2147483647 then mass7 b else if x≤2305843009213693951 then mass8 b else mass9 b
private theorem massAt_eq (b : Bool) (x : Nat) : massAt b x = mass b (mersennes.filter (fun p=>decide (x≤p))) := by
  unfold massAt
  split
  · rw [mval0]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval1]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval2]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval3]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval4]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval5]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval6]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval7]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  split
  · rw [mval8]
    congr 1
    simp only [mersennes,List.filter_cons,List.filter_nil]
    repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
  rw [mval9]
  congr 1
  simp only [mersennes,List.filter_cons,List.filter_nil]
  repeat first | rw [if_pos (decide_eq_true (by omega))] | rw [if_neg (by simp only [decide_eq_true_eq];omega)]
def effectiveTail (s : Node) (first : Nat) : Ratio :=
  if 2305843009213693951 < first then mersenneTail first else massAt (enabled s) first
def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (effectiveTail s first)
  if s.parts.isEmpty then start else [1,2,3,4,5].foldl (smoothCap ps s C) start


private theorem upper_expand (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) :
    upper s ps first C P = [1,2,3,4,5].foldl (smoothCap ps s C)
      (P.foldl (fun v x=>includePath v x.2) (effectiveTail s first)) := by
  cases h : s.parts with
  | nil => simp [upper,h,smoothCap]
  | cons j js => simp [upper,h]
def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).all (fun p=>run scale k (after s p))

end OMA.ElevenRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenRapid
private theorem effective_tail_bound (s : Node) (x : Nat) (R : Finset Nat)
    (xb : 2≤x) (prime : ∀p∈R,p.Prime) (form : ∀p∈R,∃k:Nat,p+1=2^k)
    (lower : ∀p∈R,x≤p) :
    (∏p∈R,BW (effect s p)) ≤ val (effectiveTail s x) := by
  classical
  have mono (A : Finset Nat) (sub : A⊆R) :
      (∏p∈A,BW (effect s p)) ≤ ∏p∈A,BW p :=
    Finset.prod_le_prod (fun p h=>(bpos ((prime _ (sub h)).two_le.trans (effect_ge s (prime _ (sub h)).two_le))).le)
      (fun p h=>OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (prime _ (sub h)).two_le (effect_ge s (prime _ (sub h)).two_le))
  by_cases big : 2305843009213693951 < x
  · rw [effectiveTail,if_pos big]
    have mt := congrArg Core243Large.Frac.val (tail_frac x (by omega))
    change val (mersenneTail x)=_ at mt
    rw [mt]
    exact (mono R (by rfl)).trans (Core243Large.mersenne_dynamic (x-1) R prime form (fun p hp=>by have := lower p hp;omega))
  let A:=R.filter (fun p=>p≤2305843009213693951)
  let B:=R.filter (fun p=>¬p≤2305843009213693951)
  let ms:=mersennes.filter (fun p=>decide (x≤p))
  have am : A⊆R := Finset.filter_subset _ _
  have bm : B⊆R := Finset.filter_subset _ _
  have mspos (p) (h:p∈ms) : 2≤p := by
    have := (List.mem_filter.mp h).2
    simpa using (show 2≤p from xb.trans (of_decide_eq_true this))
  have asub : A⊆ms.toFinset := by
    intro p hp
    obtain ⟨k,hk⟩ := form p (am hp)
    have pl := (Finset.mem_filter.mp hp).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨Core243Large.mSmall (prime p (am hp)) hk (by norm_num;omega),decide_eq_true (lower p (am hp))⟩)
  have sm : (∏p∈A,BW (effect s p)) ≤ ∏p∈ms.toFinset,BW (effect s p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le asub
    · exact fun p hp=>(bpos ((prime p (am hp)).two_le.trans (effect_ge s (prime p (am hp)).two_le))).le
    · intro p hp _
      have h:=mspos p (List.mem_toFinset.mp hp)
      exact bone (h.trans (effect_ge s h))
  have tail := Core243Large.mersenne_dynamic 2305843009213693951 B (fun p h=>prime p (bm h))
    (fun p h=>form p (bm h)) (fun p h=>by have := (Finset.mem_filter.mp h).2; omega)
  have const : (Core243Large.mtDynamic 2305843009213693951).val = val ⟨2^60,2^60-1⟩ := by
    decide +kernel
  rw [const] at tail
  have spl := (Finset.prod_filter_mul_prod_filter_not R (fun p => p≤2305843009213693951) (fun p=>BW (effect s p))).symm
  rw [spl,effectiveTail,if_neg big,massAt_eq]
  change _ ≤ val (ms.foldl (fun v p=>includePath v (effect s p)) _)
  rw [fold_factor ms _ (fun p=>BW (effect s p)) (fun v p hp=>inc_val v (by have h:=mspos p hp;have := effect_ge s h;omega))]
  have nd : mersennes.Nodup := by decide
  rw [← List.prod_toFinset (fun p=>BW (effect s p)) (nd.filter _)]
  conv_rhs => rw [mul_comm]
  exact mul_le_mul sm ((mono B bm).trans tail)
    (Finset.prod_nonneg fun p hp=>(bpos ((prime p (bm hp)).two_le.trans (effect_ge s (prime p (bm hp)).two_le))).le)
    (Finset.prod_nonneg fun p hp=>by have h:=mspos p (List.mem_toFinset.mp hp);exact (bpos (h.trans (effect_ge s h))).le)
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(val (effectiveTail s x))) := by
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
    rw [smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  rw [upper_expand]
  rw [fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>inc_val v (by have h:=pos w hw; omega)),
    ws,←sint]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenRapid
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

theorem coverage_bound {a s S x xs C} (r : Realizes true a s S)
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
    exact ElevenRemainingWeight.smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply ElevenReplayCap.effective_tail_bound s x R hh.1 (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

private theorem no_prune {a s S x xs scan} (r : Realizes true a s S)
    (ha : 262  ≤  a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p  ≤  scan) : cut s x scan xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=prices s (x::xs) scan
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P yesParts.2
  change W   ≤   (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W   ≤   v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold   ≤   N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)   ≤   N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _   ≤   (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _   ≤   (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)  ≤  2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem mem_keep {a s S hi scan p} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p  ≤  q) (hiP : p  ≤  hi) (wide : hi  ≤  scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x  ≤  p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

theorem run_sound {a s S} (ha : 262  ≤  a) (scale fuel : ℕ)
    (r : Realizes true a s S) : run scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi  ≤  scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  scan+1)
      then false else (keep s hi scan (ElevenCensusReplay.choices true s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos ∨ 2^128  ≤  scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p  ≤  scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenRapid

namespace OMA.ElevenRapid.Guided
open ElevenCensusReplay
inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else
    let rs := xs.map (fun p => (spent s p,p))
    let base := s.openPrimes.map (fun r => (r,C+1))
    let unary := rs.foldl (fun acc x => match x.1 with
      | [r] => lowerAt acc r x.2 | _ => acc) base
    rs.foldl (fun acc x => match x.1 with
      | _::_::_ => match bestSlot x.1 acc with
        | some (r,_) => lowerAt acc r x.2 | none => acc
      | _ => acc) unary

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

private def budget (C : Nat) (w : Nat → Nat) : List Nat → Nat
  | [] => C+1
  | p::xs => min (w p) (budget C w xs)

private theorem budget_bound (C : Nat) (w : Nat → Nat) (xs : List Nat)
    (cpos : 1 ≤ C) (pos : ∀p∈xs,2 ≤ w p) : 2 ≤ budget C w xs ∧ budget C w xs ≤ C+1 := by
  induction xs with
  | nil => simp only [budget]; omega
  | cons p ps ih =>
    have ⟨lo,hi⟩ := ih (fun q h => pos q (List.mem_cons_of_mem _ h))
    exact ⟨le_min (pos p List.mem_cons_self) lo, (min_le_right _ _).trans hi⟩

private theorem budget_le (C : Nat) (w : Nat → Nat) {p : Nat} {xs : List Nat} (h : p∈xs) :
    budget C w xs ≤ w p := by
  induction xs with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hh)

private def owners (C : Nat) (w : Nat → Nat) : List Nat → List Nat → Prices
  | [],_ => []
  | r::rs,ps =>
    let split := ps.partition fun p => (p+1)%r==0
    (r,budget C w split.1) :: owners C w rs split.2

private theorem owners_keys (C : Nat) (w : Nat → Nat) (os ps : List Nat) :
    (owners C w os ps).map Prod.fst = os := by
  induction os generalizing ps with
  | nil => rfl
  | cons r rs ih => simp only [owners,List.map_cons,ih]

private theorem owners_range (C : Nat) (w : Nat → Nat) (os ps : List Nat)
    (cpos : 1 ≤ C) (pos : ∀p∈ps,2 ≤ w p) :
    ∀x∈owners C w os ps, 2 ≤ x.2 ∧ x.2 ≤ C+1 := by
  induction os generalizing ps with
  | nil => simp [owners]
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · apply budget_bound _ _ _ cpos
      intro p hp
      exact pos p (List.mem_filter.mp (by simpa only [List.partition_eq_filter_filter] using hp)).1
    · apply ih _ _ x mem
      intro p hp
      exact pos p (List.mem_filter.mp (by simpa only [List.partition_eq_filter_filter] using hp)).1

private theorem owners_charge (C : Nat) (w : Nat → Nat) (os ps : List Nat) {p : Nat}
    (hp : p∈ps) (someRoot : ∃r∈os, (p+1)%r=0) :
    ∃x∈owners C w os ps, (p+1)%x.1=0 ∧ x.2 ≤ w p := by
  induction os generalizing ps with
  | nil => simp at someRoot
  | cons r rs ih =>
    by_cases d : (p+1)%r=0
    · refine ⟨_,List.mem_cons_self,d,budget_le _ _ ?_⟩
      simp [List.partition_eq_filter_filter,hp,d]
    · obtain ⟨u,hu,ud⟩ := someRoot
      have ur : u∈rs := (List.mem_cons.mp hu).resolve_left (fun h => d (h ▸ ud))
      obtain ⟨x,hx,h1,h2⟩ := ih ((ps.partition (fun t => (t+1)%r==0)).2)
        (by simp [List.partition_eq_filter_filter,hp,d]) ⟨u,ur,ud⟩
      exact ⟨x,List.mem_cons_of_mem _ hx,h1,h2⟩

private def priceWeight (s : Node) (rich : Bool) (p : Nat) := if rich then effect s p else p

private theorem owners_cover (s : Node) (C : Nat) (rich : Bool) (ps : List Nat)
    (hc : 1 ≤ C) (lo : ∀p∈ps,2 ≤ p) :
    coverage s ps C (owners C (priceWeight s rich) s.openPrimes ps)=true := by
  have wlo (p : Nat) (h : p∈ps) : 2 ≤ priceWeight s rich p := by
    unfold priceWeight
    split
    · exact (lo p h).trans (effect_ge _ (lo p h))
    · exact lo p h
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨⟨owners_keys _ _ _ _,?_⟩,?_⟩
  · intro x hx
    simpa using owners_range _ _ _ ps hc wlo x hx
  · intro p hp
    apply Bool.or_eq_true_iff.mpr
    by_cases empty : (spent s p).isEmpty=true
    · exact Or.inl empty
    right
    have live : spent s p ≠ [] := fun h => empty (by simp [h])
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ live
    obtain ⟨mem,div⟩ := List.mem_filter.mp hr
    obtain ⟨x,hx,dx,bx⟩ := owners_charge C (priceWeight s rich) _ _ hp ⟨r,mem,beq_iff_eq.mp div⟩
    apply List.any_eq_true.mpr
    refine ⟨x,hx,?_⟩
    have z : priceWeight s rich p ≤ effect s p := by
      unfold priceWeight
      split
      · exact le_rfl
      · exact effect_ge _ (lo p hp)
    simp [dx,bx.trans z]


def failure (s : Node) (scan : Nat) (rich : Bool) (_codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps := x::xs
  let P := owners scan (priceWeight s rich) s.openPrimes ps
  let v := upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold)
def run : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=ElevenCensusReplay.choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)
end OMA.ElevenRapid.Guided
namespace OMA.ElevenRapid.Guided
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

private theorem no_failure {a s S x xs scan rich codes} (r : Realizes true a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let P := owners scan (priceWeight s rich) s.openPrimes (x::xs)
  let v := upper s (x::xs) x scan P
  let W := ∏p∈S, ElevenForest.AW p
  have lowp (p : Nat) (hp : p∈x::xs) := (cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1
  have short := (cat.bounds _ (List.mem_map_of_mem (f:=tag s) (List.mem_cons_self (a:=x) (l:=xs)))).2
  have e := lowp x List.mem_cons_self
  have h := coverage_bound r cat within P (owners_cover s scan rich (x::xs) (by omega) lowp)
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
  exact (not_lt_of_ge natural) (of_decide_eq_true yes)

private theorem take_covers {a s S hi C p rich codes} (r : Realizes true a s S)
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

theorem run_sound {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes true a s S) : run fuel s t≠true := by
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
    let ps:=ElevenCensusReplay.choices true s (floor s) C
    have eqps : ps=choices true s (floor s) C := rfl
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)))=true at h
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
    have cat:=choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (eqps ▸ mem) (eqps ▸ cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenRapid.Guided

namespace OMA.ElevenGuidedChunks
open ElevenCensusReplay ElevenRapid.Guided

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

def check (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>check refs k (after s p) t)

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

theorem sound (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenRapid.Guided.run q.1 q.2 (witness i)=true) :
    ∀k s t,check refs k s t=true → ElevenRapid.Guided.run k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenRapid.Guided.run k s (witness i)=true := by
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
    | step => simp [check] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check] at h
      simp only [fill,ElevenRapid.Guided.run,List.length_map]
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
          apply all_zip (fill witness k) (fun t p=>check refs k (after s p) t)
            (fun t p=>ElevenRapid.Guided.run k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (p : Point) := ∃t,ElevenRapid.Guided.run p.1 p.2 t=true

theorem join (p : Point) (refs : List {q : Point // Closed q}) (tree : Tree)
    (yes : check (refs.map Subtype.val) p.1 p.2 tree=true) : Closed p := by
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

end OMA.ElevenGuidedChunks

namespace OMA.ElevenGuidedChunks
private def symbol (i : Nat) : Nat := (if i < 2048 then (if i < 1024 then (if i < 512 then (if i < 256 then 14942208 else (if i < 384 then 14942208 else (if i < 448 then 14942208 else ((0x1c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700010000e400000000e400000000e400000000e400000000e400000000e400000000e400000000e40000 >>> (40*(i%64))) % 1099511627776)))) else (if i < 768 then (if i < 640 then (if i < 576 then 122411220993 else ((0x27602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027500080072740008005273000800426f002000326f002000326f002000326f002000325600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c800225600c80021c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c804700011c80470001 >>> (40*(i%64))) % 1099511627776)) else (if i < 704 then 169117352064 else ((0x2d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d2028008127602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e008027602e0080 >>> (40*(i%64))) % 1099511627776))) else (if i < 896 then (if i < 832 then ((0x33c004808333c004808333c004808333c004808332200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d008232200d00822d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d202800812d20280081 >>> (40*(i%64))) % 1099511627776) else ((0x3780a484003780a484003780a484003780a484003780a484003780a484003780a484003780a48400377000830137600083003750008281374000828037300082013720008200371000818236f001018136f001018136c001818036c001818036c001818036b000810536a00081043690008103365002010236500201023650020102365002010235600781013560078101356007810135600781013560078101356007810135600781013560078101356007810135600781013560078101356007810135600781013560078101356007810134a006010034a006010034a006010034a006010034a006010034a006010034a006010034a006010034a006010034a006010034a006010034a00601003490008087348000808634700080853450010084345001008433c004808333c004808333c004808333c004808333c0048083 >>> (40*(i%64))) % 1099511627776)) else 238381466624))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then 238381466624 else (if i < 1216 then 238381466624 else ((0x4c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684013780a48400 >>> (40*(i%64))) % 1099511627776))) else (if i < 1408 then 326692668417 else (if i < 1472 then ((0x58e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e02104024c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c106684014c10668401 >>> (40*(i%64))) % 1099511627776) else ((0x5f60e804805f60e804805f60e804805f60e804805f60e804805f60e804805f60e804805f60e804805f60e804805f60e804805f5000840e5f4000840b5f3000840a5f200084095f100084085f000084075ef00084065ec00184055ec00184055ec00184055e700284045e700284045e700284045e700284045e700284045d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b84035d000b840358e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e021040258e0210402 >>> (40*(i%64))) % 1099511627776)))) else (if i < 1792 then 409647711360 else (if i < 1920 then 409647711360 else (if i < 1984 then 409647711360 else ((0x7c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384815f60e804805f60e804805f60e804805f60e804805f60e804805f60e80480 >>> (40*(i%64))) % 1099511627776)))))) else (if i < 3072 then (if i < 2560 then (if i < 2304 then 534204613761 else (if i < 2432 then 534204613761 else (if i < 2496 then 534204613761 else ((0x9ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84827c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c611384817c61138481 >>> (40*(i%64))) % 1099511627776)))) else (if i < 2816 then (if i < 2688 then 682101671042 else (if i < 2752 then 682101671042 else ((0xac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d84839ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d84829ed06d8482 >>> (40*(i%64))) % 1099511627776))) else (if i < 2944 then (if i < 2880 then ((0xb230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483ac802d8483 >>> (40*(i%64))) % 1099511627776) else ((0xb780048487b780048487b780048487b780048487b780048487b780048487b780048487b780048487b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b6a0070486b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b5400b0485b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484b230188484 >>> (40*(i%64))) % 1099511627776)) else (if i < 3008 then ((0xb910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b900008493b8f0008492b8e0008491b8d0008490b8c000848fb8b000848eb8a000848db89000848cb88000848bb87000848ab850010489b850010489b810020488b810020488b810020488b810020488b780048487 >>> (40*(i%64))) % 1099511627776) else 794845021440)))) else (if i < 3584 then (if i < 3328 then (if i < 3200 then (if i < 3136 then 794845021440 else ((0xc7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500b910748500 >>> (40*(i%64))) % 1099511627776)) else 857389794561) else (if i < 3456 then (if i < 3392 then 857389794561 else ((0xd4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501c7a06a0501 >>> (40*(i%64))) % 1099511627776)) else (if i < 3520 then ((0xda70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502d4e02c8502 >>> (40*(i%64))) % 1099511627776) else ((0xdff000850cdfe000850bdfd000850adfb0010509dfb0010509df90010508df90010508df50020507df50020507df50020507df50020507def0030506def0030506def0030506def0030506def0030506def0030506de40058505de40058505de40058505de40058505de40058505de40058505de40058505de40058505de40058505de40058505de40058505dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504dd10098504da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503da70150503 >>> (40*(i%64))) % 1099511627776)))) else (if i < 3840 then (if i < 3712 then (if i < 3648 then ((0xe0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e0803c8580e070008515e060008513e050008512e040008511e030008510e02000850fe01000850ee00000850d >>> (40*(i%64))) % 1099511627776) else 964224124288) else (if i < 3776 then ((0xe810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e0803c8580 >>> (40*(i%64))) % 1099511627776) else ((0xef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ef30078583ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582ed400f8582e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581e810298581 >>> (40*(i%64))) % 1099511627776))) else (if i < 3968 then (if i < 3904 then ((0xf1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1b000859ff1a000859cf190008591f180008590f17000858ff16000858ef15000858df14000858cf13000858bf12000858af110008589f100008588f0f0008587f0d0010586f0d0010586f090020585f090020585f090020585f090020585f020038584f020038584f020038584f020038584f020038584f020038584f020038584ef30078583ef30078583 >>> (40*(i%64))) % 1099511627776) else ((0xf7f0060602f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f5f0100601f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600f1c0218600 >>> (40*(i%64))) % 1099511627776)) else (if i < 4032 then ((0xfa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680fa00108680f9f0008613f9e0008612f9d000860ff9c000860df9b000860cf9a000860bf99000860af980008609f970008608f960008607f950008606f930010605f930010605f910010604f910010604f8b0030603f8b0030603f8b0030603f8b0030603f8b0030603f8b0030603f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602f7f0060602 >>> (40*(i%64))) % 1099511627776) else ((0xffa0037fffffa0037fffffa0037fffffa0037fffffa0037fffffa0037fffff9000870cff8000870aff70008709ff60008708ff50008706ff40008705ff30008704ff20008703ff00010702ff00010702feb0028701feb0028701feb0028701feb0028701feb0028701fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fdb0080700fda000868efd9000868cfd8000868afd70008688fd60008687fd50008686fd40008685fd30008684fd10010683fd10010683fcc0028682fcc0028682fcc0028682fcc0028682fcc0028682fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fc10058681fa00108680 >>> (40*(i%64))) % 1099511627776)))))))

private def readCensus : Nat → Nat → List Tree → List Tree
  | 0,_,st => st
  | n+1,b,st =>
    let i := b%4096
    let sym := symbol i
    let hd := sym%32768
    let f := (sym >>> 15)%8192
    let rest := (b >>> 12)*f + (i-(sym >>> 28))
    if hd=32767 then readCensus n (rest >>> 8) (.ref (rest%256)::st)
    else
      let k := hd%128
      let r := hd/1024==1
      let sc := 2^((hd/128)%8)
      readCensus n rest (.step sc r (if r then [] else [1]) (st.take k)::st.drop k)
private def unpackCensus (n b : Nat) : Tree := (readCensus n b []).headD (.ref 0)
private def x1151_0 : Point := (52,⟨[23, 127, 4603, 9343, 1048573, 4194271, 8126431],[1, 1],10384594053024836171496820006521441,114,8126432⟩)
private def t1151_0 := unpackCensus 563 0x1e09fea41fce84c03f1a583a6f3e2951936846dcdc2f746907071b4d52b66ca713ca348e735b11e13e44247fdf8af2b968d4bf58dd602dc74da6a3bf5e66ed910290a1ebd7e945c01482b62a4e738799351d6f9677be8189b5f1c216a3b48a5ae92dfb8f58713c7bc10d09c3aa217564fc35302eb18fd416b0f17e8bc1efd2912a138a74f712837bcaaf51dfd30ed7bd5851d2d6a79a9adc00f5e172502c189db246e9ce03c167558f0781a6569c65986b1d296a7b2529154229b5a74c322b587222880b68a4024001552d938270d71f2bf4937791f517dac27e0b12b7ea3134db77cc1f177e111e746bef2c749b1193f2436a13fa36a46651e0062494c69e67660dd4dbf72c3e7ca82e15e0d1613f4434308db2900af89ee2527f56330c5adc7e861799b1cc84abebb054e7b48995592a8ae73915e1058d2da104b0
private def x1151_1 : Point := (54,⟨[23, 127, 4603, 9343, 131071, 253951, 1048573],[1, 1],10141208795706639578013318716961,104,1048574⟩)
private def t1151_1 := unpackCensus 612 0x5fc9107326eb8a9061460f1bfa2dced529443cd24828e9859e678f8c05dc623366d3340dcaf65fd449ed27f3d983dac28ae3be484d9c1b3b281a52ddffd5a98a24b180f279ca1897ffe486ff2f069278e0efbf7b789288516ea5e965476222464f48283adf03b7a0b175ec91f8e57eed7e3c9cd8ed4f77ba35bd4f802b12d9fce6d7370ff5c0ede7da1e057dea9f32f81dfdba30d006fb316cd2f061cf5c2a4058445b9caabd09b68db378fb60bcbef2d2bec736498bcce5c9fa24fc2a51504997dd9e75d4b64cef0d3a70708106388b5ba1bba0f7c4d3223e3a430f81c157e3045d00002b878a01b2571f85fcae99bf091a3da6fdd7d4030fbeccc9db91cfe337f9ce0e94738bdebb9fc2532fd5ba1b470056f96e74b26cccff04cafdad2aecbb905a09140e95b722f36be7d94a18d48c2d97607812ed64769af1c31872c6743b0cd8cd7409310f09c916b90fb6ff526a7c534342cd55c69247c2cb6ef95571db6844bc1
private def x1151_2 : Point := (55,⟨[23, 127, 4603, 9343, 131071, 253951, 524287],[1, 1],5070609233572337781382763842059,103,524288⟩)
private def t1151_2 := unpackCensus 430 0x268c887aef946c97e6abaa40e055c83638df2424cea08dfd5dd005307bc9d9539487ec4cac3af02ffc7c9ca6aabf6b00428f3c21dd911d9d554bcdf764764164d4ee40d80bb61da3ec308f2647a6b03bd823eff33f8dc6df2ceb36972aa119f1f6decf6d625d6d1d8be9945699a5079c063a48707a68929fff77f2f5d9368e6a792652123c6579b1915e76ff32a42ef85161a448ded91cd8fd5f27d6fc175f88b98426c535c925c4266c27ea1f667bc9761f5f574e8b16b3bb02d7140b1b92e2631b6384537d26223fe819542c35de004b1f5594d1361491fa65ec4341771ee406721e3f9fd1b6a8ffc007c9d5a9199289542a8c85d951e28
private def x1151_3 : Point := (57,⟨[23, 31, 127, 4603, 9343, 131071],[1, 1],1180600112287517349717,71,131072⟩)
private def t1151_3 := unpackCensus 1000 0x115975c0c1b51b3d8ac895b1d28fabb5a2769550429720c6bf90ac449e97e25f2ff0d831aeba81df7ca61c0e4738edcde03a30629c60b9a24a776364dfb12c8f917ad01b0991fa48b0b544f69c6cc6426ea8052751742fcce21ad2d04fb808ee61614481d64c036d2cd0ddba5682f98da6bc1c1f7989d7ad3dc0f6e9c44e91e223432ad51c890c70a1184ee60acdc0b03978536e26960a941617749585c1921ca1f3a2787fab73084254f99ad0e6f10f00246487eeb0f0fbaa8bb0e49cda276d759faf3cb09c24f1dd066e26b5486ff64729aaf633f467dfceb8585cf0260db46a58007b6ee253a620ca483d699701bc3a3cb3b768db3eaa74b31f7fdda124bae37e01b10dea60ed99d9e2d76f3ab88de8a00e8867eace6a2fef1f632948006f648595fe4bd266c5167c8de6f63e8c5ae94e9b757ac575deefb812eb26f7f11afc9b630e3e00058f5ecb84c859984e7a0e1ff2151eae7167f1a956989bb914b8c3e08cc29b82fe214b6dca8255c081c7fc2620e77d396cc583772fe9c44d523072079a1b55c7ebc72e9b7097b735faf0201de25dada6ad615df79889a8dbe4f05ea76e7d8a8ef681dd0825c00d1b1bb51ddb89d41697be2bf324aa4bad05fbbd194278a39ca0fa91758afa83ef4ec0f023dc3d9eb68b55c11662d673f71aa26af78ce754d76285f121dc73aaa41104811f1fa270d72ca58ea141fe2739654ce6aaaf8ab8dc153134924e94a48056f761ee9999a371166089647c52a6b96ed68c32c723bf1d7e28db2074273ae4b6f6e15abd1efe16d1671637128
private def x1151_4 : Point := (58,⟨[23, 31, 127, 4603, 9343],[1, 1],9007332760774827,54,9344⟩)
private def t1151_4 := unpackCensus 430 0xe54d9b5db8ccd51ea463a7cab411cf5634dc3ef8d9970059830ddf02e6536d5e9a568d13ae4da014c9db2d3d0f08e0514c1beffc816bdd668b3a86b2054318b16f53342b0255e72a2df58f802a03f06c1d527de0a6614a3184530f4b5ac7725a1e4e314913667b19df5b958bd4c677f9eb85c4667171e369eda254eba9d82a0528edbd0b11fcc3c7add12efc666c9922fdc34c39b835f4d189dd4ca03fa69240bada31a1a709a01ca491ef97a0e605fd245ffbbb5ce64040c1d09001c34e7e68e7e1940db6d97886b006be077674153936b55394567300e132b759c032fe074c19825d972ccab7b07682a1dc81a50d8f1738b855f6
private def x1151_5 : Point := (55,⟨[31, 73, 127, 1151, 8191, 24571, 94207, 524287],[1],2535303743712300504651665535129,102,524288⟩)
private def t1151_5 := unpackCensus 433 0xafd72c6aeac4a3cadebae13eb77e159d222b5f7d126116830214389b2db954e60e56485b771d48e0165c58a8f4752fc7bf9cd636e579d9501793653e6cae8418c1220d07c702a918e583ab6c9120480a97b091ee5734dcaa7387228ce6b24ee5b061ebacc27fb203540e32657edef937f5bb67fdde4a99af037d2d9a1ba1c38465045a3e5d5d65bed86b35771f31ed757dea33c541d4cc808147b1b19e6cf2a38dbcf0cb1bbf5351de574885fc14bbd435617c3c9911a968eba4d7aa7ba4ef3b0fb6de9986d75d470dcc0362fe7ae0ee0d5542af3b39ee9d1fe1ccef93baccf2d7a1132d77124750e98c65838c0fcb73c
private def x1151_6 : Point := (54,⟨[23, 73, 127, 1151, 8191, 24571, 131071, 253951, 524287],[1],664614031667986237137400113012064671,120,524288⟩)
private def t1151_6 := unpackCensus 471 0x913f2317f0e2bf3836163928390d71187070890cf6bb2522560b851204db28429f4127bc935c021d7eb71bfde1b091269a3d8ffaa7469b04590da7f88c12a0eeb419bfd8455b8f9170261d976c5ed5ae42fcf58058a90741e47fa35ed10b9eff64b087d0bb4d3e560c5b0b7e3b2d979887c8aeb115d2c0acadfeb48e9fc8f23b119af038428d08d73ec5026413d6edc2aaf16132dee2a72b45f4cb0b06405e413464e6160e01d1162a9048682ed3191404ed120453af0e478168831d27408392dfbe7ba24ee29ac2480e5cdfdcf82e9ad55522bcc1710652b3949a4b4ef436ccace90a0a16e93b7fa7bd4fb6ba53184a3315c679a5bbed35687e21d96144ad276691
private def x1151_7 : Point := (49,⟨[23, 73, 127, 24571, 1048447, 1178623, 65011447, 536866807],[1],174224571990803814799332859300932590661297,138,536866808⟩)
private def t1151_7 := unpackCensus 585 0x1e6460a4b0872588d8e44fcfce76ba05acf23f2fd1d7eff65380133f38d52522365eb49d9b96d99de9994216e627c000b9433532fc37e0fa0b7e7a9d00a7583a8ed3454075404db734439fb6f6a705a1622e7559660cfc0ce75ec49d24f55aa2a3e7bc5f436f2e9f6315d96d0d9e90ac15697633324f57c398a9ebf58c046e618e922251f2082134d9f4256f4cbfebe9c066d776258009e0f02affab8711b216bd2c82bd215ed922487fd6e899740b4aa893b149b1254e0c7d2fe4cfa9bdde64b6fac35e9935c6429f86e9997f2c62bc7be398cda0bb0b415c5e35f22608597d4465590fd34cada63a87081601fd9630f9fe9cfa6d9c9ade7631b4057854e9cc57cc01b1be49a1335fe333f79d4f9f2838f17d19d8906b6934d9b68908b349e18879736905b2825462551fd41af9c5db08a7221f26aba13c1fe7c0cba84e837663ed6606
private def x1151_8 : Point := (52,⟨[23, 73, 127, 24571, 131071, 1048447, 1178623, 8126431],[1],5316912157940651104441091053577835393,123,8126432⟩)
private def t1151_8 := unpackCensus 632 0x4e62fbff7f8f11f79e64b12aacbf3a772c8fec6415c3126d37291653beb45f080f312d281d0a18cad9044318ee8a759ae1446442dfd2034724d3c8871c3711be9fed651042ee02188d3167abe3509dfeb8c14880d0ae3e593589e6c4468394aa7840f5eff996887442c4b1d48c84ba5d2531b7c4b8bc729fe9cce4cea66403cde00bbf9cdcb9f4545c9cc6068b81189bda382816ab24dab157d3ad6732403ff4977de9b90aa7bc5cfd0d908867085b075f504bfc3ed822994dc6959b4ccaba8bb79b3ccf28dc94f10849cb83c97aad229c49fea64342a07ab95dd9006980c6c8f0ff919e7a62b7b59d7978cf1abf5661f5315e3f543220dd98e6ca19108f8a794eadea645da7e0bbcb09afe0cb0bc11a2015ac28dd46dc7e84b8ea127b0a12f5b9c0c9d870f8c89396e0f2e140843d10be37c5ac6342103a29d1e43960cf2f2cf3e941cd75ead0262bb30a4b37e3d04c22b172f7c58ea4b2115ccefeb4fce7f047d
private def x1151_9 : Point := (52,⟨[23, 73, 127, 1151, 24571, 253951, 2096893, 4194271],[1],10384596718868250650858919758921859,114,4194272⟩)
private def t1151_9 := unpackCensus 417 0x7d51221b47b3dfb5ba746aa171f567a3f78db739642ac1ed6fdefb6b7daa81d38c814e3cdbc2cb984173d3f8afe15d96c3e4ee12276ee4dd79e8b1e0e4645968efd103b18cb54501b8ea9fcd23ff9fa866992f61edf6d99cc1293b9d363a18e08c8a67b62fe2301b757a4d914829b739c8dbf1fb436531b6f09a7a25ff00525fe2c45d18b9fcede259156e57f0aab6805358fb4869dd0dcd529ba6d6fd427360b11c2d0b5a7825975189d47a7ce6921135e9ecb726bd8a623a168f8a81f6237ccf4bb3dbb9d735274a127f497f963181ea37bac505b3d0f9762258df295672adb87aad3b95e89716094cc76
private def x1151_10 : Point := (54,⟨[23, 73, 127, 1151, 24571, 131071, 253951, 1048447],[1],162259439799108066510442446491361,108,1048448⟩)
private def t1151_10 := unpackCensus 404 0x50ccefb446a6b0a6b844c073ec106d9470c2934c151643c9ff7cd55a26b6cf4f662cd9986707a68955bde604309e6173e0701c74d5edb5e3aab1247fb33da175e5e4a44ae74469e8c01baf255619f7e495c41bb3d16a2bc76eaf0fc842e3b33ab5e792fb9a4614573510d0a269146fef05ec00b9710898d35d494e6add6cbd5f8cf82bf743dea603a349c575281d4fbd9368ca4361f66f68f6a2c1f4b1eb4c7c551b5a639d8852c1acafc97c91fff9f9b77a87bec9de67249c0b451f70d898a89c5bbf0a94ddc185fa7bb0f398d5ae44cf27cc26d830e883d82d1a95d2f215f4cfc90613246caff282c6
private def x1151_11 : Point := (55,⟨[23, 73, 127, 1151, 8191, 24571, 131071, 253951],[1],1267653082506310927292494593633,101,253952⟩)
private def t1151_11 := unpackCensus 423 0x27b8a81416ad13a48148d87544825ff0cd9456a813810361aaf1dc9eddd8616438fbf8391545ee23e40a55e1ccd16c31684647a8f1a93258e79df7f7888df6610ae01d6509882994a15b24907e4a254d7e273fd6ff933f0dcdce21429fa7e425565b86b91bf14ca70b89a5bf394e086a57ac1351b56a828c46dc70b1d9aa93da33b23130f49d1c9c3fd1eb9137c2eeb2b336827eba82c4c49b15619bcefa4ed5de64c29e30effcec2958d8c7418f4ba88ca80366be881d20132962a7ddcfa4aa12e44455bf7cb32bb157dc0daa0515f8bc72dea0b7c94a189401f5c0d2f6d3afff3009a1e6b742788149cc9cb22024ecef2f1e6f
private def x1151_12 : Point := (54,⟨[23, 31, 73, 127, 1151, 24571, 131071, 262111, 524287],[1],2596148879463664467328215958701471,112,524288⟩)
private def t1151_12 := unpackCensus 838 0x41abe67547663fe0c800bca1f1e469b655baeed1d0f04a3df9a8675f681e52d411b6d760a268460503edca3b0693536a07847a70198d8bb196480cd4498464e0cedfa8891c67a2a72c60c3377d44b0f40baabb69eb6f2226e794b10919359e781d5d7d6d706420d2ab3e69ea9a58a3ca361e11bb675bd7e026d89467cc8b8752a2acd7127e84726ad8bad7da08476b4aad6c2192e8dfa83b4390cb5e66b7cde7bc5aa133ecf30de4c7c93acf66aca399c303cd9d0b4f95d04e4f6145855bec9e2d610d6b1cc1455eea3db80d563bfc4eb6b77b77effcfb639761bb59c766574360b27f7740d12d55a3870ceb75f9035b934bc9ebe464ce6b95ef5edc0de3c8602ffa09cce37759a71a906b330f65deda85d2b8ecf77822aeeb96c6ae665171da7cbe94367e7569103224ef622d18910b7412b5a9ed957b4fb28bb473fdeb1088e934ce792d25cee9714db616b4ac25052b677d880bb0e321fb3f1f1fed484e95c25478bbc14c25edaec49aa575c2e143002af1d6c29d63088a82085dee1e4011826a91b45dce3d540eea80c2c5c70e0eac1728330cde084655e01948f79f48bf54aaf81845677ebf1b7752c47c33a610d39f2c32b859c71179ca08f8a41d8c5b82d1ecba5bdc2be045261d3b1ecf1011e732
private def x1151_13 : Point := (55,⟨[23, 31, 73, 127, 1151, 24571, 131071, 262111],[1],4951770460575342259732200033,93,262112⟩)
private def t1151_13 := unpackCensus 573 0x2342c8792eca2a4b80c09d2eb6d1e808aaa82b5211084902875995565babdc79c1d9d8480aad8491dd6bc1a658fe4b0c60b6401b3812402196db960520bdc5d65097c1c659a3ed9c10240a2e76d6df20354db7674780920f052f2afacd0f2de9fd96bbb99c4bcccb44b129033a9c036fba1d59c966692e17a09cce7e7b1cceee96b82534b22f4154ca002894c37cc2083bf7564ffeb273d0ddfe465d1dafbca78cf0ccb7d25f71844a6310c516eef431707c7d12135a1da1797b157f2600f1e927d71cfeecd44929304b9c3df70d735a356e51a52eea019be2b957fefafff796f1b31545e28a08c0a06c9c2b2ebd6625c9697f4754454b40b1ede1cea20806ab61d0b8cfc51f18290687ad78511a925b4e97e0fa018023c9b642295c0c2b7e641f3e6fdf07fbb18280a423d802ea5e9a30acf297b421d9d63ac9d0972d7c1d
private def x1151_14 : Point := (54,⟨[31, 127, 1151, 8191, 24571, 131071, 429823, 524287],[1],20769221953454265841739872283050287,115,524288⟩)
private def t1151_14 := unpackCensus 561 0xc91e2462dcf5a47e307ead2a726d0c421f8b0cd310dc517bcd7aee58383d2db043f825561f2aa05c541786c248a68de1fa051f728975ea8882bec311392ecb6fd7694ead608e23291f155f0c8f563261e891e6492aadc3a570f406ae777d1aeed68f8d4c01fadc316ebfad52d78065c193deff7ca9c43a9617418affcc8bbf66f3950318de2307ef18e9237a58a84d6aff1c049f6b0d72a36a8ce8dddf8008dd1370024ed6a5a0016e108da3b0284b7b828c141c3f677417817939dc0f6795106bb6b07f14519379d05a8bd315dff747e437e7de115854f821578377f34725f6ed134768f31c9aa7da19cab68193ff3e5494bc45baf1902faf655144239b8afdd5636afc3ef09865082f6349f1bb68bcb5b3350b04687511e074c4bf8e5485c363e9b69bc31fe3c2b81162df4f7c36b57ab1ed949961eae040fb4d8973b5e97b1276e3
private def x1151_15 : Point := (53,⟨[23, 31, 73, 8191, 131071, 524287, 584707, 786271],[1],10384604169141276773605448314104441,114,786272⟩)
private def t1151_15 := unpackCensus 581 0x5376744d62d7339a3e717cfd8cdf1071d470e95b8f0fad146d59805082ded0482323419a7cee75d940913a90ca4af33a0b1ef9af914828f6dc1a967e09888ba244571943d741863939d107d53f7c0868cad4764418921b244edcd69375017240bfec74d87cb6c6873858827ea84a62377743980a7be14c5f0e8fab00e3903082421f1d2feb1312363a3eff2391c1190f0e40bfbfe3becd66b20fc7769d0188bb4eac04b2d8a05dea20de9e7e5fe98d28f96871711e5cd85d331963ba79de1d782bca0ead505a5b1fdb38d6a82b3ef9b25c016b125232c5c0909ff6d3f589e9e394b372ac1b215b59070df16a7698cf1f70f04407d684c3b10feea64be08d970e1ca8e7541837989f70c9928240d4a819600f34b42555cb6f4c49613f677f7d4d21c4882e4691d2e7cd225a95689a10c5f50842e25b298ee66fb4108aee258be116143067af4de0646030343a96181dbec1f169
private def x1151_16 : Point := (53,⟨[73, 127, 1151, 24571, 131071, 524287, 730111, 1048447],[1],10633841673041440506300211565370888249,124,1048448⟩)
private def t1151_16 := unpackCensus 449 0xf1a64bd00cd787edeafc790d8947ab7152756ec780d36281d6bdb0cd4ead46507533185f376d922805b4c8a4e0348fc7d7374b7049d62d8bd2a21f5d2bb0975f0f31b10982e4bdb524796c286f7e7b0e343bd58397371c23cbb49c6cfddc23164a7bda839f55954a18ab79e120b3d0b6511eb4c6e23f9b58ef3999bddbaddedd6efd95d8797d0fe3d1bc209c8f7465a8d93d5b294975b89a8e002fc8b72f9ebafd0d8fde808309f584440c1f358449287b7f23d7e77ec813cf1e8a8ce692f559e754395018bf65290e9f6f913662259970eef7369bc387f7a214ad0252907c8ae0072e772852db7eb89ae23ff642e8e3eaad87eb73a0eb99f025da5cc7b2fdf4d3e938bfe3890428
private def x1151_17 : Point := (50,⟨[23, 31, 73, 127, 1151, 786271, 1048573, 2096893, 4194271],[1],42535299862161720393028103014349054667,126,4194272⟩)
private def t1151_17 := unpackCensus 401 0x1d5b0734a90f024e291eeb0710455d247f47a0c15472043fd94507945d438375f1fbdb519e9130a76c847def8adaac07574c447f488c21999a68a36834dc04dbd18f8de37a928f23d8dde1bbc34924e293f1a68c43d2710455e6a6d26064431092068f68084b95632fcd31a09e14c3048a6ac43b44c1d13ad193cb7635b9d173328f57ee22a4c5a7a7bb36a38529b074a9b5c650e0e1e5e0a37cc56057093672a7e8759bb098ab2d3f2a717f893a190a1de4eb5bc2a910724d4fbccd11c877816a62a8aec8a0e315abdc039b8f1d4dda83f0d4fcf6eeae1e53190568b3d58c02008cd92253d47a6f7486
private def x1151_18 : Point := (51,⟨[23, 31, 73, 127, 131071, 524287, 786271, 1178623, 2096893],[1],680565031670485092374462484520143175929,130,2096894⟩)
private def t1151_18 := unpackCensus 488 0x14003e21081806dbadd31d59732122cc024a59e31c794be7851e7344a62f4391e034f9f160735b66aa222f417ac5cd398418721959ccc209db94e2da33878d200b0f659facdb6021c0567bf795f8c8d2e48588bfbbfe188f0a5acb8c17995df51761546bf01c86304834df79ad6ec415cff0cb75a3b24a7e2561a16d02b0358588ef430ea292be05b54c08e8523d6cd0886809fdb43c49c7f6450fa71ef7cf335257e387bf4fba676d3813ec71f695178259c467f7a7b5b27b34dfb257c06996598c73949b4e2d0960c30499fea49951c193f17023be624901f01234ede8d5883aea37eabdc73d94ec516ef08879c63a81233d7ac4b86dcfb41d1bd43e2988056eab511ece79ea62422f5acd742baefe35e2f86be423f4a3
private def x1151_19 : Point := (54,⟨[23, 31, 73, 127, 1151, 8191, 131071, 524287, 786271],[1],2596155482374188123171646000836051,112,786272⟩)
private def t1151_19 := unpackCensus 563 0xc42e36ad07eb5c7ef233fb41d9f85b4318878a21275e4a15bed069e36d682d3900b45dd3a91aeb5ec88de88fcfe9bd178c6711c852d2ae01a8e27e258ba5ce36fd3be5a7f7d9a67db3646403504596a730447a5fcf7821222fc40524470e2e755439b3dbbb2e9c42f9a7bbcb1412df91138956ff08509b2682a868f5f50ebeea58b1985e8afcee002593d36379017c5c55a3a9a7bcdb3295e31058af9b7502b66149a6363caf094634ba18db8183f760332e5d58d4f41404a769cb4bc3f68c66f3f75fc6e3c2c42e91853fc7f5c6950e2fc35a23adfb9c56fe602737dc1738b9cdfbb40221678a34148945bd8c605789d542a00e5cd7cf8499bd16e10122b1339b410594dd0f46157b4b0a75245a9b032ebc33b61d6f604786e80c75a46f9c859557e16e843781f018e5e5a1706e6b1e30efa99deb0d19592a6553dd
private def x1151_20 : Point := (55,⟨[23, 31, 73, 127, 1151, 8191, 24571, 131071, 524287],[1],81129962007267438802207526268351,107,524288⟩)
private def t1151_20 := unpackCensus 1559 0xa4736a26eacd7b3d8a21f80bd3d8c14290083cbd08f3f8966c8eea5ea60fcc96d68a67b801fb34e2eb81cfcb4f05ef011b19751818f2361bf081674c4cb7772db5bfe626127e69fd7395fbe94c876a031627ce73c65412431311f6908691d2599b8437e0bb25c1242d840e3717a5d10a23d88c6cb079bf7f80876c4d1caedc3db217d8068ee2e023ac64853cd9f2abf4d1eacd6a099aff520fdb78b0f44dd126ae542a5b75b7d594ec184c851561a45618bfee8404e8cd708a590c98842878c160b8175712c89a20a2123cb833e800547a0257f9ac166cc04ce9fa4e5e3675908198a70e83f6367a7b043876bca89434a77599c3470fd6057f771ef2c23f1dd049adad3182c5b3e6ddc92cb93aae1dd76e67b65fc02de9815211b7d8af2b487fe95d3e0ca087e15da2dcb95e9abc428f2aab53653a22815e2898ee1ba0b26b0dad7541edca08f3eb77cc577d53bfa2ca0168feac882d3879cc20f2f1b4c7387d07d615060bf08911d05ecf265453f4fb086ac6f99c6c18cbf2d596504d8a6130d7315d34bf87010a82fc496e7ccb74e9f4c425f74ee5b9e4585e6c398d0f5cf6cb6450b2b7c64a7bed7a63c92693f16825f58a0bc6628e9d38cb62c69d3864535d209081dcae7286bbd43531f96ada19767617588fc93255557058ce2ebb329924bb8d41fb525d3c4969b883e94e00f62a37cc01d8404f262e7ac4712d19d919d1f515ffc4410516ab53e703f5190b2c26d66a14aa87a0a1aec76e1232507356db29f534165d78558e90f612c00b37bf6a1535154ac9e97858c054f437b014f204fc0a6be989ad893043348c5783576a454ea1e52164621bff471943a10d02fefd0b8636db1014a4915c6079278679330fecac07e7073402c3b71b8ef22a32e7f659d1b3d27405bfed92445a18172df97557b96195f9748dc67344c7077a85de006319c705dd241fc18e608ec37b9414fc0c6791d624272d551d90ca52e3acdc5e7afd844167bec91d7bfd50b1efc802fb26f65f2523b0b5bc289c71d2ebe3d944ce6b7cfb9f80234c22995d4e5042b974444c32e1e2b4e70a767ba44341cf84cd3b0aef6bae2497f28c83ebcbd6826692333a2237c371690b8036f9463b4e3101b5d29ae07056010ecd2b78e7dfb61e5e22227d806537eb5bb44083365e04127b0a7438e99d4cd34b2d63d3bda4b930937a63fa5d4ebfc9fd57b26e697a8ea492332784cce9360985e93d4f232162c41374ea20708c180c3985172b
private def x1151_21 : Point := (56,⟨[23, 31, 73, 127, 1151, 8191, 24571, 131071],[1],154743417264336973455774273,88,131072⟩)
private def t1151_21 := unpackCensus 738 0x7c2817c19b7d715db1ed7cbe6bffa6e4c2dd04da52c8054ab063fee0b95c18b80844a825d3796e76c7646e8eee8cf1f01caa55d9569113e9b92f4ba60971d957a564182b8ca6bf28539afb755e7ecabc49a2468ed181ec74e8d6ba450667a12679bb9a1763ff5b1487a6101293b80e6417fd0db010681d6578455317bc8e72c7237519db47478cf7576f545cd4a3e585ba3441b013649c686c041189cc40b2e1746f95a92b16c75522493d35e89c4deea7ec6a2b975e3d84f759cd6179b5f8869079ded2c27a4fececbe8af31075da2f1b237cba56f5cf5bee298135cab7b2d69a5cf44905d10636c9d2c8f4ce44e9c42cc329249fea6f23bbaa5d9284580ff1093bd4270cf81d0369d06198b491b14e349c072de5944c9ada39ec76724797a7e84965dd3375b3377c6f28ec388caba4da59987f12e1c13eae2a4de2dc259d8c2e42b4b09943967f133d504e4d1bccb221cf5e420bb372055133248323ad565b2dedec1c28097b864d8df1572c9f9cdde2a6dd5e825f4ed44f4be93b9cfc3c7f03b6b5284c172595ca1d0f10842d7a00fad7a5113b5eb2ab8f9f724241a1d3c23dbc9d18a2443
private def x1151_22 : Point := (55,⟨[23, 127, 1151, 8191, 24571, 149503, 253951],[1],19807098045045856936788292953,95,253952⟩)
private def t1151_22 := unpackCensus 558 0x68ea10d6c6b014449875f08e22f4c696f5a3c04e1bb94b1f71d9f641c3ef3548f0bf1a0cda61aec26241487414339133e092a8e3117900b1e448e1b2f0b202f332b9ced535ac8334c587bd07805f4c456c4d2fd2a73f3f07ec2ca93798d083a5c6dd357184b7b27499ac4a10f5bbb964253a35153f1500c52606ce290b92f36cf4df3f2ae6e58c89c203633cf0ce8c753b1ed46aece9bbe2d4567a085838fcc81a8195dbd3148c365772ec305bf407b011832ff94d5a4c76627261a50a2877c64ec77552e0d452ae807169cf983f7161f407e89403fbc36066f3c15fdcc911bf36a0bfbf60f4c62452a2bcdb5d8cd1e048dd5ecd4b387fe3d929e504d484f8d0fd1e42dd774182f9bac0b25d990a507e050c592e0f163d7f8d88326ac61c00e2ebfef64e78caa14196a5e61390d358041562161de9f278e6aea157b4
private def x1151_23 : Point := (56,⟨[23, 31, 127, 1151, 8191, 24571, 149503],[1],2417868169042144213019193,82,149504⟩)
private def t1151_23 := unpackCensus 648 0xfd3632a623393e1bb7cf10e2456bd339139736e2dc958300c81b9622a7588f923b858dde86f67c311f967ce093a82db4926176c0f4642b7de4ddc91a7d431e4c2f25c8bbeec562f6f0d14c40acabc8b39f8cea682a06cfdfc59beaca582325a69940a4b3d7b25a29673eaad7f9c64f2c638591de4501b74d294db992f1b835f7e074e8f56458caec1e7a0de77a2accf43c03519556130ee5f834611c028ae8c4ecda485aeecd8ac42f06b8fa8007da302d16425b17c1f2ee9463d811ff9f5a4da6b6ae986d345ff6b9068174502775d99ee857bc865c8bfdf0c844f24d68de4ed83311203a3f32429b502646841497420a3b360ee97720f6653e4731126277a0d1cab56ad10c9b03d2e38abe0ec01af965396e8f39948767bc96daa9119873850ba063b3544cda2f83685ac311925ca5be9d98bcab17537c03851f26fed20b7a4ae9563df229554b2f60fb23f23d58a59579db2d8508e9497c48d9b66180a516c22c2dd71d9d76888b5bc51f6af67a06c7
private def x1151_24 : Point := (53,⟨[23, 73, 127, 1151, 24571, 253951, 524221, 524287],[1],324519188898454400406748866392931,109,524288⟩)
private def t1151_24 := unpackCensus 647 0x1538d70985303a158cca0fb73c87a7a737568a40fce8e72c564a0664bbc1ffa17cbd4a21ecbe5c8aa8e284256e1b85325eb577879ce99edf0cdd39d0b13918dbcd118f68258b0e39fa2bc52abd7472123912b42a79d4f96636af8bbe537f07788f88f9388e76d5da76334723db9248bf4c3a02f356ae6c6a70d1d141cce8b2deae7ace1c8c25e43614d6a9f03e8e1cbd1581e6f1b01a1b816b7b408d52940c4cf99b4fece9c699b48db63be0157168db962731d4aedc02244e3937db44c7f703316f1b06e2185e5ab4ef04d593bcd773f648cc4c82a873b95e6034ddb1d92dc38f37ee523500e069231efbf772b45540412d11d7e893bf0d819c2753ac13d2148756826a37cab06111b0fc54eb512daf01537969f958bf8aed6ce529ce2d6d215f52cae21d9d90c2ef157016ccaefccfd414eaa9de35b0cb88cbbabf47e77d95d5ee70dfe5f828db1c098d6ca0629d8305403c360455ac97bd3a640eb8b3fd9e238e44bf281a6d262c9febf67572fecc0bf58564233d60fdeb9a
private def x1151_25 : Point := (55,⟨[23, 73, 127, 1151, 24571, 253951, 262111],[1],309486796305072956568294783,89,262112⟩)
private def t1151_25 := unpackCensus 426 0x71f186e8842d69f9c6ae4b5307ddb72a65c6632daea79a86de37694e228fd6afba14c7b92b000891147b9518e8420602e2879406b8a7a1c22b66cdabe74cdedd0a77c72e7982a752b70a0e3dc7b66d2bb58af5b3bd75e4f0babcbc338778972b37e986b06d4a06b298424ad0b62f760314858406049495ad3ca935782971ef01bc4deddcab4635cbdc1718d35a2e3d336d900a6d58184f0a2e26513f90a61fbfced618563e111680fec91ba3942ba9fdf3a6120a7900b7980b5ea10b950515a40e04fbd46c9b89a3e09c06b77c97eeade4781a25d6b5c5f784fc0ab05c8060dc514f6dcfbcfd4c8282c1774071ea45ec4f4ccd29c0cdc214a2
private def x1151_26 : Point := (57,⟨[23, 31, 73, 127, 1151, 8191, 24571],[1],1180607588744550460863,71,24572⟩)
private def t1151_26 := unpackCensus 1155 0x23cbd379a8b61fc8c6af3fb4a64d9880060be9aaac52c638e492b0368b40dd5cc7583c620ff232278678672ebf353e6fb1cb4f0b303fd013c2ca3b1de3d3db450b0a460c5b381d44bdc827206677fd84c52f52cb7c89c7e4b7008d71bc132d4675cb100dd3cf6fd1dd28ee08a8902708b89324b600e30e40e3ebfa879c3bc405514fe54f481c9df61ec402cd4b18cbc7ba23c9558193e08b69e81a47a01689eabeefd9341a4cba63050df1d206ed6b0f3f2411c68ac823892194b08953d4120529889f0ab8c729128a62abeb51957028d5aa4e4094ae446406d1cba04239edc11349819c98625264cd943c5f1dd15f12ef01cc89a88947947f1d6190e986cf97a57a7c258ad08619b2dea8482a74f343917af3a9b1ffe1d8b6044f72d527ac23c69a5fba6d4d8d8217d26d837b849f9fbb993b06f8e724d990193fef85a87200472037241075b3e54d5a4be1f24d7e85a81ebe3b55722321c33348d8dad94ac8aff804915ec9eb21011d2d2a8ac9c2411d66a802ca92b0a43e6dc607f203899545e3687d40d57fc648a45a6fc11bbbaeb673e73f9c4870d0f093f29bdab7f8174f48787f3cd10ec55e86141501495c8f069d0d0a61739220d6f51bf890e07665d6966595e05a429d9100300b320d7678e165e8d6cc7e41f3c5508f4743dad7a2f427a7ef6c97c26aa6694e6af0fd55189b85aaa49479f4f77a76d2913ec15e937c9ca3775a64681199d516bf4f03c29f22a8e9520c85b74271925f179e8b08b3bf76287c1cecc93b1f51aacfa91de66ac919f2097cadc72abcf25b732193b732ff5c690bdba6b987d55ad930b0645bc281765e35641ce40a857078aa8fbaff6ef8bfcd127b6ff3a076c8ab82ed3ce79ee20d2b22e40d4eff50ea5e2cd5bb15baabf19c548b7e24e297
private def x1151_27 : Point := (53,⟨[127, 1151, 6143, 8191, 26863, 131071, 507901, 524287],[1],5316920247003948472631405669377536921,123,524288⟩)
private def t1151_27 := unpackCensus 430 0xe5cb94c1853e2794420596c600b439b1f48bbfd8f0979c3c93dc0eccb88e105060e415ee67c42cf038c7c28164244208d2bfcccf9441ee665e38028d2e66731ea3ae65175976c106fed6e06006277c8dd7de02d4dac10526bed0eb48ae0ad3dc4016c5c0909d6f4a3d37e93d761946efb65a3fd3a82ee900c05d6186e4894e3e24743be3f38b9eaa2efd7ac5036639199e2f2fbf497ddd691c0cad3143aafd47839a941fe84d50c8fa254bd5aa83e6e18c08cd772affc5f293add0ee118a128ea5d293e10d22309d466f01984457b11afe9a0451bcae96f74687d36208bf8c6623176172e928b3218a867e1a641c0caa35a26c4a3f6d44f7b5cc5a
private def x1151_28 : Point := (51,⟨[127, 6143, 26863, 131071, 253951, 1048447, 1048573, 1178623],[1],696898822135186087861514325066822530159769,140,1178624⟩)
private def t1151_28 := unpackCensus 491 0x1e0b32d89cc4cf0a082bdd9f85fe31eebf015e860a354c14cb6d087767a31f34a855ee708deedf78fc02ac128177e5f5d3943350e13463b0c7d92e27593ea250aaed4b22fd2e799fe508bf43927f2efabf69100268ac5fa5916680a3abee532f7d73dc6d83e563c97f11f81db7a26b80d6c301f6c3348fd4f30b9326e73bbd7b5864bdd59323a17d69ba3812504aa030fb04c685b72af6235a611c9bc4f11334674f6d86cc9b10e35bcc94784e405fb58e8abe0d9e89e0541d4115ec9b0e88affe692fad7cc135c7d3411a588719dcc3735e28eb26d5b0ecef60d0f07e124eadf5060751b3e0c7a937e576e15544537e353c35b94afba600f34b402dbe464d57ccbd7331a1deeb0894be9d01b0603cdc087024268f1c8b88137bc7be60ee293da2ac
private def x1151_29 : Point := (53,⟨[127, 1151, 6143, 26863, 131071, 253951, 524287, 1048447],[1],340283241227723485942223104647647062707,129,1048448⟩)
private def t1151_29 := unpackCensus 481 0x24a48f570fee8702cbc925eeedc1600ed32fe2e9d3213cc62510f8ee710f0484486d268b6dda4d5c2acfced9e1ae78241f5477687f9e35cfd301ee105b8ea7925685efe24e9276e864a0db9636fae2bc61ce94e3343dbf7791f0e13e1da018c7e05bab724d9a1b2c12a3c6a9e1f9a334c01a793add82e273a3dbab607da666c4c6c93e2f68e5c1737cbe95025a6a9bd23e2ea9ec781bbb95da5848e24141cc8e4c3b241a0e50a053d142d01fd8b9c1c6f94ac7fadb8773eaaf9db27583c49e12c292c27ba827ac20d435093acab2ae9c8edf65d9d423a99998d2b125cb690212f6c03bcaaf161f168e7d9a7fff4fd47c893b92f351dce872dd4f8daf3797e100b0992f187c25a9b3fb5be9db353ab40a6403104a
private def x1151_30 : Point := (54,⟨[127, 1151, 6143, 8191, 26863, 131071, 253951, 524287],[1],2658465357711246322754273177536753971,122,524288⟩)
private def t1151_30 := unpackCensus 578 0x11d51ad03ed4b550c4d46a5bd384fae40e94757fe47d5267a361e7840cae238141329a98338c46336dcaf83030a428818a78d17d6d1bc5d868e72bda604eea1f2c3a25a686c53573977a2659bb31c3e693a959b40dfe8c6ae1478fcdbfe3553e1cdfd8f9374ddaf0c80b0bc384fc3a8403e8971af9a87089e1b4e20f397f18b9c9fa3ed056e13a31cf7effde7d9c2f92d5b546b7b5f8ccc1500aa5fb3ad01d0644c05682bb7e074f422e133b4259c76a111b204d71fa2489501558f11c613fb086552be5e54c2479857864861f88db792bce075c4c0511502691be7ba051a515bbe61ff5635a7123f8109e9444dc6d01ee3f366649425d671f080f872888facf94d84b200487e54fa6218bf701ba8ad032def5b1e10f241ea04a4375fcff799ae3550d562e9cf850b471d676ed7170f3e0415685d68cdd7ad59027da72f89fff211f56655516920b0c36b56c4dc59748c
private def x1151_31 : Point := (54,⟨[31, 127, 1151, 6143, 26863, 131071, 524221],[1],39614225670290420583321496263,96,524222⟩)
private def t1151_31 := unpackCensus 421 0x684406e652bcf2c404c82e736d9cc9b68d4c643bc753dad1d097837c1b6431446f97cc97d2076879a95279daea6707514cefca79f346331b9564e81839fb88406f1ce76353ffe6a81e0ee5bcb864f2337c87920b05c1e99277511dfd764674417d15096fcb80faafb7135f383b49af1da46d285d8cf6d93c0a5587a0ce94a34b5ce3da33491294559b5549d464264afde7fc35692869e8f57f2ed82c139f61ef973ea8dee0c29c57063a36e0f6b7c88c9d9b53eb10c2f437e20292d73685e9c8bdb1b50638f69c7b8e12788b000c709a5d686acc6137d54860cd387a5dd085df2e483f088d97032adde9b15a9b3995c45eaae71e
private def x1151_32 : Point := (56,⟨[31, 127, 1151, 6143, 8191, 26863, 131071],[1],618975818338732776821200173,90,131072⟩)
private def t1151_32 := unpackCensus 662 0x17dcf15ba3a5cb932566f0cf288e3d31d9ce6a8306a6e77887476d4b4a6da31c685ab0cdce8e23a53f78c45d96b8a29ad5af144d95603bc48e84a31998e49b2aa1347d25aae75833e62d80668f5baafa6a9c40c47e3e665c5b16d126a5071de5a125345012e9eb296e434f1ebee03429f24fdd3aa81e88d125e575fd3940f77c1c7016937faadef1e74ed0cdd1aa337fd18d71807e0f0fa8756db438269aeb99f60d215ae2c9eb3091295447f6a1e57dcc44ab4caf7dba4580764f11d7b49b49b981a68203354c618648521b1858ecb54dcc2fedb47c5e7a25f188c2f3a04046e8d7bd312b21376b20abc1dfe6cbd34f2a23efb22e7f334dc00000e0361d1d84a8c26543ee5856b94a7f6d168b85fcd0b931f9f7208dadd5554ff66156a3c9cfc4f1fdb2c887f6c8680b77ecc9f5877f72ad1aae1612c641a8685863ad29983b1b620cb0c71dbfcd93516c46a46378a22684eb4c1e395c730b4689712c873b13d0800e3986eb2b048cba895530f31c903b41dcee476848384
private def x1151_33 : Point := (56,⟨[31, 127, 1151, 6143, 8191, 28031, 94207],[],154743732625759668786407839,88,94208⟩)
private def t1151_33 := unpackCensus 420 0x43ec46f6c8f42900be887c0adceb2e23eae617382c326daea14516dd14639789f2df615eb2d746053b41e9d4530a79aa37f2c8359ed99db19cb8a63fc390d2912cbef6ccc15a47f1806caf7815e48f292c00fe01ac162d17a85609725c842385dfe90c22fb52824cb52b1958b63bd5796530c7e10f2e1fde5a49e66c6378ee51ac4595d0fecc19408a468c58d8457fa1b87417517ba70895e5f24fa47bedb63356cf787c5661ffeffade88e876132f0745189f5a5745738d8e6ac8c1a65cd9e1963dfdfda53d397a2bc37ebf879a2b6752baa26d56bef25a8769c7cf0c41fb996f8b8ab54999e93bba4e44
private def x1151_34 : Point := (53,⟨[23, 127, 1151, 6143, 28031, 131071, 253951, 262111, 524287],[],680565590709707028825378340073833494647,130,524288⟩)
private def t1151_34 := unpackCensus 452 0x248da2e9223c4f4e31a2dba8eaf4485ebbe4e19129f06c5b1922c530dc2c7e930c56ec7398d108884670e3faffe84877c9fe39fe0f9792f68072e33c916f295ff523856e0c8e2751944ba2bcf56d154ddb643fceb1d6509cf4095491d5aff561a62dfa3ef15c99b5e2507084c8a68c6f717263d2d993e2bc5c42e3a2690d35b571e3654dcd519fdf9014b2186e21bdc288259dc5ef52f21d6e3e4d2cad0b5654728d0f139528bf6ff22aee1688903a9bdb9744eff6f30da9cdc35ccd5b1e93a3886a8cc70ee23a186a9a8dd37f30eacd88cecdead1911aff6f21c5e1659d46dbefb2db30a00e6c808e8066a92536e901462b952f8697435fd35bd7bd7ebc23631
private def x1151_35 : Point := (55,⟨[23, 127, 1151, 6143, 8191, 28031, 131071, 253951],[],40565102414580582530810503993961,106,253952⟩)
private def t1151_35 := unpackCensus 631 0x1613d327075f2595fd2c302e4d4a2c119963f674ec552b48023985be35aa3d8ff0e87ee4678f2db13deb4f7ed310ce745515056dd0caad64f8b2650176f4b796cf56728ffa12b2dc5a9fb452faa8bd504f90c7e4d3eb5b47870baf177dd5bf4ec9e5903d04288145571f783c5e8356c02f765d690cb64e3d0664a470f94173f311cb411674827a00259b9b255ee8dbc1cd2fe373193b78116bc9fc301c174bc9612f5ca0d14c6cc4329609083e45862937acb631809b9a81fd3d1358a59458d3a507c8f577d1633e9018c99c4609ec9730bcb6592702662d7fedc4de97dc32bbdfee2ad02d12a2b4b2635f118b54b27d0bd7d591639b0402679bcf8adc96c3a021cb87129fef0bfd4f02d383b445760a2b7c3556b2691d713c182ad5136c0643f50e7c936dce66fb523b28555ec4fefe4b193fc80ed1684e3d892883e2282a41c6a6538818fcbbcd77e6fda09738b40a2f035c9342a0deecfdb9a7b40e1d1c04
private def x1151_36 : Point := (55,⟨[31, 73, 127, 1151, 6143, 8191, 131071, 141307],[],79229050679687870702973771827,97,141308⟩)
private def t1151_36 := unpackCensus 469 0xe8ca3691d01b8c6e2e19380ae4510478a7848c3c5eb4847deba824e97763f156cce64915c66c58fe87173d98a5e5a685296309d2f74824b257fef211927cd9cddccb8cae8c92a2c25259d1e5d60f09932f977f3823926e5005765de0b180f9735e2db9031e63f1b865c5a382130c48350d6e447ae38ab917d20d66dfc48ea659cf7899e76ec76a75c5162ce4a49ca67aabdcae75d7825d5f3d05d3d50771312f867f25539da6dffe8fd1f13f96f71fed0850863af7433a831d0e463b63ff6df867d13b876bee45daa2a846aac577020ddf453ef63071fd6ff84287c32b7d7a8e1adb0deb556f97f33e44f4b69bc1842a6424ea42714e281754fa805cebb6f7b3569b5757d00e5241e
private def x1151_37 : Point := (56,⟨[23, 73, 127, 1151, 8191, 36857, 63487],[],1208939529222554854063639,81,63488⟩)
private def t1151_37 := unpackCensus 460 0x165490202be56c08b61ebd9b84f3ee6142a4b4fed7bda5c89fdd50907253eac696934caecb1e35f9154fe5d515e42a0b02c6d7453e604f6602bb49049a24faff55f72b1d3e623d75a1a3992b246a777cff025029cbc8d23485188e03f6b0031956738a62e9733a7dedefb252329b3e895a0af29feba20b38a7a57e7670e2bbee71839611fe3df1377e812e7efbe2b800c4a4e4ae47cd05e664359af7394837bdcb5c2e11bb777ca27ad9782105b06570bcb56ab681a06876158a599ae94d98800ac01d0baf63b45aa080a465535412efe768318563f0b0f85df3bf37262d3ea1bc63b48956e009814b4d6d525f7580821af7cc90704a921e40be35153877e3d3aaa718720c22f025051d5bc16
private def x1151_38 : Point := (56,⟨[23, 31, 1151, 8191, 36857, 74167],[],4722430747135913722039,73,74168⟩)
private def t1151_38 := unpackCensus 431 0x3cea8aa609cdc2ab891294b200aa4a3e23f0acc4bd857f74cc418580e71292d75f864d6eb2d5fe5628e3e83dbe6754562102e8a071504e868dea43c42d6f498461e643d912f367caefa562319713ad7fc9f1b1895f0e969dddb9eab216ae37d3dd4b562edbb200264b48069e2ea281e35e8f2b5583a6e0fd6e14394f1fe57d46af0d47c73b6414cdea3fc012e7032e859356a11b44febe4226177c76bc191e313486c5b40393b7b4c5103ea394f408659ead5d5a7795fa3db7c4f8f84e36d8c9a32d97cec9e8c6ae43d3c52b9d36776b5fe35b84b4409744f1a360722bfc7c44f4b566f34010628b10ceccd5345beb6703e5e4b830c70
private def x1151_39 : Point := (54,⟨[73, 127, 1151, 8191, 36857, 94207, 131071, 253951],[],2596161174674469042226051162757633,112,253952⟩)
private def t1151_39 := unpackCensus 633 0x2c6df4bec3b1ed35c7ad42fc536d5c1369340c76984898b1f8baba96e9b8baca008c49afbea9580bdb939817e28ef7f897695c7186a4a4b042e2da60412e3158d8edf0fba5b7732ea5be127b0024505bf7a4a1d2fb85cde7ec4b943d74555aa0d9761c3b1b6a86cdcb1c911fe2a5d0ff05d751366b73fbf796e7aa062784ccbb8ae9ff3a847495a81436bb50037ed7daba3e4933801b0f372a6785f0e39cd6c9fba5cce5acd962eef0adb80e5bcb68f67fcf112e27a913552f1ebe6b7b67abbc3a08eb3c967a4a36deb04088c9426a7b8eaea1609d6ca6082529d6040bfb39d61a3f8b1ecfdfc6a55cf12d909f5da114f743d060de32394eee5941bcd28d6d14f5a99d2be4c9ea4ecae5e04fd4b1668ba58399ee7c079d9fe91466496afb61ce13f9b9346713882b6949af4c036e390772d606745cb6805ccd3d3aa25da3332fa76eb0e05147b6066c4a5c919e635a28abdda4d23292abdf8ccc5c34d37a522bf151f02fe5ec2f5b60e42a49906899c4fdc
private def x1151_40 : Point := (55,⟨[31, 73, 127, 1151, 8191, 36857, 94207, 131071],[],316915453827346772838097058273,99,131072⟩)
private def t1151_40 := unpackCensus 439 0x5298a6d026161bbd176d3e33833f730569a68a957b2472a2575e9815e29e28a4819d4beb5a5a26d80f11efa4a9030272caa1f904f15c5c5d798f96b9c26b09bd67679bb568a995ae71a345755084fbd82aa177344cd4ea1177c93aed099d1a6a76b5d6e4b591d34db71c205fb4a54e492084c02ef210aeb951a4aeb05e3c9896b2b7ac7c2e29b05eb4842cceb72b50dfd1e4b50649dddd336d9d91f07fb6fca36e82d26be71182434e7192722a0a416d4ab00dcefe45acb311a664e68dc1629e1f9517319530e35b3eaab9a35e3a4c036850cdd2be35c187717d3ff98092b481b65a668fa20a8411ff8bbc0b16ed98e311b279984d50a48d1ac9afe59a574001c312fe3f69cecebee6c
private def x1151_41 : Point := (53,⟨[23, 127, 1151, 36857, 131071, 149503, 253951, 262111],[],41538583400973276076842107541309247,116,262112⟩)
private def t1151_41 := unpackCensus 407 0x47d6f9c9b07f6014da424f31719ce2f8b05548ebf878ac2b524f0e0d74eafccc9313b4ab7e4fbc2c9462dc3344b8dd1d9efbe0a7a893b97338458187865baa84458733c83fda797ed4a6d1b3f95faedba573c9690f5a337bd6a098a747ad61be2e562ea21c00b21870f34bbe5731bc0b1a797377b2174acaa936176fa026193d2c03f6036d5ba915fb07e27949ac0b9bd512a498c4bd4dad745edba59509434b7b06fe3e8b5d47f5cd3a6b1cc52d10f9ba0de214a3d17f429d6b0591a99de50f65f8b4d2252bcdfea81dfedd4188a476946b3903a4f45d4907e62a76361e30e388d12ed9a7de31
private def x1151_42 : Point := (57,⟨[23, 31, 73, 127, 1151, 8191, 36857],[],590311802509162513207,70,36858⟩)
private def t1151_42 := unpackCensus 668 0x38e032493a4ecb980023bea13e33f6ff5da4d0f1dd511fd49a0e280628076804d37bf6ec2390510a6d322df811a094c0f4ea458780ad36dc2b4862a4ff6a2beeb33cbd73a342d66de30b0d17147c2f3efc7d6439d2afbe5b98b76d3a7268a2b2ff703a4c49b80aa6a715f729897a1f110a2b89dbfedf60736d97338a66c1b6673dfce9081b160eb7b86c7647b1eb772aab553311df1b41452e661c9182788bc99deb6bf9880807ba4c24f0a1579b9ee2c084316cb7ed1ff6eeafe186c3a74dfeece071c99c50863c65ef0da21feaf2f906f5f6dac897b74bffb522a2fe54d29add38d5507a95491e61a62fa6bf9bcfa2ea8172319d3f9e0fb246e1e43cc67ad879ffd377b85674e3a5cad74d94d457e555b4d5677021420870ed4abcef9eb476dffff0c80d71d98bcd4355e56cc30abd4915515099232b7a3eb3b2f64ce3923615c35a0b15f72bd4bf7fc0ff6a661273a5cd95e9bdb3a9c62d368b4ea5e61e9beaa66e8f8a1db9affb2446e48785501073d99a1c3e26545e7e9cfafdf48c63199b007d6b246c64c1c386fcbfa
private def x1151_43 : Point := (57,⟨[23, 31, 73, 1151, 6143, 8191, 48767],[],37780205693684373385553,76,48768⟩)
private def t1151_43 := unpackCensus 449 0x3a72329bc2cf8b9db3520d7c30f138e1580515d7bcf86ec975ec0fa5e9e3cbfda028826b797b7609acc268832092ed6d2950253bbb872c3952328d7d739f919116341af526b0286b2d75fa8a0b828462e3176bfef9d6a8f9cf8f5b66c658ee47d5ef3a8deb5c89f39885dda6b7e0c6101f188439abe7c1a686dc19f889fb380f51b8cef9eef71283b5897d35a557c6261711a70ebe41730d9a373cd5206588fac12919bed42afbb06fc63c5e9a99627ffa2d1271d16c51a8a2697207f6fa281c3cbc229c0adac8e4cc562b2bb7f01676093d4171e23baeff2a0ce7a4cf81ac2add4ead8febd3cdfafb68521305d700981b0db9c36168a159fce156
private def x1151_44 : Point := (58,⟨[23, 31, 73, 127, 1151, 6143, 8191],[1],295163909391468539379,69,8192⟩)
private def t1151_44 := unpackCensus 1410 0x5263cde5cb84a231e14489c4df589cb929467e3af2adaeef3c16b63fdff27b1865da4433daaa36914e2ff2b61a3ad91c81ba645cf63a65ffa6505bceb44db8f5e6bead497507c29303d93ffda7f0af654e7ee01bd81627ec163116b0d2ddee01ed91a25e5cb4aae1ad9603a044fe97beddaaa50c21cb6f7da175980a820c35ed3cd97a31706891c6a2a65e204a2e98a2eed51919697439d0b91ed31a28ada2ad1c4ad9716bc634fb0f55993ab149bf4ce540c8ffd9788899d3eec958a7a223d9c71754a3b0bf6e422f89fac0e5c6c3bbd90973303da5269b944602b7481d77fc5b4b74e55f1e0bceb168c8894518b9259fa14fcf72b7ae2f2923aeaca408433b3c71960c6dd5102e5aa780c6f146631aa45a858db8908b94ba90d46551739f7e5c75b0a0da0713c526624eb6ee12bf1220fe669f0ee33800fa6f14f6d12f186e4787f6937635d2168a1903e82e3e8d3d2f3a75d0871740308b00b04368fd631cafe04afaaa3ff4bbd632482bf9904d0e58bdf53cd7aa5f1097a9ae30f609d691a92d50d79dc5e76ac52372970243d4feb41490336069a48993aa4b810bfa2ca478967bced964fb82775e938644e739143fd039b33448274427bbcfc46ecb098144fd61624812ea04b1eb3b9e4ea71a3abcc8bd08283f1216e949c065e230ea67d179661ccf9fc9e1744e9d1561b2631eb34a693e639a05232508b5f73af9886ad175a140e8a6e0f04dc147efa75ff899ec967095e118d1a54aea30037a2bbb6623bda49f137c90f5bf6efd9cefecd4bdce43259c76726a04172a5839ba6404f40c2d2638274350d5290124e7dcce481b16ff7ff76c9ad377c6cf65553bfb698d5cbd71e600751ffb13a8c333bfcff0e9ebd95420d52c78e0d01d2a4dc9fa54ee5334818c10b49546072c44f45bbad8bf08fdb8025267b7944a101ad8ed235b14408418b255f7d4ebb313f9d8b73ebc5ef898aec3a1816c734a1daa802b875eeb8b38b26f98d4bbb466190e1c3bcaa08fed20fd0ea5fe93a91f72265e1c951df28d508679170eecc40b57264034ee7e79745a9cc244cb3c623d1bd95b46621aaf0ed8f58e85409f03ed20434a0380efab2fc935157ff28ef6106b1576c
private def x1151_45 : Point := (55,⟨[23, 127, 1151, 9343, 49141, 253951],[1],302232751383663488413833,79,253952⟩)
private def t1151_45 := unpackCensus 501 0x268416428b2158d9a1b89428fffd40ac659548d17d2e3a107abff04d02f54fac343a437f395392f3a121e1adcdb741359392dbdc5250dffe3afbf67efe874246adb63c5e9bf7e25041eaed28f7e95359fa677002e1eb00f882170ff5898126717c4780343852d24bf8d9be88b1c1a98474477aee4d166836694d4f0b862c736801e38a2e8d76fc7b81d4f210aefa08f10e25fcbf1d3dc7d0e75120375d248433184fdcf43aec83687bc5464286a7025bed99f01c9c8c2ea8973f64e8b19d7d8af9e89c569f142aecf8883c7941cd72e83f9ed096dd80c048ebf71f042c83393e9d9733cf2bec23891b42ab94031d8064786ab4951679f0c2d441aeb5461e4b997c7cf0cc72d55ce66e1b0fa4b0283e4615d7fb1787632b7e1a3ed062bad193dc78381
private def x1151_46 : Point := (54,⟨[127, 1151, 9343, 24571, 94207, 131071, 253951],[1],81130157223487552815810031677297,107,253952⟩)
private def t1151_46 := unpackCensus 451 0x18db70a6546571be34956500ad344e71f3c32383edc7ba5f250567422afbea6764a1042fc3b837441e8aec5698234c276a0f2360c7868ae03964698068ca04002404f7e63fef030a05e15a0ce0eaa6dc93556330410a563c8972290b9de0725be85c668b79395db59159f3c35a644649c4f4662f80ffaad3221af3ebaa02d38d6b4223c4e3106669eef479328e1ddbe02dd559c4fa5eba631e4ec8bfb33dc1db3236f926fd062b88be6ed686b984902338f766c1ef9f4b34b5038389378239b377d7f348b7fec4ffa7aae880675f677e066ea966cb14f5c269bee1c43ea1072379c41507291c20aaa5c16daf3490c944a576003a9787543f6fe0a41a8e52b17752cb012ccbc1aa3ef
private def x1151_47 : Point := (57,⟨[23, 31, 127, 1151, 9343, 24571],[1],18447271230937288263,65,24572⟩)
private def t1151_47 := unpackCensus 704 0x66caa6dd238ae72df3637867cda5d548e17e03ed7abd65d9fd5a29d5affe99f756804ee2e02376dd8a062116f770d5401603a3e24b7aff3167862df35814665958d049011e4042570745a4923c22825d438623b13bf3161adc23bf88a7926b54488c78dc141f7a766e3b10d02f692caee3a5167973489f4fe6f9e11454734d054ed223333c96d4abbd9b638d95f2a8edc8dafc9134e2f913a3968304f7a3bc80f3bd0849242b0794903298ffe6201860ce83153efbfb32a0513a4c179e9b3627383fd0ca6e9f10c282ee4ec3d6b97bc06ccef3442e06c5fb2602e121d1613f452180c04291dd51010c8c7fc2c6d1cb023482986adecb7b8364444459daf97a3e7020f5e0638b3b2d6f5f483daa6d31ec95d12c9b30dd9912e66fd16271ced6055c5a08d7e0e21c00e17a6d1b359a90a713901061920be61313a4b702e00fdd2f5b4345c98f9a3d05dabfbadb449d008969c21975d6bca2a28dcf75fa78d9d6e3a181cc58ef24525e2fa4f561c0869b58a5db30306d7262e63030419878018c88e1c0b61b6c5b22f082b6
private def x1151_48 : Point := (59,⟨[23, 31, 73, 127, 1151, 6143],[1],36035149480096269,56,6144⟩)
private def t1151_48 := unpackCensus 641 0xbb9126ef87266dfea8e226bb995be6139c445503f677b573817d000ed81c2b7ee7da83decd7c2d1df921cd2e202fffc334dc2db1b51286da2c2eabc9d38576cf5a423e882d779e0927ad22d875926b0d89f1bcd1af23cfad9b119e884a0f19a78393c7e6edf0a7b4b3fad38e66ddfabdba6cf1b4c1bb63e852f2f008744f34c554c7cfa6e73faf2d43b8e2dacbe7f4cb99bb41e034b5a60a4c37f00c4d977e057204a67fad4be73584dbff3c78c3e6ade12986fc973d9ea681bb4502a07dfed55d49c99d8852cc0661892cb6ab00a558fdd93c8e2a503b7907f2ac0422a2e5b0cdd7742b34f653525ca6eb92ce5220018c1ed23852f046581bca1788088d810373fb5132e24b7f8074684f225f3a7d20cd22bad0ebf1c89f64a656116b68ecb22c9ecf01644fcf94e79c8b7c44e7c629a3efecaf02f8f012473d2a8680d2c895fd7e5fd89584b127785d1cecacf5ae6a949e1245cf817e7e5698894ff5f8f17c13043a
private def x1151_49 : Point := (57,⟨[23, 73, 1151, 7873, 16381],[1, 1],576477437499919701,60,16382⟩)
private def t1151_49 := unpackCensus 591 0xf539d51ca8068f102de22077ea71395fab8b61877298c3dcefce8dadf527e14f373b418f26ba5bd302b9473323e8c22dfd337276d48ef0ce082a226e8b8edab47d9c3f61aaebcbbf8cc855b97069d5f1b4c3bb20a01ee930dfa2733087d1980bc05bf441d1fcc01f0374977f946c75829cdebdc7e4eb4fbccd600d53b374659f6e3617610522f448a328d6de9cdbde8babda450d50e838604fa1af21cfffbc5c290cd92597d5f10ad0819d7c0175e48337bb2a84c31dedeec6b76b61e28b2f6b3e23326807fb293c32c7734b38671f080e9afb20c9ad662b6054835fe346173da5c1a507248b77f801d9deac28f3f564b4aa872ac79908e63d294edda6969b9440e123068d062ea0395b673b0108f988e57ca77c4b105db7052d3884fb82fa1ee1ed302cb2f9d86f0781a30872b1e5272151ec01b11093b1e800c5ece9757e58bef1057f5bd8
private def x1151_50 : Point := (54,⟨[73, 127, 1151, 16381, 35323, 131071, 253951],[1],158456775695670226069805575893,98,253952⟩)
private def t1151_50 := unpackCensus 465 0x48787be27e51102e1c919ffa96ae7852b67a4dfbd1dc63db76921cf37ee12b69ded663563698179dd717d8791611499e13a75187723d3a32dae6505b292a17d2216ca3abf6e5369549c4471964484ce672c6d14ce80228b1e6a17aef2d99431f5f44bb640cb450ed024845fa8f5aec02f85fd6a689cf0e1fbecd86bd56ad439478c086441e3d6cc98c3dc151d1bd7f4eb145709faaf8abb6e1bf420872779f18f5110b37eaf218acbda1a1432b5a43ef1d76c78dd36d6370277a211621688d1195c3491be74a795686cde41dda7d57526e160dae8c09b98c5404590fd8bd56e6175312f3ee408d33e1a1db7bfb35abd4a57604706aa907f3ba02b1362a7cc3f65d133b6db3d4bddfda557100a9f38b634
private def x1151_51 : Point := (57,⟨[31, 73, 127, 1151, 8831, 16381],[1],36895064309798063631,66,16382⟩)
private def t1151_51 := unpackCensus 404 0x6ca36c90ccd439e9173d3550037b0d2777b225bd7607ccc66e465fd30e9b3741ff908ef30063c3003d858f60c81d530de5a0bb02f8bb0ef01ff2a5bfe4da1d894797819f973eaf56166daa90370b47f56e82011d5277d419e68e856864f066555a6136ee0cb5577aa84dfbc375717cf61c818f971f9e3dba6236874d720606c536a8b24551d24cb72c2720c3ceba13b6820fc012cb3e222db8c1eaebcf3d72de61c988cf6059c4e5424607ec9ac3356495b6c6fac4b5c88ff7e8c696b20b7d225fd691154b7b9df7e43ed0daed8fa5a77b532f013939722594d23a8b307177725019d917b93f0db291
private def x1151_52 : Point := (56,⟨[31, 1151, 8191, 18541, 35323],[1],147577128812395954563,68,35324⟩)
private def t1151_52 := unpackCensus 488 0x2b64976736abeee8056d57dd356d2980d102dea4a205836e053d2d164fc72a7dca1af7d440f264d4fb26619f788885da21d24e82e616f50fc933fbd508f754d33f86a4e018bfb7177fb6169855b7a314e295ce0e0a333752d1bf7b01a9c6b5c0bda84e083fb019e1e4a46040613569c02828fe4b8429d01fad8b2e479f8065bed7040e43d109f71414ad4de7646a1ed627a4afcaa8a4bf42d9b7dbd8d0b46ef447e0c4a9428ae68e204e366906c90e916eb25fc8ccbbb491d8138221461b57c7ac2853cf95a8405c1ce6a3b38cff14cbc78da226f768d900cb513fa66dda480218cd1d5489fcad4654be2086da4252718518e36e66adb0d639c5c57c695ae4af25b99b9e785af6127f68479b22e26e09628693d58d824dbe6
private def x1151_53 : Point := (55,⟨[31, 127, 1151, 9343, 16381, 35327, 131071],[1],2475912240074809117314250647,92,131072⟩)
private def t1151_53 := unpackCensus 402 0x1a68715fa050b821caf004d8b56bb7a0f97e01315ed59fd2d428c0c46d21bb62789c7970496c1936a6d53c31834576f6efe6c53c29c9ea5a271b298a7cd058e80a7aa0803e333debc322db345a8cb2e8fe9aca24f20718d7c3515de67eee446abca28b885dbfef0a007e0c1994b7fc9dc2b991040965d24e7e9fd7a9870f8496cd554e95e9f31c70cfb8771c8434a64012553ed9ce87b6003a9e5932389be5b4f3b4fb453b12665d141aff254a4b937af4b302aadd49f4993eb0654d9efd3b31b2d383c410ca6489f66a53e8bfbdec2fa63c5523bfe36cb4d313135b0957e8d68aafd67efa4
private def x1151_54 : Point := (58,⟨[23, 31, 127, 1151, 8191, 9343],[1, 1],18448772779204020369,65,9344⟩)
private def t1151_54 := unpackCensus 755 0xccc600e3c1faca53ecde684be818a7ef132261573b516eb175850fd7a4c0873c81214c961701b9e30729e59f7948f4d4798e636cac184bf5a3ded4992efc74ae7b03481fa75e07b71b5e73c8971943d8eb0a80a89f5f9a28f489903a9a9074a2c1d9810e30bbc5bd03b72852567e33a1ddde0db49c3a9a29ac1f9c1faaa5b3bdc5ea23df57af43bf62c8de3291338e8a389be133c871825bd0b9c61aedec28b579b15f69f316cfe2b374dbaeb843196636b8ff3dbe1446ef56b7b241973dc08f61c3b2c47c92625f811deeb808e12ab056af0499227024f16670d8777826a7ffd7fc523c2e4418604a9b823a3efbf7bc493e49d52d5870fed8d6c5c6771db96b2db794e6788cc6ba15d8942d712982364f30a58e854ad6d3b29d06e8f2e9b8bc5aa2d32734c29724842638c1bb0a64ddcbc5398f075fbb8d543a420614ef31c3ca886844616b91cf69459fff6322b217a556ef911e507a8fbf6ea5ed32dcef44c6ab1fdb1c31ed88d9ebc24b04fe0856b3918ae888c53cc34139ec661d38548b11940c5c9bbe45470aa70a067b421e33d29c8be4f480e4f609e66797835746f40b2b8ebadcc767a
private def x1151_55 : Point := (60,⟨[23, 31, 73, 127, 1151],[1, 1],17598152114649,45,1152⟩)
private def t1151_55 := unpackCensus 1034 0x128821178f9bdf184fa87f939cac6f7437ce8317ce7abb9f9b18790ac5906af4b2ece191d4dcb6884d152b50796c167d033818f6a05b1ddc6a3666153c8def009b2316741cf5008978e82fdc86a289341f414f9c88b3edcf522e886448ba9ba133f95d49b2c1374980ae03ed4bf38cd955a7361fbb413977e5bfb7ed0e706a70b87311692209831efaff41f7502dedb4d39adbe347b9e2126a6f7c70198ce5e7467d2839cda12c56ba9ee3c4aec3cdb4cba6667100845d2f83a2b2a6b847a50f87a92071ad59d1010e364b16f7e0a273b9d571af67efaaaec01fbe0c433210651fdc0cb3be00e8046a2d27f8335c338a86f614302885ca0b99cf4f246ab3adbfce29124bb69da0f8807b9188a70e4e9b9efa02cf215678be2ab5a344451ad62d7445ff64a800769c3ed4811195154c0cfc5ded567bca9f3e45b2367925f59adac1c213d5a5108a37cbb173cef31c37daf1db6076437351eb3906c1750f6b453c8435fd2f0feab1f5ea241c8c5601d6516ed5e53199f195874b65cbc59efb6f47c07f0bf0d4d649ac77d8edfe060b29b0e73d70454de9b9d485ca8bf8300b1c3af8800497a322c24c78c6deb0355965eecd83eea44753b8cb251e36857eff300e41aba057a0e44e2e29329ce6a257252dc2d1719ae72c25f569b6ba8a6b27999a697ad68eb5ac353425c0b3bae09a4c116e68581757ac16611d15a41b577ec17688c87a9f0593bbbc35690b3e3eacddf04b1bda6dac75f584994f89f13fe47850101f28d9302851f7c8a3535328d8297172f3eb86bbabf23ddd3b066ea95b2d6c14c3d43bec34814962d22a6039254c21dcf6991d41fc28
private def x1523_0 : Point := (56,⟨[73, 1523, 8191, 45613],[2, 1],288234003430995723,59,45614⟩)
private def t1523_0 := unpackCensus 408 0x10ccb7a6f8993e9c11db6359eab97d9a32e6e56161e4119d89355b24122fefcb4f9ee4d3fdecf17a56264f628024c366af91adfcf34e52f8543bc4d3897270ced9772a61534d8315441d38d1eefc9acaa96294ea5d750b2fa22914b349f25b20329cdfcef6987b3b65902ccc5a00a80d1407cf42354e59239c89bf42a7b911d51b257f6af9f716365b2f021a744cedac700c0a8cb60c4678056da9f3e8b2988951106610a37eb10880e7d02cdca99efea94622063c7f9c249126af1b1f37b70cdffe95c1cc5ec28e9457d3549611729b1770790c25dcae0e9262afc9e70ef9dab11aedd3ca9c64
private def x1523_1 : Point := (59,⟨[73, 1523, 2851],[2, 1],2199464051931,42,2852⟩)
private def t1523_1 := unpackCensus 468 0x6753f6d4baba0f3af1467a2fb9b67e7e35058ea295d12cfe80efdde4dcba5f3751a90cf10f45e1ba025ab15ee7fc4a38741f5a99125f64b8a1c6387d67336ce3b3a0e97d8f8f35f6c3935ac8d14a78dcc6b92b238906d4f0d0e888f55256835e4250f5bcd6094ac6aeeca41b3fa06ed2c931c3014848b51047781c1818c308a9a0c5efde1fbfa433c2b37b5b832ba71e832d718c51b4232bc945c252dcedcd991326aceec8345a21aca7c354587ba5332b6a8a35617ffae9a23b389a1c27ba434582f9df0589c94f73356ed1277cf6e50aaf44e95d107fee98557fd21c68ca0e97dba195e423f95e00c2318d420fea2f711dde2a0e8f214b88c2060df41fe252611fe1919749f036540b51e1c271a388af668ad3cbc944e13b41f
private def x1523_2 : Point := (57,⟨[23, 73, 6091, 7933],[2, 1],562954943813643,50,7934⟩)
private def t1523_2 := unpackCensus 476 0x53fade5eba396910d4884567d1756b6dc35c63507051c61b02f91d4e13364f5fdcbf93ca414bb9a404a220c09db1b39086acb719a51ceab3af5c93f7603639d5bc332d4e33bf1d89a75f5c034cab056477984d832eb09bbf73cc6d14186606e353fdb9daf868ec1be705d25c275d49fb14268a871fe77561f824e3fbc8d88305db0bba28e360496c1dbe5b3acf540ee8db49a8f38b102af16d9f6126e0f53012556e7ccfdd7d662f2f791f68bf2d9ee19d5490443bcfe6e9bdc4528916b3f0179331227b865a619d7921b63c09c64c2bd4d2091c7bcc94915182b085ce6d69aba1bbd7830fc2d2b7b6e4832c6a919cd9544029bedb9e62421bf449dbd50dda069dee9bad32bfa637ca4153ebacd5413
private def x1523_3 : Point := (54,⟨[3967, 6091, 8191, 131071, 429823, 524287],[2, 1],40564858611030454823430000490263,106,524288⟩)
private def t1523_3 := unpackCensus 842 0x42436b5f56c3e6f538eb6a14c6e823e5852d0579dc25f06e772f9f1c50b52afc38e4be3e3531ed3eba6dd4c1bb3c05b5ef342906276e263ee6d6ca831bc1d86aabb114b61f944972a45ecb15ee6fe469460f62d608f8d94d91f18bd19322653c81c6c49d55c774bd88f83d0c012616d8decee5abdcdbcb3afb93c7fa23a66ab7bd1853ef136486ed50c4e288efaefa2be2eb1296c80be6b0b2c3ffc965a8e82ec1858819752832a1bc820a9175fbb0352927f818c21a6c1c969bd774d7b29d73cbdcc3168c57a1b347c0de53e65caba02ddb35da76e599ba15446bd51cc9d482e700c0a25959e2e8837c3cc0dc3c2a3dba71ddaab06e204111341548bc1c9f00607f6127aab8505705343715c96cf059a325b90205b7d1ce617e244b132477e61c2d3a393f270f2d877b7393eb56a368fe4d7e1738649770a20ad4536f9c044b3e0610c11505a78b404f1d3ed27c5876f69395e7f40f2b61d4278bfd1c12d4ebce21d51a556f90dae01c322f2c2eb330f062aa00dbd6927778e5da7d337ab1bdbb9e402ab664339931165e5ab1e3f0a355f15becb7fb3e445f31142ae368ada166bbf4221049f4d95c99f0aa086abb447a31145e7b912eedbf7665da84d50d4239abaefae04e17d0a39b7390b0a03041968070f78dd5e624b81963b00ec8a790b8ec703
private def x1523_4 : Point := (53,⟨[23, 73, 3967, 6091, 131071, 1048447, 1048573],[2, 1],40564875610491161886388642170357,106,1048574⟩)
private def t1523_4 := unpackCensus 466 0x3a6c0a5fb8471904140aa0ba72ceefa96d43b2721eee40a65c630eabe20eae2984829266969ec575264511bf9093885f7aa32deb8ebff7beb04bb2cfe7ec64e05e2b5065231f70a33bebf20012e0b719024355628f6c19c287e2d190f2b8ea8cbed6b35f6b5a1bf033c1474b7fdac797865c2e277e9faeac8811f576bec1b3deaa3c2c4d43f671fdec95fa6a7a6b62e84cff899d2fc3c24c99cbeaaecf12d0a34576c1b927430ba8831ca8719b2124be13657c5c40d2241d9794c6dc553b09e8806931baa687129dac3875edad6a237f5191acaa669124f10346a178b653a824cbc3a6a8bde26a17703a91c5e668c2a58caec8ad620c02807629a9ab36cc70c7708265e419b68c638f
private def x1523_5 : Point := (55,⟨[23, 73, 3967, 6091, 8191, 131071, 524287],[2, 1],158456847604525894725361301799,98,524288⟩)
private def t1523_5 := unpackCensus 1107 0x20f84bdc268224892f8a098cc5b105b495582ea69bfcf7faf8d5d9ffd1df8eb04a3ab5946c524211ec8c8f0f49703def0c6a8e58bc3c891d53f3fcb54552e2ab6550ddbf1480da86e4d68f406c635f2369e08d0662bdc6ea1f922a15d852b1a9273fc15d71faf6b1a194c63c65ac4cefd19ba72cc0dc7308b8e6a49230f815a4694938d0df45c0a02e8e6b74d1b754bbce9bd7a8c87b813e04727c82cfaffa2bbb5c455af668598bfbdb39b6842cb4ad5fd5699f547fadccf05c5086c41fdebbd8ae022f91f655c60954ff95ae9215f8608407623c0e03272d3fe61e75a65ea575add4dbc6ec89bf6a66050fec6ca1010ac21bdf6603108bfd6a06c9136b06036f59a8c5f9a3effed573e28ba6c0ac9a6215f39760f4a13c9cfae217b08720e088dd559879bb4aac7c3f94bd4a63d477c4fec8a4d78365a299ee45b3a4d6559bfa0e43c1a0a189db8612d3c72238346c41343271e423e47fdf5f4c67b78a3ea921b4f74f40d4dc110d1e9ebcb70ce6f73f802f992b1b3c068089a9d8e272b376e0389f662fe27cb37d3d61d5ea0a993868ee5d4daf19a3f3deabfe8d24b099fc27e707081f44d26159702e35164686d45049cfa4849d851fec473f4c118e68aeff546fc961ada74066b516b64ca3b7e01769d4ad3e248b697bcfa86be81d3a502e5822bb79d7b6426dfa66dbb325fdc1d3b6fbb0ec8dadd3bfafd45c88d5f1158d2eb13a9dc788291ff843a47674dda74ae86acb916035f539d85b7a3ced6c64d63cab99048f500b73e8bc01f1cb29c2b4c43b033a88e04d9cee492eff4834e2d8f3fa76fd00e65d1c763a2c3dd4479800dac666ac2b50ba73282182d06f520966b18e21e2922805414222aace742ccda4784b59b633e83409d56319dbe41
private def x1523_6 : Point := (56,⟨[23, 73, 3967, 6091, 8191, 131071],[2, 1],302233028102024072169177,79,131072⟩)
private def t1523_6 := unpackCensus 975 0x38d2677f378ae2d989da057e9cecc3df4f0c19f87136717741951714635676086a97af6c0a0713e7f2609a030a80ee23d701c2aa700b954307ccd9a45ab337274e5611f61fcae364f95107ddb6ed5830a763b88c0302239dc9dfbcc8536afc3b25814da6e279920c4b2170ee4aab782ea27ef4c239a34d0e4c506a46fe86981e9cf61bcd7e246624393e746e56b01edb79b2b272afa0626b1b8adc3c50e08fd3e74db11b16620e25a76897d4a54fc9b748da517c4cf90ee8772a3d9f699393f0625ce46bbdc26d0be61dae23a8402723b79769a426e2aa07fe15bc1866297f5f2c4c4d8cbb1e4f917f3dda8c485de7272585e261b2c4e7aee93870ab2fa84c503ff9adbdc4d2f5b9185037087ac4f7048622b1cbc93e1541ab23e90f1be7dc3ebf22ee31338533003fd5b9cddd5893d56b04444e2724861edc7669a4c045b23eb7fe0205e65d0f452b438e0ef29d45a734e304fef695028c1fa55a2f3dcc792f931de8e6e15cb7e5c49cacc51ce8bda03ab33ec184bfb264fdc3c5ce1aaa07dc82db610f40fa702ce9d5b23147b72d2349bfcde89c557352fa2b26d218c1883cc5366e5ed11120e257d7c8c757e6b09cdd2ed17b0a49f17ec4f9188eb26e55524809e966e975a139bc028ac01b9ee2f20f345364d9a510e4e79af7e35d7e438fe3043507ddd1235f1979e8a4197e5afc9508f0a9a07b8102e28daa6a11ee2c0ae92b2b1aae8036211993d8914c0a01d1e0833a94fe2a72c51ddee023692ba60b048ca7bc0e7fb904c76
private def x1523_7 : Point := (56,⟨[23, 3967, 6091, 8191, 149503],[2, 1],4722395506057618762257,73,149504⟩)
private def t1523_7 := unpackCensus 444 0x30410585b285702a4a0647a2c9518e4d55448684cb443892f80272219a4eb8e6fb6255d77ffbab8e8f160277fb7cead3a88842673e5cb134eeb013362470a4486186c46823730ce8d338e8bc372256bb2d6bf11422ce72c80e249624f60914dadadd0c5f49772b4fdef0bd93f92da0a8c5b015255dc93638d32ace7645e2ab39b62504f3c9770a836ee2849ced09d55958f1ec4a7157ef440998d29b2ae6b1709dd27bebd764c3dc8e294d5760640fa012f1e34e8bc609b9f5818f8881a13363c77e1df2f74730637a45b8303488b467b8d19669ba803b6191767cd8b1057b5354039cb907a2a86b15ed41d84079c11212d15eac79771a
private def x1523_8 : Point := (55,⟨[23, 73, 3967, 194911, 262111],[2, 1],2361192424054116593067,72,262112⟩)
private def t1523_8 := unpackCensus 554 0xb325efc95c291d6f2bb97e8c3ae6c341e5b510df5ee7a1275537c0e8942e2da339b712a45b3ef4e70c8c979442956d30fc10c6dc09ea2acb837a4ba0d3b2a7b1b945298496a02de19ccb1848490cae296298d2838f4717deca6d15e3dc3b4b610fe5192a8eba9ea9d908f40a3d6fcf624d3ccd58cd8c1ea6b7821bd4e44f85727e9a53f33f151fa0b9dc7e3724056df29bacfa83ed774f024c9dc207dd1f30f3f3a2200977d9f2701cf07d13c2e6be913044d36143274f355b74d9a3e31b23337019f7172475ad4b4a8322529c83affe0ecb5599fd42fe26e98fd52a9eb13249e2ba85cb116d67a8d3916cfddfae65ec43921fc1a1075e9a0d3bfa74f70ec40121acaf7844a1a6b8a47af07c824771f21c057cb4c2e9eeed2fed921b6830f920522f162d4da42bc66d55deb2f47dcb0a5973dbb5146ad5dbbfca6d8bf2c9
private def x1523_9 : Point := (57,⟨[23, 73, 3967, 6091, 8191],[2, 1],2305872604176546087,62,8192⟩)
private def t1523_9 := unpackCensus 1245 0x4ae7e02195fb267959a96d60c01d4b9f52861dbc291d97d5a67f05cbcb4990e3bb2ec300319036812dc87125b2e08332a4e5ea93611a88a0d2cca2a54b94fe98e966dc6e804ff5be991a5652e30f04ac142a72eb31dac020bddd1cfaf2638ab0784b0dae0769b7a5721642008a396781241c726700d47448f221008f9a00233a68f9720d5f4abcbeff37094eafef66e31b17f1250a4a5a6dcba7c6a2aa3700e79b6b491c7788fa50fe31864de8e268f78d03dcd433ead5f2ab3c20e58bb6fd78e5bd37fda20473d46df7942de0febba60f8088ffb49031bac115b5380e5ffb8cc77bb3933e4ae789be4cc1ad61d25753ad2a2fd911f62cfd0d1df92e8575e3f554ff8ef52570df079d0af7df9a8d515bd7b2a2924c3a7297d3c95ab6cd5ebdc943e390a7675b3f3e1842fd0f1479b821d3774cd972725c12ac0a5d067264bebf5fae084b64aebb328d78b83d03dcabed18a337660e3e6a05d6f7acfcbaf4a2c58e3948829eb53416bffe5ce1d1a54545dfcbeea2565dbd5693df396319a4bc7b33f5ac2da9e3410562107be5d2ffc1d333073a118745ad4a2e8f9bb5fd347c3f4624d961fced8966fba122e5b5c0dc3fc2a64a51d3ab1f1b16d5513fa0ad211467b411a8b544cc65690c8bff3a2e395c2c96116ec8b74266cea2b8b7d87311e99798356407bb7ddd64959ea668f4786f54f17bb85aaf41a1e35bbe550bd9d97c070863a5af1fd2acf6e8d445be05bdbf23ae2a288f54136b7ef2b57d2dd1588e1d755a9299d634b6282ec88b89fa42ab2cf3d8235ee805e21486951f4e490dcf61b551f55a02d1e4da1f62d90761494f3ba8e5f52149da69c5014e6621b5ad9fd3d5305c423477c997fcc14aca1a2060e8d8aab3a924a30927e7c5c947c3256c7d17e966def9742e28194c3496481603248f8f5bd957af74fadb42f9c79ef85e74dfed5eed50399173f7a4efc69f1eb8672992975a3c5aa18b70a87d97d5f843e476d
private def x1523_10 : Point := (57,⟨[23, 3967, 6091, 9343],[2, 1],36029801738328687,56,9344⟩)
private def t1523_10 := unpackCensus 781 0x4b1abd91b58f8000d6604c67759bf99aae38366813087dee7eaeea19d9fa15f6e8c557490b13f2ab4fbdd4e0500f294f043f458e3302adbd0c647c4d9bac9a2a936bbd4e5b43433f13c07c33a610d08149fdc70b4f2151a4c8e8c1318fc3ccb27d1a9049fc8a1632495d67afefa9ebbe828232759e998126c9bd945ca39e35b58370879d5f173b13a0486098d6b593aac2893e3f20d3e61d5f66a63319002ebfc3b8db98d3531d57eadb63b76a1c9274ec697a36861036fda5fd1fa7f7269dbfb4dde5c8e0d08f681008db4f8a31ac8303977f5d189f0a249016684bf5072a118a34aa81e5731fe8836cdde9cbb010acee554db00e900f6eb3263ebee678ea297ac733dbffc0f21e3879c3980260e19a703eaf3baa0bec8c34eb424ab27ddde14a982c89abfdbe2256194dd8c69c230bd45fa646d6c86146cad76ace9830e891507aefc2cde8026408bb28cab972e3694ea7a5259e82104b0a605c3705cd7f95d0a40829838e27d93a0b9667869df371c4491e5a067fc607207c6eb3be68359d0b5d8d32b9548a4c1f5c34b72f2aaf858229d953ba435b1bb4585bf7b4c6035de760b671f3e6601793e6ad9bfe54109c581a68e2cfb669
private def x1523_11 : Point := (57,⟨[23, 73, 1523, 6143, 7933],[2],288233331736841199,59,7934⟩)
private def t1523_11 := unpackCensus 483 0x67ddee5e5f30ff0671ac1b3d3cadf0e2a680e3ad693b2e3fad7c6f87ab27622af58e678b5862d35acb58c5856c1a0f9850f004ff6b8029b959d47eb156ad6d8e7ed904a030c2afca228f341b99047b9858dff39ec95aaefde6704d2b721a20b356490f614e0a77c2273c4c515f0b2851bb27e9b348a4ac8519a9693e1047023abba313d099600b113d0cd60046e560727bdb5cd6f707da4fa105e1494684b55ca64fa29ce8e05703914ce73535dbd8eb6145bd077d9fd0e19ece41d8fc61f1e734aab348b5aa0fb24e270d109902c5464b859ac5bf1bfdc2a2c110dbfc0007fc95379a817e1e9a4fdaaa141be12e3d35d83ec17086c1a9e3ecf7f35210cc2dc3238f18c801b3724053425bf754c0
private def x1523_12 : Point := (54,⟨[23, 73, 1523, 3967, 6143, 131071, 262111, 524287],[2],2596150693778291148680231725228347,112,524288⟩)
private def t1523_12 := unpackCensus 429 0x5c5a404ebb06e55aaeba0f32c8cf834fec3efebd8ef17b7f38d11759df1be909b04dfab22fe42558e83a1974ad6795085142f36b6ba41060816d28a750803bbe389bbee87e0784c9d0749e6fe9938a8ed3ea3ef1ad546ef60ee432dc0b585e6ff1b8a4bc74a8303976f554eda095f7229ca741334e1e237787ef64d0f1dd670e9098944ee33a4edc00b9d7aa44e5b25039cd4dba05950b8be5d3a112d866dcd23d7a2d3c3c22bb2e63d45721d4ae5b9e9c90611c8b60030d06376ec02fcae05ddf96641ad0672ef7f838f12b793e45cefa5b7e836f3f75c7ac94fbb6a3321eabe1e20e30f65ee834b4c81cf706a9f6592c0b680b26f05b
private def x1523_13 : Point := (56,⟨[23, 73, 1523, 3967, 6143, 8191, 131071],[2],154743525406534651788737061,88,131072⟩)
private def t1523_13 := unpackCensus 954 0xb3ab2f8c7156ab01d4512a812384dcdc210b397dd3dc7fa9d9b417594996add87a05ef082b35c0d2f3250f13f18765c16ffdcaa06283723613ed81036f33ae91dff2911bb8b72db720686ebe35e618e72888bb4d75b5bc76e81de0ba7149f924119f4fae7f05bbcf850a8543814ecd55c6390ae7eef06b74b4ddfc0733f24d80c9b97b9eb8dd9ac9d1d88f366c7a731ba54e85662ed39140d1274bf77148f946f5c6e565b71b22c05ddfe5463805c4d825cacb33a8f16a4f2c9ace43a4a84c72e30cac625596adddfe52edc37315f0a5482638796788afa5590a9d995388128acbb3d0d6fef6356f2d57025e76cba67eb91bca4798bffd777ba914f2d5f0b56877ce3079e948cbc5c8735e329f75b037d0bc922905d3158de6a21dc8aa300d2c7fadc5daa1724115ac945eb5cf3ad5b2fc1f62732ea6e5b027ee232db168dd7ec64db4dd3d18eacfdaacb35623703e6f8c666ef2526415deb5591bfd187690409c22bc6f2432719893ed24bd1646dc07694d880dda35943bef0a54091adac205dc235dfe8acefe7655fafe40c4a68e7cb3ad50b6874956f1eda587cc8fe8037e04050e17c0047ce88484a2683ae0514a144a7d3540bd1e5c1c152710ee957799c98deca310182c0d8f6774919bdf78f5dcc8a99202e1bb58df3120496ea39fcd379171480347f7ae7780a89d52b2524ed71c638f1e598096ad20f6e51b0ab249741a3381599fe4898900508e89220bf2434eaf6d665
private def x1523_14 : Point := (57,⟨[23, 73, 1523, 3967, 6143, 8191],[2],1180608413810336777691,71,8192⟩)
private def t1523_14 := unpackCensus 704 0x194acb7fe000147dfa89b26a55deac86a6e9ad224e7e5416d33076981f012da54cc24ced63e64f76979079957a41f69844977ccd19cebd1d1098276789d1f70fb3b7b6b056dcec34b1fd6333866ee0e3babca9d247e4daea0bdcac009615d96d0e6f0e2fcf44138d87eca25350c9f9a40db5f280e3e64d38fca789802d13b156b9aa1a8e499902edf4480ff7517be227c79f1e048f5700fd47a234d04064e9690052ba4a777dcda9235e813b9c1df365611f9a45680ce347c3799be773010581f5da78ef31dc64fbc165d93d067563d5e01ade514b73209ae2fcaa3c0c8e42a91545dc69904056bb6ebcd1805c5734be8c6f7581cebf77dbfb296c8a1638f041f748a2b30d5e7c14e447ab230189f1fab4b4e29679729a328abc6e5f2c21d897e7bb88e6ee53e8faa2b7eb2e78438eb5466f67822cf0fa18f613d69cd33e393c3101bad114d0c8a2d9bd81b98a2972b0103c699f925942265afe7a4bf5121eabea405c7ff243b61c63d68c7ec43e8de304c4722885935d455e53a4c9f00505cd5246e294
private def x1523_15 : Point := (55,⟨[1523, 7933, 8191, 26863, 131071],[2, 1],2417866377139507581626643,82,131072⟩)
private def t1523_15 := unpackCensus 748 0x1572bf646eadcc14dafaa6922e0bad9422cd49018db098ba7658a2d54bf2118c2d05592826a0df95c49cc10e5a76fe1b4909a1bd4fd1186cdd035f1f1f8dc35716abb25f8cee4162500bbcb68e3020782030d36270776850a8948ba94555b9c41801a4a95905e4eb778add916f96c3c7d01c1793ad01f7efa26adb517501a62de39dd4898ec722c9afdc21d168992670f3aeaf8c5d08720c7a8853c3e57b519ed048142c7520b27fa39baa22a9af553eb7c78af19663e8579821ff405b78683d40c545287ef62d1fbe4beb3dd1d38e18c255c5e1e7276e6b628a67c5e0f2a7d678a4b1e2ca48c30d12891c66deaee10c7a7bb0838165b6ee08051ca8fbe4fb15bcf840dafd4adbeb335b8d3f1afa01150975f46084dd73d3cedd1f2d20330c150863f8cb251a305bd0e7fe55979fa5b6b214107cf2b663f929aa521e84d57de70fc4a998e1b4f202d6ead215c7f2eb5830fd1f7990131768b368ae0461e1eddb4fd3fafc17f2d790d1de78dad305a2e4e4d5356e2025e79467886ea84fbd7d4f691e1bb0a00177acbb01998927994c94effb79637421cdd0aaa8b0d3b12d312e213275e618b24771
private def x1523_16 : Point := (56,⟨[23, 1523, 7933, 8191, 28031],[2],147576206937864471561,68,28032⟩)
private def t1523_16 := unpackCensus 545 0xd55ada754f4942aa54cad017b670ba0c208e4c0756e86921b578d846678c866dbdb8c0cceb38dcc655f910244917ef7dbb9c7f4285d58dbc65b8514c472f4c128762ca6cfff452af79070476566fec5be020df75c6274e1ce3035459a3a4aafc4155927988ee00388f5fa9fb3731af3ec56ebe2d9409e10048a92650c6410199cd84d9840d23757421d6525485b7725e0a89876ccbff0432e6c3e1947c7caf3e6ade59c053e49698a42b25aa2348cb3d63f9719dfa09a68737112d4c764477b601aecc2b8563a35d4d0c6ca7583e8ce5e13a1a27e879ec2912eee06abff69abbffeeacc0f24938e0def8155f972167b3208e7042ad0b6ffd4c1b73b5393cdfe79591cfb30b62e657eedc758e822491d538b7b51f1141dace03fa5971b0463617e1f0ee35eaf6fdfd28d
private def x1523_17 : Point := (55,⟨[73, 1523, 7933, 8191, 35327, 131071],[2],77372414124510033088102377,87,131072⟩)
private def t1523_17 := unpackCensus 404 0xe43df227ee297412dd2fec88e2e282ea25c2f581177bd89466e2f0690051d6256cb78e1065c31cb5490a18e68092a13f9e1e8abf1725f90676cf3a7c297dae698705a93fe01f4a5f81732f25bcd9c317d83a4262644a75cc4aa7f180c02c62cb6936597df638c72c15258cdba62fe77ce3ff4ddaf909075d500fe20337bb69dc4d791f6724386392c787cf40f2d2683df6841ca75f87a61af8db5f7611b7c791ba02a8dfa75c37f593823970bdd9ae5a43e67b682131c8d1efbbd5b1dcaf52817886e58f206f38b70e203b776e36fae8359186513f43d23985e11f9dea7a58a7eeb009119ed79d
private def x1523_18 : Point := (55,⟨[73, 7933, 8191, 36551, 94207],[2],37779422107042152418779,76,94208⟩)
private def t1523_18 := unpackCensus 513 0x122227fafb64b2888f027a3fca66ef3daf9a32c53113ac4e4112e55ccba66c9ba612d04b8725ffc3d364d35a97c1170b5bf7ececdee58a598fd7d17354249f7065fd2548fcd98dfd91ebede1cb64567bae005130aaca1cfc32386999ab7a250615d3c63791d0d41ad874d5ae232dcb88ee96df927e9d9deb4af5f3a6caa3532a08232f47535674b4b8e4b26b6f0a972507bdf331c1ef7bf912483354876a50347a65f5f80a1ceb2e743d2fbbea0080e2cbf19ae8c6c4a5a5457a11b4accc91c5dad0986b6a0626b4bb38bc754e2fe211e7a38c3a37732da89169a5569750c3d5a04b8278488ed5cfe1b736b90f4307c35b5d746414482cab523ed0d36e6df2a02e56cfc0f06e8de35ce949864a498a3300108fd09fc9380a9965a9ba6
private def x1523_19 : Point := (55,⟨[23, 73, 7933, 8191, 36551, 131071],[2],1208945116656074443222701,81,131072⟩)
private def t1523_19 := unpackCensus 547 0xd50846b8c1adb322f97de4c5f7c2babffe9e19f04c804d22c85e9cdb55138b546bf1083a775fe8a41f78d8b3a409bb4e660dab95c8942e3f8641b3e19c87235012c1b585ac9b9dda937d27e0ac8a8301800bdd50eb85498e45ded52a07a7dfe069ce28bc6bcc3cf061cf646a72a29bb3fda3eb720862c93c66cbf9081b4f920d67b35147fb82112f5785041c1a212e9d6ed975592b3019be6a3f7ed028cdef0afc84bcf47a27dab5f85204d0e0f3970ee6540614d34603edc09d89bf94cfb775f8998f6dfc0dd5687111c7db97d7add69e6836110e9cc8a221f52a78f8af37ed190dfb006db49de8facf4a5b5b2371210d9b49b98ba6b3a53d8ba1f81024b9b203af91661536ae77f770bc3bdc504de00892b03e4b734d5127474035995479e2f717d4de441261ab1084dbe2
private def x1523_20 : Point := (56,⟨[23, 73, 7933, 8191, 36551],[2],9223589632001544531,64,36552⟩)
private def t1523_20 := unpackCensus 526 0x37525f560155015afd9b86eab6748a1f9e2695a3a857ba5f9ec1a3509c174408df347a97edc0ad326404b23c8e17209c76ff6a14f50331d45f1d7bc0bd434336452b82605a6b0e2bdcb50acea1c602ae57869afe33c9f9b8389abb786e6a6076624d04f0d304e0711dce600e572fcd28a1e2e5de3ab761fd13543558ef4b67958ef148ae4d7d950495f4d85ef0c2ad2f269259188653ab4d9ad10bb3c8a9d227a013a387f64c2eb83f6d86417384178425dc73c45416a9d8bb33ee76fce51001a6b261032a2537ad1889f65fda5e34bc3558be894aee27c477a02ea145c5118214c2c0b0f4693b3d6b04d7eee84526383ef1c99b4d8a74f1b963aeb45531d9e5ac9c2cf7e5026613878e8e221dff3ea25e6e6c1ed515c18c58f9830409319edef9601637a1
private def x1523_21 : Point := (56,⟨[23, 73, 1523, 8191, 63463],[2, 1],9223696640739470679,64,63464⟩)
private def t1523_21 := unpackCensus 724 0x20e45d6108e64148bdeeaf01d73205038460f0965315cdab142789423e656af2fa7dd910b5300923f783ab0435b1cbed5448cdef6ddfaeb601da3986ce50b099ac5760ffd4501c558e527e865c3889ac2e325b649f5ee32678422d01a2dd0b70bae54e437d6726fdd7dd079ab44c8387f5a80807d5853a6a56478187895963851965df12a52c5b076fa120d6367914ca69429cf0397933492cf19e6a84f707c9e469adc08d44d7ab366848606ce96b288ffad5dff98d72ff8b0558a048c452e88e6a6f506bd8696da09f7fa2bee584df526e2a428ab6e145569579f1c513a71f60eab6ef48a10de907c5891ba816c6ff66395b07d5cc896d27bfb176005b5edf6abad7c6a708868ef6cf8071c74e081fc6c4d4c102f8ce4833b4e3424a86dc423f04de451f010c2bc1d06a8b59aca053cefc7b0e5aa4887ba76b06e44dc18a7cc90ed4e37d7a397b67dddd83da32a39ce4c32c06547657dd34250f0a269e29605a5c580de887a454b8d543ef9ad1822b631b329fef0e69ddcec3068de070f6c059130c50c2b99585328adc168853edc88ac7601fa356ee712f5cd530126b56e1aabc7c01c36e88c2ca
private def x1523_22 : Point := (57,⟨[23, 73, 1523, 7933, 8191],[2, 1],1152980247561354189,61,8192⟩)
private def t1523_22 := unpackCensus 515 0x3a1c3c11ea813fc5cedbcdc482ec70fd151c148be16034a100cb756998135a6d3b9ed8d7c02b632feaa46c2142dbd3a3bb2bf602dda69ca1d1057daabf0498101572d6e59f8726cc7752e47d9d067bddddcddf1603e54c6d48d15a436a8ae55da551312a7ea8d3d471bf999176fc51da054c918b1e3696a6843cfa7740b9f678382d99b456729cbe003317509777d974d59b9ebbab83dec690d0b2657da0d9e76069fac399891d021cf06b168e484da90f7f275835b537a10484f00bf1d4fd91102de46e7dc4911a4e2be278101a9090c872bfce2030f18d8a4cc23ec2c068b82c46465d60268769aa46e337a6ade7e6ec406522adf3e5d1f0df182ad0c208ea6532035f42efcd45e15a03e45124b6375bed75d94f4df927638aa67da547f31faa38c9688dcf5b80a98ce4f4d0d56cc19ca8a79e
private def x1523_23 : Point := (57,⟨[23, 1523, 3967, 8191, 9343],[2, 1],73792139467552843401,67,9344⟩)
private def t1523_23 := unpackCensus 610 0x1888614102bc114291e99d1bc4fb2cc01e58669ffdb3c6aa415bded71df448dae9f56973cff68eb73d1d7739d49efa66fe6c0ba3a382b60a9656373514f8c18a47a42a4c65fdddfb7543d25409bd8a55844502009a613297293c1dead3d27675c45c7f3e35e0d91bd9afe6d4f3a4c63b9bac2762b2e9377939a38325ebbf0500afa9b01f01dbd8d362cfb0bced911266175397791f52a54fc3d7e1f76081b1395e7e94718f05a2a350b87c8bfbb574ba9fca5c726bc31cbb09c4aed3095cdfda851598d5a2cc44f261c2dadf96629a2f7b94d4ca465aefc72c7044c22ea9cb032746198ed7eea848405a732ce4ce1c2eea71ea4e5b870e2039d5652c7190fbf1b860fe32cf915c1e837344315e3a24700700a06285bde736458552274114d72fa04ed51a9a2a8eabacb1efd3e583fbc2e7295165d148e4242908648934a747831d401f4ef31ce6686bdbda2aa7f5f756a62ee1e7effcd38b59b56479f8b462eb26510a65ba4eb929bc2
private def x1523_24 : Point := (58,⟨[23, 73, 1523, 3967, 8191],[2, 1],576562793656358511,60,8192⟩)
private def t1523_24 := unpackCensus 558 0x16f6b9bc56f87202849b4ee12932f70fa4359dcac80bd4e7b8a40c3604eeef93215e0391bf6e824490d9f88657f9c8542c86ceacb68f4308129222c010b337dbafba2d8a1a4f322ac5746bd17f03be0c76e6312f0e1eb7b99bac7d34fea1bcbfd7a122c5cbcf1c680438495147fde304438aa687e796a7f0fe55b96c26f3b60f2e74871e4bf551099647eb4ce21a69cb8052843179810ae43fea4504c29872522850b96a6112095ed5f7f0f274b374de2266efc2bdb0a853729f69ab939b195270b046d7fec1c6b18232f0b5c516f08c7211c6d648bf14064e823ec04213da41dc8bcb8269e19a01282212bd1b4f8aa372f5706ddd77547757a681aee1d63bc2b7b5c46e3e0bdf9cb3b1d8f96a5987dab24df9891e8d5e4afd117686726cf6e14333fb661aa9eeea2aab5f02fe81c856f34759ab3e3ba284f22308fecdce01e98c2876053
private def x1523_25 : Point := (59,⟨[23, 73, 1523, 3967],[2, 1],70389792901521,47,3968⟩)
private def t1523_25 := unpackCensus 657 0x30f37ec2d951634d30751362254955db961e5495766844b498f731217fef1a2a1a1e583dbfe6de71b66458d4eb636e2023d5fcf796aa0d385c5ad923fbf952416d36e98fb8d8876789ef5cf95ec10808ac4bba96cbfcf8916edc68301a9d7c3b31e35dac2b0329cb308e0a3b30fbf7a2a5c88db80be51c6bef4eadb0f6184122feefac170fc1bb6e100be823d5754883e3f40654c382a695abfb268dba197da1ce306be3a500e70a26df3dd6bdd12aef783fadc8a1eedffd21f6246b9ea0ad5d3360351841934ce109141704e27fbcfbe14ed2cd049328d93150dc824e52122c083f603a9a997587b2547aab6b149730d54525890d30c646c689f6c9d01747cedfd90bb652577436a616a3459af34f1626a159f54b57f7c53feaf515cb594c0d1d1a1a05b0bb2840cc256c5e12f7e0492fa6d0888761945539648e4baad42a00ccb429455faa709f9d5e437ba1c4df89b0bdbcefffd0a3e1a3a3b68ecdfe11a625df5d0629ac08da58abafd16b7d6f8bd062c416f5336ca37c568c11a11d19bf51
private def x1523_26 : Point := (57,⟨[23, 73, 4463, 6091, 8191],[1],288242148627284127,59,8192⟩)
private def t1523_26 := unpackCensus 471 0x90094169308d4d9b01212e6da96ab148548285b52906cec1f6acddae4eb485aed8ad51e43e5c49554d1a42a37a06084c6798895c8644613af6498a9415e01ef61956eb1c74fc71e03a839394bff306775a46d888905496969a39bc9b5bafc6d76e4878ea4bd7eee7956ccc64a18c625e202dff61823a5ddc28ecf00b401d4446be30c8c957279c9d645839b799616da4303ca0c3c849736dce0cc054dfa6f1247f3ba223e66dc21efbda54cbc71851fd7462fc481a61b7a4334023cf18f43666e89d022ed1d8985ce3ff012b494a1e28a2d25c7e4ca69ccbbfbf804e339faad73be79f51cdfa274470625e1ed6155a3be4927114f7fcedfdfe0ecfbeda0a73b7b6f1b9bb7f067054edf2770466eff10f492dd2f16d403db3a8ee2e
private def x1523_27 : Point := (56,⟨[23, 31, 73, 6091, 6143, 16381],[2],73790006378118031161,67,16382⟩)
private def t1523_27 := unpackCensus 941 0x5106833b1bbf3a02beca311c2c1d4f34ac25879f8a4ea6120bc90ef111737fc0b39234b0838cc8cb57acbf95d5318e8025498a6c07917dfb3e53ead901e39afde2b54691dde740f1e277cf5d09bcceac29eabbb95e6907cbdbfdbfc98987124d7c83bc2ea25f1d597effb20327bb90a8f06947808b9c79aa4dc39d62cb97751c991ff3c99ca1822baa8831382e5cbe37cc60dac838c48d49d072e8d591d433660d915102e00a1652479faa49fd35f44413f08bed3f91116373d9348fa23252f505e52d3ba10fe48720a187eb4181bb8c4f13872543344d65ebc033a30036627a5a29e69e89ebc408feac40cb7f1c7649a28ece99407ecd51b76ef2d7397c15609faec7a2f0561bc8f44c2e625b359293bd0181324b1f2943d0090e5d711a281925aec45cf50acc6113ac481c9ad91ae7ae2d50c58b74abd9cc9827137c852eda720a05116f99fc9914936ba470e7dcb18fcd00a7a87e5f0dc8f529cbce1586ab4269b0dcd8b46b2a3202d6f15ff597629e128941c74a830533ede572a006ec211bdfff3f9760017debe9d01ff7679d63cc31014186d4193e9afc63343d3e5a8bd39bcc5cb831bb893b7548d62b965db98e6f653cbe9110318a862eb9ff91a804e86ee36877cc5127a145eb25a34eda83a3c0d2646b2d395052d8a0cf098f0e926117f71132389a0f383975602a55a0be83994084f17accb32361ad79d25cb36739d248236b47ed796ff565b273f8eddb68bb47df1b7ac8059d1b92c8384694e79
private def x1523_28 : Point := (55,⟨[31, 6091, 8191, 24571, 26863],[2],2361240350001559944639,72,26864⟩)
private def t1523_28 := unpackCensus 588 0xa72b13882079a20cc5ba3952713a3cf1bee9dc8c8a860607c2cfae2d285a9383e42e2ea8af6869c4926efba45231304b00c93483d21e412286fe871b5c86c6484d37a1ce0bbca7a2e1b7551ebfa9e885f7c0053e7b563b473d4d422035d20a6bc83c8be5ef713fa348f221525435b43a3a9bdb84a8cb03dce6c5bc2f7f9f51b8cd2b997c5d0d9e7c10bc56d331a4800adbe1915175cc45daaa39e8dd0418ab3ac4b7fd6ab33d745edb583fc56e681c5225367c057cea890c3223db08b468be9de0c200380a3142c51264c791ce7f8bcb2200f016b4a14d82c7e996f4b6ec11d811088d01fd7f1b05e032d1e10768b3040ee04f2b8d50f394a48dae004fb7b304eec352301bd716fb59fbc27ac36ae2e64d57df63503c32ab5f6395f81c8e6ab620357e82cd3593a89efc28c51144c416e3be587ae6e8d3addd115265614fed1715b61dc7f54fbc2d05a52ac78
private def x1523_29 : Point := (53,⟨[73, 6091, 8191, 45631, 49141, 131071],[2],2475908595546958674799240329,92,131072⟩)
private def t1523_29 := unpackCensus 740 0x8cce59e3014cb8a1ec024ec538bca28e7f3dce7666610f9574c17fca3602a1d86fb4a57d69fd0bf26b97928d85ec90193153cee1cba117ae348e3df5b901e75f1db763c33b0b7aa4096ff7e3acc1b6f07e762cbaabc4b3d373ecbf93324c46b3533df71ec2d571a76eaf2cb516bb892ab5a65892ab2791b2c598e93c41b21987bb5cb5e1e6be961692ff4e73cc857a705bac795c2c9d99c488661a67c800278564d7f575ccf1fd700d7938248c62136702a586fbe0d1b90b524675fceff9e176db48e0b549fc3f02765368d16740feafa84d2f2d2d48249ee945cce176d86cc4bac5ee5d13fa2ec98fc988c2a7ff941b8dfc6cb5588010608785951847371e059edf814585ad983cd9792b13ae18641259e56a239bdb494a3b65523045ef8769aeddee200207cb2cc2289b6cde3e5b48c39cbaa3f641a8be4f58148d5cffe856c74c7dc4b39151aa761156c3bc7899cd79445b7f51d4bf79c7d167bfe23d21db222a77326c79b71c0c862b274a41cb152ecb80fab900ca65e5f3c18fba35efbed324ee16ea3abf7ac52623e8038dbd0b3ab4d1b846a9ae86459b6dab6053d173e
private def x1523_30 : Point := (53,⟨[31, 6091, 8191, 49141, 60443, 131071],[],154745118248705510610196771,88,131072⟩)
private def t1523_30 := unpackCensus 454 0x1d2ace84f2f0717a5c126697767a3b8233a83a4d04518aa46865c7a657794d8d73c1405b0587959a3fb123f9f4b8937eecd00d2849106df016dc0fe0758dfa72c74bb2d16d03e42106813b834e2e1d89ea979bc112af1448bbfe10fcfc9c0e0bcd8a3979c448d35549558c0748219169b142e974b7cc4441ff84c3d6800d721433ac7b90ea8a2ef816f868c08468f741f0c78d446562adc1ed50196b48423e93e766cd2f0961804f1c69a07c0665f5276d6c7bba30c6a3adf184d65bad3d424b63e908f6fb842749d69c525207f5016b14ba911c4d7005cee787bb9364e5f134725be6e693286f4808d0c03118a421f390cecb9d358688bbfc5c17c4804ccb1d81a9e36
private def x1523_31 : Point := (52,⟨[73, 6091, 8191, 49141, 63487, 94207, 131071],[2],324520846888741739778027340664631,109,131072⟩)
private def t1523_31 := unpackCensus 460 0x47dc8c9aa6369ff5300372055112ff877ff3a30a4feb31e75cf5cb6f6bad9fdb427f4c0da0c54fb46dfc654ca8104dfea6b94882fd182951bcb1ec4487a34a8c3b5de62ce003bc7495bf03fcdc56137e82f275c6150932a7aab0ebfd2cc704b11d62f149a05f0ee106b60933a40daf5ab4672fc35d8ef050151acd5756a0e90a85b9b6626edf40348cdad7c06fb4c6ea3b435e67572dedcf0e3b5b4e4f3308f079f5577616c5d44c93b12d8c3387135512411f76d3a3b75b8d79110570a18e8402e288c4c1e1ca448c60e1d2bfb7a81594826523b4fd00a8196770c71f10d2a6a0af0d6ed537df83d43ea3cd76033bcc719f806f04b116979e0f48498d3b1385df5b76549bd6
private def x1523_32 : Point := (54,⟨[23, 73, 6091, 8191, 49141, 63487],[2],604478209456640109202929,80,63488⟩)
private def t1523_32 := unpackCensus 760 0x43890fbe6079dbe2d595a482e931f119364e13de2864adb077dbebfec01b3393d114abbb2dee7aa5030655346094376cc5e3bf3e64ac4e6085822a7dbfc27c6b66f8849ce21cd4390b2fdd4a78f7f0b0d8bc82ec936d25004213b205e5bebc60452ebe2244981b025d89a295186de4ad9bdfd9ba4488de5c970a71e440dddad14287a0348cc256b61994991a763311ac75476c933406d2ae58c2759ca240ffaffec729c4c93620a428d42555fe428344dc8b6b846f7d0f11abd6b2795ecc0b7fb91cc68a151c43bcb1b4240b6bb18ce5f524ff878e925c9749fc89430eadd47cd2d8bd93cf10fda73553b2249b3979265e7fe75c92f5972773dc275de72fd5be0dbb0edb9491552a02db36936af3badf7aceba14cadb05d425347abca8f70bb801daccdbb735336bcb1b0a6ae1de32562e68edf907c224632f70d7cfd8e6842da6bac71faf528c67c4e879f7afacf549e86367efe1e145f0b0a2ea08e43fd842420194613dffd338de71d65bb18a0071e99a860053623b86da5b33f626aa2d9b45f14d8ce957c8259f2f93ee22ad567dfe2b637fdce90d2ce59a3e519d05af42c036d9f68a989425b296
private def x1523_33 : Point := (52,⟨[31, 73, 6091, 8191, 49141, 73727, 94207, 131071],[],1298086227338850000274865150171809,111,131072⟩)
private def t1523_33 := unpackCensus 518 0x9195a650c8995eafe7a3bd6f6777ba8004f7e3b64c5558524553adbdfa582460bad0f4a5d64caff07cfa9e554c4b7e4b00e99a308be8d4e29d91b0d0d312424784194ce29f96c6cc447205d017c387701fb08b39fefc5305cc4fab48771f427d4521bb43e6ab953cd1925881865929c20bf19c57225f2d62c6d92c7f046231b5faf18a95906228d21921a1afc6cdf3a7fa8ee50949f4f7633925cad35818c7e3eab92bbb4bcded714d781e4237b0ca018c55759008b6d2bb8467fcb7c66fbc11eb2b79cd15af814b61250e70737d687fc9979c7ed3ad6becacbeae087944d4c14fea008815e9d186d7fb397fb6d3ad06613264d941094c06177acca03b6b5b8afa6e2d1379bfe5ec3ffb3c2a184a5bc2ba5471f16b710872487daf948d59ea2886ec73abae75c6c727
private def x1523_34 : Point := (50,⟨[23, 8191, 49141, 73727, 131071, 149503, 194911, 253951],[],170141883078154932868889220642791841251,128,253952⟩)
private def t1523_34 := unpackCensus 509 0x3ba361515c7cec1c4e16e37f39f3b13b4a54c8452e03bbdd71a905425891998b0e375689659a97a3b3178345869d395f47543b8661b91e664d173af3261b796f86afed1e7b94d9337893b88cdd4eddc45da3bb406d9617f54566ea974c4de70feaf01ca5f2f5c9e05129655bdce3299567c92cec564842db351ea0bf1140848cb668848e9c605c945686e5669d50d99b72c406d7bf8546cb1a999ba710d88408f9bd85f1a4c3155720bf9a0a54be373208afe03aca1aa46f6a8d4c6fafd975f8a1169c3ba169e1aea52ab758303f19ec973a128f26123cfcde8e102d8b98a5fcbc93c7cc5ff1148b820a36308e04709500cac6dc509172eee03ffbd45d862e0a3559fe1e8122c039444d4c31b30bdc55998d7a2d0d4480562dd31e30
private def x1523_35 : Point := (53,⟨[23, 31, 73, 6091, 8191, 49141, 73727, 131071],[],316918946880736569536466488201,99,131072⟩)
private def t1523_35 := unpackCensus 518 0x2f83e3f198c9d6ae0cd33c6438b23d76ff309c1fb1d7a6d0c1316d2e7c0722fba12ccc255be933e14abbaeeecd424203dd8f40e5e196bc029db2c11d89635f17bdf372d1c4754b2054be985ca9e6dbacd32c65730992aae6b7e679887cf8462c6e4a5392292a53f8ad780142ef62923496f77c9385a252e08610a885e314c019b3c7d0a3f1cef2b61e2f9e0999df116a655a31c8fb62282162c50f6918b36c03e8af42d0b44306967ed1370e7b824494bb80d2389a6b547e56171fa3a0546807a4c314977c7bfb69bd87d1b007d0372d611d5479ba2849c3816d4b6b038e61c60e5bd75194b98e01a986ef493578c360d32d244b83f2a6a61c8770c369a26aa6429fd5e0ac723d22bd6efe701b17741c62555761415b109325e42dd321d8783303f881efaf0076478231c0d9f27
private def x1523_36 : Point := (50,⟨[8191, 49141, 94207, 131071, 149503, 194911, 253951],[2],85071192379108164519407981196116235453,127,253952⟩)
private def t1523_36 := unpackCensus 484 0x2f46809cd54f78263fffc198a1fef5864248059281dfdca9c56f3cf54127b7f1a900715118f737b7d670c07cf4bfa6d11bbfe2b2194715a933cb1dd9f3a4b88d72154381e94780d3e116cf301d683697ad60e209b739c3def39a7ac013e66e244ab2bb1f7b1d8d0794977e0893a6200937469ba4c226e46326c8bdcf2d58b0b38a71763466bbd1601ed7b7aa2c2451d4bc48499d041fcd5158b1f81a9e5bc7803c21efba1c24486e3593040ebcfb89c8e46bcb57bb74cc0f61c261e595c5435a8ebd3a5a31f8fbfa34473165caa9e3c38602fd9d26a1c0388d48a6dde06faca7d05f910b14970c3e61a5109bc7009e21d34f2045b57adde17283715c17d8141e2a005b01d1cdce09313ecbe36ca6ae437f7a7
private def x1523_37 : Point := (55,⟨[23, 31, 73, 6091, 8191, 49141],[2],295160024779180672977,69,49142⟩)
private def t1523_37 := unpackCensus 503 0x71f0fd1e5a65f62d3cc313f78450c6a925cadc1bc59b47c277c996e3eb77eb5aa17817404bb0455b2efd611c8990708550b1f3ad507ed66926f2ab033c4ed54e0eb774202227fd497a6b8221b214d8acf3215651775e948041002160395b085b14657ce57f6fc0f9f5fec0a57b4ac4964ad7f2e70c7e2c49bd4df310e08ff02d18dac4d519f28828ded7dcc6293b74321f9b7ce7544ec71fec8daa3e4ec43decfafd25c563bb296b41bc9b1885846f7b90e67cebc2ee74da36367cfb55e0e27040f2dfe51079bfa467cc6a470fc31f3e1f4518813e15b15d0b580333d39d5bfe06f3a044b1b92d926173368c23ecba14ccdaf2ea55ae9f244da7dc9d7147e9aab664cb90dc3e1e01ece946f120db726c48572c1805c82036ad2d7720a1cd4f3eca33d1f44b8da3ccc87ca4e6e5
private def x1523_38 : Point := (57,⟨[23, 31, 73, 6091, 6143, 8191],[2],36897255493752810771,66,8192⟩)
private def t1523_38 := unpackCensus 536 0x7fa88c9bc2996da39ac273720262a0050caf87b122180927441fda292bcd8525f6181f3e640226d2b1c2b87a3334fc9e0f6f6e1861ed14ab70a5205283c034c900e23191148742ded0688c26e164402d8e2c8ceb2fb634b750c7f22954b464d2ea607118485e849c3c43c608cc1fc1232ce9a3e5d1e60124c2a9b33879cd86caf17c9b9abc36c3ff34be6fd05a2501feab5dcd20086b0baaef256be41276654cfe0e020947cf134ce0d59fd389d356b6996ecd79904bd339ab8a19b615877ea2fc39b578c0d23546d642168dbc51b17041a19adac23185dfafb9776c3e2372b5ec090d500d89830f81e31d3893c928689c38e80e50477f3a7a15625b319c4e4294068b3eae71d09a05fb7adbcf37879e4177144d508c60d4b73b490618bf1ae89374c6daae13ec4818e57ddc08d2f6b88a3bf
private def x1523_39 : Point := (55,⟨[31, 6091, 8191, 9343, 35323],[2],1180610882803785410127,71,35324⟩)
private def t1523_39 := unpackCensus 483 0x4c67fca49d4f9a061a4bc2c71f56595340de434a502e9013563ab82f85bddc9745ff5c58c69d4c6bd01d8d84e31f98e0a7f3e8b4d2bafbdcf07f5931cd3257fe49c2f264eb42c3b63e98a59cf1b0ac575d5b9014cf9f041f2b55b1b22444967974386ca22d2eceaaa4da82cf7d71070f99de76d2497e31fb207c5c8c9bf2e4c77e2a5e4e999cf6644172f1c57814774aa38ffe94ca6918a8fd1f3ecac282ac3d369b96f8fc6b08a3d2e26b54cd60b348953f1017a7ab3a57c1a1e9621252c2f75db8c1142e69850c9ebd3cf98df7b9b800d673fe760bf5d31718ed83e3baa6f5561a502609d12f0ede01f573ee2ba00feceafa8afd7f376b862851d88d362e0996297c3c87b98cf8823d5926f92eb291ce295
private def x1523_40 : Point := (60,⟨[23, 31, 73, 1523],[2, 1],550058880753,40,1524⟩)
private def t1523_40 := unpackCensus 959 0x14cdcace22cba307a10781dd8077eba328b71fbf9e327faf2ffa9749d255e71dddbf262ffd45f8656e59224177a544dd402f9d340a7b81f18005a5c50638857feaabde6bc70e3dd49f4806e31b484d5aab1127d2ac3d8c2648f9c7b652d519ddfb1dc50bbe08f3101d7ee1a095e58cbe6222038b9daab94a38ff1eef5730c682ef3db9ce70f1b79696afe14130b87a869163ed673d77bd0efeb2a4d4a05fb0eeb1ee3544592686e0d0b8314c9dd04856ec82b6c88c1df2ae9f8d17fbe845ba0e9539c3b068d71c510850a90c388b79ef9dc323c96e857cebdadafd34306b034d8b27d98c8da545a2a2f11112ecb4fc9abd95fc66f6f65feb3c9baa159b7f020de8fa8144b389dca4d978f1aab0e42ea996dbc43772a5576eba8074ff88cd3a5a4edbcbbf269e1231d2293520d7f202a71f5aa89c526d977ed68754a06885b29ecbd5f6fec4dd701bd2d780d662d135b3defd9575dedfe16b85bd1e31576fa660c3becdbd67bc89c5cb43d083b54d5aab97db543e40ce2433c6eb1b8fc34df69ab1b7dda39d2d416ca571428e6f5672f6f9631604b14527c3db4797c5bfa6128196ca5698ca2857d508c0ed0bc8c688980620234725ec70b2d473723e8fa74203c49ce69baf3cc568870e43f83a5ce50d42ab75b855f25582ae8cb75c2f72ee86a2a87d25913dcc6040124436634b33007adf06facb1d26fe61d44b43cef067dee4df952ad6fde7a03af4f80b4d16c3be7bebc08427c16b8baf74995b56ad022e582447201ac2f35b25e0078bcd5424b393
private theorem k1151_0 : check [] x1151_0.1 x1151_0.2 t1151_0=true := by decide +kernel
private theorem k1151_1 : check [x1151_0] x1151_1.1 x1151_1.2 t1151_1=true := by decide +kernel
private theorem k1151_2 : check [x1151_1] x1151_2.1 x1151_2.2 t1151_2=true := by decide +kernel
private theorem k1151_3 : check [x1151_2] x1151_3.1 x1151_3.2 t1151_3=true := by decide +kernel
private theorem k1151_4 : check [x1151_3] x1151_4.1 x1151_4.2 t1151_4=true := by decide +kernel
private theorem k1151_5 : check [] x1151_5.1 x1151_5.2 t1151_5=true := by decide +kernel
private theorem k1151_6 : check [] x1151_6.1 x1151_6.2 t1151_6=true := by decide +kernel
private theorem k1151_7 : check [] x1151_7.1 x1151_7.2 t1151_7=true := by decide +kernel
private theorem k1151_8 : check [x1151_7] x1151_8.1 x1151_8.2 t1151_8=true := by decide +kernel
private theorem k1151_9 : check [] x1151_9.1 x1151_9.2 t1151_9=true := by decide +kernel
private theorem k1151_10 : check [x1151_9,x1151_8] x1151_10.1 x1151_10.2 t1151_10=true := by decide +kernel
private theorem k1151_11 : check [x1151_10,x1151_6] x1151_11.1 x1151_11.2 t1151_11=true := by decide +kernel
private theorem k1151_12 : check [] x1151_12.1 x1151_12.2 t1151_12=true := by decide +kernel
private theorem k1151_13 : check [x1151_12] x1151_13.1 x1151_13.2 t1151_13=true := by decide +kernel
private theorem k1151_14 : check [] x1151_14.1 x1151_14.2 t1151_14=true := by decide +kernel
private theorem k1151_15 : check [] x1151_15.1 x1151_15.2 t1151_15=true := by decide +kernel
private theorem k1151_16 : check [] x1151_16.1 x1151_16.2 t1151_16=true := by decide +kernel
private theorem k1151_17 : check [] x1151_17.1 x1151_17.2 t1151_17=true := by decide +kernel
private theorem k1151_18 : check [] x1151_18.1 x1151_18.2 t1151_18=true := by decide +kernel
private theorem k1151_19 : check [x1151_18,x1151_17] x1151_19.1 x1151_19.2 t1151_19=true := by decide +kernel
private theorem k1151_20 : check [x1151_19,x1151_16,x1151_15] x1151_20.1 x1151_20.2 t1151_20=true := by decide +kernel
private theorem k1151_21 : check [x1151_20,x1151_14,x1151_13,x1151_11] x1151_21.1 x1151_21.2 t1151_21=true := by decide +kernel
private theorem k1151_22 : check [] x1151_22.1 x1151_22.2 t1151_22=true := by decide +kernel
private theorem k1151_23 : check [x1151_22] x1151_23.1 x1151_23.2 t1151_23=true := by decide +kernel
private theorem k1151_24 : check [] x1151_24.1 x1151_24.2 t1151_24=true := by decide +kernel
private theorem k1151_25 : check [x1151_24] x1151_25.1 x1151_25.2 t1151_25=true := by decide +kernel
private theorem k1151_26 : check [x1151_25,x1151_23,x1151_21,x1151_5] x1151_26.1 x1151_26.2 t1151_26=true := by decide +kernel
private theorem k1151_27 : check [] x1151_27.1 x1151_27.2 t1151_27=true := by decide +kernel
private theorem k1151_28 : check [] x1151_28.1 x1151_28.2 t1151_28=true := by decide +kernel
private theorem k1151_29 : check [x1151_28] x1151_29.1 x1151_29.2 t1151_29=true := by decide +kernel
private theorem k1151_30 : check [x1151_29] x1151_30.1 x1151_30.2 t1151_30=true := by decide +kernel
private theorem k1151_31 : check [] x1151_31.1 x1151_31.2 t1151_31=true := by decide +kernel
private theorem k1151_32 : check [x1151_31,x1151_30,x1151_27] x1151_32.1 x1151_32.2 t1151_32=true := by decide +kernel
private theorem k1151_33 : check [] x1151_33.1 x1151_33.2 t1151_33=true := by decide +kernel
private theorem k1151_34 : check [] x1151_34.1 x1151_34.2 t1151_34=true := by decide +kernel
private theorem k1151_35 : check [x1151_34] x1151_35.1 x1151_35.2 t1151_35=true := by decide +kernel
private theorem k1151_36 : check [] x1151_36.1 x1151_36.2 t1151_36=true := by decide +kernel
private theorem k1151_37 : check [] x1151_37.1 x1151_37.2 t1151_37=true := by decide +kernel
private theorem k1151_38 : check [] x1151_38.1 x1151_38.2 t1151_38=true := by decide +kernel
private theorem k1151_39 : check [] x1151_39.1 x1151_39.2 t1151_39=true := by decide +kernel
private theorem k1151_40 : check [x1151_39] x1151_40.1 x1151_40.2 t1151_40=true := by decide +kernel
private theorem k1151_41 : check [] x1151_41.1 x1151_41.2 t1151_41=true := by decide +kernel
private theorem k1151_42 : check [x1151_41,x1151_40,x1151_38,x1151_37] x1151_42.1 x1151_42.2 t1151_42=true := by decide +kernel
private theorem k1151_43 : check [] x1151_43.1 x1151_43.2 t1151_43=true := by decide +kernel
private theorem k1151_44 : check [x1151_43,x1151_42,x1151_36,x1151_35,x1151_33,x1151_32,x1151_26] x1151_44.1 x1151_44.2 t1151_44=true := by decide +kernel
private theorem k1151_45 : check [] x1151_45.1 x1151_45.2 t1151_45=true := by decide +kernel
private theorem k1151_46 : check [] x1151_46.1 x1151_46.2 t1151_46=true := by decide +kernel
private theorem k1151_47 : check [x1151_46,x1151_45] x1151_47.1 x1151_47.2 t1151_47=true := by decide +kernel
private theorem k1151_48 : check [x1151_47,x1151_44] x1151_48.1 x1151_48.2 t1151_48=true := by decide +kernel
private theorem k1151_49 : check [] x1151_49.1 x1151_49.2 t1151_49=true := by decide +kernel
private theorem k1151_50 : check [] x1151_50.1 x1151_50.2 t1151_50=true := by decide +kernel
private theorem k1151_51 : check [x1151_50] x1151_51.1 x1151_51.2 t1151_51=true := by decide +kernel
private theorem k1151_52 : check [] x1151_52.1 x1151_52.2 t1151_52=true := by decide +kernel
private theorem k1151_53 : check [] x1151_53.1 x1151_53.2 t1151_53=true := by decide +kernel
private theorem k1151_54 : check [x1151_53] x1151_54.1 x1151_54.2 t1151_54=true := by decide +kernel
private theorem k1151_55 : check [x1151_54,x1151_52,x1151_51,x1151_49,x1151_48,x1151_4] x1151_55.1 x1151_55.2 t1151_55=true := by decide +kernel
private theorem k1523_0 : check [] x1523_0.1 x1523_0.2 t1523_0=true := by decide +kernel
private theorem k1523_1 : check [x1523_0] x1523_1.1 x1523_1.2 t1523_1=true := by decide +kernel
private theorem k1523_2 : check [] x1523_2.1 x1523_2.2 t1523_2=true := by decide +kernel
private theorem k1523_3 : check [] x1523_3.1 x1523_3.2 t1523_3=true := by decide +kernel
private theorem k1523_4 : check [] x1523_4.1 x1523_4.2 t1523_4=true := by decide +kernel
private theorem k1523_5 : check [x1523_4] x1523_5.1 x1523_5.2 t1523_5=true := by decide +kernel
private theorem k1523_6 : check [x1523_5,x1523_3] x1523_6.1 x1523_6.2 t1523_6=true := by decide +kernel
private theorem k1523_7 : check [] x1523_7.1 x1523_7.2 t1523_7=true := by decide +kernel
private theorem k1523_8 : check [] x1523_8.1 x1523_8.2 t1523_8=true := by decide +kernel
private theorem k1523_9 : check [x1523_8,x1523_7,x1523_6] x1523_9.1 x1523_9.2 t1523_9=true := by decide +kernel
private theorem k1523_10 : check [] x1523_10.1 x1523_10.2 t1523_10=true := by decide +kernel
private theorem k1523_11 : check [] x1523_11.1 x1523_11.2 t1523_11=true := by decide +kernel
private theorem k1523_12 : check [] x1523_12.1 x1523_12.2 t1523_12=true := by decide +kernel
private theorem k1523_13 : check [x1523_12] x1523_13.1 x1523_13.2 t1523_13=true := by decide +kernel
private theorem k1523_14 : check [x1523_13] x1523_14.1 x1523_14.2 t1523_14=true := by decide +kernel
private theorem k1523_15 : check [] x1523_15.1 x1523_15.2 t1523_15=true := by decide +kernel
private theorem k1523_16 : check [] x1523_16.1 x1523_16.2 t1523_16=true := by decide +kernel
private theorem k1523_17 : check [] x1523_17.1 x1523_17.2 t1523_17=true := by decide +kernel
private theorem k1523_18 : check [] x1523_18.1 x1523_18.2 t1523_18=true := by decide +kernel
private theorem k1523_19 : check [] x1523_19.1 x1523_19.2 t1523_19=true := by decide +kernel
private theorem k1523_20 : check [x1523_19,x1523_18] x1523_20.1 x1523_20.2 t1523_20=true := by decide +kernel
private theorem k1523_21 : check [] x1523_21.1 x1523_21.2 t1523_21=true := by decide +kernel
private theorem k1523_22 : check [x1523_21,x1523_20,x1523_17,x1523_16,x1523_15] x1523_22.1 x1523_22.2 t1523_22=true := by decide +kernel
private theorem k1523_23 : check [] x1523_23.1 x1523_23.2 t1523_23=true := by decide +kernel
private theorem k1523_24 : check [x1523_23] x1523_24.1 x1523_24.2 t1523_24=true := by decide +kernel
private theorem k1523_25 : check [x1523_24,x1523_22,x1523_14,x1523_11,x1523_10,x1523_9,x1523_2] x1523_25.1 x1523_25.2 t1523_25=true := by decide +kernel
private theorem k1523_26 : check [] x1523_26.1 x1523_26.2 t1523_26=true := by decide +kernel
private theorem k1523_27 : check [] x1523_27.1 x1523_27.2 t1523_27=true := by decide +kernel
private theorem k1523_28 : check [] x1523_28.1 x1523_28.2 t1523_28=true := by decide +kernel
private theorem k1523_29 : check [] x1523_29.1 x1523_29.2 t1523_29=true := by decide +kernel
private theorem k1523_30 : check [] x1523_30.1 x1523_30.2 t1523_30=true := by decide +kernel
private theorem k1523_31 : check [] x1523_31.1 x1523_31.2 t1523_31=true := by decide +kernel
private theorem k1523_32 : check [x1523_31] x1523_32.1 x1523_32.2 t1523_32=true := by decide +kernel
private theorem k1523_33 : check [] x1523_33.1 x1523_33.2 t1523_33=true := by decide +kernel
private theorem k1523_34 : check [] x1523_34.1 x1523_34.2 t1523_34=true := by decide +kernel
private theorem k1523_35 : check [x1523_34] x1523_35.1 x1523_35.2 t1523_35=true := by decide +kernel
private theorem k1523_36 : check [] x1523_36.1 x1523_36.2 t1523_36=true := by decide +kernel
private theorem k1523_37 : check [x1523_36,x1523_35,x1523_33,x1523_32,x1523_30] x1523_37.1 x1523_37.2 t1523_37=true := by decide +kernel
private theorem k1523_38 : check [x1523_37,x1523_29,x1523_28,x1523_27] x1523_38.1 x1523_38.2 t1523_38=true := by decide +kernel
private theorem k1523_39 : check [] x1523_39.1 x1523_39.2 t1523_39=true := by decide +kernel
private theorem k1523_40 : check [x1523_39,x1523_38,x1523_26,x1523_25,x1523_1] x1523_40.1 x1523_40.2 t1523_40=true := by decide +kernel
private theorem h1151_0 : Closed x1151_0 := join x1151_0 [] t1151_0 k1151_0
private theorem h1151_1 : Closed x1151_1 := join x1151_1 [⟨x1151_0,h1151_0⟩] t1151_1 k1151_1
private theorem h1151_2 : Closed x1151_2 := join x1151_2 [⟨x1151_1,h1151_1⟩] t1151_2 k1151_2
private theorem h1151_3 : Closed x1151_3 := join x1151_3 [⟨x1151_2,h1151_2⟩] t1151_3 k1151_3
private theorem h1151_4 : Closed x1151_4 := join x1151_4 [⟨x1151_3,h1151_3⟩] t1151_4 k1151_4
private theorem h1151_5 : Closed x1151_5 := join x1151_5 [] t1151_5 k1151_5
private theorem h1151_6 : Closed x1151_6 := join x1151_6 [] t1151_6 k1151_6
private theorem h1151_7 : Closed x1151_7 := join x1151_7 [] t1151_7 k1151_7
private theorem h1151_8 : Closed x1151_8 := join x1151_8 [⟨x1151_7,h1151_7⟩] t1151_8 k1151_8
private theorem h1151_9 : Closed x1151_9 := join x1151_9 [] t1151_9 k1151_9
private theorem h1151_10 : Closed x1151_10 := join x1151_10 [⟨x1151_9,h1151_9⟩,⟨x1151_8,h1151_8⟩] t1151_10 k1151_10
private theorem h1151_11 : Closed x1151_11 := join x1151_11 [⟨x1151_10,h1151_10⟩,⟨x1151_6,h1151_6⟩] t1151_11 k1151_11
private theorem h1151_12 : Closed x1151_12 := join x1151_12 [] t1151_12 k1151_12
private theorem h1151_13 : Closed x1151_13 := join x1151_13 [⟨x1151_12,h1151_12⟩] t1151_13 k1151_13
private theorem h1151_14 : Closed x1151_14 := join x1151_14 [] t1151_14 k1151_14
private theorem h1151_15 : Closed x1151_15 := join x1151_15 [] t1151_15 k1151_15
private theorem h1151_16 : Closed x1151_16 := join x1151_16 [] t1151_16 k1151_16
private theorem h1151_17 : Closed x1151_17 := join x1151_17 [] t1151_17 k1151_17
private theorem h1151_18 : Closed x1151_18 := join x1151_18 [] t1151_18 k1151_18
private theorem h1151_19 : Closed x1151_19 := join x1151_19 [⟨x1151_18,h1151_18⟩,⟨x1151_17,h1151_17⟩] t1151_19 k1151_19
private theorem h1151_20 : Closed x1151_20 := join x1151_20 [⟨x1151_19,h1151_19⟩,⟨x1151_16,h1151_16⟩,⟨x1151_15,h1151_15⟩] t1151_20 k1151_20
private theorem h1151_21 : Closed x1151_21 := join x1151_21 [⟨x1151_20,h1151_20⟩,⟨x1151_14,h1151_14⟩,⟨x1151_13,h1151_13⟩,⟨x1151_11,h1151_11⟩] t1151_21 k1151_21
private theorem h1151_22 : Closed x1151_22 := join x1151_22 [] t1151_22 k1151_22
private theorem h1151_23 : Closed x1151_23 := join x1151_23 [⟨x1151_22,h1151_22⟩] t1151_23 k1151_23
private theorem h1151_24 : Closed x1151_24 := join x1151_24 [] t1151_24 k1151_24
private theorem h1151_25 : Closed x1151_25 := join x1151_25 [⟨x1151_24,h1151_24⟩] t1151_25 k1151_25
private theorem h1151_26 : Closed x1151_26 := join x1151_26 [⟨x1151_25,h1151_25⟩,⟨x1151_23,h1151_23⟩,⟨x1151_21,h1151_21⟩,⟨x1151_5,h1151_5⟩] t1151_26 k1151_26
private theorem h1151_27 : Closed x1151_27 := join x1151_27 [] t1151_27 k1151_27
private theorem h1151_28 : Closed x1151_28 := join x1151_28 [] t1151_28 k1151_28
private theorem h1151_29 : Closed x1151_29 := join x1151_29 [⟨x1151_28,h1151_28⟩] t1151_29 k1151_29
private theorem h1151_30 : Closed x1151_30 := join x1151_30 [⟨x1151_29,h1151_29⟩] t1151_30 k1151_30
private theorem h1151_31 : Closed x1151_31 := join x1151_31 [] t1151_31 k1151_31
private theorem h1151_32 : Closed x1151_32 := join x1151_32 [⟨x1151_31,h1151_31⟩,⟨x1151_30,h1151_30⟩,⟨x1151_27,h1151_27⟩] t1151_32 k1151_32
private theorem h1151_33 : Closed x1151_33 := join x1151_33 [] t1151_33 k1151_33
private theorem h1151_34 : Closed x1151_34 := join x1151_34 [] t1151_34 k1151_34
private theorem h1151_35 : Closed x1151_35 := join x1151_35 [⟨x1151_34,h1151_34⟩] t1151_35 k1151_35
private theorem h1151_36 : Closed x1151_36 := join x1151_36 [] t1151_36 k1151_36
private theorem h1151_37 : Closed x1151_37 := join x1151_37 [] t1151_37 k1151_37
private theorem h1151_38 : Closed x1151_38 := join x1151_38 [] t1151_38 k1151_38
private theorem h1151_39 : Closed x1151_39 := join x1151_39 [] t1151_39 k1151_39
private theorem h1151_40 : Closed x1151_40 := join x1151_40 [⟨x1151_39,h1151_39⟩] t1151_40 k1151_40
private theorem h1151_41 : Closed x1151_41 := join x1151_41 [] t1151_41 k1151_41
private theorem h1151_42 : Closed x1151_42 := join x1151_42 [⟨x1151_41,h1151_41⟩,⟨x1151_40,h1151_40⟩,⟨x1151_38,h1151_38⟩,⟨x1151_37,h1151_37⟩] t1151_42 k1151_42
private theorem h1151_43 : Closed x1151_43 := join x1151_43 [] t1151_43 k1151_43
private theorem h1151_44 : Closed x1151_44 := join x1151_44 [⟨x1151_43,h1151_43⟩,⟨x1151_42,h1151_42⟩,⟨x1151_36,h1151_36⟩,⟨x1151_35,h1151_35⟩,⟨x1151_33,h1151_33⟩,⟨x1151_32,h1151_32⟩,⟨x1151_26,h1151_26⟩] t1151_44 k1151_44
private theorem h1151_45 : Closed x1151_45 := join x1151_45 [] t1151_45 k1151_45
private theorem h1151_46 : Closed x1151_46 := join x1151_46 [] t1151_46 k1151_46
private theorem h1151_47 : Closed x1151_47 := join x1151_47 [⟨x1151_46,h1151_46⟩,⟨x1151_45,h1151_45⟩] t1151_47 k1151_47
private theorem h1151_48 : Closed x1151_48 := join x1151_48 [⟨x1151_47,h1151_47⟩,⟨x1151_44,h1151_44⟩] t1151_48 k1151_48
private theorem h1151_49 : Closed x1151_49 := join x1151_49 [] t1151_49 k1151_49
private theorem h1151_50 : Closed x1151_50 := join x1151_50 [] t1151_50 k1151_50
private theorem h1151_51 : Closed x1151_51 := join x1151_51 [⟨x1151_50,h1151_50⟩] t1151_51 k1151_51
private theorem h1151_52 : Closed x1151_52 := join x1151_52 [] t1151_52 k1151_52
private theorem h1151_53 : Closed x1151_53 := join x1151_53 [] t1151_53 k1151_53
private theorem h1151_54 : Closed x1151_54 := join x1151_54 [⟨x1151_53,h1151_53⟩] t1151_54 k1151_54
private theorem h1151_55 : Closed x1151_55 := join x1151_55 [⟨x1151_54,h1151_54⟩,⟨x1151_52,h1151_52⟩,⟨x1151_51,h1151_51⟩,⟨x1151_49,h1151_49⟩,⟨x1151_48,h1151_48⟩,⟨x1151_4,h1151_4⟩] t1151_55 k1151_55
private theorem h1523_0 : Closed x1523_0 := join x1523_0 [] t1523_0 k1523_0
private theorem h1523_1 : Closed x1523_1 := join x1523_1 [⟨x1523_0,h1523_0⟩] t1523_1 k1523_1
private theorem h1523_2 : Closed x1523_2 := join x1523_2 [] t1523_2 k1523_2
private theorem h1523_3 : Closed x1523_3 := join x1523_3 [] t1523_3 k1523_3
private theorem h1523_4 : Closed x1523_4 := join x1523_4 [] t1523_4 k1523_4
private theorem h1523_5 : Closed x1523_5 := join x1523_5 [⟨x1523_4,h1523_4⟩] t1523_5 k1523_5
private theorem h1523_6 : Closed x1523_6 := join x1523_6 [⟨x1523_5,h1523_5⟩,⟨x1523_3,h1523_3⟩] t1523_6 k1523_6
private theorem h1523_7 : Closed x1523_7 := join x1523_7 [] t1523_7 k1523_7
private theorem h1523_8 : Closed x1523_8 := join x1523_8 [] t1523_8 k1523_8
private theorem h1523_9 : Closed x1523_9 := join x1523_9 [⟨x1523_8,h1523_8⟩,⟨x1523_7,h1523_7⟩,⟨x1523_6,h1523_6⟩] t1523_9 k1523_9
private theorem h1523_10 : Closed x1523_10 := join x1523_10 [] t1523_10 k1523_10
private theorem h1523_11 : Closed x1523_11 := join x1523_11 [] t1523_11 k1523_11
private theorem h1523_12 : Closed x1523_12 := join x1523_12 [] t1523_12 k1523_12
private theorem h1523_13 : Closed x1523_13 := join x1523_13 [⟨x1523_12,h1523_12⟩] t1523_13 k1523_13
private theorem h1523_14 : Closed x1523_14 := join x1523_14 [⟨x1523_13,h1523_13⟩] t1523_14 k1523_14
private theorem h1523_15 : Closed x1523_15 := join x1523_15 [] t1523_15 k1523_15
private theorem h1523_16 : Closed x1523_16 := join x1523_16 [] t1523_16 k1523_16
private theorem h1523_17 : Closed x1523_17 := join x1523_17 [] t1523_17 k1523_17
private theorem h1523_18 : Closed x1523_18 := join x1523_18 [] t1523_18 k1523_18
private theorem h1523_19 : Closed x1523_19 := join x1523_19 [] t1523_19 k1523_19
private theorem h1523_20 : Closed x1523_20 := join x1523_20 [⟨x1523_19,h1523_19⟩,⟨x1523_18,h1523_18⟩] t1523_20 k1523_20
private theorem h1523_21 : Closed x1523_21 := join x1523_21 [] t1523_21 k1523_21
private theorem h1523_22 : Closed x1523_22 := join x1523_22 [⟨x1523_21,h1523_21⟩,⟨x1523_20,h1523_20⟩,⟨x1523_17,h1523_17⟩,⟨x1523_16,h1523_16⟩,⟨x1523_15,h1523_15⟩] t1523_22 k1523_22
private theorem h1523_23 : Closed x1523_23 := join x1523_23 [] t1523_23 k1523_23
private theorem h1523_24 : Closed x1523_24 := join x1523_24 [⟨x1523_23,h1523_23⟩] t1523_24 k1523_24
private theorem h1523_25 : Closed x1523_25 := join x1523_25 [⟨x1523_24,h1523_24⟩,⟨x1523_22,h1523_22⟩,⟨x1523_14,h1523_14⟩,⟨x1523_11,h1523_11⟩,⟨x1523_10,h1523_10⟩,⟨x1523_9,h1523_9⟩,⟨x1523_2,h1523_2⟩] t1523_25 k1523_25
private theorem h1523_26 : Closed x1523_26 := join x1523_26 [] t1523_26 k1523_26
private theorem h1523_27 : Closed x1523_27 := join x1523_27 [] t1523_27 k1523_27
private theorem h1523_28 : Closed x1523_28 := join x1523_28 [] t1523_28 k1523_28
private theorem h1523_29 : Closed x1523_29 := join x1523_29 [] t1523_29 k1523_29
private theorem h1523_30 : Closed x1523_30 := join x1523_30 [] t1523_30 k1523_30
private theorem h1523_31 : Closed x1523_31 := join x1523_31 [] t1523_31 k1523_31
private theorem h1523_32 : Closed x1523_32 := join x1523_32 [⟨x1523_31,h1523_31⟩] t1523_32 k1523_32
private theorem h1523_33 : Closed x1523_33 := join x1523_33 [] t1523_33 k1523_33
private theorem h1523_34 : Closed x1523_34 := join x1523_34 [] t1523_34 k1523_34
private theorem h1523_35 : Closed x1523_35 := join x1523_35 [⟨x1523_34,h1523_34⟩] t1523_35 k1523_35
private theorem h1523_36 : Closed x1523_36 := join x1523_36 [] t1523_36 k1523_36
private theorem h1523_37 : Closed x1523_37 := join x1523_37 [⟨x1523_36,h1523_36⟩,⟨x1523_35,h1523_35⟩,⟨x1523_33,h1523_33⟩,⟨x1523_32,h1523_32⟩,⟨x1523_30,h1523_30⟩] t1523_37 k1523_37
private theorem h1523_38 : Closed x1523_38 := join x1523_38 [⟨x1523_37,h1523_37⟩,⟨x1523_29,h1523_29⟩,⟨x1523_28,h1523_28⟩,⟨x1523_27,h1523_27⟩] t1523_38 k1523_38
private theorem h1523_39 : Closed x1523_39 := join x1523_39 [] t1523_39 k1523_39
private theorem h1523_40 : Closed x1523_40 := join x1523_40 [⟨x1523_39,h1523_39⟩,⟨x1523_38,h1523_38⟩,⟨x1523_26,h1523_26⟩,⟨x1523_25,h1523_25⟩,⟨x1523_1,h1523_1⟩] t1523_40 k1523_40
end OMA.ElevenGuidedChunks

namespace OMA.ResidualSearch
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem counts {R : Finset ℕ} {u v : ℕ} (small : ∀ r ∈ R, cost r ≤ 2)
    (total : ∑ r ∈ R, cost r = u + 2*v) (twos : count R 2 = v) :
    ∀ j, 0 < j → (List.replicate v 2 ++ List.replicate u 1).count j = count R j := by
  have hv := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = _ at hv
  have zero (k : ℕ) (hk : 2 < k) : count R k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  rw [zero 3 (by decide), zero 4 (by decide), zero 5 (by decide), twos] at hv
  intro j hj
  by_cases h1 : j = 1
  · subst j
    simp [List.count_replicate]
    omega
  by_cases h2 : j = 2
  · subst j
    simp [List.count_replicate, twos]
  simp [List.count_replicate, Ne.symm h1, Ne.symm h2, zero j (by omega)]

private def node1151 : Node := ⟨[23, 31, 73, 127, 1151], [1, 1], 17598152114649, 45, 1152⟩


private theorem impossible1151 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (pr : ∀ r ∈ R, 1151 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^45*(∏ r∈R,(r+1)) = 2^(a+1)*17598152114649*(∏ r∈R,r))
    (lock : ∀ r∈R, ¬257∣r+1) (total : ∑ r∈R,cost r = 2)
    (small : ∀ r∈R,cost r ≤ 2) (twos : count R 2 = 0) : False := by
  let O := ([23, 31, 73, 127, 1151] : List ℕ).toFinset
  have den : denominator 2 O = 17598152114649 := by decide
  have state : State a 45 2 O R := by
    refine ⟨?_, fun r hr => ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩, ?_, lock, total, ?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply disjoint_left.mpr
      intro r hr hR
      have hi := (pr r hR).1
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) by decide) hr)
  have real : Realizes true a node1151 R :=
    ⟨state, (by decide), (by decide), (by decide), counts (u:=2) (v:=0) small total twos,
      (by decide), fun r hr => (pr r hr).1, fixed, (by decide)⟩
  obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h1151_55
  exact ElevenRapid.Guided.run_sound ha 60 node1151 t R real ht

private def node1523 : Node := ⟨[23, 31, 73, 1523], [2, 1], 550058880753, 40, 1524⟩


private theorem impossible1523 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (pr : ∀ r ∈ R, 1523 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^40*(∏ r∈R,(r+1)) = 2^(a+1)*550058880753*(∏ r∈R,r))
    (lock : ∀ r∈R, ¬257∣r+1) (total : ∑ r∈R,cost r = 3)
    (small : ∀ r∈R,cost r ≤ 2) (twos : count R 2 = 1) : False := by
  let O := ([23, 31, 73, 1523] : List ℕ).toFinset
  have den : denominator 3 O = 550058880753 := by decide
  have state : State a 40 3 O R := by
    refine ⟨?_, fun r hr => ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩, ?_, lock, total, ?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
    · apply disjoint_left.mpr
      intro r hr hR
      have hi := (pr r hR).1
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) by decide) hr)
  have real : Realizes true a node1523 R :=
    ⟨state, (by decide), (by decide), (by decide), counts (u:=1) (v:=1) small total twos,
      (by decide), fun r hr => (pr r hr).1, fixed, (by decide)⟩
  obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h1523_40
  exact ElevenRapid.Guided.run_sound ha 60 node1523 t R real ht
end OMA.ResidualSearch

open OMA.ResidualSearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  refine ⟨261, ?_⟩
  intro q a R hq ha pr bal lock total small twos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact (impossible1151 ha pr (by simpa using bal) lock (by simpa using total) small (by simpa [OMA.ElevenPartitionBridge.count] using twos)).elim
  · exact (impossible1523 ha pr (by simpa using bal) lock (by simpa using total) small (by simpa [OMA.ElevenPartitionBridge.count] using twos)).elim
