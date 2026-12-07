import OMAReductions.R_oeis_a239963_R1
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

namespace A239963Certificate

open OMA.S_oeis_a239963

private def extendExp (e d : ℕ) : ℕ := 2*e+d
private def extendMod (a m r d : ℕ) : ℕ := (r*r*a^d)%m

private theorem from_mod_bit {a m e r : ℕ} (h : a^e%m = r) (d : ℕ) :
    a^(extendExp e d)%m = extendMod a m r d := by
  have hr : a^e ≡ r [MOD m] := by
    change a^e%m = r%m
    rw [← h, Nat.mod_mod]
  have he : a^(extendExp e d) = a^e*a^e*a^d := by
    rw [extendExp, two_mul, pow_add, pow_add]
  rw [he]
  exact (hr.mul hr).mul_right _

private def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e => extendMod a m (modPower a m fuel (e/2)) (e%2)

private theorem modPower_spec (a m fuel e : ℕ) (h : e < 2^fuel) :
    modPower a m fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hmod := from_mod_bit (ih _ hhalf).symm (e%2)
    rw [show extendExp (e/2) (e%2) = e by unfold extendExp; omega] at hmod
    exact hmod.symm

private def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem cast_pow_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change a^e % p = (1 : ℕ) % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

private def rootOK (p k : ℕ) : Bool :=
  let a := triangular k
  decide (0 < k ∧ 0 < a ∧ a < p) &&
    (p-1).primeFactorsList.all (fun q => decide (modPower a p 12 ((p-1)/q) ≠ 1))

private def HasRoot (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ triangular k < p ∧ IsPrimitiveRootMod (triangular k) p

private theorem rootOK_sound {p k : ℕ} (hprime : p.Prime) (hp : 3 < p) (hcap : p ≤ 3000)
    (h : rootOK p k = true) : HasRoot p := by
  obtain ⟨hmain, hfactors⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk, hpos, hlt⟩ := of_decide_eq_true hmain
  refine ⟨k, hk, hlt, ?_⟩
  have he : p-1 < 2^12 := by omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · let : Fact p.Prime := ⟨hprime⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro hzero
    have hz : triangular k % p = 0 % p :=
      (ZMod.natCast_eq_natCast_iff (triangular k) 0 p).mp (by simpa using hzero)
    rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hz
    omega
  · intro q hq hdvd
    have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := p-1) (by omega) hq).2 hdvd
    have hsmall : (p-1)/q < 2^12 := (Nat.div_le_self _ _).trans_lt he
    have hnot := of_decide_eq_true (List.all_eq_true.mp hfactors q hmem)
    rw [modPower_spec _ _ _ _ hsmall] at hnot
    exact fun h => hnot ((cast_pow_eq_one_iff (by omega)).1 h)

private def rowOK (p witness : ℕ) : Bool :=
  if witness < 32 then rootOK p witness else
    decide (1 < witness-32 ∧ witness-32 < p ∧ (witness-32) ∣ p)

private theorem rowOK_sound {p witness : ℕ} (h : rowOK p witness = true)
    (hp : p.Prime) (hlo : 3 < p) (hhi : p ≤ 3000) : HasRoot p := by
  unfold rowOK at h
  split at h
  · exact rootOK_sound hp hlo hhi h
  · obtain ⟨hl, hh, hd⟩ := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega

private def scanBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | p, k :: ks => rowOK p k && scanBlock (p+1) ks

private theorem block_index {start i : ℕ} {ks : List ℕ}
    (h : scanBlock start ks = true) (hi : i < ks.length)
    (hp : (start+i).Prime) (hlo : 3 < start+i) (hhi : start+i ≤ 3000) :
    HasRoot (start+i) := by
  induction ks generalizing start i with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hp hlo hhi ⊢
      exact rowOK_sound hfirst hp hlo hhi
    | succ i =>
      rw [show start+(i+1) = (start+1)+i by omega] at hp hlo hhi ⊢
      exact ih hrest (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi) hp hlo hhi

private theorem block_at {start p : ℕ} {ks : List ℕ}
    (h : scanBlock start ks = true) (hs : start ≤ p) (ht : p < start+ks.length)
    (hp : p.Prime) (hlo : 3 < p) (hhi : p ≤ 3000) : HasRoot p := by
  have heq : start+(p-start) = p := by omega
  simpa only [heq] using
    (block_index (i := p-start) h (by omega)
      (by simpa only [heq] using hp) (by omega) (by omega))

private def table0 : List Nat :=
  [34, 2, 34, 2, 34, 35, 34, 3, 34, 3, 34, 35, 34, 2, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 5, 34, 35, 34, 3, 34, 2, 34, 35, 34, 4, 34, 39, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 3, 34, 35,
  34, 37, 34, 7, 34, 35, 34, 6, 34, 5, 34, 35, 34, 39, 34, 2, 34, 35, 34, 3, 34, 37, 34, 35, 34, 2, 34, 39, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 2, 34, 3, 34, 35, 34, 3, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 39, 34, 43, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 3, 34, 39, 34, 35, 34, 2, 34, 2, 34, 35, 34, 43, 34, 37, 34, 35, 34, 2, 34, 3, 34, 35]

set_option maxRecDepth 8192 in
private theorem length0 : table0.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check0 : scanBlock 4 table0 = true := by decide +kernel

private def table1 : List Nat :=
  [34, 37, 34, 3, 34, 35, 34, 39, 34, 2, 34, 35, 34, 4, 34, 45, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 4, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 6, 34, 4, 34, 35, 34, 2, 34, 2, 34, 35, 34, 39, 34, 37, 34, 35, 34, 43, 34, 2, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 45, 34, 2, 34, 35, 34, 3, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 6, 34, 10, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 3, 34, 43, 34, 35, 34, 2, 34, 39, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 3, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 2, 34, 2, 34, 35, 34, 39, 34, 49, 34, 35, 34, 2, 34, 37, 34, 35, 34, 45, 34, 39, 34, 35]

set_option maxRecDepth 8192 in
private theorem length1 : table1.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check1 : scanBlock 154 table1 = true := by decide +kernel

private def table2 : List Nat :=
  [34, 37, 34, 6, 34, 35, 34, 10, 34, 4, 34, 35, 34, 2, 34, 43, 34, 35, 34, 49, 34, 37, 34, 35, 34, 39, 34, 2, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 43, 34, 39, 34, 35, 34, 3, 34, 10, 34, 35, 34, 2, 34, 37, 34, 35, 34, 6, 34, 51, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 39, 34, 3, 34, 35, 34, 45, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 49, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 2, 34, 45, 34, 35, 34, 43, 34, 6, 34, 35, 34, 39, 34, 37, 34, 35, 34, 3, 34, 11, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 6, 34, 4, 34, 35, 34, 51, 34, 5, 34, 35, 34, 3, 34, 37, 34, 35, 34, 2, 34, 43, 34, 35]

set_option maxRecDepth 8192 in
private theorem length2 : table2.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check2 : scanBlock 304 table2 = true := by decide +kernel

private def table3 : List Nat :=
  [34, 37, 34, 5, 34, 35, 34, 2, 34, 2, 34, 35, 34, 3, 34, 39, 34, 35, 34, 43, 34, 37, 34, 35, 34, 12, 34, 45, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 3, 34, 49, 34, 35, 34, 39, 34, 4, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 39, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 2, 34, 6, 34, 35, 34, 49, 34, 55, 34, 35, 34, 45, 34, 37, 34, 35, 34, 39, 34, 4, 34, 35,
  34, 37, 34, 9, 34, 35, 34, 51, 34, 39, 34, 35, 34, 2, 34, 45, 34, 35, 34, 3, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 39, 34, 43, 34, 35, 34, 3, 34, 51, 34, 35, 34, 2, 34, 37, 34, 35, 34, 7, 34, 10, 34, 35]

set_option maxRecDepth 8192 in
private theorem length3 : table3.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check3 : scanBlock 454 table3 = true := by decide +kernel

private def table4 : List Nat :=
  [34, 37, 34, 2, 34, 35, 34, 45, 34, 3, 34, 35, 34, 2, 34, 4, 34, 35, 34, 39, 34, 37, 34, 35, 34, 49, 34, 2, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 2, 34, 6, 34, 35, 34, 4, 34, 43, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 3, 34, 35,
  34, 37, 34, 55, 34, 35, 34, 43, 34, 9, 34, 35, 34, 2, 34, 39, 34, 35, 34, 3, 34, 37, 34, 35, 34, 45, 34, 2, 34, 35,
  34, 37, 34, 49, 34, 35, 34, 2, 34, 51, 34, 35, 34, 39, 34, 3, 34, 35, 34, 55, 34, 37, 34, 35, 34, 10, 34, 39, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 49, 34, 3, 34, 35, 34, 43, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 39, 34, 2, 34, 35]

set_option maxRecDepth 8192 in
private theorem length4 : table4.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check4 : scanBlock 604 table4 = true := by decide +kernel

private def table5 : List Nat :=
  [34, 37, 34, 3, 34, 35, 34, 3, 34, 39, 34, 35, 34, 45, 34, 6, 34, 35, 34, 2, 34, 37, 34, 35, 34, 51, 34, 43, 34, 35,
  34, 37, 34, 6, 34, 35, 34, 39, 34, 45, 34, 35, 34, 2, 34, 49, 34, 35, 34, 43, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 51, 34, 35, 34, 2, 34, 2, 34, 35, 34, 3, 34, 3, 34, 35, 34, 39, 34, 37, 34, 35, 34, 10, 34, 61, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 55, 34, 3, 34, 35, 34, 2, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 43, 34, 45, 34, 35,
  34, 37, 34, 9, 34, 35, 34, 2, 34, 7, 34, 35, 34, 4, 34, 39, 34, 35, 34, 51, 34, 37, 34, 35, 34, 61, 34, 49, 34, 35]

set_option maxRecDepth 8192 in
private theorem length5 : table5.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check5 : scanBlock 754 table5 = true := by decide +kernel

private def table6 : List Nat :=
  [34, 37, 34, 2, 34, 35, 34, 6, 34, 43, 34, 35, 34, 39, 34, 5, 34, 35, 34, 45, 34, 37, 34, 35, 34, 2, 34, 39, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 2, 34, 55, 34, 35, 34, 3, 34, 45, 34, 35, 34, 2, 34, 37, 34, 35, 34, 39, 34, 63, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 3, 34, 39, 34, 35, 34, 2, 34, 43, 34, 35, 34, 4, 34, 37, 34, 35, 34, 55, 34, 3, 34, 35,
  34, 37, 34, 6, 34, 35, 34, 39, 34, 49, 34, 35, 34, 51, 34, 10, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 4, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 6, 34, 4, 34, 35, 34, 49, 34, 2, 34, 35, 34, 39, 34, 37, 34, 35, 34, 2, 34, 4, 34, 35]

set_option maxRecDepth 8192 in
private theorem length6 : table6.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check6 : scanBlock 904 table6 = true := by decide +kernel

private def table7 : List Nat :=
  [34, 37, 34, 39, 34, 35, 34, 2, 34, 2, 34, 35, 34, 43, 34, 3, 34, 35, 34, 61, 34, 37, 34, 35, 34, 45, 34, 55, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 3, 34, 5, 34, 35, 34, 2, 34, 39, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 43, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 51, 34, 2, 34, 35, 34, 39, 34, 10, 34, 35, 34, 43, 34, 37, 34, 35, 34, 49, 34, 39, 34, 35,
  34, 37, 34, 63, 34, 35, 34, 18, 34, 4, 34, 35, 34, 45, 34, 51, 34, 35, 34, 3, 34, 37, 34, 35, 34, 39, 34, 4, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 4, 34, 39, 34, 35, 34, 3, 34, 61, 34, 35, 34, 2, 34, 37, 34, 35, 34, 43, 34, 12, 34, 35]

set_option maxRecDepth 8192 in
private theorem length7 : table7.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check7 : scanBlock 1054 table7 = true := by decide +kernel

private def table8 : List Nat :=
  [34, 37, 34, 49, 34, 35, 34, 39, 34, 3, 34, 35, 34, 2, 34, 55, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 49, 34, 43, 34, 35, 34, 61, 34, 6, 34, 35, 34, 39, 34, 37, 34, 35, 34, 3, 34, 45, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 63, 34, 51, 34, 35, 34, 2, 34, 2, 34, 35, 34, 3, 34, 37, 34, 35, 34, 3, 34, 2, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 2, 34, 3, 34, 35, 34, 3, 34, 39, 34, 35, 34, 45, 34, 37, 34, 35, 34, 12, 34, 6, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 43, 34, 63, 34, 35, 34, 39, 34, 45, 34, 35, 34, 49, 34, 37, 34, 35, 34, 51, 34, 39, 34, 35]

set_option maxRecDepth 8192 in
private theorem length8 : table8.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check8 : scanBlock 1204 table8 = true := by decide +kernel

private def table9 : List Nat :=
  [34, 37, 34, 55, 34, 35, 34, 2, 34, 61, 34, 35, 34, 4, 34, 69, 34, 35, 34, 2, 34, 37, 34, 35, 34, 39, 34, 3, 34, 35,
  34, 37, 34, 51, 34, 35, 34, 45, 34, 39, 34, 35, 34, 43, 34, 5, 34, 35, 34, 55, 34, 37, 34, 35, 34, 2, 34, 49, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 39, 34, 2, 34, 35, 34, 3, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 6, 34, 43, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 3, 34, 9, 34, 35, 34, 63, 34, 2, 34, 35, 34, 39, 34, 37, 34, 35, 34, 45, 34, 3, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 2, 34, 2, 34, 35, 34, 4, 34, 6, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 51, 34, 35]

set_option maxRecDepth 8192 in
private theorem length9 : table9.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check9 : scanBlock 1354 table9 = true := by decide +kernel

private def table10 : List Nat :=
  [34, 37, 34, 43, 34, 35, 34, 11, 34, 49, 34, 35, 34, 69, 34, 39, 34, 35, 34, 3, 34, 37, 34, 35, 34, 43, 34, 4, 34, 35,
  34, 37, 34, 61, 34, 35, 34, 55, 34, 3, 34, 35, 34, 39, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 16, 34, 39, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 4, 34, 43, 34, 35, 34, 51, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 39, 34, 69, 34, 35,
  34, 37, 34, 13, 34, 35, 34, 2, 34, 39, 34, 35, 34, 4, 34, 6, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 3, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 39, 34, 55, 34, 35, 34, 2, 34, 43, 34, 35, 34, 63, 34, 37, 34, 35, 34, 49, 34, 45, 34, 35]

set_option maxRecDepth 8192 in
private theorem length10 : table10.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check10 : scanBlock 1504 table10 = true := by decide +kernel

private def table11 : List Nat :=
  [34, 37, 34, 5, 34, 35, 34, 43, 34, 2, 34, 35, 34, 3, 34, 3, 34, 35, 34, 39, 34, 37, 34, 35, 34, 55, 34, 73, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 51, 34, 7, 34, 35, 34, 2, 34, 2, 34, 35, 34, 45, 34, 37, 34, 35, 34, 2, 34, 61, 34, 35,
  34, 37, 34, 49, 34, 35, 34, 2, 34, 2, 34, 35, 34, 43, 34, 39, 34, 35, 34, 2, 34, 37, 34, 35, 34, 69, 34, 4, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 49, 34, 5, 34, 35, 34, 39, 34, 3, 34, 35, 34, 73, 34, 37, 34, 35, 34, 61, 34, 39, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 45, 34, 4, 34, 35, 34, 5, 34, 3, 34, 35, 34, 43, 34, 37, 34, 35, 34, 39, 34, 11, 34, 35]

set_option maxRecDepth 8192 in
private theorem length11 : table11.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check11 : scanBlock 1654 table11 = true := by decide +kernel

private def table12 : List Nat :=
  [34, 37, 34, 45, 34, 35, 34, 3, 34, 39, 34, 35, 34, 55, 34, 49, 34, 35, 34, 4, 34, 37, 34, 35, 34, 63, 34, 2, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 39, 34, 51, 34, 35, 34, 4, 34, 75, 34, 35, 34, 49, 34, 37, 34, 35, 34, 43, 34, 3, 34, 35,
  34, 37, 34, 6, 34, 35, 34, 7, 34, 4, 34, 35, 34, 6, 34, 3, 34, 35, 34, 39, 34, 37, 34, 35, 34, 2, 34, 63, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 2, 34, 43, 34, 35, 34, 3, 34, 55, 34, 35, 34, 2, 34, 37, 34, 35, 34, 51, 34, 49, 34, 35,
  34, 37, 34, 73, 34, 35, 34, 15, 34, 5, 34, 35, 34, 45, 34, 39, 34, 35, 34, 61, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35]

set_option maxRecDepth 8192 in
private theorem length12 : table12.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check12 : scanBlock 1804 table12 = true := by decide +kernel

private def table13 : List Nat :=
  [34, 37, 34, 51, 34, 35, 34, 69, 34, 45, 34, 35, 34, 39, 34, 43, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 39, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 43, 34, 6, 34, 35, 34, 2, 34, 2, 34, 35, 34, 5, 34, 37, 34, 35, 34, 39, 34, 2, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 75, 34, 39, 34, 35, 34, 3, 34, 3, 34, 35, 34, 51, 34, 37, 34, 35, 34, 6, 34, 45, 34, 35,
  34, 37, 34, 55, 34, 35, 34, 39, 34, 3, 34, 35, 34, 43, 34, 61, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 51, 34, 35,
  34, 37, 34, 63, 34, 35, 34, 2, 34, 2, 34, 35, 34, 5, 34, 7, 34, 35, 34, 39, 34, 37, 34, 35, 34, 3, 34, 43, 34, 35]

set_option maxRecDepth 8192 in
private theorem length13 : table13.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check13 : scanBlock 1954 table13 = true := by decide +kernel

private def table14 : List Nat :=
  [34, 37, 34, 39, 34, 35, 34, 6, 34, 4, 34, 35, 34, 61, 34, 45, 34, 35, 34, 43, 34, 37, 34, 35, 34, 2, 34, 5, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 2, 34, 2, 34, 35, 34, 51, 34, 39, 34, 35, 34, 2, 34, 37, 34, 35, 34, 49, 34, 7, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 45, 34, 73, 34, 35, 34, 39, 34, 4, 34, 35, 34, 69, 34, 37, 34, 35, 34, 43, 34, 39, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 63, 34, 6, 34, 35, 34, 4, 34, 79, 34, 35, 34, 2, 34, 37, 34, 35, 34, 39, 34, 3, 34, 35,
  34, 37, 34, 49, 34, 35, 34, 55, 34, 39, 34, 35, 34, 2, 34, 2, 34, 35, 34, 3, 34, 37, 34, 35, 34, 45, 34, 4, 34, 35]

set_option maxRecDepth 8192 in
private theorem length14 : table14.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check14 : scanBlock 2104 table14 = true := by decide +kernel

private def table15 : List Nat :=
  [34, 37, 34, 69, 34, 35, 34, 39, 34, 63, 34, 35, 34, 3, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 75, 34, 14, 34, 35,
  34, 37, 34, 6, 34, 35, 34, 61, 34, 3, 34, 35, 34, 3, 34, 43, 34, 35, 34, 39, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 43, 34, 55, 34, 35, 34, 45, 34, 49, 34, 35, 34, 2, 34, 37, 34, 35, 34, 4, 34, 4, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 13, 34, 45, 34, 35, 34, 2, 34, 39, 34, 35, 34, 49, 34, 37, 34, 35, 34, 55, 34, 2, 34, 35,
  34, 37, 34, 10, 34, 35, 34, 2, 34, 4, 34, 35, 34, 39, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 10, 34, 39, 34, 35]

set_option maxRecDepth 8192 in
private theorem length15 : table15.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check15 : scanBlock 2254 table15 = true := by decide +kernel

private def table16 : List Nat :=
  [34, 37, 34, 61, 34, 35, 34, 3, 34, 51, 34, 35, 34, 2, 34, 73, 34, 35, 34, 4, 34, 37, 34, 35, 34, 39, 34, 43, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 3, 34, 39, 34, 35, 34, 4, 34, 63, 34, 35, 34, 43, 34, 37, 34, 35, 34, 3, 34, 55, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 39, 34, 4, 34, 35, 34, 2, 34, 69, 34, 35, 34, 45, 34, 37, 34, 35, 34, 51, 34, 79, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 73, 34, 2, 34, 35, 34, 55, 34, 45, 34, 35, 34, 39, 34, 37, 34, 35, 34, 43, 34, 18, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 3, 34, 49, 34, 35, 34, 75, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 3, 34, 35]

set_option maxRecDepth 8192 in
private theorem length16 : table16.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check16 : scanBlock 2404 table16 = true := by decide +kernel

private def table17 : List Nat :=
  [34, 37, 34, 3, 34, 35, 34, 45, 34, 43, 34, 35, 34, 49, 34, 39, 34, 35, 34, 63, 34, 37, 34, 35, 34, 3, 34, 61, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 6, 34, 4, 34, 35, 34, 39, 34, 55, 34, 35, 34, 51, 34, 37, 34, 35, 34, 2, 34, 39, 34, 35,
  34, 37, 34, 4, 34, 35, 34, 4, 34, 75, 34, 35, 34, 69, 34, 43, 34, 35, 34, 2, 34, 37, 34, 35, 34, 39, 34, 51, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 43, 34, 39, 34, 35, 34, 2, 34, 2, 34, 35, 34, 4, 34, 37, 34, 35, 34, 49, 34, 5, 34, 35,
  34, 37, 34, 5, 34, 35, 34, 39, 34, 2, 34, 35, 34, 4, 34, 12, 34, 35, 34, 2, 34, 37, 34, 35, 34, 3, 34, 69, 34, 35]

set_option maxRecDepth 8192 in
private theorem length17 : table17.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check17 : scanBlock 2554 table17 = true := by decide +kernel

private def table18 : List Nat :=
  [34, 37, 34, 2, 34, 35, 34, 7, 34, 4, 34, 35, 34, 43, 34, 2, 34, 35, 34, 39, 34, 37, 34, 35, 34, 2, 34, 2, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 2, 34, 45, 34, 35, 34, 73, 34, 3, 34, 35, 34, 2, 34, 37, 34, 35, 34, 63, 34, 43, 34, 35,
  34, 37, 34, 2, 34, 35, 34, 49, 34, 79, 34, 35, 34, 2, 34, 39, 34, 35, 34, 43, 34, 37, 34, 35, 34, 2, 34, 3, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 2, 34, 6, 34, 35, 34, 39, 34, 85, 34, 35, 34, 61, 34, 37, 34, 35, 34, 3, 34, 39, 34, 35,
  34, 37, 34, 43, 34, 35, 34, 51, 34, 4, 34, 35, 34, 2, 34, 49, 34, 35, 34, 3, 34, 37, 34, 35, 34, 39, 34, 4, 34, 35]

set_option maxRecDepth 8192 in
private theorem length18 : table18.length = 150 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check18 : scanBlock 2704 table18 = true := by decide +kernel

private def table19 : List Nat :=
  [34, 37, 34, 9, 34, 35, 34, 2, 34, 39, 34, 35, 34, 79, 34, 51, 34, 35, 34, 45, 34, 37, 34, 35, 34, 6, 34, 75, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 39, 34, 43, 34, 35, 34, 2, 34, 45, 34, 35, 34, 4, 34, 37, 34, 35, 34, 2, 34, 73, 34, 35,
  34, 37, 34, 3, 34, 35, 34, 55, 34, 69, 34, 35, 34, 4, 34, 61, 34, 35, 34, 39, 34, 37, 34, 35, 34, 3, 34, 49, 34, 35,
  34, 37, 34, 39, 34, 35, 34, 45, 34, 5, 34, 35, 34, 2, 34, 43, 34, 35, 34, 3, 34, 37, 34, 35, 34, 2, 34, 4, 34, 35,
  34, 37, 34, 45, 34, 35, 34, 43, 34, 51, 34, 35, 34, 61, 34, 39, 34, 35, 34, 73, 34, 37, 34, 35, 34, 16, 34]

set_option maxRecDepth 8192 in
private theorem length19 : table19.length = 147 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check19 : scanBlock 2854 table19 = true := by decide +kernel

end A239963Certificate

open A239963Certificate in
theorem OMA.solution : OMA.R_oeis_a239963_R1.H1 := by
  intro p hp hlo hhi
  by_cases hh0 : p < 154
  · exact A239963Certificate.block_at check0 (by omega) (by rw [length0]; omega) hp hlo hhi
  by_cases hh1 : p < 304
  · exact A239963Certificate.block_at check1 (by omega) (by rw [length1]; omega) hp hlo hhi
  by_cases hh2 : p < 454
  · exact A239963Certificate.block_at check2 (by omega) (by rw [length2]; omega) hp hlo hhi
  by_cases hh3 : p < 604
  · exact A239963Certificate.block_at check3 (by omega) (by rw [length3]; omega) hp hlo hhi
  by_cases hh4 : p < 754
  · exact A239963Certificate.block_at check4 (by omega) (by rw [length4]; omega) hp hlo hhi
  by_cases hh5 : p < 904
  · exact A239963Certificate.block_at check5 (by omega) (by rw [length5]; omega) hp hlo hhi
  by_cases hh6 : p < 1054
  · exact A239963Certificate.block_at check6 (by omega) (by rw [length6]; omega) hp hlo hhi
  by_cases hh7 : p < 1204
  · exact A239963Certificate.block_at check7 (by omega) (by rw [length7]; omega) hp hlo hhi
  by_cases hh8 : p < 1354
  · exact A239963Certificate.block_at check8 (by omega) (by rw [length8]; omega) hp hlo hhi
  by_cases hh9 : p < 1504
  · exact A239963Certificate.block_at check9 (by omega) (by rw [length9]; omega) hp hlo hhi
  by_cases hh10 : p < 1654
  · exact A239963Certificate.block_at check10 (by omega) (by rw [length10]; omega) hp hlo hhi
  by_cases hh11 : p < 1804
  · exact A239963Certificate.block_at check11 (by omega) (by rw [length11]; omega) hp hlo hhi
  by_cases hh12 : p < 1954
  · exact A239963Certificate.block_at check12 (by omega) (by rw [length12]; omega) hp hlo hhi
  by_cases hh13 : p < 2104
  · exact A239963Certificate.block_at check13 (by omega) (by rw [length13]; omega) hp hlo hhi
  by_cases hh14 : p < 2254
  · exact A239963Certificate.block_at check14 (by omega) (by rw [length14]; omega) hp hlo hhi
  by_cases hh15 : p < 2404
  · exact A239963Certificate.block_at check15 (by omega) (by rw [length15]; omega) hp hlo hhi
  by_cases hh16 : p < 2554
  · exact A239963Certificate.block_at check16 (by omega) (by rw [length16]; omega) hp hlo hhi
  by_cases hh17 : p < 2704
  · exact A239963Certificate.block_at check17 (by omega) (by rw [length17]; omega) hp hlo hhi
  by_cases hh18 : p < 2854
  · exact A239963Certificate.block_at check18 (by omega) (by rw [length18]; omega) hp hlo hhi
  exact A239963Certificate.block_at check19 (by omega) (by rw [length19]; omega) hp hlo hhi
