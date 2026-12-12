import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Proper deficiency forces n = 315 X. The least prime p of X lies
between 107 and 419. Up to 307 the divisors on 315 and 315*p
give a dense interval. Later we include the next prime q as well
and exclude small excesses by a sorted search. In either case
the larger prime powers extend the interval up to 70 X.
-/
namespace OMA.E470FiveSeven
open Finset ArithmeticFunction

private def X (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p^f p
private def Y (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, sigma 1 (p^f p)
private def limit : ℕ := 2000000000000000000000

private def Grow (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ T ⊆ S, S.card ≤ T.card+3 → ∀ p ∈ S \ T, (∀ q ∈ S \ T, p ≤ q) → p ≤ m*X T f

private structure Valid (S : Finset ℕ) (f : ℕ → ℕ) (e r A B : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < B
  he : 0 < e
  hn : B*X S f < limit
  hd : ∀ T ⊂ S, A*Y T f < B*X T f
  heq : A*Y S f = B*X S f+e

variable {S : Finset ℕ} {f : ℕ → ℕ} {e r A B m p : ℕ}

private lemma Valid.bare (h : Valid S f e r A B) (hr : 0 < r) : A < B := by
  have hs : S.Nonempty := card_pos.mp (by have := h.hc;omega)
  simpa [X,Y] using h.hd ∅ (empty_ssubset.mpr hs)

private lemma Valid.gcd (h : Valid S f e r A B) : Nat.gcd A B ≤ e := by
  apply Nat.le_of_dvd h.he
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) (X S f))).mp
  rw [← h.heq]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _

private lemma Valid.peel (h : Valid S f e (r+1) A B) (hp : p ∈ S) :
    Valid (S.erase p) f e r (A*sigma 1 (p^f p)) (B*p^f p) := by
  have hx : p^f p*X (S.erase p) f = X S f := mul_prod_erase S (fun q => q^f q) hp
  have hy : sigma 1 (p^f p)*Y (S.erase p) f = Y S f :=
    mul_prod_erase S (fun q => sigma 1 (q^f q)) hp
  refine ⟨by have := card_erase_add_one hp; have := h.hc; omega,
    fun q hq => h.hp q (mem_of_mem_erase hq),fun q hq => h.hf q (mem_of_mem_erase hq),
    Nat.mul_pos h.hb (pow_pos (h.hp p hp).1.pos _),h.he,
    by rw [mul_assoc,hx];exact h.hn,?_,by rw [mul_assoc,hy,mul_assoc,hx];exact h.heq⟩
  intro T ht
  have hnp : p ∉ T := fun h' => notMem_erase _ _ (ht.1 h')
  have hi : insert p T ⊂ S := by
    refine ⟨insert_subset hp (ht.1.trans (erase_subset _ _)),?_⟩
    intro hs
    have hh := card_le_card hs
    rw [card_insert_of_notMem hnp] at hh
    have := card_erase_add_one hp
    have := card_lt_card ht
    omega
  have hh := h.hd _ hi
  unfold X Y at hh ⊢
  rwa [prod_insert hnp,prod_insert hnp,← mul_assoc,← mul_assoc] at hh

private lemma grow_cons (h : Valid S f e (r+1) A B) (hm : 0 < m)
    (hp : p ∈ S) (hl : ∀ q ∈ S, p ≤ q) (hbound : r+1 ≤ 3 → p ≤ m)
    (ht : Grow (S.erase p) f (m*p^f p)) : Grow S f m := by
  intro T hT hc q hq hqmin
  by_cases hpt : p ∈ T
  · have hs : T.erase p ⊆ S.erase p := erase_subset_erase _ hT
    have hdiff : S.erase p \ T.erase p = S \ T := by
      ext i
      simp only [mem_sdiff,mem_erase]
      by_cases hi : i = p
      · simp [hi,hpt]
      simp [hi]
    have hcard : (S.erase p).card ≤ (T.erase p).card+3 := by
      have := card_erase_add_one hp
      have := card_erase_add_one hpt
      omega
    have hh := ht _ hs hcard q (hdiff.symm ▸ hq) (by rwa [hdiff])
    rw [mul_assoc,show p^f p*X (T.erase p) f = X T f from
      mul_prod_erase T (fun i => i^f i) hpt] at hh
    exact hh
  have hqp := hqmin p (mem_sdiff.mpr ⟨hp,hpt⟩)
  by_cases hc' : r+1 ≤ 3
  · exact (hqp.trans (hbound hc')).trans (Nat.le_mul_of_pos_right _
      (prod_pos (fun x hx => pow_pos (h.hp x (hT hx)).1.pos _)))
  have ht : T.Nonempty := card_pos.mp (by have := h.hc; omega)
  obtain ⟨i,hi⟩ := ht
  have hpos : 0 < X T f := prod_pos (fun x hx => pow_pos (h.hp x (hT hx)).1.pos _)
  have hd : i ∣ X T f := (dvd_pow_self _ (h.hf i (hT hi)).ne').trans
    (dvd_prod_of_mem (fun x => x^f x) hi)
  exact ((hqp.trans (hl i (hT hi))).trans (Nat.le_of_dvd hpos hd)).trans
    (Nat.le_mul_of_pos_left _ hm)

private lemma sp_power {p R : ℕ} (hp : p.Prime) (h : R + 1 ≤ p) (k : ℕ) :
    R * sigma 1 (p^k) ≤ (R+1) * p^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have hl := Nat.mul_le_mul_right (p^k) h
    nlinarith only [hl, ih]

private lemma sp_prod (T : Finset ℕ) (f : ℕ → ℕ) (R : ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ R+1 ≤ p) :
    R^T.card * (∏ p ∈ T, sigma 1 (p^f p)) ≤ (R+1)^T.card * (∏ p ∈ T, p^f p) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => sp_power (h p hp).1 (h p hp).2 (f p))

private lemma cutoff (h : Valid S f e r A B) (q : ℕ) (hq : 1 < q) (hl : ∀ p ∈ S, q ≤ p) :
    B*q^r < limit ∧ B*(q-1)^r < A*q^r := by
  have hx : q^r ≤ X S f := by
    rw [← h.hc,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      (hl p hp).trans (Nat.le_self_pow (h.hf p hp).ne' p))
  refine ⟨(Nat.mul_le_mul_left _ hx).trans_lt h.hn,?_⟩
  have hs := sp_prod S f (q-1) (fun p hp => ⟨(h.hp p hp).1,by have := hl p hp; omega⟩)
  rw [h.hc,Nat.sub_add_cancel (by omega : 1 ≤ q)] at hs
  change (q-1)^r*Y S f ≤ q^r*X S f at hs
  have hh : B*X S f < A*Y S f := by rw [h.heq]; exact Nat.lt_add_of_pos_right h.he
  apply Nat.lt_of_mul_lt_mul_right (a:=X S f)
  calc
    _ = (q-1)^r*(B*X S f) := by ring
    _ < (q-1)^r*(A*Y S f) := Nat.mul_lt_mul_of_pos_left hh (pow_pos (by omega) _)
    _ = A*((q-1)^r*Y S f) := by ring
    _ ≤ A*(q^r*X S f) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

private def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, t+1 => geom q t + q^(t+1)

private lemma geom_eq {q : ℕ} (hq : q.Prime) (t : ℕ) : geom q t = sigma 1 (q^t) := by
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [geom,sum_range_succ,ih]

private def rough (q : ℕ) : Bool := Nat.gcd q 11992411764462614086353260819346129198105 == 1

private lemma rough_prime (p : ℕ) (hp : p.Prime) (hl : 107 ≤ p) : rough p = true := by
  let F : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
  have hs : ∀ r ∈ F, 0 < r ∧ r < 107 := by unfold F;decide
  unfold rough
  apply beq_iff_eq.mpr
  rw [show 11992411764462614086353260819346129198105 = F.prod by unfold F;decide]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro r hr
  exact hp.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt ((hs r hr).2.trans_le hl)) (Nat.le_of_dvd (hs r hr).1 hd))

def scan (stop next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    if stop q then true
    else if !rough q || next q then scan stop next fuel (q+2)
    else false

private lemma scan_false (stop next : ℕ → Bool) (p : ℕ) (hp : p.Prime) (hl : 107 ≤ p)
    (hs : ∀ q, 1 < q → q ≤ p → stop q = false) (hn : next p = false)
    (fuel q : ℕ) (hq : q ≤ p) (ho : Odd q) (hm : 1 < q) : scan stop next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [scan,hs q hm hq,if_neg (by decide : ¬ false = true)]
    by_cases he : q = p
    · simp [he,hn,rough_prime p hp hl]
    obtain ⟨k,hk⟩ := ho
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) ⟨k+1,by omega⟩ (by omega)
    · rfl

private def stopAt (r A B q : ℕ) := decide (limit ≤ B*q^r) || decide (A*q^r ≤ B*(q-1)^r)

private lemma Valid.stop (h : Valid S f e r A B) (q : ℕ) (hq : 1 < q) (hl : ∀ p ∈ S, q ≤ p) :
    stopAt r A B q = false := by
  obtain ⟨h1,h2⟩ := cutoff h q hq hl
  exact Bool.or_eq_false_iff.mpr
    ⟨decide_eq_false (not_le_of_gt h1),decide_eq_false (not_le_of_gt h2)⟩

private def finish (A B q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    let u := A*geom q t
    let v := B*q^t
    if limit ≤ v then true
    else if v < u ∧ u ≤ v+1574 then false else finish A B q fuel (t+1)

private lemma finish_false (hq : p.Prime) (he : 0 < e) (he' : e ≤ 1574) (t : ℕ)
    (hn : B*p^t < limit) (heq : A*sigma 1 (p^t) = B*p^t+e)
    (fuel i : ℕ) (hi : i ≤ t) : finish A B p fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have hn' := (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hi)).trans_lt hn
    rw [finish]
    rw [if_neg (not_le_of_gt hn')]
    split
    · rfl
    next hu =>
      apply ih
      by_contra! hm
      rw [show i = t by omega,geom_eq hq] at hu
      omega

private def leaf (A B l : ℕ) :=
  let d := B-A
  let u := max l ((A-1574)/d)
  if limit ≤ B*u^2 ∧ 1574 ≤ (A-1)%d then true
  else scan (stopAt 1 A B) (fun p => finish A B p 20 1) 280 (2*(u/2)+1)

private lemma leaf_false (h : Valid S f e 1 A B) (he : e ≤ 1574) (l : ℕ) (hl : 107 ≤ l)
    (hlo : ∀ q ∈ S, l ≤ q) : leaf A B l = false := by
  obtain ⟨q,hS⟩ := card_eq_one.mp h.hc
  have hq : q ∈ S := by simp [hS]
  have hp := (h.hp q hq).1
  have h13 := hl.trans (hlo q hq)
  have hf := h.hf q hq
  have hd := h.bare (by decide)
  have hpos := h.he
  have hn := h.hn
  have heq := h.heq
  simp only [X,Y,hS,prod_singleton] at hn heq
  let d := B-A
  let u := max l ((A-1574)/d)
  have hd' : d+A = B := Nat.sub_add_cancel hd.le
  have hu : u ≤ q := by
    refine max_le (hlo q hq) (Nat.div_le_of_le_mul ?_)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    rw [ht,sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have hg : q^t ≤ ∑ i ∈ range (t+1), q^i :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
    have hy : A*q^t ≤ d*q*q^t+1574*q^t := by
      have hh : A*(∑ i ∈ range (t+1), q^i) = d*q*q^t+e := by
        rw [← hd',add_mul,mul_add,pow_succ'] at heq
        rw [mul_assoc]
        omega
      have hx := Nat.mul_le_mul_left A hg
      have hy := he.trans (Nat.le_mul_of_pos_right 1574 (pow_pos hp.pos t))
      omega
    have hh : A ≤ d*q+1574 := Nat.le_of_mul_le_mul_right (by rwa [add_mul]) (pow_pos hp.pos t)
    omega
  unfold leaf
  dsimp only
  split
  next ht =>
    have ht1 : f q = 1 := by
      by_contra h0
      have hw := (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right hp.pos (show 2 ≤ f q by omega))
      exact (not_le_of_gt hn) (ht.1.trans (Nat.mul_le_mul_left B hw))
    rw [ht1,sigma_one_apply_prime_pow hp,← hd'] at heq
    simp only [sum_range_succ,sum_range_zero,pow_one,pow_zero,zero_add,mul_add,mul_one,add_mul] at heq
    have hm : A-1 = (e-1)+d*q := by omega
    have hh : (A-1)%d < 1574 := by
      rw [hm,Nat.add_mul_mod_self_left]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    exact False.elim ((not_le_of_gt hh) ht.2)
  have ho := hp.odd_of_ne_two (by omega)
  refine scan_false _ _ q hp h13 ?_ ?_ _ _ ?_ ?_ ?_
  · intro x hx hxq
    exact h.stop x hx (by intro i hi; rw [hS,mem_singleton] at hi; rwa [hi])
  · exact finish_false hp hpos he _ hn heq _ _ hf
  · change 2*(u/2)+1 ≤ q
    obtain ⟨k,hk⟩ := ho
    omega
  · exact ⟨_,rfl⟩
  · change 1 < 2*(u/2)+1
    have : l ≤ u := le_max_left _ _
    omega

private def powers (r A B p : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    let x := p^t
    let a := A*geom p t
    let b := B*x
    if limit ≤ b*p^r ∨ b ≤ a then true
    else if next a b x then powers r A B p next fuel (t+1)
    else false

-- The divisor obtained by appending just p is still deficient.
private lemma start_bound (h : Valid S f e (r+2) A B) (hp : p ∈ S) :
    A/(B-A)+1 ≤ p := by
  have hl := h.bare (by omega)
  have hh := (h.peel hp).bare (by omega)
  have hpr := (h.hp p hp).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (h.hf p hp).ne'
  rw [hk,sigma_one_apply_prime_pow hpr,sum_range_succ,pow_succ] at hh
  have ht : p^k ≤ ∑ i ∈ range (k+1), p^i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))
  have hu : A*(p+1) < B*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^k)
    calc
      _ = A*(p^k+p^k*p) := by ring
      _ ≤ A*((∑ i ∈ range (k+1), p^i)+p^k*p) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ht _)
      _ < B*(p^k*p) := hh
      _ = _ := by ring
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B-A)).mpr
  rw [Nat.mul_sub,mul_comm p, mul_comm p]
  rw [mul_add,mul_one] at hu
  omega

private def beginAt (A B l : ℕ) : ℕ := 2*(max l (A/(B-A)+1)/2)+1

private lemma begin_ok (h : Valid S f e (r+2) A B) (l : ℕ) (hl : 107 ≤ l)
    (hs : ∀ q ∈ S, l ≤ q) : 107 ≤ beginAt A B l ∧ ∀ q ∈ S, beginAt A B l ≤ q := by
  unfold beginAt
  constructor
  · omega
  intro q hq
  have hv := hs q hq
  have hu := start_bound h hq
  obtain ⟨k,hk⟩ := (h.hp q hq).1.odd_of_ne_two (by omega)
  omega

private lemma grow_stop (h : Valid S f e (r+1) A B) (l : ℕ) (hl : 107 ≤ l)
    (hlo : ∀ p ∈ S, l ≤ p) (hm : 1 < m)
    (hc : limit ≤ B*m*l^(r+1)) (hs : stopAt (r+1) A B m = true) : Grow S f m := by
  intro T hT _ p hp hmin
  obtain ⟨hpm,hpt⟩ := mem_sdiff.mp hp
  by_cases ht : T = ∅
  · simp only [ht,X,prod_empty,mul_one]
    by_contra! hmp
    have hh := h.stop m hm (fun q hq => hmp.le.trans (hmin q (by simp [ht,hq])))
    exact Bool.false_ne_true (hh.symm.trans hs)
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr ht
  have hlT : l ≤ X T f := by
    have hd : q ∣ X T f := (dvd_pow_self _ (h.hf q (hT hq)).ne').trans
      (dvd_prod_of_mem (fun t => t^f t) hq)
    have hx : 0 < X T f := prod_pos (fun i hi => pow_pos (h.hp i (hT hi)).1.pos _)
    exact (hlo q (hT hq)).trans (Nat.le_of_dvd hx hd)
  have hh := (cutoff (h.peel hpm) l (by omega)
    (fun x hx => hlo x (mem_of_mem_erase hx))).1
  have hq' : B*p^f p*l^r < B*m*l^(r+1) := hh.trans_le hc
  rw [pow_succ',← mul_assoc] at hq'
  have hlt : p^f p < m*l := Nat.lt_of_mul_lt_mul_left (a:=B) (by
    rw [← mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hq')
  exact (Nat.le_self_pow (h.hf p hpm).ne' p).trans (hlt.le.trans (Nat.mul_le_mul_left _ hlT))

private def audit (z : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, B, m, l =>
    decide (limit ≤ B*m ∨ A ≤ (B-A)*m) &&
      (decide (z = false ∨ 1574 < Nat.gcd A B) || leaf A B l)
  | j+1, A, B, m, l =>
    if z = false ∧ j = 0 ∧ 1 < m ∧ stopAt 2 A B m = true then true
    else if (z = false ∨ 1574 < Nat.gcd A B) ∧ 1 < m ∧
        limit ≤ B*m*(beginAt A B l)^(j+2) ∧ stopAt (j+2) A B m = true then true
    else scan (stopAt (j+2) A B) (fun p =>
      decide (j+2 ≤ 3 → p ≤ m) &&
      powers (j+1) A B p (fun a b x => audit z j a b (m*x) (p+2)) 20 1) 4000 (beginAt A B l)

private lemma powers_ok (h : Valid S f e (r+1) A B) (hr : 0 < r)
    (hp : p ∈ S) (hl : ∀ q ∈ S, p ≤ q)
    (next : ℕ → ℕ → ℕ → Bool) (fuel i : ℕ) (hi : i ≤ f p)
    (hc : powers r A B p next fuel i = true) :
    next (A*sigma 1 (p^f p)) (B*p^f p) (p^f p) = true := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ fuel ih =>
    have hpr := (h.hp p hp).1
    have hh := h.peel hp
    have hn := (cutoff hh p hpr.one_lt (fun q hq => hl q (mem_of_mem_erase hq))).1
    have hn' := (Nat.mul_le_mul_right (p^r) (Nat.mul_le_mul_left B
      (Nat.pow_le_pow_right hpr.pos hi))).trans_lt hn
    have hd : A*geom p i < B*p^i := by
      let t := f p-i
      have ht : f p = i+t := by unfold t;omega
      have hg : sigma 1 (p^i)*p^t ≤ sigma 1 (p^f p) := by
        rw [ht,sigma_one_apply_prime_pow hpr,sigma_one_apply_prime_pow hpr,sum_mul]
        simp_rw [← pow_add]
        rw [show i+t+1 = t+(i+1) by omega, sum_range_add (fun j => p^j) t (i+1)]
        simp_rw [add_comm _ t]
        exact Nat.le_add_left _ _
      rw [geom_eq hpr]
      apply Nat.lt_of_mul_lt_mul_right (a:=p^t)
      rw [mul_assoc,mul_assoc,← pow_add,← ht]
      exact (Nat.mul_le_mul_left _ hg).trans_lt (hh.bare hr)
    rw [powers] at hc
    rw [if_neg (not_or.mpr ⟨not_le_of_gt hn',not_le_of_gt hd⟩)] at hc
    split at hc
    next hnext =>
      by_cases he : i = f p
      · rwa [he,geom_eq hpr] at hnext
      exact ih _ (by omega) hc
    contradiction

private lemma grow_small (h : Valid S f e r A B) (hl : ∀ p ∈ S, p ≤ m) : Grow S f m := by
  intro T hT _ p hp _
  exact (hl p (mem_sdiff.mp hp).1).trans (Nat.le_mul_of_pos_right _
    (prod_pos (fun q hq => pow_pos (h.hp q (hT hq)).1.pos _)))

private lemma grow_limit (h : Valid S f e r A B) (hl : limit ≤ B*m) : Grow S f m := by
  apply grow_small h
  intro p hp
  have hd : p ∣ X S f := (dvd_pow_self _ (h.hf p hp).ne').trans
    (dvd_prod_of_mem (fun q => q^f q) hp)
  have hx : 0 < X S f := prod_pos (fun q hq => pow_pos (h.hp q hq).1.pos _)
  exact (Nat.le_of_dvd hx hd).trans (Nat.lt_of_mul_lt_mul_left (h.hn.trans_le hl)).le

-- Once the first of two final primes fits, the other does too.
-- The difference of the coefficients is a positive multiple of six.
private lemma pair (h : Valid S f e 2 A B) (hm : 1 < m) (ha : 6 ∣ A)
    (hb : B = 6*m) (hs : stopAt 2 A B m = true) : Grow S f m := by
  have hn : S.Nonempty := card_pos.mp (by rw [h.hc];decide)
  let p := S.min' hn
  have hp : p ∈ S := S.min'_mem hn
  have hl (q : ℕ) (hq : q ∈ S) : p ≤ q := S.min'_le _ hq
  have hpm : p ≤ m := by
    by_contra! hx
    have hh := h.stop m hm (fun q hq => hx.le.trans (hl q hq))
    exact Bool.false_ne_true (hh.symm.trans hs)
  have ht := h.peel hp
  refine grow_cons h (by omega : 0 < m) hp hl (fun _ => hpm) (grow_small ht ?_)
  intro q hq
  have hh := (cutoff ht q (h.hp q (mem_of_mem_erase hq)).1.one_lt (by
    intro i hi
    obtain ⟨x,hx⟩ := card_eq_one.mp ht.hc
    rw [hx,mem_singleton] at hq hi
    omega)).2
  simp only [pow_one] at hh
  let v := m*p^f p
  have hw : B*p^f p = 6*v := by rw [hb,mul_assoc]
  have hd := ht.bare (by decide)
  rw [hw] at hd hh
  have hu : A*sigma 1 (p^f p)+6 ≤ 6*v := by
    have := dvd_mul_of_dvd_left ha (sigma 1 (p^f p))
    omega
  have hx := Nat.mul_le_mul_right q hu
  rw [mul_comm (6*v),Nat.sub_mul] at hh
  rw [add_mul] at hx
  change q ≤ v
  rw [mul_comm q (6*v)] at hh
  omega

set_option maxHeartbeats 1000000 in
private lemma audit_ok (z : Bool) (j A B m l : ℕ) (S : Finset ℕ) (h : Valid S f e (j+1) A B)
    (hm : 0 < m) (hl : 107 ≤ l) (hlo : ∀ p ∈ S, l ≤ p)
    (hsafe : z = false → 6 ∣ A ∧ B = 6*m) (ht : audit z j A B m l = true) : (z = true → 1574 < e) ∧ Grow S f m := by
  induction j generalizing S A B m l with
  | zero =>
    have hd := h.bare (by omega)
    rw [audit] at ht
    obtain ⟨hh,hg⟩ := Bool.and_eq_true_iff.mp ht
    refine ⟨?_,?_⟩
    · intro hz
      by_contra! he
      rw [leaf_false h he l hl hlo, Bool.or_false] at hg
      have hh := of_decide_eq_true hg
      exact (not_le_of_gt (hh.resolve_left (by simp [hz]))) (h.gcd.trans he)
    rcases of_decide_eq_true hh with hu | hu
    · exact grow_limit h hu
    apply grow_small h
    obtain ⟨q,hS⟩ := card_eq_one.mp h.hc
    have hq : q ∈ S := by simp [hS]
    have hq1 := (h.hp q hq).1.one_lt
    have hh := (cutoff h q hq1 (by intro p hp;rw [hS,mem_singleton] at hp;omega)).2
    simp only [zero_add,pow_one] at hh
    intro p hp
    rw [hS,mem_singleton] at hp
    subst p
    by_contra! hm'
    apply (not_le_of_gt hh)
    calc
      _ = A*(q-1)+A := by rw [← mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ ≤ A*(q-1)+(B-A)*(q-1) := Nat.add_le_add_left (hu.trans
        (Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by rw [← add_mul,Nat.add_sub_of_le hd.le]
  | succ j ih =>
    rw [audit] at ht
    obtain ⟨hl',hb⟩ := begin_ok h l hl hlo
    split at ht
    next hz =>
      obtain ⟨hz,rfl,hm1,hs⟩ := hz
      exact ⟨by simp [hz],pair h hm1 (hsafe hz).1 (hsafe hz).2 hs⟩
    split at ht
    next hz =>
      refine ⟨?_,grow_stop h _ hl' hb hz.2.1 hz.2.2.1 hz.2.2.2⟩
      intro hz'
      exact (hz.1.resolve_left (by simp [hz'])).trans_le h.gcd
    have hne : S.Nonempty := card_pos.mp (by have := h.hc; omega)
    let p := S.min' hne
    have hp : p ∈ S := S.min'_mem hne
    have hpr := (h.hp p hp).1
    have hp13 := hl.trans (hlo p hp)
    have hmin : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
    let next := fun x : ℕ =>
      decide (j+2 ≤ 3 → x ≤ m) &&
        powers (j+1) A B x (fun a b y => audit z j a b (m*y) (x+2)) 20 1
    have hnext : next p = true := by
      apply Bool.eq_true_of_not_eq_false
      intro hh
      have hz := scan_false (stopAt (j+2) A B) next p hpr hp13
        (fun x hx hx' => h.stop x hx (fun q hq => hx'.trans (hmin q hq))) hh
        4000 (beginAt A B l) (hb p hp) ⟨_,rfl⟩ (by omega)
      exact Bool.false_ne_true (hz.symm.trans ht)
    obtain ⟨hbound,hpow⟩ := Bool.and_eq_true_iff.mp hnext
    have htest := powers_ok h (by omega) hp hmin _ _ _ (h.hf p hp) hpow
    have hh := h.peel hp
    have hop := hpr.odd_of_ne_two (by omega)
    have hstep (q : ℕ) (hq : q ∈ S.erase p) : p+2 ≤ q := by
      obtain ⟨hne',hm'⟩ := mem_erase.mp hq
      obtain ⟨v,hv⟩ := hop
      obtain ⟨w,hw⟩ := (h.hp q hm').1.odd_of_ne_two (by have := hmin q hm';omega)
      have := hmin q hm'
      omega
    have hnext' (hz : z = false) : 6 ∣ A*sigma 1 (p^f p) ∧ B*p^f p = 6*(m*p^f p) := by
      obtain ⟨ha,hb'⟩ := hsafe hz
      exact ⟨dvd_mul_of_dvd_left ha _,by rw [hb',mul_assoc]⟩
    obtain ⟨he,hg⟩ := ih _ _ _ _ _ hh (Nat.mul_pos hm (pow_pos hpr.pos _))
      (by omega : 107 ≤ p+2) hstep hnext' htest
    exact ⟨he,grow_cons h hm hp hmin (of_decide_eq_true hbound) hg⟩

private def earlier : List ℕ := [107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307]
private def later : List ℕ := [311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419]
private def nexts : List ℕ := [313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467]
private def base (p : ℕ) := if p < 311 then 105 else 5

private def cert (p k : ℕ) :=
  if limit ≤ 630*p^k*p^3 then true else
    audit (decide (311 ≤ p)) 2 (624*geom p k) (630*p^k) (base p*p^k) (p+2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma earlyRows : ∀ p ∈ earlier, ∀ i : Fin 7, 0 < i.val → cert p i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row311 : ∀ i : Fin 7, 0 < i.val → cert 311 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row313 : ∀ i : Fin 7, 0 < i.val → cert 313 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row317 : ∀ i : Fin 7, 0 < i.val → cert 317 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row331 : ∀ i : Fin 7, 0 < i.val → cert 331 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row337 : ∀ i : Fin 7, 0 < i.val → cert 337 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row347 : ∀ i : Fin 7, 0 < i.val → cert 347 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row349 : ∀ i : Fin 7, 0 < i.val → cert 349 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row353 : ∀ i : Fin 7, 0 < i.val → cert 353 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row359 : ∀ i : Fin 7, 0 < i.val → cert 359 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row367 : ∀ i : Fin 7, 0 < i.val → cert 367 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row373 : ∀ i : Fin 7, 0 < i.val → cert 373 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row379 : ∀ i : Fin 7, 0 < i.val → cert 379 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row383 : ∀ i : Fin 7, 0 < i.val → cert 383 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row389 : ∀ i : Fin 7, 0 < i.val → cert 389 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row397 : ∀ i : Fin 7, 0 < i.val → cert 397 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row401 : ∀ i : Fin 7, 0 < i.val → cert 401 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row409 : ∀ i : Fin 7, 0 < i.val → cert 409 i.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
private lemma row419 : ∀ i : Fin 7, 0 < i.val → cert 419 i.val = true := by decide +kernel

private lemma all_rows : ∀ p ∈ earlier ++ later, ∀ i : Fin 7, 0 < i.val → cert p i.val = true := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact earlyRows p hp
  simp only [later,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row311
  · exact row313
  · exact row317
  · exact row331
  · exact row337
  · exact row347
  · exact row349
  · exact row353
  · exact row359
  · exact row367
  · exact row373
  · exact row379
  · exact row383
  · exact row389
  · exact row397
  · exact row401
  · exact row409
  · exact row419

private lemma bounds (h : Valid S f e 4 624 630) (p : ℕ) (hp : p ∈ S)
    (hl : ∀ q ∈ S, p ≤ q) : 107 ≤ p ∧ p < 420 := by
  constructor
  · by_contra! hu
    have ht : ∀ i : Fin 107, i.val.Prime → 624/(630-624)+1 ≤ i.val → False := by decide
    exact ht ⟨p,hu⟩ (h.hp p hp).1 (start_bound h hp)
  by_contra! hu
  have hh := (cutoff h 420 (by decide) (fun q hq => hu.trans (hl q hq))).2
  exact (not_lt_of_ge (by decide : 624*420^4 ≤ 630*(420-1)^4)) hh

private lemma certify (h : Valid S f e 4 624 630) (p : ℕ) (hp : p ∈ S)
    (hl : ∀ q ∈ S, p ≤ q) : (311 ≤ p → 1574 < e) ∧ Grow S f (base p) := by
  obtain ⟨hp0,hp1⟩ := bounds h p hp hl
  have hpr := (h.hp p hp).1
  have hpo := hpr.odd_of_ne_two (by omega)
  have hq (q : ℕ) (hq : q ∈ S.erase p) : p+2 ≤ q := by
    obtain ⟨hne,hqm⟩ := mem_erase.mp hq
    have hle := hl q hqm
    obtain ⟨i,hi⟩ := hpo
    obtain ⟨j,hj⟩ := (h.hp q hqm).1.odd_of_ne_two (by omega)
    omega
  have hh := h.peel hp
  have hn := (cutoff hh p hpr.one_lt (fun q hq' => hl q (mem_of_mem_erase hq'))).1
  have hk : f p < 7 := by
    by_contra! hu
    have ht : 630*107^7*107^3 ≤ 630*p^f p*p^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp0 7).trans
        (Nat.pow_le_pow_right hpr.pos hu))) (Nat.pow_le_pow_left hp0 3)
    exact (not_lt_of_ge (by decide : limit ≤ 630*107^7*107^3)) (ht.trans_lt hn)
  have ht : ∀ i : Fin 420, i.val.Prime → 107 ≤ i.val → i.val ∈ earlier ++ later := by decide +kernel
  have hr := all_rows p (ht ⟨p,hp1⟩ hpr hp0) ⟨f p,hk⟩ (h.hf p hp)
  change cert p (f p) = true at hr
  rw [cert,if_neg (not_le_of_gt hn),geom_eq hpr] at hr
  have hm : 0 < base p := by unfold base;split <;> decide
  have hsafe (hz : decide (311 ≤ p) = false) :
      6 ∣ 624*sigma 1 (p^f p) ∧ 630*p^f p = 6*(base p*p^f p) := by
    have hlt := lt_of_not_ge (of_decide_eq_false hz)
    refine ⟨dvd_mul_of_dvd_left (by decide : 6 ∣ 624) _,?_⟩
    rw [base,if_pos hlt,← mul_assoc,show 6*105 = 630 by decide]
  obtain ⟨he,hg⟩ := audit_ok _ 2 _ _ (base p*p^f p) (p+2) _ hh
    (Nat.mul_pos hm (pow_pos hpr.pos _)) (by omega) hq hsafe hr
  exact ⟨fun h' => he (decide_eq_true h'),grow_cons h hm hp hl (by omega) hg⟩

-- Subset-mask certificates adapted from Erdos470 odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- Add one more p-adic layer. A divisor from the new layer is
-- divisible by p^(a+1), which no divisor from a previous layer is.
private lemma join {M p a x y : ℕ} (hp : 0 < p) (hf : ¬ p ∣ M)
    (hx : Rep (M*p^a) x) (hy : Rep M y) :
    Rep (M*p^(a+1)) (x + p^(a+1)*y) := by
  obtain ⟨t,ht,st⟩ := hx
  obtain ⟨u,hu,su⟩ := hy
  have hdis : Disjoint t (u.image (p^(a+1)*·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
    have hh := (dvd_mul_right (p^(a+1)) v).trans (ht _ hd)
    rw [pow_succ,mul_comm M] at hh
    exact hf (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) hh)
  refine ⟨t ∪ u.image (p^(a+1)*·),?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · rw [pow_succ,← mul_assoc]
      exact (ht d hd).trans (dvd_mul_right _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm M]
    exact Nat.mul_dvd_mul_left _ (hu _ hv)
  · rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
        (pow_pos hp (a+1)) h), ← mul_sum, st, su]

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private def Near (m c δ : ℕ) : Prop := ∀ i ≤ c, ∃ j ≤ i, i < j+δ ∧ Rep m j

private structure Dense (m c L D : ℕ) : Prop where
  near : Near m c D
  high : ∀ i ≤ c, L ≤ i → Rep m i

variable {L D : ℕ}

private def spread (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread m k ||| (m <<< k)

private lemma spread_hit {m i δ : ℕ} (h : (spread m δ).testBit i = true) :
    ∃ j ≤ i, i < j+δ ∧ m.testBit j = true := by
  induction δ with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,hj,hk,ht⟩ := ih h
      exact ⟨j,hj,by omega,ht⟩
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨i-k,by omega,by omega,h.2⟩

private def fullMask (m c : ℕ) : Prop :=
  m &&& ((1 <<< (c+1))-1) = (1 <<< (c+1))-1

private instance (m c : ℕ) : Decidable (fullMask m c) := by unfold fullMask; infer_instance

private lemma mask_hit {m i c : ℕ} (h : fullMask m c) (hi : i ≤ c) : m.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,
    Nat.lt_succ_of_le hi] using ht

private def nearOK (m c δ : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ fullMask (spread (subsetMask l) δ) c

private instance (m c δ : ℕ) (l : List ℕ) : Decidable (nearOK m c δ l) := by
  unfold nearOK
  infer_instance

private def denseOK (m c L D : ℕ) (l : List ℕ) : Prop :=
  nearOK m c D l ∧
  fullMask (subsetMask l ||| ((1 <<< L)-1)) c

set_option synthInstance.maxSize 16384 in
private instance (m c L D : ℕ) (l : List ℕ) : Decidable (denseOK m c L D l) := by
  unfold denseOK
  infer_instance

private lemma of_near {m c δ : ℕ} {l : List ℕ} (h : nearOK m c δ l) : Near m c δ := by
  intro i hi
  obtain ⟨j,hj,hδ,ht⟩ := spread_hit (mask_hit h.2.2 hi)
  exact ⟨j,hj,hδ,from_bits h.1 h.2.1 ht⟩

private lemma of_dense {m c : ℕ} {l : List ℕ} (h : denseOK m c L D l) : Dense m c L D := by
  obtain ⟨hn,hh⟩ := h
  refine ⟨of_near hn,?_⟩
  · intro i hi hi'
    have ht := mask_hit hh hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hi'),Bool.or_false] at ht
    exact from_bits hn.1 hn.2.1 ht

private lemma scale {m j X : ℕ} (hx : 0 < X) (hr : Rep m j) : Rep (m*X) (X*j) := by
  obtain ⟨t,ht,hs⟩ := hr
  refine ⟨t.image (X*·),?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm m]
    exact Nat.mul_dvd_mul_left X (ht v hv)
  · rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hx h),← mul_sum,hs]

-- Add one p-adic layer at a time. The new layer represents X*p^(a+1)
-- times a near sum, leaving a remainder in the old dense interval.
private lemma raise_to {m c X p a b δ : ℕ}
    (hn : Near m c δ) (hx : 0 < X) (hp : 0 < p) (hcop : ¬ p ∣ m*X)
    (hb : δ*p+L ≤ c) (hd : Dense (m*X*p^a) (c*X*p^a) L D) (hab : a ≤ b) :
    Dense (m*X*p^b) (c*X*p^b) L D := by
  induction b, hab using Nat.le_induction with
  | base => exact hd
  | succ k _ ih =>
    let w := X*p^(k+1)
    have hw : 0 < w := Nat.mul_pos hx (pow_pos hp _)
    have hcap : δ*w+L ≤ c*X*p^k := by
      have hl : 1 ≤ X*p^k := Nat.mul_pos hx (pow_pos hp _)
      calc
        _ ≤ δ*w+L*(X*p^k) := Nat.add_le_add_left (Nat.le_mul_of_pos_right L hl) _
        _ = (δ*p+L)*(X*p^k) := by unfold w; ring
        _ ≤ c*(X*p^k) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    have hmon {i : ℕ} (h : Rep (m*X*p^k) i) : Rep (m*X*p^(k+1)) i := by
      obtain ⟨t,ht,hs⟩ := h
      have hu := Nat.mul_dvd_mul_left (m*X) (pow_dvd_pow p (Nat.le_succ k))
      exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
    have high (i : ℕ) (hi : i ≤ c*X*p^(k+1)) (hl : L ≤ i) :
        Rep (m*X*p^(k+1)) i := by
      have hq : (i-L)/w ≤ c := by
        rw [mul_assoc] at hi
        exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hw])
      obtain ⟨j,hj,hj',hr⟩ := hn _ hq
      have hjw : j*w ≤ i-L := (Nat.le_div_iff_mul_le hw).mp hj
      have hu : i - j*w ≤ c*X*p^k := by
        have ht : i-L < ((i-L)/w+1)*w := by
          have he := Nat.mod_add_div (i-L) w
          have hm := Nat.mod_lt (i-L) hw
          rw [add_mul,one_mul,mul_comm ((i-L)/w)]
          omega
        have hh := ht.trans_le (Nat.mul_le_mul_right w hj')
        rw [add_mul] at hh
        omega
      have hh := join hp hcop (ih.high _ hu (by omega)) (scale hx hr)
      rw [show i-j*w + p^(k+1)*(X*j) = i by
        rw [show p^(k+1)*(X*j) = j*w by unfold w; ring]; omega] at hh
      exact hh
    refine ⟨?_,high⟩
    intro i hi
    by_cases h : L ≤ i
    · exact ⟨i,le_rfl,by have := ih.near 0 (Nat.zero_le _);obtain ⟨_,_,_,_⟩ := this;omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

-- Once the other divisors supply every residue modulo p, a
-- higher p-power needs just one small correction. All the other
-- terms are multiplied by p, so they cannot overlap the correction.
private def Residues (m p : ℕ) := ∀ x < p, ∃ j ≤ 3000, j%p = x ∧ Rep m j

private lemma repeat_prime {m p n c : ℕ} (hd : Dense n c L D) (hm : m ∣ n) (hp : 0 < p)
    (hc : 3000 + p*L ≤ c) (hc' : ¬ p ∣ m) (hr : Residues m p) (k : ℕ) :
    Dense (n*p^k) (c*p^k) L D := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    have hmon {i : ℕ} (h : Rep (n*p^k) i) : Rep (n*p^k*p) i := by
      obtain ⟨t,ht,hs⟩ := h
      exact ⟨t,fun d h => (ht d h).trans (dvd_mul_right _ _),hs⟩
    have hlp := Nat.le_mul_of_pos_left L hp
    have hcap : c ≤ c*p^k := Nat.le_mul_of_pos_right c (pow_pos hp k)
    have high (i : ℕ) (hi : i ≤ c*p^k*p) (hl : L ≤ i) : Rep (n*p^k*p) i := by
      by_cases hu : i ≤ c*p^k
      · exact hmon (ih.high i hu hl)
      obtain ⟨j,hj,hmod,hj'⟩ := hr _ (Nat.mod_lt i hp)
      have hdiv : p ∣ i-j := (Nat.modEq_iff_dvd' (by omega : j ≤ i)).mp hmod
      obtain ⟨x,hx⟩ := hdiv
      have hlow : L ≤ x := Nat.le_of_mul_le_mul_left (by omega) hp
      have hup : x ≤ c*p^k := by
        rw [mul_comm] at hi
        exact Nat.le_of_mul_le_mul_left (by omega) hp
      obtain ⟨s,hs,hsum⟩ := hj'
      obtain ⟨t,ht,htsum⟩ := ih.high x hup hlow
      have hdis : Disjoint s (t.image (p*·)) := by
        refine disjoint_left.mpr ?_
        intro d hd hd'
        obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
        exact hc' ((dvd_mul_right p v).trans (hs _ hd))
      refine ⟨s ∪ t.image (p*·),?_,?_⟩
      · intro d hd
        rcases mem_union.mp hd with hd | hd
        · exact ((hs _ hd).trans hm).trans ((dvd_mul_right n _).trans (dvd_mul_right _ _))
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
        rw [mul_comm (n*p^k)]
        exact Nat.mul_dvd_mul_left _ (ht _ hv)
      rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
        ← mul_sum,hsum,htsum]
      omega
    refine ⟨?_,high⟩
    intro i hi
    by_cases h : L ≤ i
    · exact ⟨i,le_rfl,by have := ih.near 0 (Nat.zero_le _);obtain ⟨_,_,_,_⟩ := this;omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

private lemma extend {B C G : ℕ} (hc : ∀ x : ℕ, 107 ≤ x → D*(G*x)+L ≤ C*x)
     (hB : ∀ p : ℕ, p.Prime → 107 ≤ p → p.Coprime B)
    (S : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 107 ≤ p)
    (hf : ∀ p ∈ S, 0 < f p) (P : Finset ℕ) (hne : 1 ≤ P.card) (hP : P ⊆ S)
    (hseed : Dense (B*X P f) (C*X P f) L D)
    (hg : ∀ T ⊆ S, P ⊆ T → ∀ q ∈ S \ T, (∀ r ∈ S \ T, q ≤ r) → q ≤ G*X T f) :
    Dense (B*X S f) (C*X S f) L D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : (S \ P).Nonempty
    · let p := (S \ P).max' hs
      have hm' : p ∈ S \ P := (S \ P).max'_mem hs
      have hm : p ∈ S := (mem_sdiff.mp hm').1
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have he : p^f p * X T f = X S f := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpT : P ⊆ T := by
        intro x hx
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hm').2 (h ▸ hx),hP hx⟩
      have hh : Dense (B*X T f) (C*X T f) L D := by
        refine ih T (erase_ssubset hm) (fun r hr => hp r (hT hr)) (fun r hr => hf r (hT hr)) hpT ?_
        intro U hu hpu q hq hl
        obtain ⟨hqm,hqu⟩ := mem_sdiff.mp hq
        apply hg U (hu.trans hT) hpu q (mem_sdiff.mpr ⟨hT hqm,hqu⟩)
        intro r hr
        by_cases hrp : r = p
        · rw [hrp]
          exact (S \ P).le_max' q (mem_sdiff.mpr ⟨hT hqm,fun h => hqu (hpu h)⟩)
        obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
        exact hl r (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hrp,hr⟩,hn⟩)
      have hstep : p ≤ G*X T f := by
        apply hg T hT hpT p (mem_sdiff.mpr ⟨hm,notMem_erase _ _⟩)
        intro q hq
        obtain ⟨hqm,hn⟩ := mem_sdiff.mp hq
        by_contra! hl
        exact hn (mem_erase.mpr ⟨hl.ne,hqm⟩)
      have hx : 107 ≤ X T f := by
        have hl := hne.trans (card_le_card hpT)
        apply le_trans (by decide : 107 ≤ 107^1)
        apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 107) hl)
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq =>
          (hp q (hT hq)).2.trans (Nat.le_self_pow (hf q (hT hq)).ne' _))
      have hcop : p.Coprime (B*X T f) := by
        apply Nat.Coprime.mul_right (hB p hpr (hp p hm).2)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hcop' : ¬ p ∣ B*X T f*1 := by rw [mul_one]; exact hpr.coprime_iff_not_dvd.mp hcop
      have hs' : Dense (B*X T f*1*p^0) (C*X T f*1*p^0) L D := by simpa using hh
      have he' := raise_to hh.near (by decide : 0 < 1) hpr.pos hcop' (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left D hstep) _) (hc _ hx)) hs' (Nat.zero_le (f p))
      simpa only [mul_one,mul_assoc] using he'
    · have he : S = P := Subset.antisymm (by
        intro x hx
        by_contra hn
        exact hs ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩) hP
      rwa [he]

-- Fold the next five blocks of p bits onto the first block.
private def foldBits (m p : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m ||| ((foldBits m p k) >>> p)

private lemma fold_hit {m p k i : ℕ} (h : (foldBits m p k).testBit i = true) :
    ∃ j ≤ i+p*k, j%p = i%p ∧ m.testBit j = true := by
  induction k generalizing i with
  | zero => exact ⟨i,by simp,rfl,h⟩
  | succ k ih =>
    rw [foldBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨i,by omega,rfl,h⟩
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨j,hj,he,ht⟩ := ih h
    refine ⟨j,by rw [Nat.mul_succ];omega,?_,ht⟩
    simpa only [Nat.add_mod_left] using he

private def resOK (m p : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ fullMask (foldBits (subsetMask l) p 5) (p-1)

private instance (m p : ℕ) (l : List ℕ) : Decidable (resOK m p l) := by
  unfold resOK;infer_instance

private lemma res {m p : ℕ} {l : List ℕ} (hp : p ≤ 475) (h : resOK m p l) :
    Residues m p := by
  intro i hi
  obtain ⟨j,hj,he,ht⟩ := fold_hit (mask_hit h.2.2 (by omega : i ≤ p-1))
  rw [Nat.mod_eq_of_lt hi] at he
  exact ⟨j,by omega,he,from_bits h.1 h.2.1 ht⟩

private def ds : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]
private def singleLayer (p : ℕ) := ds ++ ds.map (p*·)
private def twoLayers (p q : ℕ) := singleLayer p ++ ds.map (q*·)
private def smallLayer (p : ℕ) := ds ++ [p,3*p,5*p]

private def firstOK (p : ℕ) : Prop :=
  denseOK (315*p) (220*p) 3 2 (singleLayer p) ∧ resOK 315 p ds

private instance (p : ℕ) : Decidable (firstOK p) := by unfold firstOK;infer_instance

private def pairOK (p q : ℕ) : Prop :=
  denseOK (315*(p*q)) (1575+2*(p*q)) 1575 6 (twoLayers p q) ∧
  (∀ d ∈ twoLayers p q, ¬ p*q ∣ d) ∧
  resOK (315*q) p (smallLayer q) ∧ resOK (315*p) q (smallLayer p)

set_option synthInstance.maxSize 16384 in
private instance (p q : ℕ) : Decidable (pairOK p q) := by unfold pairOK;infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma firsts : ∀ p ∈ earlier, firstOK p := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at311 : ∀ q ∈ nexts, 311 < q → pairOK 311 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at313 : ∀ q ∈ nexts, 313 < q → pairOK 313 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at317 : ∀ q ∈ nexts, 317 < q → pairOK 317 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at331 : ∀ q ∈ nexts, 331 < q → pairOK 331 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at337 : ∀ q ∈ nexts, 337 < q → pairOK 337 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at347 : ∀ q ∈ nexts, 347 < q → pairOK 347 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at349 : ∀ q ∈ nexts, 349 < q → pairOK 349 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at353 : ∀ q ∈ nexts, 353 < q → pairOK 353 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at359 : ∀ q ∈ nexts, 359 < q → pairOK 359 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at367 : ∀ q ∈ nexts, 367 < q → pairOK 367 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at373 : ∀ q ∈ nexts, 373 < q → pairOK 373 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at379 : ∀ q ∈ nexts, 379 < q → pairOK 379 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at383 : ∀ q ∈ nexts, 383 < q → pairOK 383 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at389 : ∀ q ∈ nexts, 389 < q → pairOK 389 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at397 : ∀ q ∈ nexts, 397 < q → pairOK 397 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at401 : ∀ q ∈ nexts, 401 < q → pairOK 401 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at409 : ∀ q ∈ nexts, 409 < q → pairOK 409 q := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8192 in
private lemma at419 : ∀ q ∈ nexts, 419 < q → pairOK 419 q := by decide +kernel

private lemma pairs : ∀ p ∈ later, ∀ q ∈ nexts, p < q → pairOK p q := by
  intro p hp
  simp only [later,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at311
  · exact at313
  · exact at317
  · exact at331
  · exact at337
  · exact at347
  · exact at349
  · exact at353
  · exact at359
  · exact at367
  · exact at373
  · exact at379
  · exact at383
  · exact at389
  · exact at397
  · exact at401
  · exact at409
  · exact at419

private lemma dense_bit {m c i : ℕ} {l : List ℕ} (h : denseOK m c L D l)
    (hi : i ≤ c) (hl : L ≤ i) : (subsetMask l).testBit i = true := by
  have ht := mask_hit h.2 hi
  rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_false (not_lt_of_ge hl),Bool.or_false] at ht
  exact ht

-- The divisors in twoLayers are not divisible by p*q. They can
-- therefore be used independently of the entire p*q layer.
private lemma complete_layers {p q : ℕ} (hp : 107 ≤ p) (hq : p < q)
    (hd : denseOK (315*(p*q)) (1575+2*(p*q)) 1575 6 (twoLayers p q))
    (hs : ∀ d ∈ twoLayers p q, ¬ p*q ∣ d) :
    Dense (315*(p*q)) (70*(p*q)) 1575 6 := by
  have hm : Near 315 70 2 := of_near (l:=ds) (by decide +kernel)
  have hn : 0 < p*q := Nat.mul_pos (by omega) (by omega)
  have high (i : ℕ) (hi : i ≤ 70*(p*q)) (hl : 1575 ≤ i) : Rep (315*(p*q)) i := by
    have hc : (i-1575)/(p*q) ≤ 70 :=
      (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hn])
    obtain ⟨j,hj,hg,hr⟩ := hm _ hc
    have hv := (Nat.le_div_iff_mul_le hn).mp hj
    have hu : i-j*(p*q) ≤ 1575+2*(p*q) := by
      have hh : i-1575 < (j+2)*(p*q) := (Nat.div_lt_iff_lt_mul hn).mp hg
      rw [add_mul] at hh
      omega
    have ht := dense_bit hd hu (by omega)
    obtain ⟨t,ht',hsum⟩ := subsetSum_of_testBit hd.1.1 ht
    obtain ⟨s,hs',hsum'⟩ := hr
    have dis : Disjoint t (s.image ((p*q)*·)) := by
      refine disjoint_left.mpr ?_
      intro d h1 h2
      obtain ⟨a,_,rfl⟩ := mem_image.mp h2
      exact hs _ (List.mem_toFinset.mp (ht' h1)) (dvd_mul_right _ _)
    refine ⟨t ∪ s.image ((p*q)*·),?_,?_⟩
    · intro d h
      rcases mem_union.mp h with h|h
      · exact hd.1.2.1 d (List.mem_toFinset.mp (ht' h))
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [mul_comm 315]
      exact Nat.mul_dvd_mul_left _ (hs' x hx)
    rw [sum_union dis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h),
        ← mul_sum,hsum,hsum',mul_comm (p*q) j]
    omega
  refine ⟨?_,high⟩
  intro i hi
  by_cases hl : 1575 ≤ i
  · exact ⟨i,le_rfl,by omega,high i hi hl⟩
  exact (of_dense hd).near i (by omega)

private lemma cop (q : ℕ) (hq : q.Prime) (hl : 11 ≤ q) : q.Coprime 315 := by
  have h3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by omega)
  have h5 := (Nat.coprime_primes hq (by decide : Nat.Prime 5)).mpr (by omega)
  have h7 := (Nat.coprime_primes hq (by decide : Nat.Prime 7)).mpr (by omega)
  exact ((h3.pow_right 2).mul_right h5).mul_right h7

private lemma singleton {p k : ℕ} (hp : p.Prime) (hl : 107 ≤ p) (hu : p < 311)
    (hk : 0 < k) : Dense (315*p^k) (220*p^k) 3 2 := by
  have ht : ∀ i : Fin 311, i.val.Prime → 107 ≤ i.val → i.val ∈ earlier := by decide +kernel
  obtain ⟨hd,hr⟩ := firsts p (ht ⟨p,hu⟩ hp hl)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := repeat_prime (of_dense hd) (dvd_mul_right 315 p)
    hp.pos (by omega) (hp.coprime_iff_not_dvd.mp (cop p hp (by omega))) (res (by omega) hr) i
  rw [pow_succ',← mul_assoc,← mul_assoc]
  exact hh

set_option maxRecDepth 8192 in
private lemma double {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : 311 ≤ p) (hu : p < 420) (hpq : p < q) (hq' : q < 475)
    (hi : 0 < u) (hj : 0 < v) :
    Dense (315*(p^u*q^v)) (70*(p^u*q^v)) 1575 6 := by
  have ht : ∀ i : Fin 420, i.val.Prime → 311 ≤ i.val → i.val ∈ later := by decide +kernel
  have ht' : ∀ i : Fin 475, i.val.Prime → 311 < i.val → i.val ∈ nexts := by decide +kernel
  obtain ⟨hd,hs,hp',hq''⟩ := pairs p (ht ⟨p,hu⟩ hp hl) q (ht' ⟨q,hq'⟩ hq (hl.trans_lt hpq)) hpq
  have hc := complete_layers (by omega : 107 ≤ p) hpq hd hs
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hb : 3000+q*1575 ≤ 70*(p*q) := by
    nlinarith only [Nat.mul_le_mul_right q hl,show 312 ≤ q by omega]
  have h1 := repeat_prime hc (show 315*q ∣ 315*(p*q) from ⟨p,by ring⟩)
    hp.pos (by omega) (hp.coprime_iff_not_dvd.mp ((cop p hp (by omega)).mul_right cpq))
      (res (by omega) hp') i
  have h2 := repeat_prime h1 (show 315*p ∣ 315*(p*q)*p^i from ⟨q*p^i,by ring⟩)
    hq.pos (hb.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))
      (hq.coprime_iff_not_dvd.mp ((cop q hq (by omega)).mul_right cpq.symm))
      (res (by omega) hq'') j
  rw [pow_succ,pow_succ]
  convert h2 using 1 <;> ring

private lemma second_bound (h : Valid S f e 4 624 630) {p q : ℕ}
    (hp : p ∈ S) (hl : 311 ≤ p) (hq : ∀ r ∈ S.erase p, q ≤ r) : q < 475 := by
  by_contra! hu
  have hh := (cutoff (h.peel hp) 475 (by decide) (fun r hr => hu.trans (hq r hr))).2
  have hi := sp_power (R:=310) (h.hp p hp).1 hl (f p)
  nlinarith only [hh,hi]

set_option maxHeartbeats 1800000 in
private lemma represent (h : Valid S f e 4 624 630) (hm : e < 70*X S f) :
    Rep (315*X S f) e := by
  have hc := h.hc
  have hn : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hn
  have hp : p ∈ S := S.min'_mem hn
  have hl (q : ℕ) (hq : q ∈ S) : p ≤ q := S.min'_le q hq
  obtain ⟨hlp,hup⟩ := bounds h p hp hl
  obtain ⟨he,hg⟩ := certify h p hp hl
  have h107 (q : ℕ) (hq : q ∈ S) := And.intro (h.hp q hq).1 (hlp.trans (hl q hq))
  have hcop (q : ℕ) (hq : q.Prime) (hq' : 107 ≤ q) : q.Coprime 315 := cop q hq (by omega)
  by_cases hs : p < 311
  · rw [base,if_pos hs] at hg
    have h6 : 6 ≤ e := by
      have hh := h.heq
      have := h.he
      omega
    have hd : Dense (315*X S f) (220*X S f) 3 2 := by
      apply extend (G:=105) (by intro x hx;omega) hcop S f h107 h.hf {p} (by simp)
        (singleton_subset_iff.mpr hp)
      · simpa only [X,prod_singleton] using singleton (h.hp p hp).1 hlp hs (h.hf p hp)
      intro T hT ht q hq hmin
      have := (singleton_subset_iff.mp ht)
      have := card_pos.mpr (show T.Nonempty from ⟨p,this⟩)
      exact hg T hT (by omega) q hq hmin
    exact hd.high e (by omega) (by omega)
  rw [base,if_neg hs] at hg
  have hn' : (S.erase p).Nonempty := card_pos.mp (by have := card_erase_add_one hp;omega)
  let q := (S.erase p).min' hn'
  have hq : q ∈ S.erase p := (S.erase p).min'_mem hn'
  have hq' := mem_of_mem_erase hq
  have hpq : p < q := lt_of_le_of_ne (hl q hq') (mem_erase.mp hq).1.symm
  have huq := second_bound h hp (le_of_not_gt hs) (q:=q) (fun r hr => (S.erase p).min'_le r hr)
  have hd : Dense (315*X S f) (70*X S f) 1575 6 := by
    apply extend (G:=5) (by intro x hx;omega) hcop S f h107 h.hf {p,q}
      (by simp [hpq.ne]) (insert_subset hp (singleton_subset_iff.mpr hq'))
    · unfold X
      rw [prod_insert (by simp [hpq.ne]),prod_singleton]
      exact double (h.hp p hp).1 (h.hp q hq').1 (by omega) hup hpq huq (h.hf p hp) (h.hf q hq')
    intro T hT ht r hr hmin
    have := card_pos.mpr (show T.Nonempty from ⟨p,ht (by simp)⟩)
    exact hg T hT (by omega) r hr hmin
  exact hd.high e hm.le (he (by omega))

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private lemma excess_bound {n p m a : ℕ} (hn : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (ha : 0 < a) (hc : p.Coprime m) (he : n = p^a*m) :
    sigma 1 n - 2*n < 2*m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have heq : n = p*(p^k*m) := by rw [he,pow_succ',mul_assoc]
  have hd : p^k*m ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hx := Nat.pos_of_dvd_of_pos hd hn
  have hlt : p^k*m < n := heq.symm ▸ lt_mul_of_one_lt_left hx hp.one_lt
  have hm : m ∣ p^k*m := dvd_mul_left _ _
  have hs (d : ℕ) (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2*d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right (hdef d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _
  have hs1 := hs m (hm.trans hd) ((Nat.le_of_dvd hx hm).trans_lt hlt)
  have hs2 := Nat.mul_lt_mul_of_pos_left (hs _ hd hlt) hp.pos
  rw [show p*(2*(p^k*m)) = 2*n by rw [heq]; ring] at hs2
  have hw : sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ']
    simp only [pow_succ',pow_zero, mul_sum]
  have hh : sigma 1 n = p*sigma 1 (p^k*m) + sigma 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1)),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k),hw]
    ring
  clear * - hs1 hs2 hh
  omega

private lemma sigma_split {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p)
    (f : ℕ → ℕ) : sigma 1 (315*X T f) = 624*Y T f := by
  have hc : Nat.Coprime 315 (X T f) := Nat.Coprime.prod_right (fun p h =>
    (cop p (hp p h).1 (hp p h).2).symm.pow_right _)
  have hs : sigma 1 315 = 624 := by rw [sigma_one_apply];decide +kernel
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,hs]
  unfold X Y
  rw [isMultiplicative_sigma.map_prod (fun p => p^f p) T
    (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private lemma solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2.H1 := by
  intro n hn ho ha hdef h3 hcard h5 ha2 _ _ h7
  have hn0 := ho.pos
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0.ne'⟩
  have hm5 : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0.ne'⟩⟩
  have hm7 : 7 ∈ (n.primeFactors.erase 3).erase 5 := mem_erase.mpr ⟨by decide,
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0.ne'⟩⟩⟩
  let S := ((n.primeFactors.erase 3).erase 5).erase 7
  have hc : S.card = 4 := by
    have := card_erase_add_one hm
    have := card_erase_add_one hm5
    have he : S.card+1 = _ := card_erase_add_one hm7
    omega
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨h7',h⟩ := mem_erase.mp h
    obtain ⟨h5',h⟩ := mem_erase.mp h
    obtain ⟨h3',h⟩ := mem_erase.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    refine ⟨hpr,?_⟩
    by_contra! hl
    have ht : ∀ i : Fin 11, i.val.Prime → i.val ≠ 3 → i.val ≠ 5 → i.val ≠ 7 →
        i.val = 2 := by decide
    exact ho.not_two_dvd_nat ((show p = 2 from ht ⟨p,hl⟩ hpr h3' h5' h7') ▸ hd)
  let f := fun p => n.factorization p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors
      (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))))
  have hprod : n = 3^f 3*5^f 5*7^f 7*X S f := by
    have hh : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [← mul_prod_erase _ _ hm,← mul_prod_erase _ _ hm5,← mul_prod_erase _ _ hm7] at hh
    rw [mul_assoc,mul_assoc]
    exact hh.symm
  have hdv {a b c : ℕ} (ha : a ≤ f 3) (hb : b ≤ f 5) (hc : c ≤ f 7) :
      3^a*5^b*7^c ∣ n := by
    rw [hprod]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb))
      (pow_dvd_pow _ hc)).trans (dvd_mul_right _ _)
  have exclude (m : ℕ) (hm : m.primeFactors.card ≠ 7) (hd : ¬ m.Deficient) (hv : m ∣ n) : False := by
    have hlt : m < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 hv) (fun h => hm (h.symm ▸ hcard))
    exact hd (hdef _ (Nat.mem_properDivisors.mpr ⟨hv,hlt⟩))
  change 2 ≤ f 3 at ha2
  have hb : 1 ≤ f 5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn0.ne' h5
  have hd : 1 ≤ f 7 := (by decide : Nat.Prime 7).factorization_pos_of_dvd hn0.ne' h7
  have ha' : f 3 = 2 := by
    by_contra hu
    exact exclude 945 (by decide +kernel) (by unfold Nat.Deficient;decide +kernel)
      (hdv (by omega : 3 ≤ f 3) hb hd)
  have hb' : f 5 = 1 := by
    by_contra hu
    exact exclude 1575 (by decide +kernel) (by unfold Nat.Deficient;decide +kernel)
      (hdv ha2 (by omega : 2 ≤ f 5) hd)
  have hd' : f 7 = 1 := by
    by_contra hu
    exact exclude 2205 (by decide +kernel) (by unfold Nat.Deficient;decide +kernel)
      (hdv ha2 hb (by omega : 2 ≤ f 7))
  have heq : n = 315*X S f := by rw [ha',hb',hd'] at hprod;exact hprod
  have hcop : Nat.Coprime 3 (35*X S f) := by
    apply Nat.Coprime.mul_right (by decide : Nat.Coprime 3 35)
    exact Nat.Coprime.prod_right (fun p h =>
      ((Nat.coprime_primes Nat.prime_three (hp p h).1).mpr (by have := (hp p h).2;omega)).pow_right _)
  have hsa : 2*n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  let e := sigma 1 n - 2*n
  have he : e < 70*X S f := by
    have hh := excess_bound hn0 hdef Nat.prime_three (by decide : 0 < 2) hcop
      (show n = 3^2*(35*X S f) by rw [← mul_assoc];exact heq)
    rw [← mul_assoc] at hh
    exact hh
  have he' : e < n := by omega
  have hv : Valid S f e 4 624 630 := by
    refine ⟨hc,fun p h => ⟨(hp p h).1,by have := (hp p h).2;omega⟩,hf,
      by decide,by unfold e;omega,?_,?_,?_⟩
    · unfold limit;omega
    · intro T ht
      have hx : 0 < X T f := prod_pos (fun q hq => pow_pos (hp q (ht.1 hq)).1.pos _)
      obtain ⟨q,hq⟩ := exists_of_ssubset ht
      have hdq : q ∣ X (S \ T) f := (dvd_pow_self _ (hf q hq.1).ne').trans
        (dvd_prod_of_mem (fun p => p^f p) (mem_sdiff.mpr hq))
      have he' : X (S \ T) f * X T f = X S f := prod_sdiff ht.1
      have hpos : 0 < X (S \ T) f := prod_pos (fun p hm => pow_pos (hp p (mem_sdiff.mp hm).1).1.pos _)
      have ht' : X T f < X S f := by
        rw [← he']
        exact lt_mul_of_one_lt_left hx ((hp q hq.1).1.one_lt.trans_le (Nat.le_of_dvd hpos hdq))
      have hmem : 315*X T f ∈ n.properDivisors := by
        rw [heq,Nat.mem_properDivisors]
        refine ⟨Nat.mul_dvd_mul_left _ ?_,Nat.mul_lt_mul_of_pos_left ht' (by decide)⟩
        rw [← he']
        exact dvd_mul_left _ _
      rw [← sigma_split (T:=T) (fun p hm => hp p (ht.1 hm)),sigma_one_apply,
        Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have := hdef _ hmem
      unfold Nat.Deficient at this
      omega
    · have hs : sigma 1 n = 624*Y S f := by rw [heq,sigma_split hp]
      unfold e
      omega
  obtain ⟨t,ht,hs⟩ := represent hv he
  apply pseudoperfect_of_excess_subset ha _ hs
  intro d hm
  exact Nat.mem_properDivisors.mpr ⟨(ht d hm).trans heq.symm.dvd,
    (show d ≤ e by rw [← hs];exact single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hm).trans_lt he'⟩

end OMA.E470FiveSeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2.H1 := OMA.E470FiveSeven.solve
