import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677Runge

open Finset
private def lI (s k : Nat) : Nat := (Finset.Ioc s (s + k)).lcm id
private def pI (s k : Nat) : Nat := ∏ i ∈ Finset.Ioc s (s + k), i
private def L_nat (k : Nat) : Nat := (Finset.Icc 1 k).lcm id
private def pIC (s : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.mul (pIC s k) (Nat.add (Nat.add s k) 1)
private def L_rec : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.lcm (L_rec k) (k + 1)
private abbrev defM (s k : Nat) : Nat := pI s k / lI s k
private abbrev redM (m n k : Nat) : Nat := defM m k / Nat.gcd (defM m k) (defM n k)
private abbrev redN (m n k : Nat) : Nat := defM n k / Nat.gcd (defM m k) (defM n k)
private abbrev NRS (k A B d : Nat) : Prop :=
  ∀ m n, n + k <= m -> B ^ d * pI m k ≠ A ^ d * pI n k
private abbrev vp (p n : Nat) : Nat := n.factorization p
private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma ml {n m : Nat} (k : Nat) (h : n <= m) : k * n <= k * m := Nat.mul_le_mul_left k h
private lemma mr {n m : Nat} (k : Nat) (h : n <= m) : n * k <= m * k := Nat.mul_le_mul_right k h
private lemma pl {n m : Nat} (h : n <= m) (k : Nat) : n ^ k <= m ^ k := Nat.pow_le_pow_left h k
private lemma lml {n m k : Nat} (h : k * n <= k * m) (hk : 0 < k) : n <= m := Nat.le_of_mul_le_mul_left h hk
private lemma mlt {n m k : Nat} (h : n < m) (hk : 0 < k) : k * n < k * m := Nat.mul_lt_mul_of_pos_left h hk
private lemma pp {a n : Nat} (h : 0 < a) : 0 < a ^ n := Nat.pow_pos h
private lemma pICsc (s k : Nat) :
    pIC s (k + 1) = pIC s k * (s + k + 1) := rfl
private theorem pICeq (s k : Nat) :
    pIC s k = pI s k := by
  induction k with
  | zero => simp [pIC, pI]
  | succ k ih =>
    rw [pICsc]
    unfold pI at ih ⊢
    have hins : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : s + k + 1 ∉ Ioc s (s + k) := by simp [mem_Ioc]
    rw [hins, prod_insert hnot, Nat.mul_comm, ih]
private theorem pICps (s k : Nat) : 0 < pIC s k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [pICsc]; exact Nat.mul_pos ih (by omega)
private theorem pIps (s k : Nat) : 0 < pI s k := by
  rw [← pICeq]; exact pICps s k
private theorem pICmn {m1 m2 k : Nat} (h : m1 <= m2) :
    pIC m1 k <= pIC m2 k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [pICsc, pICsc]; exact Nat.mul_le_mul ih (by omega)
private theorem pICsm {m1 m2 k : Nat} (hk : 1 <= k) (h : m1 < m2) :
    pIC m1 k < pIC m2 k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pICsc, pICsc]
    have hle := pICmn (Nat.le_of_lt h) (k := k)
    have h1 := mlt (show m1 + k + 1 < m2 + k + 1 by omega) (pICps m1 k)
    have h2 := mr (m2 + k + 1) hle; exact Nat.lt_of_lt_of_le h1 h2
private theorem pIsm {k : Nat} (hk : 1 <= k) :
    StrictMono (fun s => pI s k) := by
  intro a b hab
  dsimp only; rw [← pICeq, ← pICeq]; exact pICsm hk hab
private theorem pICst (s k : Nat) :
    pIC s k * (s + 1 + k) = (s + 1) * pIC (s + 1) k := by
  induction k with
  | zero => simp [pIC]
  | succ k ih =>
    rw [pICsc, pICsc]
    have h1 : s + k + 1 = s + 1 + k := by omega
    have h2 : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
    rw [h1, h2, ih, Nat.mul_assoc]
private theorem pIsc (s k : Nat) :
    (s + 1) * pI (s + 1) k = (s + k + 1) * pI s k := by
  rw [← pICeq, ← pICeq]
  have h := pICst s k; rw [show s + 1 + k = s + k + 1 by omega, Nat.mul_comm] at h
  exact h.symm
private theorem pICnx (s k : Nat) :
    Nat.div (Nat.mul (pIC s k) (Nat.add (Nat.add s 1) k)) (Nat.add s 1) =
      pIC (s + 1) k := by
  change (pIC s k * (s + 1 + k)) / (s + 1) = pIC (s + 1) k
  rw [pICst, Nat.mul_div_cancel_left _ (by omega)]
private theorem plpIC (s k : Nat) : (s + 1) ^ k <= pIC s k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [pICsc, Nat.pow_succ]; exact Nat.mul_le_mul ih (by omega)
private theorem pIClp (s k : Nat) : pIC s k <= (s + k) ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [pICsc, Nat.pow_succ]
    have hpow : (s + k) ^ k <= (s + (k + 1)) ^ k := pl (by omega) k
    exact Nat.mul_le_mul (Nat.le_trans ih hpow) (by omega)
private theorem L_nat_eq_L_rec (k : Nat) : L_nat k = L_rec k := by
  induction k with
  | zero => simp [L_nat, L_rec]
  | succ k ih =>
    have h : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [L_nat, h, lcm_insert, id_eq]
    change Nat.lcm (k + 1) (L_nat k) = Nat.lcm (L_rec k) (k + 1)
    rw [ih, Nat.lcm_comm]
private lemma factorial_mul_prodInterval (s k : Nat) :
    s.factorial * pI s k = (s + k).factorial := by
  induction k with
  | zero => simp [pI]
  | succ t ih =>
    unfold pI at ih ⊢
    rw [← Nat.add_assoc, prod_Ioc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ, mul_comm]
private lemma iP {s k x : Nat} (h : x ∈ Ioc s (s + k)) : 0 < x := by
  have := mem_Ioc.mp h; omega
private lemma lDvd (s k : Nat) : lI s k ∣ pI s k :=
  lcm_dvd fun _ h => dvd_prod_of_mem id h
private lemma lP (s k : Nat) : 0 < lI s k :=
  Nat.pos_of_dvd_of_pos (lDvd s k) (pIps s k)
private lemma LP (k : Nat) : 0 < L_nat k := by
  rw [L_nat_eq_L_rec]
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (by omega)
private lemma dP (s k : Nat) : 0 < defM s k :=
  Nat.pos_of_ne_zero fun h => by
    have e : lI s k * defM s k = pI s k := Nat.mul_div_cancel' (lDvd s k); rw [h, mul_zero] at e
    exact (pIps s k).ne' e.symm
private lemma dgP {x y : Nat} (hx : 0 < x) : 0 < x / Nat.gcd x y :=
  Nat.pos_of_ne_zero fun h => by
    have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y); rw [h, mul_zero] at e; exact hx.ne' e.symm
private lemma dgPR {x y : Nat} (hy : 0 < y) : 0 < y / Nat.gcd x y := by
  rw [Nat.gcd_comm]; exact dgP hy
private lemma fM {a b p : Nat} (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  rw [vp, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
private lemma fGe {n p e : Nat} (hp : p.Prime) (hn : 0 < n) (h : p ^ e ∣ n) :
    e <= vp p n :=
  (hp.pow_dvd_iff_le_factorization hn.ne').mp h
private lemma dvdF {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime -> vp p a <= vp p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
private lemma finset_vp_lcm {s : Finset Nat} {p : Nat} (hnz : ∀ x ∈ s, x ≠ 0) :
    vp p (s.lcm id) = s.sup (vp p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vp]
  | insert a s ha ih =>
    have ha0 : a ≠ 0 := hnz a (mem_insert_self a s)
    have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => hnz x (mem_insert_of_mem hx)
    have hslcm : s.lcm id ≠ 0 := by
      intro h0
      have hdv : s.lcm id ∣ ∏ x ∈ s, x := lcm_dvd fun x hx => dvd_prod_of_mem id hx; rw [h0, zero_dvd_iff] at hdv
      exact (prod_ne_zero_iff.mpr hs0) hdv
    rw [lcm_insert, id_eq, sup_insert]
    change vp p (Nat.lcm a (s.lcm id)) = vp p a ⊔ s.sup (vp p)
    rw [vp, Nat.factorization_lcm ha0 hslcm, Finsupp.sup_apply]; exact congrArg (vp p a ⊔ ·) (ih hs0)
private lemma cF (s : Finset Nat) (P : Nat -> Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
private lemma facDef {s k p B : Nat} (hk : 1 <= k) (hp : p.Prime) (hB : pI s k < B) :
    vp p (defM s k) = ∑ j ∈ Ico 1 B, ((s + k) / p ^ j - s / p ^ j - 1) := by
  have hB1 : Nat.log p (s + k) < B :=
    lt_of_le_of_lt (Nat.log_le_self _ _)
      (lt_of_le_of_lt (Nat.le_of_dvd (pIps s k)
        (dvd_prod_of_mem id (mem_Ioc.mpr ⟨by omega, le_rfl⟩))) hB)
  have hB2 : lI s k < p ^ B :=
    lt_of_le_of_lt (Nat.le_of_dvd (pIps s k) (lDvd s k))
      (lt_trans hB (lt_of_lt_of_le Nat.lt_two_pow_self (pl hp.two_le B)))
  have hlcm : vp p (lI s k) = ∑ j ∈ Ico 1 B, if s / p ^ j < (s + k) / p ^ j then 1 else 0 := by
    rw [vp, Nat.factorization_eq_card_pow_dvd_of_lt hp (lP s k) hB2, cF]
    refine sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    set d := p ^ j; have hd : 0 < d := pp hp.pos
    constructor
    · intro h
      have hle : j <= (Ioc s (s + k)).sup (vp p) := by
        have hfl := finset_vp_lcm (s := Ioc s (s + k)) (p := p) (fun _ ha => (iP ha).ne')
        have hge := fGe hp (lP s k) h
        simpa [lI, hfl] using hge
      obtain ⟨x, hx, hs⟩ := exists_mem_eq_sup (Ioc s (s + k))
        ⟨s + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (vp p)
      have hx' := mem_Ioc.mp hx
      obtain ⟨q, rfl⟩ := (hp.pow_dvd_iff_le_factorization (iP hx).ne').mpr (hs ▸ hle)
      have hq1 : s / d < q := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_div_le s d) hx'.1)
      have hq2 : q <= (s + k) / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm q]; exact hx'.2)
      omega
    · intro hlt
      exact (dvd_mul_right d _).trans (dvd_lcm
        (mem_Ioc.mpr ⟨Nat.lt_mul_div_succ s hd, le_trans (ml d hlt) (Nat.mul_div_le _ _)⟩))
  have h1 := congrArg (vp p) (factorial_mul_prodInterval s k)
  have h2 := congrArg (vp p) (show lI s k * defM s k = pI s k from Nat.mul_div_cancel' (lDvd s k))
  rw [fM (Nat.factorial_pos s) (pIps s k)] at h1
  have hf1 : vp p s.factorial = ∑ i ∈ Ico 1 B, s / p ^ i :=
    Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB1)
  have hf2 : vp p (s + k).factorial = ∑ i ∈ Ico 1 B, (s + k) / p ^ i :=
    Nat.factorization_factorial hp hB1
  rw [hf1, hf2] at h1; rw [fM (lP s k) (dP s k), hlcm] at h2
  suffices ∑ j ∈ Ico 1 B,
      ((s + k) / p ^ j - s / p ^ j - 1 + (if s / p ^ j < (s + k) / p ^ j then 1 else 0) + s / p ^ j) =
      ∑ j ∈ Ico 1 B, (s + k) / p ^ j by
    simp only [sum_add_distrib] at this; omega
  exact sum_congr rfl fun j _ => by
    have := Nat.div_le_div_right (c := p ^ j) (show s <= s + k by omega)
    split_ifs <;> omega
private lemma facDiff {m n k p : Nat} (hk : 1 <= k) (hp : p.Prime) :
    vp p k + vp p (defM m k) <= vp p (defM n k) + vp p (L_nat k) := by
  set B := pI m k + pI n k + L_nat k + k + 1
  have hBp : B < p ^ B := lt_of_lt_of_le Nat.lt_two_pow_self (pl hp.two_le B)
  have hBm : pI m k < B := by omega
  have hBn : pI n k < B := by omega
  have hBk : k < p ^ B := by omega
  have hBL : L_nat k < p ^ B := by omega
  have hvk : vp p k = ((Ico 1 B).filter (fun j => p ^ j ∣ k)).card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) hBk
  have hvL : vp p (L_nat k) = ((Ico 1 B).filter (fun j => p ^ j ∣ L_nat k)).card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp (LP k) hBL
  rw [facDef hk hp hBm, facDef hk hp hBn, hvk, hvL, cF, cF,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  set d := p ^ j; have hd : 0 < d := pp hp.pos; rw [Nat.add_div hd, Nat.add_div hd]
  by_cases hdk : d ∣ k
  · have hL : d ∣ L_nat k := dvd_lcm (mem_Icc.mpr ⟨hd, Nat.le_of_dvd (by omega) hdk⟩)
    have := Nat.mod_eq_zero_of_dvd hdk
    have := Nat.mod_lt m hd; have := Nat.mod_lt n hd
    simp only [hdk, hL, ↓reduceIte]; split_ifs <;> omega
  · by_cases hle : d <= k
    · have hL : d ∣ L_nat k := dvd_lcm (mem_Icc.mpr ⟨hd, hle⟩)
      simp only [hdk, hL, ↓reduceIte]; split_ifs <;> omega
    · rw [Nat.div_eq_of_lt (by omega : k < d)]
      simp only [hdk, ↓reduceIte]; split_ifs <;> omega
private theorem defect_ratio_mul_dvd {m n k : Nat} (hk : 1 <= k) :
    k * redM m n k * redN m n k ∣ L_nat k := by
  have hg := Nat.gcd_pos_of_pos_left (defM n k) (dP m k)
  have hmP := dgP (y := defM n k) (dP m k)
  have hnP := dgPR (x := defM m k) (dP n k)
  refine dvdF (mul_pos (mul_pos (by omega) hmP) hnP) (LP k) fun p hp => ?_
  rw [fM (mul_pos (by omega) hmP) hnP, fM (by omega) hmP]
  have h1 := congrArg (vp p) (Nat.mul_div_cancel' (Nat.gcd_dvd_left (defM m k) (defM n k)))
  have h2 := congrArg (vp p) (Nat.mul_div_cancel' (Nat.gcd_dvd_right (defM m k) (defM n k))); rw [fM hg hmP] at h1; rw [fM hg hnP] at h2
  have hmin : vp p (Nat.gcd (defM m k) (defM n k)) = min (vp p (defM m k)) (vp p (defM n k)) := by
    rw [vp, Nat.factorization_gcd (dP m k).ne' (dP n k).ne', Finsupp.inf_apply]
  have := facDiff (m := m) (n := n) hk hp
  have := facDiff (m := n) (n := m) hk hp; omega
private theorem lIerp (m n k : Nat) :
    lI m k = lI n k ↔
      redN m n k * pI m k = redM m n k * pI n k := by
  set g := Nat.gcd (defM m k) (defM n k)
  have hp : 0 < g * redM m n k * redN m n k :=
    mul_pos (mul_pos (Nat.gcd_pos_of_pos_left _ (dP m k)) (dgP (dP m k))) (dgPR (dP n k))
  have hm1 : lI m k * defM m k = pI m k := Nat.mul_div_cancel' (lDvd m k)
  have hm2 : g * redM m n k = defM m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left (defM m k) (defM n k))
  have hn1 : lI n k * defM n k = pI n k := Nat.mul_div_cancel' (lDvd n k)
  have hn2 : g * redN m n k = defM n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right (defM m k) (defM n k))
  have hl : redN m n k * pI m k = (g * redM m n k * redN m n k) * lI m k := by
    rw [← hm1, ← hm2]; ring
  have hr : redM m n k * pI n k = (g * redM m n k * redN m n k) * lI n k := by
    rw [← hn1, ← hn2]; ring
  rw [hl, hr]; exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hp h⟩
private theorem rDRS {m n k : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (heq : lI m k = lI n k) :
    1 <= redN m n k ∧ redN m n k < redM m n k ∧ Nat.Coprime (redM m n k) (redN m n k) ∧
      k * redM m n k * redN m n k ∣ L_nat k ∧
      redN m n k * pI m k = redM m n k * pI n k := by
  have hb1 : 1 <= redN m n k := dgPR (dP n k)
  have hprod := (lIerp m n k).mp heq
  have hlt : pI n k < pI m k := pIsm hk (by omega)
  exact ⟨hb1,
    Nat.lt_of_mul_lt_mul_right (by rw [← hprod]; exact mlt hlt hb1),
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (dP m k)),
    defect_ratio_mul_dvd hk, hprod⟩
private theorem eRPl {m n k : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (heq : lI m k = lI n k) :
    ∃ a b : Nat, 1 <= b ∧ b < a ∧ Nat.Coprime a b ∧ k * a * b ∣ L_nat k ∧
      b * pI m k = a * pI n k :=
  ⟨redM m n k, redN m n k, rDRS hk hsep heq⟩
private theorem nLRp {m n k A B d : Nat}
    (hno : B ^ d * pI m k ≠ A ^ d * pI n k)
    (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d) :
    lI m k ≠ lI n k := fun heq => by
  have hp := (lIerp m n k).mp heq; rw [ha, hb] at hp; exact hno hp
private def lRD2 : Nat -> List (Nat × Nat)
  | 10 | 14 | 20 | 22 => [(2,1),(3,1),(3,2),(6,1)]
  | 16 => [(3, 1)]
  | 18 => [(2, 1)]
  | 26 | 28 =>
    [(2,1),(3,1),(3,2),(5,1),(5,2),(5,3),(6,1),(6,5),(10,1),(10,3),(15,1),(15,2),(30,1)]
  | _ => []
private def lRD3 : Nat -> List (Nat × Nat)
  | 9 | 15 | 18 | 21 | 27 => [(2, 1)]
  | _ => []
private def emptyRungeK : List Nat := [5,6,7,8,11,12,13,17,19,23,24,25]
private lemma dvd30Lt7 : ∀ p ∈ List.range 7, p.Prime -> p ∣ 30 := by decide
private lemma powBnd {k A B d : Nat} (hk1 : 1 <= k) (hk28 : k <= 28) (hd2 : 2 <= d) (hdk : d ∣ k)
    (hB1 : 1 <= B) (hBA : B < A) (h : k * A ^ d * B ^ d ∣ L_nat k) :
    d <= 3 ∧ A * B ∣ 30 := by
  have pL : ∀ {p e}, p.Prime -> e <= vp p k + d * vp p (A * B) -> p ^ e <= 28 := fun {p e} hp he => by
    have hd : p ^ (vp p k + d * vp p (A * B)) ∣ L_nat k := by
      have h1 : p ^ (vp p k + d * vp p (A * B)) ∣ k * A ^ d * B ^ d := by
        rw [pow_add, pow_mul', mul_assoc, ← mul_pow]
        exact mul_dvd_mul (Nat.ordProj_dvd k p) (pow_dvd_pow_of_dvd (Nat.ordProj_dvd (A * B) p) d)
      exact h1.trans h
    have hnz : ∀ x ∈ Icc 1 k, x ≠ 0 := fun x ha => by have := (mem_Icc.mp ha).1; omega
    have hle : vp p k + d * vp p (A * B) <= (Icc 1 k).sup (vp p) := by
      have hfl := finset_vp_lcm (s := Icc 1 k) (p := p) hnz
      have hge := fGe hp (LP k) hd
      simpa [L_nat, hfl] using hge
    obtain ⟨x, hx, hs⟩ := exists_mem_eq_sup (Icc 1 k) ⟨1, mem_Icc.mpr ⟨le_rfl, hk1⟩⟩ (vp p)
    have hx' := mem_Icc.mp hx
    have hxd := Nat.le_of_dvd hx'.1 ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (hs ▸ hle))
    have hpe := Nat.pow_le_pow_right hp.pos he; omega
  constructor
  · by_contra h4
    obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd (by omega : A ≠ 1)
    have hvp : d <= d * vp p (A * B) :=
      Nat.le_mul_of_pos_right d (fGe hp (mul_pos (by omega) hB1) (by simpa using hpA.trans (dvd_mul_right A B) : p ^ 1 ∣ A * B))
    by_cases h5 : 5 <= d
    · have := le_trans (pl hp.two_le 5) (pL hp (by omega)); omega
    · by_cases h2 : p = 2
      · subst h2
        have := fGe hp (by omega) (by simpa using (show d = 4 by omega) ▸ hdk : 2 ^ 2 ∣ k)
        have := pL hp (by omega : 6 <= _); omega
      · have := le_trans (pl (by have := hp.two_le; omega : 3 <= p) 4) (pL hp (by omega)); omega
  · refine dvdF (mul_pos (by omega) hB1) (by decide) fun p hp => ?_
    have : 2 * vp p (A * B) <= d * vp p (A * B) := mr _ hd2
    by_cases hp7 : 7 <= p
    · by_contra hgt
      have := le_trans (pl hp7 2) (pL hp (by omega)); omega
    · have := fGe hp (by decide) (by simpa using dvd30Lt7 p (List.mem_range.mpr (by omega)) hp : p ^ 1 ∣ 30)
      by_contra hgt
      by_cases hp2 : p = 2
      · subst hp2
        by_cases hd3 : 3 <= d
        · have := mr (vp 2 (A * B)) hd3
          have := pL hp (by omega : 6 <= _); omega
        · have := fGe hp (by omega) (by simpa using (show d = 2 by omega) ▸ hdk : 2 ^ 1 ∣ k)
          have := pL hp (by omega : 5 <= _); omega
      · have := le_trans (pl (by have := hp.two_le; omega : 3 <= p) 4) (pL hp (by omega)); omega
private theorem no_higher_power_ratio_le_28 {k A B d : Nat}
    (hk1 : 1 <= k) (hk28 : k <= 28) (hd4 : 4 <= d) (hdk : d ∣ k) (hB1 : 1 <= B) (hBA : B < A) :
    ¬ (k * A ^ d * B ^ d ∣ L_nat k) := fun h => by
  have := (powBnd hk1 hk28 (by omega) hdk hB1 hBA h).1; omega
private def L_tbl : Nat -> Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 12 | 5 => 60 | 6 => 60 | 7 => 420
  | 8 => 840 | 9 => 2520 | 10 => 2520 | 11 => 27720 | 12 => 27720 | 13 => 360360
  | 14 => 360360 | 15 => 360360 | 16 => 720720 | 17 => 12252240 | 18 => 12252240
  | 19 => 232792560 | 20 => 232792560 | 21 => 232792560 | 22 => 232792560
  | 23 => 5354228880 | 24 => 5354228880 | 25 => 26771144400 | 26 => 26771144400
  | 27 => 80313433200 | 28 => 80313433200 | _ => 0
private lemma L_rec_eq_tbl : ∀ k ∈ List.range 29, L_rec k = L_tbl k := by decide
private def divs30 : List Nat := [1,2,3,5,6,10,15,30]
private lemma memD30 : ∀ x ∈ List.range 31, x ∣ 30 -> x ∈ divs30 := by decide
private lemma d30m {x : Nat} (h : x ∣ 30) : x ∈ divs30 :=
  memD30 x (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h))) h
private def rungeCheckB : Bool :=
  (List.range 29).all fun k =>
    if k < 5 then true
    else ([2,3] : List Nat).all fun d =>
      if k % d != 0 then true
      else divs30.all fun A =>
        divs30.all fun B =>
          if !(B < A) || Nat.gcd A B != 1 || L_tbl k % (k * A ^ d * B ^ d) != 0 then true
          else (d == 2 && (lRD2 k).contains (A, B)) ||
               (d == 3 && (lRD3 k).contains (A, B))
private lemma rungeCheckB_ok : rungeCheckB = true := by decide
private theorem rPRm {k a b A B d : Nat}
    (hk5 : 5 <= k) (hk28 : k <= 28) (hd2 : 2 <= d) (hdk : d ∣ k)
    (hb1 : 1 <= b) (hba : b < a) (hcop : Nat.Coprime a b) (hdvd : k * a * b ∣ L_nat k)
    (ha : a = A ^ d) (hb : b = B ^ d) :
    (d = 2 ∧ (A, B) ∈ lRD2 k) ∨ (d = 3 ∧ (A, B) ∈ lRD3 k) := by
  subst ha; subst hb
  have hB1 : 1 <= B := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_pow (by omega)] at hb1; omega
  have hBA : B < A := lt_of_not_ge fun h => by have := pl h d; omega
  have hcopAB : Nat.Coprime A B :=
    (Nat.coprime_pow_right_iff (by omega) A B).mp ((Nat.coprime_pow_left_iff (by omega) A _).mp hcop)
  obtain ⟨hd3, h30⟩ := powBnd (by omega) hk28 hd2 hdk hB1 hBA hdvd
  rw [L_nat_eq_L_rec, L_rec_eq_tbl k (List.mem_range.mpr (by omega))] at hdvd
  have hall := rungeCheckB_ok
  unfold rungeCheckB at hall
  rw [List.all_eq_true] at hall
  have hk_h := hall k (List.mem_range.mpr (by omega))
  simp only [show ¬(k < 5) by omega, ↓reduceIte, List.all_eq_true] at hk_h
  have hd_h := hk_h d (by simp; omega)
  have hmodk : k % d = 0 := Nat.mod_eq_zero_of_dvd hdk
  simp only [hmodk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hd_h
  have hA_h := hd_h A (d30m ((dvd_mul_right A B).trans h30))
  have hB_h := hA_h B (d30m ((dvd_mul_left B A).trans h30))
  have hmodL : L_tbl k % (k * A ^ d * B ^ d) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hgcd1 : Nat.gcd A B = 1 := hcopAB
  simp [hBA, hgcd1, hmodL, List.contains_eq_mem] at hB_h; exact hB_h
private theorem emptyRungeK_empty {k : Nat} (hk : k ∈ emptyRungeK) :
    5 <= k ∧ k <= 28 ∧ lRD2 k = [] ∧ lRD3 k = [] := by
  have h : ∀ x ∈ emptyRungeK, 5 <= x ∧ x <= 28 ∧ lRD2 x = [] ∧ lRD3 x = [] := by decide
  exact h k hk
private theorem no_runge_collision_empty_k {m n k A B d : Nat}
    (hk : k ∈ emptyRungeK) (hsep : n + k <= m) (hd_ge : 2 <= d) (hdk : d ∣ k)
    (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d) :
    lI m k ≠ lI n k := fun heq => by
  obtain ⟨hk5, hk28, h2, h3⟩ := emptyRungeK_empty hk
  obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  rcases rPRm hk5 hk28 hd_ge hdk hb1 hba hcop hdvd ha hb with ⟨_, hm⟩ | ⟨_, hm⟩
  · rw [h2] at hm; simp at hm
  · rw [h3] at hm; simp at hm
private theorem no_runge_collision_le_28
    (runge_d2 : ∀ k p, p ∈ lRD2 k -> NRS k p.1 p.2 2)
    (runge_d3 : ∀ k p, p ∈ lRD3 k -> NRS k p.1 p.2 3)
    {m n k : Nat} (hk5 : 5 <= k) (hk28 : k <= 28) (hsep : n + k <= m)
    (heq : lI m k = lI n k)
    {A B d : Nat} (hd_ge : 2 <= d) (hdk : d ∣ k) :
    ¬ (redM m n k = A ^ d ∧ redN m n k = B ^ d) := by
  rintro ⟨ha, hb⟩
  obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  refine nLRp ?_ ha hb heq
  rcases rPRm hk5 hk28 hd_ge hdk hb1 hba hcop hdvd ha hb with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · exact runge_d2 k (A, B) hm m n hsep
  · exact runge_d3 k (A, B) hm m n hsep
private lemma ble_true_iff (a b : Nat) : Nat.ble a b = true <-> a <= b := by rw [Nat.ble_eq]
private lemma ble_false_iff (a b : Nat) : Nat.ble a b = false <-> b < a := by
  cases hb : Nat.ble a b with
  | false => simp only [true_iff]; by_contra h; rw [(ble_true_iff a b).mpr (by omega)] at hb; exact Bool.noConfusion hb
  | true => have := (ble_true_iff a b).mp hb; simp; omega
private lemma ble_succ_true_iff (a b : Nat) : Nat.ble (Nat.add a 1) b = true <-> a < b := by
  change Nat.ble (a + 1) b = true <-> a < b; rw [Nat.ble_eq]; omega
private lemma beq_true_iff (a b : Nat) : Nat.beq a b = true <-> a = b := by rw [Nat.beq_eq]
private lemma beq_false_iff (a b : Nat) : Nat.beq a b = false <-> a ≠ b := by
  cases hb : Nat.beq a b with
  | false => simp only [true_iff]; intro h; rw [(beq_true_iff a b).mpr h] at hb; exact Bool.noConfusion hb
  | true => simp [(beq_true_iff a b).mp hb]
private def hasRootInAux (k target : Nat) : Nat -> Nat -> Nat -> Bool
  | 0, lo, hi => match Nat.ble lo hi with
    | false => false | true => match Nat.beq lo hi with | true => Nat.beq (pIC lo k) target | false => true
  | fuel + 1, lo, hi => match Nat.ble lo hi with
    | false => false
    | true =>
      let mid := Nat.div (Nat.add lo hi) 2; let v := pIC mid k
      match Nat.ble (Nat.add v 1) target with
      | true => match Nat.beq mid hi with | true => false | false => hasRootInAux k target fuel (Nat.add mid 1) hi
      | false => match Nat.ble (Nat.add target 1) v with
        | true => match Nat.beq mid lo with | true => false | false => hasRootInAux k target fuel lo (Nat.sub mid 1)
        | false => true
private def hasRootIn (k target lo hi : Nat) : Bool := match Nat.ble lo hi with
  | false => false
  | true =>
    let vlo := pIC lo k
    match Nat.ble (Nat.add target 1) vlo with
    | true => false
    | false => match Nat.beq target vlo with | true => true | false => hasRootInAux k target (Nat.sub hi lo) (Nat.add lo 1) hi
private theorem hasRootInAux_eq_false_sound {k target fuel lo hi : Nat}
    (h : hasRootInAux k target fuel lo hi = false) :
    ∀ m, lo <= m -> m <= hi -> pIC m k ≠ target := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold hasRootInAux at h
    cases hle : Nat.ble lo hi with
    | false => have := (ble_false_iff lo hi).mp hle; intro m h1 h2; omega
    | true =>
      rw [hle] at h
      cases heq : Nat.beq lo hi with
      | false => rw [heq] at h; exact Bool.noConfusion h
      | true =>
        rw [heq] at h; have := (beq_true_iff lo hi).mp heq; have hne := (beq_false_iff (pIC lo k) target).mp h
        intro m h1 h2; rw [show m = lo by omega]; exact hne
  | succ fuel ih =>
    unfold hasRootInAux at h
    cases hle : Nat.ble lo hi with
    | false => have := (ble_false_iff lo hi).mp hle; intro m h1 h2; omega
    | true =>
      rw [hle] at h; have hlo_le := (ble_true_iff lo hi).mp hle; dsimp only at h
      set mid := Nat.div (Nat.add lo hi) 2; set v := pIC mid k
      have hmid_lo : lo <= mid := by change lo <= (lo + hi) / 2; omega
      have hmid_hi : mid <= hi := by change (lo + hi) / 2 <= hi; omega
      cases hlt1 : Nat.ble (Nat.add v 1) target with
      | true =>
        rw [hlt1] at h; have hv_lt := (ble_succ_true_iff v target).mp hlt1
        cases hmh : Nat.beq mid hi with
        | true => have := (beq_true_iff mid hi).mp hmh; intro m _ h2; have := pICmn (k := k) (by omega : m <= mid); omega
        | false =>
          rw [hmh] at h; intro m h1 h2
          by_cases hcm : m <= mid
          · have := pICmn (k := k) hcm; omega
          · exact ih h m (by rw [nat_add_eq]; omega) h2
      | false =>
        rw [hlt1] at h
        cases hlt2 : Nat.ble (Nat.add target 1) v with
        | false => rw [hlt2] at h; exact Bool.noConfusion h
        | true =>
          rw [hlt2] at h; have ht_lt := (ble_succ_true_iff target v).mp hlt2
          cases hml : Nat.beq mid lo with
          | true => have := (beq_true_iff mid lo).mp hml; intro m h1 _; have := pICmn (k := k) (by omega : mid <= m); omega
          | false =>
            rw [hml] at h; have := (beq_false_iff mid lo).mp hml; intro m h1 h2
            by_cases hcm : mid <= m
            · have := pICmn (k := k) hcm; omega
            · exact ih h m h1 (by rw [nat_sub_eq]; omega)
private theorem no_root_of_hasRootIn_false {k target lo hi : Nat} (h : hasRootIn k target lo hi = false) :
    ∀ m, lo <= m -> m <= hi -> pIC m k ≠ target := by
  unfold hasRootIn at h
  cases hle : Nat.ble lo hi with
  | false => have := (ble_false_iff lo hi).mp hle; intro m h1 h2; omega
  | true =>
    rw [hle] at h; dsimp only at h; set vlo := pIC lo k
    cases hlt : Nat.ble (Nat.add target 1) vlo with
    | true => have := (ble_succ_true_iff target vlo).mp hlt; intro m h1 _; have := pICmn (k := k) h1; omega
    | false =>
      rw [hlt] at h
      cases heq : Nat.beq target vlo with
      | true => rw [heq] at h; exact Bool.noConfusion h
      | false =>
        rw [heq] at h; have hne := (beq_false_iff target vlo).mp heq; intro m h1 h2
        by_cases hm : m = lo
        · rw [hm]; exact Ne.symm hne
        · exact hasRootInAux_eq_false_sound h m (by rw [nat_add_eq]; omega) h2
private def upperMult (k a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => 1
  | false =>
    match Nat.ble a (Nat.mul b (Nat.pow 2 k)) with
    | true => 2
    | false =>
      match Nat.ble a (Nat.mul b (Nat.pow 3 k)) with
      | true => 3
      | false =>
        match Nat.ble a (Nat.mul b (Nat.pow 4 k)) with
        | true => 4
        | false =>
          match Nat.ble a (Nat.mul b (Nat.pow 8 k)) with
          | true => 8
          | false =>
            match Nat.ble a (Nat.mul b (Nat.pow 16 k)) with
            | true => 16
            | false => Nat.add (Nat.div a b) 1
private theorem le_mul_upperMult_pow {k a b : Nat} (hk : 1 <= k) (hb : 1 <= b) : a <= b * (upperMult k a b) ^ k := by
  unfold upperMult
  cases h1 : Nat.ble a b with
  | true => simpa [Nat.one_pow, Nat.mul_one] using (ble_true_iff a b).mp h1
  | false => cases h2 : Nat.ble a (Nat.mul b (Nat.pow 2 k)) with
    | true => exact (ble_true_iff _ _).mp h2
    | false => cases h3 : Nat.ble a (Nat.mul b (Nat.pow 3 k)) with
      | true => exact (ble_true_iff _ _).mp h3
      | false => cases h4 : Nat.ble a (Nat.mul b (Nat.pow 4 k)) with
        | true => exact (ble_true_iff _ _).mp h4
        | false => cases h8 : Nat.ble a (Nat.mul b (Nat.pow 8 k)) with
          | true => exact (ble_true_iff _ _).mp h8
          | false => cases h16 : Nat.ble a (Nat.mul b (Nat.pow 16 k)) with
            | true => exact (ble_true_iff _ _).mp h16
            | false =>
              change a <= b * (a / b + 1) ^ k
              have ha_le : a <= b * (a / b + 1) := by
                calc a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
                  _ <= b * (a / b) + b := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt a (by omega))) _
                  _ = b * (a / b + 1) := (Nat.mul_succ b (a / b)).symm
              exact Nat.le_trans ha_le (ml b (le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) hk)))
private theorem sol_le_upperMult_bound {k a b n m c : Nat} (hk : 1 <= k) (hb : 1 <= b) (hc : a <= b * c ^ k)
    (heq : b * pIC m k = a * pIC n k) : m + 1 <= c * (n + k) := by
  have hpow : b * (m + 1) ^ k <= b * (c * (n + k)) ^ k := by
    calc b * (m + 1) ^ k <= b * pIC m k := ml b (plpIC m k)
      _ = a * pIC n k := heq
      _ <= a * (n + k) ^ k := ml a (pIClp n k)
      _ <= b * c ^ k * (n + k) ^ k := mr ((n + k) ^ k) hc
      _ = b * (c * (n + k)) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
  have := lml hpow (by omega : 0 < b)
  by_contra hnot; have := Nat.pow_lt_pow_left (show c * (n + k) < m + 1 by omega) (by omega : k ≠ 0); omega
private def checkNoSolWith (k a b c n : Nat) : Bool :=
  let lhs := Nat.mul a (pIC n k)
  match Nat.beq (Nat.mod lhs b) 0 with
  | false => true
  | true =>
    let lo := Nat.add n k
    match hasRootIn k (Nat.div lhs b) lo (Nat.sub (Nat.mul c lo) 1) with | true => false | false => true
private theorem no_sol_of_checkNoSolWith {k a b c n : Nat} (hk : 1 <= k) (hb : 1 <= b) (hc : a <= b * c ^ k)
    (h : checkNoSolWith k a b c n = true) :
    ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  intro m hnm heq; rw [← pICeq, ← pICeq] at heq
  unfold checkNoSolWith at h; dsimp only at h
  have hmod : Nat.mod (Nat.mul a (pIC n k)) b = 0 := by change (a * pIC n k) % b = 0; rw [← heq, Nat.mul_mod_right]
  rw [(beq_true_iff _ _).mpr hmod] at h
  cases hroot : hasRootIn k (Nat.div (Nat.mul a (pIC n k)) b) (Nat.add n k) (Nat.sub (Nat.mul c (Nat.add n k)) 1) with
  | true => rw [hroot] at h; exact Bool.noConfusion h
  | false =>
    have hm_hi : m <= Nat.sub (Nat.mul c (Nat.add n k)) 1 := by have := sol_le_upperMult_bound hk hb hc heq; change m <= c * (n + k) - 1; omega
    exact no_root_of_hasRootIn_false hroot m hnm hm_hi (by change pIC m k = (a * pIC n k) / b; rw [← heq, Nat.mul_div_cancel_left _ (by omega)])
private def checkRangeBinFromAux (k a b c start : Nat) : Nat -> Bool
  | 0 => true
  | len + 1 => match checkNoSolWith k a b c (Nat.add start len) with | true => checkRangeBinFromAux k a b c start len | false => false
private theorem checkRangeBinFromAux_sound {k a b c start len : Nat} (hk : 1 <= k) (hb : 1 <= b) (hc : a <= b * c ^ k)
    (h : checkRangeBinFromAux k a b c start len = true) :
    ∀ n, start <= n -> n < start + len -> ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  induction len with
  | zero => intro n h1 h2; omega
  | succ len ih =>
    unfold checkRangeBinFromAux at h
    cases hcur : checkNoSolWith k a b c (Nat.add start len) with
    | false => rw [hcur] at h; exact Bool.noConfusion h
    | true =>
      rw [hcur] at h; intro n h1 h2 m hnm
      by_cases hlt : n < start + len
      · exact ih h n h1 hlt m hnm
      · rw [show n = start + len by omega] at hnm ⊢; exact no_sol_of_checkNoSolWith hk hb hc hcur m hnm
private def sweepAux (k a b N0 : Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n, pn, m, pm =>
    let lhs := Nat.mul a pn; let rhs := Nat.mul b pm
    match Nat.ble (Nat.add lhs 1) rhs with
    | true => match Nat.ble N0 (Nat.add n 1) with
      | true => true
      | false =>
        let n' := Nat.add n 1; let pn' := Nat.div (Nat.mul pn (Nat.add n' k)) n'
        match Nat.ble (Nat.add n' k) m with
        | true => sweepAux k a b N0 fuel n' pn' m pm
        | false => let m' := Nat.add m 1; sweepAux k a b N0 fuel n' pn' m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
    | false => match Nat.ble (Nat.add rhs 1) lhs with
      | true => let m' := Nat.add m 1; sweepAux k a b N0 fuel n pn m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
      | false => false
private theorem sweepAux_sound {k a b N0 fuel n pn m pm : Nat}
    (hpn : pn = pIC n k) (hpm : pm = pIC m k) (hlo : n + k <= m)
    (hinv : ∀ m', n + k <= m' -> m' < m -> b * pIC m' k < a * pIC n k)
    (hs : sweepAux k a b N0 fuel n pn m pm = true) :
    ∀ n', n <= n' -> n' < N0 -> ∀ m', n' + k <= m' -> b * pI m' k ≠ a * pI n' k := by
  induction fuel generalizing n pn m pm with
  | zero => unfold sweepAux at hs; exact Bool.noConfusion hs
  | succ fuel ih =>
    unfold sweepAux at hs; dsimp only at hs
    set lhs := Nat.mul a pn; set rhs := Nat.mul b pm
    have hlhs : lhs = a * pIC n k := by change a * pn = _; rw [hpn]
    have hrhs : rhs = b * pIC m k := by change b * pm = _; rw [hpm]
    cases hlt : Nat.ble (Nat.add lhs 1) rhs with
    | true =>
      rw [hlt] at hs; have hlt_nat : a * pIC n k < b * pIC m k := by have := (ble_succ_true_iff lhs rhs).mp hlt; omega
      have hcur : ∀ m', n + k <= m' -> b * pI m' k ≠ a * pI n k := by
        intro m' hm'; rw [← pICeq, ← pICeq]
        by_cases hcmp : m' < m
        · have := hinv m' hm' hcmp; omega
        · have := ml b (pICmn (k := k) (by omega : m <= m')); omega
      cases hstop : Nat.ble N0 (Nat.add n 1) with
      | true => have hstop_le : N0 <= n + 1 := (ble_true_iff N0 (Nat.add n 1)).mp hstop; intro n' hn1 hn2 m' hm'; rw [show n' = n by omega] at hm' ⊢; exact hcur m' hm'
      | false =>
        rw [hstop] at hs
        have hpn' : Nat.div (Nat.mul pn (Nat.add (Nat.add n 1) k)) (Nat.add n 1) = pIC (n + 1) k := by rw [hpn]; exact pICnx n k
        cases hmlo : Nat.ble (Nat.add (Nat.add n 1) k) m with
        | true =>
          rw [hmlo] at hs; have hlo' : n + 1 + k <= m := (ble_true_iff _ _).mp hmlo
          have hinv' : ∀ m', n + 1 + k <= m' -> m' < m -> b * pIC m' k < a * pIC (n + 1) k := fun m' hm1 hm2 => by
            have := hinv m' (by omega) hm2; have := ml a (pICmn (k := k) (by omega : n <= n + 1)); omega
          have htail := ih hpn' hpm hlo' hinv' hs; intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
        | false =>
          rw [hmlo] at hs; have hlt_m : m < n + 1 + k := (ble_false_iff (Nat.add (Nat.add n 1) k) m).mp hmlo
          have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = pIC (m + 1) k := by rw [hpm]; exact pICnx m k
          have htail := ih hpn' hpm' (by omega) (fun _ h1 h2 => by omega) hs; intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
    | false =>
      rw [hlt] at hs
      cases hgt : Nat.ble (Nat.add rhs 1) lhs with
      | false => rw [hgt] at hs; exact Bool.noConfusion hs
      | true =>
        rw [hgt] at hs; have hgt_nat : b * pIC m k < a * pIC n k := by have := (ble_succ_true_iff rhs lhs).mp hgt; omega
        have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = pIC (m + 1) k := by rw [hpm]; exact pICnx m k
        refine ih hpn hpm' (by omega) (fun m' hm1 hm2 => ?_) hs
        by_cases hcmp : m' < m
        · exact hinv m' hm1 hcmp
        · rw [show m' = m by omega]; exact hgt_nat
private def checkRange (k a b N0 : Nat) : Bool := match Nat.beq N0 0 with
  | true => true
  | false => sweepAux k a b N0 (Nat.add (Nat.add N0 (Nat.mul (upperMult k a b) (Nat.add N0 k))) 1) 0 (pIC 0 k) k (pIC k k)
private theorem no_sol_lt_of_decide {k a b N0 : Nat} (h : checkRange k a b N0 = true) :
    ∀ n < N0, ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  unfold checkRange at h
  cases h0 : Nat.beq N0 0 with
  | true => have := (beq_true_iff N0 0).mp h0; intro n hn; omega
  | false => rw [h0] at h; intro n hn; exact sweepAux_sound rfl rfl (by omega) (fun _ h1 h2 => by omega) h n (Nat.zero_le n) hn
private theorem no_pow_sol_lt_of_decide {k A B d N0 : Nat} (h : checkRange k (A ^ d) (B ^ d) N0 = true) :
    ∀ n < N0, ∀ m, n + k <= m -> B ^ d * pI m k ≠ A ^ d * pI n k := no_sol_lt_of_decide h
private def ceilDiv (a b : Nat) : Nat := Nat.div (Nat.add a (Nat.sub b 1)) b
private def isqrtBoundsAux (a : Nat) : Nat -> Nat -> Nat -> Nat × Nat
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    match Nat.ble (Nat.add lo 1) hi with
    | false => (lo, hi)
    | true =>
      let mid := Nat.div (Nat.add (Nat.add lo hi) 1) 2
      match Nat.ble (Nat.mul mid mid) a with
      | true => isqrtBoundsAux a fuel mid hi
      | false => isqrtBoundsAux a fuel lo (Nat.sub mid 1)
private def isqrtBounds (a : Nat) : Nat × Nat := isqrtBoundsAux a 34 0 a
private def ceilSqrtB (a : Nat) : Nat := let s := (isqrtBounds a).1; match Nat.ble (Nat.add (Nat.mul s s) 1) a with | true => Nat.add s 1 | false => s
private def floorSqrtB (a : Nat) : Nat := (isqrtBounds a).2
private lemma ceilDiv_le {a b x : Nat} (hb : 1 <= b) (h : a <= b * x) : ceilDiv a b <= x := by
  change (a + (b - 1)) / b <= x; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
private lemma isqrtBoundsAux_sound {a fuel lo hi : Nat} (hlo : lo * lo <= a) (hhi : a < (hi + 1) * (hi + 1)) :
    (isqrtBoundsAux a fuel lo hi).1 * (isqrtBoundsAux a fuel lo hi).1 <= a ∧
    a < ((isqrtBoundsAux a fuel lo hi).2 + 1) * ((isqrtBoundsAux a fuel lo hi).2 + 1) := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    unfold isqrtBoundsAux
    cases hcmp : Nat.ble (Nat.add lo 1) hi with
    | false => exact ⟨hlo, hhi⟩
    | true =>
      dsimp only; set mid := Nat.div (Nat.add (Nat.add lo hi) 1) 2
      cases hsq : Nat.ble (Nat.mul mid mid) a with
      | true => exact ih ((ble_true_iff _ _).mp hsq) hhi
      | false =>
        have hgt : a < mid * mid := (ble_false_iff (Nat.mul mid mid) a).mp hsq
        have hle : lo + 1 <= hi := (ble_true_iff (Nat.add lo 1) hi).mp hcmp
        have hmid1 : 1 <= mid := by change 1 <= (lo + hi + 1) / 2; omega
        exact ih hlo (by rwa [show Nat.sub mid 1 + 1 = mid by change mid - 1 + 1 = mid; omega])
private lemma ceilSqrtB_le {a x : Nat} (h : a <= x * x) : ceilSqrtB a <= x := by
  have hbnd : (isqrtBounds a).1 * (isqrtBounds a).1 <= a := (isqrtBoundsAux_sound (a := a) (fuel := 34) (lo := 0) (hi := a) (by omega) (by nlinarith)).1
  unfold ceilSqrtB; dsimp only; set s := (isqrtBounds a).1
  have hs : s <= x := by by_contra hgt; have := Nat.mul_le_mul (by omega : x + 1 <= s) (by omega : x + 1 <= s); nlinarith
  cases hb : Nat.ble (Nat.add (Nat.mul s s) 1) a with
  | false => exact hs
  | true =>
    have hlt : s * s < a := (ble_succ_true_iff (Nat.mul s s) a).mp hb
    change s + 1 <= x; by_contra hge; rw [show s = x by omega] at hlt; omega
private lemma le_floorSqrtB {a x : Nat} (h : x * x <= a) : x <= floorSqrtB a := by
  have hbnd : a < ((isqrtBounds a).2 + 1) * ((isqrtBounds a).2 + 1) := (isqrtBoundsAux_sound (a := a) (fuel := 34) (lo := 0) (hi := a) (by omega) (by nlinarith)).2
  change x <= (isqrtBounds a).2
  by_contra hgt; have := Nat.mul_le_mul (by omega : (isqrtBounds a).2 + 1 <= x) (by omega : (isqrtBounds a).2 + 1 <= x); nlinarith
private def checkHStep (k a b c N_lo N_hi a_t b_t gap K_lo K_hi h : Nat) : Bool :=
  let t_lo := match Nat.beq gap 1 with | true => ceilDiv K_lo h | false => ceilSqrtB (ceilDiv K_lo h)
  let t_hi := match Nat.beq gap 1 with | true => Nat.div K_hi h | false => floorSqrtB (Nat.div K_hi h)
  match Nat.ble b_t t_hi with
  | false => true
  | true =>
    let n_lo := match Nat.ble t_lo b_t with
      | true => N_lo
      | false => let raw := ceilDiv (Nat.sub t_lo b_t) a_t; match Nat.ble N_lo raw with | true => raw | false => N_lo
    let raw_hi := Nat.div (Nat.sub t_hi b_t) a_t
    let n_hi := match Nat.ble raw_hi (Nat.sub N_hi 1) with | true => raw_hi | false => Nat.sub N_hi 1
    match Nat.ble n_lo n_hi with | false => true | true => checkRangeBinFromAux k a b c n_lo (Nat.add (Nat.sub n_hi n_lo) 1)
private theorem checkHStep_sound {k a b c N_lo N_hi a_t b_t gap K_lo K_hi h n : Nat}
    (hk : 1 <= k) (hb : 1 <= b) (hc : a <= b * c ^ k) (hat : 1 <= a_t) (hh : 1 <= h)
    (hgap : gap = 1 ∨ gap = 2) (hn1 : N_lo <= n) (hn2 : n < N_hi)
    (hK1 : K_lo <= h * (a_t * n + b_t) ^ gap) (hK2 : h * (a_t * n + b_t) ^ gap <= K_hi)
    (hchk : checkHStep k a b c N_lo N_hi a_t b_t gap K_lo K_hi h = true) :
    ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  unfold checkHStep at hchk; dsimp only at hchk; set t := a_t * n + b_t
  set t_lo := match Nat.beq gap 1 with | true => ceilDiv K_lo h | false => ceilSqrtB (ceilDiv K_lo h)
  set t_hi := match Nat.beq gap 1 with | true => Nat.div K_hi h | false => floorSqrtB (Nat.div K_hi h)
  have ht_bounds : t_lo <= t ∧ t <= t_hi := by
    rcases hgap with rfl | rfl
    · simp only [pow_one] at hK1 hK2
      exact ⟨ceilDiv_le hh hK1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hK2)⟩
    · exact ⟨ceilSqrtB_le (ceilDiv_le hh (by simpa [sq] using hK1)),
        le_floorSqrtB ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm, ← sq]; exact hK2))⟩
  rw [(ble_true_iff b_t t_hi).mpr (by omega)] at hchk; dsimp only at hchk
  set n_lo := match Nat.ble t_lo b_t with
    | true => N_lo | false => let raw := ceilDiv (Nat.sub t_lo b_t) a_t; match Nat.ble N_lo raw with | true => raw | false => N_lo
  set raw_hi := Nat.div (Nat.sub t_hi b_t) a_t
  set n_hi := match Nat.ble raw_hi (Nat.sub N_hi 1) with | true => raw_hi | false => Nat.sub N_hi 1
  have hn_lo : n_lo <= n := by
    dsimp only [n_lo]
    cases hb1 : Nat.ble t_lo b_t with
    | true => exact hn1
    | false =>
      have hgt : b_t < t_lo := (ble_false_iff t_lo b_t).mp hb1
      have hraw : ceilDiv (Nat.sub t_lo b_t) a_t <= n := ceilDiv_le hat (by change t_lo - b_t <= a_t * n; omega)
      cases Nat.ble N_lo (ceilDiv (Nat.sub t_lo b_t) a_t) with | true => exact hraw | false => exact hn1
  have hn_hi : n <= n_hi := by
    have hraw_hi : n <= raw_hi := by change n <= (t_hi - b_t) / a_t; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    dsimp only [n_hi]; cases Nat.ble raw_hi (Nat.sub N_hi 1) with | true => exact hraw_hi | false => change n <= N_hi - 1; omega
  rw [(ble_true_iff n_lo n_hi).mpr (by omega)] at hchk
  exact checkRangeBinFromAux_sound hk hb hc hchk n hn_lo (by change n < n_lo + (n_hi - n_lo + 1); omega)
private def checkHRangeAux (k a b c N_lo N_hi a_t b_t gap K_lo K_hi : Nat) : Nat -> Nat -> Bool
  | _, 0 => true
  | h, len + 1 => match checkHStep k a b c N_lo N_hi a_t b_t gap K_lo K_hi h with
    | false => false | true => checkHRangeAux k a b c N_lo N_hi a_t b_t gap K_lo K_hi (Nat.add h 1) len
private theorem checkHRangeAux_sound {k a b c N_lo N_hi a_t b_t gap K_lo K_hi h_lo len : Nat}
    (hk : 1 <= k) (hb : 1 <= b) (hc : a <= b * c ^ k) (hat : 1 <= a_t) (hhlo : 1 <= h_lo) (hgap : gap = 1 ∨ gap = 2)
    (hchk : checkHRangeAux k a b c N_lo N_hi a_t b_t gap K_lo K_hi h_lo len = true) :
    ∀ h, h_lo <= h -> h < h_lo + len -> ∀ n, N_lo <= n -> n < N_hi ->
      K_lo <= h * (a_t * n + b_t) ^ gap -> h * (a_t * n + b_t) ^ gap <= K_hi ->
      ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  induction len generalizing h_lo with
  | zero => intro h h1 h2; omega
  | succ len ih =>
    unfold checkHRangeAux at hchk
    cases hst : checkHStep k a b c N_lo N_hi a_t b_t gap K_lo K_hi h_lo with
    | false => rw [hst] at hchk; exact Bool.noConfusion hchk
    | true =>
      rw [hst] at hchk; intro h h1 h2 n hn1 hn2 hK1 hK2
      by_cases heq : h = h_lo
      · subst heq; exact checkHStep_sound hk hb hc hat hhlo hgap hn1 hn2 hK1 hK2 hst
      · exact ih (by rw [nat_add_eq]; omega) hchk h (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega) n hn1 hn2 hK1 hK2
private def evalL (cs : List Nat) (s : Nat) : Nat := cs.foldr (fun c acc => c + s * acc) 0
private def evalLMod (cs : List Nat) (s m : Nat) : Nat :=
  cs.foldr (fun c acc => (c + s * acc) % m) 0
private def addL : List Nat -> List Nat -> List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addL as bs
private def scL (c : Nat) : List Nat -> List Nat
  | [] => []
  | a :: as => (c * a) :: scL c as
private def mulL : List Nat -> List Nat -> List Nat
  | [], _ => []
  | a :: as, bs => addL (scL a bs) (0 :: mulL as bs)
private def shiftL : Nat -> List Nat -> List Nat
  | 0, as => as
  | n + 1, as => 0 :: shiftL n as
private def compLinearL (cs : List Nat) (c0 c1 : Nat) : List Nat :=
  cs.foldr (fun c acc => addL [c] (mulL [c0, c1] acc)) []
private def compShiftL (cs : List Nat) (s0 : Nat) : List Nat := compLinearL cs s0 1
private def allZeroL : List Nat -> Bool
  | [] => true
  | a :: as => Nat.beq a 0 && allZeroL as
private def eqPadL : List Nat -> List Nat -> Bool
  | [], bs => allZeroL bs
  | a :: as, [] => Nat.beq a 0 && allZeroL as
  | a :: as, b :: bs => Nat.beq a b && eqPadL as bs
private def lePadL : List Nat -> List Nat -> Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && allZeroL as
  | a :: as, b :: bs => Nat.ble a b && lePadL as bs
private lemma evalL_nil (s : Nat) : evalL [] s = 0 := rfl
private lemma evalL_cons (c : Nat) (cs : List Nat) (s : Nat) : evalL (c :: cs) s = c + s * evalL cs s := rfl
private lemma evalL_mod (cs : List Nat) (s m : Nat) : evalL cs s % m = evalLMod cs (s % m) m % m := by
  induction cs with
  | nil => simp [evalL, evalLMod]
  | cons c cs ih =>
    rw [evalL_cons]
    have hstep : evalLMod (c :: cs) (s % m) m = (c + (s % m) * evalLMod cs (s % m) m) % m := rfl; rw [hstep, Nat.mod_mod]
    calc (c + s * evalL cs s) % m
        = (c % m + (s % m * (evalL cs s % m)) % m) % m := by rw [Nat.add_mod, Nat.mul_mod]
      _ = (c % m + (s % m * (evalLMod cs (s % m) m % m)) % m) % m := by rw [ih]
      _ = (c % m + (s % m * evalLMod cs (s % m) m) % m) % m := by
          congr 1; rw [Nat.mul_mod (s % m) (evalLMod cs (s % m) m), Nat.mod_mod]
      _ = (c + s % m * evalLMod cs (s % m) m) % m := (Nat.add_mod _ _ _).symm
private lemma evalL_addL (as bs : List Nat) (s : Nat) : evalL (addL as bs) s = evalL as s + evalL bs s := by
  induction as generalizing bs with
  | nil => simp [addL, evalL]
  | cons a as ih =>
    cases bs with
    | nil => simp [addL, evalL]
    | cons b bs => simp only [addL, evalL_cons, ih]; ring
private lemma evalL_scaleL (c : Nat) (as : List Nat) (s : Nat) : evalL (scL c as) s = c * evalL as s := by
  induction as with
  | nil => simp [scL, evalL]
  | cons a as ih => simp only [scL, evalL_cons, ih]; ring
private lemma evalL_mulL (as bs : List Nat) (s : Nat) : evalL (mulL as bs) s = evalL as s * evalL bs s := by
  induction as with
  | nil => simp [mulL, evalL]
  | cons a as ih => simp only [mulL, evalL_addL, evalL_scaleL, evalL_cons, ih]; ring
private lemma evalL_shiftL (n : Nat) (as : List Nat) (s : Nat) : evalL (shiftL n as) s = s ^ n * evalL as s := by
  induction n with
  | zero => simp [shiftL]
  | succ n ih => simp only [shiftL, evalL_cons, ih]; ring
private lemma evalL_compLinearL (cs : List Nat) (c0 c1 u : Nat) :
    evalL (compLinearL cs c0 c1) u = evalL cs (c0 + c1 * u) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [compLinearL, List.foldr_cons] at ih ⊢; rw [evalL_addL, evalL_mulL, ih]
    simp only [evalL_cons, evalL_nil]; ring
private lemma evalL_compShiftL (cs : List Nat) (s0 u : Nat) :
    evalL (compShiftL cs s0) u = evalL cs (s0 + u) := by
  simpa [compShiftL] using evalL_compLinearL cs s0 1 u
private lemma allZeroL_sound {as : List Nat} (h : allZeroL as = true) (s : Nat) : evalL as s = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [allZeroL, Bool.and_eq_true, Nat.beq_eq] at h; simp [evalL_cons, h.1, ih h.2]
private lemma eqPadL_sound {as bs : List Nat} (h : eqPadL as bs = true) (s : Nat) : evalL as s = evalL bs s := by
  induction as generalizing bs with
  | nil => exact (allZeroL_sound h s).symm
  | cons a as ih =>
    cases bs with
    | nil => simp only [eqPadL, Bool.and_eq_true, Nat.beq_eq] at h; simp [evalL_cons, evalL_nil, h.1, allZeroL_sound h.2 s]
    | cons b bs => simp only [eqPadL, Bool.and_eq_true, Nat.beq_eq] at h; simp [evalL_cons, h.1, ih h.2]
private lemma lePadL_sound {as bs : List Nat} (h : lePadL as bs = true) (s : Nat) : evalL as s <= evalL bs s := by
  induction as generalizing bs with
  | nil => simp [evalL]
  | cons a as ih =>
    cases bs with
    | nil => simp only [lePadL, Bool.and_eq_true, Nat.beq_eq] at h; simp [evalL_cons, h.1, allZeroL_sound h.2 s]
    | cons b bs => simp only [lePadL, Bool.and_eq_true, Nat.ble_eq] at h; simp only [evalL_cons]; have := ml s (ih h.2); omega
private structure NPoly where
  pos : List Nat
  neg : List Nat
namespace NPoly
private def add (P Q : NPoly) : NPoly := ⟨addL P.pos Q.pos, addL P.neg Q.neg⟩
private def sub (P Q : NPoly) : NPoly := ⟨addL P.pos Q.neg, addL P.neg Q.pos⟩
private def scale (c : Nat) (P : NPoly) : NPoly := ⟨scL c P.pos, scL c P.neg⟩
private def shift (n : Nat) (P : NPoly) : NPoly := ⟨shiftL n P.pos, shiftL n P.neg⟩
private def mul (P Q : NPoly) : NPoly :=
  ⟨addL (mulL P.pos Q.pos) (mulL P.neg Q.neg), addL (mulL P.pos Q.neg) (mulL P.neg Q.pos)⟩
private def pow (P : NPoly) : Nat -> NPoly
  | 0 => ⟨[1], []⟩
  | d + 1 => mul P (pow P d)
private def prodSub : List Nat -> NPoly
  | [] => ⟨[1], []⟩
  | a :: as => mul ⟨[0, 1], [a]⟩ (prodSub as)
private def compLinear (P : NPoly) (c0 c1 : Nat) : NPoly :=
  ⟨compLinearL P.pos c0 c1, compLinearL P.neg c0 c1⟩
private def compShift (P : NPoly) (s0 : Nat) : NPoly := ⟨compShiftL P.pos s0, compShiftL P.neg s0⟩
private def eqB (P Q : NPoly) : Bool := eqPadL (addL P.pos Q.neg) (addL Q.pos P.neg)
private def nonnegB (P : NPoly) : Bool := lePadL P.neg P.pos
private def posB (P : NPoly) : Bool := nonnegB P && Nat.blt (P.neg.headD 0) (P.pos.headD 0)
private def mono (c d : Nat) : NPoly := ⟨shiftL d [c], []⟩
private def eval (P : NPoly) (s : Nat) : Nat := evalL P.pos s - evalL P.neg s
private lemma eqB_sound {P Q : NPoly} (h : eqB P Q = true) (s : Nat) :
    evalL P.pos s + evalL Q.neg s = evalL Q.pos s + evalL P.neg s := by
  have heq := eqPadL_sound h s; rwa [evalL_addL, evalL_addL] at heq
private lemma nonnegB_shift_sound {P : NPoly} {s0 : Nat}
    (h : nonnegB (compShift P s0) = true) {s : Nat} (hs : s0 <= s) :
    evalL P.neg s <= evalL P.pos s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hle := lePadL_sound h u; dsimp only [compShift] at hle
  rwa [evalL_compShiftL, evalL_compShiftL] at hle
private lemma posB_shift_sound {P : NPoly} {s0 : Nat}
    (h : posB (compShift P s0) = true) {s : Nat} (hs : s0 <= s) :
    evalL P.neg s < evalL P.pos s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [posB, nonnegB, compShift, Bool.and_eq_true, Nat.blt_eq] at h; rw [← evalL_compShiftL P.neg s0 u, ← evalL_compShiftL P.pos s0 u]
  cases hn : compShiftL P.neg s0 with
  | nil =>
    cases hp : compShiftL P.pos s0 with
    | nil => simp [hn, hp] at h
    | cons p ps =>
      rw [hn, hp] at h; simp only [List.headD] at h
      simp only [evalL_nil, evalL_cons]; omega
  | cons n ns =>
    cases hp : compShiftL P.pos s0 with
    | nil => rw [hn, hp] at h; simp [List.headD] at h
    | cons p ps =>
      rw [hn, hp] at h
      have h1 := h.1; have h2 := h.2
      simp only [List.headD] at h2
      simp only [lePadL, Bool.and_eq_true] at h1
      have := ml u (lePadL_sound h1.2 u)
      simp only [evalL_cons]; omega
private lemma mul_add_eval {P Q : NPoly} {u v s : Nat}
    (hu : u + evalL P.neg s = evalL P.pos s) (hv : v + evalL Q.neg s = evalL Q.pos s) :
    u * v + evalL (mul P Q).neg s = evalL (mul P Q).pos s := by
  simp only [mul, evalL_addL, evalL_mulL, ← hu, ← hv]; ring
private lemma pow_add_eval {P : NPoly} {u s : Nat} (d : Nat)
    (hu : u + evalL P.neg s = evalL P.pos s) :
    u ^ d + evalL (pow P d).neg s = evalL (pow P d).pos s := by
  induction d with
  | zero => simp [pow, evalL]
  | succ d ih => rw [pow_succ']; exact mul_add_eval hu ih
end NPoly
private def pSV (roots : List Nat) (s : Nat) : Nat := roots.foldr (fun a acc => (s - a) * acc) 1
private lemma prodSubVal_le_pow (roots : List Nat) (s : Nat) : pSV roots s <= s ^ roots.length := by
  induction roots with
  | nil => simp [pSV]
  | cons a as ih =>
    simp only [pSV, List.foldr_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le s a) ih
private lemma prodSub_add_eval (roots : List Nat) {s : Nat} (hs : ∀ a ∈ roots, a <= s) :
    pSV roots s + evalL (NPoly.prodSub roots).neg s = evalL (NPoly.prodSub roots).pos s := by
  induction roots with
  | nil => simp [pSV, NPoly.prodSub, evalL]
  | cons a as ih =>
    have ha := hs a (List.mem_cons_self ..)
    have h1 : (s - a) + evalL ([a] : List Nat) s = evalL ([0, 1] : List Nat) s := by
      simp only [evalL_cons, evalL_nil]; omega
    exact NPoly.mul_add_eval h1 (ih fun b hb => hs b (List.mem_cons_of_mem a hb))
private def oddRoots (h : Nat) : List Nat := (List.range h).map (fun i => (i + 1) ^ 2)
private def eRt (h : Nat) : List Nat := (List.range h).map (fun i => (2 * i + 1) ^ 2)
private lemma prodSubVal_append (as bs : List Nat) (s : Nat) :
    pSV (as ++ bs) s = pSV as s * pSV bs s := by
  induction as with
  | nil => simp [pSV]
  | cons a as ih => simp only [List.cons_append, pSV, List.foldr_cons] at ih ⊢; rw [ih]; ring
private lemma prodInterval_odd_aux (h : Nat) :
    ∀ t, h + 1 <= t ->
      ∏ i ∈ Ioc (t - (h + 1)) (t + h), i = t * pSV (oddRoots h) (t * t) := by
  induction h with
  | zero =>
    intro t ht
    have hset : Ioc (t - 1) t = {t} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    simp [hset, oddRoots, pSV]
  | succ h ih =>
    intro t ht
    have hset : Ioc (t - (h + 2)) (t + (h + 1)) =
        insert (t - (h + 1)) (insert (t + h + 1) (Ioc (t - (h + 1)) (t + h))) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : t + h + 1 ∉ Ioc (t - (h + 1)) (t + h) := by simp [mem_Ioc]
    have hnot2 : t - (h + 1) ∉ insert (t + h + 1) (Ioc (t - (h + 1)) (t + h)) := by
      simp only [mem_insert, mem_Ioc]; omega
    rw [hset, prod_insert hnot2, prod_insert hnot1, ih t (by omega)]
    have hroots : oddRoots (h + 1) = oddRoots h ++ [(h + 1) ^ 2] := by simp [oddRoots, List.range_succ]
    rw [hroots, prodSubVal_append]; simp only [pSV, List.foldr_cons, List.foldr_nil, mul_one]
    have hdiff : (t - (h + 1)) * (t + h + 1) = t * t - (h + 1) ^ 2 := by
      set a := t - (h + 1)
      have hsub : t = a + (h + 1) := by omega
      have : a * (t + h + 1) + (h + 1) ^ 2 = t * t := by rw [hsub]; ring
      omega
    calc (t - (h + 1)) * ((t + h + 1) * (t * pSV (oddRoots h) (t * t)))
        = t * (pSV (oddRoots h) (t * t) * ((t - (h + 1)) * (t + h + 1))) := by ring
      _ = t * (pSV (oddRoots h) (t * t) * (t * t - (h + 1) ^ 2)) := by rw [hdiff]
private lemma prodInterval_odd_eq (x h : Nat) :
    pI x (2 * h + 1) = (x + h + 1) * pSV (oddRoots h) ((x + h + 1) ^ 2) := by
  have h1 := prodInterval_odd_aux h (x + h + 1) (by omega)
  rw [show x + h + 1 - (h + 1) = x by omega, show x + h + 1 + h = x + (2 * h + 1) by omega, ← sq] at h1
  exact h1
private lemma prodInterval_even_aux (h : Nat) :
    ∀ m, h <= m ->
      2 ^ (2 * h) * (∏ i ∈ Ioc (m - h) (m + h), i) =
        pSV (eRt h) ((2 * m + 1) ^ 2) := by
  induction h with
  | zero => intro m _; simp [eRt, pSV]
  | succ h ih =>
    intro m hm
    have hset : Ioc (m - (h + 1)) (m + (h + 1)) =
        insert (m - h) (insert (m + h + 1) (Ioc (m - h) (m + h))) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : m + h + 1 ∉ Ioc (m - h) (m + h) := by simp [mem_Ioc]
    have hnot2 : m - h ∉ insert (m + h + 1) (Ioc (m - h) (m + h)) := by
      simp only [mem_insert, mem_Ioc]; omega
    rw [hset, prod_insert hnot2, prod_insert hnot1]
    have hroots : eRt (h + 1) = eRt h ++ [(2 * h + 1) ^ 2] := by simp [eRt, List.range_succ]
    rw [hroots, prodSubVal_append]; simp only [pSV, List.foldr_cons, List.foldr_nil, mul_one]
    have hdiff : 4 * (m - h) * (m + h + 1) = (2 * m + 1) ^ 2 - (2 * h + 1) ^ 2 := by
      set a := m - h
      have hsub : m = a + h := by omega
      have : 4 * a * (m + h + 1) + (2 * h + 1) ^ 2 = (2 * m + 1) ^ 2 := by rw [hsub]; ring
      omega
    have hpow : 2 ^ (2 * (h + 1)) = 4 * 2 ^ (2 * h) := by rw [show 2 * (h + 1) = 2 * h + 2 by omega, pow_add]; ring
    rw [hpow]
    calc 4 * 2 ^ (2 * h) * ((m - h) * ((m + h + 1) * ∏ i ∈ Ioc (m - h) (m + h), i))
        = (2 ^ (2 * h) * ∏ i ∈ Ioc (m - h) (m + h), i) * (4 * (m - h) * (m + h + 1)) := by ring
      _ = pSV (eRt h) ((2 * m + 1) ^ 2) * ((2 * m + 1) ^ 2 - (2 * h + 1) ^ 2) := by rw [ih m (by omega), hdiff]
private lemma prodInterval_even_eq (x h : Nat) :
    2 ^ (2 * h) * pI x (2 * h) = pSV (eRt h) ((2 * x + 2 * h + 1) ^ 2) := by
  have h1 := prodInterval_even_aux h (x + h) (by omega)
  rw [show x + h - h = x by omega, show x + h + h = x + 2 * h by omega,
    show 2 * (x + h) + 1 = 2 * x + 2 * h + 1 by omega] at h1
  exact h1
private lemma oddRoots_le {h t : Nat} (ht : h + 1 <= t) : ∀ a ∈ oddRoots h, a <= t ^ 2 := by
  intro a ha; simp only [oddRoots, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha; exact pl (by omega) 2
private lemma evenRoots_le {h t : Nat} (ht : 2 * h + 1 <= t) : ∀ a ∈ eRt h, a <= t ^ 2 := by
  intro a ha; simp only [eRt, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha; exact pl (by omega) 2
private lemma dvd_sub_of_mod_eq {a b m : Nat} (hle : b <= a) (hmod : a % m = b % m) : m ∣ a - b := by
  have ha := Nat.div_add_mod a m; have hb := Nat.div_add_mod b m
  have hq : b / m <= a / m := by
    by_cases hm : m = 0
    · subst hm; simp
    · exact Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  have h1 : m * (a / m - b / m) + m * (b / m) = m * (a / m) := by rw [← Nat.mul_add, Nat.sub_add_cancel hq]
  omega
private lemma two_dvd_mul_add_odd (x h : Nat) : 2 ∣ x * (x + (2 * h + 1)) := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a * (a + a + (2 * h + 1)), by ring⟩
  · exact ⟨(2 * a + 1) * (a + h + 1), by ring⟩
private lemma two_dvd_h_succ (h : Nat) : 2 ∣ h * (h + 1) := by
  rcases Nat.even_or_odd h with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a * (a + a + 1), by ring⟩
  · exact ⟨(2 * a + 1) * (a + 1), by ring⟩
private lemma even_sq_eq_1_add_8w (x h : Nat) :
    (2 * x + 2 * h + 1) ^ 2 = 1 + 8 * (x * (x + (2 * h + 1)) / 2 + h * (h + 1) / 2) := by
  have h1 := Nat.mul_div_cancel' (two_dvd_mul_add_odd x h)
  have h2 := Nat.mul_div_cancel' (two_dvd_h_succ h)
  linarith [show (2 * x + 2 * h + 1) ^ 2 = 1 + 4 * (x * (x + (2 * h + 1))) + 4 * (h * (h + 1)) by ring]
private lemma half_w_mod (x h m : Nat) :
    (x * (x + (2 * h + 1)) / 2 + h * (h + 1) / 2) % m =
      ((x % (2 * m)) * ((x % (2 * m)) + (2 * h + 1)) / 2 + h * (h + 1) / 2) % m := by
  by_cases hm : m = 0
  · subst hm; simp
  · set r := x % (2 * m); set q := x / (2 * m)
    have hx : x = 2 * m * q + r := (Nat.div_add_mod x (2 * m)).symm
    have hprod : x * (x + (2 * h + 1)) =
        2 * (m * (q * (2 * m * q + 2 * r + (2 * h + 1)))) + r * (r + (2 * h + 1)) := by rw [hx]; ring
    rw [hprod, Nat.mul_add_div (by omega : 0 < 2), Nat.add_assoc, Nat.mul_add_mod]
private lemma dvd_even_w_of_check {U_p Qw : NPoly} {h a2 modFin : Nat}
    (hm : 1 <= modFin)
    (hLin : NPoly.eqB (NPoly.compLinear U_p 1 8) (NPoly.scale (2 ^ a2) Qw) = true)
    (hMod : (List.range (2 * modFin)).all (fun r =>
      let w := (r * (r + (2 * h + 1)) / 2 + h * (h + 1) / 2) % modFin
      Nat.beq (evalLMod Qw.pos w modFin % modFin) (evalLMod Qw.neg w modFin % modFin)) = true)
    {x : Nat} (hUge : evalL U_p.neg ((2 * x + 2 * h + 1) ^ 2) <= evalL U_p.pos ((2 * x + 2 * h + 1) ^ 2)) :
    2 ^ a2 * modFin ∣ U_p.eval ((2 * x + 2 * h + 1) ^ 2) := by
  set w := x * (x + (2 * h + 1)) / 2 + h * (h + 1) / 2
  have hs : (2 * x + 2 * h + 1) ^ 2 = 1 + 8 * w := even_sq_eq_1_add_8w x h
  have heq := NPoly.eqB_sound hLin w
  simp only [NPoly.compLinear, NPoly.scale, evalL_compLinearL, evalL_scaleL] at heq; rw [← hs] at heq
  have hQge : evalL Qw.neg w <= evalL Qw.pos w := by
    have : 2 ^ a2 * evalL Qw.neg w <= 2 ^ a2 * evalL Qw.pos w := by omega
    exact lml this (pp (by decide))
  have hUeq : U_p.eval ((2 * x + 2 * h + 1) ^ 2) = 2 ^ a2 * (evalL Qw.pos w - evalL Qw.neg w) := by
    dsimp [NPoly.eval]
    have h1 : 2 ^ a2 * (evalL Qw.pos w - evalL Qw.neg w) + 2 ^ a2 * evalL Qw.neg w =
        2 ^ a2 * evalL Qw.pos w := by rw [← Nat.mul_add, Nat.sub_add_cancel hQge]
    omega
  rw [hUeq]
  refine mul_dvd_mul_left (2 ^ a2) (dvd_sub_of_mod_eq hQge ?_)
  rw [evalL_mod, evalL_mod, half_w_mod x h modFin]; rw [List.all_eq_true] at hMod
  have hr := hMod (x % (2 * modFin)) (List.mem_range.mpr (Nat.mod_lt x (by omega)))
  exact (beq_true_iff _ _).mp hr
private lemma dvd_t_poly_of_check {U_p : NPoly} {a_t b_t g : Nat} (hg : 1 <= g)
    (hMod : (List.range g).all (fun r =>
      let t := a_t * r + b_t
      let s := (t * t) % g
      Nat.beq ((t * evalLMod U_p.pos s g) % g) ((t * evalLMod U_p.neg s g) % g)) = true)
    {x : Nat} (hUge : evalL U_p.neg ((a_t * x + b_t) ^ 2) <= evalL U_p.pos ((a_t * x + b_t) ^ 2)) :
    g ∣ (a_t * x + b_t) * U_p.eval ((a_t * x + b_t) ^ 2) := by
  set t := a_t * x + b_t
  have hmul_sub : t * U_p.eval (t ^ 2) = t * evalL U_p.pos (t ^ 2) - t * evalL U_p.neg (t ^ 2) := by
    dsimp [NPoly.eval]; rw [Nat.mul_sub_left_distrib]
  rw [hmul_sub]
  refine dvd_sub_of_mod_eq (ml t hUge) ?_
  set r := x % g
  have ht_mod : t % g = (a_t * r + b_t) % g := by
    dsimp [t, r]; rw [Nat.add_mod, Nat.mul_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hs_mod : (t ^ 2) % g = ((a_t * r + b_t) * (a_t * r + b_t)) % g := by
    rw [sq, Nat.mul_mod, ht_mod, ← Nat.mul_mod]
  have hstep : ∀ cs, (t * evalL cs (t ^ 2)) % g =
      ((a_t * r + b_t) * evalLMod cs (((a_t * r + b_t) * (a_t * r + b_t)) % g) g) % g := fun cs => by
    rw [Nat.mul_mod, ht_mod, evalL_mod, hs_mod, ← Nat.mul_mod]
  rw [hstep U_p.pos, hstep U_p.neg]; rw [List.all_eq_true] at hMod
  exact (beq_true_iff _ _).mp (hMod r (List.mem_range.mpr (Nat.mod_lt x (by omega))))
private lemma ratio_strict_anti_of_step {f g : Nat -> Nat} {x0 : Nat}
    (hf : ∀ x, x0 <= x -> 0 < f x)
    (hstep : ∀ x, x0 <= x -> f x * g (x + 1) < f (x + 1) * g x)
    {n m : Nat} (hn : x0 <= n) (hnm : n < m) : f n * g m < f m * g n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  induction d with
  | zero => exact hstep n hn
  | succ d ih =>
    have h1 : f n * g (n + d + 1) < f (n + d + 1) * g n := ih (by omega)
    have h2 : f (n + d + 1) * g (n + d + 2) < f (n + d + 2) * g (n + d + 1) := hstep (n + d + 1) (by omega)
    have hmul : f (n + d + 1) * (f n * g (n + d + 2)) < f (n + d + 1) * (f (n + d + 2) * g n) := by
      calc f (n + d + 1) * (f n * g (n + d + 2))
          = f n * (f (n + d + 1) * g (n + d + 2)) := by ring
        _ < f n * (f (n + d + 2) * g (n + d + 1)) := mlt h2 (hf n hn)
        _ = f (n + d + 2) * (f n * g (n + d + 1)) := by ring
        _ < f (n + d + 2) * (f (n + d + 1) * g n) := mlt h1 (hf _ (by omega))
        _ = f (n + d + 1) * (f (n + d + 2) * g n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
private lemma pow_add_mul_sub_le (c d t : Nat) (h : c * d <= t) : (t + c) ^ d * (t - c * d) <= t ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hcd1 : c * (d + 1) = c * d + c := by ring
    have hcd : c * d <= t := by omega
    have ih' := ih hcd
    have hstep : (t + c) * (t - c * (d + 1)) <= t * (t - c * d) := by
      set u := t - c * (d + 1)
      have h1 : t = u + c * (d + 1) := by omega
      have h2 : t - c * d = u + c := by omega
      rw [h2]
      have : (t + c) * u + c * c * (d + 1) = t * (u + c) := by rw [h1]; ring
      omega
    calc (t + c) ^ (d + 1) * (t - c * (d + 1))
        = (t + c) ^ d * ((t + c) * (t - c * (d + 1))) := by rw [pow_succ]; ring
      _ <= (t + c) ^ d * (t * (t - c * d)) := ml _ hstep
      _ = t * ((t + c) ^ d * (t - c * d)) := by ring
      _ <= t * t ^ (d + 1) := ml t ih'
      _ = t ^ (d + 2) := by ring
private lemma pow_succ_lower (q d : Nat) (hd : 1 <= d) : q ^ d + d * q ^ (d - 1) <= (q + 1) ^ d := by
  cases d with
  | zero => omega
  | succ d =>
    clear hd; simp only [Nat.add_sub_cancel]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : q ^ (d + 1 + 1) + (d + 1 + 1) * q ^ (d + 1) + (d + 1) * q ^ d =
          (q ^ (d + 1) + (d + 1) * q ^ d) * (q + 1) := by ring
      have h2 := mr (q + 1) ih; rw [← pow_succ] at h2; omega
private lemma runge_gap_exists {d g x0 m n A B : Nat} {Y U E : Nat -> Nat}
    (hd : 2 <= d) (hB : 1 <= B) (hBA : B < A) (hn : x0 <= n)
    (hYpos : ∀ x, 0 < Y x) (hYmono : ∀ a b, Y a < Y b -> a < b)
    (hId : ∀ x, x0 <= x -> Y x + E x = (U x) ^ d)
    (hRatio : ∀ x, x0 <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, x0 <= x -> g ∣ U x)
    (hEq : B ^ d * Y m = A ^ d * Y n) :
    n < m ∧ B ^ d * E m < A ^ d * E n ∧ ∃ h, 1 <= h ∧ B * U m + g * h = A * U n := by
  have hAd : 0 < A ^ d := pp (by omega)
  have hBA_pow : B ^ d < A ^ d := Nat.pow_lt_pow_left hBA (by omega)
  have hYnYm : Y n < Y m := by
    have h1 : B ^ d * Y n < B ^ d * Y m := by rw [hEq]; exact Nat.mul_lt_mul_of_pos_right hBA_pow (hYpos n)
    exact Nat.lt_of_mul_lt_mul_left h1
  have hnm : n < m := hYmono n m hYnYm
  have hm : x0 <= m := Nat.le_trans hn (Nat.le_of_lt hnm)
  have hAnti := ratio_strict_anti_of_step (fun x _ => hYpos x) hRatio hn hnm
  have hBE_lt_AE : B ^ d * E m < A ^ d * E n := by
    have h1 : A ^ d * Y n * E m < A ^ d * Y m * E n := by
      simpa [Nat.mul_assoc] using mlt hAnti hAd
    rw [← hEq] at h1
    have h2 : Y m * (B ^ d * E m) < Y m * (A ^ d * E n) := by
      calc Y m * (B ^ d * E m) = B ^ d * Y m * E m := by ring
        _ < A ^ d * Y m * E n := h1
        _ = Y m * (A ^ d * E n) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hBU_lt_AU : B * U m < A * U n := by
    have hpow : (B * U m) ^ d < (A * U n) ^ d := by
      rw [mul_pow, mul_pow, ← hId m hm, ← hId n hn, Nat.mul_add, Nat.mul_add, hEq]; exact Nat.add_lt_add_left hBE_lt_AE _
    by_contra hge
    have := pl (show A * U n <= B * U m by omega) d; omega
  obtain ⟨un, hun⟩ := hDiv n hn
  obtain ⟨um, hum⟩ := hDiv m hm
  have hltq : B * um < A * un := by
    have : g * (B * um) < g * (A * un) := by
      calc g * (B * um) = B * (g * um) := by ring
        _ = B * U m := by rw [← hum]
        _ < A * U n := hBU_lt_AU
        _ = A * (g * un) := by rw [hun]
        _ = g * (A * un) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨hnm, hBE_lt_AE, A * un - B * um, by omega, ?_⟩
  rw [hun, hum]
  have hsub : B * um + (A * un - B * um) = A * un := by omega
  calc B * (g * um) + g * (A * un - B * um) = g * (B * um + (A * un - B * um)) := by ring
    _ = g * (A * un) := by rw [hsub]
    _ = A * (g * un) := by ring
private lemma runge_overshoot_core {d g x0 m n A B : Nat} {Y U E : Nat -> Nat}
    (hd : 2 <= d) (hB : 1 <= B) (hBA : B < A) (hn : x0 <= n)
    (hYpos : ∀ x, 0 < Y x) (hYmono : ∀ a b, Y a < Y b -> a < b)
    (hId : ∀ x, x0 <= x -> Y x + E x = (U x) ^ d)
    (hEpos : ∀ x, x0 <= x -> 0 < E x)
    (hRatio : ∀ x, x0 <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, x0 <= x -> g ∣ U x)
    (hTrap : (A * U n - g) ^ d + A ^ d * E n <= (A * U n) ^ d)
    (hEq : B ^ d * Y m = A ^ d * Y n) : False := by
  obtain ⟨hnm, _, h, hh, hgap⟩ := runge_gap_exists hd hB hBA hn hYpos hYmono hId hRatio hDiv hEq
  have hm : x0 <= m := Nat.le_trans hn (Nat.le_of_lt hnm)
  have hBU_le : B * U m <= A * U n - g := by
    have : g <= g * h := Nat.le_mul_of_pos_right g (by omega); omega
  have h1 : A ^ d * Y n < (A * U n - g) ^ d := by
    have hEm := hEpos m hm
    have hYm_lt : Y m < (U m) ^ d := by have := hId m hm; omega
    calc A ^ d * Y n = B ^ d * Y m := hEq.symm
      _ < B ^ d * (U m) ^ d := mlt hYm_lt (pp (by omega))
      _ = (B * U m) ^ d := (mul_pow B (U m) d).symm
      _ <= (A * U n - g) ^ d := pl hBU_le d
  have hIdn : A ^ d * Y n + A ^ d * E n = (A * U n) ^ d := by rw [← Nat.mul_add, hId n hn, mul_pow]
  omega
private lemma d2_trap_of_bound {g A U E : Nat} (hA : 2 <= A) (hU : 200 * g <= U)
    (h : 400 * A * E <= 799 * g * U) :
    (A * U - g) ^ 2 + A ^ 2 * E <= (A * U) ^ 2 := by
  have hle : g <= A * U := le_trans (by omega : g <= 200 * g) (le_trans hU (Nat.le_mul_of_pos_left U (by omega)))
  set q := A * U - g; have hq : A * U = q + g := by omega
  have h1 : 400 * (A ^ 2 * E) <= 799 * (g * (A * U)) := by
    have := ml A h; linarith
  have h2 : 400 * g ^ 2 <= g * (A * U) := by
    calc 400 * g ^ 2 = g * (2 * (200 * g)) := by ring
      _ <= g * (A * U) := ml g (Nat.mul_le_mul hA hU)
  have h3 : 400 * (A ^ 2 * E + g ^ 2) <= 400 * (2 * g * (A * U)) := by linarith
  have h4 : A ^ 2 * E + g ^ 2 <= 2 * g * (A * U) := lml h3 (by decide)
  rw [hq] at h4 ⊢
  have : (q + g) ^ 2 + g ^ 2 = q ^ 2 + 2 * g * (q + g) := by ring
  omega
private lemma d3_trap_of_bound {g A U E : Nat} (hA : 2 <= A) (hU : 200 * g <= U)
    (h : 400 * A * E <= 1197 * g * U ^ 2) :
    (A * U - g) ^ 3 + A ^ 3 * E <= (A * U) ^ 3 := by
  have hle : g <= A * U := le_trans (by omega : g <= 200 * g) (le_trans hU (Nat.le_mul_of_pos_left U (by omega)))
  set q := A * U - g; have hq : A * U = q + g := by omega
  have h1 : 400 * (A ^ 3 * E) <= 1197 * (g * (A * U) ^ 2) := by
    have := ml (A ^ 2) h; linarith
  have h2 : 400 * (3 * g ^ 2 * (A * U)) <= 3 * (g * (A * U) ^ 2) := by
    calc 400 * (3 * g ^ 2 * (A * U)) = 3 * g * (A * U) * (2 * (200 * g)) := by ring
      _ <= 3 * g * (A * U) * (A * U) := ml _ (Nat.mul_le_mul hA hU)
      _ = 3 * (g * (A * U) ^ 2) := by ring
  have h3 : 400 * (A ^ 3 * E + 3 * g ^ 2 * (A * U)) <= 400 * (3 * g * (A * U) ^ 2) := by linarith
  have h4 : A ^ 3 * E + 3 * g ^ 2 * (A * U) <= 3 * g * (A * U) ^ 2 := lml h3 (by decide)
  rw [hq] at h4 ⊢
  have hexp : q ^ 3 + 3 * g * (q + g) ^ 2 + g ^ 3 = (q + g) ^ 3 + 3 * g ^ 2 * (q + g) := by ring
  omega
private lemma dg4_trap_of_bound {d A U E : Nat} (hd : 2 <= d) (hA : 2 <= A) (hU : 1 <= U)
    (h : 2 ^ (d - 1) * A * E <= d * U ^ (d - 1)) :
    (A * U - 1) ^ d + A ^ d * E <= (A * U) ^ d := by
  have hAU2 : 2 <= A * U := by nlinarith
  set q := A * U - 1; have hq : A * U = q + 1 := by omega
  have hpow : (A * U) ^ (d - 1) <= 2 ^ (d - 1) * q ^ (d - 1) := by
    rw [← mul_pow]; exact pl (by omega) (d - 1)
  have hAE : A ^ d * E <= d * q ^ (d - 1) := by
    have hAd : A ^ d = A ^ (d - 1) * A := by cases d with | zero => omega | succ d => simp [pow_succ]
    have h1 : 2 ^ (d - 1) * (A ^ d * E) <= 2 ^ (d - 1) * (d * q ^ (d - 1)) := by
      calc 2 ^ (d - 1) * (A ^ d * E) = A ^ (d - 1) * (2 ^ (d - 1) * A * E) := by rw [hAd]; ring
        _ <= A ^ (d - 1) * (d * U ^ (d - 1)) := ml _ h
        _ = d * (A * U) ^ (d - 1) := by rw [mul_pow]; ring
        _ <= d * (2 ^ (d - 1) * q ^ (d - 1)) := ml d hpow
        _ = 2 ^ (d - 1) * (d * q ^ (d - 1)) := by ring
    exact lml h1 (pp (by decide))
  rw [hq]; exact Nat.le_trans (Nat.add_le_add_left hAE (q ^ d)) (pow_succ_lower q d (by omega))
private lemma mono_core_alg {tx a b c cE0 cE1 kp km dsub : Nat}
    (ha : tx = a + km) (hb : tx = b + dsub) (hc : cE0 * tx ^ 2 = c + cE1)
    (hpoly : (kp + tx) * (cE0 * tx ^ 2) * dsub + (kp + tx) * cE1 * tx + (cE0 * tx) * tx ^ 3 <
      (kp + tx) * (cE0 * tx ^ 2) * tx + (kp + tx) * cE1 * dsub + (km * cE0) * tx ^ 3) :
    a * (cE0 * tx ^ 3) < (kp + tx) * c * b := by
  have h1 : a * (cE0 * tx ^ 3) + (km * cE0) * tx ^ 3 = (cE0 * tx) * tx ^ 3 := by rw [ha]; ring
  have h2 : (kp + tx) * c * b + (kp + tx) * (cE0 * tx ^ 2) * dsub + (kp + tx) * cE1 * tx =
      (kp + tx) * (cE0 * tx ^ 2) * tx + (kp + tx) * cE1 * dsub := by
    have : c * b + (c + cE1) * dsub + cE1 * (b + dsub) = (c + cE1) * (b + dsub) + cE1 * dsub := by ring
    have := congrArg ((kp + tx) * ·) this; rw [← hc, ← hb] at this; linarith
  omega
private lemma pow_le_cancel {x y k : Nat} (hk : 1 <= k) (h : x ^ k <= y ^ k) : x <= y := by
  by_contra hgt
  have := Nat.pow_lt_pow_left (show y < x by omega) (by omega : k ≠ 0); omega
private structure BPm where
  k : Nat
  d : Nat
  A : Nat
  B : Nat
  g : Nat
  D : Nat
  cE0 : Nat
  a_t : Nat
  b_t : Nat
  degUt : Nat
  degEt : Nat
  gap : Nat
  N_lo : Nat
  N_hi : Nat
  yNum : Nat
  yDen : Nat
  uLo : Nat
  uDen : Nat
  eLo : Nat
  eDen : Nat
  alphaLo : Nat
  alphaHi : Nat
  alphaDen : Nat
  rLo : Nat
  rHi : Nat
  rDen : Nat
  cDen : Nat
  K_lo : Nat
  K_hi : Nat
  h_lo : Nat
  h_hi : Nat
private def mkB (k d A B g D c0 at1 bt dU dE gp n0 n1 yN uL eL aL aH rL rH Kl Kh hl hh : Nat) : BPm :=
  ⟨k,d,A,B,g,D,c0,at1,bt,dU,dE,gp,n0,n1,yN,1000000000,uL,1000000000,eL,1000000000,aL,aH,10000000,rL,rH,1000000000,1000000000,Kl,Kh,hl,hh⟩
private def BPm.scanOk (P : BPm) : Bool :=
  checkHRangeAux P.k (P.A ^ P.d) (P.B ^ P.d) (upperMult P.k (P.A ^ P.d) (P.B ^ P.d))
    P.N_lo P.N_hi P.a_t P.b_t P.gap P.K_lo P.K_hi P.h_lo (P.h_hi + 1 - P.h_lo)
private abbrev BandFree (P : BPm) : Prop :=
  ∀ n, P.N_lo <= n -> n < P.N_hi -> ∀ m, n + P.k <= m -> P.B ^ P.d * pI m P.k ≠ P.A ^ P.d * pI n P.k
private def BPm.certArith (P : BPm) : Bool :=
  let Ad := P.A ^ P.d
  let Bd := P.B ^ P.d
  let t_lo := P.a_t * P.N_lo + P.b_t
  let t_hi := P.a_t * (P.N_hi - 1) + P.b_t
  Nat.ble 1 P.k && Nat.ble 1 P.B && Nat.ble (P.B + 1) P.A &&
  Nat.ble 1 P.g && Nat.ble 1 P.D && Nat.ble 1 P.cE0 && Nat.ble 1 P.a_t &&
  Nat.ble 1 P.yNum && Nat.ble 1 P.yDen && Nat.ble 1 P.uLo && Nat.ble 1 P.uDen &&
  Nat.ble 1 P.eLo && Nat.ble 1 P.eDen && Nat.ble 1 P.alphaLo && Nat.ble 1 P.alphaDen &&
  Nat.ble 1 P.rDen && Nat.ble (P.rHi + 1) P.rDen && Nat.ble P.rLo P.rHi &&
  Nat.ble 2 P.cDen && Nat.ble 1 P.K_lo && Nat.ble P.K_lo P.K_hi &&
  Nat.ble 1 P.h_lo && Nat.ble P.N_lo P.N_hi &&
  Nat.beq ((P.d - 1) * P.degUt) (P.degEt + P.gap) &&
  (Nat.beq P.gap 1 || Nat.beq P.gap 2) &&
  Nat.ble (Bd * P.yDen * P.alphaLo ^ P.k) (Ad * P.yNum * P.alphaDen ^ P.k) &&
  Nat.ble (Ad * P.yDen * P.alphaDen ^ P.k) (Bd * P.yNum * P.alphaHi ^ P.k) &&
  Nat.ble (P.rLo * Ad * P.cE0 * P.eDen * P.alphaDen ^ P.degEt) (P.rDen * Bd * P.eLo * P.alphaLo ^ P.degEt) &&
  Nat.ble (P.rDen * Bd * P.cE0 * P.eDen * P.alphaHi ^ P.degEt) (P.rHi * Ad * P.eLo * P.alphaDen ^ P.degEt) &&
  Nat.ble (P.cDen * P.cE0 * P.uDen ^ P.d) (P.uLo ^ P.d * t_lo ^ (P.d * P.degUt - P.degEt)) &&
  (Nat.beq P.h_lo 1 || Nat.ble (P.h_lo * t_hi ^ P.gap) P.K_lo) &&
  Nat.ble P.K_hi ((P.h_hi + 1) * t_lo ^ P.gap - 1) &&
  (if P.d == 2 then
    Nat.ble (P.K_lo * (2 * P.rDen * P.g * P.eDen * P.D)) ((P.rDen - P.rHi) * P.A * P.eLo) &&
    Nat.ble (P.cDen * (P.rDen - P.rLo) * P.A * P.cE0 * P.uDen) (P.K_hi * (2 * P.cDen - 1) * P.rDen * P.g * P.uLo)
   else if P.d == 3 then
    Nat.ble (P.K_lo * ((3 * P.cDen + 1) * P.rDen * P.g * P.eDen * P.D ^ 2)) (P.cDen * (P.rDen - P.rHi) * P.A * P.eLo) &&
    Nat.ble (P.cDen * (P.rDen - P.rLo) * P.A * P.cE0 * P.uDen ^ 2) (P.K_hi * 3 * (P.cDen - 1) * P.rDen * P.g * P.uLo ^ 2)
   else false)
private lemma mpos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb
private lemma mpos3 {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < a * b * c := mpos (mpos ha hb) hc
private lemma band_d2_K_bounds {A B g D cE0 rLo rHi rD cD uLo uD eLo eD dU dE gap Kl Kh h tn Un En Em : Nat}
    (hA : 1 <= A) (hg : 1 <= g) (hD : 1 <= D) (hrDen : 1 <= rD) (hrHi : rHi < rD) (hrLo : rLo <= rHi)
    (hcDen : 2 <= cD) (huLo : 1 <= uLo) (heDen : 1 <= eD) (htp : 0 < tn) (hdeg2 : dU = dE + gap)
    (hid2 : 2 * (g * h) * A * Un + B ^ 2 * Em = A ^ 2 * En + (g * h) ^ 2)
    (hr1 : rLo * (A ^ 2 * En) <= rD * (B ^ 2 * Em)) (hr2 : rD * (B ^ 2 * Em) <= rHi * (A ^ 2 * En))
    (hcc : cD * (g * h) <= A * Un)
    (hUlo : uLo * tn ^ dU <= uD * Un) (hUhi : Un <= D * tn ^ dU)
    (hElo : eLo * tn ^ dE <= eD * En) (hEhi : En <= cE0 * tn ^ dE)
    (hKl : Kl * (2 * rD * g * eD * D) <= (rD - rHi) * A * eLo)
    (hKh : cD * (rD - rLo) * A * cE0 * uD <= Kh * (2 * cD - 1) * rD * g * uLo) :
    Kl <= h * tn ^ gap ∧ h * tn ^ gap <= Kh := by
  set c := g * h; have htnE : 0 < tn ^ dE := pp htp
  constructor
  · have hmain : (rD - rHi) * (A ^ 2 * En) <= rD * (2 * c * A * Un) := by
      have hr : (rD - rHi) * (A ^ 2 * En) + rHi * (A ^ 2 * En) = rD * (A ^ 2 * En) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hm := congrArg (rD * ·) hid2
      have : rD * (2 * c * A * Un + B ^ 2 * Em) = rD * (2 * c * A * Un) + rD * (B ^ 2 * Em) := by ring
      have : rD * (A ^ 2 * En + c ^ 2) = rD * (A ^ 2 * En) + rD * c ^ 2 := by ring
      omega
    have hpos : 0 < 2 * rD * g * eD * D * A * tn ^ dE := by
      have := mpos (mpos3 (mpos3 (by omega : 0 < 2) hrDen hg) heDen hD) (mpos hA htnE); rwa [← mul_assoc] at this
    refine lml ?_ hpos
    calc 2 * rD * g * eD * D * A * tn ^ dE * Kl
        = Kl * (2 * rD * g * eD * D) * (A * tn ^ dE) := by ring
      _ <= (rD - rHi) * A * eLo * (A * tn ^ dE) := mr _ hKl
      _ = (rD - rHi) * A ^ 2 * (eLo * tn ^ dE) := by ring
      _ <= (rD - rHi) * A ^ 2 * (eD * En) := ml _ hElo
      _ = eD * ((rD - rHi) * (A ^ 2 * En)) := by ring
      _ <= eD * (rD * (2 * c * A * Un)) := ml _ hmain
      _ <= eD * (rD * (2 * c * A * (D * tn ^ dU))) := ml _ (ml _ (ml _ hUhi))
      _ = 2 * rD * g * eD * D * A * tn ^ dE * (h * tn ^ gap) := by rw [hdeg2, pow_add]; dsimp [c]; ring
  · have hmain : (2 * cD - 1) * rD * (c * A * Un) <= cD * (rD - rLo) * (A ^ 2 * En) := by
      have hr : (rD - rLo) * (A ^ 2 * En) + rLo * (A ^ 2 * En) = rD * (A ^ 2 * En) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hc2 : cD * c ^ 2 <= c * A * Un := by have := ml c hcc; rw [sq]; linarith
      have hm := congrArg (cD * rD * ·) hid2
      have : cD * rD * (2 * c * A * Un + B ^ 2 * Em) = 2 * cD * rD * (c * A * Un) + cD * (rD * (B ^ 2 * Em)) := by ring
      have : cD * rD * (A ^ 2 * En + c ^ 2) = cD * (rD * (A ^ 2 * En)) + rD * (cD * c ^ 2) := by ring
      have : (2 * cD - 1) * rD * (c * A * Un) + rD * (c * A * Un) = 2 * cD * rD * (c * A * Un) := by
        have h2c : (2 * cD - 1) + 1 = 2 * cD := by omega
        calc _ = ((2 * cD - 1) + 1) * rD * (c * A * Un) := by ring
          _ = _ := by rw [h2c]
      have := ml cD hr1; have := ml rD hc2
      have : cD * (rD - rLo) * (A ^ 2 * En) + cD * (rLo * (A ^ 2 * En)) = cD * (rD * (A ^ 2 * En)) := by
        rw [mul_assoc cD (rD - rLo), ← Nat.mul_add, hr]
      omega
    have hpos : 0 < (2 * cD - 1) * rD * g * uLo * A * tn ^ dE := by
      have := mpos3 (mpos3 (by omega : 0 < 2 * cD - 1) hrDen hg) huLo (mpos hA htnE); rwa [← mul_assoc] at this
    refine lml ?_ hpos
    calc (2 * cD - 1) * rD * g * uLo * A * tn ^ dE * (h * tn ^ gap)
        = (2 * cD - 1) * rD * c * A * (uLo * tn ^ dU) := by rw [hdeg2, pow_add]; dsimp [c]; ring
      _ <= (2 * cD - 1) * rD * c * A * (uD * Un) := ml _ hUlo
      _ = uD * ((2 * cD - 1) * rD * (c * A * Un)) := by ring
      _ <= uD * (cD * (rD - rLo) * (A ^ 2 * En)) := ml _ hmain
      _ <= uD * (cD * (rD - rLo) * (A ^ 2 * (cE0 * tn ^ dE))) := ml _ (ml _ (ml _ hEhi))
      _ = cD * (rD - rLo) * A * cE0 * uD * (A * tn ^ dE) := by ring
      _ <= Kh * (2 * cD - 1) * rD * g * uLo * (A * tn ^ dE) := mr _ hKh
      _ = (2 * cD - 1) * rD * g * uLo * A * tn ^ dE * Kh := by ring
private lemma band_d3_K_bounds {A B g D cE0 rLo rHi rD cD uLo uD eLo eD dU dE gap Kl Kh h tn Un En Em : Nat}
    (hA : 1 <= A) (hg : 1 <= g) (hD : 1 <= D) (hrDen : 1 <= rD) (hrHi : rHi < rD) (hrLo : rLo <= rHi)
    (hcDen : 2 <= cD) (huLo : 1 <= uLo) (heDen : 1 <= eD) (htp : 0 < tn) (hdeg3 : 2 * dU = dE + gap)
    (hid3 : 3 * (g * h) * (A * Un) ^ 2 + (g * h) ^ 3 + B ^ 3 * Em = A ^ 3 * En + 3 * (g * h) ^ 2 * (A * Un))
    (hr1 : rLo * (A ^ 3 * En) <= rD * (B ^ 3 * Em)) (hr2 : rD * (B ^ 3 * Em) <= rHi * (A ^ 3 * En))
    (hcc : cD * (g * h) <= A * Un)
    (hUlo : uLo * tn ^ dU <= uD * Un) (hUhi : Un <= D * tn ^ dU)
    (hElo : eLo * tn ^ dE <= eD * En) (hEhi : En <= cE0 * tn ^ dE)
    (hKl : Kl * ((3 * cD + 1) * rD * g * eD * D ^ 2) <= cD * (rD - rHi) * A * eLo)
    (hKh : cD * (rD - rLo) * A * cE0 * uD ^ 2 <= Kh * 3 * (cD - 1) * rD * g * uLo ^ 2) :
    Kl <= h * tn ^ gap ∧ h * tn ^ gap <= Kh := by
  set c := g * h; have htnE : 0 < tn ^ dE := pp htp
  have hc2 : cD * c ^ 2 <= c * (A * Un) := by have := ml c hcc; rw [sq]; linarith
  have hc3 : cD * c ^ 3 <= c * (A * Un) ^ 2 := by
    have hcle : c <= A * Un := by nlinarith
    calc cD * c ^ 3 = cD * c ^ 2 * c := by ring
      _ <= c * (A * Un) * c := mr c hc2
      _ <= c * (A * Un) * (A * Un) := ml _ hcle
      _ = c * (A * Un) ^ 2 := by ring
  constructor
  · have hmain : cD * (rD - rHi) * (A ^ 3 * En) <= (3 * cD + 1) * rD * (c * (A * Un) ^ 2) := by
      have hr : (rD - rHi) * (A ^ 3 * En) + rHi * (A ^ 3 * En) = rD * (A ^ 3 * En) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hm := congrArg (cD * rD * ·) hid3
      have : cD * rD * (3 * c * (A * Un) ^ 2 + c ^ 3 + B ^ 3 * Em) = 3 * cD * rD * (c * (A * Un) ^ 2) + rD * (cD * c ^ 3) + cD * (rD * (B ^ 3 * Em)) := by ring
      have : cD * rD * (A ^ 3 * En + 3 * c ^ 2 * (A * Un)) = cD * (rD * (A ^ 3 * En)) + cD * rD * (3 * c ^ 2 * (A * Un)) := by ring
      have : (3 * cD + 1) * rD * (c * (A * Un) ^ 2) = 3 * cD * rD * (c * (A * Un) ^ 2) + rD * (c * (A * Un) ^ 2) := by ring
      have := ml cD hr2; have := ml rD hc3
      have : cD * (rD - rHi) * (A ^ 3 * En) + cD * (rHi * (A ^ 3 * En)) = cD * (rD * (A ^ 3 * En)) := by
        rw [mul_assoc cD (rD - rHi), ← Nat.mul_add, hr]
      omega
    have hpos : 0 < (3 * cD + 1) * rD * g * eD * D ^ 2 * A ^ 2 * tn ^ dE := by
      have := mpos (mpos3 (mpos3 (by omega : 0 < 3 * cD + 1) hrDen hg) heDen (pp hD (n := 2))) (mpos (pp hA (n := 2)) htnE)
      rwa [← mul_assoc] at this
    refine lml ?_ hpos
    calc (3 * cD + 1) * rD * g * eD * D ^ 2 * A ^ 2 * tn ^ dE * Kl
        = Kl * ((3 * cD + 1) * rD * g * eD * D ^ 2) * (A ^ 2 * tn ^ dE) := by ring
      _ <= cD * (rD - rHi) * A * eLo * (A ^ 2 * tn ^ dE) := mr _ hKl
      _ = cD * (rD - rHi) * A ^ 3 * (eLo * tn ^ dE) := by ring
      _ <= cD * (rD - rHi) * A ^ 3 * (eD * En) := ml _ hElo
      _ = eD * (cD * (rD - rHi) * (A ^ 3 * En)) := by ring
      _ <= eD * ((3 * cD + 1) * rD * (c * (A * Un) ^ 2)) := ml _ hmain
      _ <= eD * ((3 * cD + 1) * rD * (c * (A * (D * tn ^ dU)) ^ 2)) :=
          ml _ (ml _ (ml _ (pl (ml _ hUhi) 2)))
      _ = (3 * cD + 1) * rD * g * eD * D ^ 2 * A ^ 2 * tn ^ dE * (h * tn ^ gap) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm dU 2, hdeg3, pow_add]; dsimp [c]; ring
  · have hmain : 3 * (cD - 1) * rD * (c * (A * Un) ^ 2) <= cD * (rD - rLo) * (A ^ 3 * En) := by
      have hr : (rD - rLo) * (A ^ 3 * En) + rLo * (A ^ 3 * En) = rD * (A ^ 3 * En) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hc2u : cD * (3 * c ^ 2 * (A * Un)) <= 3 * c * (A * Un) ^ 2 := by have := ml (3 * (A * Un)) hc2; linarith
      have hm := congrArg (cD * rD * ·) hid3
      have : cD * rD * (3 * c * (A * Un) ^ 2 + c ^ 3 + B ^ 3 * Em) = 3 * cD * rD * (c * (A * Un) ^ 2) + cD * rD * c ^ 3 + cD * (rD * (B ^ 3 * Em)) := by ring
      have : cD * rD * (A ^ 3 * En + 3 * c ^ 2 * (A * Un)) = cD * (rD * (A ^ 3 * En)) + rD * (cD * (3 * c ^ 2 * (A * Un))) := by ring
      have : 3 * (cD - 1) * rD * (c * (A * Un) ^ 2) + rD * (3 * c * (A * Un) ^ 2) = 3 * cD * rD * (c * (A * Un) ^ 2) := by
        have hc1 : (cD - 1) + 1 = cD := by omega
        calc _ = 3 * ((cD - 1) + 1) * rD * (c * (A * Un) ^ 2) := by ring
          _ = _ := by rw [hc1]
      have := ml cD hr1; have := ml rD hc2u
      have : cD * (rD - rLo) * (A ^ 3 * En) + cD * (rLo * (A ^ 3 * En)) = cD * (rD * (A ^ 3 * En)) := by
        rw [mul_assoc cD (rD - rLo), ← Nat.mul_add, hr]
      omega
    have hpos : 0 < 3 * (cD - 1) * rD * g * uLo ^ 2 * A ^ 2 * tn ^ dE := by
      have := mpos (mpos3 (mpos3 (by omega : 0 < 3) (by omega : 0 < cD - 1) hrDen) hg (pp huLo (n := 2))) (mpos (pp hA (n := 2)) htnE)
      rwa [← mul_assoc] at this
    refine lml ?_ hpos
    calc 3 * (cD - 1) * rD * g * uLo ^ 2 * A ^ 2 * tn ^ dE * (h * tn ^ gap)
        = 3 * (cD - 1) * rD * c * A ^ 2 * (uLo * tn ^ dU) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm dU 2, hdeg3, pow_add]; dsimp [c]; ring
      _ <= 3 * (cD - 1) * rD * c * A ^ 2 * (uD * Un) ^ 2 := ml _ (pl hUlo 2)
      _ = uD ^ 2 * (3 * (cD - 1) * rD * (c * (A * Un) ^ 2)) := by ring
      _ <= uD ^ 2 * (cD * (rD - rLo) * (A ^ 3 * En)) := ml _ hmain
      _ <= uD ^ 2 * (cD * (rD - rLo) * (A ^ 3 * (cE0 * tn ^ dE))) := ml _ (ml _ (ml _ hEhi))
      _ = cD * (rD - rLo) * A * cE0 * uD ^ 2 * (A ^ 2 * tn ^ dE) := by ring
      _ <= Kh * 3 * (cD - 1) * rD * g * uLo ^ 2 * (A ^ 2 * tn ^ dE) := mr _ hKh
      _ = 3 * (cD - 1) * rD * g * uLo ^ 2 * A ^ 2 * tn ^ dE * Kh := by ring
private lemma band_ratio_pow_le {k C1 C2 yN yD Dd a1 a2 t1 t2 Y1 Y2 : Nat}
    (hk : 1 <= k) (hpos : 0 < C2 * yD * Dd) (hEq : C2 * Y2 = C1 * Y1)
    (hA : C2 * yD * a1 ^ k <= C1 * yN * a2 ^ k)
    (hlo : yN * Dd * t1 ^ k <= yD * Y1) (hhi : Y2 <= Dd * t2 ^ k) :
    a1 * t1 <= a2 * t2 := by
  refine pow_le_cancel hk (lml ?_ hpos)
  rw [mul_pow, mul_pow]
  calc C2 * yD * Dd * (a1 ^ k * t1 ^ k) = (C2 * yD * a1 ^ k) * (Dd * t1 ^ k) := by ring
    _ <= (C1 * yN * a2 ^ k) * (Dd * t1 ^ k) := mr _ hA
    _ = C1 * a2 ^ k * (yN * Dd * t1 ^ k) := by ring
    _ <= C1 * a2 ^ k * (yD * Y1) := ml _ hlo
    _ = yD * a2 ^ k * (C1 * Y1) := by ring
    _ = yD * a2 ^ k * (C2 * Y2) := by rw [← hEq]
    _ = C2 * yD * a2 ^ k * Y2 := by ring
    _ <= C2 * yD * a2 ^ k * (Dd * t2 ^ k) := ml _ hhi
    _ = C2 * yD * Dd * (a2 ^ k * t2 ^ k) := by ring
private lemma band_rho_le {dE C1 C2 r1 r2 c0 eL eD a1 a2 t1 t2 E1 E2 : Nat}
    (hpos : 0 < eD * a2 ^ dE) (hR : r1 * C1 * c0 * eD * a2 ^ dE <= r2 * C2 * eL * a1 ^ dE)
    (ht : a1 * t1 <= a2 * t2) (hhi : E1 <= c0 * t1 ^ dE) (hlo : eL * t2 ^ dE <= eD * E2) :
    r1 * (C1 * E1) <= r2 * (C2 * E2) := by
  refine lml ?_ hpos
  have htp : a1 ^ dE * t1 ^ dE <= a2 ^ dE * t2 ^ dE := by simpa [mul_pow] using pl ht dE
  calc eD * a2 ^ dE * (r1 * (C1 * E1)) = r1 * C1 * eD * a2 ^ dE * E1 := by ring
    _ <= r1 * C1 * eD * a2 ^ dE * (c0 * t1 ^ dE) := ml _ hhi
    _ = (r1 * C1 * c0 * eD * a2 ^ dE) * t1 ^ dE := by ring
    _ <= (r2 * C2 * eL * a1 ^ dE) * t1 ^ dE := mr _ hR
    _ = r2 * C2 * eL * (a1 ^ dE * t1 ^ dE) := by ring
    _ <= r2 * C2 * eL * (a2 ^ dE * t2 ^ dE) := ml _ htp
    _ = r2 * C2 * a2 ^ dE * (eL * t2 ^ dE) := by ring
    _ <= r2 * C2 * a2 ^ dE * (eD * E2) := ml _ hlo
    _ = eD * a2 ^ dE * (r2 * (C2 * E2)) := by ring
private theorem runge_band_elim (P : BPm) {Y U E : Nat -> Nat} {scaleY : Nat}
    (hScaleY : ∀ x, Y x = scaleY * pI x P.k) (hSY : 0 < scaleY)
    (hArith : P.certArith = true)
    (hId : ∀ x, P.N_lo <= x -> Y x + E x = (U x) ^ P.d)
    (hRatio : ∀ x, P.N_lo <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, P.N_lo <= x -> P.g ∣ U x)
    (hYlo : ∀ x, P.N_lo <= x -> P.yNum * P.D ^ P.d * (P.a_t * x + P.b_t) ^ P.k <= P.yDen * Y x)
    (hYhi : ∀ x, P.N_lo <= x -> Y x <= P.D ^ P.d * (P.a_t * x + P.b_t) ^ P.k)
    (hUlo : ∀ x, P.N_lo <= x -> P.uLo * (P.a_t * x + P.b_t) ^ P.degUt <= P.uDen * U x)
    (hUhi : ∀ x, P.N_lo <= x -> U x <= P.D * (P.a_t * x + P.b_t) ^ P.degUt)
    (hElo : ∀ x, P.N_lo <= x -> P.eLo * (P.a_t * x + P.b_t) ^ P.degEt <= P.eDen * E x)
    (hEhi : ∀ x, P.N_lo <= x -> E x <= P.cE0 * (P.a_t * x + P.b_t) ^ P.degEt)
    (hScan : P.scanOk = true) : BandFree P := by
  unfold BPm.certArith at hArith
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hArith
  rcases hArith with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hB1⟩, hBA⟩, hg1⟩, hD1⟩, hcE0⟩, hat1⟩,
    hyNum⟩, hyDen⟩, huLo⟩, huDen⟩, heLo⟩, heDen⟩, haLo⟩, haDen⟩, hrDen⟩, hrHi⟩, hrLo⟩,
    hcDen⟩, hKlo1⟩, hKord⟩, hhlo1⟩, hNord⟩, hdegEq⟩, hgap⟩,
    hALo⟩, hAHi⟩, hRLo⟩, hRHi⟩, hCb⟩, hHl⟩, hHh⟩, hdb⟩
  have hd23 : P.d = 2 ∨ P.d = 3 := by
    by_cases h2 : P.d = 2
    · exact Or.inl h2
    · by_cases h3 : P.d = 3
      · exact Or.inr h3
      · simp [h2, h3] at hdb
  have hd2 : 2 <= P.d := by rcases hd23 with h | h <;> omega
  intro n hn1 hn2 m hsep hEqP
  have hYp : ∀ x, 0 < Y x := fun x => by rw [hScaleY]; exact Nat.mul_pos hSY (pIps x P.k)
  have hYm : ∀ a b, Y a < Y b -> a < b := fun a b hab => by
    rw [hScaleY, hScaleY] at hab; exact (pIsm hk1).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hab)
  have hEqY : P.B ^ P.d * Y m = P.A ^ P.d * Y n := by
    rw [hScaleY, hScaleY]
    calc P.B ^ P.d * (scaleY * pI m P.k) = scaleY * (P.B ^ P.d * pI m P.k) := by ring
      _ = scaleY * (P.A ^ P.d * pI n P.k) := by rw [hEqP]
      _ = P.A ^ P.d * (scaleY * pI n P.k) := by ring
  obtain ⟨hnm, _, h, hh1, hgq⟩ := runge_gap_exists hd2 hB1 (by omega) hn1 hYp hYm hId hRatio hDiv hEqY
  have hm1 : P.N_lo <= m := by omega
  set tn := P.a_t * n + P.b_t; set tm := P.a_t * m + P.b_t
  set tlo := P.a_t * P.N_lo + P.b_t; set thi := P.a_t * (P.N_hi - 1) + P.b_t
  have htl : tlo <= tn := Nat.add_le_add_right (ml P.a_t hn1) P.b_t
  have hth : tn <= thi := Nat.add_le_add_right (ml P.a_t (by omega)) P.b_t
  have htp : 0 < tn := by
    by_cases hb0 : 0 < P.b_t
    · dsimp [tn]; omega
    · have hYn := hYhi n hn1; change Y n <= P.D ^ P.d * tn ^ P.k at hYn; have hYp := hYp n
      by_contra h0; rw [show tn = 0 by omega, Nat.zero_pow (by omega), mul_zero] at hYn; omega
  have haHi : 0 < P.alphaHi := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.zero_pow (by omega), mul_zero] at hAHi
    have := mpos3 (pp (by omega : 0 < P.A) (n := P.d)) hyDen (pp haDen (n := P.k)); omega
  have hm1l : P.alphaLo * tn <= P.alphaDen * tm :=
    band_ratio_pow_le hk1 (mpos3 (pp hB1) hyDen (pp hD1)) hEqY hALo (hYlo n hn1) (hYhi m hm1)
  have hm1h : P.alphaDen * tm <= P.alphaHi * tn :=
    band_ratio_pow_le hk1 (mpos3 (pp (by omega : 0 < P.A)) hyDen (pp hD1)) hEqY.symm hAHi (hYlo m hm1) (hYhi n hn1)
  have hr1 : P.rLo * (P.A ^ P.d * E n) <= P.rDen * (P.B ^ P.d * E m) :=
    band_rho_le (mpos heDen (pp haDen)) hRLo hm1l (hEhi n hn1) (hElo m hm1)
  have hr2 : P.rDen * (P.B ^ P.d * E m) <= P.rHi * (P.A ^ P.d * E n) :=
    band_rho_le (mpos heDen (pp haHi)) hRHi hm1h (hEhi m hm1) (hElo n hn1)
  set c := P.g * h
  have hUp : 0 < U n := by
    have h1 := hUlo n hn1; change P.uLo * tn ^ P.degUt <= P.uDen * U n at h1
    have h2 : 0 < P.uLo * tn ^ P.degUt := mpos huLo (pp htp)
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega
  have hpq : (P.B * U m) ^ P.d + P.A ^ P.d * E n = (P.A * U n) ^ P.d + P.B ^ P.d * E m := by
    rw [mul_pow, mul_pow, ← hId m hm1, ← hId n hn1, Nat.mul_add, Nat.mul_add, hEqY]; omega
  have hcc : P.cDen * c <= P.A * U n := by
    have h_E_U : P.cDen * E n <= (U n) ^ P.d := by
      have hsd : P.degEt + (P.d * P.degUt - P.degEt) = P.d * P.degUt := by
        have : (P.d - 1) * P.degUt <= P.d * P.degUt := mr _ (by omega); omega
      have hpt : tn ^ (P.d * P.degUt - P.degEt) * tn ^ P.degEt = tn ^ (P.d * P.degUt) := by rw [← pow_add, add_comm, hsd]
      refine lml ?_ (pp (by omega : 0 < P.uDen) (n := P.d))
      calc P.uDen ^ P.d * (P.cDen * E n) <= P.uDen ^ P.d * (P.cDen * (P.cE0 * tn ^ P.degEt)) := ml _ (ml _ (hEhi n hn1))
        _ = (P.cDen * P.cE0 * P.uDen ^ P.d) * tn ^ P.degEt := by ring
        _ <= (P.uLo ^ P.d * tlo ^ (P.d * P.degUt - P.degEt)) * tn ^ P.degEt := mr _ hCb
        _ <= (P.uLo ^ P.d * tn ^ (P.d * P.degUt - P.degEt)) * tn ^ P.degEt := mr _ (ml _ (pl htl _))
        _ = (P.uLo * tn ^ P.degUt) ^ P.d := by rw [mul_pow, ← pow_mul, mul_comm P.degUt P.d, ← hpt]; ring
        _ <= (P.uDen * U n) ^ P.d := pl (hUlo n hn1) P.d
        _ = P.uDen ^ P.d * (U n) ^ P.d := mul_pow _ _ _
    rcases hd23 with hd2e | hd3e
    · rw [hd2e] at hpq h_E_U
      have hcU : c * (P.A * U n) <= P.A ^ 2 * E n := by
        have hsq : (P.B * U m) ^ 2 + 2 * c * (P.A * U n) = (P.A * U n) ^ 2 + c ^ 2 := by rw [← hgq]; ring
        have : 2 * c * (P.A * U n) = c * (P.A * U n) + c * (P.A * U n) := by ring
        have : c ^ 2 <= c * (P.A * U n) := by rw [sq]; exact ml c (by omega)
        omega
      refine lml ?_ (Nat.mul_pos (by omega : 0 < P.A) hUp)
      calc (P.A * U n) * (P.cDen * c) = P.cDen * (c * (P.A * U n)) := by ring
        _ <= P.cDen * (P.A ^ 2 * E n) := ml _ hcU
        _ = P.A ^ 2 * (P.cDen * E n) := by ring
        _ <= P.A ^ 2 * (U n) ^ 2 := ml _ h_E_U
        _ = (P.A * U n) * (P.A * U n) := by ring
    · rw [hd3e] at hpq h_E_U
      have hcU : c * (P.A * U n) ^ 2 <= P.A ^ 3 * E n := by
        have hcb : (P.B * U m) ^ 3 + 3 * c * (P.A * U n) ^ 2 + c ^ 3 = (P.A * U n) ^ 3 + 3 * c ^ 2 * (P.A * U n) := by rw [← hgq]; ring
        have hrem : 3 * c ^ 2 * (P.A * U n) + c * (P.A * U n) ^ 2 <= 3 * c * (P.A * U n) ^ 2 + c ^ 3 := by
          obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show c <= P.A * U n by omega)
          rw [hw]
          have : 3 * c * (c + w) ^ 2 + c ^ 3 = 3 * c ^ 2 * (c + w) + c * (c + w) ^ 2 + (2 * c * w ^ 2 + c * c * w) := by ring
          omega
        omega
      refine lml ?_ (pp (n := 2) (Nat.mul_pos (by omega : 0 < P.A) hUp))
      calc (P.A * U n) ^ 2 * (P.cDen * c) = P.cDen * (c * (P.A * U n) ^ 2) := by ring
        _ <= P.cDen * (P.A ^ 3 * E n) := ml _ hcU
        _ = P.A ^ 3 * (P.cDen * E n) := by ring
        _ <= P.A ^ 3 * (U n) ^ 3 := ml _ h_E_U
        _ = (P.A * U n) ^ 2 * (P.A * U n) := by ring
  have hKb : P.K_lo <= h * tn ^ P.gap ∧ h * tn ^ P.gap <= P.K_hi := by
    rcases hd23 with hd2e | hd3e
    · simp only [hd2e, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hdb
      rw [hd2e] at hpq hr1 hr2 hdegEq
      have hid2 : 2 * (P.g * h) * P.A * U n + P.B ^ 2 * E m = P.A ^ 2 * E n + (P.g * h) ^ 2 := by
        have hsq : (P.B * U m) ^ 2 + 2 * (P.g * h) * (P.A * U n) = (P.A * U n) ^ 2 + (P.g * h) ^ 2 := by rw [← hgq]; ring
        have : 2 * (P.g * h) * (P.A * U n) = 2 * (P.g * h) * P.A * U n := by ring
        omega
      exact band_d2_K_bounds (by omega) hg1 hD1 hrDen (by omega) hrLo hcDen huLo heDen htp (by omega)
        hid2 hr1 hr2 hcc (hUlo n hn1) (hUhi n hn1) (hElo n hn1) (hEhi n hn1) hdb.1 hdb.2
    · simp only [hd3e, beq_self_eq_true, show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hdb
      rw [hd3e] at hpq hr1 hr2 hdegEq
      have hid3 : 3 * (P.g * h) * (P.A * U n) ^ 2 + (P.g * h) ^ 3 + P.B ^ 3 * E m = P.A ^ 3 * E n + 3 * (P.g * h) ^ 2 * (P.A * U n) := by
        have hcb : (P.B * U m) ^ 3 + 3 * (P.g * h) * (P.A * U n) ^ 2 + (P.g * h) ^ 3 = (P.A * U n) ^ 3 + 3 * (P.g * h) ^ 2 * (P.A * U n) := by rw [← hgq]; ring
        omega
      exact band_d3_K_bounds (by omega) hg1 hD1 hrDen (by omega) hrLo hcDen huLo heDen htp (by omega)
        hid3 hr1 hr2 hcc (hUlo n hn1) (hUhi n hn1) (hElo n hn1) (hEhi n hn1) hdb.1 hdb.2
  have hh_lo : P.h_lo <= h := by
    rcases hHl with h1 | hHl
    · omega
    · by_contra hlt; have h1 : h + 1 <= P.h_lo := by omega
      have := ml h (pl hth P.gap); have := mr (thi ^ P.gap) h1
      have : h * thi ^ P.gap + thi ^ P.gap = (h + 1) * thi ^ P.gap := by ring
      have : 0 < thi ^ P.gap := pp (by omega); omega
  have hh_hi : h <= P.h_hi := by
    by_contra hgt; have h1 : P.h_hi + 1 <= h := by omega
    have := mr (tlo ^ P.gap) h1
    have := ml h (pl htl P.gap)
    have : 0 < (P.h_hi + 1) * tlo ^ P.gap := Nat.mul_pos (by omega) (pp (by omega)); omega
  exact checkHRangeAux_sound hk1 (pp (by omega))
    (le_mul_upperMult_pow hk1 (pp (by omega))) hat1 hhlo1 hgap hScan
    h hh_lo (by omega) n hn1 hn2 hKb.1 hKb.2 m hsep hEqP
private def monoPoly (kp km cE0 cE1 dsub : Nat) : NPoly :=
  NPoly.sub
    (NPoly.mul (NPoly.mul ⟨[kp, 1], []⟩ ⟨[0, 0, cE0], [cE1]⟩) ⟨[0, 1], [dsub]⟩)
    (NPoly.mul ⟨[0, cE0], [km * cE0]⟩ ⟨[0, 0, 0, 1], []⟩)
private lemma monoPoly_pos_sound {kp km cE0 cE1 dsub t0 t : Nat}
    (hpos : NPoly.posB (NPoly.compShift (monoPoly kp km cE0 cE1 dsub) t0) = true)
    (ht : t0 <= t) (hkm : km <= t) (hdsub : dsub <= t) (hcE : cE1 <= cE0 * t ^ 2) :
    (t - km) * (cE0 * t ^ 3) < (kp + t) * (cE0 * t ^ 2 - cE1) * (t - dsub) := by
  have hlt := NPoly.posB_shift_sound hpos ht
  have h1 : evalL (monoPoly kp km cE0 cE1 dsub).neg t =
      (kp + t) * (cE0 * t ^ 2) * dsub + (kp + t) * cE1 * t + (cE0 * t) * t ^ 3 := by
    simp only [monoPoly, NPoly.sub, NPoly.mul, evalL_addL, evalL_mulL, evalL_cons, evalL_nil]; ring
  have h2 : evalL (monoPoly kp km cE0 cE1 dsub).pos t =
      (kp + t) * (cE0 * t ^ 2) * t + (kp + t) * cE1 * dsub + (km * cE0) * t ^ 3 := by
    simp only [monoPoly, NPoly.sub, NPoly.mul, evalL_addL, evalL_mulL, evalL_cons, evalL_nil]; ring
  rw [h1, h2] at hlt; exact mono_core_alg (by omega) (by omega) (by omega) hlt
private def npLoB (P : NPoly) (den num deg s0 : Nat) : Bool :=
  NPoly.nonnegB (NPoly.compShift (NPoly.sub (NPoly.scale den P) (NPoly.mono num deg)) s0)
private def npHiB (P : NPoly) (c deg s0 : Nat) : Bool :=
  NPoly.nonnegB (NPoly.compShift (NPoly.sub (NPoly.mono c deg) P) s0)
private def npTwoLoB (P : NPoly) (c0 c1 deg s0 : Nat) : Bool :=
  NPoly.nonnegB (NPoly.compShift (NPoly.sub P (NPoly.sub (NPoly.mono c0 deg) (NPoly.mono c1 (deg - 1)))) s0)
private def trapB (d g uNum uDen D cE0 C_A tpow : Nat) : Bool :=
  if d == 2 then
    Nat.ble (200 * g * uDen) (uNum * D * tpow) && Nat.ble (400 * uDen * cE0) (799 * g * uNum * D * C_A)
  else if d == 3 then
    Nat.ble (200 * g * uDen) (uNum * D * tpow) && Nat.ble (400 * uDen ^ 2 * cE0) (1197 * g * uNum ^ 2 * D ^ 2 * C_A)
  else
    Nat.ble uDen (uNum * D * tpow) && Nat.ble (2 ^ (d - 1) * uDen ^ (d - 1) * cE0) (d * uNum ^ (d - 1) * D ^ (d - 1) * C_A)
private def bandPolyCheck (roots : List Nat) (U_p E_p : NPoly) (h degU degE D : Nat) (P : BPm) (s_lo : Nat) : Bool :=
  npLoB (NPoly.prodSub roots) P.yDen P.yNum h s_lo && npLoB U_p P.uDen P.uLo degU s_lo &&
  npHiB U_p D degU s_lo && npLoB E_p P.eDen P.eLo degE s_lo
private lemma npoly_lower_of_cert {P : NPoly} {uDen uNum deg s0 s : Nat}
    (huDen : 1 <= uDen) (hcert : npLoB P uDen uNum deg s0 = true) (hs : s0 <= s) :
    evalL P.neg s <= evalL P.pos s ∧ uNum * s ^ deg <= uDen * P.eval s := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.scale, NPoly.mono, evalL_addL, evalL_scaleL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have hcm : s ^ deg * uNum = uNum * s ^ deg := mul_comm _ _
  have hge : evalL P.neg s <= evalL P.pos s := lml (by omega : uDen * evalL P.neg s <= uDen * evalL P.pos s) (by omega)
  refine ⟨hge, ?_⟩
  dsimp [NPoly.eval]
  have hsub : uDen * (evalL P.pos s - evalL P.neg s) + uDen * evalL P.neg s = uDen * evalL P.pos s := by rw [← Nat.mul_add, Nat.sub_add_cancel hge]
  omega
private lemma npoly_upper_of_cert {P : NPoly} {cHi deg s0 s : Nat}
    (hcert : npHiB P cHi deg s0 = true) (hs : s0 <= s) : P.eval s <= cHi * s ^ deg := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.mono, evalL_addL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero, zero_add] at hle
  have hcm : s ^ deg * cHi = cHi * s ^ deg := mul_comm _ _; dsimp [NPoly.eval]; omega
private lemma npoly_two_lower_of_cert {P : NPoly} {cE0 cE1 degE s0 s : Nat}
    (hge : evalL P.neg s <= evalL P.pos s) (hcert : npTwoLoB P cE0 cE1 degE s0 = true) (hs : s0 <= s) :
    cE0 * s ^ degE <= P.eval s + cE1 * s ^ (degE - 1) := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.mono, evalL_addL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have h1 : s ^ degE * cE0 = cE0 * s ^ degE := mul_comm _ _
  have h2 : s ^ (degE - 1) * cE1 = cE1 * s ^ (degE - 1) := mul_comm _ _; dsimp [NPoly.eval]; omega
private lemma band_uDen_eDen {P : BPm} (h : P.certArith = true) : 1 <= P.uDen ∧ 1 <= P.eDen := by
  unfold BPm.certArith at h; simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, huDen⟩, _⟩, heDen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨huDen, heDen⟩
private lemma prodSub_lower_of_cert {roots : List Nat} {yDen yNum h s0 s : Nat}
    (hroots : ∀ a ∈ roots, a <= s) (hcert : npLoB (NPoly.prodSub roots) yDen yNum h s0 = true) (hs : s0 <= s) :
    yNum * s ^ h <= yDen * pSV roots s := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.scale, NPoly.mono, evalL_addL, evalL_scaleL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have hps := congrArg (yDen * ·) (prodSub_add_eval roots hroots)
  have h1 : yDen * (pSV roots s + evalL (NPoly.prodSub roots).neg s) =
      yDen * pSV roots s + yDen * evalL (NPoly.prodSub roots).neg s := by ring
  have h2 : s ^ h * yNum = yNum * s ^ h := mul_comm _ _; omega
private lemma generic_ratio_step {st kp km e_t cE0 cE1 t0 tx Y0 Y1 E0 E1 : Nat}
    (hY0 : 0 < Y0) (hst : 1 <= st) (he : 2 <= e_t) (hkm : km <= tx)
    (hds : st * e_t + 1 <= t0) (htx : t0 <= tx) (hcE : cE1 <= cE0 * t0 ^ 2)
    (hmono : NPoly.posB (NPoly.compShift (monoPoly kp km cE0 cE1 (st * e_t)) t0) = true)
    (hEhi : E1 <= cE0 * (tx + st) ^ e_t)
    (hElo : cE0 * tx ^ e_t <= E0 + cE1 * tx ^ (e_t - 2))
    (hYs : (tx - km) * Y1 = (kp + tx) * Y0) : Y0 * E1 < Y1 * E0 := by
  have htp : 0 < tx := by have : 1 <= st * e_t := mpos hst (by omega); omega
  have hcT : cE1 <= cE0 * tx ^ 2 := le_trans hcE (ml cE0 (pl htx 2))
  have hpow := pow_add_mul_sub_le st e_t tx (by omega)
  have hlow : tx ^ (e_t - 2) * (cE0 * tx ^ 2 - cE1) <= E0 := by
    have h1 : tx ^ e_t = tx ^ (e_t - 2) * tx ^ 2 := by rw [← pow_add, Nat.sub_add_cancel he]
    have h3 : tx ^ (e_t - 2) * (cE0 * tx ^ 2 - cE1) + cE1 * tx ^ (e_t - 2) = cE0 * tx ^ e_t := by
      rw [h1]; have := Nat.sub_add_cancel hcT
      calc tx ^ (e_t - 2) * (cE0 * tx ^ 2 - cE1) + cE1 * tx ^ (e_t - 2) = tx ^ (e_t - 2) * ((cE0 * tx ^ 2 - cE1) + cE1) := by ring
        _ = tx ^ (e_t - 2) * (cE0 * tx ^ 2) := by rw [this]
        _ = cE0 * (tx ^ (e_t - 2) * tx ^ 2) := by ring
    omega
  have halg := monoPoly_pos_sound hmono htx hkm (by omega) hcT
  have hsr : (tx - km) * E1 < (kp + tx) * E0 := by
    have hexp : tx ^ (e_t + 1) = tx ^ (e_t - 2) * tx ^ 3 := by rw [← pow_add, show e_t - 2 + 3 = e_t + 1 by omega]
    refine Nat.lt_of_mul_lt_mul_left (a := tx - st * e_t) ?_
    calc (tx - st * e_t) * ((tx - km) * E1)
        <= (tx - st * e_t) * ((tx - km) * (cE0 * (tx + st) ^ e_t)) := ml _ (ml _ hEhi)
      _ = (tx - km) * cE0 * ((tx + st) ^ e_t * (tx - st * e_t)) := by ring
      _ <= (tx - km) * cE0 * tx ^ (e_t + 1) := ml _ hpow
      _ = tx ^ (e_t - 2) * ((tx - km) * (cE0 * tx ^ 3)) := by rw [hexp]; ring
      _ < tx ^ (e_t - 2) * ((kp + tx) * (cE0 * tx ^ 2 - cE1) * (tx - st * e_t)) := mlt halg (pp htp)
      _ = (tx - st * e_t) * ((kp + tx) * (tx ^ (e_t - 2) * (cE0 * tx ^ 2 - cE1))) := by ring
      _ <= (tx - st * e_t) * ((kp + tx) * E0) := ml _ (ml _ hlow)
  refine Nat.lt_of_mul_lt_mul_left (a := tx - km) ?_
  calc (tx - km) * (Y0 * E1) = Y0 * ((tx - km) * E1) := by ring
    _ < Y0 * ((kp + tx) * E0) := mlt hsr hY0
    _ = ((kp + tx) * Y0) * E0 := by ring
    _ = ((tx - km) * Y1) * E0 := by rw [← hYs]
    _ = (tx - km) * (Y1 * E0) := by ring
private lemma tail_bnd_mul {K1 K2 p A En Un uN uD D cE0 C_A t dU dE gap : Nat}
    (huD : 1 <= uD) (hEn : En <= cE0 * t ^ dE) (hUn : uN * D * t ^ dU <= uD * Un)
    (hCA : C_A * A <= t ^ gap) (hpr : (t ^ dU) ^ p = t ^ dE * t ^ gap)
    (hC : K1 * uD ^ p * cE0 <= K2 * uN ^ p * D ^ p * C_A) :
    K1 * A * En <= K2 * Un ^ p := lml (by
  calc uD ^ p * (K1 * A * En) <= uD ^ p * (K1 * A * (cE0 * t ^ dE)) := ml _ (ml _ hEn)
    _ = (K1 * uD ^ p * cE0) * (A * t ^ dE) := by ring
    _ <= (K2 * uN ^ p * D ^ p * C_A) * (A * t ^ dE) := mr _ hC
    _ = K2 * uN ^ p * D ^ p * (C_A * A) * t ^ dE := by ring
    _ <= K2 * uN ^ p * D ^ p * t ^ gap * t ^ dE := mr _ (ml _ hCA)
    _ = K2 * (uN * D * t ^ dU) ^ p := by rw [mul_pow, mul_pow, hpr]; ring
    _ <= K2 * (uD * Un) ^ p := ml _ (pl hUn p)
    _ = uD ^ p * (K2 * Un ^ p) := by rw [mul_pow]; ring) (pp huD)
private lemma tail_U_lo {M uNum uDen D t0 t degUt Un : Nat}
    (huDen : 1 <= uDen) (ht0 : t0 <= t) (hUn : uNum * D * t ^ degUt <= uDen * Un)
    (hC : M * uDen <= uNum * D * t0 ^ degUt) : M <= Un := lml (by
  calc uDen * M = M * uDen := by ring
    _ <= uNum * D * t0 ^ degUt := hC
    _ <= uNum * D * t ^ degUt := ml _ (pl ht0 _)
    _ <= uDen * Un := hUn) huDen
private lemma runge_tail_from_bounds {d g D cE0 uNum uDen degUt degEt gap t0 C_A k A B m n scaleY : Nat}
    {Y U E t_fn : Nat -> Nat}
    (hk : 1 <= k) (hd : 2 <= d) (huDen : 1 <= uDen) (hSY : 0 < scaleY)
    (hB : 1 <= B) (hBA : B < A) (ht0 : t0 <= t_fn n) (hCA : C_A * A <= (t_fn n) ^ gap)
    (hdeg : (d - 1) * degUt = degEt + gap) (ht_mono : ∀ x, n <= x -> t0 <= t_fn x)
    (hScaleY : ∀ x, Y x = scaleY * pI x k)
    (hCore : ∀ x, t0 <= t_fn x ->
      Y x + E x = (U x) ^ d ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ g ∣ U x ∧
      E x <= cE0 * (t_fn x) ^ degEt ∧ uNum * D * (t_fn x) ^ degUt <= uDen * U x)
    (hTrapB : trapB d g uNum uDen D cE0 C_A (t0 ^ degUt) = true) :
    B ^ d * pI m k ≠ A ^ d * pI n k := by
  intro hEqP
  have hEqY : B ^ d * Y m = A ^ d * Y n := by
    rw [hScaleY, hScaleY]
    calc B ^ d * (scaleY * pI m k) = scaleY * (B ^ d * pI m k) := by ring
      _ = scaleY * (A ^ d * pI n k) := by rw [hEqP]
      _ = A ^ d * (scaleY * pI n k) := by ring
  have hYpos : ∀ x, 0 < Y x := fun x => by rw [hScaleY]; exact mpos hSY (pIps x k)
  have hYmono : ∀ a b, Y a < Y b -> a < b := fun a b hab => by
    rw [hScaleY, hScaleY] at hab; exact (pIsm hk).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hab)
  set t := t_fn n; obtain ⟨_, _, _, _, hEn, hUn⟩ := hCore n ht0
  have hpr : (t ^ degUt) ^ (d - 1) = t ^ degEt * t ^ gap := by rw [← pow_mul, mul_comm degUt (d - 1), hdeg, pow_add]
  unfold trapB at hTrapB
  by_cases hd2 : d = 2
  · simp only [hd2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hTrapB
    have hU := tail_U_lo huDen ht0 hUn hTrapB.1
    have hBnd : 400 * A * E n <= 799 * g * U n := by
      simpa [pow_one] using tail_bnd_mul (p := 1) (K1 := 400) (K2 := 799 * g) huDen hEn hUn hCA
        (by simpa [hd2] using hpr) (by simpa [pow_one] using hTrapB.2)
    exact runge_overshoot_core hd hB hBA (le_refl n) hYpos hYmono
      (fun x hx => (hCore x (ht_mono x hx)).1) (fun x hx => (hCore x (ht_mono x hx)).2.1)
      (fun x hx => (hCore x (ht_mono x hx)).2.2.1) (fun x hx => (hCore x (ht_mono x hx)).2.2.2.1)
      (by rw [hd2]; exact d2_trap_of_bound (by omega) hU hBnd) hEqY
  · by_cases hd3 : d = 3
    · simp only [hd3, show (3 == 2) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hTrapB
      have hU := tail_U_lo huDen ht0 hUn hTrapB.1
      have hBnd : 400 * A * E n <= 1197 * g * (U n) ^ 2 :=
        tail_bnd_mul (p := 2) (K1 := 400) (K2 := 1197 * g) huDen hEn hUn hCA (by simpa [hd3] using hpr) hTrapB.2
      exact runge_overshoot_core hd hB hBA (le_refl n) hYpos hYmono
        (fun x hx => (hCore x (ht_mono x hx)).1) (fun x hx => (hCore x (ht_mono x hx)).2.1)
        (fun x hx => (hCore x (ht_mono x hx)).2.2.1) (fun x hx => (hCore x (ht_mono x hx)).2.2.2.1)
        (by rw [hd3]; exact d3_trap_of_bound (by omega) hU hBnd) hEqY
    · have hne2 : (d == 2) = false := beq_false_of_ne hd2
      have hne3 : (d == 3) = false := beq_false_of_ne hd3
      simp only [hne2, hne3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hTrapB
      have hU := tail_U_lo (M := 1) huDen ht0 hUn (by simpa [one_mul] using hTrapB.1)
      have hBnd := tail_bnd_mul (p := d - 1) (K1 := 2 ^ (d - 1)) (K2 := d) huDen hEn hUn hCA hpr hTrapB.2
      exact runge_overshoot_core hd hB hBA (le_refl n) hYpos hYmono
        (fun x hx => (hCore x (ht_mono x hx)).1) (fun x hx => (hCore x (ht_mono x hx)).2.1)
        (fun x hx => (hCore x (ht_mono x hx)).2.2.1) (fun _ _ => one_dvd _)
        (dg4_trap_of_bound hd (by omega) hU hBnd) hEqY
private def checkBands (chk : BPm -> Bool) (k A B d : Nat) : Nat -> List BPm -> Nat -> Bool
  | lo, [], hi => Nat.ble hi lo
  | lo, b :: bs, hi =>
    Nat.beq b.k k && Nat.beq b.A A && Nat.beq b.B B && Nat.beq b.d d &&
    Nat.ble b.N_lo lo && chk b &&
    b.scanOk &&
    checkBands chk k A B d b.N_hi bs hi
private lemma checkBands_sound {chk : BPm -> Bool} {k A B d : Nat}
    (hstep : ∀ b, chk b = true -> b.scanOk = true -> BandFree b) :
    ∀ bs lo hi, checkBands chk k A B d lo bs hi = true ->
      ∀ n, lo <= n -> n < hi -> ∀ m, n + k <= m -> B ^ d * pI m k ≠ A ^ d * pI n k
  | [], lo, hi, h, n, h1, h2, _, _ => by simp only [checkBands, Nat.ble_eq] at h; omega
  | b :: bs, lo, hi, h, n, h1, h2, m, hsep => by
    simp only [checkBands, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hk, hA⟩, hB⟩, hd⟩, hlo⟩, hchk⟩, hsc⟩, hrest⟩
    by_cases hlt : n < b.N_hi
    · have := hstep b hchk hsc n (by omega) hlt m (by omega); rwa [hk, hA, hB, hd] at this
    · exact checkBands_sound hstep bs b.N_hi hi hrest n (by omega) h2 m hsep
private lemma close_with_bands {chk : BPm -> Bool} {k A B d : Nat}
    (hstep : ∀ b, chk b = true -> b.scanOk = true -> BandFree b)
    (N0 Ntail : Nat) (bs : List BPm)
    (h0 : checkRange k (A ^ d) (B ^ d) N0 = true)
    (hb : checkBands chk k A B d N0 bs Ntail = true)
    (htail : ∀ m n, Ntail <= n -> B ^ d * pI m k ≠ A ^ d * pI n k) :
    NRS k A B d := fun m n hsep => by
  by_cases h1 : n < N0
  · exact no_pow_sol_lt_of_decide h0 n h1 m hsep
  · by_cases h2 : n < Ntail
    · exact checkBands_sound hstep bs N0 Ntail hb n (by omega) h2 m hsep
    · exact htail m n (by omega)
private lemma even_Y_lo {D d h yNum yDen s0 x : Nat}
    (hYloB : npLoB (NPoly.prodSub (eRt h)) yDen yNum h s0 = true)
    (hsx : s0 <= (2 * x + 2 * h + 1) ^ 2) :
    yNum * D ^ d * (2 * x + 2 * h + 1) ^ (2 * h) <= yDen * (D ^ d * 2 ^ (2 * h) * pI x (2 * h)) := by
  have h1 := ml (D ^ d) (prodSub_lower_of_cert (evenRoots_le (t := 2 * x + 2 * h + 1) (by omega)) hYloB hsx)
  have hpe : D ^ d * 2 ^ (2 * h) * pI x (2 * h) = D ^ d * pSV (eRt h) ((2 * x + 2 * h + 1) ^ 2) := by rw [mul_assoc, prodInterval_even_eq]
  rw [hpe, pow_mul]; linarith
private lemma even_Y_hi (D d h x : Nat) :
    D ^ d * 2 ^ (2 * h) * pI x (2 * h) <= D ^ d * (2 * x + 2 * h + 1) ^ (2 * h) := by
  have hpe : D ^ d * 2 ^ (2 * h) * pI x (2 * h) = D ^ d * pSV (eRt h) ((2 * x + 2 * h + 1) ^ 2) := by rw [mul_assoc, prodInterval_even_eq]
  have hle := prodSubVal_le_pow (eRt h) ((2 * x + 2 * h + 1) ^ 2); rw [show (eRt h).length = h by simp [eRt]] at hle
  rw [hpe, pow_mul]; exact ml _ hle
private lemma mul_t_lo {c d t uDen u : Nat} (h : c * (t ^ 2) ^ d <= uDen * u) :
    c * t ^ (2 * d + 1) <= uDen * (t * u) := by
  have hm := ml t h
  calc c * t ^ (2 * d + 1) = t * (c * (t ^ 2) ^ d) := by rw [← pow_mul, pow_succ']; ring
    _ <= t * (uDen * u) := hm
    _ = uDen * (t * u) := by ring
private lemma mul_t_hi {c d t u : Nat} (h : u <= c * (t ^ 2) ^ d) :
    t * u <= c * t ^ (2 * d + 1) := by
  have hm := ml t h
  calc t * u <= t * (c * (t ^ 2) ^ d) := hm
    _ = c * t ^ (2 * d + 1) := by rw [← pow_mul, pow_succ']; ring
private structure ESS where
  h : Nat
  d : Nat
  D : Nat
  a2 : Nat
  modFin : Nat
  degU : Nat
  degE : Nat
  U_p : NPoly
  E_p : NPoly
  Qw : NPoly
  cE0 : Nat
  cE1 : Nat
  uNum : Nat
  uDen : Nat
  t0 : Nat
  C_A : Nat
private def ESS.g (S : ESS) : Nat := 2 ^ S.a2 * S.modFin
private def ESS.mkBand (S : ESS) (A B : Nat) := mkB (2 * S.h) S.d A B S.g S.D S.cE0 2 (2 * S.h + 1) (2 * S.degU) (2 * S.degE) 2
private def ESS.cert (S : ESS) : Bool :=
  let s0 := S.t0 ^ 2
  Nat.ble 1 S.h && Nat.ble 2 S.d && Nat.ble 1 S.D && Nat.ble 1 S.modFin &&
  Nat.ble 1 S.degU && Nat.ble 1 S.degE && Nat.ble 1 S.cE0 &&
  Nat.ble 1 S.uNum && Nat.ble 1 S.uDen && Nat.ble 1 S.C_A &&
  Nat.beq S.h (S.d * S.degU) && Nat.beq ((S.d - 1) * S.degU) (S.degE + 1) &&
  Nat.ble (2 * S.h + 1) S.t0 && Nat.ble (4 * S.degE + 1) S.t0 && Nat.ble S.cE1 (S.cE0 * s0) &&
  NPoly.eqB (NPoly.add (NPoly.scale (S.D ^ S.d) (NPoly.prodSub (eRt S.h))) S.E_p) (NPoly.pow S.U_p S.d) &&
  NPoly.posB (NPoly.compShift S.E_p s0) && npHiB S.E_p S.cE0 S.degE s0 &&
  npTwoLoB S.E_p S.cE0 S.cE1 S.degE s0 && npLoB S.U_p S.uDen (S.uNum * S.D) S.degU s0 &&
  NPoly.posB (NPoly.compShift (monoPoly (2 * S.h + 1) (2 * S.h - 1) S.cE0 S.cE1 (4 * S.degE)) S.t0) &&
  NPoly.eqB (NPoly.compLinear S.U_p 1 8) (NPoly.scale (2 ^ S.a2) S.Qw) &&
  (List.range (2 * S.modFin)).all (fun r =>
    let w := (r * (r + (2 * S.h + 1)) / 2 + S.h * (S.h + 1) / 2) % S.modFin
    Nat.beq (evalLMod S.Qw.pos w S.modFin % S.modFin) (evalLMod S.Qw.neg w S.modFin % S.modFin)) &&
  trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU))
private lemma evenS_core (S : ESS) (hc : S.cert = true) :
    let Y := fun x => S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h)
    let U := fun x => S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    let E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    2 <= S.d ∧ 1 <= S.h ∧ 1 <= S.D ∧ 1 <= S.uDen ∧ (S.d - 1) * (2 * S.degU) = 2 * S.degE + 2 ∧
    (∀ x, S.t0 <= 2 * x + 2 * S.h + 1 ->
      Y x + E x = (U x) ^ S.d ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ S.g ∣ U x ∧
      E x <= S.cE0 * (2 * x + 2 * S.h + 1) ^ (2 * S.degE) ∧
      S.uNum * S.D * (2 * x + 2 * S.h + 1) ^ (2 * S.degU) <= S.uDen * U x) ∧
    trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU)) = true := by
  unfold ESS.cert at hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hd⟩, hD⟩, hmf⟩, hdegU⟩, hdegE⟩, hcE0⟩,
    huNum⟩, huDen⟩, hCA⟩, hhd⟩, hDR⟩, ht0h⟩, h4d⟩, hcE1⟩,
    hIdB⟩, hEpB⟩, hEhB⟩, hElB⟩, hUlB⟩, hMB⟩, hLinB⟩, hModB⟩, hTB⟩
  refine ⟨hd, hh, hD, huDen, by rw [← mul_assoc, mul_comm (S.d - 1) 2, mul_assoc, hDR]; ring, ?_, hTB⟩
  intro x htx; set t := 2 * x + 2 * S.h + 1; set s := t ^ 2
  have hs0 : S.t0 ^ 2 <= s := pl htx 2
  have hEp := NPoly.posB_shift_sound hEpB hs0
  have hEge : evalL S.E_p.neg s <= evalL S.E_p.pos s := Nat.le_of_lt hEp
  have ⟨hUge, hUlo⟩ := npoly_lower_of_cert huDen hUlB hs0
  have hEhi := npoly_upper_of_cert hEhB hs0
  have hElo := npoly_two_lower_of_cert hEge hElB hs0
  have hEh1 := npoly_upper_of_cert hEhB (pl (by omega : S.t0 <= 2 * (x + 1) + 2 * S.h + 1) 2)
  have hId : S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h) + S.E_p.eval s = (S.U_p.eval s) ^ S.d := by
    rw [mul_assoc, prodInterval_even_eq, show (2 * x + 2 * S.h + 1) ^ 2 = s from rfl]
    have hF := congrArg (S.D ^ S.d * ·) (prodSub_add_eval (eRt S.h) (evenRoots_le (t := t) (by omega)))
    change S.D ^ S.d * (pSV (eRt S.h) s + evalL (NPoly.prodSub (eRt S.h)).neg s) =
      S.D ^ S.d * evalL (NPoly.prodSub (eRt S.h)).pos s at hF
    have hUpow := NPoly.pow_add_eval S.d (show S.U_p.eval s + evalL S.U_p.neg s = evalL S.U_p.pos s from Nat.sub_add_cancel hUge)
    have hEeq : S.E_p.eval s + evalL S.E_p.neg s = evalL S.E_p.pos s := Nat.sub_add_cancel hEge
    have heq := NPoly.eqB_sound hIdB s
    simp only [NPoly.add, NPoly.scale, evalL_addL, evalL_scaleL] at heq; rw [Nat.mul_add] at hF; omega
  have hRt : (S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h)) * S.E_p.eval ((2 * (x + 1) + 2 * S.h + 1) ^ 2) <
      (S.D ^ S.d * 2 ^ (2 * S.h) * pI (x + 1) (2 * S.h)) * S.E_p.eval s :=
    generic_ratio_step (st := 2) (kp := 2 * S.h + 1) (km := 2 * S.h - 1) (e_t := 2 * S.degE) (t0 := S.t0) (tx := t)
      (mpos (mpos (pp hD) (pp (by decide : 0 < 2))) (pIps x (2 * S.h)))
      (by decide) (by omega) (by dsimp [t]; omega) (by omega) htx hcE1
      (by simpa [show 2 * (2 * S.degE) = 4 * S.degE by ring] using hMB)
      (by simpa [← pow_mul, show 2 * (x + 1) + 2 * S.h + 1 = t + 2 by dsimp [t]; omega] using hEh1)
      (by simpa [s, ← pow_mul, show 2 * (S.degE - 1) = 2 * S.degE - 2 by omega] using hElo)
      (by have hps := congrArg (S.D ^ S.d * 2 ^ (2 * S.h) * 2 * ·) (pIsc x (2 * S.h))
          rw [show t - (2 * S.h - 1) = 2 * (x + 1) by dsimp [t]; omega, show 2 * S.h + 1 + t = 2 * (x + 2 * S.h + 1) by dsimp [t]; omega]; linarith)
  exact ⟨hId, Nat.sub_pos_of_lt hEp, hRt, dvd_even_w_of_check hmf hLinB hModB hUge,
    by simpa [s, ← pow_mul] using hEhi, by simpa [s, ← pow_mul] using hUlo⟩
private theorem ESS.rTl {S : ESS} (hc : S.cert = true) {A B m n : Nat}
    (hB : 1 <= B) (hBA : B < A) (ht0 : S.t0 <= 2 * n + 2 * S.h + 1)
    (hCA : S.C_A * A <= (2 * n + 2 * S.h + 1) ^ 2) :
    B ^ S.d * pI m (2 * S.h) ≠ A ^ S.d * pI n (2 * S.h) := by
  obtain ⟨hd, hh, hD, huDen, hdeg, hCore, hTrapB⟩ := evenS_core S hc
  exact runge_tail_from_bounds (by omega) hd huDen (mpos (pp hD) (pp (by decide : 0 < 2)))
    hB hBA ht0 hCA hdeg (fun x hx => by omega) (fun _ => rfl) hCore hTrapB
private def ESS.bandCheck (S : ESS) (P : BPm) : Bool :=
  let t_lo := 2 * P.N_lo + 2 * S.h + 1
  P.certArith && Nat.beq P.k (2 * S.h) && Nat.beq P.d S.d && Nat.beq P.g S.g &&
  Nat.beq P.D S.D && Nat.beq P.cE0 S.cE0 && Nat.beq P.a_t 2 &&
  Nat.beq P.b_t (2 * S.h + 1) && Nat.beq P.degUt (2 * S.degU) &&
  Nat.beq P.degEt (2 * S.degE) && Nat.ble S.t0 t_lo &&
  bandPolyCheck (eRt S.h) S.U_p S.E_p S.h S.degU S.degE S.D P (t_lo ^ 2)
private theorem ESS.runge_band {S : ESS} (hc : S.cert = true) (P : BPm)
    (hbc : S.bandCheck P = true)
    (hScan : P.scanOk = true) : BandFree P := by
  unfold ESS.bandCheck bandPolyCheck at hbc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hArith, hkE⟩, hdE⟩, hgE⟩, hDE⟩, hcE0E⟩, hatE⟩, hbtE⟩, hduE⟩, hdeE⟩,
    htlo⟩, ⟨⟨⟨hYloB, hUloB⟩, hUhiB⟩, hEloB⟩⟩
  obtain ⟨_, _, hD, _, _, hCore, _⟩ := evenS_core S hc
  obtain ⟨huDenP, heDenP⟩ := band_uDen_eDen hArith
  have htx : ∀ x, P.N_lo <= x -> S.t0 <= 2 * x + 2 * S.h + 1 := fun x hx => by omega
  have hsx : ∀ x, P.N_lo <= x -> (2 * P.N_lo + 2 * S.h + 1) ^ 2 <= (2 * x + 2 * S.h + 1) ^ 2 := fun x hx => pl (by omega) 2
  refine runge_band_elim P
    (Y := fun x => S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h))
    (U := fun x => S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (scaleY := S.D ^ S.d * 2 ^ (2 * S.h)) (fun _ => by rw [hkE]) (mpos (pp hD) (pp (by decide : 0 < 2)))
    hArith (fun x hx => by rw [hdE]; exact (hCore x (htx x hx)).1)
    (fun x hx => (hCore x (htx x hx)).2.2.1) (fun x hx => by rw [hgE]; exact (hCore x (htx x hx)).2.2.2.1)
    (fun x hx => by rw [hkE, hdE, hDE, hatE, hbtE, ← Nat.add_assoc]; exact even_Y_lo hYloB (hsx x hx))
    (fun x hx => by rw [hkE, hdE, hDE, hatE, hbtE, ← Nat.add_assoc]; exact even_Y_hi S.D S.d S.h x)
    (fun x hx => by rw [hatE, hbtE, hduE, ← Nat.add_assoc, pow_mul]; exact (npoly_lower_of_cert huDenP hUloB (hsx x hx)).2)
    (fun x hx => by rw [hDE, hatE, hbtE, hduE, ← Nat.add_assoc, pow_mul]; exact npoly_upper_of_cert hUhiB (hsx x hx))
    (fun x hx => by rw [hatE, hbtE, hdeE, ← Nat.add_assoc, pow_mul]; exact (npoly_lower_of_cert heDenP hEloB (hsx x hx)).2)
    (fun x hx => by rw [hcE0E, hatE, hbtE, hdeE, ← Nat.add_assoc]; exact (hCore x (htx x hx)).2.2.2.2.1)
    hScan
private lemma ESS.close (S : ESS) (hc : S.cert = true) (A B N0 Ntail : Nat) (bs : List BPm)
    (ha : (Nat.ble 1 B && Nat.ble (B + 1) A && Nat.ble S.t0 (2 * Ntail + 2 * S.h + 1) &&
      Nat.ble (S.C_A * A) ((2 * Ntail + 2 * S.h + 1) ^ 2)) = true)
    (h0 : checkRange (2 * S.h) (A ^ S.d) (B ^ S.d) N0 = true)
    (hb : checkBands S.bandCheck (2 * S.h) A B S.d N0 bs Ntail = true) : NRS (2 * S.h) A B S.d := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ha; rcases ha with ⟨⟨⟨hB, hBA⟩, ht⟩, hCA⟩
  exact close_with_bands (S.runge_band hc) N0 Ntail bs h0 hb fun _ n hn =>
    S.rTl hc hB (by omega) (by omega) (le_trans hCA (pl (by omega : 2 * Ntail + 2 * S.h + 1 <= 2 * n + 2 * S.h + 1) 2))
private structure EOHS where
  h : Nat
  d : Nat
  D : Nat
  g : Nat
  degU : Nat
  degE : Nat
  U_p : NPoly
  E_p : NPoly
  cE0 : Nat
  cE1 : Nat
  uNum : Nat
  uDen : Nat
  t0 : Nat
  C_A : Nat
private def EOHS.mkBand (S : EOHS) (A B : Nat) := mkB (2 * S.h) S.d A B S.g S.D S.cE0 2 (2 * S.h + 1) (2 * S.degU + 1) (2 * S.degE) 1
private def EOHS.cert (S : EOHS) : Bool :=
  let s0 := S.t0 ^ 2
  Nat.ble 1 S.h && Nat.ble 2 S.d && Nat.ble 1 S.D && Nat.ble 1 S.g &&
  Nat.ble 1 S.degU && Nat.ble 1 S.degE && Nat.ble 1 S.cE0 &&
  Nat.ble 1 S.uNum && Nat.ble 1 S.uDen && Nat.ble 1 S.C_A &&
  Nat.beq (2 * (S.d / 2)) S.d && Nat.beq ((S.d - 1) * (2 * S.degU + 1)) (2 * S.degE + 1) &&
  Nat.ble (2 * S.h + 1) S.t0 && Nat.ble (4 * S.degE + 1) S.t0 && Nat.ble S.cE1 (S.cE0 * s0) &&
  NPoly.eqB (NPoly.add (NPoly.scale (S.D ^ S.d) (NPoly.prodSub (eRt S.h))) S.E_p) (NPoly.shift (S.d / 2) (NPoly.pow S.U_p S.d)) &&
  NPoly.posB (NPoly.compShift S.E_p s0) && npHiB S.E_p S.cE0 S.degE s0 &&
  npTwoLoB S.E_p S.cE0 S.cE1 S.degE s0 && npLoB S.U_p S.uDen (S.uNum * S.D) S.degU s0 &&
  NPoly.posB (NPoly.compShift (monoPoly (2 * S.h + 1) (2 * S.h - 1) S.cE0 S.cE1 (4 * S.degE)) S.t0) &&
  (List.range S.g).all (fun r =>
    let t := 2 * r + (2 * S.h + 1); let s := (t * t) % S.g
    Nat.beq ((t * evalLMod S.U_p.pos s S.g) % S.g) ((t * evalLMod S.U_p.neg s S.g) % S.g)) &&
  trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1))
private lemma evenOddHalf_core (S : EOHS) (hc : S.cert = true) :
    let Y := fun x => S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h)
    let U := fun x => (2 * x + 2 * S.h + 1) * S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    let E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    2 <= S.d ∧ 1 <= S.h ∧ 1 <= S.D ∧ 1 <= S.uDen ∧ (S.d - 1) * (2 * S.degU + 1) = 2 * S.degE + 1 ∧
    (∀ x, S.t0 <= 2 * x + 2 * S.h + 1 ->
      Y x + E x = (U x) ^ S.d ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ S.g ∣ U x ∧
      E x <= S.cE0 * (2 * x + 2 * S.h + 1) ^ (2 * S.degE) ∧
      S.uNum * S.D * (2 * x + 2 * S.h + 1) ^ (2 * S.degU + 1) <= S.uDen * U x) ∧
    trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1)) = true := by
  unfold EOHS.cert at hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hd⟩, hD⟩, hg⟩, hdegU⟩, hdegE⟩, hcE0⟩,
    huNum⟩, huDen⟩, hCA⟩, hdeven⟩, hDR⟩, ht0h⟩, h4d⟩, hcE1⟩,
    hIdB⟩, hEpB⟩, hEhB⟩, hElB⟩, hUlB⟩, hMB⟩, hModB⟩, hTB⟩
  refine ⟨hd, hh, hD, huDen, hDR, ?_, hTB⟩
  intro x htx; set t := 2 * x + 2 * S.h + 1; set s := t ^ 2
  have hs0 : S.t0 ^ 2 <= s := pl htx 2
  have hEp := NPoly.posB_shift_sound hEpB hs0
  have hEge : evalL S.E_p.neg s <= evalL S.E_p.pos s := Nat.le_of_lt hEp
  have ⟨hUge, hUlo⟩ := npoly_lower_of_cert huDen hUlB hs0
  have hEhi := npoly_upper_of_cert hEhB hs0
  have hElo := npoly_two_lower_of_cert hEge hElB hs0
  have hEh1 := npoly_upper_of_cert hEhB (pl (by omega : S.t0 <= 2 * (x + 1) + 2 * S.h + 1) 2)
  have hId : S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h) + S.E_p.eval s = (t * S.U_p.eval s) ^ S.d := by
    rw [mul_assoc, prodInterval_even_eq, show (2 * x + 2 * S.h + 1) ^ 2 = s from rfl]
    have hF := congrArg (S.D ^ S.d * ·) (prodSub_add_eval (eRt S.h) (evenRoots_le (t := t) (by omega)))
    change S.D ^ S.d * (pSV (eRt S.h) s + evalL (NPoly.prodSub (eRt S.h)).neg s) =
      S.D ^ S.d * evalL (NPoly.prodSub (eRt S.h)).pos s at hF
    have hUpow := congrArg (s ^ (S.d / 2) * ·) (NPoly.pow_add_eval S.d (show S.U_p.eval s + evalL S.U_p.neg s = evalL S.U_p.pos s from Nat.sub_add_cancel hUge))
    have hEeq : S.E_p.eval s + evalL S.E_p.neg s = evalL S.E_p.pos s := Nat.sub_add_cancel hEge
    have heq := NPoly.eqB_sound hIdB s
    simp only [NPoly.add, NPoly.scale, NPoly.shift, evalL_addL, evalL_scaleL, evalL_shiftL] at heq
    have htp : (t * S.U_p.eval s) ^ S.d = s ^ (S.d / 2) * (S.U_p.eval s) ^ S.d := by rw [mul_pow]; congr 1; dsimp [s]; rw [← pow_mul, hdeven]
    rw [htp]; rw [Nat.mul_add] at hF hUpow; omega
  have hRt : (S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h)) * S.E_p.eval ((2 * (x + 1) + 2 * S.h + 1) ^ 2) <
      (S.D ^ S.d * 2 ^ (2 * S.h) * pI (x + 1) (2 * S.h)) * S.E_p.eval s :=
    generic_ratio_step (st := 2) (kp := 2 * S.h + 1) (km := 2 * S.h - 1) (e_t := 2 * S.degE) (t0 := S.t0) (tx := t)
      (mpos (mpos (pp hD) (pp (by decide : 0 < 2))) (pIps x (2 * S.h)))
      (by decide) (by omega) (by dsimp [t]; omega) (by omega) htx hcE1
      (by simpa [show 2 * (2 * S.degE) = 4 * S.degE by ring] using hMB)
      (by simpa [← pow_mul, show 2 * (x + 1) + 2 * S.h + 1 = t + 2 by dsimp [t]; omega] using hEh1)
      (by simpa [s, ← pow_mul, show 2 * (S.degE - 1) = 2 * S.degE - 2 by omega] using hElo)
      (by have hps := congrArg (S.D ^ S.d * 2 ^ (2 * S.h) * 2 * ·) (pIsc x (2 * S.h))
          rw [show t - (2 * S.h - 1) = 2 * (x + 1) by dsimp [t]; omega, show 2 * S.h + 1 + t = 2 * (x + 2 * S.h + 1) by dsimp [t]; omega]; linarith)
  have hDiv : S.g ∣ t * S.U_p.eval s := by
    have := dvd_t_poly_of_check hg hModB (x := x) (by simpa [t, s, Nat.add_assoc] using hUge); simpa [t, s, Nat.add_assoc] using this
  exact ⟨hId, Nat.sub_pos_of_lt hEp, hRt, hDiv, by simpa [s, ← pow_mul] using hEhi, mul_t_lo hUlo⟩
private theorem EOHS.rTl {S : EOHS} (hc : S.cert = true) {A B m n : Nat}
    (hB : 1 <= B) (hBA : B < A) (ht0 : S.t0 <= 2 * n + 2 * S.h + 1)
    (hCA : S.C_A * A <= 2 * n + 2 * S.h + 1) :
    B ^ S.d * pI m (2 * S.h) ≠ A ^ S.d * pI n (2 * S.h) := by
  obtain ⟨hd, hh, hD, huDen, hdeg, hCore, hTrapB⟩ := evenOddHalf_core S hc
  exact runge_tail_from_bounds (by omega) hd huDen (mpos (pp hD) (pp (by decide : 0 < 2)))
    hB hBA ht0 (by simpa [pow_one] using hCA) hdeg (fun x hx => by omega) (fun _ => rfl) hCore hTrapB
private def EOHS.bandCheck (S : EOHS) (P : BPm) : Bool :=
  let t_lo := 2 * P.N_lo + 2 * S.h + 1
  P.certArith && Nat.beq P.k (2 * S.h) && Nat.beq P.d S.d && Nat.beq P.g S.g &&
  Nat.beq P.D S.D && Nat.beq P.cE0 S.cE0 && Nat.beq P.a_t 2 &&
  Nat.beq P.b_t (2 * S.h + 1) && Nat.beq P.degUt (2 * S.degU + 1) &&
  Nat.beq P.degEt (2 * S.degE) && Nat.ble S.t0 t_lo &&
  bandPolyCheck (eRt S.h) S.U_p S.E_p S.h S.degU S.degE S.D P (t_lo ^ 2)
private theorem EOHS.runge_band {S : EOHS} (hc : S.cert = true) (P : BPm)
    (hbc : S.bandCheck P = true)
    (hScan : P.scanOk = true) : BandFree P := by
  unfold EOHS.bandCheck bandPolyCheck at hbc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hArith, hkE⟩, hdE⟩, hgE⟩, hDE⟩, hcE0E⟩, hatE⟩, hbtE⟩, hduE⟩, hdeE⟩,
    htlo⟩, ⟨⟨⟨hYloB, hUloB⟩, hUhiB⟩, hEloB⟩⟩
  obtain ⟨_, _, hD, _, _, hCore, _⟩ := evenOddHalf_core S hc
  obtain ⟨huDenP, heDenP⟩ := band_uDen_eDen hArith
  have htx : ∀ x, P.N_lo <= x -> S.t0 <= 2 * x + 2 * S.h + 1 := fun x hx => by omega
  have hsx : ∀ x, P.N_lo <= x -> (2 * P.N_lo + 2 * S.h + 1) ^ 2 <= (2 * x + 2 * S.h + 1) ^ 2 := fun x hx => pl (by omega) 2
  refine runge_band_elim P
    (Y := fun x => S.D ^ S.d * 2 ^ (2 * S.h) * pI x (2 * S.h))
    (U := fun x => (2 * x + 2 * S.h + 1) * S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (scaleY := S.D ^ S.d * 2 ^ (2 * S.h)) (fun _ => by rw [hkE]) (mpos (pp hD) (pp (by decide : 0 < 2)))
    hArith (fun x hx => by rw [hdE]; exact (hCore x (htx x hx)).1)
    (fun x hx => (hCore x (htx x hx)).2.2.1) (fun x hx => by rw [hgE]; exact (hCore x (htx x hx)).2.2.2.1)
    (fun x hx => by rw [hkE, hdE, hDE, hatE, hbtE, ← Nat.add_assoc]; exact even_Y_lo hYloB (hsx x hx))
    (fun x hx => by rw [hkE, hdE, hDE, hatE, hbtE, ← Nat.add_assoc]; exact even_Y_hi S.D S.d S.h x)
    (fun x hx => by rw [hatE, hbtE, hduE, ← Nat.add_assoc]; exact mul_t_lo (npoly_lower_of_cert huDenP hUloB (hsx x hx)).2)
    (fun x hx => by rw [hDE, hatE, hbtE, hduE, ← Nat.add_assoc]; exact mul_t_hi (npoly_upper_of_cert hUhiB (hsx x hx)))
    (fun x hx => by rw [hatE, hbtE, hdeE, ← Nat.add_assoc, pow_mul]; exact (npoly_lower_of_cert heDenP hEloB (hsx x hx)).2)
    (fun x hx => by rw [hcE0E, hatE, hbtE, hdeE, ← Nat.add_assoc]; exact (hCore x (htx x hx)).2.2.2.2.1)
    hScan
private lemma EOHS.close (S : EOHS) (hc : S.cert = true) (A B N0 Ntail : Nat) (bs : List BPm)
    (ha : (Nat.ble 1 B && Nat.ble (B + 1) A && Nat.ble S.t0 (2 * Ntail + 2 * S.h + 1) &&
      Nat.ble (S.C_A * A) (2 * Ntail + 2 * S.h + 1)) = true)
    (h0 : checkRange (2 * S.h) (A ^ S.d) (B ^ S.d) N0 = true)
    (hb : checkBands S.bandCheck (2 * S.h) A B S.d N0 bs Ntail = true) : NRS (2 * S.h) A B S.d := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ha; rcases ha with ⟨⟨⟨hB, hBA⟩, ht⟩, hCA⟩
  exact close_with_bands (S.runge_band hc) N0 Ntail bs h0 hb fun _ n hn =>
    S.rTl hc hB (by omega) (by omega) (le_trans hCA (by omega))
private structure OSS where
  h : Nat
  d : Nat
  D : Nat
  g : Nat
  degU : Nat
  degE : Nat
  U_p : NPoly
  E_p : NPoly
  cE0 : Nat
  cE1 : Nat
  uNum : Nat
  uDen : Nat
  t0 : Nat
  C_A : Nat
private def OSS.mkBand (S : OSS) (A B : Nat) := mkB (2 * S.h + 1) S.d A B S.g S.D S.cE0 1 (S.h + 1) (2 * S.degU + 1) (2 * S.degE + 1) 1
private def OSS.cert (S : OSS) : Bool :=
  let s0 := S.t0 ^ 2
  Nat.ble 1 S.h && Nat.ble 3 S.d && Nat.ble 1 S.D && Nat.ble 1 S.g &&
  Nat.ble 1 S.degU && Nat.ble 1 S.degE && Nat.ble 1 S.cE0 &&
  Nat.ble 1 S.uNum && Nat.ble 1 S.uDen && Nat.ble 1 S.C_A &&
  Nat.beq (2 * ((S.d - 1) / 2) + 1) S.d && Nat.beq ((S.d - 1) * (2 * S.degU + 1)) (2 * S.degE + 2) &&
  Nat.ble (S.h + 1) S.t0 && Nat.ble (2 * S.degE + 2) S.t0 && Nat.ble S.cE1 (S.cE0 * s0) &&
  NPoly.eqB (NPoly.add (NPoly.scale (S.D ^ S.d) (NPoly.prodSub (oddRoots S.h))) S.E_p) (NPoly.shift ((S.d - 1) / 2) (NPoly.pow S.U_p S.d)) &&
  NPoly.posB (NPoly.compShift S.E_p s0) && npHiB S.E_p S.cE0 S.degE s0 &&
  npTwoLoB S.E_p S.cE0 S.cE1 S.degE s0 && npLoB S.U_p S.uDen (S.uNum * S.D) S.degU s0 &&
  NPoly.posB (NPoly.compShift (monoPoly (S.h + 1) S.h S.cE0 S.cE1 (2 * S.degE + 1)) S.t0) &&
  (List.range S.g).all (fun r =>
    let t := r + (S.h + 1); let s := (t * t) % S.g
    Nat.beq ((t * evalLMod S.U_p.pos s S.g) % S.g) ((t * evalLMod S.U_p.neg s S.g) % S.g)) &&
  trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1))
private lemma oddS_core (S : OSS) (hc : S.cert = true) :
    let Y := fun x => S.D ^ S.d * pI x (2 * S.h + 1)
    let U := fun x => (x + S.h + 1) * S.U_p.eval ((x + S.h + 1) ^ 2)
    let E := fun x => (x + S.h + 1) * S.E_p.eval ((x + S.h + 1) ^ 2)
    3 <= S.d ∧ 1 <= S.h ∧ 1 <= S.D ∧ 1 <= S.uDen ∧ (S.d - 1) * (2 * S.degU + 1) = (2 * S.degE + 1) + 1 ∧
    (∀ x, S.t0 <= x + S.h + 1 ->
      Y x + E x = (U x) ^ S.d ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ S.g ∣ U x ∧
      E x <= S.cE0 * (x + S.h + 1) ^ (2 * S.degE + 1) ∧
      S.uNum * S.D * (x + S.h + 1) ^ (2 * S.degU + 1) <= S.uDen * U x) ∧
    trapB S.d S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1)) = true := by
  unfold OSS.cert at hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hd⟩, hD⟩, hg⟩, hdegU⟩, hdegE⟩, hcE0⟩,
    huNum⟩, huDen⟩, hCA⟩, hdodd⟩, hDR⟩, ht0h⟩, h2d⟩, hcE1⟩,
    hIdB⟩, hEpB⟩, hEhB⟩, hElB⟩, hUlB⟩, hMB⟩, hModB⟩, hTB⟩
  refine ⟨hd, hh, hD, huDen, by omega, ?_, hTB⟩
  intro x htx; set t := x + S.h + 1; set s := t ^ 2
  have hs0 : S.t0 ^ 2 <= s := pl htx 2
  have hEp := NPoly.posB_shift_sound hEpB hs0
  have hEge : evalL S.E_p.neg s <= evalL S.E_p.pos s := Nat.le_of_lt hEp
  have ⟨hUge, hUlo⟩ := npoly_lower_of_cert huDen hUlB hs0
  have hEhi := npoly_upper_of_cert hEhB hs0
  have hElo := npoly_two_lower_of_cert hEge hElB hs0
  have hEh1 := npoly_upper_of_cert hEhB (pl (by omega : S.t0 <= x + 1 + S.h + 1) 2)
  have hId : S.D ^ S.d * pI x (2 * S.h + 1) + t * S.E_p.eval s = (t * S.U_p.eval s) ^ S.d := by
    have hcore : S.D ^ S.d * pSV (oddRoots S.h) s + S.E_p.eval s = s ^ ((S.d - 1) / 2) * (S.U_p.eval s) ^ S.d := by
      have hF := congrArg (S.D ^ S.d * ·) (prodSub_add_eval (oddRoots S.h) (oddRoots_le (t := t) (by omega)))
      change S.D ^ S.d * (pSV (oddRoots S.h) s + evalL (NPoly.prodSub (oddRoots S.h)).neg s) =
        S.D ^ S.d * evalL (NPoly.prodSub (oddRoots S.h)).pos s at hF
      have hUpow := congrArg (s ^ ((S.d - 1) / 2) * ·) (NPoly.pow_add_eval S.d (show S.U_p.eval s + evalL S.U_p.neg s = evalL S.U_p.pos s from Nat.sub_add_cancel hUge))
      have hEeq : S.E_p.eval s + evalL S.E_p.neg s = evalL S.E_p.pos s := Nat.sub_add_cancel hEge
      have heq := NPoly.eqB_sound hIdB s
      simp only [NPoly.add, NPoly.scale, NPoly.shift, evalL_addL, evalL_scaleL, evalL_shiftL] at heq; rw [Nat.mul_add] at hF hUpow; omega
    have hmul := congrArg (t * ·) hcore
    have hpe : S.D ^ S.d * pI x (2 * S.h + 1) = t * (S.D ^ S.d * pSV (oddRoots S.h) s) := by rw [prodInterval_odd_eq]; dsimp [t, s]; ring
    have htp : (t * S.U_p.eval s) ^ S.d = t * (s ^ ((S.d - 1) / 2) * (S.U_p.eval s) ^ S.d) := by
      rw [mul_pow]; dsimp [s]; rw [← pow_mul, ← mul_assoc, ← pow_succ', hdodd]
    rw [hpe, htp]; linarith
  have hElo_t : S.cE0 * t ^ (2 * S.degE + 1) <= t * S.E_p.eval s + S.cE1 * t ^ (2 * S.degE + 1 - 2) := by
    have hm := ml t hElo
    have h1 : t * (S.cE0 * s ^ S.degE) = S.cE0 * t ^ (2 * S.degE + 1) := by dsimp [s]; rw [← pow_mul, pow_succ']; ring
    have h2 : t * (S.cE1 * s ^ (S.degE - 1)) = S.cE1 * t ^ (2 * S.degE + 1 - 2) := by
      dsimp [s]; rw [← pow_mul, show 2 * S.degE + 1 - 2 = 2 * (S.degE - 1) + 1 by omega, pow_succ']; ring
    linarith
  have hRt : (S.D ^ S.d * pI x (2 * S.h + 1)) * ((x + 1 + S.h + 1) * S.E_p.eval ((x + 1 + S.h + 1) ^ 2)) <
      (S.D ^ S.d * pI (x + 1) (2 * S.h + 1)) * (t * S.E_p.eval s) :=
    generic_ratio_step (st := 1) (kp := S.h + 1) (km := S.h) (e_t := 2 * S.degE + 1) (t0 := S.t0) (tx := t)
      (mpos (pp hD) (pIps x (2 * S.h + 1)))
      (by decide) (by omega) (by dsimp [t]; omega) (by omega) htx hcE1
      (by simpa [one_mul] using hMB)
      (by rw [show x + 1 + S.h + 1 = t + 1 by dsimp [t]; omega] at hEh1 ⊢; exact mul_t_hi hEh1)
      hElo_t
      (by have hps := congrArg (S.D ^ S.d * ·) (pIsc x (2 * S.h + 1))
          rw [show t - S.h = x + 1 by dsimp [t]; omega, show S.h + 1 + t = x + (2 * S.h + 1) + 1 by dsimp [t]; omega]; linarith)
  have hDiv : S.g ∣ t * S.U_p.eval s := by
    have hM : (List.range S.g).all (fun r =>
        let t' := 1 * r + (S.h + 1); let s' := (t' * t') % S.g
        Nat.beq ((t' * evalLMod S.U_p.pos s' S.g) % S.g) ((t' * evalLMod S.U_p.neg s' S.g) % S.g)) = true := by simpa [one_mul] using hModB
    have := dvd_t_poly_of_check hg hM (x := x) (by simpa [t, s, one_mul, Nat.add_assoc] using hUge); simpa [t, s, one_mul, Nat.add_assoc] using this
  exact ⟨hId, mpos (by omega) (Nat.sub_pos_of_lt hEp), hRt, hDiv, mul_t_hi hEhi, mul_t_lo hUlo⟩
private theorem OSS.rTl {S : OSS} (hc : S.cert = true) {A B m n : Nat}
    (hB : 1 <= B) (hBA : B < A) (ht0 : S.t0 <= n + S.h + 1)
    (hCA : S.C_A * A <= n + S.h + 1) :
    B ^ S.d * pI m (2 * S.h + 1) ≠ A ^ S.d * pI n (2 * S.h + 1) := by
  obtain ⟨hd, hh, hD, huDen, hdeg, hCore, hTrapB⟩ := oddS_core S hc
  exact runge_tail_from_bounds (by omega) (by omega) huDen (pp hD)
    hB hBA ht0 (by simpa [pow_one] using hCA) hdeg (fun x hx => by omega) (fun _ => rfl) hCore hTrapB
private def OSS.bandCheck (S : OSS) (P : BPm) : Bool :=
  let t_lo := P.N_lo + S.h + 1
  P.certArith && Nat.beq P.k (2 * S.h + 1) && Nat.beq P.d S.d && Nat.beq P.g S.g &&
  Nat.beq P.D S.D && Nat.beq P.cE0 S.cE0 && Nat.beq P.a_t 1 &&
  Nat.beq P.b_t (S.h + 1) && Nat.beq P.degUt (2 * S.degU + 1) &&
  Nat.beq P.degEt (2 * S.degE + 1) && Nat.ble S.t0 t_lo &&
  bandPolyCheck (oddRoots S.h) S.U_p S.E_p S.h S.degU S.degE S.D P (t_lo ^ 2)
private theorem OSS.runge_band {S : OSS} (hc : S.cert = true) (P : BPm)
    (hbc : S.bandCheck P = true)
    (hScan : P.scanOk = true) : BandFree P := by
  unfold OSS.bandCheck bandPolyCheck at hbc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hArith, hkE⟩, hdE⟩, hgE⟩, hDE⟩, hcE0E⟩, hatE⟩, hbtE⟩, hduE⟩, hdeE⟩,
    htlo⟩, ⟨⟨⟨hYloB, hUloB⟩, hUhiB⟩, hEloB⟩⟩
  obtain ⟨_, _, hD, _, _, hCore, _⟩ := oddS_core S hc
  obtain ⟨huDenP, heDenP⟩ := band_uDen_eDen hArith
  have htx : ∀ x, P.N_lo <= x -> S.t0 <= x + S.h + 1 := fun x hx => by omega
  have hsx : ∀ x, P.N_lo <= x -> (P.N_lo + S.h + 1) ^ 2 <= (x + S.h + 1) ^ 2 := fun x hx => pl (by omega) 2
  refine runge_band_elim P
    (Y := fun x => S.D ^ S.d * pI x (2 * S.h + 1))
    (U := fun x => (x + S.h + 1) * S.U_p.eval ((x + S.h + 1) ^ 2))
    (E := fun x => (x + S.h + 1) * S.E_p.eval ((x + S.h + 1) ^ 2))
    (scaleY := S.D ^ S.d) (fun _ => by rw [hkE]) (pp hD)
    hArith (fun x hx => by rw [hdE]; exact (hCore x (htx x hx)).1)
    (fun x hx => (hCore x (htx x hx)).2.2.1) (fun x hx => by rw [hgE]; exact (hCore x (htx x hx)).2.2.2.1)
    (fun x hx => by
      rw [hkE, hdE, hDE, hatE, hbtE, one_mul, ← Nat.add_assoc]
      have h2 := ml (S.D ^ S.d * (x + S.h + 1)) (prodSub_lower_of_cert (oddRoots_le (t := x + S.h + 1) (by omega)) hYloB (hsx x hx))
      have hpe : S.D ^ S.d * pI x (2 * S.h + 1) = S.D ^ S.d * (x + S.h + 1) * pSV (oddRoots S.h) ((x + S.h + 1) ^ 2) := by rw [prodInterval_odd_eq, mul_assoc]
      have hp : (x + S.h + 1) ^ (2 * S.h + 1) = (x + S.h + 1) * ((x + S.h + 1) ^ 2) ^ S.h := by rw [← pow_mul, pow_succ']
      rw [hpe, hp]; linarith)
    (fun x hx => by
      rw [hkE, hdE, hDE, hatE, hbtE, one_mul, ← Nat.add_assoc]
      have hpe : S.D ^ S.d * pI x (2 * S.h + 1) = S.D ^ S.d * ((x + S.h + 1) * pSV (oddRoots S.h) ((x + S.h + 1) ^ 2)) := by rw [prodInterval_odd_eq]
      have hle := prodSubVal_le_pow (oddRoots S.h) ((x + S.h + 1) ^ 2); rw [show (oddRoots S.h).length = S.h by simp [oddRoots]] at hle
      have hp : (x + S.h + 1) ^ (2 * S.h + 1) = (x + S.h + 1) * ((x + S.h + 1) ^ 2) ^ S.h := by rw [← pow_mul, pow_succ']
      rw [hpe, hp]; exact ml _ (ml _ hle))
    (fun x hx => by rw [hatE, hbtE, hduE, one_mul, ← Nat.add_assoc]; exact mul_t_lo (npoly_lower_of_cert huDenP hUloB (hsx x hx)).2)
    (fun x hx => by rw [hDE, hatE, hbtE, hduE, one_mul, ← Nat.add_assoc]; exact mul_t_hi (npoly_upper_of_cert hUhiB (hsx x hx)))
    (fun x hx => by rw [hatE, hbtE, hdeE, one_mul, ← Nat.add_assoc]; exact mul_t_lo (npoly_lower_of_cert heDenP hEloB (hsx x hx)).2)
    (fun x hx => by rw [hcE0E, hatE, hbtE, hdeE, one_mul, ← Nat.add_assoc]; exact (hCore x (htx x hx)).2.2.2.2.1)
    hScan
private lemma OSS.close (S : OSS) (hc : S.cert = true) (A B N0 Ntail : Nat) (bs : List BPm)
    (ha : (Nat.ble 1 B && Nat.ble (B + 1) A && Nat.ble S.t0 (Ntail + S.h + 1) &&
      Nat.ble (S.C_A * A) (Ntail + S.h + 1)) = true)
    (h0 : checkRange (2 * S.h + 1) (A ^ S.d) (B ^ S.d) N0 = true)
    (hb : checkBands S.bandCheck (2 * S.h + 1) A B S.d N0 bs Ntail = true) : NRS (2 * S.h + 1) A B S.d := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ha; rcases ha with ⟨⟨⟨hB, hBA⟩, ht⟩, hCA⟩
  exact close_with_bands (S.runge_band hc) N0 Ntail bs h0 hb fun _ n hn =>
    S.rTl hc hB (by omega) (by omega) (le_trans hCA (by omega))
private theorem runge_d2_k6 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A)
    (ht0 : 30 <= 2 * n + 7) (hCA : 32 * A <= 2 * n + 7) :
    B ^ 2 * pI m 6 ≠ A ^ 2 * pI n 6 := by
  set U := fun x => (2 * x + 7) * (2 * (2 * x + 7) ^ 2 - 35)
  set E := fun x => 189 * (2 * x + 7) ^ 2 + 900
  have hId : ∀ x, 256 * pI x 6 + E x = (U x) ^ 2 := fun x => by
    have h := prodInterval_even_eq x 3
    simp only [eRt, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, pSV, List.foldr_cons, List.foldr_nil, mul_one] at h
    rw [show 2 * 3 = 6 by decide, show 2 ^ 6 = 64 by decide, show 2 * x + 6 + 1 = 2 * x + 7 by omega, show (2 * 0 + 1) ^ 2 = 1 by decide, show (2 + 1) ^ 2 = 9 by decide, show (2 * 2 + 1) ^ 2 = 25 by decide] at h
    set s := (2 * x + 7) ^ 2; have hs : 49 <= s := pl (by omega : 7 <= 2 * x + 7) 2
    set a := s - 25; have h1 : s = a + 25 := by omega
    have hY : 256 * pI x 6 = 4 * ((a + 24) * ((a + 16) * a)) := by
      rw [show s - 1 = a + 24 by omega, show s - 9 = a + 16 by omega] at h; linarith
    dsimp [U, E]; rw [hY, show 2 * s - 35 = 2 * a + 15 by omega]
    calc 4 * ((a + 24) * ((a + 16) * a)) + (189 * s + 900) = (a + 25) * (2 * a + 15) ^ 2 := by rw [h1]; ring
      _ = ((2 * x + 7) * (2 * a + 15)) ^ 2 := by rw [← h1]; dsimp [s]; ring
  have hDiv : ∀ x, 3 ∣ U x := fun x => by
    have hUge : evalL ([35] : List Nat) ((2 * x + 7) ^ 2) <= evalL ([0, 2] : List Nat) ((2 * x + 7) ^ 2) := by
      have : 49 <= (2 * x + 7) ^ 2 := pl (by omega : 7 <= 2 * x + 7) 2
      simp only [evalL_cons, evalL_nil]; omega
    have hM : (List.range 3).all (fun r => let t := 2 * r + 7; let s := (t * t) % 3
        Nat.beq ((t * evalLMod [0, 2] s 3) % 3) ((t * evalLMod [35] s 3) % 3)) = true := by decide
    simpa [U, NPoly.eval, evalL_cons, evalL_nil, mul_comm] using dvd_t_poly_of_check (U_p := ⟨[0, 2], [35]⟩) (by decide : 1 <= 3) hM (x := x) hUge
  have hRatio : ∀ x, (256 * pI x 6) * E (x + 1) < (256 * pI (x + 1) 6) * E x := fun x => by
    set t := 2 * x + 7; have hsucc := congrArg (2 * ·) (pIsc x 6)
    have hps : (2 * x + 2) * pI (x + 1) 6 = (t + 7) * pI x 6 := by dsimp [t]; linarith
    have hlt : (2 * x + 2) * E (x + 1) < (t + 7) * E x := by
      dsimp [E]; change (2 * x + 2) * (189 * (2 * (x + 1) + 7) ^ 2 + 900) < (t + 7) * (189 * t ^ 2 + 900)
      rw [show 2 * (x + 1) + 7 = t + 2 by dsimp [t]; omega]
      have : (t + 7) * (189 * t ^ 2 + 900) = (2 * x + 2) * (189 * (t + 2) ^ 2 + 900) + (1512 * t ^ 2 + 3024 * t + 14580) := by
        rw [show t = (2 * x + 2) + 5 by omega]; ring
      omega
    refine Nat.lt_of_mul_lt_mul_left (a := 2 * x + 2) ?_
    calc (2 * x + 2) * (256 * pI x 6 * E (x + 1)) = 256 * pI x 6 * ((2 * x + 2) * E (x + 1)) := by ring
      _ < 256 * pI x 6 * ((t + 7) * E x) := mlt hlt (mpos (by decide) (pIps x 6))
      _ = 256 * ((t + 7) * pI x 6) * E x := by ring
      _ = 256 * ((2 * x + 2) * pI (x + 1) 6) * E x := by rw [← hps]
      _ = (2 * x + 2) * (256 * pI (x + 1) 6 * E x) := by ring
  exact runge_tail_from_bounds (d := 2) (g := 3) (D := 2) (cE0 := 190) (uNum := 1) (uDen := 2) (degUt := 3) (degEt := 2) (gap := 1) (t0 := 30) (C_A := 32)
    (Y := fun x => 256 * pI x 6) (U := U) (E := E) (t_fn := fun x => 2 * x + 7) (scaleY := 256)
    (by decide) (by decide) (by decide) (by decide) hB hBA ht0 (by simpa [pow_one] using hCA) (by decide) (fun x hx => by omega) (fun _ => rfl)
    (fun x htx => by
      have ht2 : 900 <= (2 * x + 7) ^ 2 := pl htx 2
      refine ⟨hId x, by dsimp [E]; omega, hRatio x, hDiv x, by dsimp [E]; omega, ?_⟩
      dsimp [U]; calc 1 * 2 * (2 * x + 7) ^ 3 = 2 * ((2 * x + 7) * (2 * x + 7) ^ 2) := by ring
        _ <= 2 * ((2 * x + 7) * (2 * (2 * x + 7) ^ 2 - 35)) := ml 2 (ml _ (by omega)))
    (by decide)

private def s2_8 : ESS := ⟨4,2,1,6,1,2,1,⟨[105,0,1],[0,42]⟩,⟨[0,4096],[]⟩,⟨[1,0,1],[0,5]⟩,4096,0,99,100,65,33⟩
private theorem runge_d2_k8 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 65 <= 2 * n + 9) (hCA : 33 * A <= (2 * n + 9) ^ 2) :
    B ^ 2 * pI m 8 ≠ A ^ 2 * pI n 8 := s2_8.rTl (by decide) hB hBA ht0 hCA
private def s2_10 : EOHS := ⟨5,2,8,5,2,2,⟨[7887,0,8],[0,660]⟩,⟨[57153600,0,649000],[0,5457375]⟩,649000,5457375,99,100,91,8205⟩
private theorem s2_10_cert : s2_10.cert = true := by decide
private theorem runge_d2_k10 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 91 <= 2 * n + 11) (hCA : 8205 * A <= 2 * n + 11) :
    B ^ 2 * pI m 10 ≠ A ^ 2 * pI n 10 := s2_10.rTl s2_10_cert hB hBA ht0 hCA
private def s2_12 : ESS := ⟨6,2,1,5,9,3,2,⟨[0,4147,0,1],[24453,0,143]⟩,⟨[489893184,0,2223936],[0,73996416]⟩,⟨[0,966,0,16],[639,0,280]⟩,2223936,73996417,99,100,120,3905⟩
private theorem runge_d2_k12 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 120 <= 2 * n + 13) (hCA : 3905 * A <= (2 * n + 13) ^ 2) :
    B ^ 2 * pI m 12 ≠ A ^ 2 * pI n 12 := s2_12.rTl (by decide) hB hBA ht0 hCA
private def s2_14 : EOHS := ⟨7,2,16,7,3,3,⟨[0,202566,0,16],[2656355,0,3640]⟩,⟨[4674935865600,1455430979401,0,1318847348],[0,0,92807039780]⟩,1318847348,92807039780,99,100,151,5954627⟩
private theorem s2_14_cert : s2_14.cert = true := by decide
private theorem runge_d2_k14 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 151 <= 2 * n + 15) (hCA : 5954627 * A <= 2 * n + 15) :
    B ^ 2 * pI m 14 ≠ A ^ 2 * pI n 14 := s2_14.rTl s2_14_cert hB hBA ht0 hCA
private def s2_16 : ESS := ⟨8,2,1,12,4,4,3,⟨[0,0,31926,0,1],[2167279,862580,0,340]⟩,⟨[588267913216,8679734640640,0,2139095040],[0,0,280506662912]⟩,⟨[0,0,483,0,1],[732,1562,0,42]⟩,2139095040,280506662913,99,100,185,66022⟩
private theorem s2_16_cert : s2_16.cert = true := by decide
private theorem runge_d2_k16 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 185 <= 2 * n + 17) (hCA : 66022 * A <= (2 * n + 17) ^ 2) :
    B ^ 2 * pI m 16 ≠ A ^ 2 * pI n 16 := s2_16.rTl s2_16_cert hB hBA ht0 hCA
private def s2_18 : EOHS := ⟨9,2,128,81,4,4,⟨[3788405307,0,9038832,0,128],[0,439659848,0,62016]⟩,⟨[19455213098280960000,0,945705074655002832,0,78397083729792],[0,9110023357135451751,0,16673477276146464]⟩,78397083729792,16673477276146464,99,100,220,3823692302⟩
private theorem runge_d2_k18 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 220 <= 2 * n + 19) (hCA : 3823692302 * A <= 2 * n + 19) :
    B ^ 2 * pI m 18 ≠ A ^ 2 * pI n 18 := s2_18.rTl (by decide) hB hBA ht0 hCA
private def s2_20 : ESS := ⟨10,2,1,7,25,5,4,⟨[0,260432221,0,141778,0,1],[5636490125,0,11228810,0,665]⟩,⟨[31341350767572160000,0,98738651827200000,0,3229057600000],[0,2417704523968000000,0,1050408889600000]⟩,⟨[0,14899830,0,556512,0,256],[42087075,0,5403728,0,21120]⟩,3229057600000,1050408889600001,99,100,258,510274460⟩
private theorem s2_20_cert : s2_20.cert = true := by decide
private theorem runge_d2_k20 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 258 <= 2 * n + 21) (hCA : 510274460 * A <= (2 * n + 21) ^ 2) :
    B ^ 2 * pI m 20 ≠ A ^ 2 * pI n 20 := s2_20.rTl s2_20_cert hB hBA ht0 hCA
private def s2_22 : EOHS := ⟨11,2,256,33,5,5,⟨[0,352497378310,0,67609696,0,256],[6055670906453,0,8111362160,0,226688]⟩,⟨[12389157521837708451840000,21668018076062298043697209,0,31355359404386247301764,0,463278576995462272],[0,0,1470309582711394865435644,0,216425162804858318080]⟩,463278576995462272,216425162804858318080,99,100,298,27731051040439⟩
private theorem runge_d2_k22 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 298 <= 2 * n + 23) (hCA : 27731051040439 * A <= 2 * n + 23) :
    B ^ 2 * pI m 22 ≠ A ^ 2 * pI n 22 := s2_22.rTl (by decide) hB hBA ht0 hCA
private def s2_24 : ESS := ⟨12,2,1,17,81,6,5,⟨[0,0,5653201855,0,463335,0,1],[6540540635655,147023085150,0,79816900,0,1150]⟩,⟨[42678667773313061643878400,2044513741960343715840000,0,967347850298838220800,0,7057203580108800],[0,0,75155627950280722612224,0,4570482388374650880]⟩,⟨[0,0,2644785,0,14300,0,2],[50979537,8297991,0,304590,0,286]⟩,7057203580108800,4570482388374650881,99,100,339,336136535⟩
private theorem runge_d2_k24 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 339 <= 2 * n + 25) (hCA : 336136535 * A <= (2 * n + 25) ^ 2) :
    B ^ 2 * pI m 24 ≠ A ^ 2 * pI n 24 := s2_24.rTl (by decide) hB hBA ht0 hCA
private def s2_26 : EOHS := ⟨13,2,1024,13,6,6,⟨[0,0,20028771074520,0,792455040,0,1024],[4009810177363845,859585724981100,0,188124705600,0,1497600]⟩,⟨[65538643290521477710233600000000,0,21976983433881472068255902355000,0,4087252484066546468787380800,0,15964983062123304268800],[0,63516744296835254702411020575975,0,484777365548314371999490893024,0,13821296668035751044146880]⟩,15964983062123304268800,13821296668035751044146880,99,100,382,606461408991417568⟩
private theorem runge_d2_k26 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 382 <= 2 * n + 27) (hCA : 606461408991417568 * A <= 2 * n + 27) :
    B ^ 2 * pI m 26 ≠ A ^ 2 * pI n 26 := s2_26.rTl (by decide) hB hBA ht0 hCA
private def s2_28 : ESS := ⟨14,2,1,10,49,7,6,⟨[0,68922176202951,0,59494839075,0,1240533,0,1],[15390097202483829,0,3998126300553,0,392855199,0,1827]⟩,⟨[236809527564209472536296346735616,0,117251030005615363837162982400,0,9532983871938306010033152,0,21098759979340624896],[0,2066038537427621024959391275008,0,1628940093510881216919490560,0,23842979238602673723392]⟩,⟨[0,477365960078,0,28967893552,0,39346944,0,2048],[14965931688827,0,238874158536,0,1546719616,0,465920]⟩,21098759979340624896,23842979238602673723393,99,100,427,212637037198631⟩
private theorem runge_d2_k28 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 427 <= 2 * n + 29) (hCA : 212637037198631 * A <= (2 * n + 29) ^ 2) :
    B ^ 2 * pI m 28 ≠ A ^ 2 * pI n 28 := s2_28.rTl (by decide) hB hBA ht0 hCA
private def s3_6 : ESS := ⟨3,3,3,3,1,1,1,⟨[0,3],[35]⟩,⟨[0,4032],[36800]⟩,⟨[0,3],[4]⟩,4032,36801,99,100,35,20⟩
private theorem runge_d3_k6 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 35 <= 2 * n + 7) (hCA : 20 * A <= (2 * n + 7) ^ 2) :
    B ^ 3 * pI m 6 ≠ A ^ 3 * pI n 6 := s3_6.rTl (by decide) hB hBA ht0 hCA
private def s3_9 : OSS := ⟨4,3,1,3,1,2,⟨[0,1],[10]⟩,⟨[0,0,27],[576,180]⟩,27,181,99,100,32,4⟩
private theorem s3_9_cert : s3_9.cert = true := by decide
private theorem runge_d3_k9 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 32 <= n + 5) (hCA : 4 * A <= n + 5) :
    B ^ 3 * pI m 9 ≠ A ^ 3 * pI n 9 := s3_9.rTl s3_9_cert hB hBA ht0 hCA
private def s3_12 : ESS := ⟨6,3,9,6,2,2,3,⟨[4433,0,9],[0,858]⟩,⟨[8342208512,43324489728,0,63258624],[0,0,5693276160]⟩,⟨[56,0,9],[0,105]⟩,63258624,5693276161,99,100,98,2081⟩
private theorem runge_d3_k12 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 98 <= 2 * n + 13) (hCA : 2081 * A <= (2 * n + 13) ^ 2) :
    B ^ 3 * pI m 12 ≠ A ^ 3 * pI n 12 := s3_12.rTl (by decide) hB hBA ht0 hCA
private def s3_15 : OSS := ⟨7,3,9,5,2,4,⟨[2786,0,9],[0,420]⟩,⟨[18517766400,0,1367742600,0,2416500],[0,6370741000,0,120700125]⟩,2416500,120700125,99,100,69,2035⟩
private theorem s3_15_cert : s3_15.cert = true := by decide
private theorem runge_d3_k15 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 69 <= n + 8) (hCA : 2035 * A <= n + 8) :
    B ^ 3 * pI m 15 ≠ A ^ 3 * pI n 15 := s3_15.rTl s3_15_cert hB hBA ht0 hCA
private def s3_18 : ESS := ⟨9,3,1,9,3,3,5,⟨[0,20995,0,1],[303297,0,323]⟩,⟨[0,4361922424074240,0,4875160117248,0,107163648],[26712557055848448,0,229165531914240,0,41686659072]⟩,⟨[0,318,0,1],[552,0,40]⟩,107163648,41686659073,99,100,180,23788⟩
private theorem s3_18_cert : s3_18.cert = true := by decide
private theorem runge_d3_k18 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 180 <= 2 * n + 19) (hCA : 23788 * A <= (2 * n + 19) ^ 2) :
    B ^ 3 * pI m 18 ≠ A ^ 3 * pI n 18 := s3_18.rTl s3_18_cert hB hBA ht0 hCA
private def s3_21 : OSS := ⟨10,3,81,14,3,6,⟨[0,325017,0,81],[2449535,0,10395]⟩,⟨[0,0,1232663508803909259,0,4748664931035102,0,510614227431],[6998115764183040000,3852299111354453375,0,116426502704295630,0,84516477361155]⟩,510614227431,84516477361155,99,100,114,1895354⟩
private theorem s3_21_cert : s3_21.cert = true := by decide
private theorem runge_d3_k21 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 114 <= n + 11) (hCA : 1895354 * A <= n + 11) :
    B ^ 3 * pI m 21 ≠ A ^ 3 * pI n 21 := s3_21.rTl s3_21_cert hB hBA ht0 hCA
private def s3_24 : ESS := ⟨12,3,243,12,8,4,7,⟨[0,0,39352770,0,243],[20816889565,2407734300,0,186300]⟩,⟨[0,0,0,20385289656838787385891225600,0,1351979343935495051673600,0,3362013809580441600],[10455799683123293822390370304000,1389704286493177975614210048000,638340787279769018235321581568,0,241970630920566734176911360,0,3526277432014987591680]⟩,⟨[0,0,606177,0,243],[5660512,4549974,0,23166]⟩,3362013809580441600,3526277432014987591681,99,100,277,592423753⟩
private theorem runge_d3_k24 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 277 <= 2 * n + 25) (hCA : 592423753 * A <= (2 * n + 25) ^ 2) :
    B ^ 3 * pI m 24 ≠ A ^ 3 * pI n 24 := s3_24.rTl (by decide) hB hBA ht0 hCA
private def s3_27 : OSS := ⟨13,3,1,81,4,8,⟨[2772315,0,22386,0,1],[0,613990,0,273]⟩,⟨[38775788043632640000,0,12705414524358907806,0,83687022822403845,0,29531771414145,0,508090401],[0,39605379119381836125,0,1590869006754419574,0,2178627935141385,0,197742114594]⟩,508090401,197742114594,99,100,165,2138708⟩
private theorem s3_27_cert : s3_27.cert = true := by decide
private theorem runge_d3_k27 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 165 <= n + 14) (hCA : 2138708 * A <= n + 14) :
    B ^ 3 * pI m 27 ≠ A ^ 3 * pI n 27 := s3_27.rTl s3_27_cert hB hBA ht0 hCA
private def s4_8 : ESS := ⟨4,4,1,2,1,1,2,⟨[0,1],[21]⟩,⟨[183456,0,672],[0,24128]⟩,⟨[0,2],[5]⟩,672,24129,99,100,46,1386⟩
private theorem runge_d4_k8 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 46 <= 2 * n + 9) (hCA : 1386 * A <= (2 * n + 9) ^ 2) :
    B ^ 4 * pI m 8 ≠ A ^ 4 * pI n 8 := s4_8.rTl (by decide) hB hBA ht0 hCA
private def s4_12 : EOHS := ⟨6,4,2,3,1,4,⟨[0,2],[143]⟩,⟨[0,2061068256,66685905,0,30888],[1728896400,0,0,3634488]⟩,30888,3634488,99,100,85,7959⟩
private theorem runge_d4_k12 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 85 <= 2 * n + 13) (hCA : 7959 * A <= 2 * n + 13) :
    B ^ 4 * pI m 12 ≠ A ^ 4 * pI n 12 := s4_12.rTl (by decide) hB hBA ht0 hCA
private def s4_16 : ESS := ⟨8,4,1,6,1,2,5,⟨[1513,0,1],[0,170]⟩,⟨[1131464359936,2585642967040,0,21339422720,0,696320],[0,0,475369865216,0,227835904]⟩,⟨[21,0,1],[0,21]⟩,696320,227835905,99,100,131,1435269⟩
private theorem runge_d4_k16 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 131 <= 2 * n + 17) (hCA : 1435269 * A <= (2 * n + 17) ^ 2) :
    B ^ 4 * pI m 16 ≠ A ^ 4 * pI n 16 := s4_16.rTl (by decide) hB hBA ht0 hCA
private def s5_10 : ESS := ⟨5,5,1,3,1,1,3,⟨[0,1],[33]⟩,⟨[0,4872384,0,2112],[38242368,0,186560]⟩,⟨[0,1],[4]⟩,2112,186561,99,100,58,7036⟩
private theorem runge_d5_k10 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 58 <= 2 * n + 11) (hCA : 7036 * A <= (2 * n + 11) ^ 2) :
    B ^ 5 * pI m 10 ≠ A ^ 5 * pI n 10 := s5_10.rTl (by decide) hB hBA ht0 hCA
private def s5_15 : OSS := ⟨7,5,1,3,1,5,⟨[0,1],[28]⟩,⟨[25401600,0,0,597807,0,378],[0,38402064,1918728,0,27900]⟩,378,27900,99,100,53,1260⟩
private theorem runge_d5_k15 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 53 <= n + 8) (hCA : 1260 * A <= n + 8) :
    B ^ 5 * pI m 15 ≠ A ^ 5 * pI n 15 := s5_15.rTl (by decide) hB hBA ht0 hCA
private def s5_25 : OSS := ⟨12,5,1,30,2,9,⟨[2379,0,1],[0,130]⟩,⟨[0,359072203696128000,0,9271550722209750,0,26439842526500,0,8022205750,0,130000],[229442532802560000,0,80620805173033125,0,641200373831875,0,624819656875,0,51618125]⟩,130000,51618125,99,100,114,433065⟩
private theorem runge_d5_k25 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 114 <= n + 13) (hCA : 433065 * A <= n + 13) :
    B ^ 5 * pI m 25 ≠ A ^ 5 * pI n 25 := s5_25.rTl (by decide) hB hBA ht0 hCA
private def s7_14 : ESS := ⟨7,7,1,3,1,1,5,⟨[0,1],[65]⟩,⟨[0,506054144896,0,394098432,0,11648],[4883966422400,0,20524824320,0,3519360]⟩,⟨[0,1],[8]⟩,11648,3519361,99,100,81,113116⟩
private theorem runge_d7_k14 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 81 <= 2 * n + 15) (hCA : 113116 * A <= (2 * n + 15) ^ 2) :
    B ^ 7 * pI m 14 ≠ A ^ 7 * pI n 14 := s7_14.rTl (by decide) hB hBA ht0 hCA
private def s7_21 : OSS := ⟨10,7,1,6,1,8,⟨[0,1],[55]⟩,⟨[0,20407635072000,0,71284517865,41916611979,0,51391494,0,2079],[13168189440000,0,8689315795776,0,0,2307040470,0,529155]⟩,2079,529155,99,100,106,20190⟩
private theorem runge_d7_k21 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 106 <= n + 11) (hCA : 20190 * A <= n + 11) :
    B ^ 7 * pI m 21 ≠ A ^ 7 * pI n 21 := s7_21.rTl (by decide) hB hBA ht0 hCA
private def s7_28 : ESS := ⟨14,7,1,6,2,2,11,⟨[13833,0,1],[0,522]⟩,⟨[51355937497743219529785802752,29797862787289761147644903424,0,560054646183385369138397184,0,333771553197864482701312,0,17960770660683939840,0,100242310791168,0,37060608],[0,0,7615003661007284285100195840,0,18808393417136306480480256,0,3283605788831172919296,0,56189927487700992,0,94949277696]⟩,⟨[208,0,1],[0,65]⟩,37060608,94949277697,99,100,307,359901210⟩
private theorem runge_d7_k28 {A B m n : Nat} (hB : 1 <= B) (hBA : B < A) (ht0 : 307 <= 2 * n + 29) (hCA : 359901210 * A <= (2 * n + 29) ^ 2) :
    B ^ 7 * pI m 28 ≠ A ^ 7 * pI n 28 := s7_28.rTl (by decide) hB hBA ht0 hCA
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k9_d3_2_1 : NRS 9 2 1 3 :=
  s3_9.close s3_9_cert 2 1 27 27 [] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k18_d3_2_1 : NRS 18 2 1 3 :=
  s3_18.close s3_18_cert 2 1 100 100 [] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k16_d2_3_1 : NRS 16 3 1 2 :=
  s2_16.close s2_16_cert 3 1 215 215 [] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k15_d3_2_1 : NRS 15 2 1 3 :=
  let f := s3_15.mkBand 2 1
  s3_15.close s3_15_cert 2 1 120 4062 [f 120 600 991482832 8974375613 2409138142801187 11480435 11493536 431727798 438851971 2225 2274 3 17,f 600 4062 999621332 8998863853 2416173496945645 11486693 11487274 435117405 435433179 2245 2248 1 3] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k10_d2_2_1 : NRS 10 2 1 2 :=
  let f := s2_10.mkBand 2 1
  s2_10.close s2_10_cert 2 1 150 8200 [f 150 900 998295000 7993177092 648943582220117 11485023 11488944 434940381 435610375 9156 9176 5 29,f 900 8200 999949691 7999798764 648998336029932 11486925 11487042 435265291 435285258 9162 9164 1 5] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k10_d2_3_1 : NRS 10 3 1 2 :=
  let f := s2_10.mkBand 3 1
  s2_10.close s2_10_cert 3 1 150 12302 [f 150 1000 998295000 7993177092 648943582220117 12455183 12459436 267374624 267786563 17818 17846 8 57,f 1000 12302 999959200 7999836800 648998650544613 12457258 12457361 267575548 267585511 17825 17826 1 8] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k10_d2_3_2 : NRS 10 3 2 2 :=
  let f := s2_10.mkBand 3 2
  s2_10.close s2_10_cert 3 2 150 12302 [f 150 1000 998295000 7993177092 648943582220117 10842867 10846569 614265677 615211961 9363 9396 4 30,f 1000 12302 999959200 7999836800 648998650544613 10844673 10844762 614727191 614749928 9376 9377 1 4] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k10_d2_6_1 : NRS 10 6 1 2 :=
  let f := s2_10.mkBand 6 1
  s2_10.close s2_10_cert 6 1 200 24610 [f 200 1500 999023519 7996093124 648967694741004 14308292 14311089 116419856 116522515 43001 43030 14 104,f 1500 24610 999981800 7999927201 648999398048107 14309664 14309717 116470205 116472148 43005 43007 1 14] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k20_d2_2_1 : NRS 20 2 1 2 :=
  let f := s2_20.mkBand 2 1
  s2_20.close s2_20_cert 2 1 700 15963 [f 700 1600 999341514 999670703 3228537424354151458207 10717381 10718088 435090300 435460256 569574278 570227137 54 282,f 1600 4500 999871812 999935903 3228956355135380087329 10717665 10717804 435239013 435311471 569798316 569925830 7 54,f 4500 15963 999983656 999991828 3229044692310157754661 10717725 10717744 435270414 435280068 569845593 569862271 1 7] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k20_d2_3_1 : NRS 20 3 1 2 :=
  let f := s2_20.mkBand 3 1
  s2_20.close s2_20_cert 3 1 700 19553 [f 700 1600 999341514 999670703 3228537424354151458207 11160864 11161600 267466905 267694282 1108254570 1109142531 106 549,f 1600 4500 999871812 999935903 3228956355135380087329 11161160 11161304 267558372 267602771 1108536884 1108709912 13 106,f 4500 19553 999983656 999991828 3229044692310157754661 11161222 11161241 267577582 267583367 1108596581 1108618830 1 13] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k20_d2_3_2 : NRS 20 3 2 2 :=
  let f := s2_20.mkBand 3 2
  s2_20.close s2_20_cert 3 2 700 19553 [f 700 1600 999341514 999670703 3228537424354151458207 10413454 10414141 614477433 614999945 582650196 583727177 56 289,f 1600 4500 999871812 999935903 3228956355135380087329 10413730 10413865 614687486 614789790 583043885 583254402 7 56,f 4500 19553 999983656 999991828 3229044692310157754661 10413788 10413806 614731692 614745108 583127467 583154872 1 7] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k20_d2_6_1 : NRS 20 6 1 2 :=
  let f := s2_20.mkBand 6 1
  s2_20.close s2_20_cert 6 1 900 27656 [f 900 2200 999598985 999799472 3228740843025718008876 11962072 11962552 116441071 116501312 2674301530 2675282728 136 806,f 2200 6000 999931954 999965976 3229003857821133740037 11962271 11962353 116466055 116476320 2674595035 2674761633 18 136,f 6000 27656 999990796 999995398 3229050330962460118119 11962306 11962318 116470457 116471917 2674646858 2674669610 1 18] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k14_d2_2_1 : NRS 14 2 1 2 :=
  let f := s2_14.mkBand 2 1
  s2_14.close s2_14_cert 2 1 2500 5954620 [f 2500 9000 999981908 15999855270 1318843657894567126 11040880 11040910 452856839 452866758 6442707 6442901 357 1284,f 9000 40000 999998598 15999988784 1318847062035339393 11040894 11040897 452861454 452862389 6442775 6442793 80 357,f 40000 250000 999999928 15999999431 1318847333504336453 11040895 11040896 452861793 452862050 6442780 6442784 12 80,f 250000 5954620 999999998 15999999985 1318847347628794113 11040895 11040896 452861798 452862045 6442780 6442784 1 12] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k14_d2_3_1 : NRS 14 3 1 2 :=
  let f := s2_14.mkBand 3 1
  s2_14.close s2_14_cert 3 1 3000 8931933 [f 3000 10000 999987424 15999899392 1318844782869474892 11699297 11699319 284914953 284919277 12630542 12630723 631 2099,f 10000 45000 999998864 15999990913 1318847116330044879 11699307 11699310 284916918 284917457 12630596 12630616 140 631,f 45000 300000 999999943 15999999550 1318847336546159055 11699308 11699309 284917112 284917264 12630602 12630606 21 140,f 300000 8931933 999999998 15999999989 1318847347742215556 11699308 11699309 284917114 284917261 12630602 12630605 1 21] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k14_d2_3_2 : NRS 14 3 2 2 :=
  let f := s2_14.mkBand 3 2
  s2_14.close s2_14_cert 3 2 2500 8931933 [f 2500 9000 999981908 15999855270 1318843657894567126 10596326 10596354 629141209 629154706 6550271 6550588 363 1306,f 9000 40000 999998598 15999988784 1318847062035339393 10596339 10596342 629147464 629148807 6550392 6550423 81 363,f 40000 250000 999999928 15999999431 1318847333504336453 10596340 10596341 629147950 629148321 6550402 6550410 13 81,f 250000 8931933 999999998 15999999985 1318847347628794113 10596340 10596341 629147957 629148314 6550403 6550410 1 13] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k14_d2_6_1 : NRS 14 6 1 2 :=
  let f := s2_14.mkBand 6 1
  s2_14.close s2_14_cert 6 1 4000 17863874 [f 4000 15000 999992917 15999943337 1318845903313012618 12917076 12917090 129027508 129028631 30768134 30768317 1025 3838,f 15000 70000 999999494 15999995959 1318847244984110349 12917082 12917084 129027999 129028140 30768183 30768199 219 1025,f 70000 400000 999999976 15999999814 1318847343265961444 12917083 12917084 129028069 129028131 30768185 30768189 38 219,f 400000 17863874 999999999 15999999994 1318847347854994438 12917083 12917084 129028069 129028130 30768185 30768189 1 38] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k21_d3_2_1 : NRS 21 2 1 3 :=
  let f := s3_21.mkBand 2 1
  s3_21.close s3_21_cert 2 1 3000 3790697 [f 3000 10000 999957534 80998853427 510604905257428608250 11040872 11040918 452841227 452882292 2027572 2027820 202 673,f 10000 45000 999996158 80999896278 510613384122998218443 11040893 11040898 452859944 452864107 2027673 2027698 45 202,f 45000 250000 999999809 80999994869 510614185714866174251 11040895 11040896 452861722 452862330 2027683 2027687 8 45,f 250000 3790697 999999993 80999999833 510614226078855354783 11040895 11040896 452861758 452862294 2027683 2027686 1 8] (by decide) (by decide) (by decide)
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem runge_closed_k27_d3_2_1 : NRS 27 2 1 3 :=
  let f := s3_27.mkBand 2 1
  s3_27.close s3_27_cert 2 1 5000 4277402 [f 5000 15000 999967423 999989140 508082535471031410 10800584 10800611 462920433 462954441 2245789 2246016 149 447,f 15000 60000 999996366 999998788 508089523784971820 10800595 10800599 462934816 462939330 2245883 2245913 37 149,f 60000 300000 999999772 999999924 508090346097261379 10800597 10800598 462937022 462937852 2245893 2245898 7 37,f 300000 4277402 999999990 999999996 508090398803070448 10800597 10800598 462937070 462937804 2245894 2245898 1 7] (by decide) (by decide) (by decide)
private theorem nR3a : ∀ k p, p ∈ lRD3 k -> NRS k p.1 p.2 3 := by
  intro k p hp; rcases p with ⟨A, B⟩
  match k with
  | 9 => simp [lRD3] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k9_d3_2_1
  | 15 => simp [lRD3] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k15_d3_2_1
  | 18 => simp [lRD3] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k18_d3_2_1
  | 21 => simp [lRD3] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k21_d3_2_1
  | 27 => simp [lRD3] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k27_d3_2_1
  | 0|1|2|3|4|5|6|7|8|10|11|12|13|14|16|17|19|20|22|23|24|25|26|28|_ + 29 => simp [lRD3] at hp
private def cRK : List Nat := [5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,24,25,27]
private theorem nR2c : ∀ k ∈ cRK, ∀ p ∈ lRD2 k, NRS k p.1 p.2 2 := by
  intro k hk p hp; rcases p with ⟨A, B⟩
  match k with
  | 10 =>
    simp [lRD2] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact runge_closed_k10_d2_2_1
    · exact runge_closed_k10_d2_3_1
    · exact runge_closed_k10_d2_3_2
    · exact runge_closed_k10_d2_6_1
  | 14 =>
    simp [lRD2] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact runge_closed_k14_d2_2_1
    · exact runge_closed_k14_d2_3_1
    · exact runge_closed_k14_d2_3_2
    · exact runge_closed_k14_d2_6_1
  | 16 => simp [lRD2] at hp; rcases hp with ⟨rfl, rfl⟩; exact runge_closed_k16_d2_3_1
  | 20 =>
    simp [lRD2] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact runge_closed_k20_d2_2_1
    · exact runge_closed_k20_d2_3_1
    · exact runge_closed_k20_d2_3_2
    · exact runge_closed_k20_d2_6_1
  | 18|22|26|28 => simp [cRK] at hk
  | 0|1|2|3|4|5|6|7|8|9|11|12|13|15|17|19|21|23|24|25|27|_ + 29 => simp [lRD2] at hp
private theorem nRLc {m n k A B d : Nat}
    (hk : k ∈ cRK) (hsep : n + k <= m) (hd_ge : 2 <= d) (hdk : d ∣ k)
    (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d) :
    lI m k ≠ lI n k := fun heq => by
  obtain ⟨hk5, hk28⟩ := (by decide : ∀ x ∈ cRK, 5 <= x ∧ x <= 28) k hk
  obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  refine nLRp ?_ ha hb heq
  rcases rPRm hk5 hk28 hd_ge hdk hb1 hba hcop hdvd ha hb with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · exact nR2c k hk (A, B) hm m n hsep
  · exact nR3a k (A, B) hm m n hsep
private theorem nRL3 {m n k A B d : Nat}
    (hk5 : 5 <= k) (hk28 : k <= 28) (hsep : n + k <= m) (hd3 : 3 <= d) (hdk : d ∣ k)
    (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d) :
    lI m k ≠ lI n k := fun heq => by
  obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  refine nLRp ?_ ha hb heq
  rcases rPRm hk5 hk28 (by omega) hdk hb1 hba hcop hdvd ha hb with ⟨h2, _⟩ | ⟨rfl, hm⟩
  · omega
  · exact nR3a k (A, B) hm m n hsep
private def rSC : Bool :=
  ([18,22,26,28] : List Nat).all fun k => (lRD2 k).all fun p => checkRange k (p.1 ^ 2) (p.2 ^ 2) 128
set_option maxRecDepth 50000 in set_option maxHeartbeats 800000 in
private theorem rSCok : rSC = true := by decide
private theorem nRrs {k A B n m : Nat}
    (hk : k ∈ ([18,22,26,28] : List Nat)) (hp : (A, B) ∈ lRD2 k) (hn : n < 128) (hsep : n + k <= m) :
    B ^ 2 * pI m k ≠ A ^ 2 * pI n k := by
  have hall := rSCok; unfold rSC at hall; rw [List.all_eq_true] at hall
  have hk_h := hall k hk; rw [List.all_eq_true] at hk_h; exact no_pow_sol_lt_of_decide (hk_h (A, B) hp) n hn m hsep
private theorem nRLs {m n k A B d : Nat}
    (hk5 : 5 <= k) (hk28 : k <= 28) (hn : n < 128) (hsep : n + k <= m)
    (hd_ge : 2 <= d) (hdk : d ∣ k) (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d) :
    lI m k ≠ lI n k := fun heq => by
  by_cases hcl : k ∈ cRK
  · exact nRLc hcl hsep hd_ge hdk ha hb heq
  · have hrem : k ∈ ([18,22,26,28] : List Nat) :=
      (by decide : ∀ x ∈ List.range 29, 5 <= x -> x ∉ cRK -> x ∈ ([18,22,26,28] : List Nat)) k (List.mem_range.mpr (by omega)) hk5 hcl
    obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
    refine nLRp ?_ ha hb heq
    rcases rPRm hk5 hk28 hd_ge hdk hb1 hba hcop hdvd ha hb with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact nRrs hrem hm hn hsep
    · exact nR3a k (A, B) hm m n hsep
private def rTB : Nat -> Nat
  | 18 => 3823692293 | 22 => 83193153121306 | 26 => 9096921134871263507 | 28 => 39934655 | _ => 0
private theorem nR2t {k A B m n : Nat}
    (hk : k ∈ ([18,22,26,28] : List Nat)) (hp : (A, B) ∈ lRD2 k) (htail : rTB k <= n) :
    B ^ 2 * pI m k ≠ A ^ 2 * pI n k := by
  have hAB : ∀ x ∈ ([18,22,26,28] : List Nat), ∀ p ∈ lRD2 x,
      1 <= p.2 ∧ p.2 < p.1 ∧ (x = 18 -> p.1 <= 2) ∧ (x = 22 -> p.1 <= 6) ∧ (x = 26 -> p.1 <= 30) ∧ (x = 28 -> p.1 <= 30) := by decide
  obtain ⟨hB1, hBA, h18, h22, h26, h28⟩ := hAB k hk (A, B) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have hA := h18 rfl; simp only [rTB] at htail; have hmul : 3823692302 * A <= 3823692302 * 2 := ml _ hA
    exact runge_d2_k18 hB1 hBA (by omega) (by omega)
  · have hA := h22 rfl; simp only [rTB] at htail; have hmul : 27731051040439 * A <= 27731051040439 * 6 := ml _ hA
    exact runge_d2_k22 hB1 hBA (by omega) (by omega)
  · have hA := h26 rfl; simp only [rTB] at htail; have hmul : 606461408991417568 * A <= 606461408991417568 * 30 := ml _ hA
    exact runge_d2_k26 hB1 hBA (by omega) (by omega)
  · have hA := h28 rfl; simp only [rTB] at htail; have htn : 79869338 <= 2 * n + 29 := by omega
    have hmul : 212637037198631 * A <= 212637037198631 * 30 := ml _ hA
    exact runge_d2_k28 hB1 hBA (by omega) (le_trans hmul (le_trans (by decide : 212637037198631 * 30 <= 79869338 ^ 2) (pl htn 2)))
private theorem nRLt {m n k A B d : Nat}
    (hk5 : 5 <= k) (hk28 : k <= 28) (hsep : n + k <= m)
    (hd_ge : 2 <= d) (hdk : d ∣ k) (ha : redM m n k = A ^ d) (hb : redN m n k = B ^ d)
    (htail : rTB k <= n) :
    lI m k ≠ lI n k := fun heq => by
  by_cases hcl : k ∈ cRK
  · exact nRLc hcl hsep hd_ge hdk ha hb heq
  · have hrem : k ∈ ([18,22,26,28] : List Nat) :=
      (by decide : ∀ x ∈ List.range 29, 5 <= x -> x ∉ cRK -> x ∈ ([18,22,26,28] : List Nat)) k (List.mem_range.mpr (by omega)) hk5 hcl
    obtain ⟨hb1, hba, hcop, hdvd, _⟩ := rDRS (by omega) hsep heq
    refine nLRp ?_ ha hb heq
    rcases rPRm hk5 hk28 hd_ge hdk hb1 hba hcop hdvd ha hb with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact nR2t hrem hm htail
    · exact nR3a k (A, B) hm m n hsep
private lemma coprime_pow_eq_red {m n k A B d : Nat} (hk : 1 <= k) (hsep : n + k <= m)
    (hd : 2 <= d) (hcop : Nat.Coprime A B)
    (heqP : B ^ d * pI m k = A ^ d * pI n k) (heq : lI m k = lI n k) :
    redM m n k = A ^ d ∧ redN m n k = B ^ d := by
  have hpm : 0 < pI m k := pIps m k
  have hpn : 0 < pI n k := pIps n k
  have hBne : B ≠ 0 := by
    intro h0; subst h0
    have h0d : (0 : Nat) ^ d = 0 := zero_pow (by omega)
    rw [h0d, zero_mul] at heqP
    have hAd0 : A ^ d = 0 := by
      rcases Nat.mul_eq_zero.mp heqP.symm with h | h
      · exact h
      · omega
    have hA0 : A = 0 := eq_zero_of_pow_eq_zero hAd0
    subst hA0; simp at hcop
  have hAne : A ≠ 0 := by
    intro h0; subst h0
    have h0d : (0 : Nat) ^ d = 0 := zero_pow (by omega)
    rw [h0d, zero_mul] at heqP
    have hBd0 : B ^ d = 0 := by
      rcases Nat.mul_eq_zero.mp heqP with h | h
      · exact h
      · omega
    exact hBne (eq_zero_of_pow_eq_zero hBd0)
  have hAp : 0 < A ^ d := Nat.pow_pos (Nat.pos_of_ne_zero hAne)
  obtain ⟨_, _, hrcop, _, hrprod⟩ := rDRS hk hsep heq
  have hmul : B ^ d * redM m n k * pI m k = A ^ d * redN m n k * pI m k := by
    calc B ^ d * redM m n k * pI m k = redM m n k * (B ^ d * pI m k) := by ring
      _ = redM m n k * (A ^ d * pI n k) := by rw [heqP]
      _ = A ^ d * (redM m n k * pI n k) := by ring
      _ = A ^ d * (redN m n k * pI m k) := by rw [← hrprod]
      _ = A ^ d * redN m n k * pI m k := by ring
  have hcross : B ^ d * redM m n k = A ^ d * redN m n k :=
    Nat.eq_of_mul_eq_mul_right hpm hmul
  have hpowcop : Nat.Coprime (A ^ d) (B ^ d) := hcop.pow d d
  have h1 : A ^ d ∣ redM m n k :=
    hpowcop.dvd_of_dvd_mul_left ⟨redN m n k, hcross⟩
  have h2 : redM m n k ∣ A ^ d :=
    hrcop.dvd_of_dvd_mul_right ⟨B ^ d, hcross.symm.trans (Nat.mul_comm _ _)⟩
  have hM : redM m n k = A ^ d := Nat.dvd_antisymm h2 h1
  have hN : redN m n k = B ^ d := by
    rw [hM, Nat.mul_comm (B ^ d)] at hcross
    exact (Nat.eq_of_mul_eq_mul_left hAp hcross).symm
  exact ⟨hM, hN⟩

private theorem runge_master_leaf (m n k : Nat) (hk5 : 5 <= k) (hk28 : k <= 28) (hsep : n + k <= m)
    (h : ∃ A B d : Nat, 2 <= d ∧ d ∣ k ∧ Nat.Coprime A B ∧
      (3 <= d ∨ (k ≠ 18 ∧ k ≠ 22 ∧ k ≠ 26 ∧ k ≠ 28) ∨ n < 128 ∨ 9096921134871263507 <= n) ∧
      B ^ d * pI m k = A ^ d * pI n k) :
    lI m k ≠ lI n k := by
  intro heq
  rcases h with ⟨A, B, d, hd2, hdk, hcop, hcase, heqP⟩
  obtain ⟨ha, hb⟩ := coprime_pow_eq_red (by omega) hsep hd2 hcop heqP heq
  rcases hcase with hd3 | hnotrem | hnlo | hnhi
  · exact nRL3 hk5 hk28 hsep hd3 hdk ha hb heq
  · have hcl : k ∈ cRK :=
      (by decide : ∀ x ∈ List.range 29, 5 <= x -> x ≠ 18 -> x ≠ 22 -> x ≠ 26 -> x ≠ 28 -> x ∈ cRK)
        k (List.mem_range.mpr (by omega)) hk5 hnotrem.1 hnotrem.2.1 hnotrem.2.2.1 hnotrem.2.2.2
    exact nRLc hcl hsep hd2 hdk ha hb heq
  · exact nRLs hk5 hk28 hnlo hsep hd2 hdk ha hb heq
  · have htb : rTB k <= 9096921134871263507 :=
      (by decide : ∀ x ∈ List.range 29, rTB x <= 9096921134871263507) k (List.mem_range.mpr (by omega))
    exact nRLt hk5 hk28 hsep hd2 hdk ha hb (le_trans htb hnhi) heq

end OMA677Runge

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro m n k hk5 hk28 hsep hex
  exact OMA677Runge.runge_master_leaf m n k hk5 hk28 hsep hex
