import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677Runge1828

open Finset

private def lI (s k : Nat) : Nat := (Ioc s (s + k)).lcm id
private def pI (s k : Nat) : Nat := ∏ i ∈ Ioc s (s + k), i
private def L_nat (k : Nat) : Nat := (Icc 1 k).lcm id

private def prodC (s : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.mul (prodC s k) (Nat.add (Nat.add s k) 1)

private abbrev NoRungeSol (k A B d : Nat) : Prop :=
  ∀ m n, n + k <= m -> B ^ d * pI m k ≠ A ^ d * pI n k

private def liveRungeD2 : Nat -> List (Nat × Nat)
  | 10 | 14 | 20 | 22 => [(2,1),(3,1),(3,2),(6,1)]
  | 16 => [(3, 1)]
  | 18 => [(2, 1)]
  | 26 | 28 =>
    [(2,1),(3,1),(3,2),(5,1),(5,2),(5,3),(6,1),(6,5),(10,1),(10,3),(15,1),(15,2),(30,1)]
  | _ => []

private lemma nAdd (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nSub (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nMul (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma ml {n m : Nat} (k : Nat) (h : n <= m) : k * n <= k * m := Nat.mul_le_mul_left k h
private lemma mr {n m : Nat} (k : Nat) (h : n <= m) : n * k <= m * k := Nat.mul_le_mul_right k h
private lemma pl {n m : Nat} (h : n <= m) (k : Nat) : n ^ k <= m ^ k := Nat.pow_le_pow_left h k
private lemma lml {n m k : Nat} (h : k * n <= k * m) (hk : 0 < k) : n <= m := Nat.le_of_mul_le_mul_left h hk
private lemma mlt {n m k : Nat} (h : n < m) (hk : 0 < k) : k * n < k * m := Nat.mul_lt_mul_of_pos_left h hk
private lemma pp {a n : Nat} (h : 0 < a) : 0 < a ^ n := Nat.pow_pos h
private lemma mpos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb
private lemma mpos3 {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < a * b * c := mpos (mpos ha hb) hc

private lemma bleT (a b : Nat) : Nat.ble a b = true <-> a <= b := by rw [Nat.ble_eq]
private lemma bleF (a b : Nat) : Nat.ble a b = false <-> b < a := by
  cases hb : Nat.ble a b with
  | false => simp only [true_iff]; by_contra h; rw [(bleT a b).mpr (by omega)] at hb; exact Bool.noConfusion hb
  | true => have := (bleT a b).mp hb; simp; omega
private lemma bleST (a b : Nat) : Nat.ble (Nat.add a 1) b = true <-> a < b := by
  change Nat.ble (a + 1) b = true <-> a < b; rw [Nat.ble_eq]; omega
private lemma beqT (a b : Nat) : Nat.beq a b = true <-> a = b := by rw [Nat.beq_eq]

private lemma prodIntervalComp_succ (s k : Nat) :
    prodC s (k + 1) = prodC s k * (s + k + 1) := rfl

private theorem pICeq (s k : Nat) :
    prodC s k = pI s k := by
  induction k with
  | zero => simp [prodC, pI]
  | succ k ih =>
    rw [prodIntervalComp_succ]
    unfold pI at ih ⊢
    have hins : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : s + k + 1 ∉ Ioc s (s + k) := by simp [mem_Ioc]
    rw [hins, prod_insert hnot, Nat.mul_comm, ih]

private theorem pICps (s k : Nat) : 0 < prodC s k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [prodIntervalComp_succ]; exact Nat.mul_pos ih (by omega)

private theorem pIps (s k : Nat) : 0 < pI s k := by
  rw [← pICeq]; exact pICps s k

private theorem pICmn {m1 m2 k : Nat} (h : m1 <= m2) :
    prodC m1 k <= prodC m2 k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [prodIntervalComp_succ, prodIntervalComp_succ]; exact Nat.mul_le_mul ih (by omega)

private theorem pICsm {m1 m2 k : Nat} (hk : 1 <= k) (h : m1 < m2) :
    prodC m1 k < prodC m2 k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    have hle := pICmn (Nat.le_of_lt h) (k := k)
    have h1 := mlt (show m1 + k + 1 < m2 + k + 1 by omega) (pICps m1 k)
    exact Nat.lt_of_lt_of_le h1 (mr (m2 + k + 1) hle)

private theorem pIsm {k : Nat} (hk : 1 <= k) :
    StrictMono (fun s => pI s k) := by
  intro a b hab
  dsimp only; rw [← pICeq, ← pICeq]
  exact pICsm hk hab

private theorem pICst (s k : Nat) :
    prodC s k * (s + 1 + k) = (s + 1) * prodC (s + 1) k := by
  induction k with
  | zero => simp [prodC]
  | succ k ih =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    have h1 : s + k + 1 = s + 1 + k := by omega
    have h2 : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
    rw [h1, h2, ih, Nat.mul_assoc]

private theorem pIsc (s k : Nat) :
    (s + 1) * pI (s + 1) k = (s + k + 1) * pI s k := by
  rw [← pICeq, ← pICeq]
  have h := pICst s k
  rw [show s + 1 + k = s + k + 1 by omega, Nat.mul_comm] at h; exact h.symm

private theorem pICnx (s k : Nat) :
    Nat.div (Nat.mul (prodC s k) (Nat.add (Nat.add s 1) k)) (Nat.add s 1) =
      prodC (s + 1) k := by
  change (prodC s k * (s + 1 + k)) / (s + 1) = prodC (s + 1) k
  rw [pICst, Nat.mul_div_cancel_left _ (by omega)]

private lemma pIsh (s k : Nat) :
    pI s k = ∏ i ∈ Icc 1 k, (s + i) :=
  Finset.prod_bij (fun x _ => x - s)
    (fun _ hx => by have := mem_Ioc.mp hx; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ h1 _ h2 h => by have := mem_Ioc.mp h1; have := mem_Ioc.mp h2; omega)
    (fun i hi => by have := mem_Icc.mp hi; exact ⟨s + i, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ hx => by have := mem_Ioc.mp hx; omega)

private lemma pIspr {m n k : Nat} (hk : 2 <= k) (hnm : n < m) :
    pI n k * (m + k) ^ k < pI m k * (n + k) ^ k := by
  rw [pIsh n k, pIsh m k,
    show (m + k) ^ k = ∏ _i ∈ Icc 1 k, (m + k) by simp,
    show (n + k) ^ k = ∏ _i ∈ Icc 1 k, (n + k) by simp,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h1mem : (1 : Nat) ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.mul_prod_erase (Icc 1 k) (fun i => (n + i) * (m + k)) h1mem,
      ← Finset.mul_prod_erase (Icc 1 k) (fun i => (m + i) * (n + k)) h1mem]
  have hlt1 : (n + 1) * (m + k) < (m + 1) * (n + k) := by nlinarith
  have hle_rest : ∏ i ∈ (Icc 1 k).erase 1, ((n + i) * (m + k)) <=
      ∏ i ∈ (Icc 1 k).erase 1, ((m + i) * (n + k)) :=
    Finset.prod_le_prod' fun i hi => by
      have := mem_Icc.mp (Finset.mem_of_mem_erase hi); nlinarith
  have hpos_rest : 0 < ∏ i ∈ (Icc 1 k).erase 1, ((n + i) * (m + k)) :=
    Finset.prod_pos fun i hi => by
      have := mem_Icc.mp (Finset.mem_of_mem_erase hi); exact Nat.mul_pos (by omega) (by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos_rest) (Nat.mul_le_mul_left _ hle_rest)

private def swAux (k a b N0 : Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n, pn, m, pm =>
    let lhs := Nat.mul a pn
    let rhs := Nat.mul b pm
    match Nat.ble (Nat.add lhs 1) rhs with
    | true =>
      match Nat.ble N0 (Nat.add n 1) with
      | true => true
      | false =>
        let n' := Nat.add n 1
        let pn' := Nat.div (Nat.mul pn (Nat.add n' k)) n'
        match Nat.ble (Nat.add n' k) m with
        | true => swAux k a b N0 fuel n' pn' m pm
        | false =>
          let m' := Nat.add m 1
          swAux k a b N0 fuel n' pn' m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
    | false =>
      match Nat.ble (Nat.add rhs 1) lhs with
      | true =>
        let m' := Nat.add m 1
        swAux k a b N0 fuel n pn m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
      | false => false

private lemma sweepAux_sound {k a b N0 fuel n pn m pm : Nat}
    (hpn : pn = prodC n k) (hpm : pm = prodC m k) (hlo : n + k <= m)
    (hinv : ∀ m', n + k <= m' -> m' < m -> b * prodC m' k < a * prodC n k)
    (hs : swAux k a b N0 fuel n pn m pm = true) :
    ∀ n', n <= n' -> n' < N0 -> ∀ m', n' + k <= m' -> b * pI m' k ≠ a * pI n' k := by
  induction fuel generalizing n pn m pm with
  | zero => unfold swAux at hs; exact Bool.noConfusion hs
  | succ fuel ih =>
    unfold swAux at hs; dsimp only at hs
    set lhs := Nat.mul a pn; set rhs := Nat.mul b pm
    have hlhs : lhs = a * prodC n k := by change a * pn = _; rw [hpn]
    have hrhs : rhs = b * prodC m k := by change b * pm = _; rw [hpm]
    cases hlt : Nat.ble (Nat.add lhs 1) rhs with
    | true =>
      rw [hlt] at hs
      have hlt_nat : a * prodC n k < b * prodC m k := by
        have := (bleST lhs rhs).mp hlt; omega
      have hcur : ∀ m', n + k <= m' -> b * pI m' k ≠ a * pI n k := by
        intro m' hm'; rw [← pICeq, ← pICeq]
        by_cases hcmp : m' < m
        · have := hinv m' hm' hcmp; omega
        · have := ml b (pICmn (k := k) (by omega : m <= m')); omega
      cases hstop : Nat.ble N0 (Nat.add n 1) with
      | true =>
        have hstop_le : N0 <= n + 1 := (bleT N0 (Nat.add n 1)).mp hstop
        intro n' hn1 hn2 m' hm'; rw [show n' = n by omega] at hm' ⊢; exact hcur m' hm'
      | false =>
        rw [hstop] at hs
        have hpn' : Nat.div (Nat.mul pn (Nat.add (Nat.add n 1) k)) (Nat.add n 1) = prodC (n + 1) k := by
          rw [hpn]; exact pICnx n k
        cases hmlo : Nat.ble (Nat.add (Nat.add n 1) k) m with
        | true =>
          rw [hmlo] at hs; have hlo' : n + 1 + k <= m := (bleT _ _).mp hmlo
          have hinv' : ∀ m', n + 1 + k <= m' -> m' < m -> b * prodC m' k < a * prodC (n + 1) k :=
            fun m' hm1 hm2 => by
              have := hinv m' (by omega) hm2; have := ml a (pICmn (k := k) (by omega : n <= n + 1)); omega
          have htail := ih hpn' hpm hlo' hinv' hs; intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
        | false =>
          rw [hmlo] at hs; have hlt_m : m < n + 1 + k := (bleF (Nat.add (Nat.add n 1) k) m).mp hmlo
          have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = prodC (m + 1) k := by
            rw [hpm]; exact pICnx m k
          have htail := ih hpn' hpm' (by omega) (fun _ h1 h2 => by omega) hs; intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
    | false =>
      rw [hlt] at hs
      cases hgt : Nat.ble (Nat.add rhs 1) lhs with
      | false => rw [hgt] at hs; exact Bool.noConfusion hs
      | true =>
        rw [hgt] at hs
        have hgt_nat : b * prodC m k < a * prodC n k := by
          have := (bleST rhs lhs).mp hgt; omega
        have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = prodC (m + 1) k := by
          rw [hpm]; exact pICnx m k
        refine ih hpn hpm' (by omega) (fun m' hm1 hm2 => ?_) hs
        by_cases hcmp : m' < m
        · exact hinv m' hm1 hcmp
        · rw [show m' = m by omega]; exact hgt_nat

private def chkChunk (k a b nStart nStop mStart fuel : Nat) : Bool :=
  let pn := prodC nStart k
  let pm := prodC mStart k
  let okStart :=
    match Nat.ble (Nat.add nStart k) mStart with
    | false => false
    | true =>
      match Nat.beq (Nat.add nStart k) mStart with
      | true => true
      | false =>
        Nat.ble (Nat.add (Nat.mul b (prodC (Nat.sub mStart 1) k)) 1) (Nat.mul a pn)
  match okStart with
  | false => false
  | true => swAux k a b nStop fuel nStart pn mStart pm

private lemma cCs {k a b nStart nStop mStart fuel : Nat}
    (h : chkChunk k a b nStart nStop mStart fuel = true) :
    ∀ n, nStart <= n -> n < nStop -> ∀ m, n + k <= m -> b * pI m k ≠ a * pI n k := by
  unfold chkChunk at h; dsimp only at h
  cases hlo : Nat.ble (Nat.add nStart k) mStart with
  | false => rw [hlo] at h; exact Bool.noConfusion h
  | true =>
    rw [hlo] at h; have hlo_nat : nStart + k <= mStart := (bleT _ _).mp hlo
    cases heq : Nat.beq (Nat.add nStart k) mStart with
    | true =>
      rw [heq] at h; dsimp only at h
      have heq_nat : nStart + k = mStart := (beqT _ _).mp heq
      exact sweepAux_sound rfl rfl hlo_nat (fun m' h1 h2 => by omega) h
    | false =>
      rw [heq] at h
      cases hprev : Nat.ble (Nat.add (Nat.mul b (prodC (Nat.sub mStart 1) k)) 1) (Nat.mul a (prodC nStart k)) with
      | false => rw [hprev] at h; exact Bool.noConfusion h
      | true =>
        rw [hprev] at h; dsimp only at h
        have hprev_nat : b * prodC (mStart - 1) k < a * prodC nStart k := by
          have := (bleST _ _).mp hprev
          rwa [nMul, nMul, nSub] at this
        refine sweepAux_sound rfl rfl hlo_nat (fun m' h1 h2 => ?_) h
        have hmono := ml b (pICmn (k := k) (by omega : m' <= mStart - 1))
        omega

private def brkLoop (k b lhs : Nat) : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => false
  | fuel + 1, m, pm =>
    match Nat.ble (Nat.add (Nat.mul b pm) 1) lhs with
    | false => false
    | true =>
      let m1 := Nat.add m 1
      let pm1 := Nat.div (Nat.mul pm (Nat.add m1 k)) m1
      match Nat.ble (Nat.add lhs 1) (Nat.mul b pm1) with
      | true => true
      | false => brkLoop k b lhs fuel m1 pm1

private lemma bracketLoop_sound {k b lhs fuel m pm : Nat}
    (hpm : pm = prodC m k) (hok : brkLoop k b lhs fuel m pm = true) :
    ∀ m', b * pI m' k ≠ lhs := by
  induction fuel generalizing m pm with
  | zero => unfold brkLoop at hok; exact Bool.noConfusion hok
  | succ fuel ih =>
    unfold brkLoop at hok; dsimp only at hok
    cases h1 : Nat.ble (Nat.add (Nat.mul b pm) 1) lhs with
    | false => rw [h1] at hok; exact Bool.noConfusion hok
    | true =>
      rw [h1] at hok
      have hlo : b * prodC m k < lhs := by
        have := (bleST _ _).mp h1; rw [nMul, hpm] at this; exact this
      have hpm1 : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = prodC (m + 1) k := by
        rw [hpm]; exact pICnx m k
      cases h2 : Nat.ble (Nat.add lhs 1) (Nat.mul b (Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1))) with
      | true =>
        have hhi : lhs < b * prodC (m + 1) k := by
          have := (bleST _ _).mp h2; rw [nMul, hpm1] at this; exact this
        intro m' heq
        rw [← pICeq] at heq
        by_cases hm : m' <= m
        · have := ml b (pICmn (k := k) hm); omega
        · have := ml b (pICmn (k := k) (by omega : m + 1 <= m')); omega
      | false =>
        rw [h2] at hok
        exact ih hpm1 hok

private def checkNoSolBracket (k a b lam_num lam_den n : Nat) : Bool :=
  let lhs := Nat.mul a (prodC n k)
  let tn := Nat.add (Nat.mul 2 n) (Nat.add k 1)
  let tm := Nat.div (Nat.mul lam_num tn) lam_den
  let m0 := Nat.sub (Nat.div (Nat.sub tm (Nat.add k 1)) 2) 1
  brkLoop k b lhs 10 m0 (prodC m0 k)

private theorem checkNoSolBracket_sound {k a b lam_num lam_den n : Nat}
    (hok : checkNoSolBracket k a b lam_num lam_den n = true) :
    ∀ m, b * pI m k ≠ a * pI n k := by
  unfold checkNoSolBracket at hok; dsimp only at hok
  have h := bracketLoop_sound rfl hok
  intro m; rw [← pICeq n k]; exact h m

private def chkUnc (k a b lam_num lam_den : Nat) : List Nat -> Bool
  | [] => true
  | u :: us =>
    match checkNoSolBracket k a b lam_num lam_den u with
    | false => false
    | true => chkUnc k a b lam_num lam_den us

private theorem cUs {k a b lam_num lam_den : Nat} {us : List Nat}
    (hok : chkUnc k a b lam_num lam_den us = true) :
    ∀ n ∈ us, ∀ m, b * pI m k ≠ a * pI n k := by
  induction us with
  | nil => intro n hn; simp at hn
  | cons u us ih =>
    unfold chkUnc at hok
    cases hu : checkNoSolBracket k a b lam_num lam_den u with
    | false => rw [hu] at hok; exact Bool.noConfusion hok
    | true =>
      rw [hu] at hok
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hmem
      · exact checkNoSolBracket_sound hu
      · exact ih hok n hmem

private theorem prime_killer_no_sol {k A B c p n m : Nat}
    (hk : 2 <= k) (hB : 1 <= B) (_hc : 1 <= c) (hp : p.Prime) (hBp : B < p)
    (hlo : n < c * p) (hhi : c * p <= n + k) (hsep : n + k <= m)
    (hkill : A ^ 2 * (c * p + k - 1) ^ k <= B ^ 2 * ((c + 1) * p) ^ k) :
    B ^ 2 * pI m k ≠ A ^ 2 * pI n k := by
  intro heq
  have hp_dvd_n : p ∣ pI n k :=
    (dvd_mul_left p c).trans (Finset.dvd_prod_of_mem id (mem_Ioc.mpr ⟨hlo, hhi⟩))
  have hp_dvd_Bm : p ∣ B ^ 2 * pI m k := by
    rw [heq]; exact hp_dvd_n.trans (dvd_mul_left _ _)
  have hnot_B2 : ¬ (p ∣ B ^ 2) := fun hd => by
    have hB1 : p ∣ B := hp.dvd_of_dvd_pow hd
    have := Nat.le_of_dvd hB hB1; omega
  have hp_dvd_m : p ∣ pI m k := (hp.dvd_mul.mp hp_dvd_Bm).resolve_left hnot_B2
  obtain ⟨y, hy, hpy⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_m
  obtain ⟨c', rfl⟩ := hpy
  have hy' := mem_Ioc.mp hy
  have hcc' : c + 1 <= c' := by
    have hlt : c * p < p * c' := by omega
    rw [mul_comm] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have hmk : (c + 1) * p <= m + k := le_trans (mr p hcc') (by rw [mul_comm]; exact hy'.2)
  have hnk : n + k <= c * p + k - 1 := by omega
  have hrat := pIspr hk (by omega : n < m)
  have hpow : B ^ 2 * (m + k) ^ k < A ^ 2 * (n + k) ^ k := by
    apply Nat.lt_of_mul_lt_mul_left (a := pI n k)
    calc pI n k * (B ^ 2 * (m + k) ^ k)
        = B ^ 2 * (pI n k * (m + k) ^ k) := by ring
      _ < B ^ 2 * (pI m k * (n + k) ^ k) := mlt hrat (pp (by omega))
      _ = (B ^ 2 * pI m k) * (n + k) ^ k := by ring
      _ = (A ^ 2 * pI n k) * (n + k) ^ k := by rw [heq]
      _ = pI n k * (A ^ 2 * (n + k) ^ k) := by ring
  have h1 : B ^ 2 * ((c + 1) * p) ^ k <= B ^ 2 * (m + k) ^ k := ml _ (pl hmk k)
  have h2 : A ^ 2 * (n + k) ^ k <= A ^ 2 * (c * p + k - 1) ^ k := ml _ (pl hnk k)
  omega

private lemma prime_killer_mono_p {k A B c p0 p : Nat} (hk : 1 <= k) (hp0 : 1 <= p0) (hle : p0 <= p)
    (h0 : A ^ 2 * (c * p0 + k - 1) ^ k <= B ^ 2 * ((c + 1) * p0) ^ k) :
    A ^ 2 * (c * p + k - 1) ^ k <= B ^ 2 * ((c + 1) * p) ^ k := by
  have hlin : (c * p + k - 1) * p0 <= (c * p0 + k - 1) * p := by
    have h1 : c * p + k - 1 = c * p + (k - 1) := by omega
    have h2 : c * p0 + k - 1 = c * p0 + (k - 1) := by omega
    rw [h1, h2]; nlinarith
  have hpow : (c * p + k - 1) ^ k * p0 ^ k <= (c * p0 + k - 1) ^ k * p ^ k := by
    simpa [mul_pow] using pl hlin k
  refine lml ?_ (pp hp0 (n := k))
  calc p0 ^ k * (A ^ 2 * (c * p + k - 1) ^ k)
      = A ^ 2 * ((c * p + k - 1) ^ k * p0 ^ k) := by ring
    _ <= A ^ 2 * ((c * p0 + k - 1) ^ k * p ^ k) := ml _ hpow
    _ = (A ^ 2 * (c * p0 + k - 1) ^ k) * p ^ k := by ring
    _ <= (B ^ 2 * ((c + 1) * p0) ^ k) * p ^ k := mr _ h0
    _ = p0 ^ k * (B ^ 2 * ((c + 1) * p) ^ k) := by rw [mul_pow, mul_pow]; ring

private lemma prime_of_no_small_dvd {p lim : Nat} (hp2 : 2 <= p) (hlt : p < (lim + 1) ^ 2)
    (hno : ∀ q, q.Prime -> q <= lim -> ¬ (q ∣ p)) : p.Prime := by
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_sq : p.minFac ^ 2 <= p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le : p.minFac <= lim := by
    by_contra hgt
    have := pl (show lim + 1 <= p.minFac by omega) 2; omega
  exact hno p.minFac hmf_prime hmf_le hmf_dvd

private def geoSum (d : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => geoSum d m + 2 ^ (m * d)

private lemma mul_geoSum (d m : Nat) (_hd : 1 <= d) :
    (2 ^ d - 1) * geoSum d m = 2 ^ (m * d) - 1 := by
  induction m with
  | zero => simp [geoSum]
  | succ m ih =>
    unfold geoSum
    have h2d : 1 <= 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h2md : 1 <= 2 ^ (m * d) := Nat.one_le_pow (m * d) 2 (by decide)
    have hstep : (2 ^ d - 1) * 2 ^ (m * d) + 2 ^ (m * d) = 2 ^ ((m + 1) * d) := by
      have h1 : (2 ^ d - 1) + 1 = 2 ^ d := by omega
      calc (2 ^ d - 1) * 2 ^ (m * d) + 2 ^ (m * d) = ((2 ^ d - 1) + 1) * 2 ^ (m * d) := by ring
        _ = 2 ^ d * 2 ^ (m * d) := by rw [h1]
        _ = 2 ^ ((m + 1) * d) := by rw [← pow_add, show d + m * d = (m + 1) * d by ring]
    rw [Nat.mul_add, ih]
    omega

private lemma geoSum_lt (d m : Nat) (hd : 1 <= d) : geoSum d m < 2 ^ (m * d) := by
  have h2d : 1 <= 2 ^ d - 1 := by
    have : 2 <= 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 <= 2) hd
    omega
  have h1 := mul_geoSum d m hd
  have h2 : geoSum d m <= (2 ^ d - 1) * geoSum d m := Nat.le_mul_of_pos_left _ h2d
  have h3 : 1 <= 2 ^ (m * d) := Nat.one_le_pow _ 2 (by decide)
  omega

private lemma testBit_geoSum (d m i : Nat) (hd : 1 <= d) :
    (geoSum d m).testBit i = true <-> d ∣ i ∧ i < m * d := by
  induction m with
  | zero => simp [geoSum]
  | succ m ih =>
    have hlt := geoSum_lt d m hd
    have hadd : geoSum d (m + 1) = 2 ^ (m * d) * 1 + geoSum d m := by
      rw [geoSum]; ring
    rw [hadd, Nat.testBit_two_pow_mul_add 1 hlt i]
    split_ifs with hi
    · rw [ih]; constructor
      · rintro ⟨hdvd, _⟩; exact ⟨hdvd, by nlinarith⟩
      · rintro ⟨hdvd, _⟩; exact ⟨hdvd, hi⟩
    · constructor
      · intro h1
        have hzero : i - m * d = 0 := by
          by_contra hne
          have : (1 : Nat).testBit (i - m * d) = false := by
            simpa using Nat.testBit_two_pow_of_ne (n := 0) (m := i - m * d) (Ne.symm hne)
          rw [this] at h1; exact Bool.noConfusion h1
        have hieq : i = m * d := by omega
        rw [hieq]; exact ⟨dvd_mul_left d m, by nlinarith⟩
      · rintro ⟨⟨q, hq⟩, hlt2⟩
        have hqm : q = m := by
          have h1 : m * d <= d * q := by omega
          have h2 : d * q < (m + 1) * d := by omega
          rw [mul_comm d q] at h1 h2
          have := Nat.le_of_mul_le_mul_right h1 (by omega : 0 < d)
          have := Nat.lt_of_mul_lt_mul_right h2
          omega
        have hieq : i = m * d := by rw [hq, hqm, mul_comm]
        rw [hieq, Nat.sub_self]; decide

private def firstRem (offset d : Nat) : Nat :=
  let r := Nat.mod offset d
  match Nat.beq r 0 with | true => 0 | false => Nat.sub d r

private def perMask (W d f : Nat) : Nat :=
  match Nat.ble W f with
  | true => 0
  | false =>
    let m := Nat.add (Nat.div (Nat.sub (Nat.sub W 1) f) d) 1
    let num := Nat.sub (Nat.shiftLeft 1 (Nat.mul m d)) 1
    let den := Nat.sub (Nat.shiftLeft 1 d) 1
    Nat.shiftLeft (Nat.div num den) f

private lemma periodicMask_testBit {W offset d j : Nat} (hd : 1 <= d) (hj : j < W) :
    (perMask W d (firstRem offset d)).testBit j = true <-> d ∣ offset + j := by
  set f := firstRem offset d
  have hf_lt : f < d := by
    dsimp [f, firstRem]
    cases hr : Nat.beq (Nat.mod offset d) 0 with
    | true => dsimp only; omega
    | false =>
      change Nat.beq (offset % d) 0 = false at hr
      have hne : offset % d ≠ 0 := fun h => by rw [(beqT _ _).mpr h] at hr; exact Bool.noConfusion hr
      have := Nat.mod_lt offset (by omega : 0 < d); change d - offset % d < d; omega
  have hf_dvd : d ∣ offset + f := by
    dsimp [f, firstRem]
    cases hr : Nat.beq (Nat.mod offset d) 0 with
    | true =>
      have h0 : offset % d = 0 := (beqT _ _).mp hr
      simpa using Nat.dvd_of_mod_eq_zero h0
    | false =>
      change Nat.beq (offset % d) 0 = false at hr
      have hne : offset % d ≠ 0 := fun h => by rw [(beqT _ _).mpr h] at hr; exact Bool.noConfusion hr
      have hlt := Nat.mod_lt offset (by omega : 0 < d)
      have hdm := Nat.div_add_mod offset d
      change d ∣ offset + (d - offset % d)
      refine ⟨offset / d + 1, ?_⟩
      have : d * (offset / d + 1) = d * (offset / d) + d := by ring
      omega
  have hge_of_dvd : d ∣ offset + j -> f <= j := fun hdj => by
    by_contra hlt_jf
    dsimp [f, firstRem] at hlt_jf
    cases hr : Nat.beq (Nat.mod offset d) 0 with
    | true => rw [hr] at hlt_jf; dsimp only at hlt_jf; omega
    | false =>
      rw [hr] at hlt_jf; change Nat.beq (offset % d) 0 = false at hr
      have hne : offset % d ≠ 0 := fun h => by rw [(beqT _ _).mpr h] at hr; exact Bool.noConfusion hr
      have hmod_lt := Nat.mod_lt offset (by omega : 0 < d)
      have hsum_lt : offset % d + j < d := by change ¬ (d - offset % d <= j) at hlt_jf; omega
      have hdm := Nat.div_add_mod offset d
      have hrem : (offset + j) % d = offset % d + j := by
        have : offset + j = d * (offset / d) + (offset % d + j) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
      have h0 := Nat.mod_eq_zero_of_dvd hdj
      omega
  unfold perMask
  cases hWf : Nat.ble W f with
  | true =>
    have hle : W <= f := (bleT W f).mp hWf
    dsimp only
    rw [Nat.zero_testBit]
    exact ⟨fun h => Bool.noConfusion h, fun hdj => by have := hge_of_dvd hdj; omega⟩
  | false =>
    dsimp only
    set m := Nat.add (Nat.div (Nat.sub (Nat.sub W 1) f) d) 1
    have hdiv_eq : Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul m d)) 1) (Nat.sub (Nat.shiftLeft 1 d) 1) = geoSum d m := by
      change (1 <<< (m * d) - 1) / (1 <<< d - 1) = geoSum d m
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, ← mul_geoSum d m hd]
      have h2d : 0 < 2 ^ d - 1 := by
        have : 2 <= 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 <= 2) hd
        omega
      exact Nat.mul_div_cancel_left _ h2d
    rw [hdiv_eq, Nat.shiftLeft_eq', Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, testBit_geoSum d m _ hd]
    have hW_le : W - 1 - f < m * d := by
      change W - 1 - f < ((W - 1 - f) / d + 1) * d
      have := Nat.div_add_mod (W - 1 - f) d; have := Nat.mod_lt (W - 1 - f) (by omega : 0 < d)
      nlinarith
    constructor
    · rintro ⟨hfj, hdjf, _⟩
      obtain ⟨q1, hq1⟩ := hf_dvd; obtain ⟨q2, hq2⟩ := hdjf
      exact ⟨q1 + q2, by rw [Nat.mul_add, ← hq1, ← hq2]; omega⟩
    · intro hdj
      have hfj := hge_of_dvd hdj
      refine ⟨hfj, ?_, by omega⟩
      obtain ⟨q1, hq1⟩ := hf_dvd; obtain ⟨q2, hq2⟩ := hdj
      have hqle : q1 <= q2 := Nat.le_of_mul_le_mul_left (by omega : d * q1 <= d * q2) (by omega)
      exact ⟨q2 - q1, by rw [Nat.mul_sub, ← hq1, ← hq2]; omega⟩

private def clrPrimes (W offset c lim allOnesW : Nat) : List Nat -> Nat -> Nat
  | [], mask => mask
  | q :: qs, mask =>
    match Nat.ble q lim with
    | false => clrPrimes W offset c lim allOnesW qs mask
    | true =>
      let d := Nat.mul c q
      let pm := perMask W d (firstRem offset d)
      clrPrimes W offset c lim allOnesW qs (Nat.land mask (Nat.xor allOnesW pm))

private lemma clearPrimesLe_sound {W offset c lim j : Nat} {ps : List Nat} {mask : Nat}
    (hc : 1 <= c) (hj : j < W) (hps : ∀ q ∈ ps, 1 <= q)
    (hbit : (clrPrimes W offset c lim (Nat.sub (Nat.shiftLeft 1 W) 1) ps mask).testBit j = true) :
    mask.testBit j = true ∧ ∀ q ∈ ps, q <= lim -> ¬ (c * q ∣ offset + j) := by
  induction ps generalizing mask with
  | nil => exact ⟨hbit, fun _ h => by simp at h⟩
  | cons q qs ih =>
    unfold clrPrimes at hbit
    have hq1 : 1 <= q := hps q (List.mem_cons_self ..)
    have hqs1 : ∀ r ∈ qs, 1 <= r := fun r hr => hps r (List.mem_cons_of_mem q hr)
    cases hql : Nat.ble q lim with
    | false =>
      rw [hql] at hbit
      obtain ⟨hm, hrest⟩ := ih hqs1 hbit
      have hgt : lim < q := (bleF q lim).mp hql
      refine ⟨hm, fun r hr hrl => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · omega
      · exact hrest r hmem hrl
    | true =>
      rw [hql] at hbit; dsimp only at hbit
      obtain ⟨hm, hrest⟩ := ih hqs1 hbit
      rw [Nat.land_eq, Nat.testBit_and, Nat.xor_eq, Nat.testBit_xor, Bool.and_eq_true] at hm
      have hall : (Nat.sub (Nat.shiftLeft 1 W) 1).testBit j = true := by
        change (1 <<< W - 1).testBit j = true
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]; exact hj
      rw [hall] at hm; simp only [Bool.true_xor, Bool.not_eq_true'] at hm
      have hndvd : ¬ (c * q ∣ offset + j) := fun hdvd => by
        have hcq : 1 <= c * q := mpos hc hq1
        have ht := (periodicMask_testBit hcq hj).mpr hdvd
        rw [nMul] at hm; rw [ht] at hm; exact Bool.noConfusion hm.2
      refine ⟨hm.1, fun r hr hrl => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact hndvd
      · exact hrest r hmem hrl

private def bldKill (W offset allOnesW : Nat) (ps : List Nat) : List (Nat × Nat × Nat) -> Nat
  | [] => 0
  | (c, _, lim) :: rest =>
    let mc := clrPrimes W offset c lim allOnesW ps (perMask W c (firstRem offset c))
    Nat.lor mc (bldKill W offset allOnesW ps rest)

private lemma buildKillMask_sound {W offset j : Nat} {ps : List Nat} {cs : List (Nat × Nat × Nat)}
    (hj : j < W) (hps : ∀ q ∈ ps, 1 <= q) (hcs : ∀ t ∈ cs, 1 <= t.1)
    (hbit : (bldKill W offset (Nat.sub (Nat.shiftLeft 1 W) 1) ps cs).testBit j = true) :
    ∃ t ∈ cs, t.1 ∣ offset + j ∧ ∀ q ∈ ps, q <= t.2.2 -> ¬ (t.1 * q ∣ offset + j) := by
  induction cs with
  | nil => simp [bldKill] at hbit
  | cons t ts ih =>
    rcases t with ⟨c, p0, lim⟩
    unfold bldKill at hbit; dsimp only at hbit
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hbit
    have hc1 : 1 <= c := hcs (c, p0, lim) (List.mem_cons_self ..)
    rcases hbit with h1 | h2
    · obtain ⟨hpm, hno⟩ := clearPrimesLe_sound hc1 hj hps h1
      exact ⟨(c, p0, lim), List.mem_cons_self .., (periodicMask_testBit hc1 hj).mp hpm, hno⟩
    · obtain ⟨t', ht', hdvd, hno⟩ := ih (fun u hu => hcs u (List.mem_cons_of_mem _ hu)) h2
      exact ⟨t', List.mem_cons_of_mem _ ht', hdvd, hno⟩

private def shOrWin (kill : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => Nat.lor (Nat.shiftRight kill (Nat.add k 1)) (shOrWin kill k)

private lemma shiftOrWindow_sound {kill k i : Nat}
    (h : (shOrWin kill k).testBit i = true) :
    ∃ r, 1 <= r ∧ r <= k ∧ kill.testBit (i + r) = true := by
  induction k with
  | zero => simp [shOrWin] at h
  | succ k ih =>
    unfold shOrWin at h
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.shiftRight_eq', Nat.testBit_shiftRight, nAdd, Nat.add_comm] at h1
      exact ⟨k + 1, by omega, le_rfl, h1⟩
    · obtain ⟨r, hr1, hr2, hbit⟩ := ih h2
      exact ⟨r, hr1, by omega, hbit⟩

private def uncToMask (offset : Nat) : List Nat -> Nat
  | [] => 0
  | u :: us => Nat.lor (Nat.shiftLeft 1 (Nat.sub u offset)) (uncToMask offset us)

private lemma uncToMask_sound {offset i : Nat} {unc : List Nat}
    (hge : ∀ u ∈ unc, offset <= u)
    (h : (uncToMask offset unc).testBit i = true) :
    offset + i ∈ unc := by
  induction unc with
  | nil => simp [uncToMask] at h
  | cons u us ih =>
    unfold uncToMask at h
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff] at h1
      have hu := hge u (List.mem_cons_self ..)
      have : offset + i = u := by change u - offset = i at h1; omega
      rw [this]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem u (ih (fun v hv => hge v (List.mem_cons_of_mem u hv)) h2)

private def chkSieve (k Amax Bmax offset W_cov maxLim : Nat) (ps : List Nat)
    (cs : List (Nat × Nat × Nat)) (unc : List Nat) : Bool :=
  let W := Nat.add W_cov k
  let okParams :=
    Nat.ble 2 k &&
    unc.all (fun u => Nat.ble offset u) &&
    cs.all fun t =>
      let c := t.1; let p0 := t.2.1; let lim := t.2.2
      let m_lo := match Nat.ble (Nat.add lim 1) p0 with | true => p0 | false => Nat.add lim 1
      Nat.ble 1 c && Nat.ble 1 p0 && Nat.ble (Nat.add Bmax 1) p0 && Nat.ble 1 lim && Nat.ble lim maxLim &&
      Nat.ble (Nat.mul c m_lo) offset &&
      Nat.ble (Nat.add offset W) (Nat.mul c (Nat.mul (Nat.add lim 1) (Nat.add lim 1))) &&
      Nat.ble (Nat.mul (Nat.mul Amax Amax) (Nat.pow (Nat.sub (Nat.add (Nat.mul c p0) k) 1) k))
              (Nat.pow (Nat.mul (Nat.add c 1) p0) k)
  match okParams with
  | false => false
  | true =>
    let allOnesW := Nat.sub (Nat.shiftLeft 1 W) 1
    let allOnesWcov := Nat.sub (Nat.shiftLeft 1 W_cov) 1
    let kill := bldKill W offset allOnesW ps cs
    let cov := shOrWin kill k
    let um := uncToMask offset unc
    Nat.beq (Nat.land (Nat.lor cov um) allOnesWcov) allOnesWcov

private theorem bSs {k Amax Bmax offset W_cov maxLim A B : Nat}
    {ps : List Nat} {cs : List (Nat × Nat × Nat)} {unc : List Nat}
    (hps1 : ∀ q ∈ ps, 1 <= q)
    (hps_comp : ∀ q, q.Prime -> q <= maxLim -> q ∈ ps)
    (hB1 : 1 <= B) (hBmax : B <= Bmax) (hAmax : A <= Amax * B)
    (hok : chkSieve k Amax Bmax offset W_cov maxLim ps cs unc = true) :
    ∀ n, offset <= n -> n < offset + W_cov -> n ∉ unc ->
      ∀ m, n + k <= m -> B ^ 2 * pI m k ≠ A ^ 2 * pI n k := by
  unfold chkSieve at hok; dsimp only at hok
  set W := Nat.add W_cov k
  cases hpar : (Nat.ble 2 k && unc.all (fun u => Nat.ble offset u) &&
      cs.all fun t =>
        let c := t.1; let p0 := t.2.1; let lim := t.2.2
        let m_lo := match Nat.ble (Nat.add lim 1) p0 with | true => p0 | false => Nat.add lim 1
        Nat.ble 1 c && Nat.ble 1 p0 && Nat.ble (Nat.add Bmax 1) p0 && Nat.ble 1 lim && Nat.ble lim maxLim &&
        Nat.ble (Nat.mul c m_lo) offset &&
        Nat.ble (Nat.add offset W) (Nat.mul c (Nat.mul (Nat.add lim 1) (Nat.add lim 1))) &&
        Nat.ble (Nat.mul (Nat.mul Amax Amax) (Nat.pow (Nat.sub (Nat.add (Nat.mul c p0) k) 1) k))
                (Nat.pow (Nat.mul (Nat.add c 1) p0) k)) with
  | false => rw [hpar] at hok; exact Bool.noConfusion hok
  | true =>
    rw [hpar] at hok; dsimp only at hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hpar
    rcases hpar with ⟨⟨hk2b, hunc_ge⟩, hcs_all⟩
    have hk2 : 2 <= k := (bleT 2 k).mp hk2b
    have hunc_le : ∀ u ∈ unc, offset <= u := fun u hu => (bleT offset u).mp (hunc_ge u hu)
    have hcs1 : ∀ t ∈ cs, 1 <= t.1 := fun t ht => by
      have ht' := hcs_all t ht
      exact (bleT 1 t.1).mp ht'.1.1.1.1.1.1.1
    have hbeq : Nat.land (Nat.lor (shOrWin (bldKill W offset (Nat.sub (Nat.shiftLeft 1 W) 1) ps cs) k)
        (uncToMask offset unc)) (Nat.sub (Nat.shiftLeft 1 W_cov) 1) = Nat.sub (Nat.shiftLeft 1 W_cov) 1 :=
      (beqT _ _).mp hok
    intro n hn1 hn2 hn_not m hsep
    set i := n - offset
    have hi : i < W_cov := by omega
    have hbit_eq : (Nat.land (Nat.lor (shOrWin (bldKill W offset (Nat.sub (Nat.shiftLeft 1 W) 1) ps cs) k)
        (uncToMask offset unc)) (Nat.sub (Nat.shiftLeft 1 W_cov) 1)).testBit i =
        (Nat.sub (Nat.shiftLeft 1 W_cov) 1).testBit i := congrArg (fun x => x.testBit i) hbeq
    have hall_i : (Nat.sub (Nat.shiftLeft 1 W_cov) 1).testBit i = true := by
      change (1 <<< W_cov - 1).testBit i = true
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]; exact hi
    rw [Nat.land_eq, Nat.testBit_and, Nat.lor_eq, Nat.testBit_or, hall_i, Bool.and_true, Bool.or_eq_true] at hbit_eq
    rcases hbit_eq with hcov | hunc_bit
    · obtain ⟨r, hr1, hrk, hkill_bit⟩ := shiftOrWindow_sound hcov
      set j := i + r
      have hjW : j < W := by change i + r < W_cov + k; omega
      obtain ⟨⟨c, p0, lim⟩, ht_mem, hcdvd, hno_q⟩ := buildKillMask_sound hjW hps1 hcs1 hkill_bit
      have ht' := hcs_all (c, p0, lim) ht_mem
      dsimp only at ht'
      rcases ht' with ⟨⟨⟨⟨⟨⟨⟨hc1b, hp0b⟩, hBpb⟩, hlim1b⟩, hlimMb⟩, hmlob⟩, hhib⟩, hkillb⟩
      have hc1 : 1 <= c := (bleT _ _).mp hc1b
      have hp01 : 1 <= p0 := (bleT _ _).mp hp0b
      have hBp0 : Bmax + 1 <= p0 := (bleT _ _).mp hBpb
      have hlim1 : 1 <= lim := (bleT _ _).mp hlim1b
      have hlimM : lim <= maxLim := (bleT _ _).mp hlimMb
      have hmlo : c * (match Nat.ble (Nat.add lim 1) p0 with | true => p0 | false => Nat.add lim 1) <= offset :=
        (bleT _ _).mp hmlob
      have hhiW : offset + W <= c * ((lim + 1) * (lim + 1)) := (bleT _ _).mp hhib
      have hkill0 : Amax * Amax * (c * p0 + k - 1) ^ k <= ((c + 1) * p0) ^ k := (bleT _ _).mp hkillb
      have hcp0_le : c * p0 <= offset := by
        cases hcm : Nat.ble (Nat.add lim 1) p0 with
        | true => rw [hcm] at hmlo; exact hmlo
        | false =>
          rw [hcm] at hmlo; have hlt := (bleF (Nat.add lim 1) p0).mp hcm; rw [nAdd] at hlt
          exact le_trans (ml c (by omega : p0 <= lim + 1)) hmlo
      have hclim_le : c * (lim + 1) <= offset := by
        cases hcm : Nat.ble (Nat.add lim 1) p0 with
        | true =>
          rw [hcm] at hmlo; have hle := (bleT (Nat.add lim 1) p0).mp hcm; rw [nAdd] at hle
          exact le_trans (ml c (by omega : lim + 1 <= p0)) hmlo
        | false => rw [hcm] at hmlo; exact hmlo
      obtain ⟨p, hp_eq⟩ := hcdvd; dsimp only at hp_eq
      have hp_ge_p0 : p0 <= p := lml (by omega : c * p0 <= c * p) (by omega)
      have hp_ge_lim1 : lim + 1 <= p := lml (by omega : c * (lim + 1) <= c * p) (by omega)
      have hp_lt_sq : p < (lim + 1) ^ 2 := by
        have h1 : c * p < c * (lim + 1) ^ 2 := by rw [← hp_eq, sq]; omega
        exact Nat.lt_of_mul_lt_mul_left h1
      have hp_prime : p.Prime := prime_of_no_small_dvd (by omega) hp_lt_sq fun q hq hq_le hqp =>
        hno_q q (hps_comp q hq (by omega)) hq_le (by rw [hp_eq]; exact mul_dvd_mul_left c hqp)
      have hkill_AB0 : A ^ 2 * (c * p0 + k - 1) ^ k <= B ^ 2 * ((c + 1) * p0) ^ k := by
        have hAsq : A ^ 2 <= B ^ 2 * (Amax * Amax) := calc
          A ^ 2 <= (Amax * B) ^ 2 := pl hAmax 2
          _ = B ^ 2 * (Amax * Amax) := by ring
        calc A ^ 2 * (c * p0 + k - 1) ^ k
            <= B ^ 2 * (Amax * Amax) * (c * p0 + k - 1) ^ k := mr _ hAsq
          _ = B ^ 2 * (Amax * Amax * (c * p0 + k - 1) ^ k) := by ring
          _ <= B ^ 2 * ((c + 1) * p0) ^ k := ml _ hkill0
      have hkill_ABp := prime_killer_mono_p (by omega) hp01 hp_ge_p0 hkill_AB0
      have hnr : offset + j = n + r := by dsimp [j, i]; omega
      exact prime_killer_no_sol hk2 hB1 hc1 hp_prime (by omega)
        (by omega) (by omega) hsep hkill_ABp
    · exfalso
      have hmem := uncToMask_sound hunc_le hunc_bit
      rw [show offset + i = n by dsimp [i]; omega] at hmem
      exact hn_not hmem


private def pLe447 : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443]

private def hasProperDiv (d : Nat) : Bool :=
  (List.range d).any fun f => Nat.ble 2 f && Nat.beq (Nat.mod d f) 0

private def checkPrimesLe447 : Bool :=
  pLe447.all (fun q => Nat.ble 2 q) &&
  (List.range 448).all fun d =>
    match Nat.ble 2 d with
    | false => true
    | true =>
      match pLe447.any (Nat.beq · d) with
      | true => true
      | false => hasProperDiv d

private theorem checkPrimesLe447_ok : checkPrimesLe447 = true := by decide +kernel

private lemma p447p : ∀ q ∈ pLe447, 1 <= q := by
  have h := checkPrimesLe447_ok; unfold checkPrimesLe447 at h; rw [Bool.and_eq_true, List.all_eq_true] at h
  intro q hq; have := (bleT 2 q).mp (h.1 q hq); omega

private lemma p447c : ∀ q, q.Prime -> q <= 447 -> q ∈ pLe447 := by
  have h := checkPrimesLe447_ok; unfold checkPrimesLe447 at h; rw [Bool.and_eq_true] at h
  have h2 := h.2; rw [List.all_eq_true] at h2
  intro q hq hle
  have hq_h := h2 q (List.mem_range.mpr (by omega))
  rw [(bleT 2 q).mpr hq.two_le] at hq_h
  cases hc : pLe447.any (Nat.beq · q) with
  | true =>
    obtain ⟨r, hr, hreq⟩ := List.any_eq_true.mp hc
    rw [(beqT r q).mp hreq] at hr; exact hr
  | false =>
    rw [hc] at hq_h; unfold hasProperDiv at hq_h
    rw [List.any_eq_true] at hq_h
    obtain ⟨f, hf_mem, hf_ok⟩ := hq_h
    rw [Bool.and_eq_true] at hf_ok
    have hf2 : 2 <= f := (bleT 2 f).mp hf_ok.1
    have hflt : f < q := List.mem_range.mp hf_mem
    have hfdvd : f ∣ q := Nat.dvd_of_mod_eq_zero ((beqT _ _).mp hf_ok.2)
    rcases hq.eq_one_or_self_of_dvd f hfdvd with rfl | rfl <;> omega

private def evalL (cs : List Nat) (s : Nat) : Nat := cs.foldr (fun c acc => c + s * acc) 0
private def evLMod (cs : List Nat) (s m : Nat) : Nat := cs.foldr (fun c acc => (c + s * acc) % m) 0
private def addL : List Nat -> List Nat -> List Nat
  | [], bs => bs | as, [] => as | a :: as, b :: bs => (a + b) :: addL as bs
private def scL (c : Nat) : List Nat -> List Nat
  | [] => [] | a :: as => (c * a) :: scL c as
private def mulL : List Nat -> List Nat -> List Nat
  | [], _ => [] | a :: as, bs => addL (scL a bs) (0 :: mulL as bs)
private def shiftL : Nat -> List Nat -> List Nat
  | 0, as => as | n + 1, as => 0 :: shiftL n as
private def cmpLinL (cs : List Nat) (c0 c1 : Nat) : List Nat :=
  cs.foldr (fun c acc => addL [c] (mulL [c0, c1] acc)) []
private def cmpShL (cs : List Nat) (s0 : Nat) : List Nat := cmpLinL cs s0 1
private def allZeroL : List Nat -> Bool
  | [] => true | a :: as => Nat.beq a 0 && allZeroL as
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
private lemma evalL_mod (cs : List Nat) (s m : Nat) : evalL cs s % m = evLMod cs (s % m) m % m := by
  induction cs with
  | nil => simp [evalL, evLMod]
  | cons c cs ih =>
    rw [evalL_cons]
    have hstep : evLMod (c :: cs) (s % m) m = (c + (s % m) * evLMod cs (s % m) m) % m := rfl
    rw [hstep, Nat.mod_mod]
    calc (c + s * evalL cs s) % m
        = (c % m + (s % m * (evalL cs s % m)) % m) % m := by rw [Nat.add_mod, Nat.mul_mod]
      _ = (c % m + (s % m * (evLMod cs (s % m) m % m)) % m) % m := by rw [ih]
      _ = (c % m + (s % m * evLMod cs (s % m) m) % m) % m := by
          congr 1; rw [Nat.mul_mod (s % m) (evLMod cs (s % m) m), Nat.mod_mod]
      _ = (c + s % m * evLMod cs (s % m) m) % m := (Nat.add_mod _ _ _).symm
private lemma evalL_addL (as bs : List Nat) (s : Nat) : evalL (addL as bs) s = evalL as s + evalL bs s := by
  induction as generalizing bs with
  | nil => simp [addL, evalL]
  | cons a as ih => cases bs with | nil => simp [addL, evalL] | cons b bs => simp only [addL, evalL_cons, ih]; ring
private lemma evalL_scaleL (c : Nat) (as : List Nat) (s : Nat) : evalL (scL c as) s = c * evalL as s := by
  induction as with | nil => simp [scL, evalL] | cons a as ih => simp only [scL, evalL_cons, ih]; ring
private lemma evalL_mulL (as bs : List Nat) (s : Nat) : evalL (mulL as bs) s = evalL as s * evalL bs s := by
  induction as with | nil => simp [mulL, evalL] | cons a as ih => simp only [mulL, evalL_addL, evalL_scaleL, evalL_cons, ih]; ring
private lemma evalL_shiftL (n : Nat) (as : List Nat) (s : Nat) : evalL (shiftL n as) s = s ^ n * evalL as s := by
  induction n with | zero => simp [shiftL] | succ n ih => simp only [shiftL, evalL_cons, ih]; ring
private lemma evalL_compLinearL (cs : List Nat) (c0 c1 u : Nat) :
    evalL (cmpLinL cs c0 c1) u = evalL cs (c0 + c1 * u) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [cmpLinL, List.foldr_cons] at ih ⊢; rw [evalL_addL, evalL_mulL, ih]
    simp only [evalL_cons, evalL_nil]; ring
private lemma evalL_compShiftL (cs : List Nat) (s0 u : Nat) :
    evalL (cmpShL cs s0) u = evalL cs (s0 + u) := by
  simpa [cmpShL] using evalL_compLinearL cs s0 1 u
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
private def cmpLin (P : NPoly) (c0 c1 : Nat) : NPoly :=
  ⟨cmpLinL P.pos c0 c1, cmpLinL P.neg c0 c1⟩
private def cmpSh (P : NPoly) (s0 : Nat) : NPoly := ⟨cmpShL P.pos s0, cmpShL P.neg s0⟩
private def eqB (P Q : NPoly) : Bool := eqPadL (addL P.pos Q.neg) (addL Q.pos P.neg)
private def nonnegB (P : NPoly) : Bool := lePadL P.neg P.pos
private def posB (P : NPoly) : Bool := nonnegB P && Nat.blt (P.neg.headD 0) (P.pos.headD 0)
private def mono (c d : Nat) : NPoly := ⟨shiftL d [c], []⟩
private def eval (P : NPoly) (s : Nat) : Nat := evalL P.pos s - evalL P.neg s

private lemma eqB_sound {P Q : NPoly} (h : eqB P Q = true) (s : Nat) :
    evalL P.pos s + evalL Q.neg s = evalL Q.pos s + evalL P.neg s := by
  have heq := eqPadL_sound h s; rwa [evalL_addL, evalL_addL] at heq

private lemma nonnegB_shift_sound {P : NPoly} {s0 : Nat}
    (h : nonnegB (cmpSh P s0) = true) {s : Nat} (hs : s0 <= s) :
    evalL P.neg s <= evalL P.pos s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hle := lePadL_sound h u; dsimp only [cmpSh] at hle
  rwa [evalL_compShiftL, evalL_compShiftL] at hle

private lemma posB_shift_sound {P : NPoly} {s0 : Nat}
    (h : posB (cmpSh P s0) = true) {s : Nat} (hs : s0 <= s) :
    evalL P.neg s < evalL P.pos s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [posB, nonnegB, cmpSh, Bool.and_eq_true, Nat.blt_eq] at h
  rw [← evalL_compShiftL P.neg s0 u, ← evalL_compShiftL P.pos s0 u]
  cases hn : cmpShL P.neg s0 with
  | nil =>
    cases hp : cmpShL P.pos s0 with
    | nil => simp [hn, hp] at h
    | cons p ps => rw [hn, hp] at h; simp only [List.headD] at h; simp only [evalL_nil, evalL_cons]; omega
  | cons n ns =>
    cases hp : cmpShL P.pos s0 with
    | nil => rw [hn, hp] at h; simp [List.headD] at h
    | cons p ps =>
      rw [hn, hp] at h; have h1 := h.1; have h2 := h.2
      simp only [List.headD] at h2; simp only [lePadL, Bool.and_eq_true] at h1
      have := ml u (lePadL_sound h1.2 u); simp only [evalL_cons]; omega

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

private def psVal (roots : List Nat) (s : Nat) : Nat := roots.foldr (fun a acc => (s - a) * acc) 1
private lemma prodSubVal_le_pow (roots : List Nat) (s : Nat) : psVal roots s <= s ^ roots.length := by
  induction roots with
  | nil => simp [psVal]
  | cons a as ih => simp only [psVal, List.foldr_cons, List.length_cons, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le s a) ih
private lemma prodSub_add_eval (roots : List Nat) {s : Nat} (hs : ∀ a ∈ roots, a <= s) :
    psVal roots s + evalL (NPoly.prodSub roots).neg s = evalL (NPoly.prodSub roots).pos s := by
  induction roots with
  | nil => simp [psVal, NPoly.prodSub, evalL]
  | cons a as ih =>
    have ha := hs a (List.mem_cons_self ..)
    have h1 : (s - a) + evalL ([a] : List Nat) s = evalL ([0, 1] : List Nat) s := by simp only [evalL_cons, evalL_nil]; omega
    exact NPoly.mul_add_eval h1 (ih fun b hb => hs b (List.mem_cons_of_mem a hb))

private def evRoots (h : Nat) : List Nat := (List.range h).map (fun i => (2 * i + 1) ^ 2)

private lemma prodSubVal_append (as bs : List Nat) (s : Nat) :
    psVal (as ++ bs) s = psVal as s * psVal bs s := by
  induction as with
  | nil => simp [psVal]
  | cons a as ih => simp only [List.cons_append, psVal, List.foldr_cons] at ih ⊢; rw [ih]; ring

private lemma prodInterval_even_aux (h : Nat) :
    ∀ m, h <= m ->
      2 ^ (2 * h) * (∏ i ∈ Ioc (m - h) (m + h), i) =
        psVal (evRoots h) ((2 * m + 1) ^ 2) := by
  induction h with
  | zero => intro m _; simp [evRoots, psVal]
  | succ h ih =>
    intro m hm
    have hset : Ioc (m - (h + 1)) (m + (h + 1)) =
        insert (m - h) (insert (m + h + 1) (Ioc (m - h) (m + h))) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : m + h + 1 ∉ Ioc (m - h) (m + h) := by simp [mem_Ioc]
    have hnot2 : m - h ∉ insert (m + h + 1) (Ioc (m - h) (m + h)) := by simp only [mem_insert, mem_Ioc]; omega
    rw [hset, prod_insert hnot2, prod_insert hnot1]
    have hroots : evRoots (h + 1) = evRoots h ++ [(2 * h + 1) ^ 2] := by simp [evRoots, List.range_succ]
    rw [hroots, prodSubVal_append]; simp only [psVal, List.foldr_cons, List.foldr_nil, mul_one]
    have hdiff : 4 * (m - h) * (m + h + 1) = (2 * m + 1) ^ 2 - (2 * h + 1) ^ 2 := by
      set a := m - h; have hsub : m = a + h := by omega
      have : 4 * a * (m + h + 1) + (2 * h + 1) ^ 2 = (2 * m + 1) ^ 2 := by rw [hsub]; ring
      omega
    have hpow : 2 ^ (2 * (h + 1)) = 4 * 2 ^ (2 * h) := by rw [show 2 * (h + 1) = 2 * h + 2 by omega, pow_add]; ring
    rw [hpow]
    calc 4 * 2 ^ (2 * h) * ((m - h) * ((m + h + 1) * ∏ i ∈ Ioc (m - h) (m + h), i))
        = (2 ^ (2 * h) * ∏ i ∈ Ioc (m - h) (m + h), i) * (4 * (m - h) * (m + h + 1)) := by ring
      _ = psVal (evRoots h) ((2 * m + 1) ^ 2) * ((2 * m + 1) ^ 2 - (2 * h + 1) ^ 2) := by rw [ih m (by omega), hdiff]

private lemma prodInterval_even_eq (x h : Nat) :
    2 ^ (2 * h) * pI x (2 * h) = psVal (evRoots h) ((2 * x + 2 * h + 1) ^ 2) := by
  have h1 := prodInterval_even_aux h (x + h) (by omega)
  rw [show x + h - h = x by omega, show x + h + h = x + 2 * h by omega,
      show 2 * (x + h) + 1 = 2 * x + 2 * h + 1 by omega] at h1
  exact h1

private lemma evenRoots_le {h t : Nat} (ht : 2 * h <= t) : ∀ a ∈ evRoots h, a <= t ^ 2 := by
  intro a ha; simp only [evRoots, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨i, hi, rfl⟩; exact pl (by omega) 2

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

private lemma dvd_even_w_of_check {U_p Qw : NPoly} {h a2 modFin : Nat} (hm : 1 <= modFin)
    (hLin : NPoly.eqB (NPoly.cmpLin U_p 1 8) (NPoly.scale (2 ^ a2) Qw) = true)
    (hMod : (List.range (2 * modFin)).all (fun r =>
      let w := (r * (r + (2 * h + 1)) / 2 + h * (h + 1) / 2) % modFin
      Nat.beq (evLMod Qw.pos w modFin % modFin) (evLMod Qw.neg w modFin % modFin)) = true)
    {x : Nat} (hUge : evalL U_p.neg ((2 * x + 2 * h + 1) ^ 2) <= evalL U_p.pos ((2 * x + 2 * h + 1) ^ 2)) :
    2 ^ a2 * modFin ∣ U_p.eval ((2 * x + 2 * h + 1) ^ 2) := by
  set w := x * (x + (2 * h + 1)) / 2 + h * (h + 1) / 2
  have hs : (2 * x + 2 * h + 1) ^ 2 = 1 + 8 * w := even_sq_eq_1_add_8w x h
  have heq := NPoly.eqB_sound hLin w
  simp only [NPoly.cmpLin, NPoly.scale, evalL_compLinearL, evalL_scaleL] at heq; rw [← hs] at heq
  have hQge : evalL Qw.neg w <= evalL Qw.pos w := lml (k := 2 ^ a2) (by omega) (pp (by decide))
  have hUeq : U_p.eval ((2 * x + 2 * h + 1) ^ 2) = 2 ^ a2 * (evalL Qw.pos w - evalL Qw.neg w) := by
    dsimp [NPoly.eval]
    have h1 : 2 ^ a2 * (evalL Qw.pos w - evalL Qw.neg w) + 2 ^ a2 * evalL Qw.neg w =
        2 ^ a2 * evalL Qw.pos w := by rw [← Nat.mul_add, Nat.sub_add_cancel hQge]
    omega
  rw [hUeq]; refine mul_dvd_mul_left (2 ^ a2) (dvd_sub_of_mod_eq hQge ?_)
  rw [evalL_mod, evalL_mod, half_w_mod x h modFin]; rw [List.all_eq_true] at hMod
  exact (beqT _ _).mp (hMod (x % (2 * modFin)) (List.mem_range.mpr (Nat.mod_lt x (by omega))))

private lemma dvd_t_poly_of_check {U_p : NPoly} {a_t b_t g : Nat} (hg : 1 <= g)
    (hMod : (List.range g).all (fun r =>
      let t := a_t * r + b_t; let s := (t * t) % g
      Nat.beq ((t * evLMod U_p.pos s g) % g) ((t * evLMod U_p.neg s g) % g)) = true)
    {x : Nat} (hUge : evalL U_p.neg ((a_t * x + b_t) ^ 2) <= evalL U_p.pos ((a_t * x + b_t) ^ 2)) :
    g ∣ (a_t * x + b_t) * U_p.eval ((a_t * x + b_t) ^ 2) := by
  set t := a_t * x + b_t
  have hmul_sub : t * U_p.eval (t ^ 2) = t * evalL U_p.pos (t ^ 2) - t * evalL U_p.neg (t ^ 2) := by
    dsimp [NPoly.eval]; rw [Nat.mul_sub_left_distrib]
  rw [hmul_sub]; refine dvd_sub_of_mod_eq (ml t hUge) ?_
  set r := x % g
  have ht_mod : t % g = (a_t * r + b_t) % g := by
    dsimp [t, r]; rw [Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hs_mod : (t ^ 2) % g = ((a_t * r + b_t) * (a_t * r + b_t)) % g := by
    rw [sq, Nat.mul_mod, ht_mod, ← Nat.mul_mod]
  have hstep : ∀ cs, (t * evalL cs (t ^ 2)) % g =
      ((a_t * r + b_t) * evLMod cs (((a_t * r + b_t) * (a_t * r + b_t)) % g) g) % g := fun cs => by
    rw [Nat.mul_mod, ht_mod, evalL_mod, hs_mod, ← Nat.mul_mod]
  rw [hstep U_p.pos, hstep U_p.neg]; rw [List.all_eq_true] at hMod
  exact (beqT _ _).mp (hMod r (List.mem_range.mpr (Nat.mod_lt x (by omega))))

private lemma ratio_strict_anti_of_step {f g : Nat -> Nat} {x0 : Nat}
    (hf : ∀ x, x0 <= x -> 0 < f x) (hstep : ∀ x, x0 <= x -> f x * g (x + 1) < f (x + 1) * g x)
    {n m : Nat} (hn : x0 <= n) (hnm : n < m) : f n * g m < f m * g n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  induction d with
  | zero => exact hstep n hn
  | succ d ih =>
    have h1 : f n * g (n + d + 1) < f (n + d + 1) * g n := ih (by omega)
    have h2 : f (n + d + 1) * g (n + d + 2) < f (n + d + 2) * g (n + d + 1) := hstep (n + d + 1) (by omega)
    refine Nat.lt_of_mul_lt_mul_left (a := f (n + d + 1)) ?_
    calc f (n + d + 1) * (f n * g (n + d + 2)) = f n * (f (n + d + 1) * g (n + d + 2)) := by ring
      _ < f n * (f (n + d + 2) * g (n + d + 1)) := mlt h2 (hf n hn)
      _ = f (n + d + 2) * (f n * g (n + d + 1)) := by ring
      _ < f (n + d + 2) * (f (n + d + 1) * g n) := mlt h1 (hf _ (by omega))
      _ = f (n + d + 1) * (f (n + d + 2) * g n) := by ring

private lemma pow_add_mul_sub_le (c d t : Nat) (h : c * d <= t) : (t + c) ^ d * (t - c * d) <= t ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hcd : c * d <= t := by nlinarith
    have ih' := ih hcd
    have hstep : (t + c) * (t - c * (d + 1)) <= t * (t - c * d) := by
      set u := t - c * (d + 1); have h1 : t = u + c * (d + 1) := by omega
      have hcd1 : c * (d + 1) = c * d + c := by ring
      have h2 : t - c * d = u + c := by omega
      rw [h2]; have : (t + c) * u + c * c * (d + 1) = t * (u + c) := by rw [h1]; ring
      omega
    calc (t + c) ^ (d + 1) * (t - c * (d + 1))
        = (t + c) ^ d * ((t + c) * (t - c * (d + 1))) := by rw [pow_succ]; ring
      _ <= (t + c) ^ d * (t * (t - c * d)) := ml _ hstep
      _ = t * ((t + c) ^ d * (t - c * d)) := by ring
      _ <= t * t ^ (d + 1) := ml t ih'
      _ = t ^ (d + 2) := by ring

private lemma runge_gap_exists_d2 {g x0 m n A B : Nat} {Y U E : Nat -> Nat}
    (hB : 1 <= B) (hBA : B < A) (hn : x0 <= n)
    (hYpos : ∀ x, 0 < Y x) (hYmono : ∀ a b, Y a < Y b -> a < b)
    (hId : ∀ x, x0 <= x -> Y x + E x = (U x) ^ 2)
    (hRatio : ∀ x, x0 <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, x0 <= x -> g ∣ U x)
    (hEq : B ^ 2 * Y m = A ^ 2 * Y n) :
    n < m ∧ B ^ 2 * E m < A ^ 2 * E n ∧ ∃ h, 1 <= h ∧ B * U m + g * h = A * U n := by
  have hAd : 0 < A ^ 2 := pp (by omega)
  have hBA_pow : B ^ 2 < A ^ 2 := Nat.pow_lt_pow_left hBA (by decide)
  have hYnYm : Y n < Y m := Nat.lt_of_mul_lt_mul_left (a := B ^ 2) (by rw [hEq]; exact Nat.mul_lt_mul_of_pos_right hBA_pow (hYpos n))
  have hnm : n < m := hYmono n m hYnYm
  have hm : x0 <= m := Nat.le_trans hn (Nat.le_of_lt hnm)
  have hAnti := ratio_strict_anti_of_step (fun x _ => hYpos x) hRatio hn hnm
  have hBE_lt_AE : B ^ 2 * E m < A ^ 2 * E n := by
    have h1 : A ^ 2 * Y n * E m < A ^ 2 * Y m * E n := by simpa [Nat.mul_assoc] using mlt hAnti hAd
    rw [← hEq] at h1
    exact Nat.lt_of_mul_lt_mul_left (a := Y m) (by linarith)
  have hBU_lt_AU : B * U m < A * U n := by
    have hpow : (B * U m) ^ 2 < (A * U n) ^ 2 := by
      rw [mul_pow, mul_pow, ← hId m hm, ← hId n hn, Nat.mul_add, Nat.mul_add, hEq]
      exact Nat.add_lt_add_left hBE_lt_AE _
    by_contra hge; have := pl (show A * U n <= B * U m by omega) 2; omega
  obtain ⟨un, hun⟩ := hDiv n hn; obtain ⟨um, hum⟩ := hDiv m hm
  have hltq : B * um < A * un := Nat.lt_of_mul_lt_mul_left (a := g) (by
    calc g * (B * um) = B * (g * um) := by ring
      _ = B * U m := by rw [← hum]
      _ < A * U n := hBU_lt_AU
      _ = A * (g * un) := by rw [hun]
      _ = g * (A * un) := by ring)
  refine ⟨hnm, hBE_lt_AE, A * un - B * um, by omega, ?_⟩
  rw [hun, hum]
  have hsub : B * um + (A * un - B * um) = A * un := by omega
  calc B * (g * um) + g * (A * un - B * um) = g * (B * um + (A * un - B * um)) := by ring
    _ = g * (A * un) := by rw [hsub]
    _ = A * (g * un) := by ring

private lemma d2_trap_of_bound {g A U E : Nat} (hA : 2 <= A) (hU : 200 * g <= U)
    (h : 400 * A * E <= 799 * g * U) :
    (A * U - g) ^ 2 + A ^ 2 * E <= (A * U) ^ 2 := by
  have hle : g <= A * U := le_trans (by omega : g <= 200 * g) (le_trans hU (Nat.le_mul_of_pos_left U (by omega)))
  set q := A * U - g; have hq : A * U = q + g := by omega
  have h1 : 400 * (A ^ 2 * E) <= 799 * (g * (A * U)) := by have := ml A h; linarith
  have h2 : 400 * g ^ 2 <= g * (A * U) := by
    calc 400 * g ^ 2 = g * (2 * (200 * g)) := by ring
      _ <= g * (A * U) := ml g (Nat.mul_le_mul hA hU)
  have h4 : A ^ 2 * E + g ^ 2 <= 2 * g * (A * U) := lml (k := 400) (by linarith) (by decide)
  rw [hq] at h4 ⊢
  have : (q + g) ^ 2 + g ^ 2 = q ^ 2 + 2 * g * (q + g) := by ring
  omega

private lemma runge_overshoot_d2 {g x0 m n A B : Nat} {Y U E : Nat -> Nat}
    (hB : 1 <= B) (hBA : B < A) (hn : x0 <= n)
    (hYpos : ∀ x, 0 < Y x) (hYmono : ∀ a b, Y a < Y b -> a < b)
    (hId : ∀ x, x0 <= x -> Y x + E x = (U x) ^ 2)
    (hEpos : ∀ x, x0 <= x -> 0 < E x)
    (hRatio : ∀ x, x0 <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, x0 <= x -> g ∣ U x)
    (hTrap : (A * U n - g) ^ 2 + A ^ 2 * E n <= (A * U n) ^ 2)
    (hEq : B ^ 2 * Y m = A ^ 2 * Y n) : False := by
  obtain ⟨hnm, _, h, hh, hgap⟩ := runge_gap_exists_d2 hB hBA hn hYpos hYmono hId hRatio hDiv hEq
  have hm : x0 <= m := Nat.le_trans hn (Nat.le_of_lt hnm)
  have hBU_le : B * U m <= A * U n - g := by have : g <= g * h := Nat.le_mul_of_pos_right g (by omega); omega
  have h1 : A ^ 2 * Y n < (A * U n - g) ^ 2 := by
    have hYm_lt : Y m < (U m) ^ 2 := by have := hId m hm; have := hEpos m hm; omega
    calc A ^ 2 * Y n = B ^ 2 * Y m := hEq.symm
      _ < B ^ 2 * (U m) ^ 2 := mlt hYm_lt (pp (by omega))
      _ = (B * U m) ^ 2 := (mul_pow B (U m) 2).symm
      _ <= (A * U n - g) ^ 2 := pl hBU_le 2
  have hIdn : A ^ 2 * Y n + A ^ 2 * E n = (A * U n) ^ 2 := by rw [← Nat.mul_add, hId n hn, mul_pow]
  omega

private lemma pow_le_cancel {x y k : Nat} (hk : 1 <= k) (h : x ^ k <= y ^ k) : x <= y := by
  by_contra hgt; have := Nat.pow_lt_pow_left (show y < x by omega) (by omega : k ≠ 0); omega

private lemma band_ratio_pow_le {k C1 C2 yN yD Dd a1 a2 t1 t2 Y1 Y2 : Nat}
    (hk : 1 <= k) (hpos : 0 < C2 * yD * Dd) (hEq : C2 * Y2 = C1 * Y1)
    (hA : C2 * yD * a1 ^ k <= C1 * yN * a2 ^ k)
    (hlo : yN * Dd * t1 ^ k <= yD * Y1) (hhi : Y2 <= Dd * t2 ^ k) :
    a1 * t1 <= a2 * t2 := by
  refine pow_le_cancel hk (lml ?_ hpos); rw [mul_pow, mul_pow]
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

private lemma band_frac_b {A B g D cE0 rLo rHi rD cD uLo uD eLo eD dU dE gap h tn Un En Em : Nat}
    (hA : 1 <= A) (_hg : 1 <= g) (_hD : 1 <= D) (_hrDen : 1 <= rD) (hrHi : rHi < rD) (hrLo : rLo <= rHi)
    (hcDen : 2 <= cD) (_huLo : 1 <= uLo) (_heDen : 1 <= eD) (htp : 0 < tn) (hdeg2 : dU = dE + gap)
    (hid2 : 2 * (g * h) * A * Un + B ^ 2 * Em = A ^ 2 * En + (g * h) ^ 2)
    (hr1 : rLo * (A ^ 2 * En) <= rD * (B ^ 2 * Em)) (hr2 : rD * (B ^ 2 * Em) <= rHi * (A ^ 2 * En))
    (hcc : cD * (g * h) <= A * Un)
    (hUlo : uLo * tn ^ dU <= uD * Un) (hUhi : Un <= D * tn ^ dU)
    (hElo : eLo * tn ^ dE <= eD * En) (hEhi : En <= cE0 * tn ^ dE) :
    (rD - rHi) * A * eLo <= (2 * rD * g * eD * D) * (h * tn ^ gap) ∧
    ((2 * cD - 1) * rD * g * uLo) * (h * tn ^ gap) <= cD * (rD - rLo) * A * cE0 * uD := by
  set c := g * h; have htnE : 0 < tn ^ dE := pp htp
  constructor
  · have hmain : (rD - rHi) * (A ^ 2 * En) <= rD * (2 * c * A * Un) := by
      have hr : (rD - rHi) * (A ^ 2 * En) + rHi * (A ^ 2 * En) = rD * (A ^ 2 * En) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hm := congrArg (rD * ·) hid2
      have : rD * (2 * c * A * Un + B ^ 2 * Em) = rD * (2 * c * A * Un) + rD * (B ^ 2 * Em) := by ring
      have : rD * (A ^ 2 * En + c ^ 2) = rD * (A ^ 2 * En) + rD * c ^ 2 := by ring
      omega
    refine lml ?_ (mpos hA htnE)
    calc (A * tn ^ dE) * ((rD - rHi) * A * eLo)
        = (rD - rHi) * A ^ 2 * (eLo * tn ^ dE) := by ring
      _ <= (rD - rHi) * A ^ 2 * (eD * En) := ml _ hElo
      _ = eD * ((rD - rHi) * (A ^ 2 * En)) := by ring
      _ <= eD * (rD * (2 * c * A * Un)) := ml _ hmain
      _ <= eD * (rD * (2 * c * A * (D * tn ^ dU))) := ml _ (ml _ (ml _ hUhi))
      _ = (A * tn ^ dE) * ((2 * rD * g * eD * D) * (h * tn ^ gap)) := by rw [hdeg2, pow_add]; dsimp [c]; ring
  · have hmain : (2 * cD - 1) * rD * (c * A * Un) <= cD * (rD - rLo) * (A ^ 2 * En) := by
      have hr : (rD - rLo) * (A ^ 2 * En) + rLo * (A ^ 2 * En) = rD * (A ^ 2 * En) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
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
    refine lml ?_ (mpos hA htnE)
    calc (A * tn ^ dE) * (((2 * cD - 1) * rD * g * uLo) * (h * tn ^ gap))
        = (2 * cD - 1) * rD * c * A * (uLo * tn ^ dU) := by rw [hdeg2, pow_add]; dsimp [c]; ring
      _ <= (2 * cD - 1) * rD * c * A * (uD * Un) := ml _ hUlo
      _ = uD * ((2 * cD - 1) * rD * (c * A * Un)) := by ring
      _ <= uD * (cD * (rD - rLo) * (A ^ 2 * En)) := ml _ hmain
      _ <= uD * (cD * (rD - rLo) * (A ^ 2 * (cE0 * tn ^ dE))) := ml _ (ml _ (ml _ hEhi))
      _ = (A * tn ^ dE) * (cD * (rD - rLo) * A * cE0 * uD) := by ring

private def monoPoly (kp km cE0 cE1 dsub : Nat) : NPoly :=
  NPoly.sub
    (NPoly.mul (NPoly.mul ⟨[kp, 1], []⟩ ⟨[0, 0, cE0], [cE1]⟩) ⟨[0, 1], [dsub]⟩)
    (NPoly.mul ⟨[0, cE0], [km * cE0]⟩ ⟨[0, 0, 0, 1], []⟩)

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

private lemma monoPoly_pos_sound {kp km cE0 cE1 dsub t0 t : Nat}
    (hpos : NPoly.posB (NPoly.cmpSh (monoPoly kp km cE0 cE1 dsub) t0) = true)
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
  NPoly.nonnegB (NPoly.cmpSh (NPoly.sub (NPoly.scale den P) (NPoly.mono num deg)) s0)
private def npHiB (P : NPoly) (c deg s0 : Nat) : Bool :=
  NPoly.nonnegB (NPoly.cmpSh (NPoly.sub (NPoly.mono c deg) P) s0)
private def npTwoLoB (P : NPoly) (c0 c1 deg s0 : Nat) : Bool :=
  NPoly.nonnegB (NPoly.cmpSh (NPoly.sub P (NPoly.sub (NPoly.mono c0 deg) (NPoly.mono c1 (deg - 1)))) s0)
private def trap2B (g uNum uDen D cE0 C_A tpow : Nat) : Bool :=
  Nat.ble (200 * g * uDen) (uNum * D * tpow) && Nat.ble (400 * uDen * cE0) (799 * g * uNum * D * C_A)

private lemma np_lo_ok {P : NPoly} {uDen uNum deg s0 s : Nat}
    (huDen : 1 <= uDen) (hcert : npLoB P uDen uNum deg s0 = true) (hs : s0 <= s) :
    evalL P.neg s <= evalL P.pos s ∧ uNum * s ^ deg <= uDen * P.eval s := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.scale, NPoly.mono, evalL_addL, evalL_scaleL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have hcm : s ^ deg * uNum = uNum * s ^ deg := mul_comm _ _
  have hge : evalL P.neg s <= evalL P.pos s := lml (k := uDen) (by omega) (by omega)
  refine ⟨hge, ?_⟩; dsimp [NPoly.eval]
  have hsub : uDen * (evalL P.pos s - evalL P.neg s) + uDen * evalL P.neg s = uDen * evalL P.pos s := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hge]
  omega

private lemma np_hi_ok {P : NPoly} {cHi deg s0 s : Nat}
    (hcert : npHiB P cHi deg s0 = true) (hs : s0 <= s) : P.eval s <= cHi * s ^ deg := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.mono, evalL_addL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero, zero_add] at hle
  have hcm : s ^ deg * cHi = cHi * s ^ deg := mul_comm _ _; dsimp [NPoly.eval]; omega

private lemma np_2lo_ok {P : NPoly} {cE0 cE1 degE s0 s : Nat}
    (hge : evalL P.neg s <= evalL P.pos s) (hcert : npTwoLoB P cE0 cE1 degE s0 = true) (hs : s0 <= s) :
    cE0 * s ^ degE <= P.eval s + cE1 * s ^ (degE - 1) := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.mono, evalL_addL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have h1 : s ^ degE * cE0 = cE0 * s ^ degE := mul_comm _ _
  have h2 : s ^ (degE - 1) * cE1 = cE1 * s ^ (degE - 1) := mul_comm _ _; dsimp [NPoly.eval]; omega

private lemma ps_lo_ok {roots : List Nat} {yDen yNum h s0 s : Nat}
    (hroots : ∀ a ∈ roots, a <= s) (hcert : npLoB (NPoly.prodSub roots) yDen yNum h s0 = true) (hs : s0 <= s) :
    yNum * s ^ h <= yDen * psVal roots s := by
  have hle := NPoly.nonnegB_shift_sound hcert hs
  simp only [NPoly.sub, NPoly.scale, NPoly.mono, evalL_addL, evalL_scaleL, evalL_shiftL, evalL_cons, evalL_nil, mul_zero, add_zero] at hle
  have hps := congrArg (yDen * ·) (prodSub_add_eval roots hroots)
  have h1 : yDen * (psVal roots s + evalL (NPoly.prodSub roots).neg s) =
      yDen * psVal roots s + yDen * evalL (NPoly.prodSub roots).neg s := by ring
  have h2 : s ^ h * yNum = yNum * s ^ h := mul_comm _ _; omega

private lemma gen_ratio_step {st kp km e_t cE0 cE1 t0 tx Y0 Y1 E0 E1 : Nat}
    (hY0 : 0 < Y0) (hst : 1 <= st) (he : 2 <= e_t) (hkm : km <= tx)
    (hds : st * e_t + 1 <= t0) (htx : t0 <= tx) (hcE : cE1 <= cE0 * t0 ^ 2)
    (hmono : NPoly.posB (NPoly.cmpSh (monoPoly kp km cE0 cE1 (st * e_t)) t0) = true)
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

private lemma even_Y_lo {D h yNum yDen s0 x : Nat}
    (hYloB : npLoB (NPoly.prodSub (evRoots h)) yDen yNum h s0 = true)
    (hsx : s0 <= (2 * x + 2 * h + 1) ^ 2) :
    yNum * D ^ 2 * (2 * x + 2 * h + 1) ^ (2 * h) <= yDen * (D ^ 2 * 2 ^ (2 * h) * pI x (2 * h)) := by
  have h1 := ml (D ^ 2) (ps_lo_ok (evenRoots_le (t := 2 * x + 2 * h + 1) (by omega)) hYloB hsx)
  have hpe : D ^ 2 * 2 ^ (2 * h) * pI x (2 * h) = D ^ 2 * psVal (evRoots h) ((2 * x + 2 * h + 1) ^ 2) := by
    rw [mul_assoc, prodInterval_even_eq]
  rw [hpe, pow_mul]; linarith

private lemma even_Y_hi (D h x : Nat) :
    D ^ 2 * 2 ^ (2 * h) * pI x (2 * h) <= D ^ 2 * (2 * x + 2 * h + 1) ^ (2 * h) := by
  have hpe : D ^ 2 * 2 ^ (2 * h) * pI x (2 * h) = D ^ 2 * psVal (evRoots h) ((2 * x + 2 * h + 1) ^ 2) := by
    rw [mul_assoc, prodInterval_even_eq]
  have hle := prodSubVal_le_pow (evRoots h) ((2 * x + 2 * h + 1) ^ 2)
  rw [show (evRoots h).length = h by simp [evRoots]] at hle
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

private lemma d2_frac_b {k A B g D cE0 degUt degEt gap N_lo DEN ADEN yNum uLo eLo alphaLo alphaHi rLo rHi cDen m n : Nat}
    {Y U E : Nat -> Nat} {scaleY : Nat}
    (hk : 1 <= k) (hB : 1 <= B) (hBA : B < A) (hg : 1 <= g) (hD : 1 <= D) (_hcE0 : 1 <= cE0)
    (hDEN : 1 <= DEN) (hADEN : 1 <= ADEN) (_hyNum : 1 <= yNum) (huLo : 1 <= uLo) (_heLo : 1 <= eLo)
    (hrHi : rHi < DEN) (hrLo : rLo <= rHi) (hcDen : 2 <= cDen) (hdeg : degUt = degEt + gap)
    (hScaleY : ∀ x, Y x = scaleY * pI x k) (hSY : 0 < scaleY)
    (hId : ∀ x, N_lo <= x -> Y x + E x = (U x) ^ 2)
    (hRatio : ∀ x, N_lo <= x -> Y x * E (x + 1) < Y (x + 1) * E x)
    (hDiv : ∀ x, N_lo <= x -> g ∣ U x)
    (hYlo : ∀ x, N_lo <= x -> yNum * D ^ 2 * (2 * x + k + 1) ^ k <= DEN * Y x)
    (hYhi : ∀ x, N_lo <= x -> Y x <= D ^ 2 * (2 * x + k + 1) ^ k)
    (hUlo : ∀ x, N_lo <= x -> uLo * (2 * x + k + 1) ^ degUt <= DEN * U x)
    (hUhi : ∀ x, N_lo <= x -> U x <= D * (2 * x + k + 1) ^ degUt)
    (hElo : ∀ x, N_lo <= x -> eLo * (2 * x + k + 1) ^ degEt <= DEN * E x)
    (hEhi : ∀ x, N_lo <= x -> E x <= cE0 * (2 * x + k + 1) ^ degEt)
    (hALo : B ^ 2 * DEN * alphaLo ^ k <= A ^ 2 * yNum * ADEN ^ k)
    (hAHi : A ^ 2 * DEN * ADEN ^ k <= B ^ 2 * yNum * alphaHi ^ k)
    (hRLo : rLo * A ^ 2 * cE0 * DEN * ADEN ^ degEt <= DEN * B ^ 2 * eLo * alphaLo ^ degEt)
    (hRHi : DEN * B ^ 2 * cE0 * DEN * alphaHi ^ degEt <= rHi * A ^ 2 * eLo * ADEN ^ degEt)
    (hCb : cDen * cE0 * DEN ^ 2 <= uLo ^ 2 * (2 * N_lo + k + 1) ^ (2 * degUt - degEt))
    (hn1 : N_lo <= n) (hEqP : B ^ 2 * pI m k = A ^ 2 * pI n k) :
    ∃ h, 1 <= h ∧ B * U m + g * h = A * U n ∧
      (DEN - rHi) * A * eLo <= (2 * DEN * g * DEN * D) * (h * (2 * n + k + 1) ^ gap) ∧
      ((2 * cDen - 1) * DEN * g * uLo) * (h * (2 * n + k + 1) ^ gap) <= cDen * (DEN - rLo) * A * cE0 * DEN := by
  have hYp : ∀ x, 0 < Y x := fun x => by rw [hScaleY]; exact mpos hSY (pIps x k)
  have hYm : ∀ a b, Y a < Y b -> a < b := fun a b hab => by
    rw [hScaleY, hScaleY] at hab; exact (pIsm hk).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hab)
  have hEqY : B ^ 2 * Y m = A ^ 2 * Y n := by
    rw [hScaleY, hScaleY]
    calc B ^ 2 * (scaleY * pI m k) = scaleY * (B ^ 2 * pI m k) := by ring
      _ = scaleY * (A ^ 2 * pI n k) := by rw [hEqP]
      _ = A ^ 2 * (scaleY * pI n k) := by ring
  obtain ⟨hnm, _, h, hh1, hgq⟩ := runge_gap_exists_d2 hB hBA hn1 hYp hYm hId hRatio hDiv hEqY
  have hm1 : N_lo <= m := by omega
  set tn := 2 * n + k + 1; set tm := 2 * m + k + 1; set tlo := 2 * N_lo + k + 1
  have htl : tlo <= tn := by omega
  have htp : 0 < tn := by omega
  have haHi : 0 < alphaHi := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.zero_pow (by omega), mul_zero] at hAHi
    have := mpos3 (pp (by omega : 0 < A) (n := 2)) hDEN (pp hADEN (n := k)); omega
  have hm1l : alphaLo * tn <= ADEN * tm :=
    band_ratio_pow_le hk (mpos3 (pp hB) hDEN (pp hD)) hEqY hALo (hYlo n hn1) (hYhi m hm1)
  have hm1h : ADEN * tm <= alphaHi * tn :=
    band_ratio_pow_le hk (mpos3 (pp (by omega : 0 < A)) hDEN (pp hD)) hEqY.symm hAHi (hYlo m hm1) (hYhi n hn1)
  have hr1 : rLo * (A ^ 2 * E n) <= DEN * (B ^ 2 * E m) :=
    band_rho_le (mpos hDEN (pp hADEN)) hRLo hm1l (hEhi n hn1) (hElo m hm1)
  have hr2 : DEN * (B ^ 2 * E m) <= rHi * (A ^ 2 * E n) :=
    band_rho_le (mpos hDEN (pp haHi)) hRHi hm1h (hEhi m hm1) (hElo n hn1)
  set c := g * h
  have hUp : 0 < U n := by
    have h1 : uLo * tn ^ degUt <= DEN * U n := hUlo n hn1
    have h2 : 0 < uLo * tn ^ degUt := mpos huLo (pp htp)
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega
  have hpq : (B * U m) ^ 2 + A ^ 2 * E n = (A * U n) ^ 2 + B ^ 2 * E m := by
    rw [mul_pow, mul_pow, ← hId m hm1, ← hId n hn1, Nat.mul_add, Nat.mul_add, hEqY]; omega
  have hcc : cDen * c <= A * U n := by
    have h_E_U : cDen * E n <= (U n) ^ 2 := by
      have hsd : degEt + (2 * degUt - degEt) = 2 * degUt := by omega
      have hpt : tn ^ (2 * degUt - degEt) * tn ^ degEt = tn ^ (2 * degUt) := by rw [← pow_add, add_comm, hsd]
      refine lml ?_ (pp hDEN (n := 2))
      calc DEN ^ 2 * (cDen * E n) <= DEN ^ 2 * (cDen * (cE0 * tn ^ degEt)) := ml _ (ml _ (hEhi n hn1))
        _ = (cDen * cE0 * DEN ^ 2) * tn ^ degEt := by ring
        _ <= (uLo ^ 2 * tlo ^ (2 * degUt - degEt)) * tn ^ degEt := mr _ hCb
        _ <= (uLo ^ 2 * tn ^ (2 * degUt - degEt)) * tn ^ degEt := mr _ (ml _ (pl htl _))
        _ = (uLo * tn ^ degUt) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm degUt 2, ← hpt]; ring
        _ <= (DEN * U n) ^ 2 := pl (hUlo n hn1) 2
        _ = DEN ^ 2 * (U n) ^ 2 := mul_pow _ _ _
    have hcU : c * (A * U n) <= A ^ 2 * E n := by
      have hsq : (B * U m) ^ 2 + 2 * c * (A * U n) = (A * U n) ^ 2 + c ^ 2 := by rw [← hgq]; ring
      have : 2 * c * (A * U n) = c * (A * U n) + c * (A * U n) := by ring
      have : c ^ 2 <= c * (A * U n) := by rw [sq]; exact ml c (by omega)
      omega
    refine lml ?_ (mpos (by omega : 0 < A) hUp)
    calc (A * U n) * (cDen * c) = cDen * (c * (A * U n)) := by ring
      _ <= cDen * (A ^ 2 * E n) := ml _ hcU
      _ = A ^ 2 * (cDen * E n) := by ring
      _ <= A ^ 2 * (U n) ^ 2 := ml _ h_E_U
      _ = (A * U n) * (A * U n) := by ring
  have hid2 : 2 * (g * h) * A * U n + B ^ 2 * E m = A ^ 2 * E n + (g * h) ^ 2 := by
    have hsq : (B * U m) ^ 2 + 2 * (g * h) * (A * U n) = (A * U n) ^ 2 + (g * h) ^ 2 := by rw [← hgq]; ring
    have : 2 * (g * h) * (A * U n) = 2 * (g * h) * A * U n := by ring
    omega
  obtain ⟨hfl, hfh⟩ := band_frac_b (by omega) hg hD hDEN hrHi hrLo hcDen huLo hDEN htp hdeg
    hid2 hr1 hr2 hcc (hUlo n hn1) (hUhi n hn1) (hElo n hn1) (hEhi n hn1)
  exact ⟨h, hh1, hgq, hfl, hfh⟩

private structure EvenSSpec where
  h : Nat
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

private def EvenSSpec.g (S : EvenSSpec) : Nat := 2 ^ S.a2 * S.modFin

private def EvenSSpec.cert (S : EvenSSpec) : Bool :=
  let s0 := S.t0 ^ 2
  Nat.ble 1 S.h && Nat.ble 1 S.D && Nat.ble 1 S.modFin &&
  Nat.ble 1 S.degU && Nat.ble 1 S.degE && Nat.ble 1 S.cE0 &&
  Nat.ble 1 S.uNum && Nat.ble 1 S.uDen && Nat.ble 1 S.C_A &&
  Nat.beq S.h (2 * S.degU) && Nat.beq S.degU (S.degE + 1) &&
  Nat.ble (2 * S.h + 1) S.t0 && Nat.ble (4 * S.degE + 1) S.t0 && Nat.ble S.cE1 (S.cE0 * s0) &&
  NPoly.eqB (NPoly.add (NPoly.scale (S.D ^ 2) (NPoly.prodSub (evRoots S.h))) S.E_p) (NPoly.pow S.U_p 2) &&
  NPoly.posB (NPoly.cmpSh S.E_p s0) && npHiB S.E_p S.cE0 S.degE s0 &&
  npTwoLoB S.E_p S.cE0 S.cE1 S.degE s0 && npLoB S.U_p S.uDen (S.uNum * S.D) S.degU s0 &&
  NPoly.posB (NPoly.cmpSh (monoPoly (2 * S.h + 1) (2 * S.h - 1) S.cE0 S.cE1 (4 * S.degE)) S.t0) &&
  NPoly.eqB (NPoly.cmpLin S.U_p 1 8) (NPoly.scale (2 ^ S.a2) S.Qw) &&
  (List.range (2 * S.modFin)).all (fun r =>
    let w := (r * (r + (2 * S.h + 1)) / 2 + S.h * (S.h + 1) / 2) % S.modFin
    Nat.beq (evLMod S.Qw.pos w S.modFin % S.modFin) (evLMod S.Qw.neg w S.modFin % S.modFin)) &&
  trap2B S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU))

private lemma evenS_core (S : EvenSSpec) (hc : S.cert = true) :
    let Y := fun x => S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)
    let U := fun x => S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    let E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    1 <= S.h ∧ 1 <= S.D ∧ 1 <= S.uDen ∧ 1 <= S.g ∧ 1 <= S.cE0 ∧ 2 * S.degU = 2 * S.degE + 2 ∧
    (∀ x, S.t0 <= 2 * x + 2 * S.h + 1 ->
      Y x + E x = (U x) ^ 2 ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ S.g ∣ U x ∧
      E x <= S.cE0 * (2 * x + 2 * S.h + 1) ^ (2 * S.degE) ∧
      S.uNum * S.D * (2 * x + 2 * S.h + 1) ^ (2 * S.degU) <= S.uDen * U x ∧
      evalL S.U_p.neg ((2 * x + 2 * S.h + 1) ^ 2) <= evalL S.U_p.pos ((2 * x + 2 * S.h + 1) ^ 2)) ∧
    trap2B S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU)) = true := by
  unfold EvenSSpec.cert at hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hD⟩, hmf⟩, hdegU⟩, hdegE⟩, hcE0⟩,
    huNum⟩, huDen⟩, hCA⟩, hhd⟩, hDR⟩, ht0h⟩, h4d⟩, hcE1⟩,
    hIdB⟩, hEpB⟩, hEhB⟩, hElB⟩, hUlB⟩, hMB⟩, hLinB⟩, hModB⟩, hTB⟩
  refine ⟨hh, hD, huDen, mpos (pp (by decide)) hmf, hcE0, by omega, ?_, hTB⟩
  intro x htx; set t := 2 * x + 2 * S.h + 1; set s := t ^ 2
  have hs0 : S.t0 ^ 2 <= s := pl htx 2
  have hEp := NPoly.posB_shift_sound hEpB hs0
  have hEge : evalL S.E_p.neg s <= evalL S.E_p.pos s := Nat.le_of_lt hEp
  have ⟨hUge, hUlo⟩ := np_lo_ok huDen hUlB hs0
  have hEhi := np_hi_ok hEhB hs0
  have hElo := np_2lo_ok hEge hElB hs0
  have hEh1 := np_hi_ok hEhB (pl (by omega : S.t0 <= 2 * (x + 1) + 2 * S.h + 1) 2)
  have hId : S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h) + S.E_p.eval s = (S.U_p.eval s) ^ 2 := by
    rw [mul_assoc, prodInterval_even_eq, show (2 * x + 2 * S.h + 1) ^ 2 = s from rfl]
    have hF := congrArg (S.D ^ 2 * ·) (prodSub_add_eval (evRoots S.h) (evenRoots_le (t := t) (by omega)))
    change S.D ^ 2 * (psVal (evRoots S.h) s + evalL (NPoly.prodSub (evRoots S.h)).neg s) =
      S.D ^ 2 * evalL (NPoly.prodSub (evRoots S.h)).pos s at hF
    have hUpow := NPoly.pow_add_eval 2 (show S.U_p.eval s + evalL S.U_p.neg s = evalL S.U_p.pos s from Nat.sub_add_cancel hUge)
    have hEeq : S.E_p.eval s + evalL S.E_p.neg s = evalL S.E_p.pos s := Nat.sub_add_cancel hEge
    have heq := NPoly.eqB_sound hIdB s
    simp only [NPoly.add, NPoly.scale, evalL_addL, evalL_scaleL] at heq; rw [Nat.mul_add] at hF; omega
  have hRt : (S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)) * S.E_p.eval ((2 * (x + 1) + 2 * S.h + 1) ^ 2) <
      (S.D ^ 2 * 2 ^ (2 * S.h) * pI (x + 1) (2 * S.h)) * S.E_p.eval s :=
    gen_ratio_step (st := 2) (kp := 2 * S.h + 1) (km := 2 * S.h - 1) (e_t := 2 * S.degE) (t0 := S.t0) (tx := t)
      (mpos (mpos (pp hD) (pp (by decide : 0 < 2))) (pIps x (2 * S.h)))
      (by decide) (by omega) (by dsimp [t]; omega) (by omega) htx hcE1
      (by simpa [show 2 * (2 * S.degE) = 4 * S.degE by ring] using hMB)
      (by simpa [← pow_mul, show 2 * (x + 1) + 2 * S.h + 1 = t + 2 by dsimp [t]; omega] using hEh1)
      (by simpa [s, ← pow_mul, show 2 * (S.degE - 1) = 2 * S.degE - 2 by omega] using hElo)
      (by have hps := congrArg (S.D ^ 2 * 2 ^ (2 * S.h) * 2 * ·) (pIsc x (2 * S.h))
          rw [show t - (2 * S.h - 1) = 2 * (x + 1) by dsimp [t]; omega,
              show 2 * S.h + 1 + t = 2 * (x + 2 * S.h + 1) by dsimp [t]; omega]; linarith)
  exact ⟨hId, Nat.sub_pos_of_lt hEp, hRt, dvd_even_w_of_check hmf hLinB hModB hUge,
    by simpa [s, ← pow_mul] using hEhi, by simpa [s, ← pow_mul] using hUlo, hUge⟩

private theorem EvenSSpec.runge_tail {S : EvenSSpec} (hc : S.cert = true) {A B m n : Nat}
    (hB : 1 <= B) (hBA : B < A) (ht0 : S.t0 <= 2 * n + 2 * S.h + 1)
    (hCA : S.C_A * A <= (2 * n + 2 * S.h + 1) ^ 2) :
    B ^ 2 * pI m (2 * S.h) ≠ A ^ 2 * pI n (2 * S.h) := by
  obtain ⟨hh, hD, huDen, hg1, hcE0, hdeg, hCore, hTB⟩ := evenS_core S hc
  unfold trap2B at hTB; simp only [Bool.and_eq_true, Nat.ble_eq] at hTB
  intro hEqP
  set Y := fun x => S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)
  set U := fun x => S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
  set E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
  have hSY : 0 < S.D ^ 2 * 2 ^ (2 * S.h) := mpos (pp hD) (pp (by decide))
  have hEqY : B ^ 2 * Y m = A ^ 2 * Y n := by
    dsimp [Y]
    calc B ^ 2 * (S.D ^ 2 * 2 ^ (2 * S.h) * pI m (2 * S.h))
        = (S.D ^ 2 * 2 ^ (2 * S.h)) * (B ^ 2 * pI m (2 * S.h)) := by ring
      _ = (S.D ^ 2 * 2 ^ (2 * S.h)) * (A ^ 2 * pI n (2 * S.h)) := by rw [hEqP]
      _ = A ^ 2 * (S.D ^ 2 * 2 ^ (2 * S.h) * pI n (2 * S.h)) := by ring
  obtain ⟨_, _, _, _, hEn, hUn, _⟩ := hCore n ht0
  set t := 2 * n + 2 * S.h + 1
  have hUlo : 200 * S.g <= U n := lml (by
    calc S.uDen * (200 * S.g) = 200 * S.g * S.uDen := by ring
      _ <= S.uNum * S.D * S.t0 ^ (2 * S.degU) := hTB.1
      _ <= S.uNum * S.D * t ^ (2 * S.degU) := ml _ (pl ht0 _)
      _ <= S.uDen * U n := hUn) huDen
  have hBnd : 400 * A * E n <= 799 * S.g * U n := lml (by
    calc S.uDen * (400 * A * E n) <= S.uDen * (400 * A * (S.cE0 * t ^ (2 * S.degE))) := ml _ (ml _ hEn)
      _ = (400 * S.uDen * S.cE0) * (A * t ^ (2 * S.degE)) := by ring
      _ <= (799 * S.g * S.uNum * S.D * S.C_A) * (A * t ^ (2 * S.degE)) := mr _ hTB.2
      _ = 799 * S.g * S.uNum * S.D * (S.C_A * A) * t ^ (2 * S.degE) := by ring
      _ <= 799 * S.g * S.uNum * S.D * t ^ 2 * t ^ (2 * S.degE) := mr _ (ml _ hCA)
      _ = 799 * S.g * (S.uNum * S.D * t ^ (2 * S.degU)) := by rw [hdeg, pow_add]; ring
      _ <= 799 * S.g * (S.uDen * U n) := ml _ hUn
      _ = S.uDen * (799 * S.g * U n) := by ring) huDen
  exact runge_overshoot_d2 hB hBA (le_refl n)
    (fun x => mpos hSY (pIps x (2 * S.h)))
    (fun a b hab => (pIsm (by omega)).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hab))
    (fun x hx => (hCore x (by omega)).1) (fun x hx => (hCore x (by omega)).2.1)
    (fun x hx => (hCore x (by omega)).2.2.1) (fun x hx => (hCore x (by omega)).2.2.2.1)
    (d2_trap_of_bound (by omega) hUlo hBnd) hEqY

private structure EvenOddHalfSpec where
  h : Nat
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

private def EvenOddHalfSpec.cert (S : EvenOddHalfSpec) : Bool :=
  let s0 := S.t0 ^ 2
  Nat.ble 1 S.h && Nat.ble 1 S.D && Nat.ble 1 S.g &&
  Nat.ble 1 S.degU && Nat.ble 1 S.degE && Nat.ble 1 S.cE0 &&
  Nat.ble 1 S.uNum && Nat.ble 1 S.uDen && Nat.ble 1 S.C_A &&
  Nat.beq (2 * S.degU + 1) (2 * S.degE + 1) &&
  Nat.ble (2 * S.h + 1) S.t0 && Nat.ble (4 * S.degE + 1) S.t0 && Nat.ble S.cE1 (S.cE0 * s0) &&
  NPoly.eqB (NPoly.add (NPoly.scale (S.D ^ 2) (NPoly.prodSub (evRoots S.h))) S.E_p) (NPoly.shift 1 (NPoly.pow S.U_p 2)) &&
  NPoly.posB (NPoly.cmpSh S.E_p s0) && npHiB S.E_p S.cE0 S.degE s0 &&
  npTwoLoB S.E_p S.cE0 S.cE1 S.degE s0 && npLoB S.U_p S.uDen (S.uNum * S.D) S.degU s0 &&
  NPoly.posB (NPoly.cmpSh (monoPoly (2 * S.h + 1) (2 * S.h - 1) S.cE0 S.cE1 (4 * S.degE)) S.t0) &&
  (List.range S.g).all (fun r =>
    let t := 2 * r + (2 * S.h + 1); let s := (t * t) % S.g
    Nat.beq ((t * evLMod S.U_p.pos s S.g) % S.g) ((t * evLMod S.U_p.neg s S.g) % S.g)) &&
  trap2B S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1))

private lemma evenOddHalf_core (S : EvenOddHalfSpec) (hc : S.cert = true) :
    let Y := fun x => S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)
    let U := fun x => (2 * x + 2 * S.h + 1) * S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    let E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
    1 <= S.h ∧ 1 <= S.D ∧ 1 <= S.uDen ∧ 1 <= S.g ∧ 1 <= S.cE0 ∧ 2 * S.degU + 1 = 2 * S.degE + 1 ∧
    (∀ x, S.t0 <= 2 * x + 2 * S.h + 1 ->
      Y x + E x = (U x) ^ 2 ∧ 0 < E x ∧ Y x * E (x + 1) < Y (x + 1) * E x ∧ S.g ∣ U x ∧
      E x <= S.cE0 * (2 * x + 2 * S.h + 1) ^ (2 * S.degE) ∧
      S.uNum * S.D * (2 * x + 2 * S.h + 1) ^ (2 * S.degU + 1) <= S.uDen * U x ∧
      evalL S.U_p.neg ((2 * x + 2 * S.h + 1) ^ 2) <= evalL S.U_p.pos ((2 * x + 2 * S.h + 1) ^ 2)) ∧
    trap2B S.g S.uNum S.uDen S.D S.cE0 S.C_A (S.t0 ^ (2 * S.degU + 1)) = true := by
  unfold EvenOddHalfSpec.cert at hc; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hD⟩, hg⟩, hdegU⟩, hdegE⟩, hcE0⟩,
    huNum⟩, huDen⟩, hCA⟩, hDR⟩, ht0h⟩, h4d⟩, hcE1⟩,
    hIdB⟩, hEpB⟩, hEhB⟩, hElB⟩, hUlB⟩, hMB⟩, hModB⟩, hTB⟩
  refine ⟨hh, hD, huDen, hg, hcE0, hDR, ?_, hTB⟩
  intro x htx; set t := 2 * x + 2 * S.h + 1; set s := t ^ 2
  have hs0 : S.t0 ^ 2 <= s := pl htx 2
  have hEp := NPoly.posB_shift_sound hEpB hs0
  have hEge : evalL S.E_p.neg s <= evalL S.E_p.pos s := Nat.le_of_lt hEp
  have ⟨hUge, hUlo⟩ := np_lo_ok huDen hUlB hs0
  have hEhi := np_hi_ok hEhB hs0
  have hElo := np_2lo_ok hEge hElB hs0
  have hEh1 := np_hi_ok hEhB (pl (by omega : S.t0 <= 2 * (x + 1) + 2 * S.h + 1) 2)
  have hId : S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h) + S.E_p.eval s = (t * S.U_p.eval s) ^ 2 := by
    rw [mul_assoc, prodInterval_even_eq, show (2 * x + 2 * S.h + 1) ^ 2 = s from rfl]
    have hF := congrArg (S.D ^ 2 * ·) (prodSub_add_eval (evRoots S.h) (evenRoots_le (t := t) (by omega)))
    change S.D ^ 2 * (psVal (evRoots S.h) s + evalL (NPoly.prodSub (evRoots S.h)).neg s) =
      S.D ^ 2 * evalL (NPoly.prodSub (evRoots S.h)).pos s at hF
    have hUpow := congrArg (s ^ 1 * ·) (NPoly.pow_add_eval 2 (show S.U_p.eval s + evalL S.U_p.neg s = evalL S.U_p.pos s from Nat.sub_add_cancel hUge))
    have hEeq : S.E_p.eval s + evalL S.E_p.neg s = evalL S.E_p.pos s := Nat.sub_add_cancel hEge
    have heq := NPoly.eqB_sound hIdB s
    simp only [NPoly.add, NPoly.scale, NPoly.shift, evalL_addL, evalL_scaleL, evalL_shiftL] at heq
    have htp : (t * S.U_p.eval s) ^ 2 = s ^ 1 * (S.U_p.eval s) ^ 2 := by dsimp [s]; ring
    rw [htp]; rw [Nat.mul_add] at hF hUpow; omega
  have hRt : (S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)) * S.E_p.eval ((2 * (x + 1) + 2 * S.h + 1) ^ 2) <
      (S.D ^ 2 * 2 ^ (2 * S.h) * pI (x + 1) (2 * S.h)) * S.E_p.eval s :=
    gen_ratio_step (st := 2) (kp := 2 * S.h + 1) (km := 2 * S.h - 1) (e_t := 2 * S.degE) (t0 := S.t0) (tx := t)
      (mpos (mpos (pp hD) (pp (by decide : 0 < 2))) (pIps x (2 * S.h)))
      (by decide) (by omega) (by dsimp [t]; omega) (by omega) htx hcE1
      (by simpa [show 2 * (2 * S.degE) = 4 * S.degE by ring] using hMB)
      (by simpa [← pow_mul, show 2 * (x + 1) + 2 * S.h + 1 = t + 2 by dsimp [t]; omega] using hEh1)
      (by simpa [s, ← pow_mul, show 2 * (S.degE - 1) = 2 * S.degE - 2 by omega] using hElo)
      (by have hps := congrArg (S.D ^ 2 * 2 ^ (2 * S.h) * 2 * ·) (pIsc x (2 * S.h))
          rw [show t - (2 * S.h - 1) = 2 * (x + 1) by dsimp [t]; omega,
              show 2 * S.h + 1 + t = 2 * (x + 2 * S.h + 1) by dsimp [t]; omega]; linarith)
  have hDiv : S.g ∣ t * S.U_p.eval s := by
    have := dvd_t_poly_of_check hg hModB (x := x) (by simpa [t, s, Nat.add_assoc] using hUge)
    simpa [t, s, Nat.add_assoc] using this
  exact ⟨hId, Nat.sub_pos_of_lt hEp, hRt, hDiv, by simpa [s, ← pow_mul] using hEhi, mul_t_lo hUlo, hUge⟩

private theorem EvenOddHalfSpec.runge_tail {S : EvenOddHalfSpec} (hc : S.cert = true) {A B m n : Nat}
    (hB : 1 <= B) (hBA : B < A) (ht0 : S.t0 <= 2 * n + 2 * S.h + 1)
    (hCA : S.C_A * A <= 2 * n + 2 * S.h + 1) :
    B ^ 2 * pI m (2 * S.h) ≠ A ^ 2 * pI n (2 * S.h) := by
  obtain ⟨hh, hD, huDen, hg1, hcE0, hdeg, hCore, hTB⟩ := evenOddHalf_core S hc
  unfold trap2B at hTB; simp only [Bool.and_eq_true, Nat.ble_eq] at hTB
  intro hEqP
  set Y := fun x => S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h)
  set U := fun x => (2 * x + 2 * S.h + 1) * S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
  set E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2)
  have hSY : 0 < S.D ^ 2 * 2 ^ (2 * S.h) := mpos (pp hD) (pp (by decide))
  have hEqY : B ^ 2 * Y m = A ^ 2 * Y n := by
    dsimp [Y]
    calc B ^ 2 * (S.D ^ 2 * 2 ^ (2 * S.h) * pI m (2 * S.h))
        = (S.D ^ 2 * 2 ^ (2 * S.h)) * (B ^ 2 * pI m (2 * S.h)) := by ring
      _ = (S.D ^ 2 * 2 ^ (2 * S.h)) * (A ^ 2 * pI n (2 * S.h)) := by rw [hEqP]
      _ = A ^ 2 * (S.D ^ 2 * 2 ^ (2 * S.h) * pI n (2 * S.h)) := by ring
  obtain ⟨_, _, _, _, hEn, hUn, _⟩ := hCore n ht0
  set t := 2 * n + 2 * S.h + 1
  have hUlo : 200 * S.g <= U n := lml (by
    calc S.uDen * (200 * S.g) = 200 * S.g * S.uDen := by ring
      _ <= S.uNum * S.D * S.t0 ^ (2 * S.degU + 1) := hTB.1
      _ <= S.uNum * S.D * t ^ (2 * S.degU + 1) := ml _ (pl ht0 _)
      _ <= S.uDen * U n := hUn) huDen
  have hBnd : 400 * A * E n <= 799 * S.g * U n := lml (by
    calc S.uDen * (400 * A * E n) <= S.uDen * (400 * A * (S.cE0 * t ^ (2 * S.degE))) := ml _ (ml _ hEn)
      _ = (400 * S.uDen * S.cE0) * (A * t ^ (2 * S.degE)) := by ring
      _ <= (799 * S.g * S.uNum * S.D * S.C_A) * (A * t ^ (2 * S.degE)) := mr _ hTB.2
      _ = 799 * S.g * S.uNum * S.D * (S.C_A * A) * t ^ (2 * S.degE) := by ring
      _ <= 799 * S.g * S.uNum * S.D * t * t ^ (2 * S.degE) := mr _ (ml _ hCA)
      _ = 799 * S.g * (S.uNum * S.D * t ^ (2 * S.degU + 1)) := by rw [hdeg, pow_succ]; ring
      _ <= 799 * S.g * (S.uDen * U n) := ml _ hUn
      _ = S.uDen * (799 * S.g * U n) := by ring) huDen
  exact runge_overshoot_d2 hB hBA (le_refl n)
    (fun x => mpos hSY (pIps x (2 * S.h)))
    (fun a b hab => (pIsm (by omega)).lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hab))
    (fun x hx => (hCore x (by omega)).1) (fun x hx => (hCore x (by omega)).2.1)
    (fun x hx => (hCore x (by omega)).2.2.1) (fun x hx => (hCore x (by omega)).2.2.2.1)
    (d2_trap_of_bound (by omega) hUlo hBnd) hEqY

private lemma poly_eval_mod {P : NPoly} {s M : Nat} (hM : 1 <= M)
    (hge : evalL P.neg s <= evalL P.pos s) :
    P.eval s % M = (M + evLMod P.pos (s % M) M % M - evLMod P.neg (s % M) M % M) % M := by
  have heq : P.eval s + evalL P.neg s = evalL P.pos s := Nat.sub_add_cancel hge
  have hm := congrArg (· % M) heq
  rw [Nat.add_mod, evalL_mod, evalL_mod] at hm
  set a := P.eval s % M; set b := evLMod P.neg (s % M) M % M; set c := evLMod P.pos (s % M) M % M
  have ha : a < M := Nat.mod_lt _ (by omega)
  have hb : b < M := Nat.mod_lt _ (by omega)
  have hc : c < M := Nat.mod_lt _ (by omega)
  have h1 : (a + b) % M = c := hm
  by_cases hbc : b <= c
  · have h2 : a = c - b := by
      by_cases hlt : a + b < M
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have h3 : a + b = (a + b - M) + M := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have : M + c - b = M + (c - b) := by omega
    rw [h2, this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h2 : a = M + c - b := by
      have hgeM : M <= a + b := by
        by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      have h3 : a + b = (a + b - M) + M := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

private lemma mod_gap_solve {A B g inv_g M u1 u2 h : Nat} (hM : 1 <= M)
    (hinv : (g * inv_g) % M = 1) (hgap : (B * u2 + g * h) % M = (A * u1) % M)
    (hu2 : u2 < M) :
    h % M = ((M * B + A * u1 - B * u2) * inv_g) % M := by
  have hle : B * u2 <= M * B := by rw [mul_comm M B]; exact ml B (by omega)
  have hsub : (M * B + A * u1 - B * u2) % M = (g * h) % M := by
    have h1 : (M * B + A * u1) % M = (M * B + (B * u2 + g * h)) % M := by
      rw [Nat.add_mod, hgap.symm, ← Nat.add_mod]
    have h2 : M * B + (B * u2 + g * h) = (M * B + g * h) + B * u2 := by ring
    have h3 : (M * B + A * u1 - B * u2 + B * u2) % M = ((M * B + g * h) + B * u2) % M := by
      rw [Nat.sub_add_cancel (by omega), h1, h2]
    set x := (M * B + A * u1 - B * u2) % M
    set y := (M * B + g * h) % M
    set z := B * u2 % M
    have hx : x < M := Nat.mod_lt _ (by omega); have hy : y < M := Nat.mod_lt _ (by omega); have hz : z < M := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.add_mod (M * B + g * h)] at h3
    have hxy : x = y := by
      by_cases h1 : x + z < M
      · by_cases h2 : y + z < M
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3; omega
        · have : y + z = (y + z - M) + M := by omega
          rw [Nat.mod_eq_of_lt h1, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · by_cases h2 : y + z < M
        · have : x + z = (x + z - M) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h3; omega
        · have h4 : x + z = (x + z - M) + M := by omega
          have h5 : y + z = (y + z - M) + M := by omega
          rw [h4, h5, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
    have hy2 : y = (g * h) % M := by dsimp [y]; rw [Nat.mul_add_mod]
    rw [← hy2]; exact hxy
  exact (calc ((M * B + A * u1 - B * u2) * inv_g) % M
      = (((M * B + A * u1 - B * u2) % M) * (inv_g % M)) % M := Nat.mul_mod _ _ _
    _ = (((g * h) % M) * (inv_g % M)) % M := by rw [hsub]
    _ = (g * h * inv_g) % M := (Nat.mul_mod _ _ _).symm
    _ = ((g * inv_g) * h) % M := by ring_nf
    _ = (((g * inv_g) % M) * (h % M)) % M := Nat.mul_mod _ _ _
    _ = (1 * (h % M)) % M := by rw [hinv]
    _ = h % M := by rw [one_mul, Nat.mod_mod]).symm

private def evUMod (isOddT : Bool) (U_p : NPoly) (k M r : Nat) : Nat :=
  let t := Nat.add (Nat.mul 2 r) (Nat.add k 1)
  let s := Nat.mod (Nat.mul t t) M
  let u0 := Nat.mod (Nat.sub (Nat.add M (Nat.mod (evLMod U_p.pos s M) M)) (Nat.mod (evLMod U_p.neg s M) M)) M
  match isOddT with
  | false => u0
  | true => Nat.mod (Nat.mul t u0) M

private def chkMod (isOddT : Bool) (U_p : NPoly) (k A B g M inv_g : Nat) (allowed : List Nat) : Bool :=
  Nat.ble 1 M && Nat.beq (Nat.mod (Nat.mul g inv_g) M) 1 &&
  (List.range M).all fun r1 =>
    let u1 := evUMod isOddT U_p k M r1
    (List.range M).all fun r2 =>
      let u2 := evUMod isOddT U_p k M r2
      let rh := Nat.mod (Nat.mul (Nat.sub (Nat.add (Nat.mul M B) (Nat.mul A u1)) (Nat.mul B u2)) inv_g) M
      allowed.any (Nat.beq · rh)

private lemma evalUMod_eq_evenS {U_p : NPoly} {k M x : Nat} (hM : 1 <= M)
    (hge : evalL U_p.neg ((2 * x + k + 1) ^ 2) <= evalL U_p.pos ((2 * x + k + 1) ^ 2)) :
    U_p.eval ((2 * x + k + 1) ^ 2) % M = evUMod false U_p k M (x % M) := by
  rw [poly_eval_mod hM hge]; unfold evUMod; dsimp only
  have hs : ((2 * x + k + 1) ^ 2) % M = ((2 * (x % M) + (k + 1)) * (2 * (x % M) + (k + 1))) % M := by
    have ht : (2 * x + k + 1) % M = (2 * (x % M) + (k + 1)) % M := by
      have : 2 * x + k + 1 = 2 * x + (k + 1) := by omega
      rw [this, Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [sq, Nat.mul_mod, ht, ← Nat.mul_mod]
  change (M + evLMod U_p.pos ((2 * x + k + 1) ^ 2 % M) M % M - evLMod U_p.neg ((2 * x + k + 1) ^ 2 % M) M % M) % M =
    (M + evLMod U_p.pos ((2 * (x % M) + (k + 1)) * (2 * (x % M) + (k + 1)) % M) M % M -
      evLMod U_p.neg ((2 * (x % M) + (k + 1)) * (2 * (x % M) + (k + 1)) % M) M % M) % M
  rw [hs]

private lemma evalUMod_eq_evenOddHalf {U_p : NPoly} {k M x : Nat} (hM : 1 <= M)
    (hge : evalL U_p.neg ((2 * x + k + 1) ^ 2) <= evalL U_p.pos ((2 * x + k + 1) ^ 2)) :
    ((2 * x + k + 1) * U_p.eval ((2 * x + k + 1) ^ 2)) % M = evUMod true U_p k M (x % M) := by
  have hu0 := evalUMod_eq_evenS hM hge
  have ht : (2 * x + k + 1) % M = (2 * (x % M) + (k + 1)) % M := by
    have : 2 * x + k + 1 = 2 * x + (k + 1) := by omega
    rw [this, Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hmod : evUMod false U_p k M (x % M) % M = evUMod false U_p k M (x % M) :=
    Nat.mod_eq_of_lt (by unfold evUMod; exact Nat.mod_lt _ (by omega))
  rw [Nat.mul_mod, ht, hu0, ← hmod, ← Nat.mul_mod]; rfl

private lemma mod_mem_pair {isOddT : Bool} {U_p : NPoly} {k A B g M inv_g n m h un um : Nat}
    {allowed : List Nat}
    (hok : chkMod isOddT U_p k A B g M inv_g allowed = true)
    (hun : un % M = evUMod isOddT U_p k M (n % M))
    (hum : um % M = evUMod isOddT U_p k M (m % M))
    (hgap : B * um + g * h = A * un) :
    h % M ∈ allowed := by
  unfold chkMod at hok; simp only [Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨⟨hM1b, hinvb⟩, hall⟩
  have hM : 1 <= M := (bleT 1 M).mp hM1b
  have hinv : (g * inv_g) % M = 1 := (beqT _ _).mp hinvb
  have h1 := hall (n % M) (List.mem_range.mpr (Nat.mod_lt n (by omega)))
  have h2 := h1 (m % M) (List.mem_range.mpr (Nat.mod_lt m (by omega)))
  have hgap_mod : (B * (um % M) + g * h) % M = (A * (un % M)) % M := by
    have hm := congrArg (· % M) hgap
    rw [Nat.add_mod, Nat.mul_mod B um, Nat.mul_mod A un] at hm
    rw [Nat.add_mod, Nat.mul_mod B (um % M), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_mod A (un % M), Nat.mod_mod]; simpa [Nat.add_mod] using hm
  rw [hum, hun] at hgap_mod
  have hu2_lt : evUMod isOddT U_p k M (m % M) < M := by
    unfold evUMod; cases isOddT <;> exact Nat.mod_lt _ (by omega)
  have hsol := mod_gap_solve hM hinv hgap_mod hu2_lt
  obtain ⟨r, hr, hreq⟩ := List.any_eq_true.mp h2
  have hre : r = ((M * B + A * evUMod isOddT U_p k M (n % M) - B * evUMod isOddT U_p k M (m % M)) * inv_g) % M :=
    (beqT _ _).mp hreq
  rw [hsol, ← hre]; exact hr

private def ceilDiv (a b : Nat) : Nat := Nat.div (Nat.add a (Nat.sub b 1)) b

private lemma ceilDiv_le {a b x : Nat} (hb : 1 <= b) (h : a <= b * x) : ceilDiv a b <= x := by
  change (a + (b - 1)) / b <= x; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega

private def chkNBrk (k a b lam_num lam_den : Nat) : Nat -> Nat -> Bool
  | _, 0 => true
  | nv, len + 1 =>
    match checkNoSolBracket k a b lam_num lam_den nv with
    | false => false
    | true => chkNBrk k a b lam_num lam_den (Nat.add nv 1) len

private lemma checkNBracketLoop_sound {k a b lam_num lam_den start len : Nat}
    (hok : chkNBrk k a b lam_num lam_den start len = true) :
    ∀ nv, start <= nv -> nv < start + len -> ∀ m, b * pI m k ≠ a * pI nv k := by
  induction len generalizing start with
  | zero => intro nv h1 h2; omega
  | succ len ih =>
    unfold chkNBrk at hok
    cases hc : checkNoSolBracket k a b lam_num lam_den start with
    | false => rw [hc] at hok; exact Bool.noConfusion hok
    | true =>
      rw [hc] at hok; intro nv h1 h2
      by_cases heq : nv = start
      · rw [heq]; exact checkNoSolBracket_sound hc
      · exact ih hok nv (by rw [nAdd]; omega) (by rw [nAdd]; omega)

private def chkLinStep (k a b N_lo N_hi K_lo K_hi lam_num lam_den h : Nat) : Bool :=
  let t_lo := ceilDiv K_lo h
  let t_hi := Nat.div K_hi h
  let bt := Nat.add k 1
  match Nat.ble bt t_hi with
  | false => true
  | true =>
    let n_lo := match Nat.ble t_lo bt with
      | true => N_lo
      | false =>
        let raw := ceilDiv (Nat.sub t_lo bt) 2
        match Nat.ble N_lo raw with | true => raw | false => N_lo
    let raw_hi := Nat.div (Nat.sub t_hi bt) 2
    let n_hi := match Nat.ble raw_hi (Nat.sub N_hi 1) with | true => raw_hi | false => Nat.sub N_hi 1
    match Nat.ble n_lo n_hi with
    | false => true
    | true => chkNBrk k a b lam_num lam_den n_lo (Nat.add (Nat.sub n_hi n_lo) 1)

private lemma checkHLinearStep_sound {k a b N_lo N_hi K_lo K_hi lam_num lam_den h n : Nat}
    (hh : 1 <= h) (hn1 : N_lo <= n) (hn2 : n < N_hi)
    (hK1 : K_lo <= h * (2 * n + k + 1)) (hK2 : h * (2 * n + k + 1) <= K_hi)
    (hok : chkLinStep k a b N_lo N_hi K_lo K_hi lam_num lam_den h = true) :
    ∀ m, b * pI m k ≠ a * pI n k := by
  unfold chkLinStep at hok; dsimp only at hok
  set t := 2 * n + k + 1; set bt := Nat.add k 1
  have htlo : ceilDiv K_lo h <= t := ceilDiv_le hh hK1
  have hthi : t <= Nat.div K_hi h := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hK2)
  rw [(bleT bt (Nat.div K_hi h)).mpr (by change k + 1 <= Nat.div K_hi h; omega)] at hok; dsimp only at hok
  set n_lo := match Nat.ble (ceilDiv K_lo h) bt with
    | true => N_lo
    | false => let raw := ceilDiv (Nat.sub (ceilDiv K_lo h) bt) 2; match Nat.ble N_lo raw with | true => raw | false => N_lo
  set raw_hi := Nat.div (Nat.sub (Nat.div K_hi h) bt) 2
  set n_hi := match Nat.ble raw_hi (Nat.sub N_hi 1) with | true => raw_hi | false => Nat.sub N_hi 1
  have hn_lo : n_lo <= n := by
    dsimp only [n_lo]
    cases hb1 : Nat.ble (ceilDiv K_lo h) bt with
    | true => exact hn1
    | false =>
      have hgt : bt < ceilDiv K_lo h := (bleF _ _).mp hb1
      have hraw : ceilDiv (Nat.sub (ceilDiv K_lo h) bt) 2 <= n := ceilDiv_le (by decide) (by change ceilDiv K_lo h - (k + 1) <= 2 * n; omega)
      cases Nat.ble N_lo (ceilDiv (Nat.sub (ceilDiv K_lo h) bt) 2) with | true => exact hraw | false => exact hn1
  have hn_hi : n <= n_hi := by
    have hraw : n <= raw_hi := by
      change 2 * n + k + 1 <= K_hi / h at hthi
      change n <= (K_hi / h - (k + 1)) / 2
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    dsimp only [n_hi]; cases Nat.ble raw_hi (Nat.sub N_hi 1) with | true => exact hraw | false => change n <= N_hi - 1; omega
  rw [(bleT n_lo n_hi).mpr (by omega)] at hok
  exact checkNBracketLoop_sound hok n hn_lo (by change n < n_lo + (n_hi - n_lo + 1); omega)

private def chkLinStr (k a b N_lo N_hi K_lo K_hi lam_num lam_den M : Nat) : Nat -> Nat -> Bool
  | 0, _ => true
  | steps + 1, h =>
    match chkLinStep k a b N_lo N_hi K_lo K_hi lam_num lam_den h with
    | false => false
    | true => chkLinStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps (Nat.add h M)

private lemma checkHLinearStride_sound {k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps h0 : Nat}
    (hh0 : 1 <= h0)
    (hok : chkLinStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps h0 = true) :
    ∀ j < steps, ∀ n, N_lo <= n -> n < N_hi ->
      K_lo <= (h0 + j * M) * (2 * n + k + 1) -> (h0 + j * M) * (2 * n + k + 1) <= K_hi ->
      ∀ m, b * pI m k ≠ a * pI n k := by
  induction steps generalizing h0 with
  | zero => intro j hj; omega
  | succ steps ih =>
    unfold chkLinStr at hok
    cases hst : chkLinStep k a b N_lo N_hi K_lo K_hi lam_num lam_den h0 with
    | false => rw [hst] at hok; exact Bool.noConfusion hok
    | true =>
      rw [hst] at hok; intro j hj n hn1 hn2 hK1 hK2
      cases j with
      | zero => simpa using checkHLinearStep_sound hh0 hn1 hn2 (by simpa using hK1) (by simpa using hK2) hst
      | succ j =>
        have hstep : h0 + (j + 1) * M = (h0 + M) + j * M := by ring
        rw [hstep] at hK1 hK2
        exact ih (by rw [nAdd]; omega) hok j (by omega) n hn1 hn2 hK1 hK2

private def chkLinRes (k a b N_lo N_hi K_lo K_hi lam_num lam_den h_lo h_hi M : Nat) : List Nat -> Bool
  | [] => true
  | r :: rs =>
    let rem := Nat.mod h_lo M
    let delta := match Nat.ble rem r with | true => Nat.sub r rem | false => Nat.sub (Nat.add r M) rem
    let h0 := Nat.add h_lo delta
    let ok :=
      match Nat.ble h0 h_hi with
      | false => true
      | true =>
        let steps := Nat.add (Nat.div (Nat.sub h_hi h0) M) 1
        chkLinStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps h0
    match ok with
    | false => false
    | true => chkLinRes k a b N_lo N_hi K_lo K_hi lam_num lam_den h_lo h_hi M rs

private lemma cHLRs {k a b N_lo N_hi K_lo K_hi lam_num lam_den h_lo h_hi M : Nat}
    {rs : List Nat} (hM : 1 <= M) (hhlo : 1 <= h_lo) (hrs : ∀ r ∈ rs, r < M)
    (hok : chkLinRes k a b N_lo N_hi K_lo K_hi lam_num lam_den h_lo h_hi M rs = true) :
    ∀ h, h_lo <= h -> h <= h_hi -> h % M ∈ rs ->
      ∀ n, N_lo <= n -> n < N_hi ->
        K_lo <= h * (2 * n + k + 1) -> h * (2 * n + k + 1) <= K_hi ->
        ∀ m, b * pI m k ≠ a * pI n k := by
  induction rs with
  | nil => intro h _ _ hm; simp at hm
  | cons r rs ih =>
    unfold chkLinRes at hok; dsimp only at hok
    have hrM : r < M := hrs r (List.mem_cons_self ..)
    set rem := Nat.mod h_lo M
    have hrem_eq : rem = h_lo % M := rfl
    set delta := match Nat.ble rem r with | true => Nat.sub r rem | false => Nat.sub (Nat.add r M) rem
    set h0 := Nat.add h_lo delta
    have h0_mod : h0 % M = r := by
      have hrm : h_lo % M < M := Nat.mod_lt h_lo (by omega)
      have hdm := Nat.div_add_mod h_lo M
      dsimp [h0, delta]
      cases hbr : Nat.ble rem r with
      | true =>
        have hle : h_lo % M <= r := by rw [← hrem_eq]; exact (bleT _ _).mp hbr
        have : h_lo + (r - h_lo % M) = M * (h_lo / M) + r := by omega
        change (h_lo + (r - h_lo % M)) % M = r; rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
      | false =>
        have hlt : r < h_lo % M := by rw [← hrem_eq]; exact (bleF _ _).mp hbr
        have hm1 : M * (h_lo / M + 1) = M * (h_lo / M) + M := by ring
        have : h_lo + (r + M - h_lo % M) = M * (h_lo / M + 1) + r := by omega
        change (h_lo + (r + M - h_lo % M)) % M = r; rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
    have h0_le : ∀ h, h_lo <= h -> h % M = r -> h0 <= h := fun h hh1 hhm => by
      have hrm : h_lo % M < M := Nat.mod_lt h_lo (by omega)
      have hdm1 := Nat.div_add_mod h_lo M; have hdm2 := Nat.div_add_mod h M
      have hq : h_lo / M <= h / M := Nat.div_le_div_right hh1
      dsimp [h0, delta]
      cases hbr : Nat.ble rem r with
      | true =>
        have hle : h_lo % M <= r := by rw [← hrem_eq]; exact (bleT _ _).mp hbr
        change h_lo + (r - h_lo % M) <= h
        have : M * (h_lo / M) <= M * (h / M) := ml M hq; omega
      | false =>
        have hlt : r < h_lo % M := by rw [← hrem_eq]; exact (bleF _ _).mp hbr
        have hq_lt : h_lo / M < h / M := by
          by_contra hge
          have hqe : h_lo / M = h / M := by omega
          rw [hqe] at hdm1; omega
        change h_lo + (r + M - h_lo % M) <= h
        have hm1 : M * (h_lo / M + 1) = M * (h_lo / M) + M := by ring
        have : M * (h_lo / M + 1) <= M * (h / M) := ml M (by omega); omega
    cases hle_hi : Nat.ble h0 h_hi with
    | false =>
      rw [hle_hi] at hok; dsimp only at hok
      have hgt : h_hi < h0 := (bleF _ _).mp hle_hi
      intro h hh1 hh2 hmem
      rcases List.mem_cons.mp hmem with heq | hrest
      · have := h0_le h hh1 heq; omega
      · exact ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) hok h hh1 hh2 hrest
    | true =>
      rw [hle_hi] at hok
      cases hst : chkLinStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M
          (Nat.add (Nat.div (Nat.sub h_hi h0) M) 1) h0 with
      | false => rw [hst] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hst] at hok; dsimp only at hok
        intro h hh1 hh2 hmem n hn1 hn2 hK1 hK2
        rcases List.mem_cons.mp hmem with heq | hrest
        · have hh0h := h0_le h hh1 heq
          have hdvd : M ∣ h - h0 := dvd_sub_of_mod_eq hh0h (by rw [heq, h0_mod])
          obtain ⟨j, hj_eq⟩ := hdvd
          have hh_eq : h = h0 + j * M := by rw [mul_comm j M, ← hj_eq]; omega
          have hj_lt : j < Nat.add (Nat.div (Nat.sub h_hi h0) M) 1 := by
            have : j * M <= h_hi - h0 := by omega
            have hjle : j <= (h_hi - h0) / M := (Nat.le_div_iff_mul_le (by omega)).mpr this
            change j < (h_hi - h0) / M + 1; omega
          rw [hh_eq] at hK1 hK2
          exact checkHLinearStride_sound (by change 1 <= h_lo + delta; omega) hst j hj_lt n hn1 hn2 hK1 hK2
        · exact ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) hok h hh1 hh2 hrest n hn1 hn2 hK1 hK2

private def findFloorSqrt (q : Nat) : Nat -> Nat -> Nat
  | 0, g => g
  | fuel + 1, g =>
    match Nat.beq g 0 with
    | true => 0
    | false =>
      let g' := Nat.div (Nat.add g (Nat.div q g)) 2
      match Nat.ble g g' with
      | true => g
      | false => findFloorSqrt q fuel g'

private def checkTDown (k a b N_lo N_hi K_lo lam_num lam_den h : Nat) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, t =>
    match Nat.ble K_lo (Nat.mul h (Nat.mul t t)) with
    | false => true
    | true =>
      let okCur :=
        match Nat.beq (Nat.mod t 2) 1 with
        | false => true
        | true =>
          match Nat.ble (Nat.add k 1) t with
          | false => true
          | true =>
            let nv := Nat.div (Nat.sub t (Nat.add k 1)) 2
            match Nat.ble N_lo nv with
            | false => true
            | true =>
              match Nat.ble (Nat.add nv 1) N_hi with
              | false => true
              | true => checkNoSolBracket k a b lam_num lam_den nv
      match okCur with
      | false => false
      | true =>
        match Nat.beq t 0 with
        | true => true
        | false => checkTDown k a b N_lo N_hi K_lo lam_num lam_den h fuel (Nat.sub t 1)

private lemma checkTDown_sound {k a b N_lo N_hi K_lo lam_num lam_den h fuel tTop : Nat}
    (hkeven : k % 2 = 0)
    (hok : checkTDown k a b N_lo N_hi K_lo lam_num lam_den h fuel tTop = true) :
    ∀ n, N_lo <= n -> n < N_hi -> 2 * n + k + 1 <= tTop ->
      K_lo <= h * (2 * n + k + 1) ^ 2 ->
      ∀ m, b * pI m k ≠ a * pI n k := by
  induction fuel generalizing tTop with
  | zero => unfold checkTDown at hok; exact Bool.noConfusion hok
  | succ fuel ih =>
    unfold checkTDown at hok; dsimp only at hok
    cases hK : Nat.ble K_lo (Nat.mul h (Nat.mul tTop tTop)) with
    | false =>
      have hlt : h * (tTop * tTop) < K_lo := (bleF _ _).mp hK
      intro n _ _ htle hK1
      have : h * (2 * n + k + 1) ^ 2 <= h * (tTop * tTop) := by rw [sq]; exact ml h (Nat.mul_le_mul htle htle)
      omega
    | true =>
      rw [hK] at hok; dsimp only at hok
      set okCur :=
        match Nat.beq (Nat.mod tTop 2) 1 with
        | false => true
        | true =>
          match Nat.ble (Nat.add k 1) tTop with
          | false => true
          | true =>
            let nv := Nat.div (Nat.sub tTop (Nat.add k 1)) 2
            match Nat.ble N_lo nv with
            | false => true
            | true =>
              match Nat.ble (Nat.add nv 1) N_hi with
              | false => true
              | true => checkNoSolBracket k a b lam_num lam_den nv
      cases hc : okCur with
      | false => rw [hc] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hc] at hok; dsimp only at hok
        intro n hn1 hn2 htle hK1
        by_cases hteq : 2 * n + k + 1 = tTop
        · dsimp only [okCur] at hc
          have hmod1 : Nat.beq (Nat.mod tTop 2) 1 = true := (beqT _ _).mpr (by change tTop % 2 = 1; omega)
          have hge1 : Nat.ble (Nat.add k 1) tTop = true := (bleT _ _).mpr (by change k + 1 <= tTop; omega)
          have hnv : Nat.div (Nat.sub tTop (Nat.add k 1)) 2 = n := by change (tTop - (k + 1)) / 2 = n; omega
          rw [hmod1, hge1] at hc; dsimp only at hc; rw [hnv] at hc
          rw [(bleT N_lo n).mpr hn1, (bleST n N_hi).mpr hn2] at hc
          exact checkNoSolBracket_sound hc
        · cases ht0 : Nat.beq tTop 0 with
          | true => have := (beqT tTop 0).mp ht0; omega
          | false =>
            rw [ht0] at hok
            exact ih hok n hn1 hn2 (by change 2 * n + k + 1 <= tTop - 1; omega) hK1

private def chkNewtStr (k a b N_lo N_hi K_lo K_hi lam_num lam_den M : Nat) : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => true
  | steps + 1, h, tg =>
    let t := findFloorSqrt (Nat.div K_hi h) 16 tg
    match Nat.ble (Nat.add K_hi 1) (Nat.mul h (Nat.mul (Nat.add t 1) (Nat.add t 1))) with
    | false => false
    | true =>
      match checkTDown k a b N_lo N_hi K_lo lam_num lam_den h 64 t with
      | false => false
      | true => chkNewtStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps (Nat.add h M) t

private lemma checkHNewtonStride_sound {k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps h0 tg : Nat}
    (hkeven : k % 2 = 0)
    (hok : chkNewtStr k a b N_lo N_hi K_lo K_hi lam_num lam_den M steps h0 tg = true) :
    ∀ j < steps, ∀ n, N_lo <= n -> n < N_hi ->
      K_lo <= (h0 + j * M) * (2 * n + k + 1) ^ 2 -> (h0 + j * M) * (2 * n + k + 1) ^ 2 <= K_hi ->
      ∀ m, b * pI m k ≠ a * pI n k := by
  induction steps generalizing h0 tg with
  | zero => intro j hj; omega
  | succ steps ih =>
    unfold chkNewtStr at hok; dsimp only at hok
    set t := findFloorSqrt (Nat.div K_hi h0) 16 tg
    cases hub : Nat.ble (Nat.add K_hi 1) (Nat.mul h0 (Nat.mul (Nat.add t 1) (Nat.add t 1))) with
    | false => rw [hub] at hok; exact Bool.noConfusion hok
    | true =>
      rw [hub] at hok
      have hlt_up : K_hi < h0 * ((t + 1) * (t + 1)) := (bleST _ _).mp hub
      cases htd : checkTDown k a b N_lo N_hi K_lo lam_num lam_den h0 64 t with
      | false => rw [htd] at hok; exact Bool.noConfusion hok
      | true =>
        rw [htd] at hok; intro j hj n hn1 hn2 hK1 hK2
        cases j with
        | zero =>
          simp only [zero_mul, add_zero] at hK1 hK2
          have htle : 2 * n + k + 1 <= t := by
            by_contra hgt
            have : h0 * ((t + 1) * (t + 1)) <= h0 * (2 * n + k + 1) ^ 2 := by
              rw [sq]; exact ml h0 (Nat.mul_le_mul (by omega) (by omega))
            omega
          exact checkTDown_sound hkeven htd n hn1 hn2 htle hK1
        | succ j =>
          have hstep : h0 + (j + 1) * M = (h0 + M) + j * M := by ring
          rw [hstep] at hK1 hK2
          exact ih hok j (by omega) n hn1 hn2 hK1 hK2

private def crt29_25 (r29 r25 : Nat) : Nat :=
  Nat.mod (Nat.add r29 (Nat.mul 29 (Nat.mod (Nat.mul 19 (Nat.sub (Nat.add r25 25) (Nat.mod r29 25))) 25))) 725

private theorem crt29_25_all_ok :
    (List.range 725).all (fun x => Nat.beq (crt29_25 (x % 29) (x % 25)) x) = true := by decide +kernel

private lemma crt29_25_spec {h : Nat} : crt29_25 (h % 29) (h % 25) = h % 725 := by
  have h1 := List.all_eq_true.mp crt29_25_all_ok (h % 725) (List.mem_range.mpr (Nat.mod_lt h (by decide)))
  have h2 : crt29_25 ((h % 725) % 29) ((h % 725) % 25) = h % 725 := (beqT _ _).mp h1
  have hm29 : (h % 725) % 29 = h % 29 := Nat.mod_mod_of_dvd h (by decide)
  have hm25 : (h % 725) % 25 = h % 25 := Nat.mod_mod_of_dvd h (by decide)
  rw [hm29, hm25] at h2; exact h2

private def chkH28 (a b N_lo N_hi K_lo K_hi lam_num lam_den h_hi tg0 : Nat)
    (al29 al25 : List Nat) : Bool :=
  al29.all fun r29 =>
    al25.all fun r25 =>
      let r725 := crt29_25 r29 r25
      let h0 := match Nat.beq r725 0 with | true => 725 | false => r725
      match Nat.ble h0 h_hi with
      | false => true
      | true =>
        let steps := Nat.add (Nat.div (Nat.sub h_hi h0) 725) 1
        chkNewtStr 28 a b N_lo N_hi K_lo K_hi lam_num lam_den 725 steps h0 tg0

private lemma cH28s {a b N_lo N_hi K_lo K_hi lam_num lam_den h_hi tg0 : Nat}
    {al29 al25 : List Nat}
    (hok : chkH28 a b N_lo N_hi K_lo K_hi lam_num lam_den h_hi tg0 al29 al25 = true) :
    ∀ h, 1 <= h -> h <= h_hi -> h % 29 ∈ al29 -> h % 25 ∈ al25 ->
      ∀ n, N_lo <= n -> n < N_hi ->
        K_lo <= h * (2 * n + 28 + 1) ^ 2 -> h * (2 * n + 28 + 1) ^ 2 <= K_hi ->
        ∀ m, b * pI m 28 ≠ a * pI n 28 := by
  unfold chkH28 at hok; rw [List.all_eq_true] at hok
  intro h hh1 hh2 hm29 hm25 n hn1 hn2 hK1 hK2
  have h1 := hok (h % 29) hm29; rw [List.all_eq_true] at h1
  have h2 := h1 (h % 25) hm25; dsimp only at h2
  rw [crt29_25_spec] at h2
  set r725 := h % 725
  set h0 := match Nat.beq r725 0 with | true => 725 | false => r725
  have hdm := Nat.div_add_mod h 725
  have hh0_le : h0 <= h := by
    dsimp [h0]
    cases hz : Nat.beq r725 0 with
    | true =>
      dsimp only
      have h0e : h % 725 = 0 := (beqT _ _).mp hz
      have hq1 : 1 <= h / 725 := by omega
      have := ml 725 hq1; omega
    | false => dsimp only; exact Nat.mod_le h 725
  have h0_mod : h0 % 725 = r725 := by
    dsimp [h0]
    cases hz : Nat.beq r725 0 with
    | true => have h0e : r725 = 0 := (beqT _ _).mp hz; rw [h0e]; decide
    | false => exact Nat.mod_eq_of_lt (Nat.mod_lt h (by decide))
  rw [(bleT h0 h_hi).mpr (by omega)] at h2; dsimp only at h2
  have hdvd : 725 ∣ h - h0 := dvd_sub_of_mod_eq hh0_le (by rw [h0_mod])
  obtain ⟨j, hj_eq⟩ := hdvd
  have hh_eq : h = h0 + j * 725 := by rw [mul_comm j 725, ← hj_eq]; omega
  have hj_lt : j < Nat.add (Nat.div (Nat.sub h_hi h0) 725) 1 := by
    have : j * 725 <= h_hi - h0 := by omega
    have hjle : j <= (h_hi - h0) / 725 := (Nat.le_div_iff_mul_le (by decide)).mpr this
    change j < (h_hi - h0) / 725 + 1; omega
  rw [hh_eq] at hK1 hK2
  exact checkHNewtonStride_sound (by decide) h2 j hj_lt n hn1 hn2 hK1 hK2

private def s2_18 : EvenOddHalfSpec :=
  ⟨9,128,81,4,4,
   ⟨[3788405307,0,9038832,0,128],[0,439659848,0,62016]⟩,
   ⟨[19455213098280960000,0,945705074655002832,0,78397083729792],[0,9110023357135451751,0,16673477276146464]⟩,
   78397083729792,16673477276146464,99,100,220,3823692302⟩

private theorem s2_18_cert : s2_18.cert = true := by decide +kernel
private lemma s2_18_h : s2_18.h = 9 := rfl
private lemma s2_18_t0 : s2_18.t0 = 220 := rfl
private lemma s2_18_CA : s2_18.C_A = 3823692302 := rfl

private theorem k18_small_0 : chkChunk 18 4 1 0 1000 18 2200 = true := by decide +kernel
private theorem k18_small_1 : chkChunk 18 4 1 1000 2000 1081 2400 = true := by decide +kernel
private theorem k18_small_2 : chkChunk 18 4 1 2000 3000 2161 2400 = true := by decide +kernel


private def k18_seg1_cs : List (Nat × Nat × Nat) := [(1,20,226),(2,22,160),(3,25,131),(4,28,113),(5,31,101),(6,36,92),(7,42,85),(8,52,80),(9,66,75),(10,93,71),(11,154,68)]
private def k18_seg2_cs : List (Nat × Nat × Nat) := [(1,20,316),(2,22,223),(3,25,182),(4,28,158),(5,31,141),(6,36,129),(7,42,119),(8,52,111),(9,66,105),(10,93,100),(11,154,95),(12,468,91)]
private def k18_seg1_unc : List Nat := [48502,48503]
private def k18_seg2_unc : List Nat := [53733,61233,71571,76182,76183,76184,87158]
private theorem k18_sieve_seg1_ok : chkSieve 18 2 1 3000 48500 447 pLe447 k18_seg1_cs k18_seg1_unc = true := by decide +kernel
private theorem k18_sieve_seg2_ok : chkSieve 18 2 1 51500 48500 447 pLe447 k18_seg2_cs k18_seg2_unc = true := by decide +kernel
private theorem k18_unc_ok : chkUnc 18 4 1 1080059738892306 1000000000000000 (k18_seg1_unc ++ k18_seg2_unc) = true := by decide +kernel

private def k18_mod38_al : List Nat := [1,3,17,19,21,35,37]
private theorem k18_mod38_ok : chkMod true s2_18.U_p 18 2 1 81 38 23 k18_mod38_al = true := by decide +kernel

private def chkB18 (N_lo N_hi DEN ADEN yNum uLo eLo alphaLo alphaHi rLo rHi cDen K_lo K_hi h_lo h_hi : Nat) : Bool :=
  let t_lo := 2 * N_lo + 19
  let t_hi := 2 * (N_hi - 1) + 19
  let s_lo := t_lo ^ 2
  Nat.ble s2_18.t0 t_lo && Nat.ble N_lo N_hi && Nat.ble 1 h_lo &&
  Nat.ble 1 DEN && Nat.ble 1 ADEN && Nat.ble 1 yNum && Nat.ble 1 uLo && Nat.ble 1 eLo &&
  Nat.ble (rHi + 1) DEN && Nat.ble rLo rHi && Nat.ble 2 cDen &&
  npLoB (NPoly.prodSub (evRoots 9)) DEN yNum 9 s_lo &&
  npLoB s2_18.U_p DEN uLo 4 s_lo && npHiB s2_18.U_p 128 4 s_lo && npLoB s2_18.E_p DEN eLo 4 s_lo &&
  Nat.ble (1 * DEN * alphaLo ^ 18) (4 * yNum * ADEN ^ 18) &&
  Nat.ble (4 * DEN * ADEN ^ 18) (1 * yNum * alphaHi ^ 18) &&
  Nat.ble (rLo * 4 * s2_18.cE0 * DEN * ADEN ^ 8) (DEN * 1 * eLo * alphaLo ^ 8) &&
  Nat.ble (DEN * 1 * s2_18.cE0 * DEN * alphaHi ^ 8) (rHi * 4 * eLo * ADEN ^ 8) &&
  Nat.ble (cDen * s2_18.cE0 * DEN ^ 2) (uLo ^ 2 * t_lo ^ 10) &&
  (Nat.beq h_lo 1 || Nat.ble (h_lo * t_hi) K_lo) &&
  Nat.ble K_hi ((h_hi + 1) * t_lo - 1) &&
  Nat.ble ((2 * DEN * 81 * DEN * 128) * K_lo) ((DEN - rHi) * 2 * eLo) &&
  Nat.ble (cDen * (DEN - rLo) * 2 * s2_18.cE0 * DEN) (((2 * cDen - 1) * DEN * 81 * uLo) * K_hi)

private lemma k18_band_sound {N_lo N_hi DEN ADEN yNum uLo eLo alphaLo alphaHi rLo rHi cDen K_lo K_hi h_lo h_hi lam_num lam_den : Nat}
    (hcert : chkB18 N_lo N_hi DEN ADEN yNum uLo eLo alphaLo alphaHi rLo rHi cDen K_lo K_hi h_lo h_hi = true)
    (hscan : chkLinRes 18 4 1 N_lo N_hi K_lo K_hi lam_num lam_den h_lo h_hi 38 k18_mod38_al = true) :
    ∀ n, N_lo <= n -> n < N_hi -> ∀ m, n + 18 <= m -> 1 ^ 2 * pI m 18 ≠ 2 ^ 2 * pI n 18 := by
  unfold chkB18 at hcert; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htlo, _hNord⟩, hhlo1⟩, hDEN⟩, hADEN⟩, hyNum⟩, huLo⟩, heLo⟩,
    hrHi⟩, hrLo⟩, hcDen⟩, hYloB⟩, hUloB⟩, hUhiB⟩, hEloB⟩,
    hALo⟩, hAHi⟩, hRLo⟩, hRHi⟩, hCb⟩, hHl⟩, hHh⟩, hKl⟩, hKh⟩
  obtain ⟨_, _, _, _, hcE0, _, hCore, _⟩ := evenOddHalf_core s2_18 s2_18_cert
  intro n hn1 hn2 m _hsep hEqP
  have htx : ∀ x, N_lo <= x -> s2_18.t0 <= 2 * x + 2 * 9 + 1 := fun x hx => by omega
  have hsx : ∀ x, N_lo <= x -> (2 * N_lo + 19) ^ 2 <= (2 * x + 18 + 1) ^ 2 := fun x hx => pl (by omega) 2
  obtain ⟨h, hh1, hgap, hfl, hfh⟩ := d2_frac_b (k := 18) (A := 2) (B := 1) (g := 81) (D := 128)
    (cE0 := s2_18.cE0) (degUt := 9) (degEt := 8) (gap := 1) (N_lo := N_lo) (DEN := DEN) (ADEN := ADEN)
    (yNum := yNum) (uLo := uLo) (eLo := eLo) (alphaLo := alphaLo) (alphaHi := alphaHi)
    (rLo := rLo) (rHi := rHi) (cDen := cDen)
    (Y := fun x => 128 ^ 2 * 2 ^ 18 * pI x 18)
    (U := fun x => (2 * x + 18 + 1) * s2_18.U_p.eval ((2 * x + 18 + 1) ^ 2))
    (E := fun x => s2_18.E_p.eval ((2 * x + 18 + 1) ^ 2))
    (scaleY := 128 ^ 2 * 2 ^ 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) hcE0
    hDEN hADEN hyNum huLo heLo (by omega) hrLo hcDen rfl
    (fun _ => rfl) (mpos (pp (by decide)) (pp (by decide)))
    (fun x hx => (hCore x (htx x hx)).1) (fun x hx => (hCore x (htx x hx)).2.2.1)
    (fun x hx => (hCore x (htx x hx)).2.2.2.1)
    (fun x hx => even_Y_lo (D := 128) (h := 9) hYloB (hsx x hx)) (fun x _ => even_Y_hi 128 9 x)
    (fun x hx => mul_t_lo (np_lo_ok hDEN hUloB (hsx x hx)).2)
    (fun x hx => mul_t_hi (np_hi_ok hUhiB (hsx x hx)))
    (fun x hx => by rw [show (2 * x + 18 + 1) ^ 8 = ((2 * x + 18 + 1) ^ 2) ^ 4 by rw [← pow_mul]]; exact (np_lo_ok hDEN hEloB (hsx x hx)).2)
    (fun x hx => (hCore x (htx x hx)).2.2.2.2.1)
    hALo hAHi hRLo hRHi (by simpa [Nat.add_assoc] using hCb) hn1 hEqP
  simp only [pow_one] at hfl hfh
  have hKlo_le : K_lo <= h * (2 * n + 18 + 1) :=
    lml (le_trans hKl hfl) (mpos (mpos3 (mpos (by decide) hDEN) (by decide) hDEN) (by decide))
  have hKhi_ge : h * (2 * n + 18 + 1) <= K_hi :=
    lml (le_trans hfh hKh) (mpos3 (mpos (by omega) hDEN) (by decide) huLo)
  have hh_lo : h_lo <= h := by
    rcases hHl with rfl | hHl
    · exact hh1
    · by_contra hlt
      have h1 : h + 1 <= h_lo := by omega
      have h2 : h * (2 * n + 18 + 1) <= h * (2 * (N_hi - 1) + 19) := ml h (by omega)
      have h3 : (h + 1) * (2 * (N_hi - 1) + 19) <= h_lo * (2 * (N_hi - 1) + 19) := mr _ h1
      have : (h + 1) * (2 * (N_hi - 1) + 19) = h * (2 * (N_hi - 1) + 19) + (2 * (N_hi - 1) + 19) := by ring
      omega
  have hh_hi : h <= h_hi := by
    by_contra hgt
    have h1 : (h_hi + 1) * (2 * N_lo + 19) <= h * (2 * N_lo + 19) := mr _ (by omega)
    have h2 : h * (2 * N_lo + 19) <= h * (2 * n + 18 + 1) := ml h (by omega)
    have hpos : 0 < (h_hi + 1) * (2 * N_lo + 19) := mpos (by omega) (by omega)
    omega
  have hmod38 : h % 38 ∈ k18_mod38_al :=
    mod_mem_pair k18_mod38_ok
      (evalUMod_eq_evenOddHalf (by decide) (hCore n (htx n hn1)).2.2.2.2.2.2)
      (evalUMod_eq_evenOddHalf (by decide) (hCore m (htx m (by omega))).2.2.2.2.2.2)
      hgap
  exact cHLRs (by decide) hhlo1 (by decide +kernel) hscan h hh_lo hh_hi hmod38 n hn1 hn2 hKlo_le hKhi_ge m hEqP

private theorem k18_band0_cert : chkB18 100000 400000 100000000000000 1000000000000 99999997577960 12799999844989453 7839708331303425641981065682 1080059737439 1080059740346 46293734869932 46293736358930 100000000000000 4060970703 4060970887 5076 20302 = true := by decide +kernel
private theorem k18_band0_scan : chkLinRes 18 4 1 100000 400000 4060970703 4060970887 1080059738892306 1000000000000000 5076 20302 38 k18_mod38_al = true := by decide +kernel
private theorem k18_band1_cert : chkB18 400000 3823692293 100000000000000 1000000000000 99999999848600 12799999990310460 7839708370374092919888737558 1080059738801 1080059738984 46293735567672 46293735661190 100000000000000 4060970776 4060970788 1 5076 = true := by decide +kernel
private theorem k18_band1_scan : chkLinRes 18 4 1 400000 3823692293 4060970776 4060970788 1080059738892306 1000000000000000 1 5076 38 k18_mod38_al = true := by decide +kernel

private theorem runge_d2_k18_full_closure : NoRungeSol 18 2 1 2 := by
  intro m n hsep
  by_cases h1 : n < 1000
  · exact cCs k18_small_0 n (Nat.zero_le n) h1 m hsep
  · by_cases h2 : n < 2000
    · exact cCs k18_small_1 n (by omega) h2 m hsep
    · by_cases h3 : n < 3000
      · exact cCs k18_small_2 n (by omega) h3 m hsep
      · by_cases h4 : n < 51500
        · by_cases hu : n ∈ k18_seg1_unc
          · exact cUs k18_unc_ok n (List.mem_append_left _ hu) m
          · exact bSs p447p p447c (by decide) (by decide) (by decide)
              k18_sieve_seg1_ok n (by omega) (by omega) hu m hsep
        · by_cases h5 : n < 100000
          · by_cases hu : n ∈ k18_seg2_unc
            · exact cUs k18_unc_ok n (List.mem_append_right _ hu) m
            · exact bSs p447p p447c (by decide) (by decide) (by decide)
                k18_sieve_seg2_ok n (by omega) (by omega) hu m hsep
          · by_cases h6 : n < 400000
            · exact k18_band_sound k18_band0_cert k18_band0_scan n (by omega) h6 m hsep
            · by_cases h7 : n < 3823692293
              · exact k18_band_sound k18_band1_cert k18_band1_scan n (by omega) h7 m hsep
              · exact s2_18.runge_tail s2_18_cert (by decide) (by decide) (by rw [s2_18_t0, s2_18_h]; omega) (by rw [s2_18_CA, s2_18_h]; omega)

private def s2_28 : EvenSSpec :=
  ⟨14,1,10,49,7,6,
   ⟨[0,68922176202951,0,59494839075,0,1240533,0,1],[15390097202483829,0,3998126300553,0,392855199,0,1827]⟩,
   ⟨[236809527564209472536296346735616,0,117251030005615363837162982400,0,9532983871938306010033152,0,21098759979340624896],
    [0,2066038537427621024959391275008,0,1628940093510881216919490560,0,23842979238602673723392]⟩,
   ⟨[0,477365960078,0,28967893552,0,39346944,0,2048],[14965931688827,0,238874158536,0,1546719616,0,465920]⟩,
   21098759979340624896,23842979238602673723393,99,100,427,212637037198631⟩

private theorem s2_28_cert : s2_28.cert = true := by decide +kernel
private lemma s2_28_h : s2_28.h = 14 := rfl
private lemma s2_28_t0 : s2_28.t0 = 427 := rfl
private lemma s2_28_CA : s2_28.C_A = 212637037198631 := rfl


private def k28_seg0_cs : List (Nat × Nat × Nat) := [(1,48,223),(2,77,158),(3,197,129)]
private def k28_seg0_unc : List Nat := [16382,20809,20810,20811,20812,22193,22194,22195,22196,22197,28354,31397,31398,31399,31400,31401,31402,35617,35618,35619,35620,35621,35622,35623,35624,35625,41813,43822,43823,43824,48907,48908,48909]
private theorem k28_sieve_seg0_ok : chkSieve 28 30 5 700 49300 447 pLe447 k28_seg0_cs k28_seg0_unc = true := by decide +kernel
private def k28_seg1_cs : List (Nat × Nat × Nat) := [(1,48,316),(2,77,223),(3,197,182)]
private def k28_seg1_unc : List Nat := [50551,50552,51001,51002,59289,59290,59291,59292,59293,59294,59295,59296,59297,60549,60550,60551,60552,60553,60554,60555,60556,60557,60821,60822,60823,60824,60825,63863,63864,63865,63866,63867,63868,63869,63870,63871,63872,64522,66239,66240,66241,66242,69263,69264,69265,69266,69267,69268,71089,71090,73907,73908,73909,73910,76173,76174,76175,76176,76177,76178,82851,82852,82853,82854,88611,88612,88613,88614,89329,89330,89331,89332,89333,89334,89702,89703,89704,89705,96098,96099,96100,96101,96102,96103,96104,96105,96106,96107,96108]
private theorem k28_sieve_seg1_ok : chkSieve 28 30 5 50000 50000 447 pLe447 k28_seg1_cs k28_seg1_unc = true := by decide +kernel
private def k28_seg2_cs : List (Nat × Nat × Nat) := [(1,48,387),(2,77,273),(3,197,223)]
private def k28_seg2_unc : List Nat := [102722,102723,102724,102725,102726,102727,102728,102729,102730,105566,105567,105568,105569,105570,105571,105572,107138,107139,107140,107141,107142,108587,108588,108589,108590,108591,108592,108593,112031,112032,113287,113288,113289,115021,115022,115023,115024,120121,120122,120123,120124,120125,120947,120948,121083,121084,121085,121086,121087,121088,121089,121090,121091,121092,121093,121094,125553,126359,126360,126361,126362,126363,126364,128717,130589,131799,131800,139201,139202,139203,139204,143006,143007,143008,143009,143010,143011,143012,143013,143014,143294,143295,143296,143297,144106,144107,144108,144109,144110,144629,144630]
private theorem k28_sieve_seg2_ok : chkSieve 28 30 5 100000 50000 447 pLe447 k28_seg2_cs k28_seg2_unc = true := by decide +kernel
private def k28_seg3_cs : List (Nat × Nat × Nat) := [(1,48,447),(2,77,316),(3,197,258)]
private def k28_seg3_unc : List Nat := [152331,152332,152333,152334,152686,152687,152688,153214,153215,153216,153217,153218,153953,156171,156172,156278,164847,164848,165398,165399,165400,165401,165402,165403,165404,165405,165406,165407,165408,168559,168560,168561,168562,168643,168644,171947,171948,171949,171950,171951,171952,171953,173219,173220,175179,175180,175543,175544,176857,176858,177843,177844,177845,180181,180182,180578,180579,180580,180581,180582,180583,180584,180585,180586,180587,180588,180814,180815,180816,180817,180818,180907,180908,180909,180962,180963,180964,183203,183204,183205,183206,183207,183208,183209,183210,183211,183212,183213,185189,185190,185191,185192,187303,187304,187305,187306,187307,187308,188066,188067,188068,188069,191861,191862,191863,191864,191865,192057,193209,193210,193211,193212,193213,193214,194379,194380,194381,194382,194383,194384,194933,194934,197389,197390]
private theorem k28_sieve_seg3_ok : chkSieve 28 30 5 150000 50000 447 pLe447 k28_seg3_cs k28_seg3_unc = true := by decide +kernel

private def k28_all_unc : List Nat := k28_seg0_unc ++ k28_seg1_unc ++ k28_seg2_unc ++ k28_seg3_unc

private lemma k28_sieve_ok {A B : Nat} (hB1 : 1 <= B) (hB5 : B <= 5) (hA30 : A <= 30 * B)
    {lam_num lam_den : Nat}
    (hunc : chkUnc 28 (A ^ 2) (B ^ 2) lam_num lam_den k28_all_unc = true) :
    ∀ n, 700 <= n -> n < 200000 -> ∀ m, n + 28 <= m -> B ^ 2 * pI m 28 ≠ A ^ 2 * pI n 28 := by
  intro n hn1 hn2 m hsep
  have hu_all : n ∈ k28_all_unc -> B ^ 2 * pI m 28 ≠ A ^ 2 * pI n 28 :=
    fun hm => cUs hunc n hm m
  by_cases h0 : n < 50000
  · by_cases hu : n ∈ k28_seg0_unc
    · exact hu_all (by simp [k28_all_unc, hu])
    · exact bSs p447p p447c hB1 hB5 hA30 k28_sieve_seg0_ok n hn1 (by omega) hu m hsep
  · by_cases h1 : n < 100000
    · by_cases hu : n ∈ k28_seg1_unc
      · exact hu_all (by simp [k28_all_unc, hu])
      · exact bSs p447p p447c hB1 hB5 hA30 k28_sieve_seg1_ok n (by omega) (by omega) hu m hsep
    · by_cases h2 : n < 150000
      · by_cases hu : n ∈ k28_seg2_unc
        · exact hu_all (by simp [k28_all_unc, hu])
        · exact bSs p447p p447c hB1 hB5 hA30 k28_sieve_seg2_ok n (by omega) (by omega) hu m hsep
      · by_cases hu : n ∈ k28_seg3_unc
        · exact hu_all (by simp [k28_all_unc, hu])
        · exact bSs p447p p447c hB1 hB5 hA30 k28_sieve_seg3_ok n (by omega) (by omega) hu m hsep

private def k28D : Nat := 100000000000000
private def k28A : Nat := 1000000000000
private def k28Y : Nat := 99999997716581
private def k28U : Nat := 99999998858290
private def k28E : Nat := 2109875983034361037733224617183921
private def k28N : Nat := 200000
private lemma k28N_eq : k28N = 200000 := rfl
private theorem k28_pos : 2 <= k28D ∧ 1 <= k28A ∧ 1 <= k28Y ∧ 1 <= k28U ∧ 1 <= k28E := by decide +kernel
private theorem k28_tail_chk : 212637037198631 * 30 <= 79869338 ^ 2 := by decide +kernel

private theorem k28_poly_200k_ok :
    (npLoB (NPoly.prodSub (evRoots 14)) k28D k28Y 14 ((2 * k28N + 29) ^ 2) &&
     npLoB s2_28.U_p k28D k28U 7 ((2 * k28N + 29) ^ 2) &&
     npHiB s2_28.U_p 1 7 ((2 * k28N + 29) ^ 2) &&
     npLoB s2_28.E_p k28D k28E 6 ((2 * k28N + 29) ^ 2)) = true := by
  decide +kernel

private def chkB28 (A B alphaLo alphaHi rLo rHi K_lo K_hi h_hi : Nat) (al29 al25 : List Nat) : Bool :=
  let t_lo := 2 * k28N + 29
  let Ad := A ^ 2; let Bd := B ^ 2
  Nat.ble 1 B && Nat.ble (B + 1) A && Nat.ble B 5 && Nat.ble A 30 &&
  Nat.ble (rHi + 1) k28D && Nat.ble rLo rHi &&
  Nat.ble (Bd * k28D * alphaLo ^ 28) (Ad * k28Y * k28A ^ 28) &&
  Nat.ble (Ad * k28D * k28A ^ 28) (Bd * k28Y * alphaHi ^ 28) &&
  Nat.ble (rLo * Ad * s2_28.cE0 * k28D * k28A ^ 12) (k28D * Bd * k28E * alphaLo ^ 12) &&
  Nat.ble (k28D * Bd * s2_28.cE0 * k28D * alphaHi ^ 12) (rHi * Ad * k28E * k28A ^ 12) &&
  Nat.ble (k28D * s2_28.cE0 * k28D ^ 2) (k28U ^ 2 * t_lo ^ 16) &&
  Nat.ble K_hi ((h_hi + 1) * t_lo ^ 2 - 1) &&
  Nat.ble ((2 * k28D * 50176 * k28D * 1) * K_lo) ((k28D - rHi) * A * k28E) &&
  Nat.ble (k28D * (k28D - rLo) * A * s2_28.cE0 * k28D) (((2 * k28D - 1) * k28D * 50176 * k28U) * K_hi) &&
  chkMod false s2_28.U_p 28 A B 50176 29 5 al29 &&
  chkMod false s2_28.U_p 28 A B 50176 25 1 al25

private lemma k28_close {A B alphaLo alphaHi rLo rHi K_lo K_hi h_hi lam_num lam_den tg0 : Nat}
    {al29 al25 : List Nat}
    (hsmall : chkChunk 28 (A ^ 2) (B ^ 2) 0 700 28 1600 = true)
    (hunc : chkUnc 28 (A ^ 2) (B ^ 2) lam_num lam_den k28_all_unc = true)
    (hmeta : chkB28 A B alphaLo alphaHi rLo rHi K_lo K_hi h_hi al29 al25 = true)
    (hscan : chkH28 (A ^ 2) (B ^ 2) 200000 39934655 K_lo K_hi lam_num lam_den h_hi tg0 al29 al25 = true) :
    NoRungeSol 28 A B 2 := by
  unfold chkB28 at hmeta; simp only [Bool.and_eq_true, Nat.ble_eq] at hmeta
  rcases hmeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hBA⟩, hB5⟩, hA30⟩, hrHi⟩, hrLo⟩, hALo⟩, hAHi⟩, hRLo⟩, hRHi⟩, hCb⟩, hHh⟩, hKl⟩, hKh⟩, hmod29⟩, hmod25⟩
  have hpoly := k28_poly_200k_ok; simp only [Bool.and_eq_true] at hpoly
  rcases hpoly with ⟨⟨⟨hYloB, hUloB⟩, hUhiB⟩, hEloB⟩
  obtain ⟨_, _, _, _, hcE0, _, hCore, _⟩ := evenS_core s2_28 s2_28_cert
  obtain ⟨hkD2, hkA1, hkY1, hkU1, hkE1⟩ := k28_pos
  have hkD1 : 1 <= k28D := by omega
  intro m n hsep
  by_cases h1 : n < 700
  · exact cCs hsmall n (Nat.zero_le n) h1 m hsep
  · by_cases h2 : n < k28N
    · exact k28_sieve_ok hB1 hB5 (le_trans hA30 (by simpa using ml 30 hB1)) hunc n (Nat.le_of_not_lt h1) (by rw [k28N_eq] at h2; exact h2) m hsep
    · by_cases h3 : n < 39934655
      · intro hEqP
        have hn200 : k28N <= n := Nat.le_of_not_lt h2
        have htx : ∀ x, k28N <= x -> s2_28.t0 <= 2 * x + 2 * 14 + 1 := fun x hx => by rw [s2_28_t0]; rw [k28N_eq] at hx; omega
        have hsx : ∀ x, k28N <= x -> (2 * k28N + 29) ^ 2 <= (2 * x + 28 + 1) ^ 2 := fun x hx => pl (by omega) 2
        obtain ⟨h, hh1, hgap, hfl, hfh⟩ := d2_frac_b (k := 28) (A := A) (B := B) (g := 50176) (D := 1)
          (cE0 := s2_28.cE0) (degUt := 14) (degEt := 12) (gap := 2) (N_lo := k28N)
          (DEN := k28D) (ADEN := k28A) (yNum := k28Y) (uLo := k28U) (eLo := k28E)
          (alphaLo := alphaLo) (alphaHi := alphaHi) (rLo := rLo) (rHi := rHi) (cDen := k28D)
          (Y := fun x => 1 ^ 2 * 2 ^ 28 * pI x 28)
          (U := fun x => s2_28.U_p.eval ((2 * x + 28 + 1) ^ 2))
          (E := fun x => s2_28.E_p.eval ((2 * x + 28 + 1) ^ 2))
          (scaleY := 1 ^ 2 * 2 ^ 28)
          (by decide) hB1 (by omega) (by decide) (by decide) hcE0
          hkD1 hkA1 hkY1 hkU1 hkE1 (by omega) hrLo hkD2 rfl
          (fun _ => rfl) (mpos (pp (by decide)) (pp (by decide)))
          (fun x hx => (hCore x (htx x hx)).1) (fun x hx => (hCore x (htx x hx)).2.2.1)
          (fun x hx => (hCore x (htx x hx)).2.2.2.1)
          (fun x hx => even_Y_lo (D := 1) (h := 14) hYloB (hsx x hx)) (fun x _ => even_Y_hi 1 14 x)
          (fun x hx => by rw [show (2 * x + 28 + 1) ^ 14 = ((2 * x + 28 + 1) ^ 2) ^ 7 by rw [← pow_mul]]; exact (np_lo_ok hkD1 hUloB (hsx x hx)).2)
          (fun x hx => by rw [show (2 * x + 28 + 1) ^ 14 = ((2 * x + 28 + 1) ^ 2) ^ 7 by rw [← pow_mul]]; exact np_hi_ok hUhiB (hsx x hx))
          (fun x hx => by rw [show (2 * x + 28 + 1) ^ 12 = ((2 * x + 28 + 1) ^ 2) ^ 6 by rw [← pow_mul]]; exact (np_lo_ok hkD1 hEloB (hsx x hx)).2)
          (fun x hx => (hCore x (htx x hx)).2.2.2.2.1)
          hALo hAHi hRLo hRHi (by simpa [Nat.add_assoc] using hCb) hn200 hEqP
        have hKlo_le : K_lo <= h * (2 * n + 28 + 1) ^ 2 :=
          lml (le_trans hKl hfl) (mpos (mpos3 (mpos (by decide) hkD1) (by decide) hkD1) (by decide))
        have hKhi_ge : h * (2 * n + 28 + 1) ^ 2 <= K_hi :=
          lml (le_trans hfh hKh) (mpos3 (mpos (by omega) hkD1) (by decide) hkU1)
        have hh_hi : h <= h_hi := by
          by_contra hgt
          have h1 : (h_hi + 1) * (2 * k28N + 29) ^ 2 <= h * (2 * k28N + 29) ^ 2 := mr _ (by omega)
          have h2 : h * (2 * k28N + 29) ^ 2 <= h * (2 * n + 28 + 1) ^ 2 := ml h (pl (by omega) 2)
          have hpos : 0 < (h_hi + 1) * (2 * k28N + 29) ^ 2 := mpos (by omega) (pp (by omega))
          omega
        have hm29 : h % 29 ∈ al29 :=
          mod_mem_pair hmod29
            (evalUMod_eq_evenS (by decide) (hCore n (htx n hn200)).2.2.2.2.2.2)
            (evalUMod_eq_evenS (by decide) (hCore m (htx m (by omega))).2.2.2.2.2.2)
            hgap
        have hm25 : h % 25 ∈ al25 :=
          mod_mem_pair hmod25
            (evalUMod_eq_evenS (by decide) (hCore n (htx n hn200)).2.2.2.2.2.2)
            (evalUMod_eq_evenS (by decide) (hCore m (htx m (by omega))).2.2.2.2.2.2)
            hgap
        exact cH28s hscan h hh1 hh_hi hm29 hm25 n (by rw [k28N_eq] at hn200; exact hn200) h3 hKlo_le hKhi_ge m hEqP
      · have htn : 79869338 <= 2 * n + 29 := by omega
        have hmul : 212637037198631 * A <= 212637037198631 * 30 := ml _ hA30
        exact s2_28.runge_tail s2_28_cert hB1 (by omega) (by rw [s2_28_t0, s2_28_h]; omega)
          (by rw [s2_28_CA, s2_28_h]; exact le_trans hmul (le_trans k28_tail_chk (pl htn 2)))


private def p28_2_1_a : List Nat := [0,5,10,14,15,19,24]
private def p28_2_1_b : List Nat := [0,2,3,5,7,8,10,12,13,15,17,18,20,21,22,23]
private theorem p28_2_1_s : chkChunk 28 (2^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_2_1_u : chkUnc 28 (2^2) (1^2) 1050756638653219 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_2_1_m : chkB28 2 1 1050756637796 1050756639511 45286182450049 45286183976632 230068890242077 230068900912725 1437 p28_2_1_a p28_2_1_b = true := by decide +kernel
private theorem p28_2_1_h : chkH28 (2^2) (1^2) 200000 39934655 230068890242077 230068900912725 1050756638653219 1000000000000000 1437 15168023 p28_2_1_a p28_2_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_2_1 : NoRungeSol 28 2 1 2 := k28_close p28_2_1_s p28_2_1_u p28_2_1_m p28_2_1_h
private def p28_3_1_a : List Nat := [0,5,9,10,14,15,19,20,24]
private def p28_3_1_b : List Nat := [0,1,4,5,6,9,10,11,14,15,16,17,19,20,21,24]
private theorem p28_3_1_s : chkChunk 28 (3^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_3_1_u : chkUnc 28 (3^2) (1^2) 1081633400352765 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_3_1_m : chkB28 3 1 1081633399470 1081633401235 28491712849993 28491713810315 451033209959634 451033224351433 2818 p28_3_1_a p28_3_1_b = true := by decide +kernel
private theorem p28_3_1_h : chkH28 (3^2) (1^2) 200000 39934655 451033209959634 451033224351433 1081633400352765 1000000000000000 2818 21237543 p28_3_1_a p28_3_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_3_1 : NoRungeSol 28 3 1 2 := k28_close p28_3_1_s p28_3_1_u p28_3_1_m p28_3_1_h
private def p28_3_2_a : List Nat := [0,4,5,10,14,15,19,24,25]
private def p28_3_2_b : List Nat := [2,4,7,9,12,14,17,19,21,22,24]
private theorem p28_3_2_s : chkChunk 28 (3^2) (2^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_3_2_u : chkUnc 28 (3^2) (2^2) 1029385264450122 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_3_2_m : chkB28 3 2 1029385263610 1029385265290 62914802768568 62914804889319 233912116819303 233912134518244 1461 p28_3_2_a p28_3_2_b = true := by decide +kernel
private theorem p28_3_2_h : chkH28 (3^2) (2^2) 200000 39934655 233912116819303 233912134518244 1029385264450122 1000000000000000 1461 15294187 p28_3_2_a p28_3_2_b = true := by decide +kernel
private theorem runge_closed_k28_d2_3_2 : NoRungeSol 28 3 2 2 := k28_close p28_3_2_s p28_3_2_u p28_3_2_m p28_3_2_h
private def p28_5_1_a : List Nat := [0,1,4,5,9,20,24,25,28]
private def p28_5_1_b : List Nat := [3,8,9,13,14,18,23]
private theorem p28_5_1_s : chkChunk 28 (5^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_5_1_u : chkUnc 28 (5^2) (1^2) 1121828396254002 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_5_1_m : chkB28 5 1 1121828395339 1121828397169 15891947826265 15891948361808 884175492921093 884175514889594 5525 p28_5_1_a p28_5_1_b = true := by decide +kernel
private theorem p28_5_1_h : chkH28 (5^2) (1^2) 200000 39934655 884175492921093 884175514889594 1121828396254002 1000000000000000 5525 29735089 p28_5_1_a p28_5_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_5_1 : NoRungeSol 28 5 1 2 := k28_close p28_5_1_s p28_5_1_u p28_5_1_m p28_5_1_h
private def p28_5_2_a : List Nat := [0,4,6,10,14,15,19,23,25]
private def p28_5_2_b : List Nat := [1,6,11,13,16,18,21]
private theorem p28_5_2_s : chkChunk 28 (5^2) (2^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_5_2_u : chkUnc 28 (5^2) (2^2) 1067638647224610 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_5_2_m : chkB28 5 2 1067638646353 1067638648096 35092265893343 35092267076469 682334516544596 682334541590916 4263 p28_5_2_a p28_5_2_b = true := by decide +kernel
private theorem p28_5_2_h : chkH28 (5^2) (2^2) 200000 39934655 682334516544596 682334541590916 1067638647224610 1000000000000000 4263 26121535 p28_5_2_a p28_5_2_b = true := by decide +kernel
private theorem runge_closed_k28_d2_5_2 : NoRungeSol 28 5 2 2 := k28_close p28_5_2_s p28_5_2_u p28_5_2_m p28_5_2_h
private def p28_5_3_a : List Nat := [0,4,10,11,14,15,18,19,25]
private def p28_5_3_b : List Nat := [4,9,14,17,19,22,24]
private theorem p28_5_3_s : chkChunk 28 (5^2) (3^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_5_3_u : chkUnc 28 (5^2) (3^2) 1037161385630405 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_5_3_m : chkB28 5 3 1037161384784 1037161386477 55777438309807 55777440190168 464884191899838 464884220257492 2905 p28_5_3_a p28_5_3_b = true := by decide +kernel
private theorem p28_5_3_h : chkH28 (5^2) (3^2) 200000 39934655 464884191899838 464884220257492 1037161385630405 1000000000000000 2905 21561174 p28_5_3_a p28_5_3_b = true := by decide +kernel
private theorem runge_closed_k28_d2_5_3 : NoRungeSol 28 5 3 2 := k28_close p28_5_3_s p28_5_3_u p28_5_3_m p28_5_3_h
private def p28_6_1_a : List Nat := [0,1,4,5,6,23,24,25,28]
private def p28_6_1_b : List Nat := [0,1,4,5,6,9,10,11,14,15,16,19,20,21,24]
private theorem p28_6_1_s : chkChunk 28 (6^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_6_1_u : chkUnc 28 (6^2) (1^2) 1136533476009724 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_6_1_m : chkB28 6 1 1136533475082 1136533476937 12902809281805 12902809716755 1098718131985764 1098718157775796 6865 p28_6_1_a p28_6_1_b = true := by decide +kernel
private theorem p28_6_1_h : chkH28 (6^2) (1^2) 200000 39934655 1098718131985764 1098718157775796 1136533476009724 1000000000000000 6865 33146918 p28_6_1_a p28_6_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_6_1 : NoRungeSol 28 6 1 2 := k28_close p28_6_1_s p28_6_1_u p28_6_1_m p28_6_1_h
private def p28_6_5_a : List Nat := [0,1,3,4,5,24,25,26,28]
private def p28_6_5_b : List Nat := [2,7,12,16,17,21,22]
private theorem p28_6_5_s : chkChunk 28 (6^2) (5^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_6_5_u : chkUnc 28 (6^2) (5^2) 1013108136507174 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_6_5_m : chkB28 6 5 1013108135680 1013108137334 81190859707224 81190862444572 237274479371335 237274518287169 1482 p28_6_5_a p28_6_5_b = true := by decide +kernel
private theorem p28_6_5_h : chkH28 (6^2) (5^2) 200000 39934655 237274479371335 237274518287169 1013108136507174 1000000000000000 1482 15403718 p28_6_5_a p28_6_5_b = true := by decide +kernel
private theorem runge_closed_k28_d2_6_5 : NoRungeSol 28 6 5 2 := k28_close p28_6_5_s p28_6_5_u p28_6_5_m p28_6_5_h
private def p28_10_1_a : List Nat := [0,3,5,8,13,16,21,24,26]
private def p28_10_1_b : List Nat := [3,8,13,14,18,23,24]
private theorem p28_10_1_s : chkChunk 28 (10^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_10_1_u : chkUnc 28 (10^2) (1^2) 1178768634793587 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_10_1_m : chkB28 10 1 1178768633832 1178768635755 7196856608737 7196856851273 1951163134562329 1951163175717114 12193 p28_10_1_a p28_10_1_b = true := by decide +kernel
private theorem p28_10_1_h : chkH28 (10^2) (1^2) 200000 39934655 1951163134562329 1951163175717114 1178768634793587 1000000000000000 12193 44171973 p28_10_1_a p28_10_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_10_1 : NoRungeSol 28 10 1 2 := k28_close p28_10_1_s p28_10_1_u p28_10_1_m p28_10_1_h
private def p28_10_3_a : List Nat := [0,6,7,8,14,15,21,22,23]
private def p28_10_3_b : List Nat := [4,7,9,14,19,22,24]
private theorem p28_10_3_s : chkChunk 28 (10^2) (3^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_10_3_u : chkUnc 28 (10^2) (3^2) 1089804211305920 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_10_3_m : chkB28 10 3 1089804210417 1089804212195 25259472904730 25259473756015 1571401081010177 1571401127946140 9819 p28_10_3_a p28_10_3_b = true := by decide +kernel
private theorem p28_10_3_h : chkH28 (10^2) (3^2) 200000 39934655 1571401081010177 1571401127946140 1089804211305920 1000000000000000 9819 39640903 p28_10_3_a p28_10_3_b = true := by decide +kernel
private theorem runge_closed_k28_d2_10_3 : NoRungeSol 28 10 3 2 := k28_close p28_10_3_s p28_10_3_u p28_10_3_m p28_10_3_h
private def p28_15_1_a : List Nat := [0,5,7,12,17,22,24]
private def p28_15_1_b : List Nat := [3,8,9,13,18,19,23]
private theorem p28_15_1_s : chkChunk 28 (15^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_15_1_u : chkUnc 28 (15^2) (1^2) 1213407062852506 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_15_1_m : chkB28 15 1 1213407061862 1213407063843 4527888217214 4527888369872 3010916305275169 3010916365728258 18815 p28_15_1_a p28_15_1_b = true := by decide +kernel
private theorem p28_15_1_h : chkH28 (15^2) (1^2) 200000 39934655 3010916305275169 3010916365728258 1213407062852506 1000000000000000 18815 54871818 p28_15_1_a p28_15_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_15_1 : NoRungeSol 28 15 1 2 := k28_close p28_15_1_s p28_15_1_u p28_15_1_m p28_15_1_h
private def p28_15_2_a : List Nat := [0,2,7,10,12,17,19,22,27]
private def p28_15_2_b : List Nat := [1,6,11,13,16,21,23]
private theorem p28_15_2_s : chkChunk 28 (15^2) (2^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_15_2_u : chkUnc 28 (15^2) (2^2) 1154793620345582 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_15_2_m : chkB28 15 2 1154793619403 1154793621288 9998387799435 9998388136498 2838392448160225 2838392511240852 17737 p28_15_2_a p28_15_2_b = true := by decide +kernel
private theorem p28_15_2_h : chkH28 (15^2) (2^2) 200000 39934655 2838392448160225 2838392511240852 1154793620345582 1000000000000000 17737 53276567 p28_15_2_a p28_15_2_b = true := by decide +kernel
private theorem runge_closed_k28_d2_15_2 : NoRungeSol 28 15 2 2 := k28_close p28_15_2_s p28_15_2_u p28_15_2_m p28_15_2_h
private def p28_30_1_a : List Nat := [0,5,10,19,24]
private def p28_30_1_b : List Nat := [3,8,9,13,14,18,23]
private theorem p28_30_1_s : chkChunk 28 (30^2) (1^2) 0 700 28 1600 = true := by decide +kernel
private theorem p28_30_1_u : chkUnc 28 (30^2) (1^2) 1274995526680975 1000000000000000 k28_all_unc = true := by decide +kernel
private theorem p28_30_1_m : chkB28 30 1 1274995525641 1274995527721 2050507753751 2050507822855 6178091550591027 6178091669114605 38607 p28_30_1_a p28_30_1_b = true := by decide +kernel
private theorem p28_30_1_h : chkH28 (30^2) (1^2) 200000 39934655 6178091550591027 6178091669114605 1274995526680975 1000000000000000 38607 78600838 p28_30_1_a p28_30_1_b = true := by decide +kernel
private theorem runge_closed_k28_d2_30_1 : NoRungeSol 28 30 1 2 := k28_close p28_30_1_s p28_30_1_u p28_30_1_m p28_30_1_h
private theorem runge_d2_k28_full_closure : ∀ p ∈ liveRungeD2 28, NoRungeSol 28 p.1 p.2 2 := by
  intro p hp; rcases p with ⟨A, B⟩
  simp only [liveRungeD2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact runge_closed_k28_d2_2_1
  · exact runge_closed_k28_d2_3_1
  · exact runge_closed_k28_d2_3_2
  · exact runge_closed_k28_d2_5_1
  · exact runge_closed_k28_d2_5_2
  · exact runge_closed_k28_d2_5_3
  · exact runge_closed_k28_d2_6_1
  · exact runge_closed_k28_d2_6_5
  · exact runge_closed_k28_d2_10_1
  · exact runge_closed_k28_d2_10_3
  · exact runge_closed_k28_d2_15_1
  · exact runge_closed_k28_d2_15_2
  · exact runge_closed_k28_d2_30_1

private def L_rec : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.lcm (L_rec k) (k + 1)
private abbrev defM (s k : Nat) : Nat := pI s k / lI s k
private abbrev redM (m n k : Nat) : Nat := defM m k / Nat.gcd (defM m k) (defM n k)
private abbrev redN (m n k : Nat) : Nat := defM n k / Nat.gcd (defM m k) (defM n k)
private abbrev vp (p n : Nat) : Nat := n.factorization p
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
private theorem dRMD {m n k : Nat} (hk : 1 <= k) :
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
    dRMD hk, hprod⟩
private def liveRungeD3 : Nat -> List (Nat × Nat)
  | 9 | 15 | 18 | 21 | 27 => [(2, 1)]
  | _ => []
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
          else (d == 2 && (liveRungeD2 k).contains (A, B)) ||
               (d == 3 && (liveRungeD3 k).contains (A, B))
private lemma rungeCheckB_ok : rungeCheckB = true := by decide
private theorem rPRm {k a b A B d : Nat}
    (hk5 : 5 <= k) (hk28 : k <= 28) (hd2 : 2 <= d) (hdk : d ∣ k)
    (hb1 : 1 <= b) (hba : b < a) (hcop : Nat.Coprime a b) (hdvd : k * a * b ∣ L_nat k)
    (ha : a = A ^ d) (hb : b = B ^ d) :
    (d = 2 ∧ (A, B) ∈ liveRungeD2 k) ∨ (d = 3 ∧ (A, B) ∈ liveRungeD3 k) := by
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

private theorem runge_d2_18_28_leaf (m n k : Nat) (hk : k = 18 ∨ k = 28) (hsep : n + k <= m)
    (hex : ∃ A B : Nat, Nat.Coprime A B ∧ B ^ 2 * pI m k = A ^ 2 * pI n k) :
    lI m k ≠ lI n k := by
  intro heq
  rcases hex with ⟨A, B, hcop, heqP⟩
  have hk5 : 5 <= k := by rcases hk with rfl | rfl <;> decide
  have hk28 : k <= 28 := by rcases hk with rfl | rfl <;> decide
  have hdk : 2 ∣ k := by rcases hk with rfl | rfl <;> decide
  obtain ⟨ha, hb⟩ := coprime_pow_eq_red (by omega) hsep (le_rfl : 2 <= 2) hcop heqP heq
  obtain ⟨hb1, hba, hrcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  have hlive : (A, B) ∈ liveRungeD2 k := by
    rcases rPRm hk5 hk28 (le_rfl : 2 <= 2) hdk hb1 hba hrcop hdvd ha hb with ⟨_, hm⟩ | ⟨h3, _⟩
    · exact hm
    · omega
  rcases hk with rfl | rfl
  · simp only [liveRungeD2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlive
    rcases hlive with ⟨rfl, rfl⟩
    exact runge_d2_k18_full_closure m n hsep heqP
  · exact runge_d2_k28_full_closure (A, B) hlive m n hsep heqP

end OMA677Runge1828

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro m n k hk hsep hex
  exact OMA677Runge1828.runge_d2_18_28_leaf m n k hk hsep hex
