import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677RungeHyp2226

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

private def rungeTailBoundOld : Nat -> Nat
  | 18 => 3823692293 | 22 => 83193153121306 | 26 => 9096921134871263507 | 28 => 39934655 | _ => 0

private def hyperbolaTailBound : Nat -> Nat
  | 22 => 198656630 | 26 => 349532460733 | _ => 0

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

private theorem hyperbola_zero_int_trap {Kl_num Kl_den Kh_num Kh_den M val : Nat}
    (_hKld : 0 < Kl_den) (_hKhd : 0 < Kh_den)
    (hlo : Kl_num <= Kl_den * val) (hhi : Kh_den * val <= Kh_num)
    (htrap1 : M * Kl_den < Kl_num) (htrap2 : Kh_num < (M + 1) * Kh_den) : False := by
  have h1 : M < val := Nat.lt_of_mul_lt_mul_left (a := Kl_den) (by rw [mul_comm Kl_den M]; omega)
  have h2 : val < M + 1 := Nat.lt_of_mul_lt_mul_left (a := Kh_den) (by rw [mul_comm Kh_den (M + 1)]; omega)
  omega

private theorem hyperbola_zero_odd_trap {Kl_num Kl_den Kh_num Kh_den M val : Nat}
    (_hKld : 0 < Kl_den) (_hKhd : 0 < Kh_den)
    (hlo : Kl_num <= Kl_den * val) (hhi : Kh_den * val <= Kh_num)
    (hModd : M % 2 = 1) (hValOdd : val % 2 = 1)
    (htrap1 : M * Kl_den < Kl_num) (htrap2 : Kh_num < (M + 2) * Kh_den) : False := by
  have h1 : M < val := Nat.lt_of_mul_lt_mul_left (a := Kl_den) (by rw [mul_comm Kl_den M]; omega)
  have h2 : val < M + 2 := Nat.lt_of_mul_lt_mul_left (a := Kh_den) (by rw [mul_comm Kh_den (M + 2)]; omega)
  omega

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

private def evUMod (isOddT : Bool) (U_p : NPoly) (k M r : Nat) : Nat :=
  let t := Nat.add (Nat.mul 2 r) (Nat.add k 1)
  let s := Nat.mod (Nat.mul t t) M
  let u0 := Nat.mod (Nat.sub (Nat.add M (Nat.mod (evLMod U_p.pos s M) M)) (Nat.mod (evLMod U_p.neg s M) M)) M
  match isOddT with
  | false => u0
  | true => Nat.mod (Nat.mul t u0) M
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
private def s2_22 : EvenOddHalfSpec :=
  ⟨11,256,33,5,5,
   ⟨[0,352497378310,0,67609696,0,256],[6055670906453,0,8111362160,0,226688]⟩,
   ⟨[12389157521837708451840000,21668018076062298043697209,0,31355359404386247301764,0,463278576995462272],
    [0,0,1470309582711394865435644,0,216425162804858318080]⟩,
   463278576995462272,216425162804858318080,99,100,298,27731051040439⟩

private def s2_26 : EvenOddHalfSpec :=
  ⟨13,1024,13,6,6,
   ⟨[0,0,20028771074520,0,792455040,0,1024],[4009810177363845,859585724981100,0,188124705600,0,1497600]⟩,
   ⟨[65538643290521477710233600000000,0,21976983433881472068255902355000,0,4087252484066546468787380800,0,15964983062123304268800],
    [0,63516744296835254702411020575975,0,484777365548314371999490893024,0,13821296668035751044146880]⟩,
   15964983062123304268800,13821296668035751044146880,99,100,382,606461408991417568⟩

private theorem s2_22_cert : s2_22.cert = true := by decide +kernel
private theorem s2_26_cert : s2_26.cert = true := by decide +kernel

private def hypD : Nat := 10000000000000000000000000000
private def hypA : Nat := 100000000000000000000000000

private def chkHyp (S : EvenOddHalfSpec)
    (A B N_zero isOddTrap M yNum uLo eLo alphaLo alphaHi rLo rHi : Nat) : Bool :=
  let DEN := hypD; let ADEN := hypA; let cDen := hypD
  let k := 2 * S.h
  let degUt := 2 * S.degU + 1
  let degEt := 2 * S.degE
  let t_lo := 2 * N_zero + k + 1
  let s_lo := t_lo ^ 2
  let Ad := A ^ 2; let Bd := B ^ 2
  let Kl_num := (DEN - rHi) * A * eLo
  let Kl_den := 2 * DEN * S.g * DEN * S.D
  let Kh_num := cDen * (DEN - rLo) * A * S.cE0 * DEN
  let Kh_den := (2 * cDen - 1) * DEN * S.g * uLo
  let trapOk :=
    match Nat.beq isOddTrap 0 with
    | true => Nat.ble (M * Kl_den + 1) Kl_num && Nat.ble (Kh_num + 1) ((M + 1) * Kh_den)
    | false =>
      Nat.beq (M % 2) 1 && Nat.beq ((A + B) % 2) 1 && Nat.beq (S.g % 2) 1 &&
      Nat.beq (evUMod true S.U_p k 2 0) 1 && Nat.beq (evUMod true S.U_p k 2 1) 1 &&
      Nat.ble (M * Kl_den + 1) Kl_num && Nat.ble (Kh_num + 1) ((M + 2) * Kh_den)
  Nat.ble 1 B && Nat.ble (B + 1) A && Nat.ble S.t0 t_lo &&
  Nat.ble 1 DEN && Nat.ble 1 ADEN && Nat.ble 1 yNum && Nat.ble 1 uLo && Nat.ble 1 eLo &&
  Nat.ble (rHi + 1) DEN && Nat.ble rLo rHi && Nat.ble 2 cDen &&
  npLoB (NPoly.prodSub (evRoots S.h)) DEN yNum S.h s_lo &&
  npLoB S.U_p DEN uLo S.degU s_lo && npHiB S.U_p S.D S.degU s_lo && npLoB S.E_p DEN eLo S.degE s_lo &&
  Nat.ble (Bd * DEN * alphaLo ^ k) (Ad * yNum * ADEN ^ k) &&
  Nat.ble (Ad * DEN * ADEN ^ k) (Bd * yNum * alphaHi ^ k) &&
  Nat.ble (rLo * Ad * S.cE0 * DEN * ADEN ^ degEt) (DEN * Bd * eLo * alphaLo ^ degEt) &&
  Nat.ble (DEN * Bd * S.cE0 * DEN * alphaHi ^ degEt) (rHi * Ad * eLo * ADEN ^ degEt) &&
  Nat.ble (cDen * S.cE0 * DEN ^ 2) (uLo ^ 2 * t_lo ^ (2 * degUt - degEt)) &&
  trapOk

private lemma hyp_tail {S : EvenOddHalfSpec} (hc : S.cert = true)
    {A B N_zero isOddTrap M yNum uLo eLo alphaLo alphaHi rLo rHi : Nat}
    (hcert : chkHyp S A B N_zero isOddTrap M yNum uLo eLo alphaLo alphaHi rLo rHi = true) :
    ∀ m n, N_zero <= n -> B ^ 2 * pI m (2 * S.h) ≠ A ^ 2 * pI n (2 * S.h) := by
  set DEN := hypD; set ADEN := hypA; set cDen := hypD
  unfold chkHyp at hcert; simp only [Bool.and_eq_true, Nat.ble_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hBA⟩, htlo⟩, hDEN⟩, hADEN⟩, hyNum⟩, huLo⟩, heLo⟩,
    hrHi⟩, hrLo⟩, hcDen⟩, hYloB⟩, hUloB⟩, hUhiB⟩, hEloB⟩,
    hALo⟩, hAHi⟩, hRLo⟩, hRHi⟩, hCb⟩, hTrap⟩
  obtain ⟨hh, hD, _, hg, hcE0, hdeg, hCore, _⟩ := evenOddHalf_core S hc
  intro m n hn1 hEqP
  have htx : ∀ x, N_zero <= x -> S.t0 <= 2 * x + 2 * S.h + 1 := fun x hx => by omega
  have hsx : ∀ x, N_zero <= x -> (2 * N_zero + 2 * S.h + 1) ^ 2 <= (2 * x + 2 * S.h + 1) ^ 2 := fun x hx => pl (by omega) 2
  obtain ⟨h, _hh1, hgap, hfl, hfh⟩ := d2_frac_b (k := 2 * S.h) (A := A) (B := B) (g := S.g) (D := S.D)
    (cE0 := S.cE0) (degUt := 2 * S.degU + 1) (degEt := 2 * S.degE) (gap := 1) (N_lo := N_zero)
    (DEN := DEN) (ADEN := ADEN) (yNum := yNum) (uLo := uLo) (eLo := eLo)
    (alphaLo := alphaLo) (alphaHi := alphaHi) (rLo := rLo) (rHi := rHi) (cDen := cDen)
    (Y := fun x => S.D ^ 2 * 2 ^ (2 * S.h) * pI x (2 * S.h))
    (U := fun x => (2 * x + 2 * S.h + 1) * S.U_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (E := fun x => S.E_p.eval ((2 * x + 2 * S.h + 1) ^ 2))
    (scaleY := S.D ^ 2 * 2 ^ (2 * S.h))
    (by omega) hB1 (by omega) hg hD hcE0 hDEN hADEN hyNum huLo heLo (by omega) hrLo hcDen hdeg
    (fun _ => rfl) (mpos (pp hD) (pp (by decide)))
    (fun x hx => (hCore x (htx x hx)).1) (fun x hx => (hCore x (htx x hx)).2.2.1)
    (fun x hx => (hCore x (htx x hx)).2.2.2.1)
    (fun x hx => even_Y_lo (D := S.D) (h := S.h) hYloB (hsx x hx)) (fun x _ => even_Y_hi S.D S.h x)
    (fun x hx => mul_t_lo (np_lo_ok hDEN hUloB (hsx x hx)).2)
    (fun x hx => mul_t_hi (np_hi_ok hUhiB (hsx x hx)))
    (fun x hx => by rw [pow_mul]; exact (np_lo_ok hDEN hEloB (hsx x hx)).2)
    (fun x hx => (hCore x (htx x hx)).2.2.2.2.1)
    hALo hAHi hRLo hRHi hCb hn1 hEqP
  simp only [pow_one] at hfl hfh
  have hKld : 0 < 2 * DEN * S.g * DEN * S.D := mpos (mpos3 (mpos (by decide) hDEN) hg hDEN) hD
  have hKhd : 0 < (2 * cDen - 1) * DEN * S.g * uLo := mpos3 (mpos (by omega) hDEN) hg huLo
  dsimp only [DEN, ADEN, cDen] at hfl hfh hKld hKhd
  cases hodd : Nat.beq isOddTrap 0 with
  | true =>
    rw [hodd] at hTrap; simp only [Bool.and_eq_true, Nat.ble_eq] at hTrap
    exact hyperbola_zero_int_trap (M := M) hKld hKhd hfl hfh (by omega) (by omega)
  | false =>
    rw [hodd] at hTrap; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hTrap
    rcases hTrap with ⟨⟨⟨⟨⟨⟨hModd, hABodd⟩, hgodd⟩, hu0⟩, hu1⟩, ht1⟩, ht2⟩
    have hm_ge : N_zero <= m := by
      have hYnYm : pI n (2 * S.h) < pI m (2 * S.h) := by
        have h1 : B ^ 2 * pI n (2 * S.h) < B ^ 2 * pI m (2 * S.h) := by
          rw [hEqP]; exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (pIps n (2 * S.h))
        exact Nat.lt_of_mul_lt_mul_left h1
      have := (pIsm (by omega)).lt_iff_lt.mp hYnYm; omega
    have hUn_odd : ((2 * n + 2 * S.h + 1) * S.U_p.eval ((2 * n + 2 * S.h + 1) ^ 2)) % 2 = 1 := by
      rw [evalUMod_eq_evenOddHalf (by decide) (hCore n (htx n hn1)).2.2.2.2.2.2]
      have hrm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hrm with h0 | h1
      · simp [h0, hu0]
      · simp [h1, hu1]
    have hUm_odd : ((2 * m + 2 * S.h + 1) * S.U_p.eval ((2 * m + 2 * S.h + 1) ^ 2)) % 2 = 1 := by
      rw [evalUMod_eq_evenOddHalf (by decide) (hCore m (htx m hm_ge)).2.2.2.2.2.2]
      have hrm : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hrm with h0 | h1
      · simp [h0, hu0]
      · simp [h1, hu1]
    have hh_odd : h % 2 = 1 := by
      have hm2 := congrArg (· % 2) hgap
      rw [Nat.add_mod, Nat.mul_mod B, Nat.mul_mod S.g, Nat.mul_mod A, hUm_odd, hUn_odd, hgodd] at hm2
      simp only [mul_one, one_mul, Nat.mod_mod] at hm2
      omega
    have hval_odd : (h * (2 * n + 2 * S.h + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hh_odd]; omega
    exact hyperbola_zero_odd_trap (M := M) hKld hKhd hfl hfh hModd hval_odd (by omega) (by omega)


private theorem h22_2_1_c : chkHyp s2_22 2 1 134963029 1 29093902568803 9999999999999756931398335111 2559999999999968887218986894101 4632785769954593015786737395173483475966153209 106504108943996150147219111 106504108943996385490899408 4694654553308449781309490502 4694654553308613721574233821 = true := by decide +kernel
private theorem runge_d2_k22_hyperbola_2_1 {m n : Nat} (hn : 134963029 <= n) : 1^2 * pI m 22 ≠ 2^2 * pI n 22 := hyp_tail s2_22_cert h22_2_1_c m n hn
private theorem h22_3_1_c : chkHyp s2_22 3 1 198656630 0 57445019698673 9999999999999887810453658315 2559999999999985639738068264288 4632785769954609009869660077668139064198472272 110503150339646613299906693 110503150339646726002618566 3016505251739743928529490679 3016505251739792547930726797 = true := by decide +kernel
private theorem runge_d2_k22_hyperbola_3_1 {m n : Nat} (hn : 198656630 <= n) : 1^2 * pI m 22 ≠ 3^2 * pI n 22 := hyp_tail s2_22_cert h22_3_1_c m n hn
private theorem h22_3_2_c : chkHyp s2_22 3 2 189890836 1 29404007661731 9999999999999877213532741310 2559999999999984283332190887661 4632785769954607714872294356042599128271392218 103754823579391835013070468 103754823579391950828418181 6425404079228526604044029043 6425404079228639949490461929 = true := by decide +kernel
private theorem runge_d2_k22_hyperbola_3_2 {m n : Nat} (hn : 189890836 <= n) : 2^2 * pI m 22 ≠ 3^2 * pI n 22 := hyp_tail s2_22_cert h22_3_2_c m n hn
private theorem h22_6_1_c : chkHyp s2_22 6 1 193548138 1 141218612365067 9999999999999881810057046392 2559999999999984871687301938213 4632785769954608276590826859688328855153701273 117690395624285207666072892 117690395624285334118992393 1416145011515908154973003769 1416145011515932200891919362 = true := by decide +kernel
private theorem runge_d2_k22_hyperbola_6_1 {m n : Nat} (hn : 193548138 <= n) : 1^2 * pI m 22 ≠ 6^2 * pI n 22 := hyp_tail s2_22_cert h22_6_1_c m n hn
private theorem h26_2_1_c : chkHyp s2_26 2 1 35029673799 0 630781425264489632 9999999999999999994040721357 10239999999999999996948849335295 159649830621233042659841039986806944768778141039929 105476607648164667365501540 105476607648164667370336652 4740387571695857320960517151 4740387571695857325240358769 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_2_1 {m n : Nat} (hn : 35029673799 <= n) : 1^2 * pI m 26 ≠ 2^2 * pI n 26 := hyp_tail s2_26_cert h26_2_1_c m n hn
private theorem h26_3_1_c : chkHyp s2_26 3 1 71113305809 0 1247885704567686274 9999999999999999998554013817 10239999999999999999259655074426 159649830621233042681167383244511226161371977972695 108818224346331673747489424 108818224346331673748699807 3063212392369552533788543375 3063212392369552534459603785 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_3_1 {m n : Nat} (hn : 71113305809 <= n) : 1^2 * pI m 26 ≠ 3^2 * pI n 26 := hyp_tail s2_26_cert h26_3_1_c m n hn
private theorem h26_3_2_c : chkHyp s2_26 3 2 349532460733 0 636474469877607153 9999999999999999999940146321 10239999999999999999969354916352 159649830621233042687717177622519356514305277358131 103168111653072444795431440 103168111653072444795478940 6461945033059182655673855175 6461945033059182655732452073 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_3_2 {m n : Nat} (hn : 349532460733 <= n) : 2^2 * pI m 26 ≠ 3^2 * pI n 26 := hyp_tail s2_26_cert h26_3_2_c m n hn
private theorem h26_5_1_c : chkHyp s2_26 5 1 55406417161 0 2468411633876453918 9999999999999999997617978134 10239999999999999998780404804695 159649830621233042676744399700039636988366227280781 113179279115278663259541321 113179279115278663261615134 1767107915542474533902875397 1767107915542474534540594039 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_5_1 {m n : Nat} (hn : 55406417161 <= n) : 1^2 * pI m 26 ≠ 5^2 * pI n 26 := hyp_tail s2_26_cert h26_5_1_c m n hn
private theorem h26_5_2_c : chkHyp s2_26 5 2 61830532954 0 1880559463192402606 9999999999999999998087242564 10239999999999999999020668192783 159649830621233042678961781888363553334812468675062 107302729618312696342717493 107302729618312696344296294 3727770965592793850148245739 3727770965592793851228508223 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_5_2 {m n : Nat} (hn : 61830532954 <= n) : 2^2 * pI m 26 ≠ 5^2 * pI n 26 := hyp_tail s2_26_cert h26_5_2_c m n hn
private theorem h26_5_3_c : chkHyp s2_26 5 3 63284372259 0 1268609800716559858 9999999999999999998174117081 10239999999999999999065147945486 159649830621233042679372283930182298377446801400354 104007651103612226171385216 104007651103612226172846030 5768806367930385523079145695 5768806367930385524674947866 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_5_3 {m n : Nat} (hn : 63284372259 <= n) : 3^2 * pI m 26 ≠ 5^2 * pI n 26 := hyp_tail s2_26_cert h26_5_3_c m n hn
private theorem h26_6_1_c : chkHyp s2_26 6 1 36766591547 1 3075436652759386567 9999999999999999994590474928 10239999999999999997230323163204 159649830621233042662438751845661157575288200503281 114777771543479860303488523 114777771543479860308264626 1452081395425336084108535699 1452081395425336085298599632 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_6_1 {m n : Nat} (hn : 36766591547 <= n) : 1^2 * pI m 26 ≠ 6^2 * pI n 26 := hyp_tail s2_26_cert h26_6_1_c m n hn
private theorem h26_6_5_c : chkHyp s2_26 6 5 130194029355 0 641402209286394538 9999999999999999999568596422 10239999999999999999779121368064 159649830621233042685961519030707400918585607029466 101412354311404522973165100 101412354311404522973501636 8217276277547371930212492948 8217276277547371930749564224 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_6_5 {m n : Nat} (hn : 130194029355 <= n) : 5^2 * pI m 26 ≠ 6^2 * pI n 26 := hyp_tail s2_26_cert h26_6_5_c m n hn
private theorem h26_10_1_c : chkHyp s2_26 10 1 54007477437 1 5494152692533929565 9999999999999999997492978299 10239999999999999998716404889509 159649830621233042676153746779027803204731487902032 119377664171443650608017071 119377664171443650610319244 837677640068291898675687131 837677640068291898993854201 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_10_1 {m n : Nat} (hn : 54007477437 <= n) : 1^2 * pI m 26 ≠ 10^2 * pI n 26 := hyp_tail s2_26_cert h26_10_1_c m n hn
private theorem h26_10_3_c : chkHyp s2_26 10 3 61273313032 1 4356647552852115895 9999999999999999998052295119 10239999999999999999002775100987 159649830621233042678796647186157968894487241245711 109703742078629076415605749 109703742078629076417249370 2734637801005711868326315427 2734637801005711869133259359 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_10_3 {m n : Nat} (hn : 61273313032 <= n) : 3^2 * pI m 26 ≠ 10^2 * pI n 26 := hyp_tail s2_26_cert h26_10_3_c m n hn
private theorem h26_15_1_c : chkHyp s2_26 15 1 120325227303 0 8507809254746289898 9999999999999999999494928925 10239999999999999999741403609645 159649830621233042685613423191520142707532779908950 123159681861224845706834757 123159681861224845707313253 541302686554403660362477508 541302686554403660403897803 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_15_1 {m n : Nat} (hn : 120325227303 <= n) : 1^2 * pI m 26 ≠ 15^2 * pI n 26 := hyp_tail s2_26_cert h26_15_1_c m n hn
private theorem h26_15_2_c : chkHyp s2_26 15 2 70317717290 1 7967594438510071691 9999999999999999998521108369 10239999999999999999242807485147 159649830621233042681011897447523165244351203354197 116764925045793194391347794 116764925045793194392676123 1141895421771925895501975242 1141895421771925895757823794 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_15_2 {m n : Nat} (hn : 70317717290 <= n) : 2^2 * pI m 26 ≠ 15^2 * pI n 26 := hyp_tail s2_26_cert h26_15_2_c m n hn
private theorem h26_30_1_c : chkHyp s2_26 30 1 78468836125 1 17527784029679005841 9999999999999999998812396532 10239999999999999999391947024832 159649830621233042682388300908342241258950081098043 129904654417491958159408864 129904654417491958160595598 256598452786807336521934804 256598452786807336568103326 = true := by decide +kernel
private theorem runge_d2_k26_hyperbola_30_1 {m n : Nat} (hn : 78468836125 <= n) : 1^2 * pI m 26 ≠ 30^2 * pI n 26 := hyp_tail s2_26_cert h26_30_1_c m n hn
private theorem runge_d2_k22_hyperbola_collapse :
    ∀ p ∈ liveRungeD2 22, ∀ m n, hyperbolaTailBound 22 <= n ->
      p.2 ^ 2 * pI m 22 ≠ p.1 ^ 2 * pI n 22 := by
  intro p hp m n hn; rcases p with ⟨A, B⟩
  simp only [hyperbolaTailBound] at hn
  simp only [liveRungeD2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact runge_d2_k22_hyperbola_2_1 (by omega)
  · exact runge_d2_k22_hyperbola_3_1 (by omega)
  · exact runge_d2_k22_hyperbola_3_2 (by omega)
  · exact runge_d2_k22_hyperbola_6_1 (by omega)

private theorem runge_d2_k26_hyperbola_collapse :
    ∀ p ∈ liveRungeD2 26, ∀ m n, hyperbolaTailBound 26 <= n ->
      p.2 ^ 2 * pI m 26 ≠ p.1 ^ 2 * pI n 26 := by
  intro p hp m n hn; rcases p with ⟨A, B⟩
  simp only [hyperbolaTailBound] at hn
  simp only [liveRungeD2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact runge_d2_k26_hyperbola_2_1 (by omega)
  · exact runge_d2_k26_hyperbola_3_1 (by omega)
  · exact runge_d2_k26_hyperbola_3_2 (by omega)
  · exact runge_d2_k26_hyperbola_5_1 (by omega)
  · exact runge_d2_k26_hyperbola_5_2 (by omega)
  · exact runge_d2_k26_hyperbola_5_3 (by omega)
  · exact runge_d2_k26_hyperbola_6_1 (by omega)
  · exact runge_d2_k26_hyperbola_6_5 (by omega)
  · exact runge_d2_k26_hyperbola_10_1 (by omega)
  · exact runge_d2_k26_hyperbola_10_3 (by omega)
  · exact runge_d2_k26_hyperbola_15_1 (by omega)
  · exact runge_d2_k26_hyperbola_15_2 (by omega)
  · exact runge_d2_k26_hyperbola_30_1 (by omega)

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

private theorem runge_d2_22_26_hyp_leaf (m n k : Nat)
    (hk : (k = 22 ∧ 198656630 <= n) ∨ (k = 26 ∧ 349532460733 <= n)) (hsep : n + k <= m)
    (hex : ∃ A B : Nat, Nat.Coprime A B ∧ B ^ 2 * pI m k = A ^ 2 * pI n k) :
    lI m k ≠ lI n k := by
  intro heq
  rcases hex with ⟨A, B, hcop, heqP⟩
  have hk5 : 5 <= k := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hk28 : k <= 28 := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdk : 2 ∣ k := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨ha, hb⟩ := coprime_pow_eq_red (by omega) hsep (le_rfl : 2 <= 2) hcop heqP heq
  obtain ⟨hb1, hba, hrcop, hdvd, _⟩ := rDRS (by omega) hsep heq
  have hlive : (A, B) ∈ liveRungeD2 k := by
    rcases rPRm hk5 hk28 (le_rfl : 2 <= 2) hdk hb1 hba hrcop hdvd ha hb with ⟨_, hm⟩ | ⟨h3, _⟩
    · exact hm
    · omega
  rcases hk with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact runge_d2_k22_hyperbola_collapse (A, B) hlive m n hn heqP
  · exact runge_d2_k26_hyperbola_collapse (A, B) hlive m n hn heqP

end OMA677RungeHyp2226

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro m n k hk hsep hex
  exact OMA677RungeHyp2226.runge_d2_22_26_hyp_leaf m n k hk hsep hex
