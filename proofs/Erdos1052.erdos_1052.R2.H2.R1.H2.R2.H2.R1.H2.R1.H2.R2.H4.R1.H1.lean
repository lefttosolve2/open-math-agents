import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1

open Finset

namespace SquareShift

/-- An extra factor of three must be supplied by the binary part unless the
odd exceptional prime could itself be a prime divisor congruent to 2 modulo 3. -/
private def reserve (z : ℕ) := if z % 3 = 1 ∨ z % 4 = 3 then 3 else 1

/-- Evaluate `minFac` by structural recursion in the finite certificate. -/
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n.minFac
  | k+1, d => if n % d = 0 then d else if n < d*d then n else trial n k (d+1)

private lemma trial_eq (n k d : ℕ) (lo : 2 ≤ d) (le : d ≤ n.minFac) :
    trial n k d = n.minFac := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    next h => exact le_antisymm le (Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero h))
    next miss =>
      have pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at miss)
      split
      next large =>
        have pr : Nat.Prime n := by
          by_contra np
          have hi := Nat.minFac_sq_le_self pos np
          nlinarith [Nat.mul_le_mul le le]
        exact pr.minFac_eq.symm
      next =>
        apply ih _ (by omega)
        exact Nat.lt_of_le_of_ne le (fun eq => miss (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.minFac_dvd n)))

private def fast (n : ℕ) := trial n 1200 2

private lemma fast_eq (n : ℕ) (hn : n ≠ 1) : fast n = n.minFac :=
  trial_eq _ _ _ le_rfl (Nat.minFac_prime hn).two_le

/-- Each prime taken out of the remaining product contributes its successor.
The test only rejects a repeated demand for the same prime. -/
private def checkShift (z : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, m, used =>
    if m = 1 then true
    else if 2 ∣ m then checkShift z k (m/2) used
    else if z ∣ m then checkShift z k (m/z) used
    else if fast m ∈ used then false
    else checkShift z k (m / fast m * (fast m + 1)) (fast m :: used)

private def allowed (z : ℕ) := z = 5 ∨ z = 11 ∨ z = 181
private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private def good (z : ℕ) : Bool :=
  if fast z = z then if checkShift z 32 (reserve z * (z^2 + 1)) [] then decide (allowed z) else true
  else true

private lemma forced {z a e m q : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (zp : z.Prime)
    (bal : m ∣ 2^a * z^e * ∏ p ∈ S,p) (qp : q.Prime) (ne : q ≠ 2) (nz : q ≠ z)
    (dv : q ∣ m) : q ∈ S := by
  have ds := (qp.dvd_mul.mp (dv.trans bal)).resolve_left fun d =>
    (qp.dvd_mul.mp d).elim (fun r => ne ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      (qp.dvd_of_dvd_pow r))) (fun r => nz ((Nat.prime_dvd_prime_iff_eq qp zp).mp (qp.dvd_of_dvd_pow r)))
  obtain ⟨p,hp,hq⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp ds
  exact (Nat.prime_dvd_prime_iff_eq qp (pr p hp).1).mp hq ▸ hp

private lemma sound {z a e : ℕ} (zp : z.Prime) (k m : ℕ) (used : List ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (fresh : ∀ p ∈ S, p ∉ used)
    (bal : m * (∏ p ∈ S,(p+1)) ∣ 2^a * z^e * ∏ p ∈ S,p) :
    checkShift z k m used = true := by
  induction k generalizing m used S with
  | zero => rfl
  | succ k ih =>
    rw [checkShift]
    split
    · rfl
    next h1 =>
      split
      next even =>
        apply ih _ _ _ pr fresh
        exact (Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd even) _).trans bal
      next odd =>
        split
        next dz =>
          apply ih _ _ _ pr fresh
          exact (Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd dz) _).trans bal
        next nz =>
          let q := m.minFac
          have qp : q.Prime := Nat.minFac_prime h1
          have dv : q ∣ m := Nat.minFac_dvd _
          have inS : q ∈ S := forced pr zp ((dvd_mul_right _ _).trans bal) qp
            (fun eq => odd (eq ▸ dv)) (fun eq => nz (eq ▸ dv)) dv
          rw [fast_eq m h1,if_neg (fresh q inS)]
          refine ih _ _ (S.erase q) (fun p hp => pr p (mem_of_mem_erase hp)) ?_ ?_
          · intro p hp
            simpa only [List.mem_cons,not_or] using
              And.intro (mem_erase.mp hp).1 (fresh p (mem_of_mem_erase hp))
          · rw [←mul_prod_erase S (fun p => p+1) inS,←mul_prod_erase S (fun p => p) inS] at bal
            apply Nat.dvd_of_mul_dvd_mul_left qp.pos
            rw [←mul_assoc,←mul_assoc,Nat.mul_div_cancel' dv,mul_assoc m,
              mul_left_comm q (2^a*z^e)]
            exact bal

private lemma mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  have aux (L : List ℕ) (hL : L.prod % 3 = 2) : ∃ p ∈ L, p % 3 = 2 := by
    induction L with
    | nil => simp at hL
    | cons q L ih =>
      rw [List.prod_cons,Nat.mul_mod] at hL
      by_cases r : q % 3 = 2
      · exact ⟨q,List.mem_cons_self,r⟩
      have hh : L.prod % 3 = 2 := by
        rcases (by omega : q % 3 = 0 ∨ q % 3 = 1) with z | o
        · simp [z] at hL
        · simpa [o] using hL
      obtain ⟨p,hm,hp⟩ := ih hh
      exact ⟨p,List.mem_cons_of_mem q hm,hp⟩
  have hn : n ≠ 0 := by omega
  obtain ⟨p,hp,r⟩ := aux n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn])
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,(Nat.mem_primeFactorsList hn).mp hp |>.2,r⟩

private lemma avoid {z a : ℕ} (zp : z.Prime) (hz : z%4 = 3) : ¬ z ∣ 2^(a+a)+1 := by
  have : Fact z.Prime := ⟨zp⟩
  intro h
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at zero
  rw [pow_add] at zero
  exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(2:ZMod z)^a,(eq_neg_of_add_eq_zero_left zero).symm⟩) hz

private lemma seed {z a e : ℕ} {S : Finset ℕ} (zp : z.Prime) (ha : 5 ≤ a) (he : e % 4 = 2)
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (2^a+1)*(z^e+1)*(∏ p∈S,(p+1)) = 2^(a+1)*z^e*∏ p∈S,p) :
    ∃ T ⊆ S, reserve z * (z^2+1) * (∏ p∈T,(p+1)) ∣ 2^(a+1)*z^e*∏ p∈T,p := by
  have sq : z^2+1 ∣ z^e+1 := by
    have h : Odd (e/2) := Nat.odd_iff.mpr (by omega)
    have d := h.nat_add_dvd_pow_add_pow (z^2) 1
    rwa [one_pow,←pow_mul,show 2*(e/2)=e by omega] at d
  have direct (r : reserve z ∣ 2^a+1) :
      ∃ T ⊆ S, reserve z * (z^2+1) * (∏ p∈T,(p+1)) ∣ 2^(a+1)*z^e*∏ p∈T,p := by
    exact ⟨S,Subset.rfl,bal ▸ Nat.mul_dvd_mul_right (Nat.mul_dvd_mul r sq) _⟩
  by_cases test : z % 3 = 1 ∨ z % 4 = 3
  swap
  · apply direct
    rw [reserve,if_neg test]
    exact one_dvd _
  rcases Nat.even_or_odd a with ⟨t,ht⟩ | odd
  swap
  · apply direct
    rw [reserve,if_pos test]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have m : (2^a+1)%3 = 2 := by
    rw [ht,←two_mul,pow_mul]
    have one := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow t
    rw [one_pow] at one
    exact one.add_right 1
  obtain ⟨q,qp,dq,r⟩ := mod_three m
  have nq : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp dq)
  have nz : q ≠ z := by
    rintro rfl
    rcases test with c | c
    · omega
    · rw [ht] at dq
      exact avoid qp c dq
  have member := forced pr zp (dvd_of_eq bal) qp nq nz ((dq.mul_right _).mul_right _)
  refine ⟨S.erase q,erase_subset _ _,?_⟩
  rw [reserve,if_pos test]
  rw [←mul_prod_erase S (fun p => p+1) member,←mul_prod_erase S (fun p => p) member,
    mul_left_comm (2^(a+1)*z^e) q] at bal
  have d3 : 3 ∣ q+1 := by omega
  apply Nat.dvd_of_mul_dvd_mul_left qp.pos
  rw [←bal]
  convert Nat.mul_dvd_mul (Nat.mul_dvd_mul dq sq)
    (Nat.mul_dvd_mul_right d3 (∏ p∈S.erase q,(p+1))) using 1
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma scan : (List.range 1572).all (fun i => good (i+5)) = true := by decide +kernel

end SquareShift

open SquareShift

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1.H1 := by
  intro z e a S zp lo hi _ he ha pr _ bal
  obtain ⟨T,sub,hT⟩ := seed zp ha he pr bal
  have h := sound zp 32 _ [] T (fun p hp => pr p (sub hp)) (by simp) hT
  have ok := List.all_eq_true.mp scan (z-5) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,good,fast_eq z zp.ne_one,zp.minFac_eq,if_pos rfl,if_pos h] at ok
  exact of_decide_eq_true ok
