import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Research.LeastProgressionCutoffs
import Research.LongSophieGermainProgressions

/-!
# Two-prime refinements of specified Sophie Germain progressions

For each of six fixed progressions we determine the largest possible first
available shift after adjoining two distinct prime factors to the modulus.
Five offsets that were coprime to the old modulus certify the upper bound.
Any two primes covering all five would have to cover some triple with one
prime, but the gcd of that triple’s differences has only old prime factors.
-/

set_option Elab.async false

namespace PrimeShiftRefinements

/-- A prime that hits all shifts in T divides every difference within T.
The gcd is zero when T has at most one member. -/
def differenceGCD (T : Finset ℕ) : ℕ :=
  (T ×ˢ T).gcd fun z => z.1-z.2

private theorem dvd_differenceGCD {p b : ℕ} {T : Finset ℕ} (hit : ∀ x ∈ T, p ∣ b+x) :
    p ∣ differenceGCD T := by
  apply Finset.dvd_gcd_iff.mpr
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
  exact (Nat.ModEq.add_left_cancel' b ((Nat.modEq_zero_iff_dvd.mpr (hit _ hy)).trans
    (Nat.modEq_zero_iff_dvd.mpr (hit _ hx)).symm)).dvd'

/-- When every bipartition has a side whose differences have only old
prime factors, no two new primes can cover T. -/
theorem uncovered_by_two {T : Finset ℕ} {d b p q e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : ¬p ∣ d) (hqd : ¬q ∣ d)
    (obstruction : ∀ A ∈ T.powerset, differenceGCD A ∣ d^e ∨ differenceGCD (T \ A) ∣ d^e) :
    ∃ t ∈ T, ¬p ∣ b+t ∧ ¬q ∣ b+t := by
  by_contra! cover
  let A := T.filter fun t => p ∣ b+t
  rcases obstruction A (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) with old | old
  · apply hpd (hp.dvd_of_dvd_pow (dvd_trans ?_ old))
    apply dvd_differenceGCD (b := b)
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  · apply hqd (hq.dvd_of_dvd_pow (dvd_trans ?_ old))
    apply dvd_differenceGCD (b := b)
    intro t ht
    obtain ⟨hT,hm⟩ := Finset.mem_sdiff.mp ht
    have miss : ¬p ∣ b+t := fun h => hm (Finset.mem_filter.mpr ⟨hT,h⟩)
    exact cover t hT miss

/-- Five shifts cannot be covered by two new primes if every triple has
only old primes in the gcd of its differences. -/
theorem uncovered_five {d b p q e : ℕ} (x : Fin 5 → ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpd : ¬p ∣ d) (hqd : ¬q ∣ d)
    (triples : ∀ i j k : Fin 5, i < j → j < k →
      Nat.gcd (x j-x i) (x k-x i) ∣ d^e) :
    ∃ i, ¬p ∣ b+x i ∧ ¬q ∣ b+x i := by
  by_contra! cover
  let f := fun i : Fin 5 => decide (p ∣ b+x i)
  have pigeon : ∀ c : Fin 5 → Bool, ∃ i j k : Fin 5, i < j ∧ j < k ∧
      c i = c j ∧ c i = c k := by
    intro c
    obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 2) (by decide)
    let S := Finset.univ.filter (fun i => c i = z)
    have h3 : 3 ≤ S.card := hz
    let e := S.orderEmbOfCardLe h3
    have same (i : Fin 3) : c (e i) = z := (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem h3 i)).2
    exact ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),
      (same 0).trans (same 1).symm,(same 0).trans (same 2).symm⟩
  obtain ⟨i,j,k,ij,jk,eqj,eqk⟩ := pigeon f
  have blocked {v : ℕ} (hi : v ∣ b+x i) (hj : v ∣ b+x j) (hk : v ∣ b+x k) : v ∣ d^e := by
    have delta {u : Fin 5} (hu : v ∣ b+x u) : v ∣ x u-x i :=
      (Nat.ModEq.add_left_cancel' b ((Nat.modEq_zero_iff_dvd.mpr hi).trans
        (Nat.modEq_zero_iff_dvd.mpr hu).symm)).dvd'
    exact (Nat.dvd_gcd (delta hj) (delta hk)).trans (triples i j k ij jk)
  cases val : f i with
  | false =>
    have hit {u : Fin 5} (h : f u = false) : q ∣ b+x u := cover u (of_decide_eq_false h)
    exact hqd (hq.dvd_of_dvd_pow (blocked (hit val) (hit (eqj.symm.trans val)) (hit (eqk.symm.trans val))))
  | true =>
    have hit {u : Fin 5} (h : f u = true) : p ∣ b+x u := of_decide_eq_true h
    exact hpd (hp.dvd_of_dvd_pow (blocked (hit val) (hit (eqj.symm.trans val)) (hit (eqk.symm.trans val))))

end PrimeShiftRefinements

namespace A066818

def twoPrimeIndices (a d : ℕ) : Set ℕ := {k | ∃ p q b : ℕ,
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬p ∣ d ∧ ¬q ∣ d ∧
    b ≡ a [MOD d] ∧ FirstAvailableIndex b (d*p*q) k}

private def prefixOK (b d K : ℕ) : Bool :=
  (List.range K).all fun i => decide ((b+longPrefixOffsets.getD i 0).Coprime d ↔ i+1=K)

private theorem prefixOK_spec {b d K : ℕ} (h : prefixOK b d K = true) (i : Fin K) :
    (b+longPrefixOffsets.getD i.val 0).Coprime d ↔ i.val+1=K :=
  of_decide_eq_true ((List.all_eq_true.mp h) _ (List.mem_range.mpr i.isLt))

private theorem greatest_two_of_data {a d K p q b : ℕ} (w : Fin 5 → ℕ × ℕ) (hd : 0 < d) (hk : 0 < K) (len : K ≤ 153)
    (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q) (pd : ¬p ∣ d) (qd : ¬q ∣ d)
    (subclass : b ≡ a [MOD d])
    (table : prefixOK b (d*p*q) K = true)
    (surviving : ∀ i, (w i).1 < K ∧ longPrefixOffsets.getD (w i).1 0 = (w i).2 ∧
      (a+(w i).2).Coprime d)
    (obstruction : ∀ i j k, i < j → j < k →
      Nat.gcd ((w j).2-(w i).2) ((w k).2-(w i).2) ∣ d^5) :
    IsGreatest (twoPrimeIndices a d) K := by
  have actual (i : Fin K) : partialSum (i.val+1) = longPrefixOffsets.getD i.val 0 :=
    partialSum_longPrefix ⟨i.val,lt_of_lt_of_le i.isLt len⟩
  have cell (j : ℕ) (hpos : 0 < j) (hK : j ≤ K) :
      (b+partialSum j).Coprime (d*p*q) ↔ j = K := by
    let i : Fin K := ⟨j-1,by omega⟩
    have e : i.val+1 = j := Nat.sub_add_cancel hpos
    simpa only [← actual i,e] using prefixOK_spec table i
  constructor
  · refine ⟨p,q,b,hp,hq,distinct,pd,qd,subclass,(firstAvailableIndex_iff
      (Nat.mul_pos (Nat.mul_pos hd hp.pos) hq.pos)).mpr ⟨hk,(cell K hk le_rfl).mpr rfl,?_⟩⟩
    intro j hpos hlt hc
    exact hlt.ne ((cell j hpos hlt.le).mp hc)
  · rintro k ⟨s,t,v,hs,ht,_,hsd,htd,hv,attained⟩
    by_contra! hlong
    have earlier := ((firstAvailableIndex_iff (Nat.mul_pos (Nat.mul_pos hd hs.pos) ht.pos)).mp attained).2.2
    obtain ⟨i,fs,ft⟩ := PrimeShiftRefinements.uncovered_five (b := v) (fun u => (w u).2)
      hs ht hsd htd obstruction
    obtain ⟨hi',value,free⟩ := surviving i
    have hc : (v+(w i).2).Coprime d := (hv.add_right _).gcd_eq.trans free
    have allFree := Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_mul_iff_right.mpr ⟨hc,(hs.coprime_iff_not_dvd.mpr fs).symm⟩,
        (ht.coprime_iff_not_dvd.mpr ft).symm⟩
    exact earlier ((w i).1+1) (by omega) (by omega) (by simpa only [actual ⟨(w i).1,hi'⟩,value] using allFree)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_47 :
    IsGreatest (twoPrimeIndices 571583 2117010) 61 :=
  greatest_two_of_data (p := 733) (q := 1811) (b := 2072769296603)
    ![(46, 25004), (48, 27936), (52, 34088), (58, 44954), (60, 48930)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_64 :
    IsGreatest (twoPrimeIndices 425222 4094790) 80 :=
  greatest_two_of_data (p := 757) (q := 337) (b := 66995284412)
    ![(63, 55101), (69, 68727), (73, 78677), (75, 84069), (79, 95285)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_74 :
    IsGreatest (twoPrimeIndices 103999322 1774489290) 86 :=
  greatest_two_of_data (p := 337) (q := 13) (b := 2047864639982)
    ![(73, 78677), (75, 84069), (79, 95285), (81, 101187), (85, 113807)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_85 :
    IsGreatest (twoPrimeIndices 2227676923043 2968385317170) 115 :=
  greatest_two_of_data (p := 11) (q := 223) (b := 156583713415883)
    ![(84, 110478), (94, 145424), (96, 153006), (102, 176544), (114, 231288)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_103 :
    IsGreatest (twoPrimeIndices 320351322067 435719774490) 121 :=
  greatest_two_of_data (p := 17609) (q := 23) (b := 110092328612386897)
    ![(102, 176544), (104, 185026), (110, 211762), (116, 241330), (120, 261864)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_two_prime_refinement_of_123 :
    IsGreatest (twoPrimeIndices 2451264420813 5651086751310) 149 :=
  greatest_two_of_data (p := 43) (q := 71) (b := 6410783640406353)
    ![(122, 272446), (128, 305470), (134, 341230), (140, 378718), (148, 431534)]
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

end A066818

#print axioms PrimeShiftRefinements.uncovered_by_two
#print axioms PrimeShiftRefinements.uncovered_five
#print axioms A066818.greatest_two_prime_refinement_of_47
#print axioms A066818.greatest_two_prime_refinement_of_64
#print axioms A066818.greatest_two_prime_refinement_of_74
#print axioms A066818.greatest_two_prime_refinement_of_85
#print axioms A066818.greatest_two_prime_refinement_of_103
#print axioms A066818.greatest_two_prime_refinement_of_123
