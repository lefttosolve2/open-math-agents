import Research.LeastProgressionCutoffs
import Research.LongSophieGermainProgressions
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset

/-! Refining a specified progression by one additional prime. -/

namespace PrimeShiftRefinements

/-- A refinement of the class of a modulo d blocks all the shifts in S. -/
def Blocks (S : Set ℕ) (a d p : ℕ) : Prop :=
  ∃ b : ℕ, b ≡ a [MOD d] ∧ ∀ t ∈ S, ¬ (b+t).Coprime (d*p)

/-- If the old class leaves u available, one new prime can block all of S
exactly when the still available shifts agree with u modulo that prime. -/
theorem blocks_iff {S : Set ℕ} {a d p u : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hu : u ∈ S) (hc : (a+u).Coprime d) :
    Blocks S a d p ↔ ∀ t ∈ S, (a+t).Coprime d → t ≡ u [MOD p] := by
  have transfer (b t : ℕ) (e : b ≡ a [MOD d]) :
      (b+t).Coprime d ↔ (a+t).Coprime d := (e.add_right t).gcd_eq.congr_left
  constructor
  · rintro ⟨b,e,blocked⟩ t ht hfree
    have divides (v : ℕ) (hv : v ∈ S) (hw : (a+v).Coprime d) : p ∣ b+v := by
      by_contra h
      exact blocked v hv (Nat.coprime_mul_iff_right.mpr
        ⟨(transfer b v e).mpr hw,(hp.coprime_iff_not_dvd.mpr h).symm⟩)
    exact Nat.ModEq.add_left_cancel' b ((Nat.modEq_zero_iff_dvd.mpr (divides t ht hfree)).trans
      (Nat.modEq_zero_iff_dvd.mpr (divides u hu hc)).symm)
  · intro same
    let v := p*(u+1)-u
    have hle : u ≤ p*(u+1) := (Nat.le_succ u).trans (Nat.le_mul_of_pos_left _ hp.pos)
    have eq : v+u = p*(u+1) := Nat.sub_add_cancel hle
    obtain ⟨b,old,fresh⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpd).symm a v
    have base : p ∣ b+u := ((fresh.add_right u).dvd_iff (dvd_refl p)).mpr
      (eq ▸ dvd_mul_right p (u+1))
    refine ⟨b,old,?_⟩
    intro t ht cop
    obtain ⟨cd,cp⟩ := Nat.coprime_mul_iff_right.mp cop
    have res := (same t ht ((transfer b t old).mp cd)).add_left b
    exact hp.coprime_iff_not_dvd.mp cp.symm ((res.dvd_iff (dvd_refl p)).mpr base)

/-- For a finite set of offsets, take the smallest shift still coprime to the
old modulus. A prime is usable for the refinement precisely when it divides
the gcd of the differences from that smallest shift. -/
theorem blocks_iff_dvd_gcd {S : Finset ℕ} {a d p u : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hu : u ∈ S) (hc : (a+u).Coprime d)
    (least : ∀ t ∈ S, (a+t).Coprime d → u ≤ t) :
    Blocks (S : Set ℕ) a d p ↔
      p ∣ (S.filter fun t => (a+t).Coprime d).gcd (fun t => t-u) := by
  rw [blocks_iff hp hpd hu hc,Finset.dvd_gcd_iff]
  constructor
  · intro h t ht
    obtain ⟨hm,hw⟩ := Finset.mem_filter.mp ht
    exact (h t hm hw).symm.dvd'
  · intro h t ht hw
    exact ((Nat.modEq_iff_dvd' (least t ht hw)).mpr (h t (Finset.mem_filter.mpr ⟨ht,hw⟩))).symm

end PrimeShiftRefinements

namespace A066818

/-- First available indices among all subclasses obtained by adjoining a
single new prime to one specified modulus. -/
def onePrimeIndices (a d : ℕ) : Set ℕ := {k | ∃ p b : ℕ,
  p.Prime ∧ ¬p ∣ d ∧ b ≡ a [MOD d] ∧ FirstAvailableIndex b (d*p) k}

private def prefixSet (K : ℕ) : Finset ℕ :=
  (Finset.range K).image fun i => longPrefixOffsets.getD i 0

private theorem greatest_of_data {a d K q b u : ℕ} (hd : 0 < d) (hk : 0 < K) (len : K ≤ 153)
    (hq : q.Prime) (fresh : ¬ q ∣ d) (subclass : b ≡ a [MOD d])
    (table : ∀ i : Fin K, (b + longPrefixOffsets.getD i.val 0).Coprime (d*q) ↔ i.val+1 = K)
    (member : u ∈ prefixSet K) (available : (a+u).Coprime d)
    (least : ∀ t ∈ prefixSet K, (a+t).Coprime d → u ≤ t)
    (support : ((prefixSet K).filter fun t => (a+t).Coprime d).gcd (fun t => t-u) ∣ d^4) :
    IsGreatest (onePrimeIndices a d) K := by
  have actual (i : Fin K) : partialSum (i.val+1) = longPrefixOffsets.getD i.val 0 :=
    partialSum_longPrefix ⟨i.val,lt_of_lt_of_le i.isLt len⟩
  have cell (j : ℕ) (hpos : 0 < j) (hK : j ≤ K) :
      (b+partialSum j).Coprime (d*q) ↔ j = K := by
    let i : Fin K := ⟨j-1,by omega⟩
    have e : i.val+1 = j := Nat.sub_add_cancel hpos
    simpa only [← actual i,e] using table i
  constructor
  · refine ⟨q,b,hq,fresh,subclass,(firstAvailableIndex_iff (Nat.mul_pos hd hq.pos)).mpr
      ⟨hk,(cell K hk le_rfl).mpr rfl,?_⟩⟩
    intro j hpos hlt hc
    exact hlt.ne ((cell j hpos hlt.le).mp hc)
  · rintro k ⟨p,v,hp,hpd,hv,attained⟩
    by_contra! hlong
    have earlier := ((firstAvailableIndex_iff (Nat.mul_pos hd hp.pos)).mp attained).2.2
    have covers : PrimeShiftRefinements.Blocks (prefixSet K : Set ℕ) a d p := by
      refine ⟨v,hv,?_⟩
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have hi' := Finset.mem_range.mp hi
      have h := earlier (i+1) (by omega) (by omega)
      simpa only [actual ⟨i,hi'⟩] using h
    have div := (PrimeShiftRefinements.blocks_iff_dvd_gcd hp hpd member available least).mp covers
    exact hpd (hp.dvd_of_dvd_pow (div.trans support))

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 6-factor progression, the largest
first available index is 53. -/
theorem greatest_refinement_of_47 : IsGreatest (onePrimeIndices 571583 2117010) 53 :=
  greatest_of_data (q := 733) (b := 1158576053) (u := 25004) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 7-factor progression, the largest
first available index is 74. -/
theorem greatest_refinement_of_64 : IsGreatest (onePrimeIndices 425222 4094790) 74 :=
  greatest_of_data (q := 757) (b := 1900407782) (u := 55101) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 8-factor progression, the largest
first available index is 80. -/
theorem greatest_refinement_of_74 : IsGreatest (onePrimeIndices 103999322 1774489290) 80 :=
  greatest_of_data (q := 337) (b := 253855967792) (u := 78677) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 9-factor progression, the largest
first available index is 97. -/
theorem greatest_refinement_of_85 : IsGreatest (onePrimeIndices 2227676923043 2968385317170) 97 :=
  greatest_of_data (q := 173) (b := 112057933658333) (u := 110478) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 10-factor progression, the largest
first available index is 111. -/
theorem greatest_refinement_of_103 : IsGreatest (onePrimeIndices 320351322067 435719774490) 111 :=
  greatest_of_data (q := 4241) (b := 246937743683407) (u := 176544) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
/-- Among the one-prime refinements of this 11-factor progression, the largest
first available index is 135. -/
theorem greatest_refinement_of_123 : IsGreatest (onePrimeIndices 2451264420813 5651086751310) 135 :=
  greatest_of_data (q := 43) (b := 92868652441773) (u := 272446) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

end A066818

#print axioms PrimeShiftRefinements.blocks_iff_dvd_gcd
#print axioms A066818.greatest_refinement_of_47
#print axioms A066818.greatest_refinement_of_64
#print axioms A066818.greatest_refinement_of_74
#print axioms A066818.greatest_refinement_of_85
#print axioms A066818.greatest_refinement_of_103
#print axioms A066818.greatest_refinement_of_123
