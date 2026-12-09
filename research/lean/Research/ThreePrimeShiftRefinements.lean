import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Research.LeastProgressionCutoffs
import Research.LongSophieGermainProgressions

/-!
# Three-prime refinements of specified Sophie Germain progressions

Any set of r new primes misses one of 2r+1 old coprime shifts whenever the
pairwise differences within every triple have a gcd supported on the old
modulus. Seven offsets establish the exact three-prime maxima below.
-/

namespace PrimeShiftRefinements

/-- A set of primes can cover at most two of the indicated shifts per prime
if every triple of offset differences has a gcd supported on the old modulus. -/
theorem uncovered_many {d b e N : ℕ} (P : Finset ℕ) (x : Fin N → ℕ)
    (size : 2*P.card < N) (fresh : ∀ p ∈ P, p.Prime ∧ ¬p ∣ d)
    (triples : ∀ i j k : Fin N, i<j → j<k → Nat.gcd (x j-x i) (x k-x i) ∣ d^e) :
    ∃ i, ∀ p ∈ P, ¬p ∣ b+x i := by
  classical
  by_contra! all
  choose colour member hits using all
  let f := fun i : Fin N => (⟨colour i,member i⟩ : ↥P)
  obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n:=2) (by simpa [Nat.mul_comm] using size)
  let S := Finset.univ.filter fun i => f i=z
  let at3 := S.orderEmbOfCardLe (show 3 ≤ S.card from hz)
  have hit (i : Fin 3) : z.val ∣ b+x (at3 i) := by
    have h : f (at3 i) = z := (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem hz i)).2
    have e' : colour (at3 i) = z.val := congrArg Subtype.val h
    exact e' ▸ hits (at3 i)
  have delta (i : Fin 3) : z.val ∣ x (at3 i)-x (at3 0) :=
    (Nat.ModEq.add_left_cancel' b ((Nat.modEq_zero_iff_dvd.mpr (hit 0)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hit i)).symm)).dvd'
  have divides := (Nat.dvd_gcd (delta 1) (delta 2)).trans
    (triples (at3 0) (at3 1) (at3 2) (at3.strictMono (by decide)) (at3.strictMono (by decide)))
  exact (fresh z.val z.property).2 ((fresh z.val z.property).1.dvd_of_dvd_pow divides)

end PrimeShiftRefinements
namespace A066818

/-- First available indices after adjoining exactly `r` distinct new primes
to the original progression modulus. -/
def addedPrimeIndices (r a d : ℕ) : Set ℕ := {k | ∃ (P : Finset ℕ) (b : ℕ),
  P.card = r ∧ (∀ p ∈ P, p.Prime ∧ ¬p ∣ d) ∧ b ≡ a [MOD d] ∧
  FirstAvailableIndex b (d*∏ p ∈ P, p) k}

private theorem greatest_added_of_data {r a d K N e b : ℕ} (P : Finset ℕ) (w : Fin N → ℕ × ℕ)
    (hd : 0 < d) (hk : 0 < K) (len : K ≤ 153) (size : 2*r < N) (card : P.card = r)
    (good : ∀ p ∈ P, p.Prime ∧ ¬p ∣ d) (subclass : b ≡ a [MOD d])
    (table : (List.range K).all (fun i => decide ((b+longPrefixOffsets.getD i 0).Coprime (d*∏ p ∈ P, p) ↔ i+1=K)) = true)
    (surviving : ∀ i, (w i).1 < K ∧ longPrefixOffsets.getD (w i).1 0 = (w i).2 ∧ (a+(w i).2).Coprime d)
    (triple : ∀ i j k, i<j → j<k → Nat.gcd ((w j).2-(w i).2) ((w k).2-(w i).2) ∣ d^e) :
    IsGreatest (addedPrimeIndices r a d) K := by
  have actual (i : Fin K) : partialSum (i.val+1) = longPrefixOffsets.getD i.val 0 :=
    partialSum_longPrefix ⟨i.val,lt_of_lt_of_le i.isLt len⟩
  have pos {U : Finset ℕ} (h : ∀ p ∈ U, p.Prime ∧ ¬p ∣ d) : 0 < d*∏ p ∈ U, p :=
    Nat.mul_pos hd (Finset.prod_pos fun p hp => (h p hp).1.pos)
  have cell (j : ℕ) (hj : 0 < j) (hK : j ≤ K) : (b+partialSum j).Coprime (d*∏ p ∈ P, p) ↔ j=K := by
    let i : Fin K := ⟨j-1,by omega⟩
    have he : i.val+1 = j := Nat.sub_add_cancel hj
    have entry := of_decide_eq_true (List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt))
    simpa only [← actual i,he] using entry
  constructor
  · exact ⟨P,b,card,good,subclass,(firstAvailableIndex_iff (pos good)).mpr
      ⟨hk,(cell K hk le_rfl).mpr rfl,fun j hj hlt hc => hlt.ne ((cell j hj hlt.le).mp hc)⟩⟩
  · rintro k ⟨U,v,uc,fresh,hv,attained⟩
    by_contra! hlong
    obtain ⟨i,miss⟩ := PrimeShiftRefinements.uncovered_many (b:=v) U (fun t => (w t).2) (by simpa [uc] using size) fresh triple
    obtain ⟨hi,val,free⟩ := surviving i
    have unit : (v+(w i).2).Coprime (d*∏ p ∈ U,p) := Nat.coprime_mul_iff_right.mpr
      ⟨(hv.add_right _).gcd_eq.trans free,Nat.coprime_prod_right_iff.mpr fun p hp =>
        ((fresh p hp).1.coprime_iff_not_dvd.mpr (miss p hp)).symm⟩
    exact ((firstAvailableIndex_iff (pos fresh)).mp attained).2.2 ((w i).1+1) (by omega) (by omega)
      (by simpa only [actual ⟨(w i).1,hi⟩,val] using unit)

set_option maxRecDepth 32768 in
theorem greatest_three_prime_refinement_of_47 :
    IsGreatest (addedPrimeIndices 3 571583 2117010) 73 :=
  greatest_added_of_data (e:=5) (b:=804496126733) ({19, 617, 41} : Finset ℕ)
    ![(46, 25004), (48, 27936), (52, 34088), (58, 44954), (60, 48930), (70, 71126), (72, 76128)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num)
    (by decide) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_three_prime_refinement_of_64 :
    IsGreatest (addedPrimeIndices 3 425222 4094790) 86 :=
  greatest_added_of_data (e:=5) (b:=678019848212) ({71, 199, 13} : Finset ℕ)
    ![(63, 55101), (69, 68727), (73, 78677), (75, 84069), (79, 95285), (81, 101187), (85, 113807)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num)
    (by decide) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_three_prime_refinement_of_74 :
    IsGreatest (addedPrimeIndices 3 103999322 1774489290) 92 :=
  greatest_added_of_data (e:=5) (b:=19612051448190992) ({173, 317, 241} : Finset ℕ)
    ![(73, 78677), (75, 84069), (79, 95285), (81, 101187), (85, 113807), (87, 120555), (91, 134447)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num)
    (by decide) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_three_prime_refinement_of_85 :
    IsGreatest (addedPrimeIndices 3 2227676923043 2968385317170) 127 :=
  greatest_added_of_data (e:=5) (b:=1185628754290330103) ({11, 41, 4349} : Finset ℕ)
    ![(84, 110478), (94, 145424), (96, 153006), (102, 176544), (114, 231288), (120, 261864), (126, 294120)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num)
    (by decide) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

set_option maxRecDepth 32768 in
theorem greatest_three_prime_refinement_of_103 :
    IsGreatest (addedPrimeIndices 3 320351322067 435719774490) 127 :=
  greatest_added_of_data (e:=5) (b:=83515165247594857) ({79, 23, 389} : Finset ℕ)
    ![(102, 176544), (104, 185026), (110, 211762), (116, 241330), (120, 261864), (122, 272446), (126, 294120)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> constructor <;> norm_num)
    (by decide) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel)

end A066818
#print axioms PrimeShiftRefinements.uncovered_many
#print axioms A066818.greatest_three_prime_refinement_of_47
#print axioms A066818.greatest_three_prime_refinement_of_64
#print axioms A066818.greatest_three_prime_refinement_of_74
#print axioms A066818.greatest_three_prime_refinement_of_85
#print axioms A066818.greatest_three_prime_refinement_of_103
