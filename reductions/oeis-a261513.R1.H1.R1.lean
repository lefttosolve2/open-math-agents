import OMAReductions.R_oeis_a261513_R1
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Interval.Finset.Nat

/-!
The partition sum on each ray increases strictly. A factorial coprimality
test excludes every prime up to its cutoff. Together with a cubic bound on
the sum, such tests with unbounded cutoffs are equivalent to the original
infinitude assertion.
Source: https://oeis.org/A261513
-/

namespace OMA.R_oeis_a261513_R1_H1_R1
open OMA.S_oeis_a261513

/-- Adding a part of size one embeds the partitions of n in those of n+1.
For positive n the single-part partition lies outside the image. -/
theorem partition_count_step (n : ℕ) (pos : 0<n) : partitionCount n < partitionCount (n+1) := by
  classical
  let e := Nat.Partition.partitionWithPartEquiv (n:=n+1) (a:=1) (by decide) (by omega)
  have absent : 1 ∉ (Nat.Partition.indiscrete (n+1)).parts := by
    rw [Nat.Partition.indiscrete_parts (by omega : n+1≠0)]
    simp only [Multiset.mem_singleton]
    omega
  calc
    partitionCount n = Fintype.card {q : Nat.Partition (n+1) // 1∈q.parts} := by
      simpa [partitionCount] using (Fintype.card_congr e).symm
    _ < partitionCount (n+1) := Fintype.card_subtype_lt absent

private theorem prime_partition_increases : StrictMono (fun i => partitionCount (Nat.nth Nat.Prime i)) := by
  have infinite : (Set.ofPred Nat.Prime).Infinite := fun fin => Nat.not_bddAbove_setOfPred_prime fin.bddAbove
  have counts : StrictMono (fun n => partitionCount (n+1)) :=
    strictMono_nat_of_lt_succ fun n => partition_count_step (n+1) (Nat.succ_pos _)
  intro i j lt
  have ij := Nat.nth_strictMono infinite lt
  have pi := (Nat.nth_mem_of_infinite infinite i).pos
  have pj := (Nat.nth_mem_of_infinite infinite j).pos
  have shifted := counts (show Nat.nth Nat.Prime i-1 < Nat.nth Nat.Prime j-1 by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ Nat.nth Nat.Prime i by omega),
    Nat.sub_add_cancel (show 1 ≤ Nat.nth Nat.Prime j by omega)] using shifted

private theorem indices_increase {a : ℕ} (pos : 0<a) : StrictMono (fun j : ℕ => (j+1)*a-1) := by
  intro i j ij
  change (i+1)*a-1 < (j+1)*a-1
  have lt : (i+1)*a < (j+1)*a := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ ij) pos
  have positive : 0<(i+1)*a := Nat.mul_pos (Nat.succ_pos _) pos
  omega

/-- Strict growth, independent of any sieve hypothesis. -/
def H1 : Prop := ∀ a b : ℕ, 0<a → a<b →
  let v (j : ℕ) := partitionCount (Nat.nth Nat.Prime ((j+1)*a-1)) +
    partitionCount (Nat.nth Nat.Prime ((j+1)*b-1))
  StrictMono v ∧ ∀ j : ℕ, 1<v j

theorem H1_holds : H1 := by
  intro a b ha ab
  have hb : 0<b := by omega
  constructor
  · intro i j ij
    exact Nat.add_lt_add (prime_partition_increases (indices_increase ha ij))
      (prime_partition_increases (indices_increase hb ij))
  · intro j
    have pos (n : ℕ) : 0<partitionCount n := Fintype.card_pos
    change 1 < partitionCount (Nat.nth Nat.Prime ((j+1)*a-1)) + partitionCount (Nat.nth Nat.Prime ((j+1)*b-1))
    have x := pos (Nat.nth Nat.Prime ((j+1)*a-1))
    have y := pos (Nat.nth Nat.Prime ((j+1)*b-1))
    omega

theorem factorial_cutoff {N L : ℕ} (size : 1<N) : N.Coprime L.factorial ↔ L<N.minFac := by
  constructor
  · intro cop
    by_contra! small
    have hp := Nat.minFac_prime (by omega : N≠1)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨N.minFac,hp,Nat.minFac_dvd N,hp.dvd_factorial.mpr small⟩ cop
  · intro cut
    by_contra bad
    obtain ⟨p,hp,pN,fac⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have large := Nat.minFac_le_of_dvd hp.two_le pN
    have small := hp.dvd_factorial.mp fac
    omega

theorem cube_test_iff {N : ℕ} (size : 1<N) :
    (∀ p : ℕ, p.Prime → p ∣ N → N<p^3) ↔
    ∃ L : ℕ, N.Coprime L.factorial ∧ N<(L+1)^3 := by
  have prime := Nat.minFac_prime (by omega : N≠1)
  constructor
  · intro test
    refine ⟨N.minFac-1,(factorial_cutoff size).mpr (by have := prime.two_le; omega),?_⟩
    rw [Nat.sub_add_cancel (show 1≤N.minFac by have := prime.two_le; omega)]
    exact test _ prime (Nat.minFac_dvd N)
  · rintro ⟨L,coprime,upper⟩ p primep divisor
    have low := (factorial_cutoff size).mp coprime
    have lower := Nat.minFac_le_of_dvd primep.two_le divisor
    exact upper.trans_le (Nat.pow_le_pow_left (by omega) 3)

/-- The open task is to produce certificates with arbitrarily large cutoffs.
Each certificate uses one gcd and a size comparison. -/
def H2 : Prop := ∀ a b : ℕ, 0<a → a<b → a.Coprime b →
  let v (j : ℕ) := partitionCount (Nat.nth Nat.Prime ((j+1)*a-1)) +
    partitionCount (Nat.nth Nat.Prime ((j+1)*b-1))
  ∀ B : ℕ, ∃ j L : ℕ, B<L ∧ (v j).Coprime L.factorial ∧ v j<(L+1)^3

theorem main : H1 → H2 → OMA.R_oeis_a261513_R1.H1 := by
  intro growth supply a b ha ab cop
  let v (j : ℕ) := partitionCount (Nat.nth Nat.Prime ((j+1)*a-1)) +
    partitionCount (Nat.nth Nat.Prime ((j+1)*b-1))
  have hg : StrictMono v ∧ ∀ j, 1<v j := growth a b ha ab
  obtain ⟨inc,size⟩ := hg
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨j,L,large,fac,upper⟩ := supply a b ha ab cop (v B)
  have minL := (factorial_cutoff (size j)).mp fac
  have le := Nat.minFac_le (show 0<v j by have := size j; omega)
  have grows : v B<v j := large.trans (minL.trans_le le)
  have index : B<j := by
    by_contra! opp
    exact grows.not_ge (inc.monotone opp)
  refine ⟨j+1,⟨Nat.succ_pos _,size j,(cube_test_iff (size j)).mpr ⟨L,fac,upper⟩⟩,by omega⟩

/-- An infinite supply of rough partition sums also gives these unbounded certificates. -/
theorem certificates_of_supply (supply : OMA.R_oeis_a261513_R1.H1) : H2 := by
  intro a b ha ab cop
  let v (j : ℕ) := partitionCount (Nat.nth Nat.Prime ((j+1)*a-1)) +
    partitionCount (Nat.nth Nat.Prime ((j+1)*b-1))
  change ∀ B : ℕ, ∃ j L : ℕ, B<L ∧ (v j).Coprime L.factorial ∧ v j<(L+1)^3
  intro B
  have inc : StrictMono v := (H1_holds a b ha ab).1
  obtain ⟨k,hk,big⟩ := (supply a b ha ab cop).exists_gt ((B+1)^3+1)
  obtain ⟨pos,size,rough⟩ := hk
  let j := k-1
  have eq : j+1=k := Nat.sub_add_cancel pos
  have hsize : 1<v j := by simpa [v,eq] using size
  have test : ∀ p : ℕ, p.Prime → p ∣ v j → v j<p^3 := by simpa [v,eq] using rough
  have hp := Nat.minFac_prime (by omega : v j≠1)
  have bound := test _ hp (Nat.minFac_dvd (v j))
  have id : j≤v j := inc.id_le j
  have large : B+1 < (v j).minFac := by
    by_contra! small
    have upper := bound.trans_le (Nat.pow_le_pow_left small 3)
    omega
  refine ⟨j,(v j).minFac-1,by omega,(factorial_cutoff hsize).mpr (by omega),?_⟩
  simpa only [Nat.sub_add_cancel (show 1≤(v j).minFac by omega)] using bound

end OMA.R_oeis_a261513_R1_H1_R1
