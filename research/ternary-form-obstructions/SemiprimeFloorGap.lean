import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Finset.Sym
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace TernaryObstructions
open Finset

private def pairProduct : Sym2 ℕ → ℕ := Sym2.lift ⟨(·*·),Nat.mul_comm⟩

private theorem pairProduct_injective (M : ℕ) :
    Set.InjOn pairProduct ↑(Nat.primesLE M).sym2 := by
  intro s hs t ht eq
  induction s using Sym2.ind with
  | h a b =>
    induction t using Sym2.ind with
    | h c d =>
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp hs
      obtain ⟨hc,hd⟩ := mk_mem_sym2_iff.mp ht
      have pa := Nat.prime_of_mem_primesLE ha
      have pc := Nat.prime_of_mem_primesLE hc
      have pd := Nat.prime_of_mem_primesLE hd
      change a*b=c*d at eq
      have div : a∣c*d := eq ▸ dvd_mul_right a b
      rcases pa.dvd_mul.mp div with h|h
      · obtain rfl := (Nat.dvd_prime pc).mp h |>.resolve_left pa.ne_one
        exact Sym2.eq_iff.mpr (.inl ⟨rfl,Nat.mul_left_cancel pa.pos eq⟩)
      · obtain rfl := (Nat.dvd_prime pd).mp h |>.resolve_left pa.ne_one
        rw [mul_comm c] at eq
        exact Sym2.eq_iff.mpr (.inr ⟨rfl,Nat.mul_left_cancel pa.pos eq⟩)

/-- All positive multiples through L of any of the selected large primes. -/
private def multiples (L p : ℕ) := (range (L+1)).filter (fun n => n≠0 ∧ p∣n)

private theorem mem_multiples {L p n : ℕ} :
    n∈multiples L p ↔ 0<n ∧ n≤L ∧ p∣n := by
  simp only [multiples,mem_filter,mem_range]; omega

private theorem large_disjoint {M : ℕ} {P : Finset ℕ} (good : ∀ p∈P, p.Prime ∧ M<p) :
    (P:Set ℕ).PairwiseDisjoint (multiples (M^2)) := by
  intro p hp q hq ne
  refine disjoint_left.mpr ?_
  intro n pn qn
  obtain ⟨hn,le,pd⟩ := mem_multiples.mp pn
  obtain ⟨_,_,qd⟩ := mem_multiples.mp qn
  have cop := (Nat.coprime_primes (good p hp).1 (good q hq).1).2 ne
  have lower := Nat.le_of_dvd hn (cop.mul_dvd_of_dvd_of_dvd pd qd)
  have gt := Nat.mul_lt_mul_of_lt_of_lt (good p hp).2 (good q hq).2
  rw [pow_two] at le
  omega

/-- The multiples of primes exceeding M are disjoint through M². Any product
of two primes at most M, allowing a repeated prime, is missing from their union. -/
theorem semiprime_floor_gap (M : ℕ) (P : Finset ℕ) (good : ∀ p∈P, p.Prime ∧ M<p) :
    (∑ p∈P, M^2/p) + Nat.choose (M.primeCounting+1) 2 ≤ M^2 := by
  classical
  let X := P.biUnion (multiples (M^2))
  let Y := (Nat.primesLE M).sym2.image pairProduct
  have xCount : X.card=∑ p∈P, M^2/p := by
    dsimp only [X]
    rw [card_biUnion (large_disjoint good)]
    exact sum_congr rfl (fun p _ => Nat.card_multiples' (M^2) p)
  have yCount : Y.card=Nat.choose (M.primeCounting+1) 2 := by
    dsimp only [Y]
    rw [card_image_of_injOn (pairProduct_injective M),card_sym2,Nat.primesLE_card_eq_primeCounting]
  have yFactors {n : ℕ} (hy : n∈Y) :
      ∃ a∈Nat.primesLE M, ∃ b∈Nat.primesLE M, n=a*b := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    induction s using Sym2.ind with
    | h a b =>
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp hs
      exact ⟨a,ha,b,hb,rfl⟩
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro n hx hy
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := yFactors hy
    obtain ⟨pr,large⟩ := good p hp
    rcases pr.dvd_mul.mp (mem_multiples.mp hm).2.2 with pa|pb
    · have le := Nat.le_of_dvd (Nat.prime_of_mem_primesLE ha).pos pa
      have := Nat.le_of_mem_primesLE ha
      omega
    · have le := Nat.le_of_dvd (Nat.prime_of_mem_primesLE hb).pos pb
      have := Nat.le_of_mem_primesLE hb
      omega
  have sub : X∪Y ⊆ Icc 1 (M^2) := by
    intro n hn
    rcases mem_union.mp hn with hx|hy
    · obtain ⟨p,_,hm⟩ := mem_biUnion.mp hx
      obtain ⟨pos,le,_⟩ := mem_multiples.mp hm
      exact mem_Icc.mpr ⟨pos,le⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := yFactors hy
      have positive := Nat.mul_pos (Nat.prime_of_mem_primesLE ha).pos (Nat.prime_of_mem_primesLE hb).pos
      rw [pow_two]
      exact mem_Icc.mpr ⟨positive,Nat.mul_le_mul (Nat.le_of_mem_primesLE ha) (Nat.le_of_mem_primesLE hb)⟩
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,xCount,yCount,Nat.card_Icc] at count
  simpa using count

end TernaryObstructions
