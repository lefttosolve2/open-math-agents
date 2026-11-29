import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3
import Mathlib

/-! Cancellation of simple primes across the boundary of a set of successor factors.
The parent reduction supplies the unitary-product identity, the repeated-core
valuation formula, and the invariance of the gcd upon removing powers of two.
The local donor transfer identity in the companion R1 reduction treats the
individual donors. Here we cancel all simple primes shared by a whole donor
class and its child set. -/

namespace ForestBoundary
open Finset
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1 (factorization_core gcd_core_shifts_eq_ordCompl)

/-- Classify every prime power of a divisor of the unitary product. -/
theorem resolve_divisor {n D : ℕ} (nn : n≠0) (nd : D≠0) (div : D∣2*n) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let c := ∏p∈R,p^n.factorization p
    let C := S.filter (fun p => p∣D)
    D = (2^D.factorization 2*Nat.gcd c D)*(∏p∈C,p) := by
  classical
  intro S R c C
  have cp : c ≠ 0 := prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)
  have pr (p : ℕ) (hp : p∈C) : p.Prime :=
    Nat.prime_of_mem_primeFactors ((mem_filter.mp ((mem_filter.mp hp).1)).1)
  have Cpos : (∏p∈C,p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (pr p hp).ne_zero)
  have gpos := (Nat.gcd_pos_of_pos_left D (Nat.pos_of_ne_zero cp)).ne'
  have le (q : ℕ) (odd : q≠2) : D.factorization q ≤ n.factorization q := by
    have h := (Nat.factorization_le_iff_dvd nd (mul_ne_zero (by decide : 2≠0) nn)).mpr div q
    simpa only [Nat.factorization_mul (by decide : 2≠0) nn, Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg odd.symm, zero_add] using h
  apply Nat.eq_of_factorization_eq nd (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) gpos) Cpos)
  intro q
  have fc : c.factorization q = if q∈R then n.factorization q else 0 := factorization_core
  have fC : (∏p∈C,p).factorization q=if q∈C then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (pr p hp).ne_zero), Finsupp.finsetSum_apply]
    calc _ = ∑ p∈C, (if p=q then 1 else 0) := by
           apply sum_congr rfl; intro p hp; rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) gpos) Cpos,
    Finsupp.add_apply,Nat.factorization_mul (pow_ne_zero _ (by decide)) gpos,Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_apply,Nat.factorization_gcd cp nd,
    Finsupp.inf_apply,fc,fC]
  by_cases binary : q=2
  · subst q
    have r : 2∉R := fun h => (mem_filter.mp h).2.1 rfl
    have l : 2∉C := fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 rfl
    simp [r,l]
  · rw [if_neg (Ne.symm binary),zero_add]
    have bound := le q binary
    by_cases rep : q∈R
    · have off : q∉C := fun h => (mem_filter.mp rep).2.2 (mem_filter.mp (mem_filter.mp h).1).2.2
      simp [rep,off,min_eq_right bound]
    · rw [if_neg rep]
      change D.factorization q = min 0 (D.factorization q) + _
      rw [Nat.zero_min,zero_add]
      by_cases marked : q∈C
      · obtain ⟨qs,qd⟩ := mem_filter.mp marked
        obtain ⟨qn,_,qone⟩ := mem_filter.mp qs
        have qp := Nat.prime_of_mem_primeFactors qn
        have positive := (qp.pow_dvd_iff_le_factorization nd).mp (show q^1∣D by simpa using qd)
        simp only [if_pos marked]; omega
      · rw [if_neg marked]
        by_contra ne
        have qp : q∈D.primeFactors := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
        have hne : n.factorization q ≠ 0 := by omega
        have qn : q∈n.primeFactors := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
        have exp : n.factorization q=1 := by
          by_contra other; exact rep (mem_filter.mpr ⟨qn,binary,other⟩)
        exact marked (mem_filter.mpr ⟨mem_filter.mpr ⟨qn,binary,exp⟩,Nat.dvd_of_mem_primeFactors qp⟩)

theorem shifted_mass {n : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : U⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    (∏p∈U,(p+1)) ∣ 2*n ∧ (∏p∈U,(p+1)) ≤ 2*(∏p∈U,p) := by
  have sub' : U⊆n.primeFactors := sub.trans (filter_subset _ _)
  let V := n.primeFactors\U
  have plus : (∏p∈U,(1+p^n.factorization p))=∏p∈U,(p+1) := by
    apply prod_congr rfl; intro p hp; rw [(mem_filter.mp (sub hp)).2.2,pow_one,add_comm]
  have raw : (∏p∈U,p^n.factorization p)=∏p∈U,p := by
    apply prod_congr rfl; intro p hp; rw [(mem_filter.mp (sub hp)).2.2,pow_one]
  obtain ⟨pos,balance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at balance
  have decomp := prod_sdiff (f:=fun p:ℕ => 1+p^n.factorization p) sub'
  have bare := prod_sdiff (f:=fun p:ℕ => p^n.factorization p) sub'
  rw [plus,balance] at decomp
  rw [raw,prod_primeFactors_pow_self pos.ne'] at bare
  constructor
  · exact decomp ▸ dvd_mul_left _ _
  · have nonzero : 0 < ∏p∈V,p^n.factorization p :=
      prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
    have mon : (∏p∈V,p^n.factorization p) ≤ ∏p∈V,(1+p^n.factorization p) :=
      prod_le_prod' (fun _ _ => by omega)
    apply Nat.le_of_mul_le_mul_left _ nonzero
    calc _ ≤ (∏p∈V,(1+p^n.factorization p))*(∏p∈U,(p+1)) := Nat.mul_le_mul_right _ mon
         _ = 2*n := decomp
         _ = 2*((∏p∈V,p^n.factorization p)*(∏p∈U,p)) := congrArg (2*·) bare.symm
         _ = _ := by ring

theorem cross_boundary (U C : Finset ℕ) :
    (∏r∈U\C,r)*(∏r∈C,r) = (∏r∈C\U,r)*(∏r∈U,r) := by
  have dis (a b : Finset ℕ) : Disjoint (a\b) b :=
    disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  rw [←prod_union (dis U C),←prod_union (dis C U)]
  apply prod_congr _ (fun _ _ => rfl)
  ext x; simp only [mem_union,mem_sdiff]; tauto

/-- The boundary ratio is also a lower bound for the transferred part.
Thus the two estimates lose a factor of at most two, independently of U. -/
theorem boundary_lower {n : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : U⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let c := ∏p∈R,p^n.factorization p
    let D := ∏p∈U,(p+1)
    let C := S.filter (fun p=>p∣D)
    (∏p∈U\C,p) ≤ 2^D.factorization 2*Nat.gcd c D*(∏p∈C\U,p) := by
  intro S R c D C
  have equation : D=(2^D.factorization 2*Nat.gcd c D)*(∏p∈C,p) :=
    resolve_divisor hn.2.ne' (prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)) (shifted_mass hn sub).1
  have positive : 0<∏p∈C,p := prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).pos)
  have le : (∏p∈U,p) ≤ D := prod_le_prod' (fun p _ => Nat.le_succ p)
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    _ = (∏p∈C\U,p)*(∏p∈U,p) := cross_boundary U C
    _ ≤ (∏p∈C\U,p)*D := Nat.mul_le_mul_left _ le
    _ = (∏p∈C\U,p)*((2^D.factorization 2*Nat.gcd c D)*(∏p∈C,p)) :=
      congrArg ((∏p∈C\U,p)*·) equation
    _ = _ := by ring

/-- Only donor sources and terminal children survive cancellation. -/
theorem class_bound {n K : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : U⊆n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let c := ∏p∈R,p^n.factorization p
    let D := ∏p∈U,(p+1)
    let C := S.filter (fun p=>p∣D)
    (∏p∈U\C,p) ≤ K*2^D.factorization 2*(∏p∈C\U,p) →
      Nat.gcd c D ≤ 2*K := by
  intro S R c D C cost
  have mass := shifted_mass hn sub
  have nz : D≠0 := prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have equation : D=(2^D.factorization 2*Nat.gcd c D)*(∏p∈C,p) :=
    resolve_divisor hn.2.ne' nz mass.1
  have cpos (p : ℕ) (hp : p∈C) : 0<p :=
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).pos
  have pos1 : 0 < ∏p∈C,p := prod_pos cpos
  have pos2 : 0 < ∏p∈C\U,p := prod_pos (fun p hp => cpos p (mem_sdiff.mp hp).1)
  have positive : 0<(2^D.factorization 2)*(∏p∈C,p)*(∏p∈C\U,p) := by positivity
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ = D*(∏p∈C\U,p) := by calc
       _ = ((2^D.factorization 2*Nat.gcd c D)*(∏p∈C,p))*(∏p∈C\U,p) := by ring
       _ = _ := congrArg (·*(∏p∈C\U,p)) equation.symm
    _ ≤ (2*(∏p∈U,p))*(∏p∈C\U,p) := Nat.mul_le_mul_right _ mass.2
    _ = 2*((∏p∈U\C,p)*(∏p∈C,p)) := by rw [cross_boundary]; ring
    _ ≤ 2*((K*2^D.factorization 2*(∏p∈C\U,p))*(∏p∈C,p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cost)
    _ = _ := by ring

end ForestBoundary

/- Boundary ratios for unary and branching simple-prime donors.
For a donor class U, C is the set of simple primes dividing its successor
product. Cancelling the primes in both U and C leaves the source primes
and the terminal primes. The inequality for each class charges the
source product to its actual power of two and its terminal product. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2
open Finset

/-- Each donor in this class has exactly one simple child. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let U := S.filter (fun p => (S.filter (fun r => r∣p+1)).card=1)
    let D := ∏p∈U,(p+1)
    let C := S.filter (fun r => r∣D)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (∏p∈U\C,p) ≤ K*2^D.factorization 2*(∏p∈C\U,p)

/-- Each donor in this class has at least two distinct simple children. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let U := S.filter (fun p => 2 ≤ (S.filter (fun r => r∣p+1)).card)
    let D := ∏p∈U,(p+1)
    let C := S.filter (fun r => r∣D)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      (∏p∈U\C,p) ≤ K*2^D.factorization 2*(∏p∈C\U,p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3.H3 := by
  rintro ⟨K,hK⟩ ⟨J,hJ⟩ _ _
  refine ⟨(2*K)*(2*J),?_⟩
  intro n hn S R c cardinal nonempty exponent
  let deg (p : ℕ) := (S.filter (fun r => r∣p+1)).card
  let U := S.filter (fun p => deg p=1)
  let V := S.filter (fun p => 2≤deg p)
  let E := S.filter (fun p => ∃ r∈S, r∣p+1)
  have eu : E=U∪V := by
    ext p
    have positive : 0<deg p ↔ ∃ r∈S,r∣p+1 := by
      simp [deg,card_pos,Finset.Nonempty]
    constructor
    · intro h
      obtain ⟨hs,has⟩ := mem_filter.mp h
      have gt := positive.mpr has
      by_cases one : deg p=1
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,one⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs,show 2≤deg p by omega⟩)
    · intro h
      rcases mem_union.mp h with left|right
      · obtain ⟨hs,one⟩ := mem_filter.mp left
        exact mem_filter.mpr ⟨hs,positive.mp (by omega)⟩
      · obtain ⟨hs,two⟩ := mem_filter.mp right
        exact mem_filter.mpr ⟨hs,positive.mp (by omega)⟩
  have dis : Disjoint U V := disjoint_left.mpr (fun p pu pv => by
    have first := (mem_filter.mp pu).2
    have second := (mem_filter.mp pv).2
    omega)
  let X := ∏p∈U,(p+1)
  let Y := ∏p∈V,(p+1)
  have sx : U⊆S := filter_subset _ _
  have sy : V⊆S := filter_subset _ _
  have bx : Nat.gcd c X ≤ 2*K := ForestBoundary.class_bound hn sx (hK n hn cardinal nonempty exponent)
  have by' : Nat.gcd c Y ≤ 2*J := ForestBoundary.class_bound hn sy (hJ n hn cardinal nonempty exponent)
  change Nat.gcd c (∏p∈E,ordCompl[2] (p+1)) ≤ _
  rw [←OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.gcd_core_shifts_eq_ordCompl (n:=n) (S:=E),
    eu,prod_union dis]
  change Nat.gcd c (X*Y) ≤ _
  have xc : 0 < Nat.gcd c X := Nat.gcd_pos_of_pos_right _ (by dsimp [X]; positivity)
  have yc : 0 < Nat.gcd c Y := Nat.gcd_pos_of_pos_right _ (by dsimp [Y]; positivity)
  exact (Nat.le_of_dvd (Nat.mul_pos xc yc) (gcd_mul_dvd_mul_gcd c X Y)).trans
    (Nat.mul_le_mul bx by')

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2
