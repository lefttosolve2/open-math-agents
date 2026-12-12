import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! The forced odd components are 3^7, 23, 137 and 547. After the odd cofactor
of the binary exponent is eliminated, let that exponent be 2^t. A prime divisor
of the Fermat number which is 2 modulo 3 consumes one unit of the residual
ternary budget. The remaining prime support has product weight strictly between
(2^75/(2^75+1)) (243/128) and 243/128 for t at least 73. The finite parent-tree
certificates below rule out that interval. Each checks every possible extension
or bounds the weight of its whole tail.
The stripping reduction, odd-cofactor proof and general parent-tree checker
come from merged project contributions. The proof below certifies the full
residual search from the empty prefix and supplies the bound 2^72. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3
-- Credit: @ryansolves

namespace SevenPureReduction

/-- No odd multiplier greater than one survives at any high binary level. -/
def H1 : Prop :=
  ∀ n t u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=7 →
    33≤t → Odd u → padicValNat 2 n=2^t*u → u=1

/-- For pure exponents only, bound the level of the stripped residual balance. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33≤t →
    (∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) → 23∉Q → 137∉Q → 547∉Q →
    (2^(2^t)+1)*256*(∏ p∈Q,(p+1))=2^(2^t+1)*243*(∏ p∈Q,p) → t≤T

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  classical
  intro pure bounded
  obtain ⟨T,cap⟩ := bounded
  refine ⟨2^T,fun n hn hS he div => ?_⟩
  by_cases nz : padicValNat 2 n=0
  · simp [nz]
  obtain ⟨t,u,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have co : Nat.Coprime 2 u := Nat.coprime_two_left.mpr odd
  have dp := (co.pow_left 33).dvd_of_dvd_mul_right (form ▸ div : 2^33∣2^t*u)
  have ht : 33≤t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dp
  have exactExp : padicValNat 2 n=2^t := by simpa [pure n t u hn hS he ht odd form] using form
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  rw [exactExp] at E ⊢
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^(2^t)+1)*256*(∏ p ∈ Q,(p+1)) = 2^(2^t+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^(2^t)+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  exact Nat.pow_le_pow_right (by decide) (cap t Q ht ordinary (out _ (by decide))
    (out _ (by decide)) (out _ (by decide)) balance)

end SevenPureReduction


/-! Pure exponents in the seventh-power core. Geometric component and remainder estimates adapt @VestigeClub (#45124). The finite exclusions adapt @aroth01 (#42246) and our level-24 proof (#47618). -/

/-! Exact bound for the seventh-power core at level 24. The geometric component lemmas are from PR #45124. The prime-window enumeration adapts PR #42246. -/
namespace BinarySourceComponent

open Finset

/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace EvenLayer

open Finset BinarySourceComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)

theorem factor_zero {X : ℕ} {T : Finset ℕ} (nz : X≠0) (no3 : ¬3∣X)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) : X=2^(X.factorization 2)*∏ q∈T,q := by
  classical
  have sub : X.primeFactors ⊆ insert 2 T := by
    intro p hp
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases eq : p=2
    · simp [eq]
    · exact mem_insert_of_mem ((support p pr eq (fun e => no3 (e ▸ div))).mp div)
  have ext := Finset.prod_subset (f:=fun p : ℕ => p^X.factorization p) sub (by
    intro p hp absent
    have pr : p.Prime := by
      rcases mem_insert.mp hp with h | h
      · simpa [h] using Nat.prime_two
      · exact (entries _ h).1
    have nd : ¬p∣X := fun hd => absent (Nat.mem_primeFactors.mpr ⟨pr,hd,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero])
  have small (p : ℕ) (hp : p∈T) : X.factorization p=1 := by
    obtain ⟨pr,n2,n3⟩ := entries _ hp
    have hpos := pr.factorization_pos_of_dvd nz ((support p pr n2 n3).mpr hp)
    have lim : ¬2≤X.factorization p := fun hl => simple p hp ((pr.pow_dvd_iff_le_factorization nz).mpr hl)
    omega
  have no2 : 2∉T := fun h => (entries 2 h).2.1 rfl
  have core : (∏ q∈T,q^X.factorization q)=∏ q∈T,q :=
    prod_congr rfl fun q hq => by rw [small q hq,pow_one]
  rw [prod_primeFactors_pow_self nz,prod_insert no2,core] at ext
  exact ext

/-- The ordinary primes descending from a 3-free source divisor. If none of
their successors supplies a factor of three, the component has pure dyadic balance. -/
theorem component {a C : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (cs : C∣2^a+1) (c3 : ¬3∣C) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧
      (∀ q∈T, ∀ p∈T, ∀ r∈T, q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈T, p∣C ∨ ∃ r∈T, p∣r+1) ∧
      ((∀ p∈T, ¬3∣p+1) → ∃ t, C*(∏ p∈T,(p+1))=2^t*(∏ p∈T,p)) := by
  classical
  have p2 : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  have K : ∀ q : ℕ, q.Prime → q∣243 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have off {q : ℕ} (hn : q≠3) : q∉({3}:Finset ℕ) := by simpa using hn
  obtain ⟨child,root,unique,sep,_,_,_,reserv⟩ := facts p2 K E
  have noD (q : ℕ) (hq : q∈P) : ¬q∣256 := by
    intro hd
    have d := (hP q hq).1.dvd_of_dvd_pow (show q∣2^8 from hd)
    exact (hP q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 Nat.prime_two).mp d)
  obtain ⟨T,sub,roots,edges,_,incoming⟩ := component_set (D:=256) cs
    (fun q hq => unique q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq => sep q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq hd => False.elim (noD q hq hd))
    (fun q hq hd => False.elim (noD q hq hd))
  refine ⟨T,sub,roots,edges,?_,?_,incoming,?_⟩
  · intro p hp q pr n2 n3 div
    exact (edges q (child q pr n2 (off n3) p (sub hp) div) p (sub hp) div).mpr hp
  · intro q hq p hp r hr
    exact unique q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (off (hP q (sub hq)).2.2)
      p (sub hp) r (sub hr)
  · intro free
    let X := C*(∏ p∈T,(p+1))
    have cpos := Nat.pos_of_dvd_of_pos cs (by positivity)
    have prodpos : 0<∏ p∈T,(p+1) := Finset.prod_pos (fun _ _ => by omega)
    have nz : X≠0 := (Nat.mul_pos cpos prodpos).ne'
    have no3 : ¬3∣X := by
      intro div
      rcases Nat.prime_three.dvd_mul.mp div with d | d
      · exact c3 d
      · obtain ⟨p,hp,dp⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
        exact free p hp dp
    have all : X∣(2^a+1)*256*(∏ p∈P,(p+1)) :=
      (mul_dvd_mul cs (Finset.prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)).trans
        ⟨256,by ring⟩
    have support := fun q pr n2 n3 => component_primes cs sub
      (fun i hi h2 h3 => root i hi h2 (off h3)) (fun i hi h2 h3 => child i hi h2 (off h3))
      roots edges incoming (q:=q) pr n2 n3
    refine ⟨X.factorization 2,factor_zero nz no3 (fun q hq => hP q (sub hq)) support ?_⟩
    intro q hq sq
    exact S_sq p2 K E (hP q (sub hq)).1 (hP q (sub hq)).2.1 (off (hP q (sub hq)).2.2)
      ((show q*q∣X by simpa only [pow_two] using sq).trans all)

end EvenLayer

namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail

namespace ForestMersenneTail

open scoped BigOperators

/-- On the even binary layer a component with zero ternary valuation has
a specific terminal Mersenne prime, not just a lower bound on its leaves. -/
theorem forced_even_leaf {b u : ℕ} (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q∈L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q∈L, 1+1/(q:ℚ)≤A)
    (graham : A≤∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ))) :
    2^(b+1)-1 ∈ L := by
  by_contra absent
  let B : ℚ := (2:ℚ)^b
  have hB : 8≤B := by
    calc (8:ℚ)=(2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num) hb3
  have hpos : 0<B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A<1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0<1/B^u := by positivity
    linarith
  have first {q} (hq : q∈L) : 2^b<q := by
    by_contra! small
    have qpos : 0<(q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have qle : (q:ℚ)≤B := by dsimp [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le qpos qle
    linarith [factor_le q hq]
  have large {q} (hq : q∈L) : 2^(b+1)<q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have qb := first hq
    have low : b<e := by
      by_contra! bh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) bh
      omega
    by_contra! limit
    have high : e≤b+1 := by
      by_contra! eh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show b+1+1≤e by omega)
      have bp : 0<2^(b+1) := by positivity
      rw [pow_succ] at pw
      omega
    have eq : e=b+1 := by omega
    rw [eq] at he
    exact absent ((show q=2^(b+1)-1 by omega) ▸ hq)
  have bo : Odd (b+1) := by obtain ⟨k,hk⟩:=hb; exact ⟨k,by omega⟩
  have atNext := leaf_bound bo (by omega) L
    (fun q hq => ⟨(leaves q hq).1,large hq,(leaves q hq).2⟩)
  rw [pow_succ] at atNext
  change (∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤(4*(B*2))/(4*(B*2)-3) at atNext
  have monotone : (4*(B*2))/(4*(B*2)-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have upper := (graham.trans atNext).trans monotone
  have lower := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

theorem forced_even_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r)
    (value : (∏ p ∈ Q, (1+1/(p:ℚ))) = (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) :
    2^(b+1)-1 ∈ Q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply (show L ⊆ Q from Finset.filter_subset _ _)
  apply forced_even_leaf hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h


/-- When three divides the candidate Mersenne exponent, the exceptional
terminal is composite. -/
theorem exceptional_composite {b : ℕ} (hb : 3≤b) (hd : 3∣b+1) :
    ¬Nat.Prime (2^(b+1)-1) := by
  intro pr
  obtain ⟨k,hk⟩ := hd
  have hpow : (2:ZMod 7)^(b+1)=1 := by
    rw [hk,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow]
  have pos : 1≤(2:ℕ)^(b+1) := Nat.one_le_pow _ _ (by decide)
  have hz : ((2^(b+1)-1 : ℕ) : ZMod 7)=0 := by
    rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow,sub_self]
  have div := (ZMod.natCast_eq_zero_iff _ 7).mp hz
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp div
  have big : (2:ℕ)^4 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at big
  omega

end ForestMersenneTail

namespace EvenLayer

open Finset

/-- The quotient lies strictly between two consecutive dyadic thresholds.
This pins down the binary valuation in a component with no ternary charge. -/
theorem dyadic_exponent {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    t=b*(u-1) := by
  let d := b*(u-1)
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^d
  have split : b*u=b+d := by
    dsimp [d]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have geom : C*(B+1)=B*Y+1 := by
    simpa only [split,pow_add,B,Y] using shape
  have ypos : 1<Y := by
    have dp : 1≤d := Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) dp
  have bpos : 1≤B := Nat.one_le_pow b 2 (by decide)
  have below : C<Y := by
    by_contra! hy
    have mult := Nat.mul_le_mul_right (B+1) hy
    nlinarith only [geom,mult,ypos]
  have above : Y<2*C := by
    by_contra! hc
    have mult := Nat.mul_le_mul_right (B+1) hc
    have m := Nat.mul_le_mul_right Y bpos
    nlinarith only [geom,mult,m]
  change t=d
  rcases lt_trichotomy t d with h | e | h
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤d by omega)
    rw [pow_succ] at shift
    change 2^t*2≤Y at shift
    omega
  · exact e
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤t by omega)
    rw [pow_succ] at shift
    change Y*2≤2^t at shift
    omega

theorem dyadic_value {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    (2:ℚ)^t/(C:ℚ)=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  rw [dyadic_exponent hb hu shape low high]
  let B := (2:ℚ)^b
  let Y := (2:ℚ)^(b*(u-1))
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<(C:ℚ) := by
    have hn : C≠0 := by rintro rfl; simp at shape
    exact_mod_cast Nat.pos_of_ne_zero hn
  have split : b*(u-1)+b=b*u := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ]
  have YB : Y*B=B^u := by
    rw [show Y*B=(2:ℚ)^(b*(u-1)+b) by rw [pow_add],split,pow_mul]
  have cs : (C:ℚ)*(B+1)=B^u+1 := by
    dsimp [B]
    rw [←pow_mul]
    exact_mod_cast shape
  change Y/(C:ℚ)=(1+1/B)/(1+1/B^u)
  have bu : 0<B^u := pow_pos bp _
  have bu1 : 0<B^u+1 := by positivity
  rw [show 1+1/B=(B+1)/B by field_simp,show 1+1/B^u=(B^u+1)/B^u by field_simp]
  have eq : Y*B*(B^u+1)=(C:ℚ)*(B+1)*B^u := by rw [YB,cs]; ring
  field_simp
  linear_combination eq

end EvenLayer

namespace EvenLayer

open Finset

theorem abundance_le {a : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p)) :
    (∏ p∈P,(((p:ℚ)+1)/(p:ℚ)))≤2 := by
  have coef : (2:ℕ)^a*243≤(2^a+1)*256 := Nat.mul_le_mul (by omega) (by decide)
  have h := Nat.mul_le_mul_right (∏ p∈P,(p+1)) coef
  rw [E] at h
  have ar : (2:ℕ)^a*243*(∏ p∈P,(p+1))≤2^a*243*(2*(∏ p∈P,p)) := by
    calc _≤_ := h
         _=_ := by rw [pow_succ]; ring
  have small := Nat.le_of_mul_le_mul_left ar (by positivity : 0<(2:ℕ)^a*243)
  have pos : (0:ℚ)<∏ p∈P,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).pos)
  rw [Finset.prod_div_distrib]
  apply (div_le_iff₀ pos).mpr
  have casts : ((∏ p∈P,(p+1) : ℕ) : ℚ) ≤ ((2*(∏ p∈P,p) : ℕ) : ℚ) := Nat.cast_le.mpr small
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using casts

theorem forest_ratio {C t : ℕ} {T : Finset ℕ} (hp : 0<C) (hT : ∀ p∈T,p.Prime)
    (h : C*(∏ p∈T,(p+1))=2^t*(∏ p∈T,p)) :
    (∏ p∈T,(((p:ℚ)+1)/(p:ℚ)))=(2:ℚ)^t/(C:ℚ) := by
  have pos : (0:ℚ)<∏ p∈T,(p:ℚ) := Finset.prod_pos (fun p hq => by exact_mod_cast (hT p hq).pos)
  have cp : (0:ℚ)<C := by exact_mod_cast hp
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff pos.ne' cp.ne').mpr
  have h' : (∏ p∈T,(p+1))*C=2^t*(∏ p∈T,p) := by rw [mul_comm]; exact h
  have casts := congrArg (fun v : ℕ => (v:ℚ)) h'
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using casts

/-- An even binary quotient either consumes a ternary factor in its own
descendant component, or forces an explicit Mersenne prime there. -/
theorem charged_or_mersenne {a b u C : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (cs : C∣2^a+1) (c3 : ¬3∣C) (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧
      (∀ p∈T, p∣C ∨ ∃ r∈T, p∣r+1) ∧
      ((∃ p∈T, 3∣p+1) ∨ 2^(b+1)-1∈T) := by
  classical
  obtain ⟨T,sub,roots,edges,close,unique,incoming,balance⟩ := component hP E cs c3
  refine ⟨T,sub,roots,edges,close,incoming,?_⟩
  by_cases marked : ∃ p∈T,3∣p+1
  · exact Or.inl marked
  right
  have free (p : ℕ) (hp : p∈T) : ¬3∣p+1 := fun div => marked ⟨p,hp,div⟩
  obtain ⟨t,bal⟩ := balance free
  have cp := Nat.pos_of_dvd_of_pos cs (by positivity)
  have cr : (0:ℚ)<C := by exact_mod_cast cp
  have ratio := forest_ratio cp (fun p h => (hP p (sub h)).1) bal
  let f (p : ℕ) := ((p:ℚ)+1)/(p:ℚ)
  have ge (p : ℕ) (hp : p∈P) : 1≤f p := by
    have pr : (0:ℚ)<p := by exact_mod_cast (hP p hp).1.pos
    dsimp [f]
    apply (le_div_iff₀ pr).mpr
    linarith
  have lt := Finset.prod_le_prod_of_subset_of_one_le (f:=f) sub
    (fun p hp => le_trans zero_le_one (ge p (sub hp))) (fun p hp _ => ge p hp)
  have hi : (2:ℚ)^t/C≤2 := by
    rw [←ratio]
    exact lt.trans (abundance_le (fun p h => (hP p h).1) E)
  have lo : (1:ℚ)≤2^t/C := by
    rw [←ratio]
    have fromEmpty := Finset.prod_le_prod_of_subset_of_one_le (f:=f) (Finset.empty_subset T)
      (fun p hp => False.elim (Finset.notMem_empty p hp))
      (fun p hp _ => ge p (sub hp))
    simpa [f] using fromEmpty
  have hi' : 2^t≤2*C := by exact_mod_cast (div_le_iff₀ cr).mp hi
  have lq := (le_div_iff₀ cr).mp lo
  rw [one_mul] at lq
  have lo' : C≤2^t := by exact_mod_cast lq
  have values := ratio.trans (dyadic_value (by omega) hu shape lo' hi')
  refine ForestMersenneTail.forced_even_forest hb hb3 hu T
    (fun p h => ⟨(hP p (sub h)).1,(hP p (sub h)).2.1⟩) ?_ unique ?_
  · intro p hp q pr n2 div
    exact close p hp q pr n2 (fun eq => free p hp (eq ▸ div)) div
  · rw [←values]
    apply Finset.prod_congr rfl
    intro p hp
    have pr : (p:ℚ)≠0 := by exact_mod_cast (hP p (sub hp)).1.ne_zero
    rw [add_div,div_self pr]

end EvenLayer

namespace EvenLayer

open Finset

def cubeFactor (k : ℕ) : ℕ := 2^k*(2^k-1)+1

theorem cube_shape (k : ℕ) : cubeFactor k*(2^k+1)=2^(k*3)+1 := by
  have id (B : ℕ) (hB : 0<B) : (B*(B-1)+1)*(B+1)=B^3+1 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [pow_mul]
  exact id (2^k) (by positivity)

theorem cube_square (k : ℕ) : 4*cubeFactor k=(2^(k+1)-1)^2+3 := by
  have id (B : ℕ) (hB : 0<B) : 4*(B*(B-1)+1)=(B*2-1)^2+3 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [show r.succ*2-1=2*r+1 by omega,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [pow_succ]
  exact id (2^k) (by positivity)

def layerIndex (b i : ℕ) : ℕ := b*3^i

theorem layer_index_succ (b i : ℕ) : layerIndex b (i+1)=layerIndex b i*3 := by
  simp only [layerIndex,pow_succ,mul_assoc]

theorem telescope (b m : ℕ) :
    (2^b+1)*(∏ i∈range m,cubeFactor (layerIndex b i))=2^(layerIndex b m)+1 := by
  induction m with
  | zero => simp [layerIndex]
  | succ i ih =>
    rw [Finset.prod_range_succ,←mul_assoc,ih,mul_comm,layer_index_succ,cube_shape]

theorem source_coprime {S C D : ℕ} {P : Finset ℕ} (hCD : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S) {q : ℕ} (hq : q∈P) (hc : q∣C) : ¬q∣D :=
  fun hd => simple q hq ((mul_dvd_mul hc hd).trans hCD)

theorem component_disjoint {S C D : ℕ} {P T U : Finset ℕ}
    (hp : ∀ q∈P, q.Prime ∧ q≠2) (hT : T⊆P) (hU : U⊆P)
    (cs : C∣S) (ds : D∣S) (cd : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S)
    (unique : ∀ q∈P, ∀ p∈P, ∀ r∈P, q∣p+1 → q∣r+1 → p=r)
    (tr : ∀ q∈P, q∣S → (q∈T ↔ q∣C)) (ur : ∀ q∈P, q∣S → (q∈U ↔ q∣D))
    (ti : ∀ q∈T, q∣C ∨ ∃ r∈T,q∣r+1) (ui : ∀ q∈U, q∣D ∨ ∃ r∈U,q∣r+1) :
    Disjoint T U := by
  classical
  apply Finset.disjoint_left.mpr
  intro p pt pu
  let V := T∩U
  have vne : V.Nonempty := ⟨p,Finset.mem_inter.mpr ⟨pt,pu⟩⟩
  let q := V.max' vne
  have qV : q∈V := V.max'_mem vne
  obtain ⟨qt,qu⟩ := Finset.mem_inter.mp qV
  have qp := hT qt
  by_cases root : q∣S
  · exact source_coprime cd simple qp ((tr q qp root).mp qt) ((ur q qp root).mp qu)
  · obtain ⟨r,rt,rd⟩ := (ti q qt).resolve_left (fun v => root (v.trans cs))
    obtain ⟨w,wu,wd⟩ := (ui q qu).resolve_left (fun v => root (v.trans ds))
    have eq := unique q qp r (hT rt) w (hU wu) rd wd
    have rV : r∈V := Finset.mem_inter.mpr ⟨rt,eq ▸ wu⟩
    have max : r≤q := V.le_max' r rV
    have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (hp q qp).1 (hp q qp).2 (hp r (hT rt)).1 (hp r (hT rt)).2 rd
    have qq := (hp q qp).1.two_le
    omega

end EvenLayer

namespace ExponentFiveStrip

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Remove the fixed 61 → 31 chain from the ordinary-prime balance. -/
theorem strip {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏ p∈P,p)) :
    (2^a+1)*256*(∏ p∈P \ {31,61},(p+1))=
      2^(a+1)*243*(∏ p∈P \ {31,61},p) := by
  classical
  obtain ⟨child,_,_,_,_,_,seed,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=5) (by decide : Nat.Prime 3)) E
  have h61 := seed 61 (by norm_num) (by decide) (by decide) (by decide)
  have h31 := child 31 (by norm_num) (by decide) (by decide) 61 h61 (by decide)
  have fix : ({31,61} : Finset ℕ)⊆P := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  rw [←Finset.prod_sdiff (f:=fun q : ℕ => q+1) fix,
    ←Finset.prod_sdiff (f:=fun q : ℕ => q) fix] at E
  have num : (∏ q∈({31,61}:Finset ℕ),(q+1))=1984 := by decide
  have den : (∏ q∈({31,61}:Finset ℕ),q)=1891 := by decide
  rw [num,den] at E
  nlinarith only [E]

theorem stripped_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=5) (hd : 1048576∣padicValNat 2 n) :
    ∃ Q : Finset ℕ, (∀ q∈Q, q∣n ∧ q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31 ∧ q≠61) ∧
      1048576≤padicValNat 2 n ∧ Even (padicValNat 2 n) ∧
      (2^(padicValNat 2 n)+1)*256*(∏ p∈Q,(p+1))=
        2^(padicValNat 2 n+1)*243*(∏ p∈Q,p) := by
  classical
  have hn := h.2.ne'
  have h2pos := Nat.prime_two.factorization_pos_of_dvd hn (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at h2pos
  have bound := Nat.le_of_dvd h2pos hd
  have even : Even (padicValNat 2 n) := by
    apply even_iff_two_dvd.mpr
    exact (by decide : 2∣1048576).trans hd
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hrP hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hrP
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrP)
    have small : ¬2≤n.factorization r := fun hi =>
      hr3 ((hr r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have stripped := strip hP E
  refine ⟨_,?_,bound,even,stripped⟩
  intro q hq
  obtain ⟨qP,qfixed⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨qr,q3⟩ := Finset.mem_filter.mp qP
  exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase qr),(hP q qP).1,
    (hP q qP).2,(fun x => q3 (by simp [x])),
    (fun x => qfixed (by simp [x])),(fun x => qfixed (by simp [x]))⟩

/-- The five available factors of three are all supplied by ordinary successors. -/
theorem valuation_sum {a : ℕ} {Q : Finset ℕ} (ha : Even a)
    (hQ : ∀ p∈Q, p.Prime ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p)) :
    ∑ p∈Q,(p+1).factorization 3=5 := by
  classical
  have root : ¬3∣2^a+1 := by
    intro hd
    obtain ⟨k,hk⟩ := ha
    have hp : (2:ZMod 3)^a=1 := by
      rw [hk,←two_mul,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    have hz : (2:ZMod 3)^a+1=0 := by
      simpa using (ZMod.natCast_eq_zero_iff (2^a+1) 3).mpr hd
    rw [hp] at hz
    exact (by decide : (1:ZMod 3)+1≠0) hz
  have nz (p : ℕ) (hp : p∈Q) : p≠0 := (hQ p hp).1.ne_zero
  have succnz (p : ℕ) (_ : p∈Q) : p+1≠0 := by omega
  have hp : (∏ q∈Q,q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have hs : (∏ q∈Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr succnz
  have hq0 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun v => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp v).symm)
  have two : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun div => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow div))
  have base : Nat.factorization 256 3=0 := by decide +kernel
  have five : Nat.factorization 243 3=5 := by decide +kernel
  have zero : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  have val := congrArg (fun v : ℕ => v.factorization 3) E
  change ((2^a+1)*256*(∏ p∈Q,(p+1))).factorization 3=
    (2^(a+1)*243*(∏ p∈Q,p)).factorization 3 at val
  rw [Nat.factorization_mul (by positivity) hs,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd root,base,Nat.factorization_prod_apply succnz,
    Nat.factorization_mul (by positivity) hp,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    two,five,Nat.factorization_prod_apply nz,zero] at val
  omega

end ExponentFiveStrip

namespace EvenLayer

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem even_binary_mod {k : ℕ} (hk : Even k) : (2^k+1)%3=2 := by
  obtain ⟨j,hj⟩ := hk
  rw [hj,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
  norm_num

end EvenLayer

namespace EvenLayer

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The membership information for the descendants of a particular source factor. -/
structure Part (Q : Finset ℕ) (S C : ℕ) (T : Finset ℕ) : Prop where
  sub : T⊆Q
  root : ∀ q∈Q, q∣S → (q∈T ↔ q∣C)
  edge : ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T ↔ r∈T)
  parent : ∀ p∈T, p∣C ∨ ∃ r∈T,p∣r+1

theorem all_parents {a : ℕ} {Q : Finset ℕ} (qp : ∀ p∈Q, p.Prime ∧ p≠2)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p)) :
    ∀ p∈Q, p∣2^a+1 ∨ ∃ r∈Q, p∣r+1 := by
  intro p hp
  have d := (dvd_prod_of_mem (fun i : ℕ => i) hp).mul_left (2^(a+1)*243)
  rw [← E] at d
  rcases (qp p hp).1.dvd_mul.mp d with lhs | right
  · rcases (qp p hp).1.dvd_mul.mp lhs with seed | even
    · exact Or.inl seed
    · have d2 := (qp p hp).1.dvd_of_dvd_pow (show p∣2^8 from even)
      exact False.elim ((qp p hp).2 ((Nat.prime_dvd_prime_iff_eq (qp p hp).1 Nat.prime_two).mp d2))
  · exact Or.inr (((qp p hp).1.prime.dvd_finsetProd_iff _).mp right)

theorem cover_parts {Q : Finset ℕ} {S : ℕ} {F : Fin 3 → ℕ} {T : Fin 3 → Finset ℕ}
    (qp : ∀ p∈Q,p.Prime ∧ p≠2) (src : (∏ i,F i)=S)
    (parts : ∀ i,Part Q S (F i) (T i)) (up : ∀ p∈Q,p∣S ∨ ∃ r∈Q,p∣r+1) :
    ∀ p∈Q, ∃ i,p∈T i := by
  classical
  intro p hp
  by_contra! missing
  let V := Q.filter (fun q => ∀ i, q∉T i)
  have ne : V.Nonempty := ⟨p,mem_filter.mpr ⟨hp,missing⟩⟩
  let q := V.max' ne
  have qm := mem_filter.mp (show q∈V from V.max'_mem ne)
  rcases up q qm.1 with seed | ⟨r,rq,rd⟩
  · have div : q∣∏ i,F i := src ▸ seed
    obtain ⟨i,_,fi⟩ := ((qp q qm.1).1.prime.dvd_finsetProd_iff _).mp div
    exact qm.2 i (((parts i).root q qm.1 seed).mpr fi)
  · have rv : r∈V := mem_filter.mpr ⟨rq,fun i rin =>
      qm.2 i (((parts i).edge q qm.1 r rq rd).mpr rin)⟩
    have maxi : r≤q := V.le_max' r rv
    have inc := two_mul_le (qp q qm.1).1 (qp q qm.1).2 (qp r rq).1 (qp r rq).2 rd
    have p2 := (qp q qm.1).1.two_le
    omega

theorem apart_parts {Q : Finset ℕ} {S : ℕ} {F : Fin 3 → ℕ} {T : Fin 3 → Finset ℕ}
    (qp : ∀ q∈Q,q.Prime ∧ q≠2) (src : (∏ i,F i)=S)
    (parts : ∀ i,Part Q S (F i) (T i))
    (simple : ∀ q∈Q,¬q*q∣S)
    (unique : ∀ q∈Q,∀ p∈Q,∀ r∈Q,q∣p+1 → q∣r+1 → p=r) :
    ∀ i j,i≠j → Disjoint (T i) (T j) := by
  classical
  have each (i : Fin 3) : F i∣S := src ▸ dvd_prod_of_mem F (mem_univ i)
  intro i j ne
  have pair : F i*F j∣S := by
    have d := Finset.prod_dvd_prod_of_subset {i,j} univ F (Finset.subset_univ _)
    have nj : i∉({j}:Finset (Fin 3)) := by simpa using ne
    rw [Finset.prod_insert nj,Finset.prod_singleton] at d
    exact src ▸ d
  exact component_disjoint qp (parts i).sub (parts j).sub (each i) (each j) pair simple unique
    (parts i).root (parts j).root (parts i).parent (parts j).parent

theorem partition_sum {Q : Finset ℕ} {T : Fin 3 → Finset ℕ} (v : ℕ→ℕ)
    (sub : ∀ i,T i⊆Q) (cover : ∀ q∈Q,∃ i,q∈T i)
    (apart : ∀ i j,i≠j → Disjoint (T i) (T j)) :
    (∑ q∈T 0,v q)+(∑ q∈T 1,v q)+(∑ q∈T 2,v q)=∑ q∈Q,v q := by
  classical
  have eq : Q=(T 0∪T 1)∪T 2 := by
    ext q
    constructor
    · intro qQ
      obtain ⟨i,hi⟩ := cover q qQ
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
      · exact Finset.mem_union_right _ hi
    · intro h
      rcases mem_union.mp h with ab | c
      · rcases mem_union.mp ab with a | b
        · exact sub 0 a
        · exact sub 1 b
      · exact sub 2 c
  have dis : Disjoint (T 0∪T 1) (T 2) := Finset.disjoint_union_left.mpr
    ⟨apart 0 2 (by decide),apart 1 2 (by decide)⟩
  rw [eq,Finset.sum_union dis,Finset.sum_union (apart 0 1 (by decide))]

theorem one_two_two (v : Fin 3 → ℕ) (total : v 0+v 1+v 2=5)
    (positive : ∀i,1≤v i) (unique : ∀i j,i≠j → v i=1 → v j=1 → False) :
    ∃ d,v d=1 ∧ ∀i,i≠d → v i=2 := by
  have a := positive 0
  have b := positive 1
  have c := positive 2
  have ab := unique 0 1 (by decide)
  have ac := unique 0 2 (by decide)
  have bc := unique 1 2 (by decide)
  by_cases h0 : v 0=1
  · have n1 : v 1≠1 := ab h0
    have n2 : v 2≠1 := ac h0
    have e1 : v 1=2 := by omega
    have e2 : v 2=2 := by omega
    refine ⟨0,h0,?_⟩
    intro i ne
    fin_cases i
    · exact False.elim (ne rfl)
    · exact e1
    · exact e2
  by_cases h1 : v 1=1
  · have n2 : v 2≠1 := bc h1
    have e0 : v 0=2 := by omega
    have e2 : v 2=2 := by omega
    refine ⟨1,h1,?_⟩
    intro i ne
    fin_cases i
    · exact e0
    · exact False.elim (ne rfl)
    · exact e2
  · have e0 : v 0=2 := by omega
    have e1 : v 1=2 := by omega
    refine ⟨2,by omega,?_⟩
    intro i ne
    fin_cases i
    · exact e0
    · exact e1
    · exact False.elim (ne rfl)

end EvenLayer

namespace E5ComponentCharge

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)
open BinarySourceComponent (component_primes component_factorization)

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

/-- The residual component has one copy of each of its ordinary primes; all
remaining odd factors arise from the powers of three in its successors. -/
theorem factorization {a C J e : ℕ} {Q T : Finset ℕ}
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*J*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q))
    (hCS : C∣2^a+1) (three : ¬3∣C) (sub : T⊆Q)
    (roots : ∀q∈Q,q∣2^a+1 → (q∈T ↔ q∣C))
    (edge : ∀q∈Q,∀r∈Q,q∣r+1 → (q∈T ↔ r∈T))
    (incoming : ∀q∈T,q∣C ∨ ∃r∈T,q∣r+1) :
    ∃ t : ℕ, C*(∏p∈T,(p+1)) =
      2^t*3^(∑p∈T,(p+1).factorization 3)*(∏p∈T,p) := by
  let X := C*(∏p∈T,(p+1))
  have hC : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  have hP : 0<∏p∈T,(p+1) := prod_pos fun p _ => by omega
  have hX : X≠0 := (Nat.mul_pos hC hP).ne'
  have pair (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 := ⟨(hQ p hp).1,(hQ p hp).2.1⟩
  have ker : ∀p,p.Prime → p∣3^e → p∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  have off {p : ℕ} (neq : p≠3) : p∉({3}:Finset ℕ) := by simpa using neq
  obtain ⟨child,root,_⟩ := facts pair ker E
  have support := fun p pr h2 h3 => component_primes hCS sub
    (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
    roots edge incoming (q:=p) pr h2 h3
  have cover : X ∣ (2^a+1)*J*(∏q∈Q,(q+1)) :=
    (mul_dvd_mul hCS (prod_dvd_prod_of_subset T Q (fun r : ℕ => r+1) sub)).trans
      ⟨J,by change (2^a+1)*J*(∏q∈Q,(q+1))=((2^a+1)*(∏q∈Q,(q+1)))*J; ring⟩
  have simple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro bad
    obtain ⟨prime,h2,h3⟩ := hQ p (sub hp)
    exact S_sq pair ker E prime h2 (off h3) ((show p*p∣X by simpa [pow_two] using bad).trans cover)
  have raw := component_factor_all hX (fun p hp => hQ p (sub hp)) support simple
  have v3 : X.factorization 3=∑p∈T,(p+1).factorization 3 := by
    change (C*(∏p∈T,(p+1))).factorization 3=_
    rw [Nat.factorization_mul hC.ne' hP.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd three,zero_add]
    exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  refine ⟨X.factorization 2,?_⟩
  rw [←v3]
  exact raw

/-- A component with one factor of three has this exact rational abundance. -/
theorem charge_one {a C J e : ℕ} {Q T : Finset ℕ}
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*J*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q))
    (hCS : C∣2^a+1) (three : ¬3∣C) (sub : T⊆Q)
    (roots : ∀q∈Q,q∣2^a+1 → (q∈T ↔ q∣C))
    (edge : ∀q∈Q,∀r∈Q,q∣r+1 → (q∈T ↔ r∈T))
    (incoming : ∀q∈T,q∣C ∨ ∃r∈T,q∣r+1)
    (one : (∑p∈T,(p+1).factorization 3)=1) :
    ∃ t : ℕ, (∏p∈T,(((p:ℚ)+1)/(p:ℚ)))=3*(2:ℚ)^t/(C:ℚ) := by
  obtain ⟨t,bal⟩ := factorization hQ E hCS three sub roots edge incoming
  rw [one,pow_one] at bal
  have casted : (C:ℚ)*(∏p∈T,((p:ℚ)+1))=(2:ℚ)^t*3*(∏p∈T,(p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
      using congrArg (fun z : ℕ => (z : ℚ)) bal
  have cpos : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  have cnz : (C:ℚ)≠0 := by exact_mod_cast cpos.ne'
  have pnz : (∏p∈T,(p:ℚ))≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (hQ p (sub hp)).1.ne_zero
  refine ⟨t,?_⟩
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff pnz cnz).mpr
  nlinarith only [casted]

end E5ComponentCharge
namespace EvenLayer
open Finset
theorem part_value {a C : ℕ} {Q T : Finset ℕ}
    (qp : ∀p∈Q, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p))
    (cs : C∣2^a+1) (no3 : ¬3∣C) (part : Part Q (2^a+1) C T) :
    ∃ t : ℕ, (∏ p∈T,(((p:ℚ)+1)/p))*(C:ℚ)=
      (3:ℚ)^(∑ p∈T,(p+1).factorization 3)*2^t := by
  obtain ⟨t,bal⟩ := E5ComponentCharge.factorization (J:=256) (e:=5)
    qp E cs no3 part.sub part.root part.edge part.parent
  have casted := congrArg (fun v : ℕ => (v:ℚ)) bal
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at casted
  have pnz : (∏ p∈T,(p:ℚ))≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (qp p (part.sub hp)).1.ne_zero
  refine ⟨t,?_⟩
  rw [Finset.prod_div_distrib]
  field_simp
  linear_combination casted
end EvenLayer
namespace ExponentFiveStrip

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- For every prime in the binary source the order argument gives a uniform
lower bound. Only the odd prime condition and the exponent divisibility enter. -/
theorem large_source_order {p a : ℕ} (hp : p.Prime) (hodd : 2<p)
    (ha : 1048576∣a) (hd : p∣2^a+1) : 2097152∣p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have anti : (-1:ZMod p)≠1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have div : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) div)
  have hz : (2:ZMod p)^a+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
  have hneg : (2:ZMod p)^a=-1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨k,hk⟩ := ha
  let x := (2:ZMod p)^k
  have half : x^1048576=-1 := by
    change ((2:ZMod p)^k)^1048576=-1
    rw [←pow_mul,mul_comm,←hk]
    exact hneg
  have ord : orderOf x=2^(20+1) := orderOf_eq_prime_pow (p:=2) (n:=20)
    (by rw [show (2:ℕ)^20=1048576 by decide,half]; exact anti)
    (by rw [show (2:ℕ)^(20+1)=1048576*2 by decide,pow_mul,half]; norm_num)
  have nonzero : x≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  have factor := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at factor
  exact factor
end ExponentFiveStrip
namespace E1052NoThree

open Finset EvenLayer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev abundance (T : Finset ℕ) : ℚ := ∏p∈T,(((p:ℚ)+1)/p)
abbrev charge (T : Finset ℕ) : ℕ := ∑p∈T,(p+1).factorization 3
end E1052NoThree
namespace E1052NoThree

open Finset EvenLayer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- The complementary base component, including a paying binary source prime,
for an arbitrary geometric quotient. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem base_for_quotient {a b k C : ℕ} {Q U : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (even : Even b) (big : 51≤b) (hd : 1048576∣a) (shape : a=b*k)
    (formula : C*(2^b+1)=2^(b*k)+1) (u : Part Q (2^a+1) C U) :
    ∃T : Finset ℕ, Part Q (2^a+1) (2^b+1) T ∧ T∪U=Q ∧ Disjoint T U ∧
      ∃z∈T, 1048576≤z ∧ 3∣z+1 := by
  classical
  let S := 2^a+1
  let B := 2^b+1
  have factor : B*C=S := by
    change (2^b+1)*C=2^a+1
    rw [mul_comm,formula,←shape]
  have bd : B∣S := Dvd.intro _ factor
  have cd : C∣S := Dvd.intro_left _ factor
  have bs := even_binary_mod even
  have b3 : ¬3∣B := by change ¬3∣2^b+1; omega
  obtain ⟨T,ts,roots,edges,_,_,parents,_⟩ := component qp E bd b3
  have t : Part Q S B T := ⟨ts,roots,edges,parents⟩
  have us := u.sub
  have rs := u.root
  have ps := u.parent
  have q2 (p : ℕ) (h : p∈Q) : p.Prime ∧ p≠2 := ⟨(qp p h).1,(qp p h).2.1⟩
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨_,fromRoot,unique,_,sqs,_,_,_⟩ := facts q2 K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  have dis := component_disjoint q2 ts us bd cd (show B*C∣S from factor ▸ dvd_refl _)
    (fun q h => sqs q (qp q h).1 (qp q h).2.1 (off (qp q h).2.2))
    (fun q h => unique q (qp q h).1 (qp q h).2.1 (off (qp q h).2.2)) roots rs parents ps
  let F : Fin 3→ℕ := ![B,C,1]
  let V : Fin 3→Finset ℕ := ![T,U,∅]
  have prod : (∏i,F i)=S := by simpa [F,Fin.prod_univ_three] using factor
  have ep : Part Q S 1 ∅ := by
    refine ⟨empty_subset _,?_,?_,?_⟩
    · intro q h _
      simp [(qp q h).1.ne_one]
    · intros; simp
    · intros; simp_all
  have parts : ∀i,Part Q S (F i) (V i) := by intro i; fin_cases i; exact t; exact u; exact ep
  have cover := cover_parts q2 prod parts (all_parents q2 E)
  have cover2 : T∪U=Q := by
    apply subset_antisymm (union_subset ts us)
    intro q h
    obtain ⟨i,hi⟩ := cover q h
    fin_cases i
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi
    · exact False.elim (notMem_empty q hi)
  obtain ⟨z,pr,zB,zm⟩ := exists_prime_mod3 B bs
  have zn2 : z≠2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    change 2∣2^b+1 at zB
    rw [hj,pow_succ] at zB
    omega
  have zS := zB.trans bd
  have zq := fromRoot z pr zn2 (off (by omega)) zS
  have zt := (roots z zq zS).mpr zB
  have bigz := Nat.le_of_dvd (by omega : 0<z-1) (ExponentFiveStrip.large_source_order pr
    (lt_of_le_of_ne pr.two_le zn2.symm) hd zS)
  exact ⟨T,t,cover2,dis,z,zt,by omega,by omega⟩

end E1052NoThree

/-! A finite prime-window checker for one of the two components.
The path bound and enumeration adapt @aroth01's #42246. -/
namespace SevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))


def hint (p : ℕ) : ℕ := (if Nat.blt p 2303 then (if Nat.blt p 535 then (if Nat.blt p 187 then (if Nat.blt p 93 then (if Nat.blt p 39 then (if Nat.blt p 25 then (if Nat.blt p 15 then 3 else (if Nat.blt p 21 then 3 else 3)) else (if Nat.blt p 33 then (if Nat.blt p 27 then 5 else 3) else (if Nat.blt p 35 then 3 else 5))) else (if Nat.blt p 65 then (if Nat.blt p 55 then (if Nat.blt p 51 then 3 else 3) else (if Nat.blt p 63 then 5 else 3)) else (if Nat.blt p 85 then (if Nat.blt p 77 then 5 else 7) else (if Nat.blt p 87 then 5 else 3)))) else (if Nat.blt p 141 then (if Nat.blt p 121 then (if Nat.blt p 95 then 3 else (if Nat.blt p 111 then 5 else 3)) else (if Nat.blt p 133 then (if Nat.blt p 123 then 11 else 3) else (if Nat.blt p 135 then 7 else 3))) else (if Nat.blt p 161 then (if Nat.blt p 145 then (if Nat.blt p 143 then 3 else 11) else (if Nat.blt p 155 then 5 else 5)) else (if Nat.blt p 175 then (if Nat.blt p 171 then 7 else 3) else (if Nat.blt p 185 then 5 else 5))))) else (if Nat.blt p 351 then (if Nat.blt p 253 then (if Nat.blt p 207 then (if Nat.blt p 203 then 11 else (if Nat.blt p 205 then 7 else 5)) else (if Nat.blt p 243 then (if Nat.blt p 215 then 3 else 5) else (if Nat.blt p 247 then 3 else 13))) else (if Nat.blt p 287 then (if Nat.blt p 261 then (if Nat.blt p 255 then 11 else 3) else (if Nat.blt p 267 then 3 else 3)) else (if Nat.blt p 323 then (if Nat.blt p 305 then 7 else 5) else (if Nat.blt p 343 then 17 else 7)))) else (if Nat.blt p 411 then (if Nat.blt p 375 then (if Nat.blt p 365 then 3 else (if Nat.blt p 371 then 5 else 7)) else (if Nat.blt p 395 then (if Nat.blt p 381 then 3 else 3) else (if Nat.blt p 407 then 5 else 11))) else (if Nat.blt p 511 then (if Nat.blt p 495 then (if Nat.blt p 415 then 3 else 5) else (if Nat.blt p 507 then 3 else 3)) else (if Nat.blt p 515 then (if Nat.blt p 513 then 7 else 3) else (if Nat.blt p 527 then 5 else 17)))))) else (if Nat.blt p 1375 then (if Nat.blt p 917 then (if Nat.blt p 763 then (if Nat.blt p 611 then (if Nat.blt p 543 then 5 else (if Nat.blt p 575 then 3 else 5)) else (if Nat.blt p 703 then (if Nat.blt p 687 then 13 else 3) else (if Nat.blt p 731 then 19 else 17))) else (if Nat.blt p 791 then (if Nat.blt p 767 then (if Nat.blt p 765 then 7 else 3) else (if Nat.blt p 785 then 13 else 5)) else (if Nat.blt p 815 then (if Nat.blt p 803 then 7 else 11) else (if Nat.blt p 845 then 5 else 5)))) else (if Nat.blt p 1071 then (if Nat.blt p 1015 then (if Nat.blt p 973 then 7 else (if Nat.blt p 975 then 7 else 3)) else (if Nat.blt p 1027 then (if Nat.blt p 1023 then 5 else 3) else (if Nat.blt p 1055 then 13 else 5))) else (if Nat.blt p 1127 then (if Nat.blt p 1083 then (if Nat.blt p 1081 then 3 else 23) else (if Nat.blt p 1115 then 3 else 5)) else (if Nat.blt p 1205 then (if Nat.blt p 1145 then 7 else 5) else (if Nat.blt p 1295 then 5 else 5))))) else (if Nat.blt p 1835 then (if Nat.blt p 1535 then (if Nat.blt p 1463 then (if Nat.blt p 1407 then 5 else (if Nat.blt p 1461 then 3 else 3)) else (if Nat.blt p 1503 then (if Nat.blt p 1501 then 7 else 19) else (if Nat.blt p 1527 then 3 else 3))) else (if Nat.blt p 1631 then (if Nat.blt p 1547 then (if Nat.blt p 1541 then 5 else 23) else (if Nat.blt p 1625 then 7 else 5)) else (if Nat.blt p 1691 then (if Nat.blt p 1673 then 7 else 7) else (if Nat.blt p 1727 then 19 else 11)))) else (if Nat.blt p 2163 then (if Nat.blt p 2047 then (if Nat.blt p 1983 then (if Nat.blt p 1947 then 5 else 3) else (if Nat.blt p 2031 then 3 else 3)) else (if Nat.blt p 2067 then (if Nat.blt p 2065 then 23 else 5) else (if Nat.blt p 2073 then 3 else 3))) else (if Nat.blt p 2195 then (if Nat.blt p 2173 then (if Nat.blt p 2167 then 3 else 11) else (if Nat.blt p 2175 then 41 else 3)) else (if Nat.blt p 2285 then (if Nat.blt p 2255 then 5 else 5) else (if Nat.blt p 2291 then 5 else 29))))))) else (if Nat.blt p 12015 then (if Nat.blt p 4335 then (if Nat.blt p 3215 then (if Nat.blt p 2921 then (if Nat.blt p 2537 then (if Nat.blt p 2321 then 7 else (if Nat.blt p 2375 then 11 else 5)) else (if Nat.blt p 2793 then (if Nat.blt p 2751 then 43 else 3) else (if Nat.blt p 2815 then 3 else 5))) else (if Nat.blt p 3055 then (if Nat.blt p 3007 then (if Nat.blt p 3003 then 23 else 3) else (if Nat.blt p 3047 then 31 else 11)) else (if Nat.blt p 3095 then (if Nat.blt p 3071 then 5 else 37) else (if Nat.blt p 3101 then 5 else 7)))) else (if Nat.blt p 3895 then (if Nat.blt p 3293 then (if Nat.blt p 3245 then 5 else (if Nat.blt p 3263 then 5 else 13)) else (if Nat.blt p 3437 then (if Nat.blt p 3383 then 37 else 17) else (if Nat.blt p 3455 then 7 else 5))) else (if Nat.blt p 4095 then (if Nat.blt p 3903 then (if Nat.blt p 3901 then 5 else 47) else (if Nat.blt p 4063 then 3 else 17)) else (if Nat.blt p 4135 then (if Nat.blt p 4131 then 3 else 3) else (if Nat.blt p 4223 then 5 else 41))))) else (if Nat.blt p 6767 then (if Nat.blt p 5587 then (if Nat.blt p 4511 then (if Nat.blt p 4347 then 3 else (if Nat.blt p 4505 then 3 else 5)) else (if Nat.blt p 4607 then (if Nat.blt p 4571 then 13 else 7) else (if Nat.blt p 5075 then 17 else 5))) else (if Nat.blt p 6095 then (if Nat.blt p 5855 then (if Nat.blt p 5631 then 37 else 3) else (if Nat.blt p 6015 then 5 else 3)) else (if Nat.blt p 6503 then (if Nat.blt p 6335 then 5 else 5) else (if Nat.blt p 6587 then 7 else 7)))) else (if Nat.blt p 9215 then (if Nat.blt p 8127 then (if Nat.blt p 7803 then (if Nat.blt p 7791 then 67 else 3) else (if Nat.blt p 7807 then 3 else 37)) else (if Nat.blt p 8671 then (if Nat.blt p 8381 then 3 else 17) else (if Nat.blt p 9143 then 13 else 41))) else (if Nat.blt p 11263 then (if Nat.blt p 9755 then (if Nat.blt p 9503 then 5 else 13) else (if Nat.blt p 11175 then 5 else 3)) else (if Nat.blt p 11711 then (if Nat.blt p 11705 then 7 else 5) else (if Nat.blt p 12013 then 7 else 41)))))) else (if Nat.blt p 31213 then (if Nat.blt p 18023 then (if Nat.blt p 13823 then (if Nat.blt p 12395 then (if Nat.blt p 12191 then 3 else (if Nat.blt p 12287 then 73 else 11)) else (if Nat.blt p 13517 then (if Nat.blt p 13175 then 5 else 5) else (if Nat.blt p 13715 then 7 else 5))) else (if Nat.blt p 16521 then (if Nat.blt p 16255 then (if Nat.blt p 15615 then 23 else 3) else (if Nat.blt p 16383 then 5 else 3)) else (if Nat.blt p 16895 then (if Nat.blt p 16525 then 3 else 5) else (if Nat.blt p 17343 then 5 else 3)))) else (if Nat.blt p 24027 then (if Nat.blt p 19511 then (if Nat.blt p 18431 then 67 else (if Nat.blt p 19007 then 7 else 83)) else (if Nat.blt p 22527 then (if Nat.blt p 22351 then 109 else 7) else (if Nat.blt p 23411 then 3 else 41))) else (if Nat.blt p 25145 then (if Nat.blt p 24383 then (if Nat.blt p 24031 then 3 else 7) else (if Nat.blt p 24575 then 37 else 5)) else (if Nat.blt p 27035 then (if Nat.blt p 26015 then 5 else 5) else (if Nat.blt p 29267 then 5 else 7))))) else (if Nat.blt p 45055 then (if Nat.blt p 33527 then (if Nat.blt p 32761 then (if Nat.blt p 31215 then 7 else (if Nat.blt p 32511 then 3 else 3)) else (if Nat.blt p 32767 then (if Nat.blt p 32763 then 181 else 3) else (if Nat.blt p 33043 then 7 else 173))) else (if Nat.blt p 36863 then (if Nat.blt p 36047 then (if Nat.blt p 36041 then 13 else 23) else (if Nat.blt p 36575 then 11 else 5)) else (if Nat.blt p 40553 then (if Nat.blt p 38015 then 191 else 5) else (if Nat.blt p 44703 then 107 else 3)))) else (if Nat.blt p 54071 then (if Nat.blt p 49151 then (if Nat.blt p 48063 then (if Nat.blt p 48055 then 5 else 5) else (if Nat.blt p 49145 then 3 else 5)) else (if Nat.blt p 50687 then (if Nat.blt p 49565 then 23 else 5) else (if Nat.blt p 52031 then 7 else 7))) else (if Nat.blt p 62427 then (if Nat.blt p 55295 then (if Nat.blt p 54863 then 139 else 83) else (if Nat.blt p 58535 then 5 else 5)) else (if Nat.blt p 65523 then (if Nat.blt p 65023 then 3 else 7) else (if Nat.blt p 65535 then 3 else 3))))))))
def comp (p : ℕ) : Bool :=
  let d := hint p
  Nat.blt 1 d && Nat.blt d p && (p % d == 0)
/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 2 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 2 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

structure Spec where
  charge : ℕ
  scale : ℕ
  base : Bool
  deriving DecidableEq

def weight (P : Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def padding (m : Spec) := 3^(5-m.charge)
def upOkA (m : Spec) (Pi S : ℕ) := Nat.blt (3^m.charge*262145*Pi) (262144*m.scale*S)
def upOk (m : Spec) (X : List ℕ) := upOkA m X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/

def ledgerLeft (m : Spec) (X : List ℕ) := ledgerLeftA (padding m * succProd X)
def lowOkA (m : Spec) (O : List ℕ) (S Pi N : ℕ) :=
  Nat.ble 5 N && Nat.blt
    (262145*m.scale*S*(N+1)^(O.length+ledgerLeftA (padding m*S)+1))
    (3^m.charge*262144*Pi*(N-1)^(O.length+ledgerLeftA (padding m*S))*(N-3))
def lowOk (m : Spec) (X : List ℕ) (N : ℕ) := lowOkA m (opens X) (succProd X) X.prod N
structure Ctx (P : Finset ℕ) (m : Spec) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1

  led : ¬ 3^6 ∣ ∏ p∈P,(p+1)
  cap : ¬ 3^6 ∣ padding m * ∏ p∈P,(p+1)
  root : m.base=true → ∃r∈P,1048576≤r ∧ 3∣r+1
  lower : (3:ℚ)^m.charge*262144 ≤ 262145*(m.scale:ℚ)*weight P
  upper : 262144*(m.scale:ℚ)*weight P ≤ (3:ℚ)^m.charge*262145
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)


theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p≠2) : comp p=false  := by
  by_contra h
  unfold comp at h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 2)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 2 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 2 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.


def reserveOk (m : Spec) (X : List ℕ) (S : ℕ) : Bool :=
  ((padding m*S)%729 == 0) ||
    (m.base && (padding m*S)%243 == 0 && !(X.any (fun x => Nat.ble 1048576 x)))

theorem reserve_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk m X (succProd X) = true) : False := by
  simp only [reserveOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with full | ⟨⟨base,used⟩,outside⟩
  · have d := prod_mul_dvd h.1 h.2.1 (T:=∅) (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty,one_mul] at d
    exact C.cap ((Nat.dvd_of_mod_eq_zero full).trans (Nat.mul_dvd_mul_left _ d))
  · obtain ⟨r,hr,big,d3⟩ := C.root base
    have nr : r ∉ X := by
      intro hin
      have hit : X.any (fun x => Nat.ble 1048576 x) = true :=
        List.any_eq_true.mpr ⟨r,hin,Nat.ble_eq.mpr big⟩
      simp [hit] at outside
    have d := prod_mul_dvd h.1 h.2.1 (T:={r}) (Finset.singleton_subset_iff.mpr hr)
      (fun x hx => (Finset.mem_singleton.mp hx) ▸ nr)
    rw [Finset.prod_singleton] at d
    have d' := Nat.mul_dvd_mul d3 (Nat.dvd_of_mod_eq_zero used)
    rw [mul_left_comm (r+1)] at d'
    exact C.cap (d'.trans (Nat.mul_dvd_mul_left _ d))
theorem cand_mem {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX hc2 fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp


theorem partial_weight {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) : (succProd X:ℚ)/X.prod ≤ weight P := by
  have pos : ∀x∈X,0<x := fun x hx => (C.hP x (h.1 x hx)).1.pos
  have sub : X.toFinset ⊆ P := fun x hx => h.1 x (List.mem_toFinset.mp hx)
  unfold weight
  rw [←weight_list X pos,←List.prod_toFinset _ h.2.1]
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p hp; positivity
  · intro p hp _; have : (0:ℚ) ≤ 1 / (p:ℚ) := by positivity
    linarith

theorem up_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (chk : upOk m X = true) : False := by
  have pos : (0:ℚ)<X.prod := by exact_mod_cast List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have lim := (mul_le_mul_of_nonneg_left (partial_weight C h)
      (by positivity : 0≤262144*(m.scale:ℚ))).trans C.upper
  rw [←mul_div_assoc,div_le_iff₀ pos] at lim
  have v := Nat.blt_eq.mp chk
  exact (not_lt_of_ge lim) (by exact_mod_cast v)
theorem final_ineq {S Pi N E F G : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : F * S * (N + 1) ^ (E + 1) < G * Pi * (N - 1) ^ E * (N - 3)) :
    (F : ℚ) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < G := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (F : ℚ) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      ((F : ℚ) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        ((Pi : ℚ) * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk m X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change 262145 * m.scale * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft m X + 1) <
    3^m.charge * 262144 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft m X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hc2
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * (padding m * succProd X) :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [mul_left_comm] at hd
      exact C.cap (hd.trans (Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_right h2 _).trans h1)))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft m X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP

  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have lim := final_ineq hN5 hPipos hnum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at lim
  have hQle := hpath.trans hRbound
  have hs := C.lower
  unfold weight at hs
  rw [←hsplitP] at hs
  have cmp := mul_le_mul_of_nonneg_left hQle
    (by positivity : 0 ≤ (262145:ℚ)*m.scale*((succProd X:ℚ)/X.prod))
  linarith only [hs,cmp,lim]
def search (m : Spec) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA m Pi S || lowOkA m O S Pi N || reserveOk m X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search m holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search m holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search m holes f X (y :: Y) N O S Pi r

theorem sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search m holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search m holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h


end SevenForest

/-! Transfer of the geometric component decomposition from #45124 to the six arithmetic tests. -/
namespace SevenBridge
open Finset EvenLayer E1052NoThree SevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
private theorem narrow_binary_scale {b C : ℕ} (big : 51≤b)
    (shape : C=2^b+1 ∨ C=cubeFactor b) :
    ∃d : ℕ, 1048575*2^d≤1048576*C ∧ 1048576*C≤1048577*2^d := by
  have large : 1048576≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) (show 20≤b by omega)
  rcases shape with rfl | rfl
  · exact ⟨b,by omega,by omega⟩
  · refine ⟨2*b,?_⟩
    have deg : (2:ℕ)^(2*b)=(2^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
    have val : cubeFactor b+2^b=(2^b)^2+1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^b≠0 by positivity)
      unfold cubeFactor
      rw [hk]
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
      ring
    have bound : 1048576*(2:ℕ)^b≤(2^b)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ large
    rw [deg]
    constructor <;> omega

private theorem narrow_charge {C d t : ℕ} {A m L U : ℚ} (j : ℕ)
    (low : (1048575:ℚ)*2^d≤1048576*(C:ℚ)) (high : (1048576:ℚ)*C≤1048577*2^d)
    (hA : 1≤A) (hA2 : A≤2) (value : A*(C:ℚ)=m*(2:ℚ)^t)
    (below : 1048576*m<1048575*(2:ℚ)^(j+2)) (above : 2097154*(2:ℚ)^j<1048576*m)
    (hL : 0≤L) (hU : 0≤U)
    (left : L*1048577*(2:ℚ)^(j+1)≤1048576*m)
    (right : 1048576*m≤U*1048575*(2:ℚ)^(j+1)) : L≤A ∧ A≤U := by
  have cp : (0:ℚ)≤C := by positivity
  have ep : (0:ℚ)<2^t := by positivity
  have dp : (0:ℚ)<2^d := by positivity
  have pos : (0:ℚ)<C := by linarith
  have atleast := le_mul_of_one_le_left cp hA
  have atmost := mul_le_mul_of_nonneg_right hA2 cp
  have lhs : ¬t+(j+2)≤d := by
    intro h
    have deg : (2:ℚ)^(t+(j+2))≤2^d := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right below ep
    nlinarith only [atleast,value,low,deg,vv]
  have rhs : ¬d≤t+j := by
    intro h
    have deg : (2:ℚ)^d≤2^(t+j) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right above ep
    nlinarith only [atmost,value,high,deg,vv]
  have he : d=t+(j+1) := by omega
  rw [he,pow_add] at low high
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left high hL
    have h2 := mul_le_mul_of_nonneg_right left ep.le
    nlinarith only [h1,h2,value]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left low hU
    have h2 := mul_le_mul_of_nonneg_right right ep.le
    nlinarith only [h1,h2,value]
private theorem near_geometric_scale {b u C : ℕ} (big : 51≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) :
    2251799813685247*2^(b*(u-1))≤2251799813685248*C ∧ C≤2^(b*(u-1)) := by
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^(b*(u-1))
  have split : b*u=b+b*(u-1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [ht,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have eq : C*(B+1)=B*Y+1 := by simpa only [split,pow_add,B,Y] using shape
  have bbig : 2251799813685248≤B := Nat.pow_le_pow_right (by decide : 0<2) big
  have ybig : 1≤Y := Nat.one_le_pow _ 2 (by decide)
  have ybound := Nat.mul_le_mul_right Y (show 2251799813685247≤B by omega)
  have low : (B+1)*(2251799813685247*Y)≤(B+1)*(2251799813685248*C) := by
    nlinarith only [eq,ybound]
  have high : (B+1)*C≤(B+1)*Y := by nlinarith only [eq,ybig]
  exact ⟨Nat.le_of_mul_le_mul_left low (by positivity),Nat.le_of_mul_le_mul_left high (by positivity)⟩

def scale (v : ℕ) := if v=1 then 2 else if v=2 then 8 else if v=3 then 16 else 64

private theorem bands {d t v C : ℕ} {A : ℚ}
    (l : 1048575*2^d≤1048576*C) (u : 1048576*C≤1048577*2^d)
    (h : 1≤v ∧ v≤4) (lo : 1≤A) (hi : A≤2) (eq : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (3:ℚ)^v*262144≤262145*(scale v:ℚ)*A ∧ 262144*(scale v:ℚ)*A≤(3:ℚ)^v*262145 := by
  have low : (1048575:ℚ)*2^d≤1048576*(C:ℚ) := by exact_mod_cast l
  have high : (1048576:ℚ)*C≤1048577*2^d := by exact_mod_cast u
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have k := narrow_charge (L:=3*262144/(262145*2)) (U:=3*262145/(262144*2)) 0 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=9*262144/(262145*8)) (U:=9*262145/(262144*8)) 2 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=27*262144/(262145*16)) (U:=27*262145/(262144*16)) 3 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=81*262144/(262145*64)) (U:=81*262145/(262144*64)) 5 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]

private theorem context {Q V : Finset ℕ} {a D : ℕ} {base : Bool}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (part : Part Q (2^a+1) D V) (small : charge V≤4)
    (big : base=true → ∃r∈V,1048576≤r ∧ 3∣r+1)
    (lim : (3:ℚ)^(charge V)*262144≤262145*(scale (charge V):ℚ)*abundance V ∧
      262144*(scale (charge V):ℚ)*abundance V≤(3:ℚ)^(charge V)*262145) :
    Ctx V ⟨charge V,scale (charge V),base⟩ := by
  classical
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩) K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  have nz : (∏p∈V,(p+1))≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have score : (∏p∈V,(p+1)).factorization 3=charge V :=
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  have same : weight V = abundance V := by
    apply prod_congr rfl
    intro p hp
    have pos : (p:ℚ) ≠ 0 := by exact_mod_cast (qp p (part.sub hp)).1.ne_zero
    field_simp
  refine ⟨fun p h => ⟨(qp p (part.sub h)).1,(qp p (part.sub h)).2.1⟩,?_,?_,?_,?_,?_,big,?_,?_⟩
  · intro q pr n2 n3 p hp dv
    have hq := child q pr n2 (off n3) p (part.sub hp) dv
    exact (part.edge q hq p (part.sub hp) dv).mpr hp
  · intro q pr n2 n3 p hp r hr
    exact unique q pr n2 (off n3) p (part.sub hp) r (part.sub hr)
  · intro q pr n2 n3 p hp
    exact square q pr n2 (off n3) p (part.sub hp)
  · intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp bad
    omega
  · change ¬3^6 ∣ 3^(5-charge V)*(∏p∈V,(p+1))
    intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by positivity) nz)).mp bad
    rw [Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,score,
      Nat.Prime.factorization_pow Nat.prime_three,Finsupp.single_eq_same] at v
    omega
  · simpa only [same] using lim.1
  · simpa only [same] using lim.2

def RejectPair := ∀ T U : Finset ℕ, ∀ v w : ℕ, 1≤v → 1≤w → v+w=5 → Disjoint T U →
    (∀p∈T∪U, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠23 ∧ p≠137 ∧ p≠547) →
    Ctx T ⟨v,scale v,true⟩ → Ctx U ⟨w,scale w,false⟩ → False

theorem large_impossible (reject : RejectPair) {a b u : ℕ} {Q : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a)
    (hu : 2≤u) (shape : a=b*u) (ou : Odd u) (blocked : ¬(b+1).Prime) : False := by
  classical
  have dvd : (2^b+1 : ℕ)∣2^(b*u)+1 := by
    simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨C,hC⟩ := dvd
  have factor : C*(2^b+1)=2^(b*u)+1 := by rw [hC,Nat.mul_comm]
  have cs : C∣2^a+1 := by rw [shape,hC]; exact dvd_mul_left _ _
  have source := EvenLayer.even_binary_mod ea
  have c3 : ¬3∣C := fun h => (show ¬3∣2^a+1 by omega) (h.trans cs)
  obtain ⟨U,sub,roots,edge,_,parent,payer⟩ :=
    EvenLayer.charged_or_mersenne qp E cs c3 eb (by omega) hu factor
  have part : EvenLayer.Part Q (2^a+1) C U := ⟨sub,roots,edge,parent⟩

  rcases payer with ufund | mersenne
  case inr => exact blocked (Nat.prime_of_pow_sub_one_prime (by omega) (qp _ (sub mersenne)).1).2
  obtain ⟨T,t,uni,dis,z,zt,large,zpay⟩ := base_for_quotient qp E eb big hd shape factor part
  have total := ExponentFiveStrip.valuation_sum ea (fun p h => ⟨(qp p h).1,(qp p h).2.2⟩) E
  have sum : charge T+charge U=5 := by
    change (∑p∈T,(p+1).factorization 3)+(∑p∈U,(p+1).factorization 3)=5
    rw [←sum_union dis,uni]
    exact total
  have up {V : Finset ℕ} {p : ℕ} (hp : p∈V) (dv : 3∣p+1) : 1≤charge V := by
    have payment : 1≤(p+1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dv
    exact payment.trans (single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun q _ => Nat.zero_le _) hp)
  have posT := up zt zpay
  have posU : 1≤charge U := by obtain ⟨p,h,d⟩ := ufund; exact up h d
  have global := abundance_le (fun p hp => (qp p hp).1) E
  have bounded {V : Finset ℕ} (s : V⊆Q) : 1≤abundance V ∧ abundance V≤2 := by
    let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
    have one {p : ℕ} (hp : p∈Q) : 1≤f p := by
      have pos : 0<(p:ℚ) := by exact_mod_cast (qp p hp).1.pos
      dsimp [f]; exact (le_div_iff₀ pos).mpr (by linarith)
    refine ⟨?_,?_⟩
    · have emp := prod_le_prod_of_subset_of_one_le (f:=f) (empty_subset V)
        (fun p hp => False.elim (notMem_empty p hp)) (fun p hp _ => one (s hp))
      simpa [f] using emp
    · exact (prod_le_prod_of_subset_of_one_le (f:=f) s
        (fun p hp => zero_le_one.trans (one (s hp))) (fun p hp _ => one hp)).trans global
  have ratio : (2^b+1)*C=2^a+1 := by rw [mul_comm,factor,←shape]
  have bd : 2^b+1∣2^a+1 := Dvd.intro _ ratio
  have cd : C∣2^a+1 := Dvd.intro_left _ ratio
  have ma := even_binary_mod ea
  have no3 : ¬3∣2^a+1 := by omega
  obtain ⟨mT,balT⟩ := part_value qp E bd (fun d => no3 (d.trans bd)) t
  obtain ⟨mU,balU⟩ := part_value qp E cd (fun d => no3 (d.trans cd)) part
  change abundance T*((2^b+1:ℕ):ℚ)=(3:ℚ)^(charge T)*2^mT at balT
  change abundance U*(C:ℚ)=(3:ℚ)^(charge U)*2^mU at balU

  obtain ⟨d,dl,dh⟩ := narrow_binary_scale (C:=2^b+1) big (Or.inl rfl)
  have limT := bands dl dh ⟨posT,by omega⟩ (bounded t.sub).1 (bounded t.sub).2 balT
  obtain ⟨dl',dh'⟩ := near_geometric_scale big hu factor
  have dlU : 1048575*2^(b*(u-1))≤1048576*C := by omega
  have dhU : 1048576*C≤1048577*2^(b*(u-1)) := by omega
  have limU := bands dlU dhU ⟨posU,by omega⟩ (bounded part.sub).1 (bounded part.sub).2 balU
  apply reject T U _ _ posT posU sum dis
  · rw [uni]
    intro p hp
    exact ⟨(qp p hp).1,(qp p hp).2.1,(qp p hp).2.2,fun e => ban.1 (e ▸ hp),
      fun e => ban.2.1 (e ▸ hp),fun e => ban.2.2 (e ▸ hp)⟩
  · exact context qp E t (by omega) (fun _ => ⟨z,zt,large,zpay⟩) limT
  · exact context qp E part (by omega) (by simp) limU

end SevenBridge

/-! Assemble the six arithmetic certificates and recover the exact exponent bound. -/
namespace SevenAssembly
open SevenForest SevenBridge Finset

def Leaf (v s : ℕ) (b : Bool) (Y : List ℕ) :=
  ∀ {P : Finset ℕ}, Ctx P ⟨v,s,b⟩ → St P [] Y 5 → False

private theorem initial {V : Finset ℕ} {Y : List ℕ}
    (ordinary : ∀p∈V, p.Prime ∧ p≠2 ∧ p≠3)
    (ban : ∀ y∈Y,y∉V) : St V [] Y 5 := by
  refine ⟨by simp,by simp,ban,?_⟩
  intro p hp lt
  obtain ⟨pr,n2,n3⟩ := ordinary p hp
  have hl := pr.two_le
  have eq : p=4 := by omega
  subst p
  exact False.elim ((by decide : ¬ Nat.Prime 4) pr)

theorem combine
    (c1 : Leaf 1 2 true [3,23,137,547])
    (c2 : Leaf 2 8 true [3,23,137,547])
    (c3 : Leaf 2 8 false [3,23,137,547])
    (c4 : Leaf 4 64 true [3,23,137,547,5,7])
    (c5 : Leaf 1 2 false [3,23,137,547,5])
    (c6 : Leaf 1 2 false [3,23,137,547,7]) : RejectPair := by
  intro T U v w posT posU total dis qp base quot
  have start {V : Finset ℕ} (sub : V⊆T∪U) {extra : List ℕ} (out : ∀p∈extra,p∉V) :
      St V [] ([3,23,137,547]++extra) 5 := by
    apply initial
    · intro p hp
      have q := qp p (sub hp)
      exact ⟨q.1,q.2.1,q.2.2.1⟩
    · intro p hp h
      have q := qp p (sub h)
      rcases List.mem_append.mp hp with hp|hp
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with e|e|e|e
        exact q.2.2.1 e
        exact q.2.2.2.1 e
        exact q.2.2.2.2.1 e
        exact q.2.2.2.2.2 e
      · exact out p hp h
  have t := start (V:=T) subset_union_left (extra:=[]) (by simp)
  have u := start (V:=U) subset_union_right (extra:=[]) (by simp)
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact c1 base t
  · exact c2 base t
  · have e : w=2 := by omega
    subst w
    exact c3 quot u
  · have e : w=1 := by omega
    subst w
    by_cases five : 5∈T
    · exact c5 quot (start subset_union_right (extra:=[5]) (by simpa using disjoint_left.mp dis five))
    by_cases seven : 7∈T
    · exact c6 quot (start subset_union_right (extra:=[7]) (by simpa using disjoint_left.mp dis seven))
    exact c4 base (start subset_union_left (extra:=[5,7]) (by simp [five,seven]))

private theorem level (reject : RejectPair) {b a : ℕ} {Q : Finset ℕ} (big : 51≤b)
    (evenB : Even b) (baseDiv : 1048576∣b) (blocked : ¬(b+1).Prime)
    (ordinary : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (balance : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (residue : a%(2*b)=b) : a≤b := by
  let j := a/(2*b)
  let u := 2*j+1
  have modrep := Nat.mod_add_div a (2*b)
  rw [residue] at modrep
  have form : a=b*u := calc
    a = b+(2*b)*j := modrep.symm
    _ = b*u := by dsimp [u]; ring
  have du : b∣a := ⟨u,form⟩
  have evenA : Even a := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp evenB).trans du)
  by_contra! large
  have hu : 2≤u := by
    by_contra! low
    have h := Nat.mul_le_mul_left b (by omega : u≤1)
    rw [mul_one,←form] at h
    omega
  exact large_impossible reject ordinary ban balance evenA evenB big (baseDiv.trans du) hu form ⟨j,rfl⟩ blocked

end SevenAssembly

/-! Integer certificates for the six single-component exclusions. -/
namespace SevenLeaves
open SevenForest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion1 {P : Finset ℕ} (C : Ctx P ⟨1,2,true⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion2 {P : Finset ℕ} (C : Ctx P ⟨2,8,true⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion3 {P : Finset ℕ} (C : Ctx P ⟨2,8,false⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion4 {P : Finset ℕ} (C : Ctx P ⟨4,64,true⟩) (h : St P [] [3,23,137,547,5,7] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion5 {P : Finset ℕ} (C : Ctx P ⟨1,2,false⟩) (h : St P [] [3,23,137,547,5] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion6 {P : Finset ℕ} (C : Ctx P ⟨1,2,false⟩) (h : St P [] [3,23,137,547,7] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h
end SevenLeaves

/- Uniform corollary of the checked level-24 proof for the same residual prime constraints. -/
namespace SevenLevels
open SevenBridge SevenAssembly SevenLeaves
theorem exact_at_composite_plus_one {a b : ℕ} {Q : Finset ℕ}
    (big : 51≤b) (eb : Even b) (bd : 1048576∣b) (blocked : ¬(b+1).Prime)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (res : a%(2*b)=b) : a=b := by
  have reject := combine (@exclusion1) (@exclusion2) (@exclusion3) (@exclusion4) (@exclusion5) (@exclusion6)
  let j := a/(2*b)
  let u := 2*j+1
  have h := Nat.mod_add_div a (2*b)
  rw [res] at h
  have form : a=b*u := calc
    a = b+(2*b)*j := h.symm
    _ = b*u := by dsimp [u]; ring
  have du : b∣a := ⟨u,form⟩
  have ea := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eb).trans du)
  by_cases one : u=1
  · simpa [one] using form
  have pos : 2≤u := by dsimp [u] at one ⊢; omega
  exact False.elim (large_impossible reject qp ban E ea eb big (bd.trans du) pos form ⟨j,rfl⟩ blocked)

theorem odd_factor_levels {a t d k : ℕ} {Q : Finset ℕ} (ht : 20≤t)
    (hd : 1≤d) (hk : 3≤k) (odd : Odd k) (shape : t=d*k)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (res : a%(2*2^t)=2^t) : a=2^t := by
  have dv : (2^d+1:ℕ)∣2^t+1 := by
    rw [shape,pow_mul]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 odd
  have dt : d<t := by rw [shape]; nlinarith
  have le : (2:ℕ)^20≤2^t := Nat.pow_le_pow_right (by decide) ht
  have factor_large : 1 < (2:ℕ)^d+1 := by
    have h : 0 < (2:ℕ)^d := by positivity
    omega
  have blocked := Nat.not_prime_of_dvd_of_lt dv factor_large
    (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1<2) dt) 1)
  apply exact_at_composite_plus_one (b:=2^t) (by omega) ?_ ?_ blocked qp ban E res
  · exact even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  · exact (pow_dvd_pow (2:ℕ) ht)
end SevenLevels

/- The level family under the original unitary-perfect-number assumptions. -/
namespace SevenFamily
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem level_family {n t d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (ht : 20≤t) (hd : 1≤d) (hk : 3≤k) (odd : Odd k) (shape : t=d*k)
    (hlevel : padicValNat 2 n % (2*2^t)=2^t) : padicValNat 2 n=2^t := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E hlevel ⊢
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  exact SevenLevels.odd_factor_levels ht hd hk odd shape ordinary
    ⟨out _ (by decide),out _ (by decide),out _ (by decide)⟩ balance hlevel

theorem high_case {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (ht : 33≤t) (ou : Odd u) (large : 1<u) (form : padicValNat 2 n=2^t*u) :
    (2^t+1 : ℕ).Prime := by
  classical
  by_contra blocked
  obtain ⟨j,hj⟩ := ou
  have hlevel : padicValNat 2 n % (2*2^t)=2^t := by
    rw [form,hj,show (2:ℕ)^t*(2*j+1)=2^t+(2*2^t)*j by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have p : 0<(2:ℕ)^t := by positivity
                               omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E hlevel form
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  have ltA := SevenLevels.exact_at_composite_plus_one (a:=a) (b:=2^t) (by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20≤t)
    omega) (even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t))))
    (pow_dvd_pow (2:ℕ) (show 20≤t by omega)) blocked ordinary
    ⟨out _ (by decide),out _ (by decide),out _ (by decide)⟩ balance hlevel
  have eq : (2:ℕ)^t*u=2^t*1 := by rw [←form,ltA,mul_one]
  exact (Nat.ne_of_gt large) (Nat.eq_of_mul_eq_mul_left (by positivity) eq)

end SevenFamily

/- A successor gap for the exceptional Mersenne leaf in a zero-charge component. -/
namespace SevenGap

theorem near_mersenne {p r : ℕ} (pbig : 11<p) (p3 : p%3=1) (p11 : p%11=6)
    (pr : r.Prime) (oddp : Odd p) (oddr : Odd r) (div : p∣r+1) (free : ¬3∣r+1) :
    8*p≤r+1 := by
  obtain ⟨k,hk⟩ := div
  have even : 2∣p*k := by rw [←hk]; obtain ⟨v,hv⟩ := oddr; omega
  have ek : 2∣k := (Nat.prime_two.dvd_mul.mp even).resolve_left (by obtain ⟨i,hi⟩:=oddp; omega)
  by_contra! small
  have bound : k<8 := by
    by_contra! h
    have le := Nat.mul_le_mul_left p h
    rw [←hk,mul_comm p 8] at le
    omega
  have cases : k=0 ∨ k=2 ∨ k=4 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · omega
  · have d : 11∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp d
    omega
  · have d : 3∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  · exact free (by omega)

theorem moduli {t : ℕ} (ht : 4≤t) (four : 4∣t) :
    let p := 2^(2^t+1)-1
    p%3=1 ∧ p%11=6 := by
  obtain ⟨k,hk⟩:=four
  have kpos : 0<k := by omega
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
  have step (i : ℕ) : (2:ℕ)^(4*(i+1))%10=6 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 4*(i+1+1)=4*(i+1)+4 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have b10 : (2:ℕ)^t%10=6 := by simpa [hk,hj,Nat.succ_eq_add_one] using step j
  have b2 : Even ((2:ℕ)^t) := even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  have z11 : (2:ℕ)^(2^t+1)%11=7 := by
    have h := Nat.mod_add_div ((2:ℕ)^t) 10
    rw [b10] at h
    conv_lhs => rw [show 2^t+1=7+10*(2^t/10) by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 1024]
    norm_num
  have z3 : (2:ℕ)^(2^t+1)%3=2 := by
    obtain ⟨k,h⟩:=b2
    conv_lhs => rw [show (2:ℕ)^t+1=1+2*k by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 4]
    norm_num
  dsimp
  have hp : 0<(2:ℕ)^(2^t+1) := by positivity
  omega

theorem numerical_gap (x : ℚ) (hx : 64≤x) (u : ℕ) (hu : 2≤u) :
    (8*x/(8*x-5))*(8*x/(8*x-2))*(32*x/(32*x-3)) <
      (1+1/x)/(1+1/x^u) := by
  have xp : 0<x := by linarith
  have positiveU : 0<1+1/x^u := by positivity
  have pu := pow_le_pow_right₀ (a:=x) (by linarith : 1≤x) hu
  have inv := one_div_le_one_div_of_le (by positivity : 0<x^2) pu
  have cmp : (1+1/x)/(1+1/x^2) ≤ (1+1/x)/(1+1/x^u) :=
    div_le_div_of_nonneg_left (by positivity) positiveU (by linarith)
  apply lt_of_lt_of_le _ cmp
  have a : 0<8*x-5 := by linarith
  have b : 0<8*x-2 := by linarith
  have c : 0<32*x-3 := by linarith
  rw [div_mul_div_comm,div_mul_div_comm]
  have ratio : (1+1/x)/(1+1/x^2) = (x*x+x)/(x*x+1) := by field_simp
  rw [ratio, div_lt_div_iff₀ (mul_pos (mul_pos a b) c) (by positivity)]
  obtain ⟨z,hz,hpos⟩ := le_iff_exists_nonneg_add.mp hx
  subst x
  nlinarith only [hz, sq_nonneg z, pow_nonneg hz 3, pow_nonneg hz 4]
end SevenGap

/- Remainder bound from the proof in PR 45124. -/

namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀ p∈Q,3∣p+1 → p∈K)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

end E5RemainderLeaves

/- The zero-charge geometric component cannot occur at a binary level divisible by four. -/
namespace SevenZero
open Finset E5RemainderLeaves

private theorem cap_one {p : ℕ} (h : 2≤p) : (1:ℚ)≤cap p := by
  have h' : (2:ℚ)≤p := by exact_mod_cast h
  unfold cap
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem cap_mono {p q : ℕ} (h : 2≤p) (le : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  have c : (p:ℚ)≤q := by exact_mod_cast le
  unfold cap
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxHeartbeats 2000000 in
theorem zero_forest {b u : ℕ} {V : Finset ℕ} (big : 51≤b) (eb : Even b) (hu : 2≤u)
    (ordinary : ∀p∈V,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈V,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈V)
    (unique : ∀q∈V,∀p∈V,∀r∈V,q∣p+1 → q∣r+1 → p=r)
    (free : ∀p∈V,¬3∣p+1)
    (mark : 2^(b+1)-1∈V)
    (moduli : (2^(b+1)-1)%3=1 ∧ (2^(b+1)-1)%11=6)
    (val : abundance V=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) : False := by
  classical
  let p := 2^(b+1)-1
  let s := 2^(b+3)-1
  let B := (2:ℚ)^b
  have Bn : 64≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤b by omega)
  have bigB : 64≤B := by dsimp [B]; exact_mod_cast Bn
  have peq : p+1=2*2^b := by dsimp [p]; rw [pow_succ]; omega
  have seq : s+1=8*2^b := by dsimp [s]; rw [pow_add]; norm_num; omega
  have pp : p∈V := mark
  have pgt : 11<p := by omega
  have cp : (p:ℚ)+1=2*B := by dsimp only [B]; exact_mod_cast peq
  have cs : (s:ℚ)+1=8*B := by dsimp only [B]; exact_mod_cast seq
  have vsmall : abundance V<1+1/B := by
    rw [val]
    apply div_lt_self (by positivity)
    have h : 0<(1:ℚ)/((2:ℚ)^b)^u := by positivity
    linarith
  have gtB (q : ℕ) (hq : q∈V) : 2^b<q := by
    have sub : ({q}:Finset ℕ)⊆V := singleton_subset_iff.mpr hq
    let f (i : ℕ) : ℚ := ((i:ℚ)+1)/i
    have one (i : ℕ) (hi : i∈V) : 1≤f i := by
      have h : (0:ℚ) < (i:ℚ) := by exact_mod_cast (ordinary i hi).1.pos
      exact (one_le_div h).mpr (by linarith)
    have h := prod_le_prod_of_subset_of_one_le (f:=f) sub (fun i hi => zero_le_one.trans (one i (sub hi))) (fun i hi _ => one i hi)
    rw [prod_singleton] at h
    have pos : 0<(q:ℚ) := by exact_mod_cast (ordinary q hq).1.pos
    change ((q:ℚ)+1)/q≤abundance V at h
    rw [add_div,div_self pos.ne'] at h
    by_contra! small
    have lo : (q:ℚ)≤B := by dsimp only [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le pos lo
    linarith
  obtain ⟨H,M,hH,hM,edges,leaves,one,_,upper⟩ := remainder_bound (K:={p})
    (singleton_subset_iff.mpr pp) ordinary (fun q h d => (free q h d).elim) closed unique
  have hpR (r : ℕ) (hr : r∈H) : r∈V := (mem_sdiff.mp (hH hr)).1
  have edge (r : ℕ) (hr : r∈H) : p∣r+1 := by
    obtain ⟨q,hq,d⟩ := (edges r hr).1
    rwa [mem_singleton.mp hq] at d
  have limH : (∏r∈H,cap r) ≤ cap (8*p-1) := by
    rcases H.eq_empty_or_nonempty with emp|⟨r,hr⟩
    · simpa [emp] using cap_one (p:=8*p-1) (by omega)
    · have eq : H={r} := by
        ext x
        exact ⟨fun hx => mem_singleton.mpr (one x hx r hr p (mem_singleton_self _) (edge x hx) (edge r hr)),fun hx => (mem_singleton.mp hx) ▸ hr⟩
      rw [eq,prod_singleton]
      have gap := SevenGap.near_mersenne pgt moduli.1 moduli.2 (ordinary r (hpR r hr)).1
        ((ordinary p pp).1.odd_of_ne_two (ordinary p pp).2.1)
        ((ordinary r (hpR r hr)).1.odd_of_ne_two (ordinary r (hpR r hr)).2.1) (edge r hr) (free r (hpR r hr))
      exact cap_mono (by omega) (by omega)
  have mV (q : ℕ) (hq : q∈M) : q∈V := (mem_sdiff.mp (hM hq)).1
  have tail := ForestMersenneTail.leaf_bound (b:=b+3) (by obtain ⟨w,hw⟩:=eb; exact ⟨w+1,by omega⟩)
    (by omega) (M.erase s) (fun q hq => by
      obtain ⟨qs,qm⟩:=mem_erase.mp hq
      have qp := (ordinary q (mV q qm)).1
      obtain ⟨e,he⟩:=leaves q qm
      refine ⟨qp,?_,e,he⟩
      have gt := gtB q (mV q qm)
      have egt : b<e := by
        by_contra! le
        have h:=Nat.pow_le_pow_right (by decide : 0<2) le
        omega
      have pe : (2^e-1:ℕ).Prime := by rwa [←he,Nat.add_sub_cancel] 
      have oe := (Nat.prime_of_pow_sub_one_prime (by omega) pe).2.odd_of_ne_two (by omega)
      have ne : q≠p := by
        intro eq
        exact (mem_sdiff.mp (hM qm)).2 (mem_singleton.mpr eq)
      have n1 : e≠b+1 := by intro eq; rw [eq,pow_succ] at he; omega
      have n3 : e≠b+3 := by intro eq; rw [eq,pow_add] at he; norm_num at he; omega
      have he4 : b+4≤e := by obtain ⟨w,hw⟩:=eb; obtain ⟨v,hv⟩:=oe; omega
      have h:=Nat.pow_le_pow_right (by decide : 0<2) he4
      rw [show b+4=(b+3)+1 by omega,pow_succ] at h
      have pos : 1<(2:ℕ)^(b+3) := one_lt_pow₀ (by decide) (by omega)
      omega)
  change (∏q∈M.erase s,cap q)≤_ at tail
  have stail : (∏q∈M.erase s,cap q)≤32*B/(32*B-3) := by
    convert tail using 1 <;> dsimp [B] <;> rw [pow_add] <;> ring_nf
  have capS := cap_one (p:=s) (by omega)
  have nonneg : ∀q∈M, 0≤cap q := fun q h => zero_le_one.trans (cap_one (ordinary q (mV q h)).1.two_le)
  have ms : (∏q∈M,cap q)≤cap s*(32*B/(32*B-3)) := by
    by_cases hs : s∈M
    · rw [←mul_prod_erase M cap hs]
      exact mul_le_mul_of_nonneg_left stail (by linarith)
    · rw [erase_eq_of_notMem hs] at stail
      exact (le_mul_of_one_le_left (prod_nonneg nonneg) capS).trans (mul_le_mul_of_nonneg_left stail (by linarith))
  have posH := cap_one (p:=8*p-1) (by omega)
  have factors := mul_le_mul limH ms (prod_nonneg nonneg) (zero_le_one.trans posH)
  have cp8 : ((8*p-1:ℕ):ℚ)=8*(p:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have scalar : abundance {p} * (cap (8*p-1)*(cap s*(32*B/(32*B-3)))) =
      (8*B/(8*B-5))*(8*B/(8*B-2))*(32*B/(32*B-3)) := by
    simp only [abundance,prod_singleton,cap,cp8]
    rw [show (p:ℚ)=2*B-1 by linarith,show (s:ℚ)=8*B-1 by linarith]
    field_simp (disch := linarith) <;> ring
  have prt : 0≤abundance {p} := by simp [abundance]; positivity
  have top:=upper.trans (mul_le_mul_of_nonneg_left factors prt)
  rw [scalar,val] at top
  exact (not_lt_of_ge top) (SevenGap.numerical_gap B bigB u hu)
end SevenZero

namespace SevenHighBridge
open Finset EvenLayer E1052NoThree SevenForest SevenBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
private theorem narrow_binary_scale {b C : ℕ} (big : 51≤b)
    (shape : C=2^b+1 ∨ C=cubeFactor b) :
    ∃d : ℕ, 1048575*2^d≤1048576*C ∧ 1048576*C≤1048577*2^d := by
  have large : 1048576≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) (show 20≤b by omega)
  rcases shape with rfl | rfl
  · exact ⟨b,by omega,by omega⟩
  · refine ⟨2*b,?_⟩
    have deg : (2:ℕ)^(2*b)=(2^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
    have val : cubeFactor b+2^b=(2^b)^2+1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^b≠0 by positivity)
      unfold cubeFactor
      rw [hk]
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
      ring
    have bound : 1048576*(2:ℕ)^b≤(2^b)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ large
    rw [deg]
    constructor <;> omega

private theorem narrow_charge {C d t : ℕ} {A m L U : ℚ} (j : ℕ)
    (low : (1048575:ℚ)*2^d≤1048576*(C:ℚ)) (high : (1048576:ℚ)*C≤1048577*2^d)
    (hA : 1≤A) (hA2 : A≤2) (value : A*(C:ℚ)=m*(2:ℚ)^t)
    (below : 1048576*m<1048575*(2:ℚ)^(j+2)) (above : 2097154*(2:ℚ)^j<1048576*m)
    (hL : 0≤L) (hU : 0≤U)
    (left : L*1048577*(2:ℚ)^(j+1)≤1048576*m)
    (right : 1048576*m≤U*1048575*(2:ℚ)^(j+1)) : L≤A ∧ A≤U := by
  have cp : (0:ℚ)≤C := by positivity
  have ep : (0:ℚ)<2^t := by positivity
  have dp : (0:ℚ)<2^d := by positivity
  have pos : (0:ℚ)<C := by linarith
  have atleast := le_mul_of_one_le_left cp hA
  have atmost := mul_le_mul_of_nonneg_right hA2 cp
  have lhs : ¬t+(j+2)≤d := by
    intro h
    have deg : (2:ℚ)^(t+(j+2))≤2^d := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right below ep
    nlinarith only [atleast,value,low,deg,vv]
  have rhs : ¬d≤t+j := by
    intro h
    have deg : (2:ℚ)^d≤2^(t+j) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right above ep
    nlinarith only [atmost,value,high,deg,vv]
  have he : d=t+(j+1) := by omega
  rw [he,pow_add] at low high
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left high hL
    have h2 := mul_le_mul_of_nonneg_right left ep.le
    nlinarith only [h1,h2,value]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left low hU
    have h2 := mul_le_mul_of_nonneg_right right ep.le
    nlinarith only [h1,h2,value]
private theorem near_geometric_scale {b u C : ℕ} (big : 51≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) :
    2251799813685247*2^(b*(u-1))≤2251799813685248*C ∧ C≤2^(b*(u-1)) := by
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^(b*(u-1))
  have split : b*u=b+b*(u-1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [ht,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have eq : C*(B+1)=B*Y+1 := by simpa only [split,pow_add,B,Y] using shape
  have bbig : 2251799813685248≤B := Nat.pow_le_pow_right (by decide : 0<2) big
  have ybig : 1≤Y := Nat.one_le_pow _ 2 (by decide)
  have ybound := Nat.mul_le_mul_right Y (show 2251799813685247≤B by omega)
  have low : (B+1)*(2251799813685247*Y)≤(B+1)*(2251799813685248*C) := by
    nlinarith only [eq,ybound]
  have high : (B+1)*C≤(B+1)*Y := by nlinarith only [eq,ybig]
  exact ⟨Nat.le_of_mul_le_mul_left low (by positivity),Nat.le_of_mul_le_mul_left high (by positivity)⟩


private theorem bands {d t v C : ℕ} {A : ℚ}
    (l : 1048575*2^d≤1048576*C) (u : 1048576*C≤1048577*2^d)
    (h : 1≤v ∧ v≤4) (lo : 1≤A) (hi : A≤2) (eq : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (3:ℚ)^v*262144≤262145*(scale v:ℚ)*A ∧ 262144*(scale v:ℚ)*A≤(3:ℚ)^v*262145 := by
  have low : (1048575:ℚ)*2^d≤1048576*(C:ℚ) := by exact_mod_cast l
  have high : (1048576:ℚ)*C≤1048577*2^d := by exact_mod_cast u
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have k := narrow_charge (L:=3*262144/(262145*2)) (U:=3*262145/(262144*2)) 0 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=9*262144/(262145*8)) (U:=9*262145/(262144*8)) 2 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=27*262144/(262145*16)) (U:=27*262145/(262144*16)) 3 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=81*262144/(262145*64)) (U:=81*262145/(262144*64)) 5 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]

private theorem context {Q V : Finset ℕ} {a D : ℕ} {base : Bool}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (part : Part Q (2^a+1) D V) (small : charge V≤4)
    (big : base=true → ∃r∈V,1048576≤r ∧ 3∣r+1)
    (lim : (3:ℚ)^(charge V)*262144≤262145*(scale (charge V):ℚ)*abundance V ∧
      262144*(scale (charge V):ℚ)*abundance V≤(3:ℚ)^(charge V)*262145) :
    Ctx V ⟨charge V,scale (charge V),base⟩ := by
  classical
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩) K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  have nz : (∏p∈V,(p+1))≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have score : (∏p∈V,(p+1)).factorization 3=charge V :=
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  have same : weight V = abundance V := by
    apply prod_congr rfl
    intro p hp
    have pos : (p:ℚ) ≠ 0 := by exact_mod_cast (qp p (part.sub hp)).1.ne_zero
    field_simp
  refine ⟨fun p h => ⟨(qp p (part.sub h)).1,(qp p (part.sub h)).2.1⟩,?_,?_,?_,?_,?_,big,?_,?_⟩
  · intro q pr n2 n3 p hp dv
    have hq := child q pr n2 (off n3) p (part.sub hp) dv
    exact (part.edge q hq p (part.sub hp) dv).mpr hp
  · intro q pr n2 n3 p hp r hr
    exact unique q pr n2 (off n3) p (part.sub hp) r (part.sub hr)
  · intro q pr n2 n3 p hp
    exact square q pr n2 (off n3) p (part.sub hp)
  · intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp bad
    omega
  · change ¬3^6 ∣ 3^(5-charge V)*(∏p∈V,(p+1))
    intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by positivity) nz)).mp bad
    rw [Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,score,
      Nat.Prime.factorization_pow Nat.prime_three,Finsupp.single_eq_same] at v
    omega
  · simpa only [same] using lim.1
  · simpa only [same] using lim.2

theorem large_impossible (reject : RejectPair) {a b u : ℕ} {Q : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a)
    (hu : 2≤u) (shape : a=b*u) (ou : Odd u) (moduli : (2^(b+1)-1)%3=1 ∧ (2^(b+1)-1)%11=6) : False := by
  classical
  have dvd : (2^b+1 : ℕ)∣2^(b*u)+1 := by
    simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨C,hC⟩ := dvd
  have factor : C*(2^b+1)=2^(b*u)+1 := by rw [hC,Nat.mul_comm]
  have cs : C∣2^a+1 := by rw [shape,hC]; exact dvd_mul_left _ _
  have source := EvenLayer.even_binary_mod ea
  have c3 : ¬3∣C := fun h => (show ¬3∣2^a+1 by omega) (h.trans cs)
  obtain ⟨U,sub,roots,edges,close,unique,incoming,balance⟩ := EvenLayer.component qp E cs c3
  have part : EvenLayer.Part Q (2^a+1) C U := ⟨sub,roots,edges,incoming⟩
  by_cases ufund : ∃p∈U,3∣p+1
  case neg =>
    have free (p : ℕ) (hp : p∈U) : ¬3∣p+1 := fun dv => ufund ⟨p,hp,dv⟩
    obtain ⟨t,bal⟩ := balance free
    have cp := Nat.pos_of_dvd_of_pos cs (by positivity)
    have cr : (0:ℚ)<C := by exact_mod_cast cp
    have ratio := forest_ratio cp (fun p h => (qp p (sub h)).1) bal
    let f (p : ℕ) := ((p:ℚ)+1)/(p:ℚ)
    have ge (p : ℕ) (hp : p∈Q) : 1≤f p := by
      have pr : (0:ℚ)<p := by exact_mod_cast (qp p hp).1.pos
      dsimp [f]
      apply (le_div_iff₀ pr).mpr
      linarith
    have lt := Finset.prod_le_prod_of_subset_of_one_le (f:=f) sub
      (fun p hp => le_trans zero_le_one (ge p (sub hp))) (fun p hp _ => ge p hp)
    have hi : (2:ℚ)^t/C≤2 := by
      rw [←ratio]
      exact lt.trans (abundance_le (fun p h => (qp p h).1) E)
    have lo : (1:ℚ)≤2^t/C := by
      rw [←ratio]
      have fromEmpty := Finset.prod_le_prod_of_subset_of_one_le (f:=f) (Finset.empty_subset U)
        (fun p hp => False.elim (Finset.notMem_empty p hp))
        (fun p hp _ => ge p (sub hp))
      simpa [f] using fromEmpty
    have hi' : 2^t≤2*C := by exact_mod_cast (div_le_iff₀ cr).mp hi
    have lq := (le_div_iff₀ cr).mp lo
    rw [one_mul] at lq
    have lo' : C≤2^t := by exact_mod_cast lq
    have values := ratio.trans (dyadic_value (by omega) hu factor lo' hi')
    have mark : 2^(b+1)-1∈U := by
      refine ForestMersenneTail.forced_even_forest eb (by omega) hu U
        (fun p h => ⟨(qp p (sub h)).1,(qp p (sub h)).2.1⟩) ?_ unique ?_
      · intro p hp q pr n2 div
        exact close p hp q pr n2 (fun eq => free p hp (eq ▸ div)) div
      · rw [←values]
        apply Finset.prod_congr rfl
        intro p hp
        have pr : (p:ℚ)≠0 := by exact_mod_cast (qp p (sub hp)).1.ne_zero
        rw [add_div,div_self pr]
    exact SevenZero.zero_forest big eb hu (fun p h => qp p (sub h)) close unique free mark moduli values
  obtain ⟨T,t,uni,dis,z,zt,large,zpay⟩ := base_for_quotient qp E eb big hd shape factor part
  have total := ExponentFiveStrip.valuation_sum ea (fun p h => ⟨(qp p h).1,(qp p h).2.2⟩) E
  have sum : charge T+charge U=5 := by
    change (∑p∈T,(p+1).factorization 3)+(∑p∈U,(p+1).factorization 3)=5
    rw [←sum_union dis,uni]
    exact total
  have up {V : Finset ℕ} {p : ℕ} (hp : p∈V) (dv : 3∣p+1) : 1≤charge V := by
    have payment : 1≤(p+1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dv
    exact payment.trans (single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun q _ => Nat.zero_le _) hp)
  have posT := up zt zpay
  have posU : 1≤charge U := by obtain ⟨p,h,d⟩ := ufund; exact up h d
  have global := abundance_le (fun p hp => (qp p hp).1) E
  have bounded {V : Finset ℕ} (s : V⊆Q) : 1≤abundance V ∧ abundance V≤2 := by
    let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
    have one {p : ℕ} (hp : p∈Q) : 1≤f p := by
      have pos : 0<(p:ℚ) := by exact_mod_cast (qp p hp).1.pos
      dsimp [f]; exact (le_div_iff₀ pos).mpr (by linarith)
    refine ⟨?_,?_⟩
    · have emp := prod_le_prod_of_subset_of_one_le (f:=f) (empty_subset V)
        (fun p hp => False.elim (notMem_empty p hp)) (fun p hp _ => one (s hp))
      simpa [f] using emp
    · exact (prod_le_prod_of_subset_of_one_le (f:=f) s
        (fun p hp => zero_le_one.trans (one (s hp))) (fun p hp _ => one hp)).trans global
  have ratio : (2^b+1)*C=2^a+1 := by rw [mul_comm,factor,←shape]
  have bd : 2^b+1∣2^a+1 := Dvd.intro _ ratio
  have cd : C∣2^a+1 := Dvd.intro_left _ ratio
  have ma := even_binary_mod ea
  have no3 : ¬3∣2^a+1 := by omega
  obtain ⟨mT,balT⟩ := part_value qp E bd (fun d => no3 (d.trans bd)) t
  obtain ⟨mU,balU⟩ := part_value qp E cd (fun d => no3 (d.trans cd)) part
  change abundance T*((2^b+1:ℕ):ℚ)=(3:ℚ)^(charge T)*2^mT at balT
  change abundance U*(C:ℚ)=(3:ℚ)^(charge U)*2^mU at balU

  obtain ⟨d,dl,dh⟩ := narrow_binary_scale (C:=2^b+1) big (Or.inl rfl)
  have limT := bands dl dh ⟨posT,by omega⟩ (bounded t.sub).1 (bounded t.sub).2 balT
  obtain ⟨dl',dh'⟩ := near_geometric_scale big hu factor
  have dlU : 1048575*2^(b*(u-1))≤1048576*C := by omega
  have dhU : 1048576*C≤1048577*2^(b*(u-1)) := by omega
  have limU := bands dlU dhU ⟨posU,by omega⟩ (bounded part.sub).1 (bounded part.sub).2 balU
  apply reject T U _ _ posT posU sum dis
  · rw [uni]
    intro p hp
    exact ⟨(qp p hp).1,(qp p hp).2.1,(qp p hp).2.2,fun e => ban.1 (e ▸ hp),
      fun e => ban.2.1 (e ▸ hp),fun e => ban.2.2 (e ▸ hp)⟩
  · exact context qp E t (by omega) (fun _ => ⟨z,zt,large,zpay⟩) limT
  · exact context qp E part (by omega) (by simp) limU

end SevenHighBridge

/- For the seventh-power core the high binary exponent has no odd multiplier. -/
namespace SevenCapture
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
theorem pure {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (ht : 33≤t) (ou : Odd u) (form : padicValNat 2 n=2^t*u) : u=1 := by
  classical
  by_contra ne
  have large : 1<u := by obtain ⟨i,hi⟩:=ou; omega
  have prime := SevenFamily.high_case hn hS he ht ou large form
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : t≠0) prime
  have hk2 : 2≤k := by
    by_contra! small
    interval_cases k <;> simp_all
  have four : 4∣t := hk ▸ (pow_dvd_pow (2:ℕ) hk2)
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E form
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  have dv : 2^t∣a := ⟨u,form⟩
  have eb : Even ((2:ℕ)^t) := even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  have ea := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eb).trans dv)
  have bd : 1048576∣(2:ℕ)^t := pow_dvd_pow (2:ℕ) (show 20≤t by omega)
  have big : 51≤(2:ℕ)^t := le_trans (by decide : 51≤(2:ℕ)^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have reject := SevenAssembly.combine (@SevenLeaves.exclusion1) (@SevenLeaves.exclusion2)
    (@SevenLeaves.exclusion3) (@SevenLeaves.exclusion4) (@SevenLeaves.exclusion5) (@SevenLeaves.exclusion6)
  exact SevenHighBridge.large_impossible reject ordinary
    ⟨out _ (by decide),out _ (by decide),out _ (by decide)⟩ balance ea eb big (bd.trans dv)
    large form ou (SevenGap.moduli (by omega) four)

theorem high_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (div : 2^33∣padicValNat 2 n) (nz : padicValNat 2 n≠0) :
    ∃t : ℕ, 33≤t ∧ padicValNat 2 n=2^t := by
  obtain ⟨t,u,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have co : Nat.Coprime 2 u := Nat.coprime_two_left.mpr odd
  have dp := (co.pow_left 33).dvd_of_dvd_mul_right (form ▸ div : 2^33∣2^t*u)
  have ht : 33≤t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dp
  exact ⟨t,ht,by simpa [pure hn hS he ht odd form] using form⟩
end SevenCapture

theorem SevenOddCofactorBound_from_53959 : SevenPureReduction.H1 := fun _ _ _ hn hs he ht ou form => SevenCapture.pure hn hs he ht ou form
namespace OddIndexData

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

def spent (K : Finset ℕ) : ℕ := ∑ p ∈ K, (p+1).factorization 3

end OddIndexData

open scoped BigOperators

namespace OddIndexStructure

open OddIndexData (weight spent tops)
theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

end Graham

def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

end OddIndexStructure

open scoped BigOperators

namespace Odd23Bridge

open OddIndexData (weight spent tops)
open OddIndexStructure (target)
structure Core (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  window : (B:ℚ) * target s v < ((B:ℚ)+1) * weight X ∧ weight X < target s v

theorem Core.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Core s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t := by
  classical
  let n := r+1
  have hrx := (Finset.mem_sdiff.mp hr).1
  have hro := c.prime r hrx
  have hr2 : r ≠ 2 := by have := hro.2; omega
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hro.1.odd_of_ne_two hr2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase 3
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht3, hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2, hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX, hsq⟩ := c.closed r hrx t hpr ht2 ht3 hd
    have hh := OddIndexStructure.two_mul_le_succ hpr ht2 hro.1 hr2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX, hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK, fun u hu hdu =>
      (Finset.mem_sdiff.mp hr).2 ((c.unique t htX r hrx u (hK hu) hd hdu).symm ▸ hu)⟩, ?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2, pow_one])
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A, t^n.factorization t) = n at hself
  refine ⟨_, Nat.prime_two.factorization_pos_of_dvd hn h2d, U, fun t hm => (ht hm).1, ?_⟩
  by_cases h3A : 3 ∈ A
  · rw [← Finset.mul_prod_erase _ _ h3A] at hself
    change 2^n.factorization 2 * (3^n.factorization 3 * ∏ t ∈ U, t^n.factorization t) = n at hself
    simpa only [← mul_assoc, hprod] using hself.symm
  · have hu : U = A := Finset.erase_eq_of_notMem h3A
    have h30 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h3 =>
      h3A (Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩⟩))
    rw [← hu, hprod] at hself
    change n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ U, t
    rw [h30, pow_zero, mul_one]
    exact hself.symm

theorem extract {p s v B : ℕ} (hodd : Odd p) (hs : s ≤ p) (hB : B < 2^p) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-s)*3^v*(∏ r ∈ T, r)) : Core s v B T := by
  classical
  have hpow : 2^(p+1) = 2^(p-s) * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have E' : (2^p+1) * 2^(s+1) * ∏ r ∈ T, (r+1) = 2^(p+1) * 3^v * ∏ r ∈ T, r := by
    rw [hpow, mul_right_comm, E]; ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun r hr => ⟨(hT r hr).1, by have := (hT r hr).2; omega⟩) hK E'
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  obtain ⟨d, hsource, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := 2) hodd
  change 1+2^p = 3*d at hsource
  have hA0 : ∀ r ∈ T, r+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ r ∈ T, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have hA3 : (∏ r ∈ T, (r+1)).factorization 3 = spent T := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ r ∈ T, r).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q hq).1).mp hd
    have := (hT q hq).2
    omega
  have h3seed : 1 ≤ (2^p+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
      ⟨d, by rw [Nat.add_comm]; exact hsource⟩
  have hcount : (2^p+1).factorization 3 + spent T = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega
  have hEq : ((2:ℚ)^p+1) * ∏ r ∈ T, ((r:ℚ)+1) = 2^(p-s) * 3^v * ∏ r ∈ T, (r:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ r ∈ T, (r:ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast (hT r hr).1.pos)
  have hw : weight T * ∏ r ∈ T, (r:ℚ) = ∏ r ∈ T, ((r:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have : (r:ℚ) ≠ 0 := by exact_mod_cast (hT r hr).1.ne_zero
    field_simp
  have h2p : (2:ℚ)^p = 2^(p-s) * 2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have key : ((2:ℚ)^p+1) * weight T = target s v * 2^p := by
    apply mul_right_cancel₀ hDpos.ne'
    rw [mul_assoc, hw, hEq, target, h2p]
    field_simp
  have ht : 0 < target s v := by unfold target; positivity
  have hBp : (B:ℚ) < 2^p := by exact_mod_cast hB
  have h2pos : (0:ℚ) < 2^p := by positivity
  refine ⟨hT, fun r hr t ht ht2 ht3 hd => ⟨F1 t ht ht2 (hn3 ht3) r hr hd, F6 t ht ht2 (hn3 ht3) r hr⟩,
    fun t ht r hr u hu hd hd' => F3 t (hT t ht).1 (by have := (hT t ht).2; omega)
      (hn3 (by have := (hT t ht).2; omega)) r hr u hu hd hd',
    by omega, ?_, ?_⟩
  · have hpos : 0 < ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) := by
      have e : ((2:ℚ)^p+1) * (((B:ℚ)+1) * weight T - B * target s v) = target s v * (2^p - B) := by
        linear_combination ((B:ℚ)+1) * key
      rw [e]
      exact mul_pos ht (by linarith)
    have := pos_of_mul_pos_right hpos (by positivity)
    linarith
  · nlinarith

end Odd23Bridge

namespace TernaryCheck

def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

abbrev Cand := Nat × List Nat × Nat

def jump (D w : Nat) : Nat := w * 2 ^ Nat.log2 ((D + 1) / w)

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

abbrev State := Nat × Nat × List Nat × Nat × Nat

end TernaryCheck

namespace SharpCheck

open TernaryCheck (Cand update)
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

def scan (P L r : Nat) (keep : Nat → Bool) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

def pathMass (P L : Nat) (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

structure Cfg where
  s : Nat
  v : Nat
  bits : Nat

  P : Nat

  pm : Nat → Nat

  leaf : Nat → Nat → Nat

namespace Cfg
variable (C : Cfg)
def B : Nat := 2 ^ C.bits
def tnum : Nat := 3 ^ C.v
def tden : Nat := 2 ^ C.s

def lnum : Nat := 3 ^ C.v * 2 ^ C.bits
def lden : Nat := 2 ^ C.s * (2 ^ C.bits + 1)
end Cfg

def leafAt : List (Nat × Nat) → Nat → Nat → Nat
  | [], last, _ => last
  | (r, m) :: rest, last, n => cond (Nat.ble r n) (leafAt rest last n) m

def insFst : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insFst x ys)

def knapTable (w : Nat → Nat) (b : Nat) : List (Nat × Nat) → List Nat
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

def suffixTab (w : Nat → Nat) (b beyond : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], List.replicate (b+1) 0)
  | (r, j) :: rest =>
    match suffixTab w b beyond rest with
    | (es, t) =>
      let t' := (List.range (b+1)).map (fun i =>
        if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)
      ((r, beyond + t'.getD b 0) :: es, t')

def leafOf (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  let t := tabs.getD sp ([], 0)
  leafAt t.1 t.2 n

def forcesNext (C : Cfg) (num den t sp n : Nat) : Bool :=
  Nat.blt (2 * t) n && Nat.blt (C.leaf sp n) C.P &&
    Nat.blt (num * n * C.P * C.lden) (den * C.lnum * (n - 2 * t) * (C.P - C.leaf sp n))

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  cs.filterMap (fun c => cond (c.2.1.max? == some t) (some c.1) none)

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) : List Nat → Nat → Nat
  | [], best => best
  | r :: rs, best =>
    cond (Nat.ble r n) (bestAt P pm n rs best) <|
      cond (Nat.ble (cdiv (2 * P) (r + 1)) best) best (bestAt P pm n rs (max best (pm r)))

def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) : List (List Nat) → Nat
  | [] => 0
  | ps :: rest => bestAt P pm n ps (cdiv (2 * P) (PE + 2)) + attachSum P pm PE n rest

def massCut (C : Cfg) (num den m : Nat) : Bool :=
  Nat.blt m C.P && Nat.blt (num * C.P * C.lden) (den * C.lnum * (C.P - m))

def attachCut (C : Cfg) (num den sp : Nat) (pars : List (List Nat)) (PE n : Nat) : Bool :=
  massCut C num den (C.leaf sp n + attachSum C.P C.pm PE n pars)

def findEnd (C : Cfg) (num den t sp : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, E => cond (Nat.ble C.B E) none <|
      cond (forcesNext C num den t sp E) (some E) (findEnd C num den t sp k (2 * E))

def insCand : Cand → List Cand → List Cand
  | x, [] => [x]
  | x, y :: ys => cond (Nat.ble x.1 y.1) (x :: y :: ys) (y :: insCand x ys)

def sortCands (cs : List Cand) : List Cand := cs.foldr insCand []

def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  match c with
  | 0 => 0
  | c+1 => k (c+1)

def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) : List Cand → Nat → Nat
  | [], acc => acc
  | (p, g, e) :: rest, acc =>
    cond (Nat.blt E p || cut (p - 1)) acc <|
      bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun c => loop E cut rec num den sp tops rest (acc + c))

def body (C : Cfg) (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat)
    (tops : List Nat) (E : Nat) (cs : List Cand) : Nat :=
  loop E (fun n => attachCut C num den sp (tops.map (fun t => parentsOf t cs)) (Nat.min (C.B - 1) (8 * E)) n ||
      forcesNext C num den tops.length sp n) rec num den sp tops cs 1

abbrev Frontier := List TernaryCheck.State

end SharpCheck

namespace TernaryData

def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1 + 1/(p:ℚ))

end TernaryData

namespace TernaryCheck

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem powModAux_eq {b m : ℕ} : ∀ f e, e < f → powModAux f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [beq_false (by omega), cond_false, ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powMod_eq {b e m : ℕ} : powMod b e m = b ^ e % m :=
  powModAux_eq (e + 1) e (by omega)

theorem fermat_ok {b r : ℕ} (hb : b.Prime) (hr : r.Prime) : fermat b r = true := by
  unfold fermat
  by_cases h : r = b
  · subst h; simp
  · have hcop : Nat.Coprime b r := (Nat.coprime_primes hb hr).mpr (Ne.symm h)
    have hf := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hr] at hf
    unfold Nat.ModEq at hf
    rw [powMod_eq, hf, Nat.mod_eq_of_lt hr.one_lt]
    simp

theorem jump_spec (D w : ℕ) : ∃ a, jump D w = 2 ^ a * w ∧ (a = 0 ∨ 2 ^ a * w ≤ D + 1) := by
  refine ⟨Nat.log2 ((D + 1) / w), by rw [jump, mul_comm], ?_⟩
  by_cases h : (D + 1) / w = 0
  · left; rw [h]; rfl
  · right
    calc 2 ^ Nat.log2 ((D + 1) / w) * w ≤ (D + 1) / w * w :=
          Nat.mul_le_mul_right _ (Nat.log2_self_le h)
      _ ≤ D + 1 := Nat.div_mul_le_self _ _

end TernaryCheck

namespace TernarySound
open TernaryCheck TernaryData

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

end TernarySound

open scoped BigOperators

namespace TernarySupport

def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))

def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)

def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3

theorem two_mul_le_succ {t p : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : t ∣ p+1) : 2*t ≤ p+1 := by
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hp2).add_one)
  have hc : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

end TernarySupport

open scoped BigOperators

namespace TernaryStructure

open TernarySupport

section Graham

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti one_add_le_B)

abbrev IsLeaf (p : ℕ) : Prop :=
  2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ ({3} : Finset ℕ)

theorem leaf_form {p : ℕ} (hp : IsLeaf p) :
    p+1 = 2^(p+1).factorization 2 * 3^(p+1).factorization 3 := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = 3 ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact Finset.mem_singleton.mp (hp.2 d hd hd2 (hdc.trans (Dvd.intro_left _ he)))
  obtain ⟨n, hn⟩ : ∃ n, c = 3^n := ⟨_, hcq⟩
  have h3 : (p+1).factorization 3 = n := by
    rw [← he, hn, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  rw [h3, ← hn, he]

theorem fiber_double {p p' : ℕ} (hp : IsLeaf p) (hp' : IsLeaf p')
    (hv : (p+1).factorization 3 = (p'+1).factorization 3) (hlt : p < p') : 2*p+1 ≤ p' := by
  have e := leaf_form hp
  have e' := leaf_form hp'
  rw [hv] at e
  set Q := 3 ^ (p'+1).factorization 3
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos (by norm_num) _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

end Graham

end TernaryStructure

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

structure Support (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u

def odd3 (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun t => t ≠ 2 ∧ t ≠ 3)

theorem mem_odd3 {n t : ℕ} : t ∈ odd3 n ↔ t.Prime ∧ t ∣ n ∧ n ≠ 0 ∧ t ≠ 2 ∧ t ≠ 3 := by
  simp [odd3, Nat.mem_primeFactors, and_assoc]

def bigChild (p : ℕ) : ℕ := (odd3 (p+1)).sup id

theorem le_bigChild {p t : ℕ} (ht : t ∈ odd3 (p+1)) : t ≤ bigChild p :=
  Finset.le_sup (f := id) ht

theorem bigChild_mem {p : ℕ} (h : bigChild p ≠ 0) : bigChild p ∈ odd3 (p+1) := by
  have hne : (odd3 (p+1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (by simp [bigChild, he])
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [bigChild, he]
  exact ht

theorem odd3_eq_empty {p : ℕ} (h : bigChild p = 0) : odd3 (p+1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have h1 := le_bigChild ht
  have h2 := (mem_odd3.mp ht).1.two_le
  omega

theorem shift_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^n.factorization 2 * 3^n.factorization 3 * ∏ t ∈ odd3 n, t^n.factorization t := by
  classical
  have hself : (∏ t ∈ n.primeFactors, t^n.factorization t) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun t => t ≠ 2 ∧ t ≠ 3)] at hself
  have hsmall : (∏ t ∈ n.primeFactors.filter (fun t => ¬ (t ≠ 2 ∧ t ≠ 3)), t^n.factorization t) =
      ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t := by
    apply Finset.prod_subset
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro t ht hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hprime : t.Prime := by rcases ht with rfl | rfl <;> norm_num
      have hnd : ¬ t ∣ n := fun hd => hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn⟩, by omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  have hpair : ∏ t ∈ ({2, 3} : Finset ℕ), t^n.factorization t =
      2^n.factorization 2 * 3^n.factorization 3 := by
    rw [Finset.prod_pair (by decide)]
  rw [hsmall, hpair] at hself
  change (∏ t ∈ odd3 n, t^n.factorization t) * (2^n.factorization 2 * 3^n.factorization 3) = n
    at hself
  rw [mul_comm] at hself
  exact hself.symm

section Support

variable {X : Finset ℕ}

theorem shift_eq (c : Support X) {q : ℕ} (hq : q ∈ X) :
    q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  have h := shift_split (n := q+1) (by omega)
  have hprod : (∏ t ∈ odd3 (q+1), t^(q+1).factorization t) = ∏ t ∈ odd3 (q+1), t := by
    refine Finset.prod_congr rfl (fun t ht => ?_)
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hsq := (c.closed q hq t htp ht2 ht3 htd).2
    have hpos := htp.factorization_pos_of_dvd (by omega) htd
    have hlt : ¬ 2 ≤ (q+1).factorization t := fun h2 =>
      hsq (by simpa only [pow_two] using (htp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
    rw [show (q+1).factorization t = 1 by omega, pow_one]
  rw [hprod] at h
  exact h

theorem bigChild_closed (c : Support X) {q : ℕ} (hq : q ∈ X) (h : bigChild q ≠ 0) :
    bigChild q ∈ X ∧ 2 * bigChild q ≤ q+1 := by
  obtain ⟨hp, hd, -, h2, h3⟩ := mem_odd3.mp (bigChild_mem h)
  exact ⟨(c.closed q hq _ hp h2 h3 hd).1,
    two_mul_le_succ hp h2 (c.prime q hq).1 (by have := (c.prime q hq).2; omega) hd⟩

theorem bigChild_inj (c : Support X) {q q' : ℕ} (hq : q ∈ X) (hq' : q' ∈ X)
    (h0 : bigChild q ≠ 0) (he : bigChild q = bigChild q') : q = q' := by
  have hd := (mem_odd3.mp (bigChild_mem h0)).2.1
  have hd' : bigChild q ∣ q'+1 := by
    rw [he]; exact (mem_odd3.mp (bigChild_mem (he ▸ h0))).2.1
  exact c.unique _ (bigChild_closed c hq h0).1 q hq q' hq' hd hd'

theorem parent_shape (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    ∃ m : ℕ, y+1 = 2 * bigChild y * m ∧ (y+1).factorization 3 = m.factorization 3 ∧
      ∀ t ∈ odd3 m, t ∈ X ∧ t < bigChild y := by
  set r := bigChild y with hr
  obtain ⟨hrp, hrd, -, hr2, hr3⟩ := mem_odd3.mp (bigChild_mem h0)
  have hyo := c.prime y hy
  have h2 : 2 ∣ y+1 := even_iff_two_dvd.mp ((hyo.1.odd_of_ne_two (by omega)).add_one)
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hrd
  have hm0 : m ≠ 0 := by rintro rfl; omega
  refine ⟨m, hm, ?_, ?_⟩
  · rw [hm, Nat.factorization_mul (by positivity) hm0, Nat.factorization_mul (by norm_num) hrp.ne_zero,
      Nat.prime_two.factorization, hrp.factorization]
    simp [Ne.symm hr3]
  · intro t ht
    obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
    have hty : t ∣ y+1 := htd.trans ⟨2 * r, by rw [hm]; ring⟩
    have htX := c.closed y hy t htp ht2 ht3 hty
    have hle : t ≤ r := le_bigChild (mem_odd3.mpr ⟨htp, hty, by omega, ht2, ht3⟩)
    refine ⟨htX.1, lt_of_le_of_ne hle (fun htr => htX.2 ?_)⟩
    rw [htr] at htd ⊢
    obtain ⟨m', hm'⟩ := htd
    exact ⟨2 * m', by rw [hm, hm']; ring⟩

end Support

noncomputable def mass (X : Finset ℕ) (r : ℕ) : ℚ :=
  if h : ∃ y ∈ X, bigChild y = r ∧ r < y then
    (1 + r * mass X h.choose) / (r + 1)
  else 1 / (r + 1)
termination_by X.sup id + 1 - r
decreasing_by
  obtain ⟨hy, -, _hlt⟩ := h.choose_spec
  have := Finset.le_sup (f := id) hy
  simp only [id] at this
  omega

theorem mass_le_of_parents {X : Finset ℕ} {r : ℕ} {M : ℚ} (hM : 0 ≤ M)
    (h : ∀ y ∈ X, bigChild y = r → r < y → mass X y ≤ M) :
    mass X r ≤ (1 + r * M) / ((r:ℚ) + 1) := by
  rw [mass]
  split_ifs with hex
  · obtain ⟨hy, hb, hlt⟩ := hex.choose_spec
    gcongr
    exact h _ hy hb hlt
  · gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hM]

theorem mass_ge (X : Finset ℕ) (r : ℕ) : 1 / ((r:ℚ) + 1) ≤ mass X r := by
  induction r using mass.induct X with
  | case1 r h ih =>
    rw [mass, dif_pos h]
    have hm : 0 ≤ mass X h.choose := le_trans (by positivity) ih
    gcongr
    linarith [mul_nonneg (Nat.cast_nonneg r) hm]
  | case2 r h => rw [mass, dif_neg h]

section Support

variable {X : Finset ℕ}

theorem mass_le_two (c : Support X) (r : ℕ) (hr : 1 ≤ r) : mass X r ≤ 2 / ((r:ℚ) + 1) := by
  induction r using mass.induct X with
  | case1 r h ih =>
    obtain ⟨hy, hb, -⟩ := h.choose_spec
    have h0 : bigChild h.choose ≠ 0 := by omega
    have h2 := (bigChild_closed c hy h0).2
    rw [hb] at h2
    have ihy := ih (by omega)
    rw [mass, dif_pos h]
    have hy1 : (2:ℚ) * r ≤ (h.choose : ℚ) + 1 := by exact_mod_cast h2
    have hm : (r:ℚ) * mass X h.choose ≤ 1 := by
      calc (r:ℚ) * mass X h.choose ≤ r * (2 / ((h.choose : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left ihy (by positivity)
        _ = 2 * r / ((h.choose : ℚ) + 1) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hy1
    gcongr
    linarith
  | case2 r h =>
    rw [mass, dif_neg h]
    gcongr
    norm_num

theorem mass_lt_one (c : Support X) {r : ℕ} (hr : 2 ≤ r) : mass X r < 1 := by
  have h := mass_le_two c r (by omega)
  have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
  have : 2 / ((r:ℚ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

theorem mass_parent (c : Support X) {y : ℕ} (hy : y ∈ X) (h0 : bigChild y ≠ 0) :
    mass X (bigChild y) = (1 + (bigChild y : ℚ) * mass X y) / ((bigChild y : ℚ) + 1) := by
  have hex : ∃ y' ∈ X, bigChild y' = bigChild y ∧ bigChild y < y' := by
    refine ⟨y, hy, rfl, ?_⟩
    have := (bigChild_closed c hy h0).2
    have := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    omega
  conv_lhs => rw [mass, dif_pos hex]
  obtain ⟨hy', hb', -⟩ := hex.choose_spec
  rw [bigChild_inj c hy' hy (by rw [hb']; exact h0) hb']

theorem prod_le_bottoms (c : Support X) {R : Finset ℕ} (hR : R ⊆ X) :
    ∏ p ∈ R, (1 + 1/(p:ℚ)) ≤ ∏ q ∈ R.filter (fun q => bigChild q ∉ R), 1/(1 - mass X q) := by
  have hne {p : ℕ} (hg : bigChild p ∈ R) : bigChild p ≠ 0 := fun h => by
    rw [h] at hg; have := (c.prime 0 (hR hg)).2; omega
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound bigChild (fun q => 1/(1 - mass X q))
    R.card R rfl
  · intro p hp
    exact (c.prime p (hR hp)).1.pos
  · intro p hp hg
    have := (bigChild_closed c (hR hp) (hne hg)).2
    have := (c.prime _ (hR hg)).2
    omega
  · intro p hp p' hp' hg he
    exact bigChild_inj c (hR hp) (hR hp') (hne hg) he
  · intro p hp
    have hp3 := (c.prime p (hR hp)).2
    have hlo := mass_ge X p
    have hhi := mass_lt_one c (r := p) (by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    show 1 + 1/(p:ℚ) ≤ 1/(1 - mass X p)
    rw [le_div_iff₀ (by linarith)]
    calc (1 + 1/(p:ℚ)) * (1 - mass X p) ≤ (1 + 1/(p:ℚ)) * (1 - 1/((p:ℚ)+1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp; ring
  · intro p hp hg
    have h0 := hne hg
    have hhi := mass_lt_one c (r := p) (by have := (c.prime p (hR hp)).2; omega)
    have hc := (mem_odd3.mp (bigChild_mem h0)).1.two_le
    show (1 + 1/((bigChild p : ℕ) : ℚ)) * (1/(1 - mass X p)) ≤ 1/(1 - mass X (bigChild p))
    rw [mass_parent c (hR hp) h0]
    set C : ℚ := (bigChild p : ℚ) with hC
    have hC2 : (2:ℚ) ≤ C := by rw [hC]; exact_mod_cast hc
    have h1 : (0:ℚ) < 1 - mass X p := by linarith
    have e : 1 - (1 + C * mass X p) / (C + 1) = C * (1 - mass X p) / (C + 1) := by
      field_simp; ring
    rw [e]
    apply le_of_eq
    field_simp

def above (X : Finset ℕ) (n : ℕ) : Finset ℕ := X.filter (fun r => n < r)

def bottoms (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (above X n).filter (fun q => bigChild q ∉ above X n)

theorem weight_split (X : Finset ℕ) (n : ℕ) :
    weight X = weight (X.filter (· ≤ n)) * ∏ p ∈ above X n, (1 + 1/(p:ℚ)) := by
  rw [weight, weight, above, ← Finset.prod_filter_mul_prod_filter_not X (fun r => r ≤ n)]
  congr 1
  rw [Finset.filter_congr (fun x _ => not_le)]

theorem sharp_envelope (c : Support X) (n : ℕ) :
    weight X ≤ weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q) := by
  rw [weight_split X n]
  exact mul_le_mul_of_nonneg_left (prod_le_bottoms c (Finset.filter_subset _ _))
    (Finset.prod_nonneg (fun p _ => by positivity))

theorem mem_bottoms {X : Finset ℕ} {n q : ℕ} (h : q ∈ bottoms X n) :
    q ∈ X ∧ n < q ∧ bigChild q ∉ above X n := by
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp ha
  exact ⟨hx, hn, hb⟩

theorem mass_nonneg (X : Finset ℕ) (r : ℕ) : 0 ≤ mass X r :=
  le_trans (by positivity) (mass_ge X r)

theorem bottom_attach (c : Support X) {n q : ℕ} (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
    bigChild q ∈ odd3 (q+1) ∧ (∀ t ∈ odd3 (q+1), t ≤ bigChild q) ∧
      odd3 (q+1) ⊆ tops (X.filter (· ≤ n)) ∧
      q+1 = 2^(q+1).factorization 2 * 3^(q+1).factorization 3 * ∏ t ∈ odd3 (q+1), t := by
  obtain ⟨hqX, hnq, hb⟩ := mem_bottoms hq
  have hbn : bigChild q ≤ n := by
    by_contra h
    exact hb (Finset.mem_filter.mpr ⟨(bigChild_closed c hqX h0).1, by omega⟩)
  refine ⟨bigChild_mem h0, fun t ht => le_bigChild ht, fun t ht => ?_, shift_eq c hqX⟩
  obtain ⟨htp, htd, -, ht2, ht3⟩ := mem_odd3.mp ht
  have htX := (c.closed q hqX t htp ht2 ht3 htd).1
  have htn : t ≤ n := (le_bigChild ht).trans hbn
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htX, htn⟩, fun u hu hdu => ?_⟩
  obtain ⟨huX, hun⟩ := Finset.mem_filter.mp hu
  have := c.unique t htX q hqX u huX htd hdu
  omega

theorem attach_sum_le (c : Support X) (n : ℕ) {f M : ℕ → ℚ} (hM : ∀ t, 0 ≤ M t)
    (h : ∀ q ∈ bottoms X n, bigChild q ≠ 0 → f q ≤ M (bigChild q)) :
    ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), f q ≤
      ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
  classical
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  have hA {q} (hq : q ∈ A) := Finset.mem_filter.mp hq
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, M (bigChild q) :=
        Finset.sum_le_sum (fun q hq => h q (hA hq).1 (hA hq).2)
    _ = ∑ t ∈ A.image bigChild, M t := by
        rw [Finset.sum_image (fun q hq q' hq' he => bigChild_inj c
          (mem_bottoms (hA hq).1).1 (mem_bottoms (hA hq').1).1 (hA hq).2 he)]
    _ ≤ ∑ t ∈ tops (X.filter (· ≤ n)), M t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
          have hat := bottom_attach c (hA hq).1 (hA hq).2
          exact hat.2.2.1 hat.1
        · exact fun t _ _ => hM t

end Support

theorem one_sub_sum_le_prod {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (h1 : ∀ s ∈ S, φ s ≤ 1) : 1 - ∑ s ∈ S, φ s ≤ ∏ s ∈ S, (1 - φ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS := ih (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
      (fun s hs => h1 s (Finset.mem_insert_of_mem hs))
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hsum : 0 ≤ ∑ s ∈ S, φ s :=
      Finset.sum_nonneg (fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1 - φ a), mul_nonneg ha0 hsum]

theorem prod_inv_mul_le {S : Finset ℕ} {φ : ℕ → ℚ} (h0 : ∀ s ∈ S, 0 ≤ φ s)
    (hlt : ∑ s ∈ S, φ s < 1) : (∏ s ∈ S, 1/(1 - φ s)) * (1 - ∑ s ∈ S, φ s) ≤ 1 := by
  have h1 : ∀ s ∈ S, φ s < 1 := fun s hs =>
    (Finset.single_le_sum h0 hs).trans_lt hlt
  have hP := one_sub_sum_le_prod h0 (fun s hs => (h1 s hs).le)
  have hpos : 0 < ∏ s ∈ S, (1 - φ s) := Finset.prod_pos (fun s hs => by linarith [h1 s hs])
  rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_eq_mul_div, one_mul,
    div_le_one hpos]
  exact hP

section Support

variable {X : Finset ℕ}

theorem sharp_additive (c : Support X) (n : ℕ) (hlt : ∑ q ∈ bottoms X n, mass X q < 1) :
    weight X * (1 - ∑ q ∈ bottoms X n, mass X q) ≤ weight (X.filter (· ≤ n)) := by
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  calc weight X * (1 - ∑ q ∈ bottoms X n, mass X q)
      ≤ (weight (X.filter (· ≤ n)) * ∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q) :=
        mul_le_mul_of_nonneg_right (sharp_envelope c n) (by linarith)
    _ = weight (X.filter (· ≤ n)) * ((∏ q ∈ bottoms X n, 1/(1 - mass X q)) *
          (1 - ∑ q ∈ bottoms X n, mass X q)) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * 1 :=
        mul_le_mul_of_nonneg_left (prod_inv_mul_le (fun q _ => mass_nonneg X q) hlt) hK
    _ = _ := mul_one _

theorem sharp_split (c : Support X) (n : ℕ)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q < 1) :
    weight X * (1 - ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q) *
      (1 - ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q) ≤
      weight (X.filter (· ≤ n)) := by
  set A := (bottoms X n).filter (fun q => bigChild q ≠ 0)
  set L := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  have h0 : ∀ q ∈ bottoms X n, 0 ≤ mass X q := fun q _ => mass_nonneg X q
  have hPA := prod_inv_mul_le (S := A) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hA
  have hPL := prod_inv_mul_le (S := L) (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hL
  have hsplit : (∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q)) =
      ∏ q ∈ bottoms X n, 1/(1 - mass X q) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hK : 0 ≤ weight (X.filter (· ≤ n)) := Finset.prod_nonneg (fun p _ => by positivity)
  have hA1 : 0 ≤ 1 - ∑ q ∈ A, mass X q := by linarith
  have hL1 : 0 ≤ 1 - ∑ q ∈ L, mass X q := by linarith
  have hPA0 : 0 ≤ ∏ q ∈ A, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hA
    exact div_nonneg zero_le_one (by linarith))
  have hPL0 : 0 ≤ ∏ q ∈ L, 1/(1 - mass X q) := Finset.prod_nonneg (fun q hq => by
    have := (Finset.single_le_sum (fun q hq => h0 q (Finset.mem_filter.mp hq).1) hq).trans_lt hL
    exact div_nonneg zero_le_one (by linarith))
  calc weight X * (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q)
      ≤ weight (X.filter (· ≤ n)) * ((∏ q ∈ A, 1/(1 - mass X q)) * (∏ q ∈ L, 1/(1 - mass X q))) *
          (1 - ∑ q ∈ A, mass X q) * (1 - ∑ q ∈ L, mass X q) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp_envelope c n) hA1) hL1
    _ = weight (X.filter (· ≤ n)) * (((∏ q ∈ A, 1/(1 - mass X q)) * (1 - ∑ q ∈ A, mass X q)) *
          ((∏ q ∈ L, 1/(1 - mass X q)) * (1 - ∑ q ∈ L, mass X q))) := by ring
    _ ≤ weight (X.filter (· ≤ n)) * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPA hPL (mul_nonneg hPL0 hL1) zero_le_one) hK
    _ = _ := by ring

end Support

theorem geom_tail : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
    ∑ q ∈ Q, 2/((q:ℚ)+1) ≤ 4/((a:ℚ)+1) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro Q a hcard hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have ih' := ih (Q.erase q) (2*q+1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have haq : (a:ℚ) ≤ q := by exact_mod_cast hge q hqQ
    rw [← Finset.add_sum_erase Q _ hqQ]
    have e : 4/(((2*q+1 : ℕ) : ℚ)+1) = 2/((q:ℚ)+1) := by push_cast; field_simp; ring
    rw [e] at ih'
    calc 2/((q:ℚ)+1) + ∑ x ∈ Q.erase q, 2/((x:ℚ)+1) ≤ 2/((q:ℚ)+1) + 2/((q:ℚ)+1) := by linarith
      _ = 4/((q:ℚ)+1) := by ring
      _ ≤ 4/((a:ℚ)+1) := by gcongr

theorem card_image_le (F : Finset ℕ) (v : ℕ → ℕ) : (F.image v).card ≤ ∑ p ∈ F, v p + 1 := by
  classical
  set J := F.image v
  have hpos : (J.filter (fun j => j ≠ 0)).card ≤ ∑ p ∈ F, v p := calc
    (J.filter (fun j => j ≠ 0)).card = ∑ j ∈ J.filter (fun j => j ≠ 0), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ J.filter (fun j => j ≠ 0), j :=
        Finset.sum_le_sum (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ ∑ j ∈ J, j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ j ∈ J, ∑ p ∈ F.filter (fun p => v p = j), v p := Finset.sum_le_sum (fun j hj => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hp, rfl⟩))
    _ = ∑ p ∈ F, v p := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem v hp) v
  have hzero : (J.filter (fun j => ¬ j ≠ 0)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have := Finset.card_filter_add_card_filter_not (s := J) (fun j => j ≠ 0)
  omega

section Support

variable {X : Finset ℕ}

theorem leaf_mass_le (c : Support X) {N m : ℕ} {F : Finset ℕ} (hF : F ⊆ X)
    (hleaf : ∀ q ∈ F, bigChild q = 0) (hN : ∀ q ∈ F, N < q)
    (hsum : ∑ q ∈ F, (q+1).factorization 3 ≤ m) :
    ∑ q ∈ F, mass X q ≤ 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by
  classical
  let v : ℕ → ℕ := fun q => (q+1).factorization 3
  let J := F.image v
  have hform (q) (hq : q ∈ F) : TernaryStructure.IsLeaf q := by
    have hqX := c.prime q (hF hq)
    refine ⟨even_iff_two_dvd.mp ((hqX.1.odd_of_ne_two (by omega)).add_one), fun r hr hr2 hd => ?_⟩
    by_contra h3
    have hmem : r ∈ odd3 (q+1) :=
      mem_odd3.mpr ⟨hr, hd, by omega, hr2, fun h => h3 (Finset.mem_singleton.mpr h)⟩
    rw [odd3_eq_empty (hleaf q hq)] at hmem
    exact absurd hmem (Finset.notMem_empty r)
  have hfib : ∀ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) ≤ 4/((N:ℚ)+2) := by
    intro j _
    set G := F.filter (fun q => v q = j)
    have hG (q) (hq : q ∈ G) := Finset.mem_filter.mp hq
    have h := geom_tail G.card G (N+1) rfl (fun q hq => hN q (hG q hq).1)
      (fun q hq q' hq' hlt => TernaryStructure.fiber_double (hform q (hG q hq).1)
        (hform q' (hG q' hq').1) ((hG q hq).2.trans (hG q' hq').2.symm) hlt)
    have e : 4/(((N+1:ℕ):ℚ)+1) = 4/((N:ℚ)+2) := by push_cast; ring
    rwa [e] at h
  have hJ : (J.card : ℚ) ≤ (m:ℚ)+1 := by
    have h1 : J.card ≤ ∑ p ∈ F, v p + 1 := card_image_le F v
    have h2 : ∑ p ∈ F, v p ≤ m := hsum
    exact_mod_cast (show J.card ≤ m+1 by omega)
  calc ∑ q ∈ F, mass X q ≤ ∑ q ∈ F, 2/((q:ℚ)+1) :=
        Finset.sum_le_sum (fun q hq => mass_le_two c q (by have := (c.prime q (hF hq)).2; omega))
    _ = ∑ j ∈ J, ∑ q ∈ F.filter (fun q => v q = j), 2/((q:ℚ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem v hq) _).symm
    _ ≤ ∑ j ∈ J, 4/((N:ℚ)+2) := Finset.sum_le_sum hfib
    _ = (J.card : ℚ) * (4/((N:ℚ)+2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m:ℚ)+1) * (4/((N:ℚ)+2)) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 4 * ((m:ℚ)+1) / ((N:ℚ)+2) := by ring

end Support

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a:ℚ) / b ≤ cdiv a b := by
  have h : a ≤ b * cdiv a b := by
    unfold cdiv
    have e := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    set q := (a + b - 1) / b
    set t := b * q
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a:ℚ) ≤ (b:ℚ) * (cdiv a b : ℚ) := by exact_mod_cast h
  linarith

def scan (P L r : ℕ) (keep : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => max acc (cdiv P ((L+1)*r))
  | n+1, acc =>
    if cdiv P (r*(L-n)) ≤ acc then acc
    else scan P L r keep f n (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc)

def pathMass (P L : ℕ) (keep : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, r => cdiv (2*P) (r+1)
  | d+1, r => cdiv (P + r * scan P L r keep (pathMass P L keep d) L 0) (r+1)

section Support

variable {X : Finset ℕ}

theorem scan_spec (c : Support X) {P L r : ℕ} {keep : ℕ → Bool} {f : ℕ → ℕ}
    (hkeep : ∀ y ∈ X, keep y = true) {y m : ℕ} (hy : y ∈ X) (hym : y + 1 = 2 * r * m)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hf : (P:ℚ) * mass X y ≤ f y) :
    ∀ n (acc : ℕ), n ≤ L → (L - n < m ∨ (P:ℚ) * mass X y ≤ acc) →
      (P:ℚ) * mass X y ≤ scan P L r keep f n acc := by
  have hG : ∀ k, 1 ≤ k → k ≤ m → (P:ℚ) * mass X y ≤ cdiv P (r*k) := by
    intro k hk hkm
    have h2 := mass_le_two c y (by have := (c.prime y hy).2; omega)
    have hy1 : (y:ℚ) + 1 = 2 * r * m := by exact_mod_cast hym
    have hrk : (0:ℚ) < r * k := by exact_mod_cast (show 0 < r * k by positivity)
    have hkm' : (r:ℚ) * k ≤ r * m := by exact_mod_cast Nat.mul_le_mul_left r hkm
    calc (P:ℚ) * mass X y ≤ P * (2 / ((y:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = P / (r * m) := by rw [hy1]; field_simp
      _ ≤ P / (r * k) := div_le_div_of_nonneg_left (by positivity) hrk hkm'
      _ = ((P:ℕ):ℚ) / ((r*k : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv P (r*k) := le_cdiv (by exact_mod_cast hrk)
  intro n
  induction n with
  | zero =>
    intro acc _ h
    unfold scan
    rcases h with h | h
    · have := hG (L+1) (by omega) (by omega)
      rw [mul_comm r] at this
      exact this.trans (by exact_mod_cast le_max_right _ _)
    · exact h.trans (by exact_mod_cast le_max_left _ _)
  | succ n ih =>
    intro acc hn h
    unfold scan
    by_cases h1 : cdiv P (r*(L-n)) ≤ acc
    · rw [if_pos h1]
      rcases h with h | h
      · exact (hG (L-n) (by omega) (by omega)).trans (by exact_mod_cast h1)
      · exact h
    · rw [if_neg h1]
      have hacc : acc ≤ (if keep (2*r*(L-n)-1) then max acc (f (2*r*(L-n)-1)) else acc) := by
        split
        · exact le_max_left _ _
        · exact le_rfl
      apply ih _ (by omega)
      rcases lt_trichotomy (L-n) m with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        have hyk : 2*r*(L-n)-1 = y := by rw [heq]; omega
        rw [hyk, hkeep y hy, if_pos rfl]
        exact hf.trans (by exact_mod_cast le_max_right _ _)
      · right
        rcases h with h | h
        · omega
        · exact h.trans (by exact_mod_cast hacc)

theorem mass_le_pathMass (c : Support X) {P L : ℕ} {keep : ℕ → Bool}
    (hkeep : ∀ y ∈ X, keep y = true) :
    ∀ d r, 1 ≤ r → (P:ℚ) * mass X r ≤ pathMass P L keep d r := by
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [pathMass]
    calc (P:ℚ) * mass X r ≤ P * (2 / ((r:ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left (mass_le_two c r hr) (by positivity)
      _ = ((2*P : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; ring
      _ ≤ cdiv (2*P) (r+1) := le_cdiv (by omega)
  | succ d ih =>
    intro r hr
    rw [pathMass]
    set S := scan P L r keep (pathMass P L keep d) L 0
    have hS : ∀ y ∈ X, bigChild y = r → r < y → (P:ℚ) * mass X y ≤ S := by
      intro y hy hb _
      have h0 : bigChild y ≠ 0 := by omega
      obtain ⟨m, hym, -, -⟩ := parent_shape c hy h0
      rw [hb] at hym
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hym)
      exact scan_spec c hkeep hy hym hm hr (ih y (by omega)) L 0 le_rfl (Or.inl (by omega))
    rcases Nat.eq_zero_or_pos P with hP | hP
    · subst hP
      simp
    · have hP' : (0:ℚ) < P := by exact_mod_cast hP
      have hM := mass_le_of_parents (X := X) (r := r) (M := (S:ℚ) / P) (by positivity)
        (fun y hy hb hlt => by
          rw [le_div_iff₀ hP']
          linarith [hS y hy hb hlt])
      calc (P:ℚ) * mass X r ≤ P * ((1 + r * ((S:ℚ) / P)) / ((r:ℚ) + 1)) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = ((P + r * S : ℕ):ℚ) / ((r+1 : ℕ):ℚ) := by push_cast; field_simp
        _ ≤ cdiv (P + r * S) (r+1) := le_cdiv (by omega)

end Support

section Support

variable {X : Finset ℕ}

theorem refute_additive (c : Support X) {B n : ℕ} {W M : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hM : ∑ q ∈ bottoms X n, mass X q ≤ M) (hM1 : M < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - M)) : False := by
  have hs := sharp_additive c n (hM.trans_lt hM1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - M) ≤ weight (X.filter (· ≤ n)) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hX) hs
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have h2 : ((B:ℚ)+1) * weight X * (1 - M) ≤ (B:ℚ) * W * (1 - M) := by
    calc ((B:ℚ)+1) * weight X * (1 - M) = ((B:ℚ)+1) * (weight X * (1 - M)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := hK
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 (by linarith)
  linarith

theorem refute_split (c : Support X) {B n : ℕ} {W MA ML : ℚ}
    (hwin : (B:ℚ) * W < ((B:ℚ)+1) * weight X)
    (hA : ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤ MA) (hA1 : MA < 1)
    (hL : ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤ ML) (hL1 : ML < 1)
    (hK : ((B:ℚ)+1) * weight (X.filter (· ≤ n)) ≤ (B:ℚ) * W * (1 - MA) * (1 - ML)) : False := by
  have hs := sharp_split c n (hA.trans_lt hA1) (hL.trans_lt hL1)
  have hX : 0 ≤ weight X := Finset.prod_nonneg (fun p _ => by positivity)
  have h1 : weight X * (1 - MA) * (1 - ML) ≤ weight (X.filter (· ≤ n)) := by
    refine le_trans ?_ hs
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hX) (by linarith) (by linarith)
    exact mul_nonneg hX (by linarith [Finset.sum_nonneg (fun q (_ : q ∈ (bottoms X n).filter
      (fun q => bigChild q ≠ 0)) => mass_nonneg X q)])
  have hB : (0:ℚ) ≤ (B:ℚ) + 1 := by positivity
  have hpos : (0:ℚ) < (1 - MA) * (1 - ML) := mul_pos (by linarith) (by linarith)
  have h2 : ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) ≤ (B:ℚ) * W * ((1 - MA) * (1 - ML)) := by
    calc ((B:ℚ)+1) * weight X * ((1 - MA) * (1 - ML)) =
          ((B:ℚ)+1) * (weight X * (1 - MA) * (1 - ML)) := by ring
      _ ≤ ((B:ℚ)+1) * weight (X.filter (· ≤ n)) := mul_le_mul_of_nonneg_left h1 hB
      _ ≤ _ := by linarith [hK]
  have h3 : ((B:ℚ)+1) * weight X ≤ (B:ℚ) * W := le_of_mul_le_mul_right h2 hpos
  linarith

end Support

end TernaryPaths

namespace SharpCheck

open TernaryCheck (Cand jump)
theorem cdiv_eq (a b : ℕ) : cdiv a b = TernaryPaths.cdiv a b := rfl

theorem scan_eq (P L r : ℕ) (kp : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n acc, scan P L r kp f n acc = TernaryPaths.scan P L r kp f n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    rw [scan, TernaryPaths.scan, ← cdiv_eq]
    split <;> simp only [ih]

theorem pathMass_eq (P L : ℕ) (kp : ℕ → Bool) :
    ∀ d r, pathMass P L kp d r = TernaryPaths.pathMass P L kp d r := by
  intro d
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have hf : pathMass P L kp d = TernaryPaths.pathMass P L kp d := funext ih
    rw [pathMass, TernaryPaths.pathMass, scan_eq, hf, cdiv_eq]

theorem mem_insCand {x y : Cand} : ∀ {l : List Cand}, y ∈ insCand x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insCand]
  | cons z zs ih =>
    unfold insCand
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_sortCands {y : Cand} : ∀ {l : List Cand}, y ∈ sortCands l ↔ y ∈ l := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    rw [mem_insCand, ih, List.mem_cons]

theorem insCand_sorted (x : Cand) :
    ∀ {l : List Cand}, l.Pairwise (fun a b => a.1 ≤ b.1) →
      (insCand x l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => intro _; simp [insCand]
  | cons y ys ih =>
    intro h
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insCand
    by_cases hxy : x.1 ≤ y.1
    · rw [TernaryCheck.ble_iff.mpr hxy, cond_true]
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy z hz)
    · rw [TernaryCheck.ble_false hxy, cond_false]
      refine List.Pairwise.cons ?_ (ih hys)
      intro z hz
      rcases mem_insCand.mp hz with rfl | hz
      · omega
      · exact hy z hz

theorem sorted_sortCands : ∀ l : List Cand, (sortCands l).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro l
  induction l with
  | nil => simp [sortCands]
  | cons z zs ih =>
    simp only [sortCands, List.foldr_cons] at ih ⊢
    exact insCand_sorted z ih

theorem bind0_ne {c : ℕ} {k : ℕ → ℕ} (h : bind0 c k ≠ 0) : c ≠ 0 ∧ k c ≠ 0 := by
  cases c with
  | zero => exact absurd rfl h
  | succ c => exact ⟨by omega, h⟩

theorem loop_spec {E : ℕ} {cut : ℕ → Bool} {rec : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    {num den sp : ℕ} {ts : List ℕ} :
    ∀ (cs : List Cand) (acc : ℕ), cs.Pairwise (fun a b => a.1 ≤ b.1) →
      loop E cut rec num den sp ts cs acc ≠ 0 → ∀ x ∈ cs,
        (∃ y ∈ cs, y.1 ≤ x.1 ∧ (E < y.1 ∨ cut (y.1 - 1) = true)) ∨
          rec (num * (x.1 + 1)) (den * x.1) (TernaryCheck.update ts x.2.1 x.1) x.1 (sp + x.2.2) ≠ 0 := by
  intro cs
  induction cs with
  | nil => intro _ _ _ x hx; simp at hx
  | cons y rest ih =>
    intro acc hs h x hx
    obtain ⟨p, g, e⟩ := y
    obtain ⟨hy, hrest⟩ := List.pairwise_cons.mp hs
    rw [loop] at h
    by_cases hc : (Nat.blt E p || cut (p - 1)) = true
    · left
      refine ⟨(p, g, e), List.mem_cons_self, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact hy x hx
      · rcases Bool.or_eq_true_iff.mp hc with h1 | h1
        · exact Or.inl (TernaryCheck.blt_iff.mp h1)
        · exact Or.inr h1
    · rw [Bool.not_eq_true] at hc
      rw [hc, cond_false] at h
      obtain ⟨h1, h2⟩ := bind0_ne h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h1
      · rcases ih _ hrest h2 x hx with ⟨z, hz, hzx, hz'⟩ | h
        · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hzx, hz'⟩
        · exact Or.inr h

theorem findEnd_spec {C : Cfg} {num den t sp : ℕ} :
    ∀ k E0 E, findEnd C num den t sp k E0 = some E →
      forcesNext C num den t sp E = true ∧ E < C.B ∧ E0 ≤ E := by
  intro k
  induction k with
  | zero => intro E0 E h; simp [findEnd] at h
  | succ k ih =>
    intro E0 E h
    rw [findEnd] at h
    by_cases hb : C.B ≤ E0
    · rw [TernaryCheck.ble_iff.mpr hb, cond_true] at h; simp at h
    rw [TernaryCheck.ble_false hb, cond_false] at h
    cases hf : forcesNext C num den t sp E0 <;> rw [hf] at h <;>
      simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases h; exact ⟨hf, by omega, le_rfl⟩

end SharpCheck

open scoped BigOperators

namespace TernaryPaths

open TernarySupport

def knap (w : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r, j) :: rest, b =>
    if j ≤ b then max (knap w rest b) (knap w rest (b - j) + w r) else knap w rest b

def knapTable (w : ℕ → ℕ) (b : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (b+1) 0
  | (r, j) :: rest =>
    let t := knapTable w b rest
    (List.range (b+1)).map (fun i =>
      if j ≤ i then max (t.getD i 0) (t.getD (i-j) 0 + w r) else t.getD i 0)

def knapBest (w : ℕ → ℕ) (b : ℕ) (items : List (ℕ × ℕ)) : ℕ := (knapTable w b items).getD b 0

theorem knapTable_getD (w : ℕ → ℕ) (b : ℕ) :
    ∀ (items : List (ℕ × ℕ)) (i : ℕ), i ≤ b → (knapTable w b items).getD i 0 = knap w items i := by
  intro items
  induction items with
  | nil =>
    intro i hi
    simp [knapTable, knap, List.getD_eq_getElem?_getD, hi]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro i hi
    simp only [knapTable, knap]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [ih i hi, ih (i - j) (by omega)]

theorem sum_le_knap (w : ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (b : ℕ) (F : Finset ℕ) (cost : ℕ → ℕ),
      (∀ q ∈ F, (q, cost q) ∈ items) → ∑ q ∈ F, cost q ≤ b → ∑ q ∈ F, w q ≤ knap w items b := by
  classical
  intro items
  induction items with
  | nil =>
    intro b F cost hF _
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun q hq => by simpa using hF q hq)
    simp [this]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b F cost hF hb
    by_cases htake : r ∈ F ∧ cost r = j
    · obtain ⟨hrF, hcr⟩ := htake
      have hsplit := Finset.sum_erase_add F cost hrF
      have hjb : j ≤ b := by omega
      have hrest : ∀ q ∈ F.erase r, (q, cost q) ∈ rest := by
        intro q hq
        obtain ⟨hqr, hqF⟩ := Finset.mem_erase.mp hq
        rcases List.mem_cons.mp (hF q hqF) with h | h
        · exact absurd (Prod.mk.inj h).1 hqr
        · exact h
      have hih := ih (b - j) (F.erase r) cost hrest (by omega)
      simp only [knap, if_pos hjb]
      rw [← Finset.sum_erase_add F w hrF]
      exact le_max_of_le_right (by omega)
    · have hrest : ∀ q ∈ F, (q, cost q) ∈ rest := by
        intro q hq
        rcases List.mem_cons.mp (hF q hq) with h | h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          subst h1
          exact absurd ⟨hq, h2⟩ htake
        · exact h
      have hih := ih b F cost hrest hb
      simp only [knap]
      split
      · exact le_max_of_le_left hih
      · exact hih

theorem sum_le_knapBest {w : ℕ → ℕ} {b : ℕ} {items : List (ℕ × ℕ)} {F : Finset ℕ}
    {cost : ℕ → ℕ} (hF : ∀ q ∈ F, (q, cost q) ∈ items) (hb : ∑ q ∈ F, cost q ≤ b) :
    ∑ q ∈ F, w q ≤ knapBest w b items := by
  rw [knapBest, knapTable_getD w b items b le_rfl]
  exact sum_le_knap w items b F cost hF hb

def beyond (P B m : ℕ) : ℕ := cdiv (4 * P * (m+1)) (B+2)

section Support

variable {X : Finset ℕ}

theorem spent_union {K F : Finset ℕ} (h : Disjoint K F) :
    spent (K ∪ F) = spent K + ∑ q ∈ F, (q+1).factorization 3 := by
  unfold spent
  rw [Finset.sum_union h]

theorem mass_le_free (c : Support X) {P E q : ℕ} (hq : q ∈ X) (hE : E < q) :
    (P:ℚ) * mass X q ≤ cdiv (2*P) (E+2) := by
  have h2 := mass_le_two c q (by have := (c.prime q hq).2; omega)
  have hq' : (E:ℚ) + 2 ≤ (q:ℚ) + 1 := by exact_mod_cast (show E + 2 ≤ q + 1 by omega)
  calc (P:ℚ) * mass X q ≤ P * (2 / ((q:ℚ) + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ P * (2 / ((E:ℚ) + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq')
          (by positivity)
    _ = ((2*P : ℕ):ℚ) / ((E+2 : ℕ):ℚ) := by push_cast; ring
    _ ≤ cdiv (2*P) (E+2) := le_cdiv (by omega)

end Support

end TernaryPaths

open scoped BigOperators

namespace BalanceProfile

open TernarySupport (weight tops spent)
open TernaryStructure (IsLeaf)
def target (s v : ℕ) : ℚ := (3:ℚ)^v / 2^s

end BalanceProfile

open scoped BigOperators

namespace SharpLeafSound

open TernarySupport TernaryPaths

def specEntries (w : ℕ → ℕ) (b be : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (r, j) :: L => (r, be + knapBest w b ((r, j) :: L)) :: specEntries w b be L

theorem suffixTab_eq (w : ℕ → ℕ) (b be : ℕ) :
    ∀ ℓ, SharpCheck.suffixTab w b be ℓ = (specEntries w b be ℓ, knapTable w b ℓ) := by
  intro ℓ
  induction ℓ with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    rw [SharpCheck.suffixTab, ih]
    simp only [specEntries, knapBest, knapTable]

theorem knapBest_nil (w : ℕ → ℕ) (b : ℕ) : knapBest w b [] = 0 := by
  simp [knapBest, knapTable, List.getD_eq_getElem?_getD]

theorem leafAt_suffix (w : ℕ → ℕ) (b be n : ℕ) :
    ∀ ℓ : List (ℕ × ℕ), ∃ ℓ' : List (ℕ × ℕ), (∀ x ∈ ℓ, n < x.1 → x ∈ ℓ') ∧
      SharpCheck.leafAt (specEntries w b be ℓ) be n = be + knapBest w b ℓ' := by
  intro ℓ
  induction ℓ with
  | nil => exact ⟨[], by simp, by simp [SharpCheck.leafAt, specEntries, knapBest_nil]⟩
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    by_cases hr : r ≤ n
    · obtain ⟨ℓ', h1, h2⟩ := ih
      refine ⟨ℓ', fun x hx hxn => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with h | h
        · subst h; simp at hxn; omega
        · exact h1 x h hxn
      · rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_iff.mpr hr, cond_true]
        exact h2
    · refine ⟨(r, j) :: rest, fun x hx _ => hx, ?_⟩
      rw [specEntries, SharpCheck.leafAt, TernaryCheck.ble_false hr, cond_false]

theorem knap_mono (w : ℕ → ℕ) : ∀ (items : List (ℕ × ℕ)) (b b' : ℕ), b ≤ b' →
    knap w items b ≤ knap w items b' := by
  intro items
  induction items with
  | nil => intro b b' _; simp [knap]
  | cons x rest ih =>
    obtain ⟨r, j⟩ := x
    intro b b' hb
    simp only [knap]
    by_cases hj : j ≤ b
    · rw [if_pos hj, if_pos (by omega)]
      exact max_le_max (ih b b' hb) (Nat.add_le_add_right (ih _ _ (by omega)) _)
    · rw [if_neg hj]
      refine (ih b b' hb).trans ?_
      split
      · exact le_max_left _ _
      · exact le_rfl

theorem knapBest_mono (w : ℕ → ℕ) {b b' : ℕ} (hb : b ≤ b') (items : List (ℕ × ℕ)) :
    knapBest w b items ≤ knapBest w b' items := by
  rw [knapBest, knapBest, knapTable_getD w b items b le_rfl, knapTable_getD w b' items b' le_rfl]
  exact knap_mono w items b b' hb

theorem beyond_mono (P B : ℕ) {m m' : ℕ} (hm : m ≤ m') : beyond P B m ≤ beyond P B m' := by
  unfold beyond cdiv
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left (4 * P) (show m + 1 ≤ m' + 1 by omega)
  omega

theorem mem_insFst (x y : ℕ × ℕ) : ∀ ys, y ∈ SharpCheck.insFst x ys ↔ y = x ∨ y ∈ ys := by
  intro ys
  induction ys with
  | nil => simp [SharpCheck.insFst]
  | cons z zs ih =>
    unfold SharpCheck.insFst
    cases Nat.ble x.1 z.1 <;> simp [ih] <;> tauto

theorem mem_foldr_insFst (y : ℕ × ℕ) :
    ∀ L : List (ℕ × ℕ), y ∈ L.foldr SharpCheck.insFst [] ↔ y ∈ L := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, mem_insFst, ih, List.mem_cons]

end SharpLeafSound

namespace FePrimeScreen

/-- The small prime product is supplemented with divisors of composite candidates.
A proper gcd witnesses compositeness. Candidates dividing the product use all
four Fermat tests, including the small primes that divide it. -/
def wheel : Nat := 0x818cf334378d50a03f2333cd64bace386152df07f541fd10ddb79db6b2f7c6c022c2f104b83f5e7ef0c9e7378d946864a90147f9737ca6085ba987fe

def test (r : Nat) (quick full : Bool) : Bool :=
  let d := Nat.gcd r wheel
  cond (Nat.beq d 1) quick (cond (Nat.beq d r) full false)

theorem prime {r : Nat} (hr : r.Prime) : test r true true = true := by
  obtain h | h := hr.eq_one_or_self_of_dvd (Nat.gcd r wheel) (Nat.gcd_dvd_left r wheel)
  · simp [test, h]
  · unfold test
    dsimp only
    rw [h]
    cases Nat.beq r 1 <;> simp

end FePrimeScreen

namespace FeCheck

open TernaryCheck (Cand fermat jump)
open SharpCheck (Cfg)
def excl : List Nat := [23, 137, 547]

def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 547 r || !excl.contains r) &&
    FePrimeScreen.test r (fermat 2 r) (fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r)

def emitW (D N : Nat) (g : List Nat) (e : Nat) : Nat → Nat → List Cand → List Cand
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW D N g e f (2 * w) acc) <|
    emitW D N g e f (2 * w) (cond (keep (w - 1)) ((w - 1, g, e) :: acc) acc)

def emitV (D N : Nat) (g : List Nat) : Nat → Nat → Nat → List Cand → List Cand
  | 0, _, _, acc => acc
  | f+1, e, m, acc =>
    cond (Nat.blt (N + 1) (2 * m)) acc
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (jump D (2 * m)) acc))

def subsets (D N b : Nat) : List Nat → Nat → List Nat → List Cand → List Cand
  | [], _, _, acc => acc
  | t :: rest, m, g, acc =>
    subsets D N b rest m g <|
      cond (Nat.blt (N + 1) (2 * (m * t))) acc
        (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))

def successors (tops : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b tops 1 [] (emitV D N [] b 0 1 [])

def leavesW (B j : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f+1, w => cond (Nat.blt (B + 1) w) [] <|
      cond (keep (w - 1)) ((w - 1, j) :: leavesW B j f (2 * w)) (leavesW B j f (2 * w))

def leaves (B f : Nat) : List (Nat × Nat) :=
  ((List.range f).map (fun j => leavesW B j (B + 2) (2 * 3 ^ j))).flatten.foldr SharpCheck.insFst []

def leafTable (v bits P : Nat) (pm : Nat → Nat) (sp : Nat) : List (Nat × Nat) × Nat :=
  let beyond := SharpCheck.cdiv (4 * P * (v - 1 - sp + 1)) (2 ^ bits + 2)
  ((SharpCheck.suffixTab pm (v - 1 - sp) beyond (leaves (2 ^ bits) (v - sp))).1, beyond)

def leafTables (v bits P : Nat) (pm : Nat → Nat) : List (List (Nat × Nat) × Nat) :=
  (List.range v).map (leafTable v bits P pm)

def pmOf (bits : Nat) : Nat → Nat := SharpCheck.pathMass (2 ^ (bits + 40)) 4 keep 3

def tablesOf (v bits : Nat) : List (List (Nat × Nat) × Nat) :=
  leafTables v bits (2 ^ (bits + 40)) (pmOf bits)

def cfgOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) : Cfg :=
  { s, v, bits, P := 2 ^ (bits + 40), pm := pmOf bits, leaf := SharpCheck.leafOf tabs }

def run (C : Cfg) (fr : SharpCheck.Frontier) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _ => 0
  | f+1, num, den, tops, H, sp =>
    cond (fr.contains (num, den, tops, H, sp)) 1 <|
    cond (Nat.ble (C.tnum * den) (num * C.tden)) 1 <|
    cond (Nat.ble (C.lnum * den) (num * C.lden)) 0 <|
    let D := Nat.max H (num * C.tden / (C.tnum * den - num * C.tden))
    match SharpCheck.findEnd C num den tops.length sp 128 (Nat.max D (2 * tops.length + 1)) with
    | none => 0
    | some E =>
      SharpCheck.body C (run C fr f) num den sp tops E
        (SharpCheck.sortCands (successors tops D (Nat.min (C.B - 1) (8 * E)) (C.v - sp)))

def rootState : TernaryCheck.State := (1, 1, [], 4, 0)

end FeCheck

namespace FeCheck

open TernaryCheck (Cand fermat jump ble_iff blt_iff ble_false blt_false beq_false fermat_ok)
theorem keep_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (hx : r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547) : keep r = true := by
  have hex : (Nat.blt 547 r || !excl.contains r) = true := by
    by_cases hb : 547 < r
    · rw [blt_iff.mpr hb]; rfl
    · obtain ⟨a1, a2, a3⟩ := hx
      simp [excl, a1, a2, a3]
  simp only [keep, blt_iff.mpr h3, hex, fermat_ok Nat.prime_two hr,
    fermat_ok Nat.prime_three hr, fermat_ok Nat.prime_five hr,
    fermat_ok (by norm_num : Nat.Prime 7) hr, Bool.true_and, FePrimeScreen.prime hr]

theorem pm_le {X : Finset ℕ} (c : TernaryPaths.Support X) (hkeep : ∀ y ∈ X, keep y = true)
    (bits : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ((2 ^ (bits + 40) : ℕ) : ℚ) * TernaryPaths.mass X q ≤ pmOf bits q := by
  rw [pmOf, SharpCheck.pathMass_eq]
  exact TernaryPaths.mass_le_pathMass c hkeep 3 q hq

theorem emitW_acc {D N : ℕ} {g : List ℕ} {e : ℕ} {x : Cand} :
    ∀ f w acc, x ∈ acc → x ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emitW] using h
  | succ f ih =>
    intro w acc h
    rw [emitW]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emitW_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g, e) ∈ emitW D N g e f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emitW]
    rw [blt_false (by omega), cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      rw [ble_false (by omega), cond_false]
      exact emitW_acc _ _ _ (by simp [hk])
    · have e2 : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e2] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem emitV_acc {D N : ℕ} {g : List ℕ} {x : Cand} :
    ∀ f e m acc, x ∈ acc → x ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc h; simpa [emitV] using h
  | succ f ih =>
    intro e m acc h
    rw [emitV]
    cases Nat.blt (N + 1) (2 * m) <;> simp only [cond_true, cond_false]
    · exact ih _ _ _ (emitW_acc _ _ _ h)
    · exact h

theorem emitJ_mem {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ w acc, 1 ≤ w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true →
      (2 ^ i * w - 1, g, e) ∈ emitW D N g e (N + 2) (jump D w) acc := by
  intro w acc hw i hlo hhi hk
  obtain ⟨a, hj, ha⟩ := TernaryCheck.jump_spec D w
  rw [hj]
  have hai : a ≤ i := by
    rcases ha with rfl | ha
    · exact Nat.zero_le _
    · by_contra hlt
      push Not at hlt
      have : 2 ^ i * w ≤ 2 ^ a * w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlt.le)
      omega
  have e2 : 2 ^ i * w = 2 ^ (i - a) * (2 ^ a * w) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
  rw [e2] at hlo hhi hk ⊢
  have hpos : 1 ≤ 2 ^ a * w := Nat.mul_pos (by positivity) hw
  exact emitW_mem _ _ _ hpos (by omega) (i - a) hlo hhi hk

theorem emitV_mem {D N : ℕ} {g : List ℕ} :
    ∀ f e m acc, 1 ≤ m → ∀ k i, k < f → D + 1 < 2 ^ i * (2 * (3 ^ k * m)) →
      2 ^ i * (2 * (3 ^ k * m)) ≤ N + 1 → keep (2 ^ i * (2 * (3 ^ k * m)) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * m)) - 1, g, e + k) ∈ emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc _ k i hk; omega
  | succ f ih =>
    intro e m acc hm k i hk hlo hhi hkp
    rw [emitV]
    have h2m : 2 * m ≤ N + 1 := by
      have a : m ≤ 3 ^ k * m := Nat.le_mul_of_pos_left m (by positivity)
      have b : 2 * (3 ^ k * m) ≤ 2 ^ i * (2 * (3 ^ k * m)) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [blt_false (by omega), cond_false]
    rcases k with _ | k
    · simp only [pow_zero, one_mul, Nat.add_zero] at hlo hhi hkp ⊢
      exact emitV_acc _ _ _ _ (emitJ_mem _ _ (by omega) i hlo hhi hkp)
    · have e3 : 3 ^ (k + 1) * m = 3 ^ k * (3 * m) := by ring
      rw [e3] at hlo hhi hkp ⊢
      rw [show e + (k + 1) = (e + 1) + k by omega]
      exact ih _ _ _ (by omega) k i (by omega) hlo hhi hkp

theorem subsets_acc {D N b : ℕ} {x : Cand} :
    ∀ (ts : List ℕ) m g acc, x ∈ acc → x ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro m g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (m * t))
    · exact ih _ _ _ (emitV_acc _ _ _ _ h)
    · exact h

theorem subsets_mem {D N b : ℕ} :
    ∀ (ts : List ℕ) m g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ m →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ k i, k < b →
      D + 1 < 2 ^ i * (2 * (3 ^ k * (m * s.prod))) →
      2 ^ i * (2 * (3 ^ k * (m * s.prod))) ≤ N + 1 →
      keep (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1) = true →
      (2 ^ i * (2 * (3 ^ k * (m * s.prod))) - 1, s.reverse ++ g, k) ∈ subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro m g acc hpos hm s hs hne k i hk hlo hhi hkp
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' => exact ih _ _ _ hpos' hm s hs' hne k i hk hlo hhi hkp
    | cons_cons _ hs' =>
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hp : m * (t :: s').prod = m * t * s'.prod := by rw [List.prod_cons]; ring
      rw [hp] at hlo hhi hkp
      have hbig : 2 * (m * t) ≤ N + 1 := by
        have a : m * t ≤ m * t * s'.prod := Nat.le_mul_of_pos_right _ hprod
        have b : m * t * s'.prod ≤ 3 ^ k * (m * t * s'.prod) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have c : 2 * (3 ^ k * (m * t * s'.prod)) ≤ 2 ^ i * (2 * (3 ^ k * (m * t * s'.prod))) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [blt_false (by omega), cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hmt : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hkp ⊢
        have := emitV_mem (D := D) (N := N) (g := t :: g) b 0 (m * t) acc hmt k i hk hlo hhi hkp
        rw [Nat.zero_add] at this
        exact subsets_acc _ _ _ _ this
      · exact ih (m * t) (t :: g) _ hpos' hmt (a :: s'') hs' (by simp) k i hk hlo hhi hkp

theorem successors_mem {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t)
    {D N b p j w : ℕ} {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j)
    (hp : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) (hlo : D < p) (hhi : p ≤ N) (hw : w < b)
    (hk : keep p = true) :
    ∃ g : List ℕ, (p, g, w) ∈ successors ts D N b ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw' : p + 1 = 2 ^ i * (2 * (3 ^ w * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hk' : keep (2 ^ i * (2 * (3 ^ w * (1 * s.prod))) - 1) = true := by rw [← hw']; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one] at hw' hk'
      have := emitV_mem (D := D) (N := N) (g := []) b 0 1 [] le_rfl w i hw
        (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rwa [Nat.zero_add, ← hw', Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) (b := b) ts 1 [] (emitV D N [] b 0 1 []) hpos le_rfl
        s hs hne w i hw (by rw [← hw']; omega) (by rw [← hw']; omega) hk'
      rw [← hw', Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

theorem emitW_gt {D N : ℕ} {g : List ℕ} {e : ℕ} :
    ∀ f w (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitW D N g e f w acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro w acc h x hx; exact h x hx
  | succ f ih =>
    intro w acc h x hx
    rw [emitW] at hx
    by_cases h1 : N + 1 < w
    · rw [blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [blt_false h1, cond_false] at hx
    by_cases h2 : w ≤ D + 1
    · rw [ble_iff.mpr h2, cond_true] at hx; exact ih _ _ h x hx
    rw [ble_false h2, cond_false] at hx
    refine ih _ _ ?_ x hx
    intro y hy
    cases hk : keep (w - 1) <;> rw [hk] at hy <;> simp only [cond_true, cond_false] at hy
    · exact h y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · show D < w - 1; omega
      · exact h y hy

theorem emitV_gt {D N : ℕ} {g : List ℕ} :
    ∀ f e m (acc : List Cand), (∀ x ∈ acc, D < x.1) → ∀ x ∈ emitV D N g f e m acc, D < x.1 := by
  intro f
  induction f with
  | zero => intro e m acc h x hx; exact h x hx
  | succ f ih =>
    intro e m acc h x hx
    rw [emitV] at hx
    by_cases h1 : N + 1 < 2 * m
    · rw [blt_iff.mpr h1, cond_true] at hx; exact h x hx
    rw [blt_false h1, cond_false] at hx
    exact ih _ _ _ (emitW_gt _ _ _ h) x hx

theorem subsets_gt {D N b : ℕ} :
    ∀ (ts : List ℕ) m (g : List ℕ) (acc : List Cand), (∀ x ∈ acc, D < x.1) →
      ∀ x ∈ subsets D N b ts m g acc, D < x.1 := by
  intro ts
  induction ts with
  | nil => intro m g acc h x hx; exact h x hx
  | cons t rest ih =>
    intro m g acc h x hx
    rw [subsets] at hx
    refine ih _ _ _ ?_ x hx
    by_cases h1 : N + 1 < 2 * (m * t)
    · rw [blt_iff.mpr h1, cond_true]; exact h
    rw [blt_false h1, cond_false]
    exact ih _ _ _ (emitV_gt _ _ _ _ h)

theorem successors_gt {ts : List ℕ} {D N b : ℕ} {x : Cand} (hx : x ∈ successors ts D N b) :
    D < x.1 :=
  subsets_gt ts 1 [] _ (emitV_gt b 0 1 [] (by simp)) x hx

theorem mem_leavesW (B j : ℕ) : ∀ (fuel w i x : ℕ), i < fuel → x + 1 = w * 2^i → x ≤ B →
    keep x = true → (x, j) ∈ leavesW B j fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w i x hi; omega
  | succ f ih =>
    intro w i x hi hx hxB hk
    have hw : w ≤ B + 1 := by
      have : w ≤ w * 2^i := Nat.le_mul_of_pos_right w (by positivity)
      omega
    rw [leavesW, blt_false (by omega), cond_false]
    rcases i with _ | i
    · have hxw : w - 1 = x := by simp at hx; omega
      rw [hxw, hk, cond_true]
      exact List.mem_cons_self
    · have hmem := ih (2 * w) i x (by omega) (by rw [hx, pow_succ]; ring) hxB hk
      cases keep (w - 1)
      · exact hmem
      · exact List.mem_cons_of_mem _ hmem

theorem mem_leaves {B f q a j : ℕ} (ha : 1 ≤ a) (hq : q + 1 = 2^a * 3^j) (hB : q ≤ B)
    (hk : keep q = true) (hj : j < f) : (q, j) ∈ leaves B f := by
  unfold leaves
  rw [SharpLeafSound.mem_foldr_insFst, List.mem_flatten]
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hx : q + 1 = 2 * 3^j * 2^i := by rw [hq, pow_succ]; ring
  have hi : i < B + 2 := by
    have h1 : 2^i ≤ 2 * 3^j * 2^i := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : i < 2^i := Nat.lt_two_pow_self
    omega
  exact mem_leavesW B j (B + 2) (2 * 3^j) i q hi hx hB hk

end FeCheck

namespace BalanceProfile

open TernarySupport (weight spent tops)
end BalanceProfile

namespace SharpCheck

open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

theorem weight_mono' {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X :=
  TernarySound.weight_mono h

theorem weight_insert' {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K :=
  TernarySound.weight_insert hp

theorem filter_shift {X : Finset ℕ} {H n : ℕ} (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    X.filter (· ≤ n) = X.filter (· ≤ H) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxn⟩
    refine ⟨hx, ?_⟩
    by_contra h
    have := hmiss x hx (by omega)
    omega
  · rintro ⟨hx, hxH⟩
    exact ⟨hx, by omega⟩

theorem inv_shift {X : Finset ℕ} {num den : ℕ} {ts : List ℕ} {H sp n : ℕ}
    (hI : Inv X num den ts H sp) (hHn : H ≤ n) (hmiss : ∀ p ∈ X, H < p → n < p) :
    Inv X num den ts n sp := by
  unfold Inv at hI ⊢
  rwa [filter_shift hHn hmiss]

theorem B_pos (C : Cfg) : 0 < C.B := by unfold Cfg.B; positivity

end SharpCheck

namespace FeCert

open TernaryCheck (Cand update ble_iff blt_iff ble_false blt_false)
open TernarySupport (weight tops spent)
open SharpCheck (Cfg Inv inv_shift B_pos weight_mono' weight_insert')
structure Data (s v B : ℕ) (X : Finset ℕ) : Prop where
  prime : ∀ r ∈ X, r.Prime ∧ 3 < r
  excl : ∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547
  closed : ∀ r ∈ X, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ X ∧ ¬ t*t ∣ r+1
  unique : ∀ t ∈ X, ∀ r ∈ X, ∀ u ∈ X, t ∣ r+1 → t ∣ u+1 → r = u
  budget : spent X ≤ v - 1
  window : (B:ℚ) * BalanceProfile.target s v < ((B:ℚ)+1) * weight X ∧
    weight X < BalanceProfile.target s v

theorem Data.of_core {s v B : ℕ} {X : Finset ℕ} (c : Odd23Bridge.Core s v B X)
    (hE : ∀ r ∈ X, r ≠ 23 ∧ r ≠ 137 ∧ r ≠ 547) : Data s v B X :=
  ⟨c.prime, hE, c.closed, c.unique, c.budget, c.window⟩

theorem Data.core {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : Odd23Bridge.Core s v B X :=
  ⟨c.prime, c.closed, c.unique, c.budget, c.window⟩

theorem Data.support {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : TernaryPaths.Support X :=
  ⟨c.prime, c.closed, c.unique⟩

theorem Data.least_shift {s v B r : ℕ} {X K : Finset ℕ} (c : Data s v B X)
    (hK : K ⊆ X) (hr : r ∈ X \ K) (hmin : ∀ t ∈ X \ K, r ≤ t) :
    ∃ h : ℕ, 1 ≤ h ∧ ∃ U ⊆ tops K, r+1 = 2^h * 3^(r+1).factorization 3 * ∏ t ∈ U, t :=
  c.core.least_shift hK hr hmin

structure CutOK (C : Cfg) (X : Finset ℕ) : Prop where
  forces : ∀ (num den : ℕ) (ts : List ℕ) (n sp : ℕ), Inv X num den ts n sp → n < C.B →
    SharpCheck.forcesNext C num den ts.length sp n = true → False
  attach : ∀ (num den : ℕ) (ts : List ℕ) (n sp D E : ℕ), Inv X num den ts n sp → D ≤ n →
    n < C.B → E < C.B →
    SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands (FeCheck.successors ts D E (C.v - sp)))))
      E n = true → False

theorem tops_insert {X K U : Finset ℕ} (hprime : ∀ r ∈ X, r.Prime ∧ 3 < r) (hKX : K ⊆ X)
    {p j w : ℕ} (hpX : p ∈ X) (hpK : p ∉ K) (hlt : ∀ t ∈ K, t < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * 3 ^ w * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hpo := hprime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · have hro := hprime r (hKX hr)
        have hrp := hlt r hr
        obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two (by omega)
        obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      have hto := hprime t (hKX htK)
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h23 | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h23 with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2)
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_three).mp (hto.1.dvd_of_dvd_pow h3)
            omega
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (hprime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

theorem run_sound {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 1 ≤ C.v)
    (cut : CutOK C X) (fr : SharpCheck.Frontier)
    (hfr : ∀ st ∈ fr, Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False) :
    ∀ f num den (ts : List ℕ) H sp, FeCheck.run C fr f num den ts H sp ≠ 0 → Inv X num den ts H sp →
      False := by
  intro f
  induction f with
  | zero => intro num den ts H sp h; exact absurd rfl h
  | succ f ih =>
    intro num den ts H sp hrun hI
    classical
    obtain ⟨hden, hw, hnd, hts, hsp⟩ := hI
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    have h2s : (0 : ℚ) < 2 ^ C.s := by positivity
    have hupper : weight X < (3 : ℚ) ^ C.v / 2 ^ C.s := c.window.2
    rw [FeCheck.run] at hrun
    by_cases h0 : fr.contains (num, den, ts, H, sp) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hden, hw, hnd, hts, hsp⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hrun

    by_cases h1 : C.tnum * den ≤ num * C.tden
    · have h1q : ((3 ^ C.v * den : ℕ) : ℚ) ≤ ((num * 2 ^ C.s : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      have hK : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ weight K := by
        rw [← hw, div_le_div_iff₀ h2s hdq]; linarith
      linarith [weight_mono' hKX]
    rw [ble_false h1, cond_false] at hrun

    by_cases h2 : C.lnum * den ≤ num * C.lden
    · rw [ble_iff.mpr h2, cond_true] at hrun; exact hrun rfl
    rw [ble_false h2, cond_false] at hrun
    dsimp only at hrun
    generalize hD : Nat.max H (num * C.tden / (C.tnum * den - num * C.tden)) = D at hrun
    cases hEq : SharpCheck.findEnd C num den ts.length sp 128 (Nat.max D (2 * ts.length + 1)) with
    | none => rw [hEq] at hrun; exact hrun rfl
    | some E =>
      rw [hEq] at hrun
      dsimp only at hrun
      obtain ⟨hfE, hEB, hE0⟩ := SharpCheck.findEnd_spec _ _ _ hEq
      have hDE : D ≤ E := le_trans (Nat.le_max_left _ _) hE0
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      set PE := Nat.min (C.B - 1) (8 * E) with hPE
      have hPEB : PE < C.B := by
        have := B_pos C; rw [hPE]; exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
      have hEPE : E ≤ PE := by rw [hPE]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
      set cs := SharpCheck.sortCands (FeCheck.successors ts D PE (C.v - sp)) with hcs
      rw [SharpCheck.body] at hrun

      have hcut : ∀ n, D ≤ n → n < C.B → (∀ p ∈ X, H < p → n < p) →
          (SharpCheck.attachCut C num den sp (ts.map (fun t => SharpCheck.parentsOf t cs)) PE n ||
            SharpCheck.forcesNext C num den ts.length sp n) = true → False := by
        intro n hDn hnB hmiss hc
        have hI' := inv_shift ⟨hden, hw, hnd, hts, hsp⟩ (hHD.trans hDn) hmiss
        rcases Bool.or_eq_true_iff.mp hc with ha | hf
        · exact cut.attach num den ts n sp D PE hI' hDn hnB hPEB ha
        · exact cut.forces num den ts n sp hI' hnB hf
      by_cases hex : ∃ p ∈ X, H < p ∧ p ≤ E
      ·
        have hne : (X.filter (fun x => H < x)).Nonempty :=
          let ⟨p, hp, hHp, _⟩ := hex; ⟨p, Finset.mem_filter.mpr ⟨hp, hHp⟩⟩
        obtain ⟨p, hpdef⟩ : ∃ p, p = (X.filter (fun x => H < x)).min' hne := ⟨_, rfl⟩
        have hpmem : p ∈ X.filter (fun x => H < x) := hpdef ▸ Finset.min'_mem _ hne
        have hpmin : ∀ x ∈ X, H < x → p ≤ x := fun x hx hHx =>
          hpdef ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hHx⟩)
        obtain ⟨hpX, hHp⟩ := Finset.mem_filter.mp hpmem
        have hpE : p ≤ E := let ⟨r, hr, hHr, hrE⟩ := hex; (hpmin r hr hHr).trans hrE
        have hpK : p ∉ K := fun h => by have := (Finset.mem_filter.mp h).2; omega
        have hlt : ∀ t ∈ K, t < p := fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
        have hmin' : ∀ t ∈ X \ K, p ≤ t := fun t ht => by
          obtain ⟨htX, htK⟩ := Finset.mem_sdiff.mp ht
          exact hpmin t htX (by
            by_contra h
            exact htK (Finset.mem_filter.mpr ⟨htX, by omega⟩))

        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (C.tnum * den - num * C.tden) ≤ num * C.tden :=
            (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hle2 : num * C.tden ≤ C.tnum * den := by omega
          have hmq : (p : ℚ) * (3 ^ C.v * den - num * 2 ^ C.s) ≤ num * 2 ^ C.s := by
            have : ((p * (C.tnum * den - num * C.tden) : ℕ) : ℚ) ≤ ((num * C.tden : ℕ) : ℚ) := by
              exact_mod_cast hmul
            simp only [Cfg.tnum, Cfg.tden] at this hle2
            push_cast [Nat.cast_sub hle2] at this
            linarith
          have hins := weight_mono' (Finset.insert_subset hpX hKX)
          rw [weight_insert' hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hge : (3 : ℚ) ^ C.v / 2 ^ C.s ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by field_simp,
              div_le_div_iff₀ h2s (by positivity)]
            nlinarith
          linarith

        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX (Finset.mem_sdiff.mpr ⟨hpX, hpK⟩) hmin'
        set w := (p + 1).factorization 3 with hwdef
        have hpB : p < C.B := lt_of_le_of_lt hpE hEB
        have hcap : sp + w + 1 ≤ C.v := by
          have hsub : insert p K ⊆ X := Finset.insert_subset hpX hKX
          have hle := (Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub).trans
            c.budget
          rw [Finset.sum_insert hpK] at hle
          rw [hsp]
          unfold spent
          omega
        have hpo := c.prime p hpX
        have hkeep := FeCheck.keep_of_prime hpo.1 hpo.2 (c.excl p hpX)
        have hUts : U ⊆ ts.toFinset := by rw [hts]; exact hU
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have h := List.mem_toFinset.mpr ht
          rw [hts] at h
          exact (c.prime t (hKX (Finset.mem_filter.mp h).1)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := FeCheck.successors_mem hnd hpos hUts hj hshift hpD
          (hpE.trans hEPE) (show w < C.v - sp by omega) hkeep
        have hgc : (p, g, w) ∈ cs := SharpCheck.mem_sortCands.mpr hg
        rcases SharpCheck.loop_spec cs 1 (SharpCheck.sorted_sortCands _) hrun (p, g, w) hgc with
          ⟨y, hy, hyp, hyc⟩ | hchild
        ·
          have hyD : D < y.1 := FeCheck.successors_gt (SharpCheck.mem_sortCands.mp hy)
          rcases hyc with hyE | hyc
          · simp only at hyp; omega
          · exact hcut (y.1 - 1) (by omega) (by simp only at hyp; omega)
              (fun q hq hHq => by have := hpmin q hq hHq; simp only at hyp; omega) hyc
        ·
          have hK' : X.filter (· ≤ p) = insert p K := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
            constructor
            · rintro ⟨hxX, hxp⟩
              by_cases hxH : x ≤ H
              · exact Or.inr ⟨hxX, hxH⟩
              · left; have := hpmin x hxX (by omega); omega
            · rintro (rfl | ⟨hxX, hxH⟩)
              · exact ⟨hpX, le_rfl⟩
              · exact ⟨hxX, by omega⟩
          refine ih _ _ _ _ _ hchild ⟨Nat.mul_pos hden (by omega), ?_, ?_, ?_, ?_⟩
          · simp only
            rw [hK', weight_insert' hpK, ← hw]
            have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
            push_cast
            field_simp
          · simp only [update]
            refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
            intro hm
            have h := List.mem_toFinset.mpr (List.mem_of_mem_filter hm)
            rw [hts] at h
            exact hpK (Finset.mem_filter.mp h).1
          · simp only
            rw [hK']
            have ht := tops_insert c.prime hKX hpX hpK hlt hU hshift
            change tops (insert p K) = _ at ht
            rw [ht]
            ext t
            have hm : t ∈ ts ↔ t ∈ tops K := by
              rw [← List.mem_toFinset, hts]
            simp only [update, List.toFinset_cons, List.toFinset_filter, Finset.mem_insert,
              Finset.mem_filter, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, hgU, hm]
          · simp only
            rw [hK']
            unfold spent at hsp ⊢
            rw [Finset.sum_insert hpK]
            omega
      ·
        push Not at hex
        exact hcut E hDE hEB (fun q hq hHq => hex q hq hHq) (by rw [hfE, Bool.or_true])

theorem root_inv {s v B : ℕ} {X : Finset ℕ} (c : Data s v B X) : Inv X 1 1 [] 4 0 := by
  have hK : X.filter (· ≤ 4) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx
    have hp := c.prime x hx
    have h4 : x ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
    omega
  refine ⟨by norm_num, ?_, List.nodup_nil, ?_, ?_⟩
  · rw [hK, weight, Finset.prod_empty]; norm_num
  · rw [hK]; rfl
  · rw [hK]; rfl

def Refuted (C : Cfg) (st : TernaryCheck.State) : Prop :=
  ∀ X : Finset ℕ, Data C.s C.v C.B X → CutOK C X →
    Inv X st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

theorem refuted_of_run {C : Cfg} (hv : 1 ≤ C.v) {fr : SharpCheck.Frontier}
    (hfr : ∀ st ∈ fr, Refuted C st) {st : TernaryCheck.State}
    (h : FeCheck.run C fr 96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Refuted C st :=
  fun X c cut hI => run_sound c hv cut fr (fun st' hs => hfr st' hs X c cut) 96 _ _ _ _ _ h hI

theorem false_of_refuted {C : Cfg} (hcut : ∀ X, Data C.s C.v C.B X → CutOK C X)
    (h : Refuted C FeCheck.rootState) {X : Finset ℕ} (c : Data C.s C.v C.B X) : False :=
  h X c (hcut X c) (root_inv c)

end FeCert

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
end BalanceProfile

namespace BalanceProfile

open TernaryPaths
open TernarySupport (tops spent)
open SharpCheck (parentsOf bestAt sortCands attachSum)
open TernaryCheck (Cand)
private theorem ble_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · simp [h, Nat.ble_eq_true_of_le h]
  · simpa [h] using TernaryCheck.ble_false h

theorem mem_parentsOf {q t j : ℕ} {g : List ℕ} {cs : List Cand}
    (hm : (q,g,j) ∈ cs) (ht : g.max? = some t) : q ∈ parentsOf t cs := by
  exact List.mem_filterMap.mpr ⟨(q,g,j), hm, by simp [ht]⟩

theorem pairwise_parentsOf (t : ℕ) {cs : List Cand}
    (hs : cs.Pairwise (fun a b => a.1 ≤ b.1)) : (parentsOf t cs).Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp [parentsOf]
  | cons a cs ih =>
    obtain ⟨ha, hcs⟩ := List.pairwise_cons.mp hs
    by_cases h : (a.2.1.max? == some t) = true
    · simp only [parentsOf, List.filterMap_cons, h, cond_true, List.pairwise_cons]
      refine ⟨?_, ih hcs⟩
      intro z hz
      obtain ⟨b, hb, hval⟩ := List.mem_filterMap.mp hz
      cases hbval : (b.2.1.max? == some t) <;>
        simp only [hbval, cond_true, cond_false, reduceCtorEq, Option.some.injEq] at hval
      exact hval ▸ ha b hb
    · simpa [parentsOf, h] using ih hcs

theorem bestAt_ge_start (P : ℕ) (pm : ℕ → ℕ) (n : ℕ) (rs : List ℕ) (b : ℕ) :
    b ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : x ≤ n
    · simpa [bestAt,ble_decide,h] using ih b
    · by_cases hc : SharpCheck.cdiv (2*P) (x+1) ≤ b
      · simp [bestAt,ble_decide,h,hc]
      · simpa [bestAt,ble_decide,h,hc] using (le_max_left b (pm x)).trans (ih _)

theorem bestAt_covers {X : Finset ℕ} (c : Support X) {P n q : ℕ} {pm : ℕ → ℕ}
    (hq : q ∈ X) (hn : n < q) (hw : (P:ℚ) * mass X q ≤ pm q) (rs : List ℕ)
    (hs : rs.Pairwise (· ≤ ·)) (hm : q ∈ rs) (b : ℕ) :
    (P:ℚ) * mass X q ≤ bestAt P pm n rs b := by
  induction rs generalizing b with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hr, hsorted⟩ := List.pairwise_cons.mp hs
    by_cases h : r ≤ n
    · have htail : q ∈ rs := (List.mem_cons.mp hm).resolve_left (by omega)
      simpa [bestAt,ble_decide,h] using ih hsorted htail b
    · by_cases hc : SharpCheck.cdiv (2*P) (r+1) ≤ b
      · have hrq : r ≤ q := by
          rcases List.mem_cons.mp hm with rfl | hmem
          · rfl
          · exact hr _ hmem
        have he : r-1 < q := by omega
        have hb := mass_le_free (P := P) c hq he
        have hden : r-1+2 = r+1 := by omega
        rw [hden] at hb
        simpa [bestAt,ble_decide,h,hc] using hb.trans (by exact_mod_cast hc : (TernaryPaths.cdiv (2*P) (r+1) : ℚ) ≤ b)
      · simp only [bestAt, ble_decide, h, hc, decide_false, cond_false]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hw.trans (by exact_mod_cast (le_max_right b (pm q)).trans (bestAt_ge_start ..))
        · exact ih hsorted hm _

theorem attachSum_eq (P : ℕ) (pm : ℕ → ℕ) (E n : ℕ) (cs : List Cand) {ts : List ℕ}
    (hd : ts.Nodup) :
    attachSum P pm E n (ts.map (fun t => parentsOf t cs)) =
    ∑ t ∈ ts.toFinset, bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) := by
  induction ts with
  | nil => simp [attachSum]
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hd
    simpa [attachSum, ht] using congrArg
      (fun a => bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2*P) (E+2)) + a) (ih hts)

end BalanceProfile

namespace BalanceProfile

open TernarySupport (weight tops)
open TernaryPaths
open SharpCheck (Cfg)
end BalanceProfile

namespace TernaryCheck

end TernaryCheck

namespace TernaryCert
open TernaryData

end TernaryCert

namespace BalanceProfile

open TernaryPaths
open TernarySupport (spent)
open SharpCheck (Cfg)
end BalanceProfile

open scoped BigOperators

namespace FeCert

open TernaryPaths
open TernarySupport (weight tops spent)
open SharpCheck (Cfg parentsOf bestAt sortCands attachSum)
theorem bottom_cost_le {X : Finset ℕ} {v n q : ℕ} (hv : 1 ≤ v) (hbudget : spent X ≤ v - 1)
    (hq : q ∈ bottoms X n) : spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 1 ≤ v := by
  classical
  obtain ⟨hqX, hnq, -⟩ := mem_bottoms hq
  have hnot : q ∉ X.filter (· ≤ n) := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hsub : insert q (X.filter (· ≤ n)) ⊆ X :=
    Finset.insert_subset hqX (Finset.filter_subset _ _)
  have h := Finset.sum_le_sum_of_subset (f := fun r => (r+1).factorization 3) hsub
  rw [Finset.sum_insert hnot] at h
  unfold spent at hbudget ⊢
  omega

section Leaves
variable {X : Finset ℕ}

theorem leaf_sum_le (c : Support X) {v B n P : ℕ} (hv : 1 ≤ v)
    (hbudget : spent X ≤ v - 1) (_hn : n ≤ B)
    {w : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ w q) {items : List (ℕ × ℕ)}
    (hcov : ∀ q ∈ X, n < q → q ≤ B → bigChild q = 0 →
      spent (X.filter (· ≤ n)) + (q+1).factorization 3 + 1 ≤ v →
      (q, (q+1).factorization 3) ∈ items) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((knapBest w (v - 1 - spent (X.filter (· ≤ n))) items +
        beyond P B (v - 1 - spent (X.filter (· ≤ n))) : ℕ) : ℚ) := by
  classical
  set K := X.filter (· ≤ n) with hKdef
  set Lf := (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0)
  set S := Lf.filter (· ≤ B)
  set G := Lf.filter (fun q => ¬ q ≤ B)
  have hLf {q} (hq : q ∈ Lf) : q ∈ bottoms X n ∧ bigChild q = 0 := by
    obtain ⟨hb, h0⟩ := Finset.mem_filter.mp hq
    exact ⟨hb, by simpa using h0⟩
  have hS {q} (hq : q ∈ S) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ q ≤ B := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, hB⟩
  have hG {q} (hq : q ∈ G) : q ∈ bottoms X n ∧ bigChild q = 0 ∧ B < q := by
    obtain ⟨hl, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hLf hl).1, (hLf hl).2, by omega⟩
  have hdisj {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ bottoms X n) : Disjoint K F :=
    Finset.disjoint_left.mpr (fun q hqK hqF => by
      have := (mem_bottoms (hF q hqF)).2.1
      have := (Finset.mem_filter.mp hqK).2
      omega)

  have hSsum : ∑ q ∈ S, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ S ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hS h).1).1
    have h1 : spent (K ∪ S) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hS hq).1))
    omega
  have hknap : ∑ q ∈ S, w q ≤ knapBest w (v - 1 - spent K) items :=
    sum_le_knapBest (cost := fun q => (q+1).factorization 3)
      (fun q hq => hcov q (mem_bottoms (hS hq).1).1 (mem_bottoms (hS hq).1).2.1 (hS hq).2.2
        (hS hq).2.1 (bottom_cost_le hv hbudget (hS hq).1)) hSsum
  have hSq : (P:ℚ) * ∑ q ∈ S, mass X q ≤ (knapBest w (v - 1 - spent K) items : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ S, (P:ℚ) * mass X q ≤ ∑ q ∈ S, (w q : ℚ) :=
          Finset.sum_le_sum (fun q hq => hw q (mem_bottoms (hS hq).1).1)
      _ = ((∑ q ∈ S, w q : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := by exact_mod_cast hknap

  have hGsum : ∑ q ∈ G, (q+1).factorization 3 ≤ v - 1 - spent K := by
    have hsub : K ∪ G ⊆ X := by
      intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (mem_bottoms (hG h).1).1
    have h1 : spent (K ∪ G) ≤ spent X := Finset.sum_le_sum_of_subset hsub
    have h2 := spent_union (hdisj (fun q hq => (hG hq).1))
    omega
  have hGm := leaf_mass_le c (N := B) (F := G) (fun q hq => (mem_bottoms (hG hq).1).1)
    (fun q hq => (hG hq).2.1) (fun q hq => (hG hq).2.2) hGsum
  have hGq : (P:ℚ) * ∑ q ∈ G, mass X q ≤ (beyond P B (v - 1 - spent K) : ℚ) := by
    calc (P:ℚ) * ∑ q ∈ G, mass X q ≤ P * (4 * (((v - 1 - spent K : ℕ) : ℚ) + 1) / ((B:ℚ) + 2)) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = ((4 * P * (v - 1 - spent K + 1) : ℕ) : ℚ) / ((B + 2 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := le_cdiv (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not Lf (· ≤ B), mul_add]
  push_cast
  linarith

end Leaves

theorem leafOf_eq {s v bits sp n : ℕ} (hsp : sp ≤ v - 1) (hv : 1 ≤ v) :
    ∃ ℓ' : List (ℕ × ℕ),
      (∀ x ∈ FeCheck.leaves (2^bits) (v - sp), n < x.1 → x ∈ ℓ') ∧
      (FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)).leaf sp n =
        beyond (2^(bits+40)) (2^bits) (v - 1 - sp) +
          knapBest (FeCheck.pmOf bits) (v - 1 - sp) ℓ' := by
  obtain ⟨ℓ', hsub, hval⟩ := SharpLeafSound.leafAt_suffix (FeCheck.pmOf bits) (v - 1 - sp)
    (beyond (2^(bits+40)) (2^bits) (v - 1 - sp)) n (FeCheck.leaves (2^bits) (v - sp))
  refine ⟨ℓ', hsub, ?_⟩
  have htab : (FeCheck.tablesOf v bits).getD sp ([], 0) =
      FeCheck.leafTable v bits (2^(bits+40)) (FeCheck.pmOf bits) sp := by
    unfold FeCheck.tablesOf FeCheck.leafTables
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  show SharpCheck.leafOf (FeCheck.tablesOf v bits) sp n = _
  unfold SharpCheck.leafOf
  rw [htab]
  unfold FeCheck.leafTable
  simp only []
  rw [SharpLeafSound.suffixTab_eq]
  exact hval

theorem leaf_sound {s v bits n sp : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X)
    (hv : 1 ≤ v) (hn : n ≤ 2^bits) (hsp : sp ≤ spent (X.filter (· ≤ n))) :
    ((2^(bits+40) : ℕ) : ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      ((FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)).leaf sp n : ℚ) := by
  classical
  set spK := spent (X.filter (· ≤ n)) with hspK
  have cs : Support X := c.support
  have hK : spK ≤ v - 1 := by
    refine le_trans ?_ c.budget
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hkeep : ∀ y ∈ X, FeCheck.keep y = true := fun y hy =>
    FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  have hw : ∀ q ∈ X, ((2^(bits+40) : ℕ) : ℚ) * mass X q ≤ FeCheck.pmOf bits q := fun q hq =>
    FeCheck.pm_le cs hkeep bits (by have := (c.prime q hq).2; omega)
  obtain ⟨ℓ', hsub, hval⟩ := leafOf_eq (s := s) (bits := bits) (n := n) (show sp ≤ v - 1 by omega) hv
  have hcov : ∀ q ∈ X, n < q → q ≤ 2^bits → bigChild q = 0 →
      spK + (q+1).factorization 3 + 1 ≤ v → (q, (q+1).factorization 3) ∈ ℓ' := by
    intro q hq hnq hqB h0 hcost
    refine hsub _ ?_ hnq
    have hsh := shift_eq cs hq
    rw [odd3_eq_empty h0, Finset.prod_empty, mul_one] at hsh
    have hqo := c.prime q hq
    have h2 : 2 ∣ q + 1 := even_iff_two_dvd.mp ((hqo.1.odd_of_ne_two (by omega)).add_one)
    have ha : 1 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2
    exact FeCheck.mem_leaves ha hsh hqB (hkeep q hq) (by omega)
  have hnode := leaf_sum_le cs hv c.budget hn hw hcov
  have hmono : knapBest (FeCheck.pmOf bits) (v - 1 - spK) ℓ' +
      beyond (2^(bits+40)) (2^bits) (v - 1 - spK) ≤
      beyond (2^(bits+40)) (2^bits) (v - 1 - sp) + knapBest (FeCheck.pmOf bits) (v - 1 - sp) ℓ' := by
    have h1 := SharpLeafSound.knapBest_mono (FeCheck.pmOf bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega) ℓ'
    have h2 := SharpLeafSound.beyond_mono (2^(bits+40)) (2^bits)
      (show v - 1 - spK ≤ v - 1 - sp by omega)
    omega
  rw [hval]
  refine hnode.trans ?_
  exact_mod_cast hmono

private theorem shift_even_cost {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    1 ≤ (q+1).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one))

theorem attach_cover_of_spent_le {s v B D n E q sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) (hsmall : q ≤ E) :
    ∃ g : List ℕ, (q, g, (q+1).factorization 3) ∈
      FeCheck.successors ts D E (v - sp) ∧
      g.max? = some (bigChild q) := by
  classical
  let support : Support X := c.support
  obtain ⟨qx, hnq, _⟩ := mem_bottoms hq
  obtain ⟨hb, hmax, hsub, hshift⟩ := bottom_attach support hq h0
  have cost := bottom_cost_le hv c.budget hq
  have hpos (t : ℕ) (ht : t ∈ ts) : 1 ≤ t := by
    have h := List.mem_toFinset.mpr ht
    rw [hts] at h
    have hxp := (c.prime t (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    omega
  have keep := FeCheck.keep_of_prime (c.prime q qx).1 (c.prime q qx).2 (c.excl q qx)
  obtain ⟨g, hm, hg⟩ := FeCheck.successors_mem hnd hpos (hts.symm ▸ hsub)
    (shift_even_cost (c.prime q qx).1 (c.prime q qx).2) hshift (hD.trans_lt hnq) hsmall
    (by omega : (q+1).factorization 3 < v - sp) keep
  refine ⟨g, hm, List.max?_eq_some_iff.mpr ⟨(hg _).mpr hb, ?_⟩⟩
  exact fun t ht => hmax t ((hg t).mp ht)

theorem sharp_attach_sum {s v B D n E P sp : ℕ} {X : Finset ℕ} (c : Data s v B X)
    (hv : 1 ≤ v) (hn : n ≤ B) (hD : D ≤ n) (hE : E ≤ B)
    (hsp : sp ≤ spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    {pm : ℕ → ℕ} (hw : ∀ q ∈ X, (P:ℚ) * mass X q ≤ pm q) :
    (P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => bigChild q ≠ 0), mass X q ≤
      attachSum P pm E n (ts.map (fun t => parentsOf t
        (sortCands (FeCheck.successors ts D E (v - sp))))) := by
  classical
  let cands := FeCheck.successors ts D E (v - sp)
  let M (t : ℕ) := bestAt P pm n (parentsOf t (sortCands cands)) (SharpCheck.cdiv (2*P) (E+2))
  let support : Support X := c.support
  have hbound (q : ℕ) (hq : q ∈ bottoms X n) (h0 : bigChild q ≠ 0) :
      (P:ℚ) * mass X q ≤ M (bigChild q) := by
    have qx := (mem_bottoms hq).1
    by_cases hsmall : q ≤ E
    · obtain ⟨g, hm, hmax⟩ := attach_cover_of_spent_le c hv hn hD hE hsp hd hts hq h0 hsmall
      apply BalanceProfile.bestAt_covers support qx (mem_bottoms hq).2.1 (hw q qx) _
        (BalanceProfile.pairwise_parentsOf _ (SharpCheck.sorted_sortCands cands))
      exact BalanceProfile.mem_parentsOf (SharpCheck.mem_sortCands.mpr hm) hmax
    · exact (mass_le_free support qx (by omega : E < q)).trans (by
        exact_mod_cast BalanceProfile.bestAt_ge_start P pm n (parentsOf (bigChild q) (sortCands cands))
          (SharpCheck.cdiv (2*P) (E+2)))
  rw [Finset.mul_sum, BalanceProfile.attachSum_eq _ _ _ _ _ hd, hts, Nat.cast_sum]
  exact attach_sum_le support n (f := fun q => (P:ℚ) * mass X q) (M := fun t => (M t : ℚ))
    (fun _ => by positivity) hbound

theorem refute_massCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n m : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hm : (C.P:ℚ) * ∑ q ∈ bottoms X n, mass X q ≤ m)
    (hcut : SharpCheck.massCut C num den m = true) : False := by
  simp only [SharpCheck.massCut, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨hmP, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  have hmlt : (m:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hmP)
  apply refute_additive (n := n) c.support c.window.1
    ((le_div_iff₀ hP).mpr (by linarith only [hm])) hmlt
  have hiq : (num:ℚ) * C.P * ((2:ℚ)^C.s * ((2:ℚ)^C.bits+1)) <
      (den:ℚ) * ((3:ℚ)^C.v * (2:ℚ)^C.bits) * ((C.P:ℚ)-m) := by
    unfold Cfg.lden Cfg.lnum at hi
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hmP.le] using
      (Nat.cast_lt (α := ℚ)).mpr hi
  rw [← hw]
  unfold BalanceProfile.target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_forcesNext {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den n t sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (ht : t = (tops (X.filter (· ≤ n))).card)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n) (hcut : SharpCheck.forcesNext C num den t sp n = true) : False := by
  simp only [SharpCheck.forcesNext, Bool.and_eq_true, Nat.blt_eq] at hcut
  obtain ⟨⟨htn, hlP⟩, hi⟩ := hcut
  have hP : (0:ℚ) < C.P := by exact_mod_cast (show 0 < C.P by omega)
  have hn : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : (0:ℚ) < den := by exact_mod_cast hd
  let support : Support X := c.support
  have hatt := attach_sum_le support n (f := mass X) (M := fun _ => 2 / (n:ℚ))
    (fun _ => by positivity) (fun q hq _ => by
      obtain ⟨hqx, hnq, _⟩ := mem_bottoms hq
      apply (mass_le_two support q (by omega)).trans
      apply div_le_div_of_nonneg_left (by norm_num) hn
      exact_mod_cast (show n ≤ q+1 by omega))
  simp only [Finset.sum_const, nsmul_eq_mul, ← ht] at hatt
  have hA : (t:ℚ) * (2/n) < 1 := by
    rw [mul_div_assoc', div_lt_one hn]
    exact_mod_cast (show t * 2 < n by omega)
  have hL : (C.leaf sp n:ℚ) / C.P < 1 := (div_lt_one hP).mpr (by exact_mod_cast hlP)
  apply refute_split support c.window.1 hatt hA
    ((le_div_iff₀ hP).mpr (by linarith only [hleaf])) hL
  unfold Cfg.lden Cfg.lnum at hi
  have hiq := (Nat.cast_lt (α := ℚ)).mpr hi
  push_cast [Nat.cast_sub htn.le, Nat.cast_sub hlP.le] at hiq
  rw [← hw]
  unfold BalanceProfile.target Cfg.B
  push_cast
  field_simp
  nlinarith only [hiq]

theorem refute_attachCut {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X)
    {num den D n E sp : ℕ} (hd : 0 < den) (hw : (num:ℚ)/den = weight (X.filter (· ≤ n)))
    (hv : 1 ≤ C.v) (hn : n ≤ C.B) (hD : D ≤ n) (hE : E ≤ C.B)
    (hsp : sp ≤ TernarySupport.spent (X.filter (· ≤ n)))
    {ts : List ℕ} (hnd : ts.Nodup) (hts : ts.toFinset = tops (X.filter (· ≤ n)))
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hleaf : (C.P:ℚ) * ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf sp n)
    (hcut : SharpCheck.attachCut C num den sp
      (ts.map (fun t => SharpCheck.parentsOf t (SharpCheck.sortCands
        (FeCheck.successors ts D E (C.v - sp)))))
      E n = true) : False := by
  apply refute_massCut c hd hw _ hcut
  have ha := sharp_attach_sum c hv hn hD hE hsp hnd hts hpm
  rw [← Finset.sum_filter_add_sum_filter_not (bottoms X n) (fun q => bigChild q ≠ 0), mul_add]
  push_cast
  linarith only [ha, hleaf]

theorem cutOK_of_bounds {C : Cfg} {X : Finset ℕ} (c : Data C.s C.v C.B X) (hv : 1 ≤ C.v)
    (hpm : ∀ q ∈ X, (C.P:ℚ) * mass X q ≤ C.pm q)
    (hL : ∀ n < C.B, (C.P:ℚ) *
      ∑ q ∈ (bottoms X n).filter (fun q => ¬ bigChild q ≠ 0), mass X q ≤
      C.leaf (spent (X.filter (· ≤ n))) n) : CutOK C X := by
  constructor
  · intro num den ts n sp hi hn hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    apply refute_forcesNext c hd hw _ (hL n hn) hcut
    rw [← ht, List.toFinset_card_of_nodup hnd]
  · intro num den ts n sp D E hi hD hn hE hcut
    obtain ⟨hd, hw, hnd, ht, rfl⟩ := hi
    exact refute_attachCut c hd hw hv hn.le hD hE.le le_rfl hnd ht hpm (hL n hn) hcut

abbrev oddCfg (s v bits : ℕ) : Cfg := FeCheck.cfgOf s v bits (FeCheck.tablesOf v bits)

theorem odd_cuts {s v bits : ℕ} {X : Finset ℕ} (c : Data s v (2^bits) X) (hv : 1 ≤ v) :
    CutOK (oddCfg s v bits) X := by
  refine cutOK_of_bounds c hv (fun q hq => ?_) (fun _ hn => leaf_sound c hv hn.le le_rfl)
  apply FeCheck.pm_le (X := X) c.support
  · intro y hy
    exact FeCheck.keep_of_prime (c.prime y hy).1 (c.prime y hy).2 (c.excl y hy)
  · have := (c.prime q hq).2
    omega

theorem false_of_odd {s v bits : ℕ} (hv : 1 ≤ v)
    (hr : Refuted (oddCfg s v bits) FeCheck.rootState) {X : Finset ℕ}
    (c : Data s v (2^bits) X) : False :=
  false_of_refuted (C := oddCfg s v bits) (fun _ c => odd_cuts c hv) hr c

end FeCert

namespace FeFast

abbrev Cand := Nat × List Nat × Nat

abbrev State := Nat × Nat × List Nat × Nat × Nat

universe u

noncomputable section

abbrev sel {α : Sort u} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 23) false (sel (Nat.beq r 137) false (sel (Nat.beq r 547) false true))

def keepF (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 547 r) true (notExcl r))
      (FePrimeScreen.test r (fermatF 2 r) (fermatF 2 r && fermatF 3 r && fermatF 5 r && fermatF 7 r))
      false)
    false

def keepLit (r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => sel (keepF (Nat.succ n)) true false) r

def cdivF (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add a b) 1) b

def maxF (a b : Nat) : Nat := sel (Nat.ble a b) b a

def minF (a b : Nat) : Nat := sel (Nat.ble a b) a b

def scanF (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => maxF acc (cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      sel (Nat.ble (cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (sel (keepLit (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

def pathMassF (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => cdivF (Nat.add P (Nat.mul r (scanF P L r ih L 0))) (Nat.add r 1))
    d

def pmLit (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF P 4 3 0)
    (fun k _ => Nat.add (pathMassF P 4 3 (Nat.succ k)) 0) r

def leafAtF (ents : List (Nat × Nat)) (last n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) last (fun e _ ih => sel (Nat.ble e.1 n) ih e.2) ents

def getTab (tabs : List (List (Nat × Nat) × Nat)) (sp : Nat) : List (Nat × Nat) × Nat :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) × Nat) (fun _ => ([], 0))
    (fun x _ ih k => Nat.rec (motive := fun _ => List (Nat × Nat) × Nat) x (fun k' _ => ih k') k)
    tabs sp

def leafF (tabs : List (List (Nat × Nat) × Nat)) (sp n : Nat) : Nat :=
  (fun t => leafAtF t.1 t.2 n) (getTab tabs sp)

def emitW (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → List Cand → List Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      sel (Nat.blt (Nat.add N 1) w) acc
        (sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (sel (keepLit (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

def jump (D w : Nat) : Nat := Nat.mul w (Nat.pow 2 (Nat.log2 (Nat.div (Nat.add D 1) w)))

def emitV (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW D N g e (Nat.add N 2) (jump D (Nat.mul 2 m)) acc)))
    f

def subsets (D N b : Nat) (ts : List Nat) : Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

def successors (ts : List Nat) (D N b : Nat) : List Cand :=
  subsets D N b ts 1 [] (emitV D N [] b 0 1 [])

def insCand (x : Cand) (l : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [x]
    (fun y ys ih => sel (Nat.ble x.1 y.1) (x :: y :: ys) (y :: ih)) l

def sortCands (cs : List Cand) : List Cand :=
  List.rec (motive := fun _ => List Cand) [] (fun x _ ih => insCand x ih) cs

def foldMax (a : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun x _ ih acc => ih (maxF acc x)) l a

def isMax (t : Nat) (g : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a as _ => Nat.beq (foldMax a as) t) g

def parentsOf (t : Nat) (cs : List Cand) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun c _ ih => sel (isMax t c.2.1) (c.1 :: ih) ih) cs

def bestAt (P : Nat) (pm : Nat → Nat) (n : Nat) (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun best => best)
    (fun r _ ih best =>
      sel (Nat.ble r n) (ih best)
        (sel (Nat.ble (cdivF (Nat.mul 2 P) (Nat.add r 1)) best) best (ih (maxF best (pm r)))))
    rs

def attachSum (P : Nat) (pm : Nat → Nat) (PE n : Nat) (cs : List Cand) (tops : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun t _ ih => Nat.add (bestAt P pm n (parentsOf t cs) (cdivF (Nat.mul 2 P) (Nat.add PE 2))) ih)
    tops

structure K where
  P : Nat
  B : Nat
  tnum : Nat
  tden : Nat
  lnum : Nat
  lden : Nat
  v : Nat

def forcesNext (k : K) (leaf : Nat → Nat → Nat) (num den t sp n : Nat) : Bool :=
  sel (Nat.blt (Nat.mul 2 t) n)
    (sel (Nat.blt (leaf sp n) k.P)
      (Nat.blt (Nat.mul (Nat.mul (Nat.mul num n) k.P) k.lden)
        (Nat.mul (Nat.mul (Nat.mul den k.lnum) (Nat.sub n (Nat.mul 2 t))) (Nat.sub k.P (leaf sp n))))
      false)
    false

def massCut (k : K) (num den m : Nat) : Bool :=
  sel (Nat.blt m k.P)
    (Nat.blt (Nat.mul (Nat.mul num k.P) k.lden) (Nat.mul (Nat.mul den k.lnum) (Nat.sub k.P m)))
    false

def findEnd (k : K) (leaf : Nat → Nat → Nat) (num den t sp f : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun _ ih E => sel (Nat.ble k.B E) none
      (sel (forcesNext k leaf num den t sp E) (some E) (ih (Nat.mul 2 E))))
    f

def memNat (g : List Nat) (t : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (Nat.beq x t) true ih) g

def lenL (ts : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) ts

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: List.rec (motive := fun _ => List Nat) [] (fun t _ ih => sel (memNat g t) ih (t :: ih)) tops

def eqList (a b : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => sel (Nat.beq x y) (ih ys) false) b)
    a b

def eqState (a b : State) : Bool :=
  sel (Nat.beq a.1 b.1)
    (sel (Nat.beq a.2.1 b.2.1)
      (sel (Nat.beq a.2.2.2.1 b.2.2.2.1)
        (sel (Nat.beq a.2.2.2.2 b.2.2.2.2) (eqList a.2.2.1 b.2.2.1) false) false) false) false

def memState (fr : List State) (st : State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => sel (eqState x st) true ih) fr

def bind0 (c : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun c' _ => k (Nat.succ c')) c

def loop (E : Nat) (cut : Nat → Bool) (rec : Nat → Nat → List Nat → Nat → Nat → Nat)
    (num den sp : Nat) (tops : List Nat) (cs : List Cand) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      sel (sel (Nat.blt E c.1) true (cut (Nat.sub c.1 1))) acc
        (bind0 (rec (Nat.mul num (Nat.add c.1 1)) (Nat.mul den c.1) (update tops c.2.1 c.1) c.1
            (Nat.add sp c.2.2))
          (fun n => ih (Nat.add acc n))))
    cs

def body (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den sp : Nat) (tops : List Nat) (E : Nat)
    (cs : List Cand) : Nat :=
  (fun PE t => loop E
      (fun n => sel (massCut k num den (Nat.add (leaf sp n) (attachSum k.P pm PE n cs tops))) true
        (forcesNext k leaf num den t sp n))
      rec num den sp tops cs 1)
    (minF (Nat.sub k.B 1) (Nat.mul 8 E)) (lenL tops)

def node (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  sel (memState fr (num, den, tops, H, sp)) 1
    (sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => body k pm leaf rec num den sp tops E
              (sortCands (successors tops D (minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub k.v sp))))
            (findEnd k leaf num den t sp 128 (maxF D (Nat.add (Nat.mul 2 t) 1))))
          (maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (lenL tops))))

def run (k : K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node k pm leaf fr ih) f

def kOf (s v bits : Nat) : K :=
  { P := Nat.pow 2 (Nat.add bits 40), B := Nat.pow 2 bits, tnum := Nat.pow 3 v,
    tden := Nat.pow 2 s, lnum := Nat.mul (Nat.pow 3 v) (Nat.pow 2 bits),
    lden := Nat.mul (Nat.pow 2 s) (Nat.add (Nat.pow 2 bits) 1), v := v }

def runOf (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run (kOf s v bits) (pmLit (Nat.pow 2 (Nat.add bits 40))) (leafF tabs) fr 96 num den tops H sp

end

end FeFast

namespace FeFast

open TernaryCheck (ble_iff blt_iff ble_false blt_false)
theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = cond c t e := by cases c <;> rfl

theorem sel_cond {α : Sort _} (c : Bool) (t e : α) : sel c t e = cond c t e := by cases c <;> rfl

theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    show Bool.rec (motive := fun _ => ℕ)
      ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m) (1 % m) (Nat.beq e 0) = _
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [TernaryCheck.beq_false (by omega)]
      show (powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m = _
      rw [ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModF_eq (b e m : ℕ) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m _ _ (Nat.lt_succ_self e)

theorem fermatF_eq (b r : ℕ) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  rw [powModF_eq]
  cases Nat.beq r b <;> rfl

theorem notExcl_eq (r : ℕ) : notExcl r = !FeCheck.excl.contains r := by
  unfold notExcl
  by_cases h23 : r = 23
  · subst h23; rfl
  by_cases h137 : r = 137
  · subst h137; rfl
  by_cases h547 : r = 547
  · subst h547; rfl
  rw [TernaryCheck.beq_false h23, TernaryCheck.beq_false h137, TernaryCheck.beq_false h547]
  simp [FeCheck.excl, h23, h137, h547]

theorem keepF_eq (r : ℕ) : keepF r = FeCheck.keep r := by
  unfold keepF FeCheck.keep
  simp only [fermatF_eq, notExcl_eq]
  cases Nat.blt 3 r <;> cases Nat.blt 547 r <;> cases FeCheck.excl.contains r <;> rfl

theorem keepLit_eq (r : ℕ) : keepLit r = FeCheck.keep r := by
  cases r with
  | zero => rfl
  | succ n =>
    show Bool.rec (motive := fun _ => Bool) false true (keepF (n + 1)) = _
    rw [keepF_eq]
    cases FeCheck.keep (n + 1) <;> rfl

theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
  unfold maxF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (max_eq_right h).symm
  · rw [ble_false h]; show a = max a b; exact (max_eq_left (by omega)).symm

theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF sel
  by_cases h : a ≤ b
  · rw [ble_iff.mpr h]; exact (min_eq_left h).symm
  · rw [ble_false h]; show b = min a b; exact (min_eq_right (by omega)).symm

theorem natMax_eq (a b : ℕ) : Nat.max a b = max a b := rfl
theorem natMin_eq (a b : ℕ) : Nat.min a b = min a b := rfl

theorem scanF_eq (P L r : ℕ) {f f' : ℕ → ℕ} (hf : ∀ x, f x = f' x) :
    ∀ n acc, scanF P L r f n acc = SharpCheck.scan P L r FeCheck.keep f' n acc := by
  intro n
  induction n with
  | zero =>
    intro acc
    rw [SharpCheck.scan]
    show maxF acc (cdivF P ((L + 1) * r)) = _
    rw [maxF_eq]; rfl
  | succ n ih =>
    intro acc
    rw [SharpCheck.scan]
    show Bool.rec (motive := fun _ => ℕ)
      (scanF P L r f n (Bool.rec (motive := fun _ => ℕ) acc
        (maxF acc (f (2 * r * (L - n) - 1))) (keepLit (2 * r * (L - n) - 1))))
      acc (Nat.ble (SharpCheck.cdiv P (r * (L - n))) acc) = _
    by_cases h : SharpCheck.cdiv P (r * (L - n)) ≤ acc
    · rw [if_pos h, ble_iff.mpr h]
    · rw [if_neg h, ble_false h]
      show scanF P L r f n _ = _
      rw [ih, keepLit_eq, maxF_eq, hf, sel_eq]
      cases FeCheck.keep (2 * r * (L - n) - 1) <;> rfl

theorem pathMassF_eq (P L : ℕ) : ∀ d r, pathMassF P L d r =
    SharpCheck.pathMass P L FeCheck.keep d r := by
  intro d
  induction d with
  | zero => intro r; rw [SharpCheck.pathMass]; rfl
  | succ d ih =>
    intro r
    rw [SharpCheck.pathMass]
    show cdivF (P + r * scanF P L r (pathMassF P L d) L 0) (r + 1) = _
    rw [scanF_eq P L r ih]
    rfl

theorem pmLit_eq (P r : ℕ) : pmLit P r = SharpCheck.pathMass P 4 FeCheck.keep 3 r := by
  rw [← pathMassF_eq]
  cases r <;> rfl

theorem leafAtF_eq (last n : ℕ) : ∀ ents, leafAtF ents last n = SharpCheck.leafAt ents last n := by
  intro ents
  induction ents with
  | nil => rw [SharpCheck.leafAt]; rfl
  | cons e rest ih =>
    obtain ⟨r, m⟩ := e
    rw [SharpCheck.leafAt]
    show Bool.rec (motive := fun _ => ℕ) m (leafAtF rest last n) (Nat.ble r n) = _
    rw [sel_eq, ih]

theorem getTab_eq : ∀ (tabs : List (List (ℕ × ℕ) × ℕ)) (sp : ℕ),
    getTab tabs sp = tabs.getD sp ([], 0) := by
  intro tabs
  induction tabs with
  | nil => intro sp; simp [getTab]
  | cons x xs ih =>
    intro sp
    cases sp with
    | zero => rfl
    | succ k =>
      show getTab xs k = _
      rw [ih]; simp

theorem leafF_eq (tabs : List (List (ℕ × ℕ) × ℕ)) (sp n : ℕ) :
    leafF tabs sp n = SharpCheck.leafOf tabs sp n := by
  show leafAtF (getTab tabs sp).1 (getTab tabs sp).2 n = _
  rw [getTab_eq, leafAtF_eq]
  rfl

theorem emitW_eq (D N : ℕ) (g : List ℕ) (e : ℕ) : ∀ f w acc,
    emitW D N g e f w acc = FeCheck.emitW D N g e f w acc := by
  intro f
  induction f with
  | zero => intro w acc; rw [FeCheck.emitW]; rfl
  | succ f ih =>
    intro w acc
    rw [FeCheck.emitW]
    show Bool.rec (motive := fun _ => List Cand)
      (Bool.rec (motive := fun _ => List Cand)
        (emitW D N g e f (2 * w) (Bool.rec (motive := fun _ => List Cand) acc
          ((w - 1, g, e) :: acc) (keepLit (w - 1))))
        (emitW D N g e f (2 * w) acc) (Nat.ble w (D + 1)))
      acc (Nat.blt (N + 1) w) = _
    simp only [ih, keepLit_eq, sel_eq]

theorem emitV_eq (D N : ℕ) (g : List ℕ) : ∀ f e m acc,
    emitV D N g f e m acc = FeCheck.emitV D N g f e m acc := by
  intro f
  induction f with
  | zero => intro e m acc; rw [FeCheck.emitV]; rfl
  | succ f ih =>
    intro e m acc
    rw [FeCheck.emitV]
    show Bool.rec (motive := fun _ => List Cand)
      (emitV D N g f (e + 1) (3 * m) (emitW D N g e (N + 2) (TernaryCheck.jump D (2 * m)) acc))
      acc (Nat.blt (N + 1) (2 * m)) = _
    simp only [ih, emitW_eq, sel_eq]

theorem subsets_eq (D N b : ℕ) : ∀ (ts : List ℕ) m g acc,
    subsets D N b ts m g acc = FeCheck.subsets D N b ts m g acc := by
  intro ts
  induction ts with
  | nil => intro m g acc; rw [FeCheck.subsets]; rfl
  | cons t rest ih =>
    intro m g acc
    rw [FeCheck.subsets]
    show subsets D N b rest m g (Bool.rec (motive := fun _ => List Cand)
      (subsets D N b rest (m * t) (t :: g) (emitV D N (t :: g) b 0 (m * t) acc))
      acc (Nat.blt (N + 1) (2 * (m * t)))) = _
    simp only [ih, emitV_eq, sel_eq]

theorem successors_eq (ts : List ℕ) (D N b : ℕ) :
    successors ts D N b = FeCheck.successors ts D N b := by
  unfold successors FeCheck.successors
  rw [subsets_eq, emitV_eq]

theorem insCand_eq (x : Cand) : ∀ l, insCand x l = SharpCheck.insCand x l := by
  intro l
  induction l with
  | nil => rw [SharpCheck.insCand]; rfl
  | cons y ys ih =>
    rw [SharpCheck.insCand]
    show Bool.rec (motive := fun _ => List Cand) (y :: insCand x ys) (x :: y :: ys)
      (Nat.ble x.1 y.1) = _
    rw [sel_eq, ih]

theorem sortCands_eq : ∀ cs, sortCands cs = SharpCheck.sortCands cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    show insCand x (sortCands cs) = _
    rw [ih, insCand_eq]
    rfl

theorem foldMax_eq : ∀ (l : List ℕ) (a : ℕ), foldMax a l = l.foldl max a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    show foldMax (maxF a x) xs = _
    rw [ih, maxF_eq]
    rfl

theorem isMax_eq (t : ℕ) (g : List ℕ) : isMax t g = (g.max? == some t) := by
  cases g with
  | nil => rfl
  | cons a as =>
    show Nat.beq (foldMax a as) t = (some (as.foldl max a) == some t)
    rw [foldMax_eq]
    cases h : Nat.beq (as.foldl max a) t
    · have hne : as.foldl max a ≠ t := Nat.ne_of_beq_eq_false h
      simp [hne]
    · have := Nat.eq_of_beq_eq_true h
      simp [this]

theorem parentsOf_eq (t : ℕ) : ∀ cs, parentsOf t cs = SharpCheck.parentsOf t cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Bool.rec (motive := fun _ => List ℕ) (parentsOf t cs) (c.1 :: parentsOf t cs)
      (isMax t c.2.1) = _
    rw [isMax_eq, ih]
    unfold SharpCheck.parentsOf
    rw [List.filterMap_cons]
    cases (c.2.1.max? == some t) <;> rfl

theorem bestAt_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (n : ℕ) :
    ∀ rs best, bestAt P pm n rs best = SharpCheck.bestAt P pm' n rs best := by
  intro rs
  induction rs with
  | nil => intro best; rw [SharpCheck.bestAt]; rfl
  | cons r rs ih =>
    intro best
    rw [SharpCheck.bestAt]
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) (bestAt P pm n rs (maxF best (pm r))) best
        (Nat.ble (SharpCheck.cdiv (2 * P) (r + 1)) best))
      (bestAt P pm n rs best) (Nat.ble r n) = _
    simp only [ih, maxF_eq, hpm, sel_eq]

theorem attachSum_eq (P : ℕ) {pm pm' : ℕ → ℕ} (hpm : ∀ r, pm r = pm' r) (PE n : ℕ)
    (cs : List Cand) : ∀ tops, attachSum P pm PE n cs tops =
      SharpCheck.attachSum P pm' PE n (tops.map (fun t => SharpCheck.parentsOf t cs)) := by
  intro tops
  induction tops with
  | nil => rw [List.map_nil, SharpCheck.attachSum]; rfl
  | cons t ts ih =>
    rw [List.map_cons, SharpCheck.attachSum]
    show bestAt P pm n (parentsOf t cs) (SharpCheck.cdiv (2 * P) (PE + 2)) +
      attachSum P pm PE n cs ts = _
    rw [ih, parentsOf_eq, bestAt_eq P hpm]

def Match (k : K) (C : SharpCheck.Cfg) : Prop :=
  k.P = C.P ∧ k.B = C.B ∧ k.tnum = C.tnum ∧ k.tden = C.tden ∧ k.lnum = C.lnum ∧
    k.lden = C.lden ∧ k.v = C.v

theorem forcesNext_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp n : ℕ) :
    forcesNext k leaf num den t sp n = SharpCheck.forcesNext C num den t sp n := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Nat.blt (num * n * k.P * k.lden) (den * k.lnum * (n - 2 * t) * (k.P - leaf sp n)))
      (Nat.blt (leaf sp n) k.P)) (Nat.blt (2 * t) n) = _
  rw [hP, hln, hld, hleaf]
  unfold SharpCheck.forcesNext
  cases Nat.blt (2 * t) n <;> cases Nat.blt (C.leaf sp n) C.P <;> rfl

theorem massCut_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) (num den m : ℕ) :
    massCut k num den m = SharpCheck.massCut C num den m := by
  obtain ⟨hP, -, -, -, hln, hld, -⟩ := hk
  show Bool.rec (motive := fun _ => Bool) false
    (Nat.blt (num * k.P * k.lden) (den * k.lnum * (k.P - m))) (Nat.blt m k.P) = _
  rw [hP, hln, hld]
  unfold SharpCheck.massCut
  cases Nat.blt m C.P <;> rfl

theorem findEnd_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {leaf : ℕ → ℕ → ℕ}
    (hleaf : ∀ sp n, leaf sp n = C.leaf sp n) (num den t sp : ℕ) :
    ∀ f E, findEnd k leaf num den t sp f E = SharpCheck.findEnd C num den t sp f E := by
  intro f
  induction f with
  | zero => intro E; rw [SharpCheck.findEnd]; rfl
  | succ f ih =>
    intro E
    rw [SharpCheck.findEnd]
    show Bool.rec (motive := fun _ => Option ℕ)
      (Bool.rec (motive := fun _ => Option ℕ) (findEnd k leaf num den t sp f (2 * E)) (some E)
        (forcesNext k leaf num den t sp E)) none (Nat.ble k.B E) = _
    rw [hk.2.1, forcesNext_eq hk hleaf, ih]
    simp only [sel_eq]

theorem memNat_eq (t : ℕ) : ∀ g : List ℕ, memNat g t = g.contains t := by
  intro g
  induction g with
  | nil => rfl
  | cons x g ih =>
    show Bool.rec (motive := fun _ => Bool) (memNat g t) true (Nat.beq x t) = _
    rw [ih, List.contains_cons]
    by_cases h : x = t
    · subst h; rw [Nat.beq_refl]; simp
    · rw [TernaryCheck.beq_false h]; simp [Ne.symm h]

theorem update_eq (tops g : List ℕ) (p : ℕ) : update tops g p = TernaryCheck.update tops g p := by
  unfold update TernaryCheck.update
  congr 1
  induction tops with
  | nil => rfl
  | cons t ts ih =>
    show Bool.rec (motive := fun _ => List ℕ) (t :: _) _ (memNat g t) = _
    rw [ih, memNat_eq, List.filter_cons]
    cases g.contains t <;> rfl

theorem lenL_eq (ts : List ℕ) : lenL ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ts ih => show Nat.succ (lenL ts) = _; rw [ih]; rfl

theorem eqList_iff : ∀ a b : List ℕ, eqList a b = true ↔ a = b := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons y b => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
  | cons x a ih =>
    intro b
    cases b with
    | nil => exact ⟨fun h => absurd h (by change ¬ (false = true); simp), fun h => by simp at h⟩
    | cons y b =>
      show Bool.rec (motive := fun _ => Bool) false (eqList a b) (Nat.beq x y) = true ↔ _
      by_cases h : x = y
      · subst h; rw [Nat.beq_refl]; simp [ih]
      · rw [TernaryCheck.beq_false h]; simp [h]

theorem eqState_iff (a b : State) : eqState a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  show Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) false (eqList a3 b3) (Nat.beq a5 b5))
        (Nat.beq a4 b4)) (Nat.beq a2 b2)) (Nat.beq a1 b1) = true ↔ _
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h4 : a4 = b4 <;>
    by_cases h5 : a5 = b5 <;>
    simp [h1, h2, h4, h5, Nat.beq_refl, TernaryCheck.beq_false, eqList_iff]

theorem memState_eq (fr : List State) (st : State) : memState fr st = fr.contains st := by
  induction fr with
  | nil => rfl
  | cons x fr ih =>
    show Bool.rec (motive := fun _ => Bool) (memState fr st) true (eqState x st) = _
    rw [ih, List.contains_cons]
    by_cases h : x = st
    · subst h; rw [(eqState_iff x x).mpr rfl]; simp
    · have : eqState x st = false := by
        cases hc : eqState x st
        · rfl
        · exact absurd ((eqState_iff x st).mp hc) h
      rw [this]; simp [Ne.symm h]

theorem bind0_eq (c : ℕ) (kf : ℕ → ℕ) : bind0 c kf = SharpCheck.bind0 c kf := by
  cases c <;> rfl

theorem loop_eq (E : ℕ) {cut cut' : ℕ → Bool} (hcut : ∀ n, cut n = cut' n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ) :
    ∀ cs acc, loop E cut rec num den sp tops cs acc =
      SharpCheck.loop E cut' rec' num den sp tops cs acc := by
  intro cs
  induction cs with
  | nil => intro acc; rw [SharpCheck.loop]; rfl
  | cons c cs ih =>
    intro acc
    obtain ⟨p, g, e⟩ := c
    rw [SharpCheck.loop]
    show Bool.rec (motive := fun _ => ℕ)
      (bind0 (rec (num * (p + 1)) (den * p) (update tops g p) p (sp + e))
        (fun n => loop E cut rec num den sp tops cs (acc + n)))
      acc (Bool.rec (motive := fun _ => Bool) (cut (p - 1)) true (Nat.blt E p)) = _
    simp only [ih, hcut, hrec, update_eq, bind0_eq, sel_eq]
    cases Nat.blt E p <;> rfl

theorem body_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    {rec rec' : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ}
    (hrec : ∀ a b c d e, rec a b c d e = rec' a b c d e) (num den sp : ℕ) (tops : List ℕ)
    (E : ℕ) (cs : List Cand) :
    body k pm leaf rec num den sp tops E cs = SharpCheck.body C rec' num den sp tops E cs := by
  unfold body SharpCheck.body
  dsimp only
  rw [minF_eq, lenL_eq]
  apply loop_eq E _ hrec
  intro n
  unfold SharpCheck.attachCut
  rw [massCut_eq hk, attachSum_eq _ hpm, forcesNext_eq hk hleaf, hleaf, sel_cond, hk.1, hk.2.1,
    natMin_eq]
  cases SharpCheck.massCut C num den _ <;> rfl

theorem run_eq {k : K} {C : SharpCheck.Cfg} (hk : Match k C) {pm : ℕ → ℕ}
    (hpm : ∀ r, pm r = C.pm r) {leaf : ℕ → ℕ → ℕ} (hleaf : ∀ sp n, leaf sp n = C.leaf sp n)
    (fr : List State) : ∀ f num den tops H sp,
      run k pm leaf fr f num den tops H sp = FeCheck.run C fr f num den tops H sp := by
  intro f
  induction f with
  | zero => intro num den tops H sp; rw [FeCheck.run]; rfl
  | succ f ih =>
    intro num den tops H sp
    rw [FeCheck.run]
    obtain ⟨hP, hB, htn, htd, hln, hld, hv⟩ := hk
    show Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (Bool.rec (motive := fun _ => ℕ)
          (Option.rec (motive := fun _ => ℕ) 0
            (fun E => body k pm leaf (run k pm leaf fr f) num den sp tops E
              (sortCands (successors tops
                (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (minF (k.B - 1) (8 * E)) (k.v - sp))))
            (findEnd k leaf num den (lenL tops) sp 128
              (maxF (maxF H (num * k.tden / (k.tnum * den - num * k.tden)))
                (2 * lenL tops + 1))))
          0 (Nat.ble (k.lnum * den) (num * k.lden)))
        1 (Nat.ble (k.tnum * den) (num * k.tden)))
      1 (memState fr (num, den, tops, H, sp)) = _
    rw [memState_eq, htn, htd, hln, hld, hB, hv, lenL_eq, maxF_eq, maxF_eq, findEnd_eq
      ⟨hP, hB, htn, htd, hln, hld, hv⟩ hleaf]
    simp only [sel_eq, minF_eq, natMax_eq, natMin_eq, successors_eq, sortCands_eq]
    cases fr.contains (num, den, tops, H, sp) <;> try rfl
    cases Nat.ble (C.tnum * den) (num * C.tden) <;> try rfl
    cases Nat.ble (C.lnum * den) (num * C.lden) <;> try rfl
    cases SharpCheck.findEnd C num den tops.length sp 128
      (max (max H (num * C.tden / (C.tnum * den - num * C.tden))) (2 * tops.length + 1)) with
    | none => rfl
    | some E =>
      exact body_eq ⟨hP, hB, htn, htd, hln, hld, hv⟩ hpm hleaf ih num den sp tops E _

theorem kOf_match (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) :
    Match (kOf s v bits) (FeCheck.cfgOf s v bits tabs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runOf_eq (s v bits : ℕ) (tabs : List (List (ℕ × ℕ) × ℕ)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    runOf s v bits tabs fr num den tops H sp =
      FeCheck.run (FeCheck.cfgOf s v bits tabs) fr 96 num den tops H sp :=
  run_eq (kOf_match s v bits tabs) (fun r => pmLit_eq _ r) (fun sp n => leafF_eq tabs sp n) fr
    96 num den tops H sp

end FeFast

namespace FeCert

open SharpCheck (Cfg Frontier)
def FrontierOK (C : Cfg) : Frontier → Prop
  | [] => True
  | st :: rest => Refuted C st ∧ FrontierOK C rest

theorem forall_of_frontierOK {C : Cfg} : ∀ {fr : Frontier}, FrontierOK C fr →
    ∀ st ∈ fr, Refuted C st := by
  intro fr
  induction fr with
  | nil => intro _ st h; simp at h
  | cons a rest ih =>
    intro h st hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact ih h.2 st hs

end FeCert

open scoped BigOperators

namespace FeTab

def tab_7_5_75 : List (List (Nat × Nat) × Nat) := [
  ([(5, 28667214097039323545642815641645526), (7, 19340310480782318361060257420639059), (11, 11032635507126594155411463293886905), (17, 6792259739323151592111557958357159), (31, 4609571985827955533451515982925747), (47, 2532653242414024482039317451237707), (53, 1734577984528115790987407830264987), (71, 1573119988078305950378010452126433), (107, 1119194653146210294272682339394456), (127, 866991653728951498581328370316986), (191, 477569389338839426441541145625477), (383, 295879063309090635582082805710251), (431, 142408830641459662707548604312730), (647, 85542963715665905259666866447860), (863, 75101278771563749004375503748765), (1151, 64547696274478483610556962927220), (2591, 27850776398612264942661351678748), (6143, 24620614869141813726995678325792), (6911, 15894953237570834680026704595453), (8191, 10786790818873376943625174641938), (27647, 2673826977412708774046274127530), (73727, 1352183851619202935078415044887), (131071, 832603605599731131008161385399), (165887, 452308425531262310559150423785), (294911, 359191848581078928942670632284), (442367, 302850854763613041617255169326), (524287, 193032785530330109822877069774), (786431, 66267725507507169673206749234), (10616831, 4718213598825756450437933983), (18874367, 2885255942386680329830324274), (169869311, 341102151278436564868684876), (2147483647, 31055961076628409020830337), (7247757311, 7844585340027528866471757), (10871635967, 4584963130103639832449177), (51539607551, 1029476376073452943258424), (824633720831, 73878821726829115721503), (3710851743743, 15321477339245515071673), (7421703487487, 8605222785830908545527), (26388279066623, 2571549004099315733486), (79164837199871, 682603311671383122106), (108086391056891903, 484309070162462859), (2305843009213693951, 23140468319724068), (55340232221128654847, 1523190108345687), (83010348331692982271, 622470182871587), (31875973759370105192447, 23553982426135)],
   21990232555520),
  ([(5, 26724910457365184321632565264574313), (7, 18282620379969668288577424936694229), (11, 9974945406313944082928630809942075), (17, 6532644896396410210680635095385049), (31, 4285854712548932329446142547987959), (47, 2208935969135001278033944016299919), (53, 1474963141601374409556484967292877), (71, 1410860711249092586982034395327199), (107, 859579810219468912841759476422346), (127, 828705475600576925640861993909193), (191, 439283211210464853501074769217684), (383, 217954546412098045010618282653367), (431, 133619786479877272186106748911017), (863, 66312234609981358482933648347052), (1151, 64484313744467072136084081255846), (6143, 18085171774631831030436850844749), (6911, 15831570707559423205553822924079), (8191, 10723408288861965469152292970564), (27647, 2610444447401297299573392456156), (73727, 1246546301600183813888976600002), (131071, 739486061508892053290295317852), (294911, 359190881440423232841284356238), (442367, 239468324752201567144373497952), (524287, 193031818389674413721490793728), (786431, 66266758366851473571820473188), (18874367, 2885195496095695200325077860), (2147483647, 30088820420932307634554291), (7247757311, 6877444684331427480195711), (51539607551, 1029475914900453054008529), (824633720831, 62335720377351556982378), (3710851743743, 13432530741699610475089), (7421703487487, 6716276188285003948943), (26388279066623, 2571087831099426483591), (79164837199871, 682602406553411136902), (108086391056891903, 483704192165635688), (2305843009213693951, 23136070273212964), (55340232221128654847, 1518792061834583), (83010348331692982271, 618072136360483), (31875973759370105192447, 19155935915031)],
   17592186044416),
  ([(5, 25667220356552534249149732780629483), (7, 16340316740295529064567174559623016), (11, 8032641766639804858918380432870862), (17, 5474954795583760138197802611440219), (31, 3792265998836362295618475097341116), (47, 1715347255422431244206276565653076), (71, 1151245868322351205551111532355089), (127, 819916431438994535119420138507480), (191, 430494167048882462979632913815971), (383, 179668368283723472070151906245574), (1151, 55695269582884681614642225854133), (6143, 17472473984521520148648731117714), (8191, 9296127613049440508994995443036), (73727, 1183163771588772339416094928628), (131071, 676103531497480578817413646478), (294911, 295808351429011758368402684864), (524287, 190171768550648333280350516025), (786431, 63406708527825393130680195485), (18874367, 2884228355439999098938801814), (2147483647, 24238962704903787303770525), (51539607551, 1027586968302907149411945), (824633720831, 62335259204351667732483), (26388279066623, 1889429392222051735964), (79164837199871, 682141233553521887007), (108086391056891903, 483699794119124584), (2305843009213693951, 22531192276385793), (55340232221128654847, 913914065007412), (83010348331692982271, 613674089849379)],
   13194139533312),
  ([(5, 21167229745822350304418904582127627), (7, 15282626639482878992084342075678186), (11, 6974951665827154786435547948926032), (31, 3532651155909620914187552234369006), (47, 1455732412495689862775353702680966), (127, 657657154609781171723444081708246), (191, 268234890219669099583656857016737), (383, 170879324122141081548710050843861), (6143, 17409091454510108674175849446340), (8191, 8683429822939129627206875716001), (131071, 570465981478461457627975201593), (524287, 190170801409992637178964239979), (786431, 63405741387169697029293919439), (2147483647, 24178516413918657798524111), (51539607551, 967140677317777644165531), (824633720831, 60446312606805763135899), (26388279066623, 1888968219222162486069), (108086391056891903, 482794676147139380), (2305843009213693951, 22526794229874689), (55340232221128654847, 909516018496308)],
   8796093022208),
  ([(7, 10782636028752695047353513877176330), (31, 2474961055096970841704719750424176), (127, 398042311683039790292521218736136), (8191, 8620047292927718152733994044627), (131071, 507083451467049983155093530219), (524287, 126788271398581162706082568605), (2147483647, 23211375758222556412248065), (2305843009213693951, 21621676257889485)],
   4398046511104)]

theorem tab_7_5_75_ok : FeCheck.tablesOf 5 75 = tab_7_5_75 := by decide +kernel

end FeTab

open scoped BigOperators

namespace FermatErase

open OddIndexData (weight spent)
open OddIndexStructure (target)

theorem erase_core {s v a r B : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (E : (2^a+1) * 2^(s+1) * ∏ q ∈ Q, (q+1) = 2^(a+1) * 3^v * ∏ q ∈ Q, q)
    (ha0 : 0 < a) (hr : r.Prime) (hra : r ∣ 2^a+1) (hr3 : r % 3 = 2) (hB : B < r)
    (ha : B * (B+2) < 2^a) :
    Odd23Bridge.Core s v B (Q.erase r) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^v → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, F4, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun q hq => ⟨(hQ q hq).1, by have := (hQ q hq).2; omega⟩) hK E
  have hn3 {t : ℕ} (ht : t ≠ 3) : t ∉ ({3} : Finset ℕ) := by simpa using ht
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^a := dvd_pow_self 2 ha0.ne'
    omega
  have hr3' : r ≠ 3 := by omega

  have hrQ : r ∈ Q := F2 r hr hr2 (hn3 hr3') hra
  have hfresh : ∀ q ∈ Q, ¬ r ∣ q+1 := F4 r hr hr2 (hn3 hr3') hra
  have hX {q : ℕ} (hq : q ∈ Q.erase r) : q ∈ Q := Finset.mem_of_mem_erase hq

  have hA0 : ∀ q ∈ Q, q+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hP0 : (∏ q ∈ Q, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hA0
  have hD0 : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hQ q hq).1.ne_zero)
  have hA3 : (∏ q ∈ Q, (q+1)).factorization 3 = spent Q := by
    rw [Nat.factorization_prod hA0, Finsupp.finsetSum_apply]; rfl
  have hD3 : (∏ q ∈ Q, q).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q, hq, hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp hd
    have := (hQ q hq).2
    omega
  have hcount : (2^a+1).factorization 3 + spent Q = v := by
    have h := congrArg (fun n => n.factorization 3) E
    rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hA3, hD3, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h
    omega

  have hrs : 1 ≤ (r+1).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hsplit3 : (r+1).factorization 3 + spent (Q.erase r) = spent Q :=
    Finset.add_sum_erase Q (fun p => (p+1).factorization 3) hrQ

  have hEq : ((2:ℚ)^a+1) * 2^(s+1) * ∏ q ∈ Q, ((q:ℚ)+1) = 2^(a+1) * 3^v * ∏ q ∈ Q, (q:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have hDpos : (0:ℚ) < ∏ q ∈ Q, (q:ℚ) :=
    Finset.prod_pos (fun q hq => by exact_mod_cast (hQ q hq).1.pos)
  have hw : weight Q * ∏ q ∈ Q, (q:ℚ) = ∏ q ∈ Q, ((q:ℚ)+1) := by
    rw [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have : (q:ℚ) ≠ 0 := by exact_mod_cast (hQ q hq).1.ne_zero
    field_simp
  have key : ((2:ℚ)^a+1) * weight Q = target s v * 2^a := by
    have h2 : (0:ℚ) < 2^(s+1) * ∏ q ∈ Q, (q:ℚ) := mul_pos (by positivity) hDpos
    apply mul_right_cancel₀ h2.ne'
    calc ((2:ℚ)^a+1) * weight Q * (2^(s+1) * ∏ q ∈ Q, (q:ℚ))
        = ((2:ℚ)^a+1) * 2^(s+1) * (weight Q * ∏ q ∈ Q, (q:ℚ)) := by ring
      _ = 2^(a+1) * 3^v * ∏ q ∈ Q, (q:ℚ) := by rw [hw, hEq]
      _ = target s v * 2^a * (2^(s+1) * ∏ q ∈ Q, (q:ℚ)) := by
        rw [target]; field_simp; ring
  have hsplit : (r:ℚ) * weight Q = ((r:ℚ)+1) * weight (Q.erase r) := by
    rw [weight, ← Finset.mul_prod_erase Q (fun p => 1 + 1/(p:ℚ)) hrQ, weight]
    have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    field_simp
  have key2 : ((2:ℚ)^a+1) * ((r:ℚ)+1) * weight (Q.erase r) = target s v * (2^a * r) := by
    linear_combination (r:ℚ) * key - ((2:ℚ)^a+1) * hsplit

  have hBr : (B:ℚ) + 1 ≤ r := by exact_mod_cast (hB : B + 1 ≤ r)
  have haQ : (B:ℚ) * ((B:ℚ) + 2) < 2^a := by exact_mod_cast ha
  have hBa : (B:ℚ) ≤ 2^a := by
    have : B ≤ 2^a := (Nat.le_mul_of_pos_right B (by omega)).trans ha.le
    exact_mod_cast this
  have hint : (B:ℚ) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) < ((B:ℚ)+1) * (2^a * r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBa) (show (0:ℚ) ≤ r - B - 1 by linarith)]
  have htg : 0 < target s v := by unfold target; positivity
  have hDp : (0:ℚ) < ((2:ℚ)^a+1) * ((r:ℚ)+1) := by positivity
  refine ⟨fun q hq => hQ q (hX hq),
    fun q hq t ht ht2 ht3 hd => ⟨Finset.mem_erase.mpr ⟨fun htr => hfresh q (hX hq) (htr ▸ hd),
      F1 t ht ht2 (hn3 ht3) q (hX hq) hd⟩, F6 t ht ht2 (hn3 ht3) q (hX hq)⟩,
    fun t htX q hq u hu hd hd' => F3 t (hQ t (hX htX)).1 (by have := (hQ t (hX htX)).2; omega)
      (hn3 (by have := (hQ t (hX htX)).2; omega)) q (hX hq) u (hX hu) hd hd',
    by omega, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ hDp.le
    calc (B:ℚ) * target s v * (((2:ℚ)^a+1) * ((r:ℚ)+1))
        = target s v * ((B:ℚ) * (((2:ℚ)^a+1) * ((r:ℚ)+1))) := by ring
      _ < target s v * (((B:ℚ)+1) * (2^a * r)) := mul_lt_mul_of_pos_left hint htg
      _ = ((B:ℚ)+1) * weight (Q.erase r) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) := by
        linear_combination (-((B:ℚ)+1)) * key2
  · have h0 : (0:ℚ) ≤ 2^a := by positivity
    have h1 : (0:ℚ) ≤ r := Nat.cast_nonneg r
    apply lt_of_mul_lt_mul_right _ hDp.le
    calc weight (Q.erase r) * (((2:ℚ)^a+1) * ((r:ℚ)+1)) = target s v * (2^a * r) := by
          linear_combination key2
      _ < target s v * (((2:ℚ)^a+1) * ((r:ℚ)+1)) :=
          mul_lt_mul_of_pos_left (by nlinarith) htg


end FermatErase




namespace FeFull

abbrev cfg := FeCheck.cfgOf 7 5 75 FeTab.tab_7_5_75
abbrev Closed := FeCert.Refuted cfg

/-- Reconstruct a stored checkpoint from the additional primes in its prefix.
The checker independently verifies every transition to each checkpoint. -/
def extend (st : FeFast.State) (p : Nat) : FeFast.State :=
  let n := p+1
  let cost := if n%81=0 then 4 else if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
  (st.1*n, st.2.1*p, p :: st.2.2.1.filter (fun q => !(Nat.beq (n%q) 0)), p, st.2.2.2.2+cost)

def follow (st : FeFast.State) (ps : List Nat) : FeFast.State := ps.foldl extend st

noncomputable def scan (fr : List FeFast.State) (st : FeFast.State) : Nat :=
  FeFast.runOf 7 5 75 FeTab.tab_7_5_75 fr st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2

theorem close {fr : List FeFast.State} {st : FeFast.State}
    (cert : scan fr st ≠ 0) (frontier : FeCert.FrontierOK cfg fr) : Closed st :=
  FeCert.refuted_of_run (by decide) (FeCert.forall_of_frontierOK frontier)
    (by rw [← FeFast.runOf_eq]; exact cert)

/- The finite search is split into 6,560 checkpoints. For each checkpoint
the kernel independently replays the successor search up to its listed frontier.
The 166 blocks cover at most 96 states per checkpoint, including frontier hits.
The paths give only proposed checkpoints: the search itself verifies coverage.
The same numerical bounds and prime tests apply at every node. -/
/-- Paths are relative to the parent. A graft imports a checkpoint proved
in a separate block. -/
inductive Forest where
  | nil
  | node (path : List Nat) (children siblings : Forest)
  | graft {checkpoint : FeFast.State} (h : Closed checkpoint) (siblings : Forest)

def Forest.front (base : FeFast.State) : Forest → List FeFast.State
  | .nil => []
  | .node path _ rest => follow base path :: rest.front base
  | .graft (checkpoint := st) _ rest => st :: rest.front base

def Forest.Valid (base : FeFast.State) : Forest → Prop
  | .nil => True
  | .node path children rest =>
    let st := follow base path
    (scan (children.front st) st ≠ 0) ∧ children.Valid st ∧ rest.Valid base
  | .graft _ rest => rest.Valid base

theorem Forest.sound (tree : Forest) (base : FeFast.State) (h : tree.Valid base) :
    FeCert.FrontierOK cfg (tree.front base) := by
  induction tree generalizing base with
  | nil => trivial
  | node path children rest ihChild ihRest =>
    exact ⟨close h.1 (ihChild _ h.2.1), ihRest _ h.2.2⟩
  | graft hclosed rest ih => exact ⟨hclosed, ih _ h⟩

def Forest.ValidRoot (tree : Forest) (base : FeFast.State) : Prop :=
  scan (tree.front base) base ≠ 0 ∧ tree.Valid base

theorem Forest.closeRoot (tree : Forest) (base : FeFast.State)
    (h : tree.ValidRoot base) : Closed base := close h.1 (tree.sound base h.2)

theorem Forest.certify (tree : Forest) (base : FeFast.State)
    (h : tree.ValidRoot base := by
       repeat' apply And.intro
       all_goals first | exact True.intro | decide +kernel) : Closed base :=
  tree.closeRoot base h

open Forest

def s0 : FeFast.State := (1, 1, [], 4, 0)
def s29 := follow s0 [5,7,11,13,17,19,31,67]
def s71 := follow s0 [5,7,11,13,17,19,31,103,127]
def s110 := follow s0 [5,7,11,13,17,31]
def s111 := follow s110 [43,61,67]
def s141 := follow s111 [103]
def s195 := follow s110 [43,61,79,103,127,271]
def s270 := follow s0 [5,7,11,13,19,31]
def s271 := follow s270 [37]
def s296 := follow s271 [43,47,103,3967]
def s302 := follow s296 [5503]
def s384 := follow s271 [43,47,127]
def s397 := follow s384 [563]
def s430 := follow s397 [3967]
def s480 := follow s384 [743]
def s505 := follow s384 [751]
def s507 := follow s505 [991]
def s537 := follow s505 [1117]
def s576 := follow s505 [1523]
def s627 := follow s505 [1663]
def s629 := follow s627 [3181]
def s676 := follow s627 [3967,7933]
def s702 := follow s676 [8191,63463,131071,262111,524287]
def s787 := follow s627 [5503]
def s788 := follow s787 [6007]
def s871 := follow s627 [6007,8191,9397,16381]
def s934 := follow s505 [3181]
def s987 := follow s505 [3301]
def s1012 := follow s505 [3967]
def s1037 := follow s384 [761]
def s1089 := follow s271 [43,61]
def s1107 := follow s1089 [73,1663]
def s1119 := follow s1107 [1951,5503]
def s1191 := follow s1089 [103,191]
def s1245 := follow s1089 [103,383]
def s1276 := follow s1245 [823]
def s1313 := follow s1276 [1531,3061]
def s1355 := follow s1313 [5503,6121,8191]
def s1382 := follow s1313 [6121]
def s1431 := follow s1089 [127]
def s1432 := follow s1431 [191]
def s1471 := follow s1431 [257]
def s1475 := follow s1471 [383]
def s1501 := follow s1475 [1951]
def s1599 := follow s1431 [383]
def s1638 := follow s1599 [487]
def s1649 := follow s1638 [887,1531]
def s1718 := follow s1638 [1523]
def s1763 := follow s1638 [1531,1663,3061,3181]
def s1826 := follow s271 [43,73]
def s1827 := follow s1826 [103,127]
def s1862 := follow s1827 [6143]
def s1863 := follow s1862 [13183]
def s1938 := follow s1827 [8191]
def s1939 := follow s1938 [9343]
def s1940 := follow s1939 [63487]
def s1978 := follow s1939 [131071]
def s2005 := follow s1978 [196583]
def s2052 := follow s1978 [210943]
def s2056 := follow s2052 [253951,524287]
def s2138 := follow s1978 [253951]
def s2141 := follow s2138 [262111,507901]
def s2156 := follow s2141 [524287,54001663]
def s2232 := follow s2138 [262111,524287]
def s2289 := follow s2138 [507901]
def s2386 := follow s1938 [9887]
def s2432 := follow s1938 [10663]
def s2494 := follow s1938 [13183]
def s2517 := follow s2494 [28031]
def s2521 := follow s2517 [131071,253951]
def s2589 := follow s2494 [33023]
def s2655 := follow s1938 [16381]
def s2659 := follow s2655 [18541,131071]
def s2724 := follow s2655 [25111]
def s2744 := follow s2655 [26161]
def s2884 := follow s1826 [103,257]
def s2909 := follow s2884 [383,1531,3061]
def s2959 := follow s1826 [127,191]
def s2960 := follow s2959 [257]
def s2980 := follow s2960 [1663,8191,16447]
def s3016 := follow s2960 [3967]
def s3061 := follow s2959 [383,991]
def s3063 := follow s3061 [1531,5503]
def s3150 := follow s2959 [383,1531]
def s3151 := follow s3150 [1663]
def s3152 := follow s3151 [3061,3967]
def s3180 := follow s3151 [3061,5503,6121]
def s3243 := follow s3151 [3061,6121,8191]
def s3254 := follow s3243 [9343,12241,97927]
def s3319 := follow s3243 [12241]
def s3400 := follow s3150 [3061,3301,3967,6121,7933]
def s3457 := follow s3150 [3061,3967,5503,6121,7933,8191]
def s3522 := follow s271 [47]
def s3526 := follow s3522 [61,73,383]
def s3571 := follow s3526 [1951]
def s3645 := follow s3522 [61,103]
def s3672 := follow s3645 [383]
def s3704 := follow s3522 [61,127]
def s3722 := follow s3704 [191]
def s3769 := follow s3522 [73]
def s3770 := follow s3769 [103]
def s3780 := follow s3770 [127,563,8191]
def s3801 := follow s3770 [127,617]
def s3827 := follow s3770 [127,751]
def s3836 := follow s3827 [1523]
def s3895 := follow s3827 [3967]
def s3902 := follow s3895 [6007,6143,7933,8191]
def s3962 := follow s3895 [6007,7933]
def s4019 := follow s3895 [6143]
def s4067 := follow s3770 [127,823,1523]
def s4123 := follow s3770 [127,991]
def s4198 := follow s271 [61]
def s4206 := follow s4198 [73,103,127,191]
def s4254 := follow s4206 [823]
def s4255 := follow s4254 [1951]
def s4354 := follow s4198 [73,103,127,383]
def s4363 := follow s4354 [487,823]
def s4461 := follow s270 [43,47,61,103,127]
def s4483 := follow s4461 [383,3571,5503,8191]
def s4550 := follow s4461 [607]
def s4560 := follow s4550 [751,6007]
def s4604 := follow s4550 [751,6143]
def s4648 := follow s4550 [751,8191]
def s4655 := follow s4648 [13183]
def s4705 := follow s4648 [16381]
def s4707 := follow s4705 [26161]
def s4794 := follow s4648 [19423,26161]
def s4848 := follow s4648 [19423,31231]
def s4907 := follow s4550 [823]
def s4913 := follow s4907 [5503]
def s4978 := follow s4907 [6143,8191,19423]
def s4979 := follow s4978 [131071]
def s5017 := follow s4979 [524287,1048447]
def s5120 := follow s4550 [1213]
def s5189 := follow s4461 [751]
def s5193 := follow s5189 [823]
def s5206 := follow s5193 [1951,8191,58367]
def s5300 := follow s270 [43,47,61,103,151]
def s5317 := follow s5300 [383]
def s5319 := follow s5317 [751,4831]
def s5460 := follow s270 [43,47,61,127]
def s5465 := follow s5460 [151,191,1663,4831,8191,9661,131071]
def s5536 := follow s5460 [151,191,1951,4831,5503,8191,131071]
def s5549 := follow s5536 [154591,249727,524287]
def s5627 := follow s5460 [151,257]
def s5675 := follow s5460 [151,383]
def s5698 := follow s5675 [487,1531,3061,4831]
def s5714 := follow s5698 [6121,8191,12241]
def s5770 := follow s5675 [487,1531,3061,5503,6121,8191,12241]
def s5771 := follow s5770 [15583]
def s5791 := follow s5771 [131071,262111]
def s5922 := follow s5675 [751,1531]
def s5923 := follow s5922 [1663]
def s5924 := follow s5923 [1951]
def s5968 := follow s5923 [3061,4831,5503,6121,8191]
def s6021 := follow s5923 [3061,4831,6007,6121,8191]
def s6073 := follow s5923 [3061,4831,6121,8191,9661,12241,16381]
def s6158 := follow s5922 [1951,3061,4831]
def s6170 := follow s6158 [5503,6121,8191,12241,15607,131071]
def s6194 := follow s6170 [154591,499423]
def s6231 := follow s6170 [154591,524287]
def s6272 := follow s6170 [262111]
def s6330 := follow s6158 [5503,6121,8191,12241,16381,131071,154591]
def s6370 := follow s6330 [391711]
def s6378 := follow s6370 [524287,783421,1048573,1236727]
def s6455 := follow s6158 [6007,6121,8191,9661]

def forest6455 := (node [15607,131071] (node [262111] nil (node [499423] (node [524287] (node [783487] (node [16075903] nil (node [16777183] nil (node [33292033] nil (node [45083263] nil (node [49209343] nil nil))))) (node [851863] nil (node [1004743] (node [4194271,16777183] nil nil) (node [1048447,4194271] (node [9995647] nil (node [12535807] (node [33554167,49209343] (node [63926143,1073733343] nil nil) nil) (node [16777183] (node [24412447] (node [33554167,63926143,1073733343,2147483647] nil nil) nil) nil))) (node [1048573,4194271] (node [9995647] nil (node [12535807] (node [33554167] (node [49209343] (node [63926143,1073733343] nil nil) nil) nil) nil)) nil))))) (node [699007] nil nil)) (node [524287] (node [699007] nil (node [783487,1048447] nil (node [1004743] nil (node [1048447] nil nil)))) nil))) (node [15607,262111,499423] nil (node [16381,131071] (node [249727,524287,783487,1048573] (node [11184127] nil (node [16075903] nil nil)) (node [249727,524287,1004743] (node [1048573,4194271,8037943,33554167] nil nil) nil)) nil)))
set_option maxHeartbeats 0 in
theorem c6455 : Closed s6455 := forest6455.certify _

def forest6378 := (node [1397761,6267367] nil (node [2289247] (node [4194271] (node [6267367] nil nil) (node [4578493] nil nil)) (node [2473453] (node [3995647,6152191] (node [33548287] nil nil) (node [4194271] (node [6152191] (node [33548287,33554167] (node [196870111] nil nil) (node [33554167] (node [49217527,63918661] nil (node [49217527,98435053] nil nil)) nil)) (node [6267367,33548287] (node [33554167,109051903] nil (node [33554167,200555743,255721471,257239111,511442941] (node [1073733343] nil nil) (node [33554167,200555743,255721471,257239111,514478221,1028956441] (node [1073733343] nil (node [1604445943] nil nil)) nil))) nil)) (node [6152191] nil nil))) (node [3995647,4194271,6152191] (node [6267367,33548287] (node [33554167,200555743] (node [514478431] nil nil) (node [49217527,98435053] nil nil)) (node [6267367,33554167,49217527,98435053] (node [200555743,514478431] nil nil) nil)) nil))))
set_option maxHeartbeats 0 in
theorem c6378 : Closed s6378 := forest6378.certify _

def forest6370 := (node [524287] (node [572311] (node [783421,1236727] nil (node [1048573] (node [1236727,2473453,293023231] nil (node [1236727,4194271] nil nil)) (node [1144621] nil nil))) (graft c6378 (node [783421,1048573,1397761,2795521,3995647] (node [6152191] (node [6267367,49217527] nil nil) nil) (node [783421,1048573,1397761,2795521,4194271] (node [5591041,6152191] nil (node [5591041,6267367,33548287] nil (node [5591041,6267367,33554167,200555743] (node [928782727] nil nil) (node [6152191] (node [6267367,33548287,89456671] nil (node [6267367,33554167] (node [89456671] nil (node [109051903] nil nil)) (node [6267367,49217527] nil nil))) nil)))) (node [783421,1048573,1397761,2795521,5591041,6152191] nil (node [783421,1236727] (node [1397761,2473453,2795521] (node [3995647] nil (node [4194271] nil (node [5591041,6267367] (node [200555743] nil nil) (node [6152191] (node [6267367,49217527] (node [200555743] nil nil) (node [6267367,63918661] nil (node [6267367,67108351] (node [89456671] nil (node [196870111,200555743] nil (node [200555743] nil nil))) nil))) nil)))) (node [1397761,2473453,3995647] (node [4194271] (node [6152191] nil (node [6267367,33548287] nil nil)) (node [6152191,6267367,16777183,33548287] nil nil)) (node [1397761,2473453,4194271,6152191,6267367,16777183,33548287] (node [33554167,44728351] nil nil) (node [1397761,2473453,4194271,6152191,6267367,16777183,33554167] nil (node [1397761,2795521] (node [3995647,4194271] (node [6152191] nil nil) (node [4194271,5591041] nil nil)) (node [2289247] nil nil)))))) (node [1048573] (node [1236727,1397761,2473453,2795521,3995647,4194271] nil (node [1236727,1397761,2473453,2795521,4194271,5591041,6152191,33548287,33554167] nil nil)) nil))))))) nil)
set_option maxHeartbeats 0 in
theorem c6370 : Closed s6370 := forest6370.certify _

def forest6330 := (node [190753,524287] (node [1048573,4194271] (node [33554167,255721471] nil nil) (node [1236727] (node [2473453,67108351] nil nil) nil)) (node [249727,391711] (node [1236727] nil nil) (node [249727,524287] (node [1048573] (node [1236727] (node [1566847,40738021] nil (node [2289247] nil (node [2473453] (node [4194271,33548287,33554167] (node [865599487] nil (node [1073733343] (node [1604452351] nil (node [2045763583] nil nil)) (node [1574961151] nil nil))) (node [4194271,33554167,66572383,127860223] (node [257239111,514478221,1028956441,1073733343] nil nil) nil)) nil))) (node [1397761] (node [2795521,4194271] (node [6152191,33548287] nil (node [6152191,33554167] nil nil)) nil) nil)) (node [1236727] (node [1397761] (node [1566847,6152191] (node [16777183,33548287] nil nil) (node [2473453] (node [2795521,5591041] (node [1574961151] nil nil) (node [2795521,6152191,89456671] nil (node [2795521,6152191,100278271] nil (node [2795521,6152191,127860223] nil (node [4194271] (node [6152191,16777183,33548287] (node [33554167] nil nil) (node [6152191,16777183,33554167] nil nil)) nil))))) nil)) nil) nil)) (graft c6370 nil))))
set_option maxHeartbeats 0 in
theorem c6330 : Closed s6330 := forest6330.certify _

def forest6272 := (node [391711] (node [405781] nil (node [499423,524221] (node [1397761] nil nil) (node [499423,524287] (node [783421] (node [6267367,16777183] nil nil) (node [1397761,2795521,4194271] nil nil)) (node [524221,524287] (node [783421,6152191] (node [6267367,33292033] nil (node [6267367,49217527,67108351,536866807] nil (node [6267367,49217527,98435053] (node [200555743,687082567] nil nil) nil))) (node [1397761] nil nil)) (node [524287] (node [783421] (node [1048573,1397761,2795521] (node [6267367] nil nil) nil) nil) nil))))) (node [405781,524221] nil (node [499423,524221] (node [524287,1048573] nil (node [524287,1397761,1566847,2795521,4194271] nil nil)) nil)))
set_option maxHeartbeats 0 in
theorem c6272 : Closed s6272 := forest6272.certify _

def forest6231 := (node [572311] (node [1236727] nil nil) (node [851863] nil (node [1048447] (node [1048573] (node [1236727] (node [1397761] nil (node [2096893] (node [4194271,100278271] nil (node [6152191] (node [25970047,49217527,67108351] nil nil) nil)) (node [2473453] (node [3109213] nil nil) nil))) (node [1397761,2795521] (node [4194271,6152191,33554167] (node [49217527,89456671] nil nil) nil) (node [1566847] nil nil))) (node [1236727] (node [1397761] (node [1566847] nil (node [2096893] (node [2473453,16777183] nil nil) (node [2473453] (node [2795521,5591041,67108351] (node [257239111] nil nil) (node [2795521,6152191,49217527] nil (node [4194271] nil nil))) nil))) (node [1566847] nil nil)) (node [1397761,1566847,2096893,2795521] nil nil))) (node [1048573,1236727,1397761] (node [1566847] nil (node [2473453,2795521,5591041,67108351] (node [257239111] nil nil) (node [2473453,2795521,6152191] (node [49217527] (node [98435053] nil nil) nil) nil))) (node [1236727] nil nil)))))
set_option maxHeartbeats 0 in
theorem c6231 : Closed s6231 := forest6231.certify _

def forest6194 := (node [524287] (node [1048447,2096893] (node [100278271] (node [2147483647] nil nil) nil) (node [1048447,4194271] (node [6152191,16777183] nil (node [6152191,33554167,49217527,63926143,98435053] (node [100278271,2147483647] nil (node [109051903] nil nil)) nil)) (node [1048573] (node [4194271,6152191,33554167] (node [49217527,63926143,98435053] (node [100278271] (node [2147477503] nil nil) (node [109051903,1073733343] nil nil)) nil) nil) (node [1236727] (node [2473453] (node [6152191,16777183] (node [196870111] (node [1744827031] nil nil) nil) (node [6152191,49217527] (node [63926143,67108351] nil nil) nil)) nil) (node [1397761] (node [2795521] (node [5591041] nil nil) nil) nil))))) (node [851863] nil (node [1048447] (node [1236727,1397761] (node [1566847] nil (node [2096893] nil (node [2473453,4194271,6152191,33554167] (node [49217527] nil nil) nil))) (node [1236727,1566847,2096893,4194271] nil (node [1236727,2096893] nil (node [1397761] nil nil)))) (node [1236727] nil nil))))
set_option maxHeartbeats 0 in
theorem c6194 : Closed s6194 := forest6194.certify _

def forest6170 := (node [154591,262111,1236727] nil (node [154591,262111,1397761] nil (node [154591,391711] (node [524287] (node [1236727] (node [16777183] (node [67108351,314128657] (node [536866807] nil nil) nil) nil) nil) (node [572311] nil (node [783421] (node [851863] nil (node [1048447,4194271] nil (node [1236727,2473453] nil (node [1397761] (node [2795521,4194271] nil nil) nil)))) (node [1048447] (node [1236727] nil nil) nil)))) (node [154591,405781] (node [524287] (node [1048447] nil (node [1048573] (node [67108351,103068373] nil nil) nil)) (node [811561] nil nil)) (graft c6194 (graft c6231 (node [190753] (node [391711] nil (node [499423] nil nil)) (graft c6272 (node [391711] (node [405781,524287,783421,811561] (node [1048447,1397761] nil (node [1048573] nil nil)) (node [499423] (node [524287,572311,783421,1048447,1048573] nil (node [524287,783421,1048447] (node [1048573,1397761,2096893,2795521,4194271,5591041] nil (node [1048573,1397761,2096893,2795521,4194271,6152191,6267367,33554167] nil nil)) nil)) nil)) nil)))))))))
set_option maxHeartbeats 0 in
theorem c6170 : Closed s6170 := forest6170.certify _

def forest6158 := (node [5503] (node [6007] nil (node [6121,8191,9661] nil (node [6121,8191,12241,15607] (node [97927] (node [131071] (node [1048447,2096893] nil (node [1397761] nil nil)) (node [154591] (node [1048447] nil nil) (node [262111] nil nil))) (graft c6170 (node [154591] (node [190753] (node [262111] nil (node [391711] (node [524287] nil nil) nil)) (node [262111,391711] (node [405781,524287] nil (node [499423,524221,783421] nil (node [499423,524287] (node [783421] nil nil) (node [524221] (node [524287,783421] nil nil) (node [524287] nil nil))))) (node [262111,499423,524221] nil (node [391711] (node [405781] nil nil) nil)))) nil))) (node [6121,8191,12241,16381,97927] (node [131071] (node [249727,2546101] nil (node [524287,572311,1048573] nil (node [524287,1048573,1397761] (node [2795521,3995647] (node [4194271,6152191] nil nil) nil) nil))) (node [154591,524287] (node [1048573] nil nil) nil)) (graft c6330 (node [6121,8191,12241,16381,154591] nil nil)))))) (graft c6455 (node [6007,6121,8191,12241,15607] (node [71551] (node [131071] (node [154591,499423] nil nil) nil) (node [97927,131071,154591,262111] (node [405781] (node [524287] nil nil) (node [499423,524221] nil (node [499423,524287,699007] (node [1236727] nil nil) (node [524221] (node [524287,699007,1236727] nil nil) nil)))) nil)) (node [6007,6121,9661] (node [12241,15607,24481,131071,524287] nil nil) nil))))
set_option maxHeartbeats 0 in
theorem c6158 : Closed s6158 := forest6158.certify _

def forest6073 := (node [97927] nil (node [131071] (node [391711] (node [699007] (node [4194271] nil nil) (node [783421] (node [3405823] (node [6152191] nil (node [6267367,33548287] nil nil)) (node [4194271] (node [6152191] (node [31981567] nil (node [33548287] nil nil)) (node [6267367] (node [33548287] nil nil) nil)) (node [6152191] (node [6267367] (node [7995391] (node [33548287] nil (node [36612607] (node [73225213] nil nil) (node [49217527] (node [54493183] nil nil) nil))) (node [11184127] (node [22368253] nil nil) nil)) nil) nil))) nil)) (node [499711] (node [524287] (node [3405823] nil (node [4194271] (node [6152191] (node [49217527] (node [2147483647] nil nil) nil) nil) (node [6152191,6758431] nil (node [6152191,11184127,16777183,22368253] nil nil)))) nil) (node [524287,699007,1048573] (node [54493183] nil nil) (node [524287,699007,1566847] (node [6152191] (node [7995391] nil nil) nil) (node [524287,699007,3405823] nil (node [524287,1048573] (node [1178641] (node [3109213] nil (node [3405823] nil (node [4194271] (node [6152191,11184127] nil nil) nil))) (node [1566847,1689607] nil (node [1566847,2288287] nil (node [1566847,3405823] (node [4194271,6152191,7995391] nil nil) nil)))) (node [524287,1178641] nil nil))))))) nil))
set_option maxHeartbeats 0 in
theorem c6073 : Closed s6073 := forest6073.certify _

def forest6021 := (node [12241,131071,499711] (node [4194271] nil nil) (node [12241,131071,524287] (node [2288287] nil (node [2357527,16777183] nil (node [3109213] (node [7995391] nil nil) (node [3405823] (node [7995391] (node [15990781,49209343] nil (node [16777183] (node [67108351] nil nil) nil)) (node [9430111] nil nil)) (node [4194271] (node [7995391] (node [15990781] nil (node [16777183] (node [33554167] nil nil) nil)) (node [9430111] nil (node [11184127] nil nil))) nil))))) (node [12241,131071,699007] (node [1048447] nil nil) (node [12241,131071,1048447,1566847] (node [2096893] (node [4194271] nil nil) nil) (node [12241,131071,1048447,2096893] nil (node [12241,154591] (node [391711,1236727] nil (node [499711] nil (node [524287] (node [1048447] (node [1566847,16777183] nil (node [2096893] (node [7995391,16777183] nil nil) nil)) (node [1048573] nil (node [1236727,1566847] nil (node [1236727,2473453] (node [3109213] nil nil) nil)))) (node [1048447] nil nil)))) (node [12241,262111] (node [391711,524221,783421] nil (node [391711,524287] (node [783421,3405823] nil (node [783421,6267367] nil nil)) (node [499711] nil (node [524221] nil nil)))) (node [12241,391711] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c6021 : Closed s6021 := forest6021.certify _

def forest5968 := (node [15493,131071] (node [524287,783487] (node [1048447] nil (node [1048573,6152191,49217527] nil nil)) (node [524287,1048447,1048573] nil nil)) (node [16381] (node [131071] (node [154591] (node [783487] nil (node [1236727] (node [2473453] (node [7995391] (node [147099871] nil nil) (node [12535807] nil nil)) (node [3405823] (node [6152191] (node [12535807] nil nil) nil) (node [4194271] (node [6152191] (node [12535807] (node [31975711] (node [33554167] nil nil) (node [31981567] nil (node [33554167,49217527] nil nil))) (node [12984703] nil nil)) (node [7995391] nil nil)) nil))) (node [1397761,2795521] (node [4194271] nil (node [6152191,12535807] nil (node [7995391] nil nil))) (node [1397761,3405823] nil (node [1397761,4194271,6152191,7995391] nil nil))))) (node [499711,524287,783487,1048573,1397761,2795521] nil nil)) nil) nil))
set_option maxHeartbeats 0 in
theorem c5968 : Closed s5968 := forest5968.certify _

def forest5924 := (node [3061] (node [6007,15607,131071,49209343] nil (node [6121] (node [15607,131071,499423] (node [1554733,3405823] nil nil) (node [15607,131071,524287,1048573] (node [6152191] (node [12535807] nil nil) nil) nil)) nil)) (node [4831] (node [5503] (node [6007] (node [131071] (node [524287,16777183] (node [19633183] nil nil) nil) (node [154591,524287,1236727] nil nil)) nil) (node [6007,8191,15607,499423] (node [524287,1048447] nil (node [524287,1048573,3135487] nil nil)) (node [6007,8191,16381] (node [131071] (node [3135487] (node [3405823] (node [49209343] nil nil) (node [3995647] (node [33548287] nil nil) (node [4194271,33548287] nil (node [4194271,33554167] (node [54493183] nil nil) nil)))) (node [3405823] (node [4194271,19633183] nil (node [4194271,24412447] nil nil)) (node [3995647] nil nil))) (node [154591,1236727] nil (node [195967] (node [524287,1048573,3995647] nil nil) nil))) (node [8191] nil nil)))) (node [5503,6007,8191,15607] (node [48991,131071,499423] nil (node [48991,131071,1048447] nil nil)) nil)))
set_option maxHeartbeats 0 in
theorem c5924 : Closed s5924 := forest5924.certify _

def forest5923 := (graft c5924 (node [3061,4831] (node [5503,6007,8191,16381] (node [131071] (node [524287] nil nil) nil) (graft c5968 (node [5503,6121,9661] (node [12241,97927,524287,1397761] nil (node [12241,131071] (node [391711] (node [499711] nil (node [524287] (node [1048573] (node [6152191] (node [7995391] nil nil) nil) (node [1397761] (node [2795521] (node [6152191] nil nil) (node [4194271] nil nil)) nil)) (node [783421,1178641] nil (node [783421,1397761,2795521,3405823] nil nil)))) (node [499711] (node [524287,1048573] nil (node [524287,1397761,2795521] nil nil)) nil)) nil)) (node [5503,8191] nil (graft c6021 (node [6121] (node [8191,9661] (node [12241,15493] (node [131071] nil nil) (graft c6073 (node [12241,20983,97927] nil (node [12241,20983,131071,167863,262111] nil nil)))) (node [8191,12241,15493,16381,24481,131071,524287,3405823] nil (node [8191,12241,15493,16381,24481,131071,524287,4194271] (node [6152191,16777183] nil nil) (node [8191,12241,15493,16381,24481,154591] nil nil)))) nil)))))) (node [3061,5503,6007,6121,8191,12241,31231,524287] (node [1048447] nil nil) nil)))
set_option maxHeartbeats 0 in
theorem c5923 : Closed s5923 := forest5923.certify _

def forest5922 := (graft c5923 (node [1951,3061,3301] (node [4831] (node [6007] nil (node [6121] (node [8191,26407,262111] nil (node [12241] (node [15607] (node [131071,154591,391711,524287] nil nil) (node [26407,52813,97927,131071,154591,524287,1048573,4194271] nil (node [26407,52813,97927,131071,154591,524287,1236727] (node [2473453] nil nil) nil))) nil)) nil)) (node [5503,6007] nil (node [5503,6121,8191,16381] (node [131071,4194271,6152191] nil nil) (node [5503,6121,8191,26407,52813,131071] (node [524287,783487,1048447] (node [2096893,6152191] nil nil) nil) (node [5503,6121,12241] nil (node [6007,6121,12241] nil (node [6121,8191,12241,15607,16381] nil (node [6121,8191,12241,16381] (node [24481,26407,52813,131071,524287,1048573,8421463] nil (node [24481,26407,52813,131071,524287,1048573,11721607] nil (node [24481,26407,52813,131071,524287,1048573,12534271] (node [33548287] nil nil) nil))) nil)))))))) (graft c6158 (node [1951,3061,5503,6007,6121,8191,12241,15607,24481,131071,251263] nil (node [1951,3061,5503,6007,6121,8191,12241,15607,24481,131071,262111,405781] (node [524221] (node [524287,811561] nil nil) nil) (node [1951,3061,5503,6007,6121,8191,12241,15607,24481,131071,262111,499423] (node [524221,524287,572311] nil (node [524221,524287,624727] nil nil)) (node [1951,3301] (node [4831,5503,6007,8191,9661] nil nil) (node [3061,3301,4831,5503] (node [6007,6121,8191,9661] nil (node [6007,6121,8191,12241,16381] (node [26407,97927] (node [131071,154591,524287,1048573] nil (node [131071,154591,524287,1236727,2473453,7995391] nil nil)) nil) nil)) nil))))))))
set_option maxHeartbeats 0 in
theorem c5922 : Closed s5922 := forest5922.certify _

def forest5791 := (node [391711] (node [405157] nil (node [524221] (node [524287,4194271,16777183] (node [33554167,802224127] nil (node [33554167,1073733343] nil (node [33554167,1293429721] nil (node [33554167,1701791743] nil (node [33554167,1892747551] nil (node [33554167,2130434143] nil (node [33554167,2147483647] nil nil))))))) (node [783421] (node [1397761] nil (node [1994623,4194271] nil nil)) (node [1397761] nil nil))) (node [524287] (node [783421] (node [1048573] (node [236593141] (node [865599487] nil nil) nil) (node [1397761] (node [6267367,16777183] nil nil) (node [1994623] (node [4194271,6267367] (node [16777183] (node [1266520351] nil (node [1701791743] nil (node [1744827031] nil (node [2147483647] (node [2885156863] nil nil) nil)))) nil) nil) (node [2289247] nil nil)))) (node [1048573] nil (node [1397761] (node [1816831] nil nil) nil))) (node [770047] nil (node [783421] nil nil))))) (node [405157] nil (node [524221] (node [524287,572311] nil (node [524287,770047] (node [1397761] (node [1994623] nil nil) (node [1566847] nil nil)) (node [524287,1048573] (node [1397761] (node [1566847] nil (node [1816831] nil nil)) nil) (node [524287,1397761] (node [1566847,1816831] nil nil) nil)))) (node [524287,572311] (node [770047] nil nil) nil))))
set_option maxHeartbeats 0 in
theorem c5791 : Closed s5791 := forest5791.certify _

def forest5771 := (node [97927,131071,4194271] nil (node [97927,251263] nil (node [97927,262111] (node [524287] (node [1048573,1397761] nil (node [1397761] nil nil)) nil) (node [97927,524287] nil (node [131071] (node [251263] (node [262111] (node [524287,1994623] nil nil) (node [391711,524287] (node [770047] nil (node [783421] nil nil)) (node [391711,770047] nil (node [391711,783421,1048447,1397761] nil (node [524287] (node [770047] (node [1048447,1048573] nil nil) nil) nil))))) (graft c5791 (node [391711,405157] (node [524287,783421] (node [1048447] (node [1048573] nil nil) nil) nil) (node [391711,524287,572311] (node [770047] (node [783421,1048447] (node [1994623] nil nil) nil) (node [783421,1048447,1048573] nil (node [783421,1048447,1144621] nil nil))) (node [391711,524287,625663] (node [783421,1048447,1397761] nil nil) (node [391711,524287,770047] (node [783421,1048447] (node [1048573,1397761] (node [2795521] nil nil) (node [1048573,1994623] (node [2096893,4194271,6267367,6647623,33554167,200555743] nil nil) (node [1397761,1994623] nil nil))) nil) (node [391711,524287,783421,1048447] (node [1048573,1397761,1816831] (node [1994623,2096893,2795521] nil nil) nil) nil))))))) (node [251263] nil nil))))))
set_option maxHeartbeats 0 in
theorem c5771 : Closed s5771 := forest5771.certify _

def forest5770 := (graft c5771 (node [16381] (node [97927] (node [131071] (node [524287] (node [770047] nil (node [810367] nil (node [1048573] (node [3079627] (node [4194271,930047353] nil nil) nil) (node [1397761] (node [2795521] (node [4194271] nil nil) nil) nil)))) (node [810367] nil nil)) nil) (node [131071,147073] (node [391711] (node [524287] (node [783421] (node [1176583,6267367,16777183] (node [67108351] nil nil) (node [1397761] nil nil)) (node [1048573] nil (node [1176583] nil nil))) nil) (node [524287,572311,770047] nil nil)) (node [131071,202591] nil nil))) (node [24481,28387] nil (node [24481,50647] (node [101293,131071,524287] (node [810343,1397761] nil (node [1048447] nil (node [1048573] nil nil))) (node [101293,131071,770047] nil nil)) (node [28387] (node [50647,56773] nil (node [50647,101293,131071,262111] nil (node [56773] (node [97927,131071,202591] nil nil) nil))) nil)))))
set_option maxHeartbeats 0 in
theorem c5770 : Closed s5770 := forest5770.certify _

def forest5714 := (node [24481] (node [131071,154591] (node [524287] (node [11184127] (node [22368253] nil nil) (node [12534271] (node [16777183] nil nil) nil)) (node [810367] nil (node [1026667] nil (node [1048447] (node [1236727] nil nil) nil)))) (node [131071,202591] nil (node [131071,262111] (node [524221] nil (node [524287,625663,1048573,4194271,33554167,90166183,236535421] nil (node [524287,699007] (node [770047,16777183,22368223,236535421] nil nil) (node [524287,770047] nil (node [524287,810367] nil nil))))) (node [154591,202591] nil (node [154591,262111] (node [524221,524287] nil (node [524287] (node [699007] nil nil) nil)) nil))))) (node [50647] (node [97927,101293,131071,154591] (node [524287] nil nil) (node [97927,101293,154591] nil (node [101293] (node [131071,154591,262111,391711] (node [524221,524287] (node [783421] nil nil) (node [524287] (node [770047] nil nil) nil)) nil) nil))) nil))
set_option maxHeartbeats 0 in
theorem c5714 : Closed s5714 := forest5714.certify _

def forest5698 := (node [5503] (node [6121,15583,131071,154591] (node [1236727] nil nil) (node [6121,15583,131071,524287,572311] nil (node [6121,15583,154591] nil (node [8191] (node [9661,131071,202591] nil (node [9661,131071,262111,524221] (node [524287,625663] nil (node [524287,770047] nil nil)) (node [9661,131071,262111,524287,770047] nil nil))) nil)))) (node [6121,8191,9661] (node [50647] (node [101293,524287] (node [810343] nil nil) nil) nil) (graft c5714 (node [6121,8191,15583,16381,131071] (node [405157] nil (node [524287] (node [699007] (node [783487,1048573] nil nil) (node [770047] nil (node [783487] nil nil))) nil)) (node [6121,8191,15583,16381,154591,405157] nil (node [6121,8191,15583,16381,154591,524287] (node [567943] nil (node [699007] nil nil)) (node [6121,9661] (node [12241,15583,131071] (node [391711] nil (node [524287] (node [699007] nil (node [770047] (node [1994623,16777183] nil nil) (node [1004743] nil (node [1026667] nil (node [1048573] nil nil))))) nil)) nil) nil)))))))
set_option maxHeartbeats 0 in
theorem c5698 : Closed s5698 := forest5698.certify _

def forest5675 := (node [487,751] (node [4831] (node [15583,131071,1568767] nil (node [15583,131071,1620631] nil (node [15583,131071,1994623] nil (node [15583,154591] (node [524287] nil (node [1236727] nil nil)) nil)))) nil) (node [487,1531] (node [1663,4831] (node [8191,48991,262111,524287] nil (node [8191,131071] (node [154591,195967,262111] (node [524221,524287] nil (node [524287] (node [699007] nil (node [770047] nil nil)) nil)) (node [154591,262111,312643] nil nil)) nil)) (node [1663,5503,8191,28387,131071] nil (node [3061,3301] (node [6121] (node [8191] nil nil) nil) (graft c5698 (graft c5770 (node [3061,5503,6121,8191,15583,16381,28387,524287] nil (node [3301] (node [4831,5503,8191,15583,16381] (node [131071,154591,524287,1048573] nil nil) (node [4831,5503,8191,15583,26407,48991] (node [131071,154591,262111,524287] nil nil) (node [4831,5503,8191,15583,26407,52813,131071,154591,195967] (node [524287,1236727] nil nil) (node [4831,5503,8191,15583,26407,52813,131071,154591,262111,524221] nil nil)))) nil))))))) (node [751,1117,1531,3061] (node [4831] (node [6121] (node [12241,391711] nil nil) nil) (node [6007] (node [6121,8191,499711] nil (node [6121,8191,524287] (node [571903,1048447] nil nil) (node [6121,12241,31231,131071,391711] nil nil))) (node [6121,8191,12241,15493] nil (node [6121,8191,12241,24481] nil nil)))) (graft c5922 nil))))
set_option maxHeartbeats 0 in
theorem c5675 : Closed s5675 := forest5675.certify _

def forest5627 := (node [487,4831] (node [8191,524287] nil nil) (node [751] (node [1663] (node [4111] nil (node [4831,8191] (node [9661,91621] nil (node [9661,131071,190753] nil (node [16381] nil nil))) nil)) (node [1951,3301] (node [8191,15607] nil nil) (node [1951,4111,6007,8191] (node [131071,524287,1048447] (node [2096893,4194271] nil nil) nil) (node [1951,4111,6007,8221,131071] (node [524287] nil nil) (node [1951,4831] (node [6007] nil nil) (node [3301] (node [4111,4831,6007] (node [8191,131071] nil (node [8221,131071] nil nil)) (node [4111,4831,8191] (node [8221] (node [26407,91621] nil (node [26407,131071,154591] (node [262111] (node [524287] nil nil) (node [263071] (node [524287,2104567] (node [6152191] nil nil) (node [1048447] (node [1236727,2096893] nil nil) nil)) (node [499711] (node [524287,1048447] (node [1048573,1236727] nil (node [1052287] nil (node [1236727,2473453] nil nil))) nil) nil))) (node [26407,131071,262111,263071,524221,524287,1048573] nil (node [26407,154591] nil nil)))) nil) (node [4111,6007,8191,8221,26407] nil nil))) nil)))))) nil))
set_option maxHeartbeats 0 in
theorem c5627 : Closed s5627 := forest5627.certify _

def forest5549 := (node [572311,1048447] nil (node [625663] (node [1048447] nil nil) (node [770047] (node [851863] nil (node [1048447,1048573,1236727] (node [2473453,67108351] (node [127860223,1889718091] nil (node [127860223,2147477503] nil (node [127860223,2147483647] nil (node [195591937] (node [391183873] nil nil) (node [257239111,514478221,536866807] nil (node [257239111,514478221,1028956441] (node [2045763583] nil nil) (node [257239111,536866807] nil nil))))))) (node [2473453,67268671] (node [134537341] nil nil) nil)) (node [1048447,1236727] (node [1397761,2795521] nil nil) (node [1048573] nil nil)))) (node [933607] nil (node [1048447] (node [1048573,1236727,1397761,2473453] (node [2795521,4194271,127860223] nil (node [2795521,4194271,257239111] nil nil)) nil) nil)))))
set_option maxHeartbeats 0 in
theorem c5549 : Closed s5549 := forest5549.certify _

def forest5536 := (node [154591,249727,262111,770047] (node [1236727,2473453,67108351] (node [127860223] nil (node [257239111] nil nil)) nil) (node [154591,249727,262111,1236727] nil (node [154591,249727,388111] (node [524287] (node [770047] nil (node [1048447] nil (node [1236727] nil nil))) (node [572311] nil (node [770047] nil nil))) (graft c5549 (node [154591,262111] (node [366787] (node [524221] nil (node [524287] nil nil)) (node [388111] (node [524221] (node [572311] nil (node [1236727] nil nil)) (node [524287] (node [572311] nil (node [776221] nil (node [1236727] nil nil))) nil)) (node [524221,524287] (node [572311,1048573] nil (node [625663] nil (node [770047] (node [1236727] nil nil) (node [1048573] (node [1236727,1397761] nil nil) (node [1236727] nil nil))))) (node [524287] (node [572311] nil (node [625663] nil (node [770047] nil nil))) nil)))) (node [154591,366787] (node [388111,524287] (node [776221] nil (node [1048447] (node [1048573] nil nil) nil)) nil) (node [154591,388111] (node [524287,572311] (node [770047] (node [1048447] nil nil) (node [776221] nil nil)) (node [524287,770047] (node [776221] nil nil) nil)) (node [249727] (node [262111,388111,524221,524287,770047] nil nil) nil))))))))
set_option maxHeartbeats 0 in
theorem c5536 : Closed s5536 := forest5536.certify _

def forest5465 := (node [262111] (node [499711] nil (node [524221] (node [3405823] nil nil) (node [524287] (node [2288287] nil (node [3088087] nil (node [3405823] (node [4194271] nil nil) (node [4194271] nil nil)))) (node [770047] (node [1270531,4194271] nil nil) nil)))) (node [312643] (node [524287] (node [1048447] nil nil) nil) (node [335743] nil (node [388111] (node [499711,1048447] nil (node [524287] (node [770047] nil (node [776221] (node [3405823] nil nil) (node [1048447] (node [1178641] nil (node [2096893] nil (node [3104887] nil nil))) (node [1048573] (node [1178641] nil nil) nil)))) (node [770047] (node [776221] nil nil) nil))) (node [499711] (node [524287] (node [699007] nil (node [770047] (node [1048447] nil nil) (node [1048447] (node [1048573] (node [2096893] (node [81314047] nil nil) nil) nil) nil))) nil) (node [524287] (node [699007] (node [770047,1048447] nil (node [1048447,1048573] nil nil)) (node [770047] (node [1048447,1048573] (node [1178641,4194271,9429127] nil (node [1270531,4194271] (node [7995391] nil nil) (node [2096893] nil nil))) (node [1048447,1178641] nil nil)) (node [1026667,1048447] nil (node [1048447,1048573,1178641,1270531] nil nil)))) nil))))))
set_option maxHeartbeats 0 in
theorem c5465 : Closed s5465 := forest5465.certify _

def forest5460 := (node [151,191] (node [1117] nil (node [1663,4831] (node [8191,9661] (graft c5465 (node [183487] (node [262111] nil nil) (node [262111,312643] nil (node [262111,388111] nil nil)))) (node [8191,16381,20983] (node [167863] nil nil) nil)) (node [1951] (node [3301] (node [8191] (node [15607] (node [26407,262111] nil nil) (node [16381,26407,131071] (node [524287,770047,3995647] nil (node [524287,770047,4194271] nil (node [524287,1048573] (node [1816831] nil (node [3088087] nil nil)) nil))) nil)) nil) (node [4831] (graft c5536 (node [5503,8191,154591,249727] (node [262111,388111,524221] nil nil) (node [8191] (node [9661,15607,39103,131071] nil (node [9661,15607,39727] nil (node [9661,16381] nil nil))) nil))) (node [5503,8191,9931,15607] (node [16381,499423] nil (node [19861,131071,262111] (node [499423] nil nil) (node [28387,56773,131071] (node [262111] nil (node [454183] nil nil)) nil))) nil))) nil))) (graft c5627 (node [151,281] (node [1117] (node [1123,1951,4831,8191,15607] (node [131071,143743] (node [154591,499423] nil nil) nil) (node [1123,1951,4831,8191,16381,131071,143743,154591,249727,524287,1048573] nil nil)) nil) (graft c5675 nil))))
set_option maxHeartbeats 0 in
theorem c5460 : Closed s5460 := forest5460.certify _

def forest5319 := (node [5503,8191] (node [1048447,2096893] (node [6152191] nil nil) nil) (node [5503,9661] nil (node [6007] (node [8191] (node [98047] nil (node [131071] (node [154591] (node [499711] (node [1048447] nil nil) (node [524287] (node [1048447] (node [16777183] nil (node [25100287] nil nil)) (node [1048573] (node [7995391] nil (node [12867583] nil (node [25100287] nil nil))) (node [1236727] (node [4194271] nil (node [6749383] nil (node [7995391] (node [15990781] nil nil) nil))) (node [1237441] nil (node [1495231] nil (node [1568767,4194271] (node [7995391] nil nil) nil)))))) (node [566911] nil (node [1048447] (node [1236727] (node [1568767] nil (node [2096893] nil nil)) nil) nil)))) (node [210943] (node [524287] (node [1048447,1048573,2096893] (node [4194271,7401091] nil nil) nil) nil) (node [262111] (node [499711] nil (node [524221] (node [524287,1048573] nil nil) nil)) nil))) (node [154591,210943] (node [262111] (node [524287] nil nil) (node [524287] nil nil)) (node [154591,262111] (node [499711] (node [524221] nil nil) (node [524221] nil nil)) nil)))) nil) (node [8191,9661] (node [13183] (node [499711] nil (node [524287,1048447] (node [1048573] nil nil) nil)) (node [16381,98047] nil nil)) nil))))
set_option maxHeartbeats 0 in
theorem c5319 : Closed s5319 := forest5319.certify _

def forest5317 := (node [751] (graft c5319 (node [5503,6007,8191,31231,131071] (node [524287,1568767] nil nil) nil)) (node [823,4831] (node [5503,8191,9661] (node [131071] (node [262111] (node [524287] nil nil) (node [499711] (node [524287,1048447] nil nil) nil)) nil) nil) (node [1531,1951,3061] (node [4831,8191,131071] (node [154591] (node [210943,524287] (node [1236727] nil nil) (node [249727] (node [524287] (node [1048447,1048573] nil (node [1048447,1236727] nil (node [1048573] (node [1236727,2473453] (node [40356223] nil (node [54001663] nil (node [67108351] nil nil))) nil) nil))) nil) (node [262111] (node [524287] nil nil) (node [309823] nil (node [366787] nil nil))))) nil) (node [5503] nil (node [6121] (node [8191,16381,524287] nil (node [8191,28387] (node [56773,131071] (node [454183] nil nil) nil) (node [12241] nil nil))) nil))) (node [1531,1951,4831,5503,8191,13183] (node [16381] nil nil) (node [1531,1951,4831,5503,8191,15607] nil (node [1531,3061] (node [4831,5503] (node [6121,8191] (node [9661,12241] (node [524287] (node [770047] (node [1048447] nil nil) nil) nil) (node [9661,13183,131071] nil (node [11467] (node [12241,131071,154591] nil nil) (node [12241] (node [13183,97927] (node [131071,154591,262111] (node [524287] nil nil) nil) (node [16381] (node [31231,131071] nil nil) nil)) nil)))) nil) (node [4831,6121,8191,9661,12241,13183,16381] nil nil)) nil))))))
set_option maxHeartbeats 0 in
theorem c5317 : Closed s5317 := forest5317.certify _

def forest5300 := (node [257] (node [4111] (node [4831] nil (node [8191,8221] (node [13183] (node [524287] (node [1048447] (node [1048573] nil nil) nil) nil) (node [16381] (node [131071,183487] nil (node [131071,210943,263071] (node [524287,1048573] nil nil) (node [131071,263071] nil nil))) (node [28387,56773] nil nil))) nil)) (node [4831,8191,9661] nil nil)) (node [281,1951] nil (graft c5317 (node [487,563,4831,5503] nil (node [487,563,4831,8191,9007] nil (node [487,563,5503] nil (node [487,617] (node [2467,5503,8191,16381] nil nil) (node [487,751] (node [1811,5503,7243] nil (node [1811,6007] nil (node [2063] (node [4831,6007,8191,15583] (node [131071,154591,262111,524221] nil nil) (node [4831,8191,9661,13183,15583] nil nil)) (node [4831,5503] nil nil)))) (node [487,823] (node [1031,8191,15583,65983,131071] nil nil) (node [563,823,1951] nil (node [617] (node [751,1951,2467,4831] (node [6007] (node [8191,15607,131071,154591,262111] nil nil) nil) (node [751,1951,2467,4933,5503,8191,15607,131071,499423] nil nil)) (node [751] (node [823,1031,1951,4831,8191,15607] nil nil) nil))))))))))))
set_option maxHeartbeats 0 in
theorem c5300 : Closed s5300 := forest5300.certify _

def forest5206 := (node [131071] (node [262111] (node [6152191] (node [14941951,49217527] nil (node [14941951,67108351] nil nil)) nil) (node [283111] nil (node [524287,1048447] (node [1048573] (node [3995647] nil (node [4194271] (node [33554167,2147483647] nil (node [33554167,3825139711] nil (node [33554167,4091543551] nil nil))) (node [6152191,14941951] (node [49217527] (node [98435053] (node [119535607,2147477503] nil (node [119535607,2147483647,16366174207,32732348413] nil nil)) nil) nil) nil))) (node [1132447,6152191] nil (node [1685503] (node [2096893,14941951,16777183,67108351] nil (node [4194271] nil nil)) (node [2096893] nil nil)))) (node [524287,1048573] (node [1685503] nil nil) nil)))) (node [249727] nil nil))
set_option maxHeartbeats 0 in
theorem c5206 : Closed s5206 := forest5206.certify _

def forest5193 := (node [1523] nil (node [1951] (node [8191] (node [39503] (node [524287,1048447,2096893] nil nil) (node [48767] (node [131071] (node [3121087] nil nil) (node [249727] (node [524287,1048447] nil nil) (node [262111] (node [524221] nil nil) nil))) (graft c5206 (node [66047] (node [131071] (node [249727] (node [524287,6152191] nil nil) (node [262111] (node [524287] (node [4194271,16777183] (node [33554167,39845887,2147483647] (node [441843891487] nil nil) nil) (node [6152191] nil nil)) nil) nil)) nil) (node [115823,131071] (node [249727,262111] nil (node [249727,283111,463291,524287] nil (node [249727,463291,524287,926581,1048447,1048573] nil (node [262111] (node [283111] nil (node [463291,524221,524287,926581,1132447] nil nil)) nil)))) (node [131071] (node [190753] (node [249727] nil nil) (node [195071] nil (node [249727] nil nil))) nil)))))) nil) (node [2063] (node [6007,131071,524287] nil (node [8191] nil nil)) (node [2927] (node [5503] nil (node [6007,8191,46831,131071,524287] (node [1048447] (node [1685503] nil nil) nil) nil)) (node [5503] (node [6007] nil nil) nil)))))
set_option maxHeartbeats 0 in
theorem c5193 : Closed s5193 := forest5193.certify _

def forest5189 := (node [761,5503] (node [6007,8191,13183,131071,262111] (node [499711] nil nil) nil) (graft c5193 (node [911,1951] (node [8191] (node [13183] (node [15607,499423] nil (node [16381,131071] (node [932863,4194271] nil nil) nil)) (node [15607,16381] (node [131071,156691] (node [313381] (node [524287,626761,6152191] nil nil) nil) nil) (node [15607,26161,52321,131071,156691,262111] nil (node [15607,26161,52321,131071,156691,313381,499423,524287,626761,1048447] nil nil)))) nil) (node [911,3643,5503,6007,8191] (node [31231,524287] nil nil) (node [1031] (node [1951,6007,8191,13183,65983,131071,249727] (node [524287,1048447,1048573,2096893,4194271] nil nil) (node [1951,6007,8191,13183,65983,131071,262111,524221] (node [524287,1048573,67108351] nil nil) (node [1951,6007,8191,15607] nil (node [1951,6007,8191,16381] nil nil)))) (node [1523] (node [1951,5503,6007,6091,8191,15607,131071] (node [913063] nil nil) (node [1951,5503,6007,6091,8191,15607,194911] nil (node [1951,5503,6007,6091,8191,16381] (node [131071,296551] nil (node [131071,524287] nil nil)) nil))) nil))))))
set_option maxHeartbeats 0 in
theorem c5189 : Closed s5189 := forest5189.certify _

def forest5120 := (node [1951] (node [4943,79087,131071] (node [524287,770047] nil nil) (node [5503] nil (node [6143] (node [24571,131071,210943] nil nil) (node [8191,9887] (node [524287,1700563] nil nil) (node [8191,13183] (node [48767] nil (node [66047,131071] nil (node [116447] (node [131071,249727,262111,524287] nil (node [131071,262111] nil nil)) (node [131071] (node [144383] (node [249727,262111] (node [524287] nil nil) (node [262111] nil nil)) nil) nil)))) (node [8191,15607] (node [26161] nil (node [33023] (node [131071] (node [1048447,2113471,4194271,33554167,67631071] (node [2147483647] nil nil) nil) nil) (node [39551,131071] (node [262111] nil (node [499423] nil nil)) (node [48767] (node [131071,210943,262111] nil (node [131071,262111] nil nil)) (node [53147] nil nil))))) (node [8191,16381] (node [26161] (node [524287] nil nil) (node [33023] (node [131071,249727] nil (node [131071,524287] (node [770047,1048573,2113471,16907767] (node [33548287] nil nil) nil) nil)) nil)) (node [8191,18047] nil (node [8191,26161] (node [33023,52321,131071,249727,524287] nil (node [33023,52321,131071,262111,524221] (node [524287,2113471,4194271] nil nil) nil)) nil))))))))) (node [2063] (node [8191,16381,26161,52321,131071,499711,524287] (node [1048573,1674271] nil nil) (node [8191,16381,26161,52321,131071,524287] (node [528127,770047,4194271] nil nil) nil)) (node [2927] (node [5503,8191,13183] nil nil) nil)))
set_option maxHeartbeats 0 in
theorem c5120 : Closed s5120 := forest5120.certify _

def forest5017 := (node [1048573] (node [6681511] (node [751566847] nil (node [1577046271] nil (node [2046820351] nil nil))) (node [7995391] (node [67108351] (node [100646911] nil (node [255852511] (node [511705021] nil nil) nil)) (node [100646911] (node [106450111,255852511] nil nil) nil)) (node [10659871] nil (node [11184127] nil nil)))) (node [1132447,7995391] (node [16777183,36238303] nil nil) (node [1572607] (node [4194271,7995391] (node [16777183] (node [33554167,106450111,255852511] nil (node [33554167,135244201] (node [255852511,270488401] nil (node [255852511,511705021,636452863] nil (node [255852511,511705021,1023410041,1073733343,1262961151] nil nil))) nil)) nil) nil) (node [1685503] (node [2069503] nil (node [2096893] (node [31981567] nil (node [58424383] nil (node [67108351] nil nil))) (node [4194271] (node [6681511] nil (node [7995391] (node [9239071] nil (node [16777183] nil nil)) nil)) nil))) (node [2069503] nil (node [2096893,4194271] (node [7995391] nil nil) nil))))))
set_option maxHeartbeats 0 in
theorem c5017 : Closed s5017 := forest5017.certify _

def forest4979 := (node [262111] (node [6681511] nil (node [7995391] (node [67108351] (node [255852511] nil nil) (node [100646911] nil nil)) (node [9239071] nil (node [11184127] nil nil)))) (node [283111] (node [4194271,9059551] (node [25161727] nil nil) nil) (node [499711] (node [524287] (node [25161727] (node [63963007] (node [636452863] nil nil) nil) (node [26726047] nil (node [33292033] nil (node [45083263] nil (node [63963007] (node [67108351,100646911] nil nil) nil))))) (node [770047,1572607,63963007] (node [67108351] nil nil) (node [770047,1685503] (node [25161727] nil nil) (node [1048447] (node [1685503] nil nil) nil)))) (node [524287] (node [699007] nil (node [770047,1572607] nil (node [770047,1685503] (node [7995391] (node [25161727] nil (node [67108351] nil nil)) (node [16777183] nil nil)) (node [1026667] (node [1048447] nil nil) (graft c5017 (node [1048573] (node [1132447] nil (node [1572607] (node [4194271,7995391] (node [15990781] (node [33554167,135244201] nil nil) nil) nil) (node [1685503,2069503,67108351] nil (node [1685503,3120643] nil (node [1685503,4194271] (node [7995391] (node [9239071] nil (node [11184127] nil nil)) nil) nil))))) nil)))))) (node [699007] nil (node [770047] (node [1048447,1132447] nil (node [1048447,1572607,1685503,2096893] (node [135244201] nil nil) nil)) nil))))))
set_option maxHeartbeats 0 in
theorem c4979 : Closed s4979 := forest4979.certify _

def forest4978 := (graft c4979 (node [154723] (node [499711] nil (node [524287,1048447] nil nil)) (node [155383] (node [262111] nil (node [499711] (node [524287] nil nil) (node [524287] (node [699007] nil (node [770047] (node [1048447,1048573] nil nil) (node [1048447,1048573] nil nil))) nil))) (node [183487,366973] nil (node [262111] (node [283111] nil (node [499711] (node [524221,524287,770047] nil nil) nil)) nil)))))
set_option maxHeartbeats 0 in
theorem c4978 : Closed s4978 := forest4978.certify _

def forest4913 := (node [6143] (node [524287,1048573] (node [1685503,2147483647] nil nil) (node [524287,1397761] nil nil)) (node [8191] (node [31231] (node [131071] (node [262111] nil (node [374771] nil (node [524287] (node [749543] (node [1048573] nil nil) (node [770047] (node [786431] nil (node [1048447] (node [4194271,16777183] (node [33554167,73924511] (node [1073733343] nil nil) nil) nil) (node [1048573,4194271] nil (node [1397761] nil nil)))) (node [786431] (node [1048573] nil nil) (node [1048447] (node [1048573] nil (node [1155071] nil (node [1397761] (node [1685503,4194271] (node [16777183,33554167,316874563] nil nil) (node [2096893] nil nil)) nil))) (node [1048573] (node [1397761,1685503] nil nil) nil))))) (node [749543] nil (node [770047] nil nil))))) (node [144383] nil (node [154723,524287] nil (node [262111] (node [524221] nil nil) nil)))) (node [34403,131071,524287] nil (node [39503] (node [131071,262111] (node [524221] nil nil) nil) (node [58271] (node [131071,154723] nil nil) nil)))) nil))
set_option maxHeartbeats 0 in
theorem c4913 : Closed s4913 := forest4913.certify _

def forest4907 := (node [4937] (node [8191,131071] (node [183487] (node [315967] nil nil) (node [262111] nil nil)) nil) (graft c4913 (node [6143,8191] (node [16381,499711] (node [63963007,100646911] (node [127926013,2147483647] (node [4261412863] nil nil) nil) nil) (node [16381,524287] (node [7995391] nil (node [9239071] nil (node [13363711] nil (node [14915203] (node [16777183] nil nil) (node [16777183] (node [19886533] nil (node [23982271] nil (node [26612527] nil (node [31981567] nil nil)))) (node [19886533] nil nil)))))) (node [16381,699007] nil (node [16381,770047] (node [1685503,7995391] (node [100646911,255852511] nil nil) nil) (graft c4978 (node [20983] (node [131071] (node [167863] nil nil) nil) (node [24571] (node [52201] nil (node [131071,154723] (node [208807] nil (node [262111,524221] nil (node [262111,524287] (node [786271,1237783] nil nil) (node [335743] nil nil)))) (node [131071,183487] (node [262111] (node [366973] nil (node [524287] nil nil)) (node [283111] nil (node [366973,524287,699007] nil nil))) (node [131071,208807] nil (node [131071,262111,283111] (node [499711,524221,524287,786271] nil nil) nil))))) (node [31231,52201,131071] (node [524287,770047] nil nil) nil)))))))) (node [7283] nil (node [8191] (node [15493] nil (node [16381] nil nil)) nil)))))
set_option maxHeartbeats 0 in
theorem c4907 : Closed s4907 := forest4907.certify _

def forest4848 := (node [66047] nil (node [79103] (node [131071,262111,524221] (node [81001471,1262961151] nil nil) (node [131071,262111,524287] (node [81001471,1262961151] nil (node [81001471,1574961151] nil (node [90166183] nil nil))) (node [131071,524287] nil nil))) (node [116537] (node [131071,210943] (node [524287,699007] nil nil) (node [131071,262111] nil nil)) (node [131063] nil (node [131071] (node [155383] (node [190753] (node [262111] nil nil) (node [196583] nil (node [210943] (node [262111] (node [524287] (node [780287] nil (node [1048573,4194271] (node [6152191,11992703] nil nil) nil)) nil) (node [374771] nil (node [524287] nil nil))) (node [262111] (node [374771] nil (node [524221] nil nil)) nil)))) (node [190753] nil nil)) (node [155383] nil nil))))))
set_option maxHeartbeats 0 in
theorem c4848 : Closed s4848 := forest4848.certify _

def forest4794 := (node [52321] (node [2511407] nil nil) (node [91621] nil (node [116537] (node [131071,499711] nil (node [131071,524287,1048447,2096893] (node [7995391] nil nil) (node [131071,524287,1048447,4194271] (node [6152191,7995391,13394431] nil nil) (node [131071,524287,1048573] (node [1864591] nil (node [4194271,6152191,7995391,13394431] nil nil)) nil)))) (node [131071] (node [155383] (node [196583] nil (node [262111] (node [524287] (node [90166183] (node [721329463] nil nil) nil) nil) (node [335743] nil (node [374783] nil (node [499711] (node [524287,1048447] (node [2096893] (node [4194271,8999383] nil (node [6152191] nil nil)) nil) nil) (node [524287] (node [528383,1048447,2096893,4194271] nil (node [786431] nil nil)) nil)))))) (node [262111] (node [288383] (node [524221] nil nil) (node [313931] (node [524221,524287,1048573,4194271] nil nil) (node [499711] nil nil))) nil)) nil))))
set_option maxHeartbeats 0 in
theorem c4794 : Closed s4794 := forest4794.certify _

def forest4707 := (node [131071] (node [499711,3340927] nil (node [499711,4194271,6152191] (node [8999383] nil (node [13363711] nil nil)) (node [524287] (node [1864703] nil (node [3100127] nil (node [3145721] (node [4194271] nil (node [6152191,7995391] (node [13394431] nil nil) nil)) (node [3340927] (node [4194271] (node [13394431] (node [16777183] nil nil) nil) (node [6152191,7995391] (node [16777183] nil nil) nil)) (node [4194271] (node [4226297] nil (node [6152191] (node [7995391] (node [8454143] (node [33548287] nil nil) (node [8999383] (node [15990781] nil (node [16777183] nil (node [33548287,33554167,255852511] nil (node [33548287,49217527] nil (node [33554167,49217527,98435053,255852511] nil nil))))) (node [13363711] nil (node [13394431,15990781] nil (node [13394431,16777183] (node [33554167] (node [196870111] nil nil) nil) (node [15990781,16777183] nil (node [16777183] nil nil))))))) (node [8454143] (node [13394431] (node [16777183] nil nil) nil) (node [8999383] nil nil))) (node [7995391] nil nil))) nil))))) (node [528383] nil nil)))) nil)
set_option maxHeartbeats 0 in
theorem c4707 : Closed s4707 := forest4707.certify _

def forest4705 := (node [20983] nil (graft c4707 (node [26573,131071] (node [524287,1048573,6152191,7995391,19886533] nil (node [524287,1048573,6152191,7995391,33548287] (node [67108351] nil nil) (node [524287,1048573,6152191,7995391,49217527,67108351] nil nil))) (node [31231] (node [131071] (node [156971] nil (node [190753] (node [524287] (node [749543] nil nil) nil) (node [195071] nil (node [208807] nil (node [210943] (node [524287,528383] nil (node [524287,1048573] nil nil)) (node [262127] nil (node [288383] nil (node [374771] nil (node [500167] nil nil))))))))) nil) (node [33023] (node [131071,190753,500167] nil (node [131071,210943] (node [499711,524287,1048573,2113471,4194271,6152191,33548287,33554167] nil (node [499711,524287,1048573,2113471,4194271,6152191,33554167] (node [49217527,63963007] nil (node [49217527,67631071] nil (node [63963007,67631071] nil nil))) (node [499711,524287,1048573,2113471,4194271,6152191,49217527] nil nil))) nil)) (node [39551] nil (node [48767] nil (node [50263,52201] nil (node [52201] nil nil)))))))))
set_option maxHeartbeats 0 in
theorem c4705 : Closed s4705 := forest4705.certify _

def forest4655 := (node [31231] (node [699007] nil (node [1048447] nil nil)) (node [33023] (node [524287,1048447] nil nil) (node [48767,131071] (node [499711] (node [524287,1048447,2096893] nil (node [524287,1048573] nil nil)) nil) (node [52201] (node [131071] (node [195071] nil (node [262111] (node [524287] (node [1048573] (node [6152191] (node [49217527] nil nil) (node [6433303] nil (node [7995391] (node [26726911,67108351,100650623,255852511,511705021,536866807] nil nil) nil))) nil) nil) (node [288383] (node [524287,1048447] nil nil) (node [316391] (node [524287,1048447,2096893] nil nil) (node [374783] (node [524287,1048447,1048573,5996527] nil nil) (node [499711] (node [524287,786431,1048447] nil (node [524287,1048447] (node [1048573,2096893,4194271] nil nil) nil)) nil)))))) (node [190753] nil nil)) (node [58271] (node [131071] (node [233083] (node [262111] nil (node [524287] (node [1048447] (node [1048573,2096893] (node [4194271] nil nil) nil) nil) nil)) (node [262111] (node [524221] (node [524287,1048573,6152191] (node [10022611] nil nil) nil) nil) nil)) nil) (node [66047] nil (node [91621,131071] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c4655 : Closed s4655 := forest4655.certify _

def forest4648 := (node [9887,131071] (node [4194271] (node [6152191,7995391] nil nil) nil) (node [9887,190753] nil (node [9887,262111] (node [499711] nil nil) (graft c4655 (node [15493] (node [33023] (node [131071,262111] nil (node [131071,500167] nil nil)) nil) (graft c4705 (node [19423] (node [20983] (node [131071] (node [524287] nil (node [786431] nil nil)) (node [155383] nil (node [167863] (node [524287,786431] nil nil) (node [210943] nil (node [262111] nil nil))))) (graft c4794 (node [26573] (node [106291] (node [131071] (node [524287,1048447,2096893] (node [67108351] nil nil) (node [524287,1048447,3401311] (node [6152191,49217527] nil (node [7995391] nil nil)) (node [524287,1048447,4194271,6152191] (node [13605247] nil (node [16777183,33554167] nil nil)) (node [524287,1048573] (node [3401311] (node [6152191] (node [49217527] nil nil) nil) (node [4194271,6152191] (node [13605247] nil nil) nil)) nil)))) nil) (node [131071] nil nil)) (graft c4848 (node [33023] (node [91621] nil (node [131071,155383,190753,262111] nil (node [131071,155383,210943] nil nil))) (node [48767] nil nil)))))) (node [20983] (node [26161,52321] nil nil) (node [26161] (node [31231] (node [52321,131071] (node [208807] (node [262111,524287] nil nil) nil) nil) nil) nil)))))))))
set_option maxHeartbeats 0 in
theorem c4648 : Closed s4648 := forest4648.certify _

def forest4604 := (node [19423] (node [131071] (node [155383] (node [524287] (node [1048573] (node [4194271] (node [7995391] (node [25161727] (node [1574961151] nil nil) (node [33554167,100646911] (node [1574961151] nil (node [2147477503] nil (node [2147483647] nil nil))) (node [33554167,213807007] nil (node [33554167,255852511] nil nil)))) (node [11184127] (node [22368253] nil nil) nil)) (node [4499863] nil (node [6152191] (node [7995391] (node [11184127] nil (node [15990781,49217527] nil nil)) nil) nil))) (node [1572607,4194271,6152191] nil nil)) nil) (node [210943] (node [499711] (node [524287,1572607] nil nil) nil) nil)) nil) (node [20983] nil (node [24571] (node [50263] nil (node [52201] nil nil)) (node [26161] (node [52201,131071,524287] nil (node [52321,131071,524287,1048573] (node [1572607,4194271] nil (node [1572607,6152191] (node [6697087,49217527] nil (node [7995391] (node [26788351] (node [67108351] (node [196870111] nil nil) nil) nil) nil)) (node [1674271,6152191] nil (node [3340927] nil nil)))) nil)) nil))))
set_option maxHeartbeats 0 in
theorem c4604 : Closed s4604 := forest4604.certify _

def forest4560 := (node [19423] (node [116537] (node [499711] nil nil) (node [131071] (node [210943] (node [786431] nil (node [1153343] nil nil)) (node [262127] nil (node [335743] (node [524287,1048573] nil nil) (node [374783,524287,1048573] (node [4194271,5996527] nil nil) (node [499711] (node [524287,566911] (node [4194271,16777183] nil nil) (node [524287,576671] nil (node [524287,699007] nil (node [524287,932303] nil (node [524287,1048573] (node [1153343,4194271,33554167,63963007] nil (node [1237441] (node [4194271,26726047] nil nil) nil)) nil))))) (node [524287] (node [528383] nil (node [566911] nil (node [699007,786431] nil nil))) nil)))))) (node [144167] nil (node [155383] (node [195071] nil (node [210943] nil (node [499711] nil nil))) nil)))) (node [20983] (node [131071,167863] nil nil) (node [26161] (node [52321] (node [131071] (node [7995391] (node [26788351] nil nil) nil) (node [208807] nil nil)) (node [58271] nil nil)) (node [31231] (node [48767] nil (node [52201] nil nil)) nil))))
set_option maxHeartbeats 0 in
theorem c4560 : Closed s4560 := forest4560.certify _

def forest4550 := (node [751,4943] (node [52201,131071] (node [524287,4194271] nil nil) nil) (node [751,5503] (node [26161] (node [131071,499711] nil nil) (node [31231,131071] (node [190753] nil (node [210943] nil nil)) nil)) (graft c4560 (graft c4604 (node [751,7283] nil (graft c4648 (node [751,9011] (node [19423,26161] nil nil) (node [761] (node [5503,19423,131071,210943] nil (node [8191] (node [16381,19423] (node [131071,155383] (node [4194271] nil nil) (node [131071,210943] (node [524287] (node [7995391] (node [33548287,67108351] nil nil) nil) nil) (node [155383] nil nil))) (node [19423] nil nil)) nil)) (graft c4907 (node [1031] (node [1951,15607] nil (node [1951,19423] (node [65983,131071] nil nil) nil)) (graft c5120 (node [1523] (node [1951,5503,8191,13183,131071] (node [249727,524287,4194271] nil (node [262111,524287] nil nil)) (node [1951,6091,8191,13183] (node [52201,131071,524287] nil nil) (node [1951,6091,8191,15607] nil nil))) nil))))))))))))
set_option maxHeartbeats 0 in
theorem c4550 : Closed s4550 := forest4550.certify _

def forest4483 := (node [98047] (node [262111] (node [524287] (node [1048573,7313407] nil nil) nil) (node [457087] nil nil)) (node [131071,210943,262111] nil (node [131071,210943,457087] nil (node [131071,210943,499711] (node [524287,1568767] nil nil) (node [131071,210943,524287] (node [1048447] (node [1048573,1568767,7995391,15990781,468058111] nil (node [1048573,2096893] nil (node [1397761] (node [1568767] nil (node [2096893,4194271] nil (node [2795521] nil nil))) nil))) (node [1048573,1397761,1568767] nil nil)) (node [131071,262111] (node [457087] (node [524221] nil (node [524287,1048573] nil (node [524287,1397761,2795521] (node [4194271,7995391] nil nil) nil))) (node [499711] (node [524221,1397761,1568767] nil (node [524287,1048573] nil (node [524287,1397761,1568767] nil (node [524287,1397761,2795521,4194271] nil nil)))) (node [524221,524287,1048573] (node [1397761,25100287] nil (node [1495231] nil (node [1568767,7313407,50200543] nil (node [1568767,7995391] (node [50200543] (node [67108351,536866807] nil nil) nil) (node [2942503] nil (node [4194271] nil nil)))))) (node [524221,524287,1397761] (node [1495231] nil (node [1568767,2795521] (node [50200543] nil nil) (node [1568767,4194271] nil (node [2795521] (node [4194271] (node [5591041,7995391] nil (node [7313407] nil nil)) nil) nil)))) nil)))) (node [131071,457087] (node [499711,524287,1048447,1048573,1568767] nil nil) nil)))))))
set_option maxHeartbeats 0 in
theorem c4483 : Closed s4483 := forest4483.certify _

def forest4461 := (node [383] (node [1951,13183] (node [131071] (node [249727] nil (node [296551] nil (node [366787,524287] nil (node [418303] nil (node [453643] nil (node [500953,524287] (node [1048573,64121983] nil (node [1568767] nil nil)) (node [524287] (node [576031] (node [1048573,4194271] nil nil) (node [770047] (node [1048573,1568767] nil nil) nil)) nil))))))) nil) (node [1951,15607,98047,131071] (node [499423] (node [524287,770047] (node [1048573,4194271,33554167] (node [54001663] nil nil) nil) nil) nil) (graft c4483 (node [3571,8191,13183] nil nil)))) (node [487] (node [1031] (node [8191,16381] nil (node [8191,26161,65983] nil nil)) (node [1523] (node [6091,8191,13183,15583,16381,131071] (node [194911] nil (node [500953] nil nil)) nil) nil)) (node [563,823,5503] nil (node [563,823,8191] (node [16381] (node [42787,131071,524287] nil nil) nil) (node [563,1951,2251,5503] (node [8191,13183,15607] (node [72031,131071,144061] (node [499423,524287] nil nil) nil) nil) (graft c4550 (node [617] (node [751,8191] (node [9871] (node [37087,131071] nil nil) (node [15493,16381] (node [131071,524287] (node [1983103,4194271,6152191] nil nil) nil) (node [16381] nil nil))) (node [1951] nil nil)) (graft c5189 (node [823] (node [911,1951,5503,8191,15607] (node [131071,262111] (node [524221] nil nil) (node [131071,499423] nil nil)) (node [1523] (node [1951,3571,5503,6091,8191,15607] nil nil) nil)) nil)))))))))
set_option maxHeartbeats 0 in
theorem c4461 : Closed s4461 := forest4461.certify _

def forest4363 := (node [1531] (node [3061] (node [8191] (node [524287] (node [1685503] (node [38273023] nil (node [50145301] nil nil)) nil) (node [1048447] nil nil)) (node [9343] (node [131071,134683] nil nil) (node [15583,19751] nil nil))) (node [4937,8191,9343,131071] (node [195967] (node [315967,524287,1048447,2096893,4194271,10110943] nil nil) nil) (node [4937,8191,15583] (node [18541,262111] nil (node [18541,315967] nil nil)) (node [4937,8191,16381] (node [18541,131071,524287] nil nil) (node [5843] (node [8191,9343,23371] (node [131071,1685503] nil (node [131071,3135487,4194271,33554167,100335583] nil (node [262111] nil nil))) nil) (node [6143] (node [8191,9343,24571,131071] (node [144847,524287] (node [786271] nil nil) (node [195967] (node [524287,786271] nil nil) (node [262111,524221,524287,786271,1048573,1685503] (node [3135487,4194271,33554167,306151423] nil nil) nil))) (node [8191,15583,16381,48991] nil (node [8191,15583,18541] (node [24571,262111] (node [524287] nil nil) nil) (node [8191,16381,18541] (node [24571,131071,524287] nil nil) nil)))) (node [8191] (node [8447] (node [9343] nil nil) nil) nil))))))) nil)
set_option maxHeartbeats 0 in
theorem c4363 : Closed s4363 := forest4363.certify _

def forest4354 := (node [487] (node [617] (node [2467] (node [8191] (node [9343,16381,524287,1048573] nil (node [15583] nil nil)) nil) nil) (node [761,1531,8191] (node [13183] nil nil) (graft c4363 (node [1523] (node [1531,3061,6091] (node [6121,8191,9343,12241,24481] nil (node [6121,8191,9343,15583] nil (node [6121,8191,12241] (node [13183,15583,131071] (node [524287,1048447] (node [1994623] nil (node [2096893] nil nil)) (node [524287,1048573,1994623] nil nil)) (node [13183,15583,149503] nil (node [13183,15583,194911] nil (node [13183,15583,262111] nil (node [13183,16381] (node [131071] (node [268003] nil (node [391711] (node [524287,783421,1048573] (node [30795487] nil nil) nil) nil)) nil) (node [15583] (node [16381,97927,131071] (node [194911] (node [524287,1994623] nil nil) (node [210943,524287,1048573,1994623] (node [12474367] nil nil) nil)) (node [16381,131071] (node [149503,194911] (node [391711,524287,783421,1994623,4194271] nil nil) (node [194911,210943] nil nil)) nil)) nil)))))) nil))) nil) nil)))) (node [617,1531,1951] nil (node [761,823,1531,1951,3061,6121] (node [8191,16381] nil nil) (node [761,823,1531,2683,3061,6121,8191,9343] nil nil))))
set_option maxHeartbeats 0 in
theorem c4354 : Closed s4354 := forest4354.certify _

def forest4255 := (node [48767] nil (node [67231] (node [131071] (node [249727,524287] nil (node [524287] (node [537847,780287] nil (node [537847,786431] nil (node [537847,1048573] (node [1075693,3995647] (node [4194271,33554167,137688703] (node [2147477503] nil (node [2147483647] nil nil)) nil) nil) nil))) nil)) (node [149503] nil nil)) (node [74167] (node [85843] nil (node [131071,249727] (node [524287,1048573] (node [1685503] nil nil) nil) (node [131071,268927] (node [524287,537853] nil nil) nil))) (node [85843] (node [131071,149503] nil nil) (node [120157] (node [131071,249727,268927,524287] nil nil) (node [131071] (node [144847] (node [149503,388111] nil nil) nil) nil))))))
set_option maxHeartbeats 0 in
theorem c4255 : Closed s4255 := forest4255.certify _

def forest4254 := (graft c4255 (node [2683] (node [8191] (node [28031] (node [131071] nil nil) (node [36671] (node [120157] nil (node [131071] (node [146683] (node [524287] nil nil) nil) nil)) (node [39503,131071] nil nil))) nil) (node [2927] (node [8191,16381] (node [131071] (node [149503] nil nil) nil) (node [8191,18541,67231] nil nil)) (node [4201,6143] (node [8191,120157,131071] (node [524287,4194271,16777183] nil nil) (node [8191,131071] (node [149503] (node [499711] nil (node [524287] (node [1048447,1572607] nil (node [1048447,1685503] nil (node [1048573] nil nil))) nil)) (node [262111,499711] (node [524221,524287,1048573,63963007] nil (node [524221,524287,1048573,67108351] nil (node [524221,524287,1572607,4194271,16777183] nil (node [524221,524287,1685503] nil nil)))) nil)) nil)) (node [4201,8191] (node [9343,15493] (node [131071] nil nil) (node [9343,16381,131071] (node [316031] nil (node [393143] nil (node [499711] (node [524287,786431] nil (node [524287,896927] nil (node [524287,1048573] nil nil))) (node [512521] nil nil)))) nil)) (node [4583] nil (node [4937] nil (node [6143] (node [8191,9343,16381,24571,31231,131071,388111] nil nil) nil))))))))
set_option maxHeartbeats 0 in
theorem c4254 : Closed s4254 := forest4254.certify _

def forest4206 := (node [617] (node [8191] (node [131071] (node [223087] (node [1048447,2096893,4194271,10108927,33554167] nil nil) (node [262111] (node [499711] nil (node [524221,4194271] (node [7995391] nil nil) (node [524287] (node [4194271] (node [5722111] nil (node [7995391] (node [10108927,16777183] nil nil) nil)) nil) nil))) (node [388111] (node [499711] (node [1048447,2096893] nil nil) (node [524287,776221,4194271] nil (node [524287,1048447] (node [2096893] (node [4194271] (node [10108927] (node [33554167,198712831] nil nil) nil) nil) (node [3104887,4194271] nil nil)) (node [524287,1048573] (node [3104887,4194271,6209773] nil nil) nil)))) (node [499711] (node [524287,892351,1048573] nil (node [524287,1048447,1048573] (node [2096893,612366631] nil (node [2096893,738197503] nil (node [2096893,1476212671] nil (node [4194271] nil nil)))) nil)) nil)))) (node [149503] (node [388111] nil nil) (node [157951] (node [223087] nil (node [262111,524287] nil (node [268927] nil (node [388111] (node [524287,776221,1048447] nil (node [524287,1048447] nil nil)) nil)))) (node [262111] nil nil)))) (node [9871] (node [67231] nil nil) nil)) (node [761] (node [4201,8191,16381] nil nil) (graft c4254 nil)))
set_option maxHeartbeats 0 in
theorem c4206 : Closed s4206 := forest4206.certify _

def forest4198 := (node [71,73,103,1951,8191,9343] nil (node [71,73,127] (node [487] (node [2287] nil (node [3301,8191] (node [15583,16381] nil nil) nil)) nil) (node [73] (graft c4206 (node [103,127,197] (node [787] (node [1951,8191] (node [131071] nil nil) nil) (node [823,1951,8191,18541,131071,524287,1048447] nil nil)) (node [103,127,263,383] (node [1951,16831] nil nil) (node [103,127,263,487,1051] (node [6143] (node [131071,149503] nil nil) (node [8191] (node [18541] (node [524287,1048447] (node [1605151] nil nil) nil) (node [26161,131071] nil nil)) (node [9343] nil nil))) (node [103,127,263,487,1523,6091] nil (node [103,127,263,617] (node [1051,2467,8191,16381] nil nil) (node [103,127,263,761] (node [823,1951,8191,120157] nil nil) (node [103,127,263,823,1051,1523,6091,8191,16381,131071] nil (node [103,127,263,823,1051,1951] (node [4937] nil (node [6143,8191,9343,16381] (node [24571,131071,524287,1048573] nil nil) nil)) (graft c4354 (node [103,131] (node [191,523] nil (node [383,487,823,1531,3061,6121] (node [8191] (node [15583] (node [131071] (node [524287] nil nil) nil) nil) nil) (node [383,523] (node [823,1531,1951,8191,9343,16381] nil (node [823,1531,3061,6121,8191,9343] (node [12241,66943,131071,391711] nil nil) nil)) nil))) nil))))))))))) nil)))
set_option maxHeartbeats 0 in
theorem c4198 : Closed s4198 := forest4198.certify _

def forest4123 := (node [1033] (node [8191] (node [13183,131071] (node [524287] (node [2029567] (node [4194271] (node [16777183] nil nil) (node [4198111] nil nil)) nil) (node [786431] nil (node [793343] nil nil))) (node [13183,149503] nil (node [13183,262111] nil (node [16381] (node [74167] nil (node [90227] nil nil)) nil)))) (node [8263] (node [13183,131071,524287] (node [1048573] (node [1057663] nil nil) nil) (node [18541] nil (node [26161] nil nil))) nil)) nil)
set_option maxHeartbeats 0 in
theorem c4123 : Closed s4123 := forest4123.certify _

def forest4067 := (node [5827] (node [8191,131071] nil nil) (node [6091] (node [8191,63487] (node [120157] nil (node [131071] (node [524287] (node [770047] nil (node [1048447,1048573] nil nil)) nil) (node [194911] nil nil))) (node [8191,99571,131071] (node [262111] nil nil) (node [8191,120157] (node [131071] (node [194911,253951] (node [524287] nil nil) (node [253951] (node [262111,524221] nil nil) nil)) nil) (node [8191,131071,144847] (node [149503,253951] nil (node [194911,253951,507901] (node [524287,24948607] nil nil) (node [194911,262111] nil (node [253951] (node [262111,524221] (node [524287,770047] nil nil) nil) nil)))) (node [8191,131071,149503] (node [154723] nil (node [194911] (node [253951,507901] nil (node [253951,524287] (node [1048447,1685503] nil nil) (node [262111,524221] nil nil))) (node [253951,262111] (node [524221] nil nil) nil))) (node [8191,131071,154723] (node [194911] (node [253951,524287,1048447] (node [1048573] nil nil) nil) nil) (node [8191,131071,194911] (node [253951,262111,507901,524221] (node [524287,1048573,4194271,24948607] nil nil) (node [253951,262111,524221] nil nil)) (node [8191,144847] (node [149503,194911] nil nil) (node [8191,149503] nil nil))))))))) (node [8191,9343,16381,131071] nil nil)))
set_option maxHeartbeats 0 in
theorem c4067 : Closed s4067 := forest4067.certify _

def forest4019 := (node [7933,8191,9343] (node [13183] (node [131071] (node [4194271] nil (node [6152191] nil nil)) (node [262111,524221,524287] nil (node [262111,524287] (node [1015423,1048573,6152191] nil nil) nil))) (node [16381] nil (node [24571] (node [26161,524287] (node [1015423] nil nil) nil) (node [26161,52321,63463,131071,524287] (node [1048447] (node [6152191] (node [16777183,26788351] (node [738197503] nil nil) (node [25161727] nil nil)) nil) (node [1048573] (node [6152191] (node [25161727,26788351] nil nil) nil) nil)) nil)))) (node [7933,8191,13183,16381,18541] nil (node [7933,8191,13183,16381,24571,131071] (node [190753] nil (node [524287] (node [720763] (node [1015423] nil nil) (node [786271,1015423] (node [1048573,3348481] (node [6152191,33548287] (node [49217527] (node [67108351,536866807] nil nil) nil) (node [6152191,38273023] nil nil)) (node [1048573,4194271] (node [6152191] (node [8123383] nil (node [13393927] (node [33548287] nil (node [33554167,49217527] nil nil)) (node [30795487] (node [33548287] nil nil) nil))) nil) nil)) nil)) nil)) (node [7933,8191,13183,18541] (node [24571,63463] nil nil) (node [7933,8191,16381] nil nil)))))
set_option maxHeartbeats 0 in
theorem c4019 : Closed s4019 := forest4019.certify _

def forest3962 := (node [8191] (node [8447,16381] (node [131071] nil (node [210943] nil nil)) (node [8447,18541] (node [131071] (node [262111,524287] nil nil) nil) (node [8447,26161,52321] (node [131071,524287] (node [1048447,2096893] nil nil) nil) (node [9343] (node [13183] (node [262111] nil (node [349051] nil (node [524287] (node [761567] nil (node [786431] (node [1015423] nil nil) (node [896927] nil (node [1015423] (node [1048447,3145721] nil (node [1048573] nil nil)) (node [1048447] (node [1048573] (node [2096893,92263291] nil nil) nil) nil))))) nil))) (node [16381,63463] (node [524287] (node [720763] (node [16777183] nil nil) (node [896927] nil (node [1237441] nil nil))) nil) (node [16381,131071] (node [144167] (node [524287,720763] nil (node [524287,1015423,1048573,2306671] (node [4194271,33554167] (node [738197503] nil nil) (node [7698631] nil nil)) nil)) (node [195071] nil (node [210943] (node [524287] nil nil) nil))) (node [16763] nil (node [18127,63463] nil (node [26161] (node [52321] (node [63463,262111] nil (node [131071] (node [144167,262111,524287] nil nil) nil)) nil) nil)))))) (node [9887] (node [16381] nil nil) (node [13183] nil (node [16381] nil nil))))))) nil)
set_option maxHeartbeats 0 in
theorem c3962 : Closed s3962 := forest3962.certify _

def forest3902 := (node [63463] (node [131071] (node [1048447] (node [19799071] nil (node [24412447] nil (node [25161727] nil (node [38273023] (node [49209343] nil nil) nil)))) nil) (node [149503] (node [524287,16777183] nil (node [524287,25161727] nil nil)) (node [210943,524287] nil (node [240607,524287] nil (node [262111] (node [524221,524287,1048573] (node [23065723] nil (node [25161727] nil (node [38273023] nil nil))) nil) nil))))) (node [74167] (node [131071] (node [524287] (node [1015423] (node [4194271] (node [8123383] nil (node [16777183] nil nil)) nil) (node [1048447,4194271] nil (node [1048573,4194271,6749383] nil nil))) nil) nil) (node [131071,149503] (node [210943] (node [524287,1015423,1048447] (node [1048573,2096893] (node [25161727] nil nil) nil) nil) (node [262111,290047] nil (node [262111,524221] (node [524287,1015423,1048573,4194271,8123383] nil (node [524287,1015423,1237441] nil (node [524287,1048573] nil nil))) (node [290047] (node [524287,580093,1015423,1048447,1048573] (node [8123383,2063339281] nil nil) nil) nil)))) nil)))
set_option maxHeartbeats 0 in
theorem c3902 : Closed s3902 := forest3902.certify _

def forest3895 := (node [4817] (node [7933] nil nil) (node [4943,6007,8191,9343,524287,1048447] nil (node [4943,7933] (node [8191,9343,63463,79087,131071,262111,524221,524287,2530783,6152191] nil nil) (node [6007] (graft c3902 (node [6143,8191] (node [9343] (node [24571] (node [524287,2031103] (node [6241033] nil nil) (node [786271] (node [1048447,2096893] nil nil) (node [1048447] nil nil))) nil) (node [13183,16381] nil (node [13183,18541,126943,131071,524287] (node [1048447,1048573,1572607] nil nil) (node [13183,24571] nil (node [16381] (node [24571,26161,131071,524287,1048573] (node [519962623] nil nil) (node [24571,26161,131071,524287,1151083] nil (node [24571,26161,131071,524287,2031103] (node [4194271,13394431] (node [16248823] nil nil) nil) nil))) nil))))) (graft c3962 (node [8191] (node [8447] (node [9343,13183,131071,524287] (node [1048447,1048573,2031103] nil nil) nil) nil) nil)))) (graft c4019 (node [7933,8191,8447] nil nil))))))
set_option maxHeartbeats 0 in
theorem c3895 : Closed s3895 := forest3895.certify _

def forest3836 := (node [6091] (node [63487] (node [131071,194911] (node [524287] nil nil) nil) nil) (node [8191] (node [16381] (node [131071] (node [210943] (node [524287,33548287] nil nil) (node [240607] (node [524287,4194271] (node [6152191,7699423] (node [16777183] nil nil) (node [6152191,10586707] nil nil)) nil) (node [253951] (node [507901] nil (node [524287] (node [2144383] (node [4194271] nil (node [6152191,8126431] (node [16777183] nil (node [17155063] nil (node [33548287] nil nil))) nil)) (node [3289087,4194271,6152191] nil (node [3403531] nil (node [4194271,6152191] (node [8126431,9783751,16252861] nil nil) nil)))) nil)) (node [290047] nil nil)))) (node [149503,253951] (node [524287,720763] nil nil) nil)) nil) (node [9343] (node [13183,131071,253951,524287,1048573] (node [8126431,260045791,738197503] nil nil) (node [13183,131071,253951,524287,2320207] nil nil)) nil)))
set_option maxHeartbeats 0 in
theorem c3836 : Closed s3836 := forest3836.certify _

def forest3827 := (node [1487] (node [6007] (node [131071,240607] nil nil) (node [8191,18541] (node [290047] nil nil) (node [8191,26161] (node [52321] (node [524287,6152191] nil nil) nil) nil))) (graft c3836 (node [2111] (node [3967] (node [7933] nil (node [8191] (node [524287] nil nil) (node [8443,131071] (node [524287,6152191] (node [49217527] nil nil) nil) nil))) (node [6007,8191] (node [13183,131071] (node [253951] (node [524287] (node [1048447] (node [1048573] nil nil) nil) nil) nil) (node [16381] nil nil)) (node [7873] (node [8191,8443] (node [131071] nil nil) nil) (node [8191] (node [8443] (node [13183] (node [18541,131071] nil nil) (node [16381] nil nil)) (node [9343,13183,16381,131071,253951,524287,4194271] nil nil)) nil)))) (graft c3895 nil))))
set_option maxHeartbeats 0 in
theorem c3827 : Closed s3827 := forest3827.certify _

def forest3801 := (node [2467] (node [8191] (node [63487,131071] (node [149503] nil nil) (node [74167,131071] nil nil)) nil) (node [3967] (node [7933,8191] (node [16381] (node [524287,1048573] nil nil) (node [18541,131071,524287] (node [770047] nil (node [1015423] (node [4194271,10108927,16777183] nil nil) (node [1048447] nil (node [1048573] nil nil)))) (node [18541,131071,770047] nil (node [18541,131071,927967] nil (node [18541,157951] (node [524287] (node [1015423] nil (node [1048447] nil nil)) nil) (node [18541,262111] nil nil)))))) (node [8191,9343] nil (node [8191,9871,13723] (node [126943] nil nil) nil))) nil))
set_option maxHeartbeats 0 in
theorem c3801 : Closed s3801 := forest3801.certify _

def forest3780 := (node [9007,9343,16381] nil (node [9007,9343,18013] (node [131071] (node [253951] (node [524287,3170287] nil (node [524287,4194271] nil nil)) (node [262111] (node [524287] nil nil) (node [408703] nil nil))) (node [144103] (node [253951,524287] nil nil) nil)) (node [9007,9343,18127,131071,253951] nil (node [9007,9343,26161] (node [52321,131071] nil nil) (node [9007,13183] nil (node [9007,16381] (node [18013,26161] (node [131071] (node [144103,253951,524287] nil nil) nil) nil) (node [9007,18013] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c3780 : Closed s3780 := forest3780.certify _

def forest3770 := (node [127,563,3967] (node [7933] nil (node [8191,74167,126943,131071] (node [262111] (node [524287,1048573,16248703] nil (node [524287,1048573,18563071] nil nil)) nil) (node [8191,126943] nil nil))) (node [127,563,7873,8191,13183] (node [16381,62983,131071,4194271,9224191] nil nil) (graft c3780 (graft c3801 (graft c3827 (node [127,823] (node [1033] nil (graft c4067 (node [2111] (node [3967] (node [7933,9343] nil (node [8191] (node [8443,524287] nil (node [9343,131071] (node [262111,524221,524287] nil (node [262111,524287] nil nil)) nil)) nil)) nil) nil))) (graft c4123 (node [127,1033] (node [1523,3967,6091,8191] (node [126943,131071] (node [210943] nil nil) (node [131071] (node [194911] nil nil) nil)) (node [1523,3967,6091,8263] (node [66103] nil nil) (node [1523,3967,8191] nil (node [1523,6091] (node [8191,8263,9343,63487] nil nil) nil)))) (node [131] (node [523,3967,7933,8191] (node [131071] (node [210943] nil (node [524287] (node [770047] nil (node [1015423] nil (node [1048447] nil nil))) nil)) (node [149503] nil nil)) (node [523,3967,8191] (node [9343,66943] nil nil) (node [823] (node [991,8191,16381,131071] nil nil) nil))) nil)))))))))
set_option maxHeartbeats 0 in
theorem c3770 : Closed s3770 := forest3770.certify _

def forest3769 := (graft c3770 (node [127,131,523,751,1663,3967,8191] (node [66943,131071] (node [524287,1048447] (node [6152191,38273023] nil (node [6152191,49217527] (node [54493183] nil (node [67108351,98435053] nil nil)) nil)) (node [524287,1048573,6152191] (node [38273023] nil (node [49217527] (node [54493183] nil (node [67108351,98435053] nil nil)) nil)) (node [524287,2031103] (node [3405823] nil nil) nil))) (node [66943,149503] nil (node [74167] (node [131071,524287] nil nil) (node [126943,131071] (node [149503] (node [524287,1048447] (node [3405823] nil (node [4194271] (node [6152191,16248703] nil nil) nil)) (node [524287,1048573,4194271] nil nil)) (node [242797,262111] nil nil)) (node [131071] nil nil))))) (node [127,131,523,751,1663,6007] nil (node [127,131,523,751,3301] (node [3967,6007,7933] nil nil) nil))))
set_option maxHeartbeats 0 in
theorem c3769 : Closed s3769 := forest3769.certify _

def forest3722 := (node [487,571,8191] (node [27823,131071] nil (node [36037,131071] (node [262111] nil nil) (node [37591] (node [131071] nil nil) nil))) (node [487,751] (node [3301] (node [8191,16381,26407,36037,52813,72073] nil nil) (node [4201] (node [6007,8191,37591] nil (node [8191] nil nil)) (node [6007] (node [8191,9397] (node [15583,16381,18793,131071] (node [268927] nil nil) nil) nil) nil))) (node [487,1033,1663,8191,8263] (node [15583] (node [37591,75181] nil nil) nil) (node [571] (node [751,1951,4567,8191,37591,131071] nil (node [751,1951,4567,9133] nil (node [751,1951,6007,8191,15607,131071,262111] nil nil))) nil))))
set_option maxHeartbeats 0 in
theorem c3722 : Closed s3722 := forest3722.certify _

def forest3704 := (node [131] (node [751,8191] (node [9397] (node [108991] nil nil) (node [15391] (node [16381] (node [131071,4194271] nil nil) (node [30781,61561] (node [123121,131071] (node [246241] nil (node [524287] (node [1048447,1048573,2096893,4194271] nil nil) nil)) (node [131071] nil nil)) nil)) (node [15493,16381] (node [131071,1983103] nil nil) (node [16381] (node [19387] nil nil) nil)))) nil) (graft c3722 (node [263,487,751,1051,1663,6007,8191,15583] nil (node [383,487,571] (node [751,1531,3061,4567] nil (node [751,1531,3061,6007,8191] nil (node [751,1531,3061,6121] (node [8191,9397,15583] (node [131071,292351] nil nil) (node [8191,12241] (node [15583] (node [37591,131071] (node [262111,524287,1048573] nil (node [292351] (node [524287,1048447,1994623] nil (node [524287,1048573] nil nil)) (node [391711] (node [524287,1048447,1048573] nil nil) nil))) nil) (node [16381,36037] (node [131071] nil nil) (node [16381,37591] nil nil))) nil)) (node [751,1531,4567,6007] (node [8191,9133,9397,15583] nil (node [8191,9133,15583,16381,37591] (node [73063] nil nil) nil)) nil)))) nil))))
set_option maxHeartbeats 0 in
theorem c3704 : Closed s3704 := forest3704.certify _

def forest3672 := (node [487] (node [751] (node [823,8191,33703] nil (node [823,8191,36037,72073] nil (node [823,8191,36037,131071] nil (node [1531] (node [3061,6007] (node [6121] (node [15583,131071,524287] nil nil) nil) (node [3061,6121,8191] (node [12241] (node [36037] (node [131071] (node [1048447] nil nil) (node [210943] nil (node [262111,524221] nil (node [290047] nil nil)))) nil) (node [13183] nil (node [16381,36037,72073,131071,210943,524287,1048573] nil nil))) (node [3061,6121,12241] nil nil))) nil)))) (node [823] (node [1531,3061,6121,8191,12241,15583] (node [16381,60901] (node [131071,524287,1048573] (node [1994623,4194271] (node [33554167] (node [100278271] nil nil) nil) nil) nil) (node [24481] nil nil)) nil) (node [1033,1531,3061,6121,7621,8191,8263,12241,15241] nil nil))) (node [751,823,1531,1627,1951,3253] (node [8191,131071,524287,1048447] nil nil) nil))
set_option maxHeartbeats 0 in
theorem c3672 : Closed s3672 := forest3672.certify _

def forest3645 := (node [191] (node [487] nil (node [751] (node [1627,8191,13183] (node [262111] nil nil) (node [1627,8191,16381,78691,131071,524287] nil (node [1951] (node [6007,7621,131071] nil (node [6007,8191] (node [67231] nil (node [121951,131071] nil (node [131071] (node [155473] nil (node [210943] (node [262111] nil (node [268927] nil nil)) (node [249727,262111] nil (node [249727,268927] nil (node [262111,268927] (node [524287] nil nil) nil))))) (node [155473] nil (node [210943] nil nil))))) nil)) nil))) nil)) (node [263,487,751] (node [8191,15583] nil (node [8191,16831] nil nil)) (node [281] nil (graft c3672 nil))))
set_option maxHeartbeats 0 in
theorem c3645 : Closed s3645 := forest3645.certify _

def forest3571 := (node [7591,8191,33703] nil (node [8191] (node [9151] (node [15607] (node [131071] (node [262111] (node [524287] nil nil) (node [499423] (node [524287,1048447,1048573] nil nil) nil)) nil) (node [16381] nil (node [18301,98047] nil (node [18301,131071] (node [146407] (node [262111] nil nil) nil) nil)))) (node [9343] (node [15607,98047] (node [499423] nil nil) (node [15607,131071] (node [262111] (node [405781] (node [524287] nil nil) (node [499423] nil (node [524221,524287] (node [4194271] nil nil) (node [524287,770047] (node [1048573,4194271,25100287] nil (node [1048573,4194271,33554167] nil nil)) nil)))) (node [405781,524287,770047] nil (node [405781,524287,811561] nil (node [499423] (node [524287,770047] (node [1048447] (node [1048573,1568767,2096893,63926143] nil nil) nil) nil) nil)))) (node [16381] (node [98047] nil nil) nil))) (node [13441,15607] nil (node [13723] nil (node [15607,16381,30367] (node [60733,131071,499423] nil nil) nil))))) nil))
set_option maxHeartbeats 0 in
theorem c3571 : Closed s3571 := forest3571.certify _

def forest3526 := (node [1531] (node [6343,131071] (node [524287,1048573] nil nil) (node [7591] (node [60727,121453] nil nil) (node [8191] (node [30367] (node [131071,262111] nil (node [131071,499711,524287,1048447] nil (node [131071,524287,770047] nil nil))) (node [31231] (node [131071] (node [149503] nil (node [195967,1048447] nil (node [262111] (node [524287,1048573] nil nil) (node [301927] nil (node [524287] nil nil))))) (node [149503,262111] nil (node [195967] nil nil))) (node [36607,131071] (node [149503] nil nil) (node [39103] (node [131071,149503] (node [499711] nil nil) nil) (node [42943] (node [131071,149503] (node [262111] nil nil) nil) (node [48991] (node [101503] nil (node [131071,149503] (node [183487] nil nil) nil)) nil)))))) (node [9343] nil nil)))) (node [1663,8191,11467] (node [131071,524287] (node [1048447] (node [2096893] nil nil) (node [1048573] nil nil)) (node [149503] nil nil)) (node [1663,8191,16381] (node [31231,524287] nil (node [33703] nil (node [42943] (node [131071,343543] nil nil) nil))) (graft c3571 nil))))
set_option maxHeartbeats 0 in
theorem c3526 : Closed s3526 := forest3526.certify _

def forest3522 := (node [61,73,311,8191] (node [13723] nil (node [16381,109471] nil nil)) (graft c3526 (node [61,73,487] (node [751] (node [28031] nil (node [30367] nil (node [50647] (node [101293,131071,149503,524287,810343] nil nil) nil))) (node [857] (node [8191,13711] nil nil) (node [1033,5843] nil (node [1033,6143] (node [8191] (node [8263] nil (node [15583] nil nil)) nil) (node [1033,7591,8191,8263] (node [60727] nil nil) (node [1033,8191] (node [8263,9343] (node [50647,66103,101293,131071,524287] nil nil) nil) (node [1663] nil nil))))))) (node [61,73,563] (node [1663,1951] nil nil) (node [61,73,571] (node [751,4567] (node [8191] (node [196583] nil nil) (node [9133,131071] nil nil)) (node [751,6007,8191,31231] nil (node [751,6143] (node [8191,24571] (node [91621] nil (node [131071,149503,262111] nil (node [131071,149503,292351,499711] nil (node [131071,262111] nil nil)))) nil) (node [751,8191] nil nil)))) (graft c3645 (graft c3704 (graft c3769 nil))))))))
set_option maxHeartbeats 0 in
theorem c3522 : Closed s3522 := forest3522.certify _

def forest3457 := (node [9343,12241,16381,388111] nil (node [9343,12241,16381,391711] nil (node [9343,12241,24481] (node [63463,131071] (node [524287] (node [1048447] (node [12534271,16777183,109051903] nil (node [13631383] nil nil)) (node [1397761,2795521] nil nil)) nil) nil) (node [9931] (node [12241,16381] (node [97927] nil (node [131071] (node [391711] (node [524287] nil (node [783421] (node [1397761] nil nil) nil)) (node [524287,1015423,1048573] (node [1271167] nil (node [1397761] nil (node [1566847,4194271,8123383,33548287] nil nil))) (node [524287,1015423,1271167] nil (node [524287,1015423,1397761,1566847,2795521] nil (node [524287,1048573] (node [1158217] nil nil) nil))))) nil)) (node [12241,18541] (node [97927] nil (node [131071,262111,391711,524221] nil (node [131071,262111,391711,524287,783421,1015423,1048573] nil nil))) (node [12241,19861] (node [97927] (node [131071,524287,1015423] (node [1048447,1397761] nil nil) (node [131071,524287,1048447,1048573] nil nil)) (node [131071] (node [149503,262111,524221] nil (node [149503,391711] (node [524287,783421,1015423,1048447] nil nil) nil)) nil)) (node [12241,24481,63463,131071,262111] nil nil)))) nil))))
set_option maxHeartbeats 0 in
theorem c3457 : Closed s3457 := forest3457.certify _

def forest3400 := (node [8191] (node [9343] nil (node [12241,24481,131071] (node [524287,1015423] nil (node [524287,1048447] nil nil)) (node [12241,25111] nil (node [12241,26407] (node [97927,524287] nil (node [131071] (node [223087] (node [524287,1015423] nil nil) (node [262111] (node [524221] nil (node [524287] (node [682237] nil (node [1015423] nil (node [1048573] nil nil))) nil)) (node [391711,524287] (node [682237] nil (node [783421] (node [1048447] (node [2096893] (node [4194271] nil nil) nil) (node [1048573] nil nil)) (node [1015423] nil nil))) nil))) (node [149503] nil (node [223087] nil nil)))) (node [16381] nil nil))))) (node [9343,12241,26407,52813] nil nil))
set_option maxHeartbeats 0 in
theorem c3400 : Closed s3400 := forest3400.certify _

def forest3319 := (node [16381,18541] (node [97927,131071] (node [33548287] nil nil) (node [97927,253951,524287,1048573,1270531] (node [8126431,50138623] nil nil) (node [131071] (node [253951,391711] (node [507901] nil (node [524287,783421,2373247] (node [8126431] nil nil) (node [524287,783421,3405823] (node [6267367,8126431] (node [33640447] nil nil) (node [8126431] nil nil)) (node [524287,783421,4194271] (node [6267367] (node [8126431] (node [16252861] nil (node [16777183,33548287] (node [54493183] nil (node [65011447] nil nil)) (node [16777183,33554167] (node [65011447] nil (node [81314047] nil nil)) (node [33548287] nil nil)))) nil) nil) (node [524287,1048573] (node [1270531] (node [8126431,33548287] (node [65011447,151887871,303775741,650511871,2147477503] nil (node [65011447,151887871,303775741,650511871,2147483647] nil (node [65011447,151887871,303775741,802224127] nil (node [67108351] (node [151887871,303775741] nil nil) nil)))) nil) nil) (node [524287,1270531] nil nil)))))) nil) nil))) (node [16381,24481,63487,131071] (node [223087] (node [524287,1048573,3405823] nil (node [524287,1048573,4194271,33548287] nil nil)) nil) (node [16381,25111] (node [50221,97927] nil (node [50221,131071] (node [253951] nil (node [388111,524287] (node [32505793] nil (node [33548287,411410431] nil (node [54493183] nil nil))) (node [391711,524287] (node [33548287] nil nil) (node [524287] (node [758941,1048573] nil nil) nil)))) (node [50221,253951,388111] nil (node [63487] nil nil)))) (node [24481] nil nil))))
set_option maxHeartbeats 0 in
theorem c3319 : Closed s3319 := forest3319.certify _

def forest3254 := (node [131071] (node [253951] (node [262111] (node [4194271] (node [32505727] nil nil) (node [8126431] nil nil)) (node [388111,776221] nil (node [388111,1048447] (node [3405823] nil nil) (node [507901] (node [524287] nil nil) (node [524287,803497] (node [1048573] nil nil) (node [524287,1048447] (node [1048573,4194271] (node [32505727] nil nil) (node [1048573,8126431] nil (node [1270531] (node [4194271,8126431] (node [12855967] nil (node [16777183,33554167] (node [65011447,306151423] nil nil) nil)) nil) (node [2096893] (node [3405823,4194271,8126431,16777183] nil nil) nil)))) (node [524287,1048573,1270531] (node [4194271,8126431,12855967] nil nil) (node [699007] nil nil)))))))) (node [262111,524221] (node [524287,3405823] nil (node [524287,4194271] (node [11184127] nil (node [12855967] nil (node [16777183] nil nil))) nil)) (node [262111,524287] (node [803497] nil nil) (node [388111] (node [524287,776221] nil nil) nil)))) (node [253951,262111,388111,524221] nil nil))
set_option maxHeartbeats 0 in
theorem c3254 : Closed s3254 := forest3254.certify _

def forest3243 := (node [9343,10663,131071] (node [262111] nil (node [388111] nil nil)) (node [9343,12241] (node [63487,131071] (node [524287] nil (node [1048447] nil nil)) (node [63487,262111] (node [391711] nil nil) (node [63487,388111,391711] nil (graft c3254 (node [131071,253951] (node [262111,388111] (node [391711] (node [507901] nil (node [524221] (node [524287] (node [776221] nil (node [783421] (node [6267367] (node [8126431] nil nil) nil) nil)) nil) (node [524287,776221] (node [783421,3405823,4194271,6267367,8126431,16777183] nil nil) (node [524287,783421,1048573] nil nil)))) nil) (node [262111,391711,507901,524221] nil (node [262111,391711,524221] (node [524287,699007,783421,1270531] nil (node [524287,783421] nil nil)) (node [388111] nil nil)))) nil))))) (node [10663,12241,74167,85303] nil (node [10663,12241,85303] (node [97927,131071] (node [149503] (node [524287,1048573] nil nil) (node [242797] nil nil)) (node [131071,149503] (node [262111,388111,391711,524287] nil nil) nil)) (graft c3319 nil)))))
set_option maxHeartbeats 0 in
theorem c3243 : Closed s3243 := forest3243.certify _

def forest3180 := (node [7873] nil (node [8191] (node [63487] (node [131071] (node [149503] (node [524287] nil nil) (node [223087] nil (node [242797] (node [485593] (node [524287,1048447,2096893,67108351] nil nil) nil) (node [262111,388111] nil (node [262111,524221,524287] (node [783487] nil (node [1048573] nil nil)) (node [262111,524287] nil nil)))))) (node [149503] nil nil)) (node [74167,131071,253951,262111] (node [524221] (node [524287,8126431,16777183] (node [54493183] nil nil) nil) (node [524287,1048573] (node [1270531,4194271,8126431,33554167,260045791,607576063] (node [650511871] (node [2147477503] nil nil) nil) (node [1270531,4194271,8126431,33554167,260045791,650511871,816282001] nil (node [1270531,4194271,8126431,33554167,260045791,650511871,1073733343] (node [1301023741,2147477503] nil nil) nil))) nil)) (node [74167,131071,262111] nil (node [131071] nil nil)))) (node [12241,18541,131071] (node [253951,391711,507901] nil (node [253951,391711,524287,783421,1048573] (node [1270531,6267367] (node [8126431,65011447] (node [67108351,200555743,536866807,650511871] nil nil) nil) (node [2373247,4194271] nil nil)) nil)) (node [12241,24481] (node [63487,131071,149503] nil nil) nil))))
set_option maxHeartbeats 0 in
theorem c3180 : Closed s3180 := forest3180.certify _

def forest3152 := (node [6121] (node [12241,524287] (node [1048573] (node [16121887] nil nil) (node [1566847] nil nil)) nil) (node [6277] nil (node [7933,9343,131071,388111] nil (node [8191,9343,126943] (node [131071,388111] nil (node [131071,524287] (node [699007] nil (node [1048447] (node [2096893] nil (node [2338603] nil nil)) (node [1048573] (node [2338603] nil nil) nil))) nil)) (node [8191,9343,131071,262111] (node [388111,524221] nil nil) (node [8191,16381] (node [18541,126943] nil (node [18541,131071,524287,1048573] (node [2338603] (node [54493183] nil nil) (node [4194271] nil nil)) (node [18541,131071,524287,1270531] nil (node [18541,131071,524287,2031103] (node [2373247] nil nil) nil)))) nil))))))
set_option maxHeartbeats 0 in
theorem c3152 : Closed s3152 := forest3152.certify _

def forest3151 := (graft c3152 (graft c3180 (node [3061,5503,8191] nil (node [3061,6121] (node [6277] (node [12241,12553,131071] (node [253951] (node [391711] (node [524287] nil nil) (node [524287] (node [1048573,1270531] nil nil) nil)) (node [388111,391711] nil nil)) nil) (node [7873,8191,12241] (node [262111,524287] nil (node [391711] (node [524287] (node [783421] (node [6267367] nil nil) nil) nil) (node [524287] (node [677077] nil nil) nil))) (node [7873,8191,16381] (node [62983,131071,524287,1048573] nil (node [62983,131071,524287,1270531] (node [4194271,16777183] nil nil) nil)) (node [7873,9343] (node [12241,97927,131071,524287,1270531] nil nil) (graft c3243 nil))))) (node [3061,6277] (node [7873,8191,12553,131071,524287,1048447] nil nil) (node [3967] (node [5503] (node [7933,8191,9343,48991] (node [131071,262111,388111,524287] nil (node [131071,262111,524221] (node [524287,1015423] (node [1048573] (node [8123383,25083391,81314047] nil nil) (node [1270531] nil (node [1397761,2795521] nil nil))) nil) (node [131071,262111,524287] nil nil))) (node [7933,8191,16381,18541,48991] nil nil)) (node [6277,7933,8191,12553,16381,63463] (node [131071,524287,1606783] nil nil) nil)) nil))))))
set_option maxHeartbeats 0 in
theorem c3151 : Closed s3151 := forest3151.certify _

def forest3150 := (graft c3151 (node [3061,3301,3967] (node [5503] (node [6121] (node [8191] (node [26407] (node [52813,126943] (node [131071,262111] (node [524287,1048573,12535807] nil nil) nil) nil) nil) nil) nil) (node [6121,6277,8191] (node [12241] (node [126943] nil nil) nil) (graft c3400 (node [6121,8191] (node [9343,12241,16381,131071,524287] nil (node [9343,12241,26407] (node [52813,126943] nil (node [52813,131071] (node [262111,391711] nil (node [262111,524287] nil (node [391711] (node [524287,783421,1048447] (node [1048573] (node [67108351,269496823] nil nil) (node [2096893,4194271,6267367] nil nil)) (node [524287,1048447] nil nil)) nil))) nil)) (node [12241,16381] (node [24481,26407] nil (node [25111,26407,52813] nil nil)) nil))) nil)))) (node [3061,3967] (node [5503,6121,7591] (node [7933,8191,12241,60727,63463] nil (node [7933,8191,12241,60727,97927,131071] nil (node [7933,8191,12241,60727,121453] (node [131071,262111] (node [391711] (node [524287] nil nil) (node [524221] nil nil)) (node [131071,388111,391711,524287] nil nil)) (node [7933,8191,12241,63463] nil nil)))) (graft c3457 (node [6121] (node [6277,7933,8191,9931,12241,12553] (node [131071,262111,524221] nil (node [131071,262111,524287] nil (node [131071,391711] (node [524287,783421] (node [1015423,1048447,1606783] nil (node [1015423,1048573] nil (node [1048447] nil nil))) nil) nil))) (node [6277,7933,8191,12241,12553,16381,24481] (node [131071,388111,524287,776221,1015423] nil (node [131071,388111,524287,1015423,1048573,1305511] nil nil)) (node [7933] nil nil))) nil))) nil)))
set_option maxHeartbeats 0 in
theorem c3150 : Closed s3150 := forest3150.certify _

def forest3063 := (node [7927] (node [9931,131071,524287] (node [1048573] nil nil) nil) (node [8191] (node [9343,131071] (node [2029567,3135487,100335583] (node [2147483647] (node [4261412863] nil nil) nil) (node [2029567,4194271] nil nil)) (node [9343,195967,524287,1048447] (node [2096893,109051903] nil nil) (node [9343,262111] (node [524221,524287] (node [2029567,3135487,109051903] nil nil) nil) (node [9343,388111] (node [524287,572311] nil nil) (node [9931] (node [131071] (node [195967] (node [1048447] nil nil) (node [262111] (node [524221] nil (node [524287,1048573,4194271,5084671,40677367] nil (node [524287,1271167] nil (node [524287,1397761] (node [2795521] nil nil) nil)))) nil)) (node [149503,262111] nil nil)) (node [16381] (node [18541] nil nil) nil)))))) nil))
set_option maxHeartbeats 0 in
theorem c3063 : Closed s3063 := forest3063.certify _

def forest3061 := (node [1531] (graft c3063 (node [6277] (node [7927,8191] (node [131071,388111] (node [776221] nil nil) (node [131071,524287] (node [1048447,1048573,4194271] nil (node [1048447,2096893] nil nil)) nil)) (node [8191] nil nil)) (node [7591,7927,8191,48991,131071] (node [242911,388111] (node [524287,1048447] nil nil) nil) (node [7591,7927,8191,60727] (node [121453,131071,262111] nil (node [121453,131071,388111,524287,1048447] nil nil)) (node [7927] (node [8191,9343] (node [16381,524287] nil nil) (node [8191,9931] (node [16381] (node [131071] (node [699007] nil nil) nil) (node [18541] (node [131071,195967,524287,1048447,2096893] nil (node [131071,195967,524287,1048573] nil (node [131071,262111] (node [524221,524287,1271167] nil nil) nil))) (node [19861] (node [100447] nil (node [131071,195967] nil nil)) (node [25111,50221] nil nil)))) nil)) (node [8191] (node [9343,9931,16381,48991,131071,4194271] nil (node [9931] nil nil)) nil)))))) nil)
set_option maxHeartbeats 0 in
theorem c3061 : Closed s3061 := forest3061.certify _

def forest3016 := (node [4111] (node [7591,8191,32887,126943] nil (node [7933] (node [8191] (node [30367] nil (node [32887] (node [63463,131071] (node [223087] nil (node [262111,524221] nil nil)) nil) nil)) (node [8221,30367] nil nil)) (node [8191] (node [8221,16381] (node [263071] nil (node [388111] (node [524287] nil nil) nil)) (node [8221,18541,126943,524287] nil (node [8221,18541,131071] (node [262111] nil (node [263071,2104567] nil (node [524287] (node [851863] (node [1048573,4194271] nil nil) (node [1048447] (node [1048573] (node [2031103] (node [2147477503] nil nil) (node [2096893,67108351] (node [1077542911] nil nil) nil)) (node [1052287] (node [2096893] (node [67108351,519962623] nil nil) nil) (node [2031103,2096893] nil (node [2096893] nil nil)))) (node [1048573,1052287] nil nil))) nil))) (node [8221,18541,262111] nil (node [8221,30367] (node [60733,126943,262111] nil (node [60733,131071] (node [262111,388111] nil (node [263071] (node [388111] nil nil) nil)) nil)) (node [9343,16381,126943] nil (node [9931] nil nil))))))) nil))) nil)
set_option maxHeartbeats 0 in
theorem c3016 : Closed s3016 := forest3016.certify _

def forest2980 := (node [63487] nil (node [131071] (node [149503] (node [262111] nil (node [388111] nil nil)) (node [223087] nil (node [242797] (node [253951] nil nil) (node [253951] (node [262111] (node [388111] (node [524221] nil (node [524287,2401261] nil (node [524287,3104887] nil nil))) (node [507901] nil (node [524221,524287,1048573] (node [2401261] nil nil) (node [524221,524287,1270531] (node [2401261,4194271] nil nil) nil)))) (node [388111,507901,524287,776221] nil (node [388111,507901,524287,1048447,1048573] nil (node [388111,524287] nil nil)))) nil)))) (node [242797] nil nil)))
set_option maxHeartbeats 0 in
theorem c2980 : Closed s2980 := forest2980.certify _

def forest2960 := (node [1663,8191,16381] (node [74167] nil (node [131071] (node [149503] (node [253951,507901] nil (node [253951,524287,3405823] (node [8126431] nil nil) (node [253951,524287,4194271] (node [8126431,16777183] nil (node [8126431,33548287] nil (node [8126431,33554167] nil (node [16777183] nil nil)))) (node [388111] nil nil)))) (node [242797] (node [253951] (node [388111,524287] nil nil) nil) (node [253951] (node [263167] (node [388111,524287,3104887] nil nil) nil) nil))) nil)) (graft c2980 (node [1663,8191,18541,63487] (node [131071,524287,1048447,1048573] nil nil) (node [3301] (node [3967] (node [8191,16381,26407,52813] (node [131071,524287,4194271,16777183] nil nil) (node [8191,16447] (node [26407,52813,131071] nil nil) nil)) (node [4111,8191,8221] (node [131071] (node [253951,524287] nil (node [263071] nil nil)) nil) nil)) (graft c3016 (node [4111] nil nil))))))
set_option maxHeartbeats 0 in
theorem c2960 : Closed s2960 := forest2960.certify _

def forest2959 := (graft c2960 (graft c3061 (node [383,1117,1531,3061] (node [8191,16381,131071] (node [149503,253951,388111] nil nil) (node [8191,18541] nil nil)) (node [383,1117,1531,3967,7933,8191] (node [48991] (node [131071,388111] (node [524287] nil nil) (node [131071,524287] (node [571903] (node [1015423,16777183,25083391] nil (node [1048447] nil nil)) (node [1015423,1048447,2096893] nil (node [1048447] nil nil))) (node [149503] nil (node [262111] nil nil)))) (node [63463,131071] (node [149503,571903] nil (node [195967] (node [524287,1048447] nil nil) (node [262111] (node [524221] nil nil) nil))) (node [63463,149503] nil (node [74167] nil nil)))) (graft c3150 nil)))))
set_option maxHeartbeats 0 in
theorem c2959 : Closed s2959 := forest2959.certify _

def forest2909 := (node [3967,4111] nil (node [3967,6121] (node [7933] nil (node [8191] (node [16381] (node [126943,131071] (node [210943,524287,12535807] nil (node [263167] nil nil)) nil) (node [16447,126943,131071] (node [262111] (node [524287,1048573] (node [4194271] nil nil) nil) nil) (node [16447,131071] nil nil))) (node [9343] nil nil))) (node [3967,7933,8191,9343,131071] nil (node [3967,8191] nil (node [4111] (node [6121,8191] (node [12241] (node [131071] nil (node [210943] nil (node [253951] nil (node [262111] nil nil)))) (node [13183,131071] (node [253951] nil nil) nil)) (node [6121,8221,12241] (node [131071] nil (node [210943] nil (node [240607] nil (node [253951] (node [391711] nil nil) nil)))) (node [6121,8221,13183,131071] (node [253951] nil nil) (node [6121,12241] nil (node [8191,8221,9343] nil nil))))) (node [6121,8191,9343] (node [12241,13183] (node [16381] nil nil) (node [12241,16381,16447,97927,131071,253951,524287,1048573,8126431] nil nil)) nil))))))
set_option maxHeartbeats 0 in
theorem c2909 : Closed s2909 := forest2909.certify _

def forest2884 := (node [383,823] (node [3967,8191] (node [126943,524287,1048447] nil (node [131071] (node [262111] nil (node [524287,1048447] (node [1048573,1685503] nil (node [1048573,2096893] nil (node [1568767] (node [2031103] nil nil) (node [1685503] nil nil)))) (node [524287,1048573] nil nil))) (node [149503] nil nil))) (node [4111] (node [8191] (node [98047] nil (node [131071] (node [149503] nil nil) nil)) (node [8221,98047] nil (node [8221,131071] (node [149503,253951,524287] nil (node [253951] nil nil)) nil))) nil)) (node [383,991,4111] (node [8191,8221] nil nil) (graft c2909 (node [383,1531,3967,4111,7933] (node [8191,8221,13183,263071] nil (node [8191,8221,16381] (node [131071] (node [149503] (node [263071,524287,1048573] nil nil) (node [195967,210943] nil nil)) nil) (node [8191,9343] nil nil))) (node [383,1531,3967,4111,8191,8221,9343,13183,126943] nil (node [383,1531,3967,4111,8191,8221,9343,16381] nil nil))))))
set_option maxHeartbeats 0 in
theorem c2884 : Closed s2884 := forest2884.certify _

def forest2744 := (node [52321] (node [131071] (node [4194271] (node [26788351] nil (node [33554167] nil nil)) (node [4226297] nil (node [6428671] nil (node [6697087] (node [8454143] nil nil) (node [8126401] nil nil))))) (node [253951] (node [507901] (node [524287] (node [16777183] nil (node [24379247] nil nil)) nil) (node [524287] (node [528383] (node [6697087] nil (node [12189647] nil nil)) (node [786431] (node [1674271,8126431] nil nil) (node [1048573] nil nil))) nil)) nil)) (node [63487] (node [131071,524287] (node [786431,4194271] (node [8454143] nil (node [8999383] nil (node [12189503] nil nil))) nil) nil) (node [66047,131071] nil (node [95231] nil (node [100447] (node [131071,253951,313931] nil (node [131071,253951,507901] nil nil)) (node [131071] nil nil))))))
set_option maxHeartbeats 0 in
theorem c2744 : Closed s2744 := forest2744.certify _

def forest2724 := (node [48767] nil (node [50221] (node [253951] nil nil) (node [63487] (node [131071] (node [524287,9642623] (node [33548287] nil (node [38570491] nil nil)) (node [524287,10046207] nil (node [524287,12189503] (node [33548287] nil nil) (node [524287,15518597] nil (node [524287,16777183] (node [18874367] nil (node [33548287] nil nil)) nil))))) nil) (node [73727] nil (node [79103] nil (node [131071] (node [195071] nil nil) nil))))))
set_option maxHeartbeats 0 in
theorem c2724 : Closed s2724 := forest2724.certify _

def forest2659 := (node [294911] nil (node [393143] nil (node [524287] (node [566911] (node [67108351] (node [151887871] nil nil) nil) (node [786431] (node [2373247] (node [16777183] (node [54001663] nil nil) nil) (node [2729983] (node [9492991] nil (node [16777183] nil nil)) (node [3145721] nil (node [3401471] nil (node [4194271] (node [4226297] nil (node [6378103] (node [16777183] nil nil) (node [6539263] nil (node [7119743] nil (node [8454143] (node [16249951] nil nil) (node [9492991] nil nil)))))) (node [4783577] nil (node [6378103] nil nil))))))) (node [1048573] (node [1226111] nil (node [2373247] (node [2729983] (node [33548287] nil nil) (node [4194271] (node [8454143] nil nil) (node [4226297] nil (node [4746493] (node [6291437] (node [33548287] nil (node [54001663] nil nil)) (node [6539263] nil (node [8454143] nil nil))) nil)))) (node [2452223] nil (node [2729983] (node [4194271,7119743] nil (node [4194271,9492991] nil nil)) (node [3047423] nil (node [3401471] nil (node [4194271] nil nil))))))) (node [1226111] (node [2373247,4194271] nil nil) nil)))) (node [566911] nil nil))))
set_option maxHeartbeats 0 in
theorem c2659 : Closed s2659 := forest2659.certify _

def forest2655 := (node [18287] (node [131071] nil nil) (node [18541] (graft c2659 (node [210943] (node [253951,524287] (node [2373247] (node [4746493] nil nil) nil) nil) (node [253951,393143] nil (node [253951,507901] nil nil)))) (node [19157] (node [131071] (node [306511,524287] (node [6428671] nil nil) (node [393143] nil nil)) nil) (node [21023] nil (node [23993] nil (node [24767] nil (graft c2724 (graft c2744 (node [26573] (node [63487] nil (node [74167] (node [131071] nil nil) (node [106291,131071] nil (node [131071] nil nil)))) (node [28031] (node [48767] nil (node [53147] (node [131071,524287,850351] nil nil) (node [63487] (node [131071,210943] nil (node [131071,524287] nil nil)) (node [66047,131071] nil (node [79103] (node [131071,253951,524287] nil nil) nil))))) (node [31991] nil (node [33023] (node [39551] nil (node [48767] (node [131071] (node [240607] nil (node [253951,524287,2113471] (node [3121087] (node [8126431,16777183] nil (node [8126431,33548287] nil nil)) nil) nil)) nil) (node [63487] (node [131071,149503] (node [524287,786431,1048573,2113471,4194271,33554167] nil nil) nil) (node [74167,131071] (node [210943,253951,445001] nil nil) nil)))) (node [39551] (node [63487] nil nil) (node [48767] (node [53147] nil nil) (node [63487] nil nil)))))))))))))))
set_option maxHeartbeats 0 in
theorem c2655 : Closed s2655 := forest2655.certify _

def forest2589 := (node [63487,524287] nil (node [74167] (node [253951] nil nil) (node [95231] nil (node [131071] (node [149503] (node [253951] (node [1048447] (node [2113471] (node [4194271,8126431,13393927] nil nil) nil) nil) (node [262111] nil (node [524287] (node [786431] nil nil) nil))) (node [195071] (node [253951] (node [524287,1048447,2113471] (node [8126431,67631071,260045791,2147483647] nil nil) (node [524287,1048573] nil nil)) nil) (node [196583] (node [253951,524287,1048573,2113471,8126431] nil nil) (node [253951] (node [262111] (node [507901] (node [524287] (node [2113471,4194271] (node [16777183] nil nil) nil) nil) (node [524221,524287,2113471] (node [3145721] nil (node [3348481] (node [8126431,16252861,67631071] nil (node [8126431,16907767] nil nil)) (node [4194271,8126431] (node [13393927,33554167] (node [65011447,67631071,428605663] (node [1073733343] nil nil) nil) (node [16252861] nil (node [16777183] (node [30795487,33554167] nil (node [33554167] nil nil)) (node [16907767] nil nil)))) nil))) (node [524287] (node [786431] (node [1048573,2113471,8126431,16907767] nil nil) nil) nil))) nil) nil)))) (node [149503] (node [253951] (node [262111,524221] nil nil) nil) nil)))))
set_option maxHeartbeats 0 in
theorem c2589 : Closed s2589 := forest2589.certify _

def forest2521 := (node [316391] nil (node [507901] (node [1048447] (node [4194271] nil nil) nil) (node [524287] (node [1048447] (node [3145721] nil (node [3348481] nil (node [4194271] (node [13393927] nil (node [16777183] nil nil)) (node [4534951] (node [8126431,260045791] nil (node [16777183] nil nil)) (node [4821331] (node [8126431,67108351,260045791,2147483647] (node [9874085887,133143444991] nil nil) nil) (node [6290681] nil (node [6802427] nil (node [8126431] (node [8454143] (node [16777183] nil nil) (node [11184127,16777183] nil nil)) nil)))))))) (node [1048573] (node [3348481] (node [32505727] nil nil) (node [4194271] (node [13393927] (node [32505727] nil nil) (node [24966167] nil nil)) (node [4534951] (node [8126431,260045791,459259903] nil nil) (node [4821331] nil (node [6291437] nil (node [8126431] nil nil)))))) (node [1793983] (node [3145721] nil (node [3348481] (node [4194271,8126431,14351863] nil nil) (node [4194271] (node [4534951] (node [8126431,14351863,16777183] nil nil) nil) nil))) nil))) (node [528383] nil (node [699007] (node [1048447,2096893] nil nil) (node [786431] nil nil))))))
set_option maxHeartbeats 0 in
theorem c2521 : Closed s2521 := forest2521.certify _

def forest2517 := (node [131071] (node [195071] nil (node [196583] nil (graft c2521 (node [262111] (node [524221] nil (node [524287,786431] nil (node [524287,1048573] (node [2729983] nil (node [3348481] nil (node [4194271] (node [4534951] nil (node [4821331] nil (node [6291437] nil nil))) nil))) (node [524287,1793983] (node [2729983] nil nil) nil)))) (node [316391] nil (node [338581,524287,1048447] nil (node [524287] nil nil))))))) (node [195071] nil (node [253951] (node [262111,507901] nil (node [262111,524221] nil nil)) nil)))
set_option maxHeartbeats 0 in
theorem c2517 : Closed s2517 := forest2517.certify _

def forest2494 := (node [21023] nil (node [24767] nil (node [25111] (node [131071] (node [524287] (node [1048447] (node [9642623] nil (node [13393927] (node [16777183] nil nil) (node [16777183] nil nil))) (node [1048573] (node [9642623] nil (node [13393927] nil nil)) nil)) (node [780287] nil (node [786431,1048447,2096893] nil nil))) (node [195071] nil (node [253951] (node [262111,524287,1048573,100650623] nil (node [301331] nil (node [316391] nil (node [507901] nil nil)))) (node [262111] nil nil)))) (graft c2517 (node [31991] (node [131071] nil nil) (graft c2589 (node [48767] (node [63487] (node [131071] (node [262111,524287] nil (node [292601] nil nil)) nil) (node [66047] (node [131071,253951,524287,1048447] nil nil) (node [100447] (node [131071,253951] (node [262111,524221] nil nil) nil) (node [131071] nil nil)))) (node [63487] (node [66047,131071] nil (node [73727] nil (node [74167] nil nil))) (node [66047] (node [74167,131071] nil nil) nil)))))))))
set_option maxHeartbeats 0 in
theorem c2494 : Closed s2494 := forest2494.certify _

def forest2432 := (node [48767] (node [131071] (node [524287] (node [1048447] nil nil) nil) (node [210943] nil nil)) (node [63977] (node [74167] nil (node [131071] (node [195071] nil (node [210943] nil (node [240607] nil (node [255907] (node [524287,786431] nil (node [524287,962431] nil nil)) (node [262111] (node [524221,524287,962431] (node [1924861,16777183] nil nil) nil) nil))))) (node [149503] nil (node [195071] nil nil)))) (node [73727] nil (node [74167] (node [85303,196583] nil (node [85303,262111] nil (node [131071] (node [210943,445001] nil (node [262111] nil nil)) nil))) (node [79103] (node [85303,262111] nil (node [131071] nil nil)) (node [85303] (node [131071] (node [149503] (node [195071] nil (node [210943] (node [1048447,1265657] nil nil) (node [262111] nil nil))) (node [156971] nil (node [195071] (node [210943] nil (node [240607] nil (node [262111] (node [524221,524287,4194271] nil (node [524287] nil nil)) nil))) (node [196583] (node [210943,524287,1048573] nil nil) (node [210943] (node [262111,524287] nil nil) (node [240607,262111,524221,524287,1048573] (node [4194271,6291437] nil nil) nil)))))) (node [149503] (node [210943] nil nil) nil)) (node [131071] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c2432 : Closed s2432 := forest2432.certify _

def forest2386 := (node [48767] nil (node [63487] (node [131071] (node [1048447] (node [2096893,4194271] nil nil) nil) (node [262111] nil nil)) (node [74167] (node [131071] (node [262111] nil (node [524287] (node [1048447] (node [1048573,4194271] (node [1610600063] nil (node [2147477503,2147483647] nil (node [2147483647] nil nil))) (node [2096893] nil nil)) nil) nil)) (node [253951,262111] nil nil)) (node [95231] nil (node [100447] (node [131071] (node [196583] nil (node [253951] (node [524287] (node [1048447,2096893] (node [8126431] (node [10124287,16777183] nil nil) nil) nil) nil) nil)) nil) (node [131063,131071] nil (node [131071] (node [149503] (node [237287] nil (node [253951] (node [262111] (node [524287] (node [1048573,8126431] (node [10124287] (node [90166183] nil (node [114818303] nil nil)) nil) nil) nil) (node [507901] (node [524287,699007] nil (node [524287,1048447] nil nil)) nil)) (node [262111] (node [524221] nil nil) nil))) (node [237287] nil (node [253951] nil nil))) (node [149503] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c2386 : Closed s2386 := forest2386.certify _

def forest2289 := (node [524287,528383] (node [1048447,1048573,33816511] (node [306151423] (node [1082128351] (node [2147477503] (node [2147483647,6241087487] nil (node [2147483647,8588877823] nil nil)) nil) nil) nil) (node [1048447,1048573,54001663] nil (node [1048447,2096893] nil nil))) (node [524287,566911] (node [1048447] (node [1048573,6290681,290258431] nil (node [1048573,6291437] (node [290258431] nil nil) (node [2096893] nil nil))) nil) (node [524287,699007] (node [786431] (node [1048447] nil nil) (node [896927,1048447] nil (node [1048447,1048573] (node [2096893,67108351] nil (node [4194271] (node [6291437] nil (node [7698631,12189623] nil nil)) nil)) nil))) (node [524287,780287] (node [803497] nil (node [1048447] nil nil)) (node [524287,786431] (node [803497,1048447] nil (node [896927] nil (node [1048447] (node [1048573,2096893] (node [6291437] (node [67108351,402651967] nil nil) (node [11184127] nil nil)) nil) nil))) (node [524287,803497,1048447,1048573,2096893] nil (node [524287,896927] (node [1048447,1048573,2096893] nil nil) nil)))))))
set_option maxHeartbeats 0 in
theorem c2289 : Closed s2289 := forest2289.certify _

def forest2232 := (node [528383] (node [16777183] nil (node [32505727,33816511,54001663] nil nil)) (node [566911] (node [8126431,13605863] nil (node [8126431,16777183] (node [65011447,67108351] nil (node [67108351] nil nil)) nil)) (node [699007] (node [3145721] (node [8126431] nil nil) (node [3587711,8126431] nil (node [4194271] (node [7698631] (node [8126431] nil nil) (node [8126431] (node [16252861,16777183] nil (node [16777183] nil nil)) nil)) nil))) (node [780287] (node [3145721] nil (node [4194271] nil nil)) (node [786431,2097023] nil (node [786431,3145721,4194271] (node [8126431,33554167] (node [260045791] nil nil) nil) (node [786431,3587711] (node [4194271,8126431] nil nil) (node [786431,4194271] (node [4499863] nil (node [4820987] nil (node [7698631] (node [8126431,11184127] nil nil) nil))) (node [803497] (node [3145721,4194271,8126431,33554167] (node [54001663,65011447] nil nil) nil) (node [896927] (node [2097023] nil (node [3145721] nil (node [3587707] (node [4194271,8126431] (node [11184127] nil nil) nil) nil))) (node [1048573] (node [2097023] (node [4194271] (node [6291437] nil (node [8126431] nil nil)) nil) nil) nil)))))))))))
set_option maxHeartbeats 0 in
theorem c2232 : Closed s2232 := forest2232.certify _

def forest2156 := (node [798914327] nil (node [799013387] nil (node [799014911] (node [68718952447] nil nil) (node [805304831] (node [51539509183] (node [183240753151] nil nil) (node [51539607551] nil (node [68718952447] nil nil))) (node [1296039911] (node [2147483647] (node [51539607551] nil nil) nil) (node [1560271871] (node [2147483647] (node [6241087483] nil nil) nil) (node [2147483647] (node [3221219327] nil nil) nil)))))))
set_option maxHeartbeats 0 in
theorem c2156 : Closed s2156 := forest2156.certify _

def forest2141 := (node [524221] (node [54001663] (node [1296039911] nil (node [2147483647] (node [2164244351] nil nil) nil)) (node [67108351] (node [306151423] (node [1560271871] nil (node [1714552831] nil (node [2147483647] nil nil))) (node [308543231] nil (node [399456401] nil (node [536866807] (node [799014911] nil nil) nil)))) nil)) (graft c2156 (node [524287,67108351] (node [205695487] (node [41149267967] nil nil) (node [270532091] nil (node [306151423] (node [642957311] nil (node [1082128367] nil (node [1560271871] nil (node [1714552831] nil (node [2147483647] nil nil))))) (node [408176983] nil (node [536866807] (node [774041123] nil (node [798914327] nil (node [799014911] nil (node [805304831] nil nil)))) nil))))) (node [524287,90166183] (node [195033983] nil (node [306151423] nil nil)) (node [524287,100650623] (node [108003121] (node [2147483647] nil nil) nil) (node [524287,108003121] nil (node [528383] (node [33816511,306151423,1082128351] nil nil) (node [699007] nil (node [786431] nil (node [896927] nil nil))))))))))
set_option maxHeartbeats 0 in
theorem c2141 : Closed s2141 := forest2141.certify _

def forest2138 := (node [262111] (node [294911] nil (graft c2141 (node [524221] (node [524287] (node [12855967] (node [402650111] nil nil) (node [16776191] nil (node [16777183] (node [54001663] (node [402650111,2147483647] (node [92341796863] nil (node [183240753151] nil nil)) (node [408176983] nil nil)) (node [67108351] (node [205695487] nil (node [292551551] nil (node [306151423] (node [536866807] (node [1081992143] nil nil) nil) nil))) (node [97517183] nil nil))) (node [19283951] nil (node [32505727] (node [33292033] nil (node [54001663] nil nil)) nil))))) (node [528383] nil (node [566911] nil (node [699007] (node [4194271,8126431] nil nil) (node [780287] nil (node [786431,4194271] nil (node [896927] (node [3587707] nil nil) nil))))))) (graft c2232 nil)))) (node [262127,507901] (node [524287] nil nil) (node [262127,524287] (node [1048447] (node [2096893] nil nil) (node [1048507,2097013,4194271] nil nil)) (node [294911] (node [524287] (node [803497] nil (node [1048447,1048573,4194271] nil nil)) nil) (graft c2289 (node [524287] (node [528383] (node [896927] nil nil) (node [566911] (node [780287] (node [1048447,1048573,2096893,4194271] nil nil) (node [786431,1048447,1048573] (node [2096893,4194271,8126431,65011447,290258431] nil nil) (node [896927] nil nil))) (node [699007] (node [786431] (node [1048447] nil nil) nil) nil))) nil))))))
set_option maxHeartbeats 0 in
theorem c2138 : Closed s2138 := forest2138.certify _

def forest2056 := (node [1048447] (node [11184127] nil (node [12189647] (node [67108351,195034351] (node [290257567] (node [306151423] nil nil) nil) nil) (node [12855967] (node [32505727,2147483647] nil nil) (node [16777183] (node [32505727] (node [67108351] (node [306151423] nil (node [536866807] nil nil)) nil) nil) nil)))) (node [1048573] (node [11184127] nil (node [12189647] (node [45083263] nil (node [67108351,195034351] (node [290257567] (node [306151423] nil nil) nil) nil)) (node [12855967] (node [32505727] (node [2147477503] nil (node [2147483647] nil nil)) nil) (node [16906223] nil (node [18874313] nil (node [18874367] nil (node [24966167] nil nil))))))) (node [1265657] (node [4194271] (node [32505727,306151423] nil (node [33554167] (node [306151423] nil nil) nil)) (node [8126431] (node [8454143] nil (node [11184127] nil (node [16252861] nil nil))) nil)) (node [2097023] (node [3145721] nil nil) nil))))
set_option maxHeartbeats 0 in
theorem c2056 : Closed s2056 := forest2056.certify _

def forest2052 := (node [253951] (node [507901,1048447] (node [33292033] nil nil) (graft c2056 (node [699007] (node [1048447] nil nil) (node [780287] (node [1048447] nil nil) (node [786431] (node [803497] nil (node [1048447,2096893] (node [8126431] nil nil) nil)) (node [803497] nil (node [896927] (node [1048447,2096893,3587707] (node [8126431,67108351] nil nil) (node [1048447,2096893,4194271] nil nil)) (node [1048447] nil nil)))))))) (node [262111] (node [524221] (node [1265657] nil nil) (node [524287] (node [896927] (node [16777183] nil nil) (node [1048573] (node [4681727] nil (node [6291437] nil (node [8126401] nil nil))) (node [1265657] (node [4194271] (node [11184127] nil nil) nil) nil))) (node [699007] nil nil))) (node [262127] nil (node [294911] nil (node [338581,524287] (node [1048447] (node [2096893] nil nil) nil) (node [524287] (node [528383] nil (node [699007] (node [786431] nil (node [896927,1048447] nil nil)) (node [755903] nil (node [780287] nil (node [786431] (node [803497] nil nil) nil))))) nil))))))
set_option maxHeartbeats 0 in
theorem c2052 : Closed s2052 := forest2052.certify _

def forest2005 := (node [210943] (node [699007] nil nil) (node [253951] (node [507901,3145327] nil (node [524287] (node [2097023] nil (node [3145327] (node [4194271] (node [7698631] (node [33554167,2147483647] nil nil) (node [8126431] (node [33554167] (node [201325001] nil (node [205695487] nil (node [260045791] (node [270498121] nil (node [306151423] (node [1610407423] nil (node [2147483647] nil nil)) (node [408176983] nil (node [647937361] (node [1073733343] nil nil) (node [805304831] nil (node [1073733343] nil nil)))))) (node [306151423] nil nil)))) (node [54001663] nil nil)) (node [11184127] nil (node [12855967] nil (node [16777183] nil nil))))) (node [4820987] nil (node [7698631] nil (node [8126431] (node [11184127] nil nil) nil)))) (node [3145721] (node [4194271,8126431] (node [33554167,201326143] nil nil) nil) (node [3587711,4194271] nil (node [4194271] (node [4499863] nil (node [7698631] (node [8126431,8454143] nil nil) nil)) nil))))) (node [528383] nil nil))) (node [338581] (node [524287,786431] nil (node [524287,1048573,3145327] nil nil)) (node [408703] nil nil))))
set_option maxHeartbeats 0 in
theorem c2005 : Closed s2005 := forest2005.certify _

def forest1978 := (node [156971] (node [253951] nil (node [524287] (node [803497] nil nil) nil)) (node [195071] (node [210943,1048447,2096893] nil (node [253951] (node [507901] nil (node [524287] (node [3047411] nil (node [3145721] nil (node [3587711] nil (node [4194271] (node [4820987] nil (node [6749383,8126431] nil (node [7698631] (node [8126431,12484543,16777183] nil nil) (node [8126431] nil nil)))) nil)))) (node [803497] nil (node [896927] nil nil)))) (node [262111] (node [524287] (node [2729983] nil nil) nil) (node [408703] nil (node [524287] (node [566911] nil nil) nil))))) (graft c2005 (graft c2052 (graft c2138 (node [262111] (node [262127] (node [524221] nil (node [524287,1048507] nil nil)) (node [294911] nil (node [338581] (node [524221,524287,1048573] nil nil) (node [408703] (node [524221] (node [524287,786431] (node [4194271,16777183] nil nil) (node [524287,803497] nil (node [524287,896927] nil (node [524287,1048573] nil nil)))) nil) (node [524221] (node [524287,566911] (node [780287,1048573,67108351] nil (node [786431] nil nil)) (node [524287,699007] (node [786431,1048573] nil (node [896927,1048573] nil nil)) (node [524287,780287] nil (node [524287,786431] nil nil)))) (node [524287] nil nil)))))) (node [262127] nil (node [294911] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c1978 : Closed s1978 := forest1978.certify _

def forest1940 := (node [524287] (node [780287] nil (node [786431] (node [6749383] nil nil) (node [896927] nil (node [1048447] (node [2096893] (node [8454143] nil (node [11184127] nil (node [12581357] nil nil))) nil) (node [1048573] nil nil))))) (node [786431] nil nil))
set_option maxHeartbeats 0 in
theorem c1940 : Closed s1940 := forest1940.certify _

def forest1939 := (graft c1940 (node [66047] (node [524287] (node [786431] (node [1048573] nil nil) nil) nil) (node [73727] (node [253951] nil nil) (node [76631] nil (node [79103] (node [253951] (node [524287] nil (node [896927] nil nil)) (node [338581] nil (node [524287] nil nil))) (node [95231] (node [131071] nil (node [210943] nil (node [262111] nil nil))) (node [98297] nil (node [131063] (node [131071] (node [524287] (node [1048447] (node [1048573] (node [6291437] nil nil) nil) nil) nil) (node [253951] nil nil)) (graft c1978 (node [156971,253951,262111] nil (node [195071] (node [210943,253951] (node [507901] nil nil) (node [253951] nil nil)) (node [196583] (node [210943,253951] nil nil) (node [210943] (node [253951,262111] (node [262127] nil (node [507901] (node [524221,524287] nil (node [524287] nil nil)) (node [524221] (node [524287,528383] nil (node [524287,699007] nil nil)) nil))) (node [253951,262127] nil (node [262111] nil nil))) (node [253951] (node [262111,262127] nil nil) nil))))))))))))))
set_option maxHeartbeats 0 in
theorem c1939 : Closed s1939 := forest1939.certify _

def forest1938 := (graft c1939 (graft c2386 (graft c2432 (node [11903] (node [25111] nil (node [26161] nil (node [28031] nil (node [33023] (node [131071,524287] nil nil) (node [39551] nil (node [48767] nil (node [53147] nil nil))))))) (graft c2494 (node [13577] nil (node [14831] nil (graft c2655 (node [18287] (node [25111,50221,131071] (node [253951] nil nil) nil) (node [18541] (node [19157] (node [114941] nil nil) (node [26573] (node [63487,106291] (node [131071,524287] nil nil) nil) (node [33023] (node [39551,131071,253951] nil nil) nil))) (node [19157,25111] nil (node [21023] nil (node [25111] (node [26161] (node [50221] (node [52321] (node [131071,1048447] (node [2096893,6697087,67108351] nil nil) (node [253951] (node [524287] nil nil) (node [262111] nil nil))) (node [73727] nil nil)) (node [52321,63487] (node [131071,262111] (node [524221] nil nil) (node [131071,524287] nil nil)) (node [52321,73727,131071,253951] (node [524287,1048447,1048573] nil nil) nil))) nil) (node [26161] (node [28031,33023] nil (node [28031,52321,63487,131071] nil (node [28031,52321,66047,131071,253951,262111] nil (node [33023] nil nil)))) nil))))))))))))))
set_option maxHeartbeats 0 in
theorem c1938 : Closed s1938 := forest1938.certify _

def forest1863 := (node [131071] (node [524287] (node [6428671] (node [16777183] nil nil) (node [6802427] nil (node [8126401] (node [16777183] nil nil) (node [8454143] (node [16777183] nil (node [30795487] nil nil)) (node [9361931] nil (node [9808151] nil (node [11184127] (node [16777183] (node [22368253] nil nil) (node [22368253] nil nil)) (node [13393927] nil (node [16777183] nil nil))))))))) (node [602687] nil (node [699007] nil (node [786431] nil nil)))) (node [149503] (node [524287,1048573] nil nil) (node [253951] (node [507901] (node [524287,1048573] nil nil) (node [524287] nil nil)) nil)))
set_option maxHeartbeats 0 in
theorem c1863 : Closed s1863 := forest1863.certify _

def forest1862 := (graft c1863 (node [13577] nil (node [18541] (node [36857] nil (node [63487] (node [131071,210943,524287,1048573] nil nil) (node [66047] nil nil))) (node [24571] (node [25111] nil (node [26161] nil (node [28031] (node [131071] nil nil) (node [33023] (node [131071] (node [240607] nil (node [253951] (node [524287,1048573] nil nil) nil)) nil) (node [39551] nil (node [48767] nil (node [53147] nil (node [63487] (node [74167] nil (node [79103] nil nil)) nil)))))))) (node [25111] (node [26161] nil (node [50221] nil nil)) (node [26161] (node [33023] nil (node [36857] nil (node [52321] (node [63487] (node [131071] nil nil) nil) nil))) nil))))))
set_option maxHeartbeats 0 in
theorem c1862 : Closed s1862 := forest1862.certify _

def forest1827 := (node [4127] (node [253951] nil (node [264127] nil nil)) (node [4463] nil (node [4943] (node [25111] nil (node [28031] nil (node [33023] nil (node [48767] nil (node [63487] (node [79087] nil nil) nil))))) (node [5503] (node [18287] nil (node [18541] (node [131071] (node [253951] nil (node [408703] nil (node [524287] (node [786431,1048573] (node [2373247,4194271] nil nil) nil) nil))) (node [210943] nil nil)) (node [19157] nil (node [26161] (node [52321] (node [131071,786431] nil (node [253951] nil nil)) (node [63487] nil (node [73727] nil nil))) (node [28031] (node [48767] nil (node [63487] (node [131071,210943,524287] nil nil) nil)) (node [39551] nil (node [48767] nil nil))))))) (graft c1862 (node [6277] (node [12553] (node [131071] nil (node [210943] nil (node [253951] nil nil))) (node [13183,131071] (node [253951] nil nil) (node [26161] nil nil))) (node [7873] (node [9343] (node [131071,210943] (node [524287,16777183] nil nil) (node [131071,524287,677077] nil nil)) (node [13183] (node [28031] (node [131071,524287,4194271] nil nil) nil) nil)) (graft c1938 (node [9343] (node [10663] nil (node [13183] nil nil)) (node [10663] nil nil))))))))))
set_option maxHeartbeats 0 in
theorem c1827 : Closed s1827 := forest1827.certify _

def forest1826 := (graft c1827 (node [103,191,383] (node [3967] (node [126943,524287] nil (node [131071] (node [524287,4194271] (node [7157503] nil (node [16777183] nil nil)) nil) nil)) (node [6277,12553] nil (node [8191] (node [9343] (node [47491,131071] nil (node [63487,131071] nil (node [78691] (node [131071] (node [253951,262111,524221] nil nil) nil) (node [98047] nil nil)))) (node [13183] (node [16381] (node [524287,1048573] (node [10071811] nil nil) nil) nil) (node [16381] nil nil))) nil))) (node [103,191,617,991,8191,9343] nil (node [103,191,617,991,8191,9871] (node [131071,149503] nil nil) (node [103,191,617,2467] nil (node [103,191,743] nil (node [103,191,823,991] (node [4583] (node [5503] nil nil) (node [4937,5503,7927,8191,131071] nil (node [5503,6143,7927] nil nil))) (graft c2884 (graft c2959 (node [127,257] (node [383,991,1531,1663,3061,4111,6121,7927] (node [8191,12241,16381,32887] nil (node [8191,12241,18541] nil nil)) (node [383,991,1531,1663,3061,4111,6121,8191,8221,9343] (node [16381,131071,524287,783487,2029567] nil (node [16381,131071,524287,1048573] (node [2029567,3405823] (node [4209151] nil nil) nil) (node [16381,131071,524287,1052287] nil nil))) (node [383,991,1531,1663,3061,4111,6121,8191,8221,12241,18541,24481,524287] nil (node [383,991,1531,1663,3061,4111,6121,8191,9343] nil nil)))) nil))))))))))
set_option maxHeartbeats 0 in
theorem c1826 : Closed s1826 := forest1826.certify _

def forest1763 := (node [5843] (node [6121,6361] (node [8191,12241] (node [391711] nil nil) nil) (node [6121,8191,12241,16381,23371] nil nil)) (node [6121,6143] (node [6361] (node [8191,12241,131071] (node [262111] (node [524287] nil nil) (node [391711,524287] (node [783421] (node [1572607] nil nil) (node [1048447,1048573] nil nil)) nil)) (node [8191,12721] nil nil)) (node [8191,12241,15583,16381] (node [25447] (node [391711,524287,783421,1572607] nil nil) nil) (node [8191,12241,15583,24481,25447,50893,131071] nil (node [8191,12241,15583,24571] (node [25447,50893,262111] (node [524287] nil nil) (node [25447,50893,391711] (node [524287,783421] nil nil) (node [25447,97927,131071,262111,524221,524287,786271] nil nil))) (node [8191,12241,16381] (node [24481] (node [25447,50893,131071,524287,1048573,3405823] nil (node [25447,50893,131071,524287,1048573,4194271] (node [33554167] nil nil) (node [25447,50893,131071,524287,1572607] nil nil))) (node [24571,25447,50893,131071,524287,786271] nil (node [24571,25447,50893,131071,524287,1048573] (node [3405823] (node [6514303,833830783,2147477503] nil nil) nil) nil))) nil))))) (node [6121,6361,8191,12241,12721] (node [15583,48767,131071] nil (node [15583,93497] nil (node [16381,46751] nil nil))) (node [6121,6361,8191,12241,15583,16381,24481,131071,524287] (node [786431] nil (node [1048573] (node [1615693] nil (node [1994623] nil (node [3256831] (node [3405823] nil nil) (node [3405823] nil nil)))) (node [1615693] nil (node [1689607] nil nil)))) nil))))
set_option maxHeartbeats 0 in
theorem c1763 : Closed s1763 := forest1763.certify _

def forest1718 := (node [1531,1663,3061] (node [6091,8191] nil (node [6121] (node [8191,15583,131071,524287,4194271] (node [16777183,54493183,2147483647] nil nil) (node [8191,15583,131071,1048447] nil nil)) nil)) (node [1531,1663,3181,6091] (node [8191,15583,131071] nil nil) (node [1531,1663,3181,6361,8191,12721] nil (node [1531,3061] (node [3181] (node [6091,6121,6361] (node [8191] nil (node [12241,15583,131071,194911] nil nil)) (node [6091,6121,8191,12241] (node [15583] (node [24481] (node [131071] nil nil) (node [25447,131071] (node [524287] (node [1048447] (node [1048573] nil (node [1994623] nil nil)) nil) nil) (node [25447,194911] (node [391711] nil nil) nil))) (node [16381] (node [24481,131071,194911] nil (node [25447] (node [131071,391711] nil nil) nil)) (node [24481,25447,50893] (node [131071,194911] nil nil) (node [25447,50647,50893,97927,101293,131071,262111] nil nil)))) (node [6091,6121,8191,15583,16381,25447,50893,131071,524287] nil (node [6121,6361,8191,12241,12721] nil nil)))) (node [5503,6091,6121] (node [8191,12241,15391,15583,16381,30781] nil nil) nil)) nil))))
set_option maxHeartbeats 0 in
theorem c1718 : Closed s1718 := forest1718.certify _

def forest1649 := (node [1663] (node [5503] nil (node [8191,15583] (node [48991] (node [131071] (node [1048447] (node [2096893] nil nil) nil) nil) (node [56767,131071] (node [524287] (node [699007,1994623] nil (node [1048447] (node [1048573] nil (node [1689607] nil (node [1816543] (node [1994623] nil nil) (node [1994623,2096893] (node [3405823] nil nil) nil)))) (node [1048573] (node [1816543,1994623] nil nil) nil))) nil) nil)) (node [8191,16381,48991,131071,524287,699007] nil (node [8191,16381,48991,131071,524287,908287,1048573,3405823] nil (node [8191,16381,56767] (node [131071,195967,524287,4194271] nil nil) nil))))) (node [3061,3301] nil (node [3061,3547,8191] (node [15583,92221,131071] nil nil) (node [3061,5503] (node [6121,8191,56767] (node [524287] (node [783487] nil (node [810367] nil nil)) nil) (node [6121,12241] nil nil)) (node [3061,6121] (node [8191,12241,15583] (node [24481,131071,152563] (node [524287,1048447,1048573] nil nil) (node [24481,131071,262111,524221] (node [524287,908287] nil nil) nil)) (node [8191,12241,16381,50647,56767,101293] nil nil)) (node [3301,3547,8191,15583] nil (node [3301,5503] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c1649 : Closed s1649 := forest1649.certify _

def forest1638 := (node [761] (node [1531,3061] (node [6121] (node [8191,131071] (node [262111] (node [524221] nil nil) nil) (node [12241] nil nil)) nil) (node [1531,3181,6361,8191,48991] nil (node [1531,3181,8191] nil (node [1663] nil nil)))) (graft c1649 (node [1031,1531,1663] (node [8191,9397,15583,18793,65983] nil (node [8191,9397,16381] nil nil)) (node [1031,1531,3061,3301] (node [6121,12241] nil nil) (node [1031,1531,3061,6121] (node [8191,9397,12241,15583,18793] (node [24481,131071,150343] nil nil) (node [8191,9397,12241,16381] nil (node [8191,12241,15391,15583,16381,30781,61561,65983,123121] nil nil))) (node [1117] (node [1523,1531,6091,8191,15583] nil (node [1531] (node [3061,5843] (node [6121,8191,9397,12241,18793] (node [93487] nil (node [131071,150343] (node [262111] nil nil) nil)) nil) (node [3061,6121,6143] (node [8191,9397,12241,15583] (node [97927] nil nil) (node [8191,9397,15583,18793] nil (node [8191,9397,16381] nil (node [8191,12241] (node [15583,16381] nil (node [16381,24481] nil nil)) nil)))) (node [3061,6121,6701] nil nil))) nil)) (graft c1718 (node [1531] (node [1663,2063] (node [3061,6121,8191,9397,12241,24481] nil (node [3061,6121,8191,9397,15583] (node [18793,131071,150343,262111,524287] nil (node [18793,131071,150343,524287] nil nil)) (node [3061,6121,8191,12241] (node [15583,16381,37591,131071,524287] nil nil) nil))) (graft c1763 (node [1663,3061,5503,6121,6143,8191,9397,12241,15583,16381] (node [18793,131071,150343,391711] nil nil) (node [3061,3181] nil nil)))) nil))))))))
set_option maxHeartbeats 0 in
theorem c1638 : Closed s1638 := forest1638.certify _

def forest1599 := (node [443,487] (node [5503,8191,28351] (node [1048447] nil nil) (node [5503,8191,50647,101293] (node [262111] nil nil) nil)) (node [443,1117,1531,3061] (node [6121,8191,12241,16381] nil nil) (node [443,1531] (node [1663] (node [1951,3061,6121,8191,131071] (node [249727] (node [524287] nil nil) (node [262111] (node [524287] (node [1048573] (node [6758431] nil nil) nil) nil) (node [453631] (node [524287,699007] nil (node [524287,783487,1048447,2096893] nil (node [524287,1048447] (node [1048573,2096893] (node [4194271] nil nil) nil) nil))) nil))) (node [1951,3061,6121,12241] (node [24481] nil (node [28351,131071] nil nil)) nil)) (node [1951,3061,3301,5503] (node [6121,8191] (node [12241] (node [26407] (node [131071] (node [524287] (node [1048447,1048573] nil nil) nil) nil) (node [28351,131071] (node [391711] nil nil) nil)) (node [15607,28351] nil nil)) nil) (node [1951,3061,3301,6121,8191,12241,15607,16381] (node [26407,28351,52813] nil (node [26407,28351,56701,131071,391711,524287] nil nil)) nil))) (graft c1638 nil))))
set_option maxHeartbeats 0 in
theorem c1599 : Closed s1599 := forest1599.certify _

def forest1501 := (node [4111] nil (node [8191] (node [9397,98047] nil (node [15391] (node [30781] (node [61561,123121] (node [131071] (node [4194271] nil nil) nil) (node [61561,131071] (node [249727] nil (node [262111,492487] nil (node [263167] nil nil))) nil)) nil) (node [15607] (node [16381,499423] nil (node [16447] (node [499423] (node [524287,1048447] nil nil) nil) (node [37591,75181,98047,131071] (node [262111] (node [499423] nil nil) (node [263167,524287] nil nil)) nil))) (node [16381] (node [16447,131071] (node [4194271] nil nil) nil) (node [16447] (node [37591,75181,98047,131071,249727] nil nil) nil))))) (node [9397,15607] nil nil)))
set_option maxHeartbeats 0 in
theorem c1501 : Closed s1501 := forest1501.certify _

def forest1475 := (node [1531,15391,30781] nil (node [1531,16447] (node [37591,75181,131071] (node [524287] (node [2405791,3135487] (node [4811581] nil nil) nil) nil) nil) (node [1663] (node [8191] (node [31231,131071] (node [1048447,2096893] nil nil) (node [37591] (node [75181] (node [2405791] nil nil) (node [131071,262111] (node [524221] nil (node [524287,1048573] (node [7995391] nil nil) (node [524287,1495231] nil (node [524287,1568767,4194271] nil nil)))) (node [131071,263167] (node [524287,1048447,7995391] nil (node [524287,1048573] (node [4811647] nil nil) (node [524287,1568767] nil nil))) (node [131071,499711,524287,1048447] nil nil)))) nil)) nil) (graft c1501 (node [3301] (node [4111,8191,26407] (node [32887,52813] nil nil) nil) (node [3847] (node [4111,8191,8221,131071] (node [262111,263071] (node [524287] nil nil) (node [262111,499711] nil (node [263071] nil nil))) nil) (node [4111,6343,8191,8221,9397] nil (node [4111,8191] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c1475 : Closed s1475 := forest1475.certify _

def forest1471 := (node [311] (node [8191,37591] (node [131071,499711,524287,1048447] nil nil) nil) (graft c1475 (node [443,1663] nil (node [443,1951,3301,8191,15607] nil (node [443,1951,4111,8191] (node [8221,15607,28351,131071,262111] (node [405781] nil nil) (node [8221,15607,28351,131071,263071,499423] nil nil)) (node [487] (node [887,8191,15583] (node [262111] nil nil) (node [887,8191,16381] (node [131071,524287,908287] (node [16842751] nil nil) nil) (node [887,8191,16447,131071] nil (node [1523,4111] (node [6091,8191,8221] (node [131071] (node [263071] (node [1048447] nil nil) (node [524287] nil nil)) (node [194911] (node [262111] nil nil) nil)) (node [6091,8191,15391] nil (node [6091,8191,15583] nil (node [8191,8221] nil nil)))) (node [1663] (node [4111,5843,8191] (node [8221] (node [23371,131071,262111,263071] nil (node [37591,75181,93487,131071] nil (node [37591,75181,131071] nil nil))) nil) (node [4111,6143] (node [8191,8221] (node [15583] (node [524287] nil nil) (node [16381] nil nil)) (node [8191,15583] nil nil)) (node [4111,8191] (node [8221,9397,15583] (node [18793,150343] nil (node [18793,263071] nil nil)) (node [8221,9397,16381,18793,131071] nil nil)) nil))) nil))))) nil))))))
set_option maxHeartbeats 0 in
theorem c1471 : Closed s1471 := forest1471.certify _

def forest1432 := (node [761] (node [1951] (node [8191,15391,123127] (node [131071,524287,1048447,1048573] nil nil) (node [8191,15607] (node [131071,246271] nil (node [131071,262111] (node [290701,499423,524221,524287,1048573,37209727] nil nil) nil)) (node [8191,16381] nil nil))) (node [3181,6361] nil nil)) (node [887] (node [1117] (node [131071,524287] (node [908287] nil nil) nil) (node [1663] nil (node [1951,3547] nil (node [1951,5503] (node [8191,15607,56767,131071] (node [1048447] nil nil) (node [8191,15607,56767,262111] (node [499423] nil nil) (node [8191,15607,56767,388111] (node [499423] nil nil) (node [8191,16381] (node [56767,131071,524287] (node [572311] nil (node [1048573,1397761] (node [2795521,4194271] (node [43369987] nil nil) nil) nil)) nil) nil)))) nil)))) (node [1031] nil (node [1523,1663,3181] (node [6091,6361,8191,131071,194911] (node [499711,524287] nil nil) nil) (node [1523,1951] (node [3181,6091,6361] (node [8191,9931] nil nil) nil) (node [1663] (node [1951,3181,6143] nil nil) nil))))))
set_option maxHeartbeats 0 in
theorem c1432 : Closed s1432 := forest1432.certify _

def forest1431 := (graft c1432 (graft c1471 (node [311,383,1531,1951] nil (node [311,383,1531,3061] (node [5503] nil (node [6121,8191] (node [9397,18793] (node [131071] nil nil) (node [12241] (node [15493] nil (node [16381] (node [46027] (node [131071] nil nil) (node [75883] nil nil)) (node [20983,37591] nil (node [24481] (node [37591,75181] (node [131071,524287,4194271] nil (node [131071,1048447] nil nil)) nil) (node [31231] nil nil))))) nil)) nil)) (graft c1599 nil)))))
set_option maxHeartbeats 0 in
theorem c1431 : Closed s1431 := forest1431.certify _

def forest1382 := (node [6143,8191,12241,16381] (node [24481,524287] nil (node [24571] (node [524287] nil nil) (node [31231,131071] (node [391711] nil (node [524287,974431] nil nil)) nil))) (node [6143,8191,12241,20983,24481] (node [131071,167863,524287] (node [1048447] nil (node [1048573] nil nil)) nil) (node [6143,8191,12241,20983,24571,131071] (node [167863] nil (node [262111] nil nil)) (node [6143,8191,12241,20983,24571,167863] nil (node [6143,8191,12241,24481,24571] nil (node [6143,8191,12241,24571] nil (node [7103] (node [8191,12241,16381,28411] (node [56821,131071,283111] (node [524287] (node [4194271] (node [16777183,29092351] nil nil) nil) nil) (node [56821,131071,391711] (node [524287,1132447] nil nil) (node [56821,131071,499711,524287,1048573] nil nil))) (node [8191,12241,20983] nil nil)) nil)))))))
set_option maxHeartbeats 0 in
theorem c1382 : Closed s1382 := forest1382.certify _

def forest1355 := (node [12241,14207] (node [131071] (node [262111] (node [391711] nil (node [524221] nil nil)) (node [391711,524287] (node [783421,1048447,1048573] nil nil) nil)) nil) (node [12241,16381] (node [60901] (node [131071] nil (node [391711] nil nil)) (node [72223] nil (node [97927] (node [131071,393143] nil (node [131071,407221,499711] nil (node [131071,499711] nil nil))) nil))) (node [12241,24481] (node [31231,131071,262111] (node [524287,12534271] nil (node [974431] nil nil)) (node [31231,131071,374771] nil (node [31231,131071,407221] nil (node [31231,131071,524287] (node [974431] (node [1048447,1048573,1948861,3897721,4194271] (node [33554167,498908287] nil nil) nil) nil) nil)))) nil)))
set_option maxHeartbeats 0 in
theorem c1355 : Closed s1355 := forest1355.certify _

def forest1313 := (node [3181] (node [6121] (node [8191] (node [31231] nil nil) (node [12241,25447] (node [50893] (node [131071,316031] nil (node [131071,391711] (node [499711,524287,783421,1048573,4194271,6267367,6514303] nil nil) nil)) nil) nil)) (node [6361,8191,31231] (node [131071,524287] (node [16777183,2147483647] nil nil) nil) nil)) (node [4127,6121] (node [8191,12241,60901] nil (node [8191,12241,72223] nil (node [8191,12241,97927] (node [131071,262111] (node [524287] nil nil) (node [131071,264127,524287] nil nil)) (node [8191,12241,131071,262111,264127,391711,524221] nil nil)))) (node [4513] (node [6121,8191,12241] (node [24481] nil (node [33023] nil nil)) nil) (node [4937] (node [6121] (node [8191,12241,20983] (node [131071] (node [167863] nil nil) nil) (node [8191,12241,24481] nil nil)) nil) (node [5503,6121,6143] (node [8191] (node [499711] nil (node [524287] (node [783487] nil (node [974431,1048447] nil nil)) nil)) (node [12241,24481] nil (node [12241,24571,391711] nil (node [12241,31231] (node [131071,391711,524287] nil nil) nil)))) (node [5503,6121,7103,12241,28411,56821] nil (graft c1355 (graft c1382 nil))))))))
set_option maxHeartbeats 0 in
theorem c1313 : Closed s1313 := forest1313.certify _

def forest1276 := (node [1031] (node [1951,8191,131071] (node [524287] (node [1048447] nil (node [1048573] nil nil)) nil) nil) (node [1531] (node [1951,3061] nil (node [1951,3181] (node [8191,131071] (node [195967] nil (node [249727] nil (node [524287] (node [786431] nil (node [1048447,1048573] (node [1685503] (node [2096893] nil nil) nil) nil)) nil))) (node [8191,195967] nil (node [15607] (node [25447,50893] nil nil) nil))) (node [1951,4127] (node [8191,15607] (node [131071,195967] nil nil) nil) (node [1951,5503] (node [8191] (node [14207] (node [15607,131071] nil (node [16381] nil nil)) (node [15607,16381] (node [131071,195967] nil nil) (node [15607,18371] (node [73483,131071] (node [499423] nil nil) nil) (node [16381] nil nil)))) nil) (node [1951,7103] nil (node [2063] nil (node [2927] nil (graft c1313 nil)))))))) (node [1951] nil nil)))
set_option maxHeartbeats 0 in
theorem c1276 : Closed s1276 := forest1276.certify _

def forest1245 := (node [487] (node [1531] (node [8191] (node [524287] nil nil) (node [13183] nil nil)) (node [2297] nil (node [3181,4943,8191] nil (node [3181,5843] (node [6361,8191] nil nil) (node [3181,6143,6361,8191] nil (node [3181,6143,8191] (node [13183] nil (node [15583,16381] nil (node [15583,24571,25447,50893,131071] (node [262111,524287] nil nil) nil))) (node [3181,6361] (node [8191,12721] (node [15583] nil nil) nil) (node [5503] (node [6143,7621,8191,15241] nil nil) nil)))))))) (node [617,1531] (node [2467] (node [8191,48991] (node [131071] nil nil) nil) (node [3061,8191] nil (node [3181] (node [8191,9871,131071,195967] nil (node [8191,16381] nil nil)) nil))) (node [617,1951,3181,6361] nil (node [617,2467,3181,4933] nil (graft c1276 (node [887] (node [1531,1951] (node [3061] (node [8191,13183] nil (node [8191,16381] nil nil)) nil) (node [1531,3061,3547,5503,6121,12241,131071] nil (node [1531,3061,3547,6121] (node [8191,12241,16381,131071] (node [391711] nil nil) (node [8191,12241,20983] (node [131071] nil nil) nil)) nil))) (node [1031] (node [1531,1951,3061,6121,8191] (node [15607] (node [131071] (node [262111] nil nil) nil) (node [16381] nil nil)) nil) (node [1531] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c1245 : Closed s1245 := forest1245.certify _

def forest1191 := (node [5503] nil (node [6143,24571,131071] nil (node [7621] nil (node [8191] (node [13183] (node [72223] nil (node [131071] (node [169607] nil (node [194101] nil (node [196583] nil (node [262111] (node [305471] nil (node [316391] nil (node [335743] nil (node [374783] nil (node [499711,524287] (node [1048573,4194271] (node [4534951,33554167] nil (node [10071811] nil nil)) nil) (node [524221] (node [524287,786431] nil (node [524287,1048573] (node [3902167] nil (node [4194271] (node [6291437] (node [10071811] nil nil) (node [7995391] nil nil)) nil)) nil)) (node [524287] nil nil))))))) nil)))) nil)) (node [14207] (node [131071] nil nil) (node [16381] (node [50263] nil (node [53147] (node [131071,499711] nil nil) (node [72223] nil nil))) (node [20983] (node [36671,131071] nil nil) nil)))) nil))))
set_option maxHeartbeats 0 in
theorem c1191 : Closed s1191 := forest1191.certify _

def forest1119 := (node [8191] (node [15607] (node [131071] (node [262111] nil (node [499423] (node [1048447,2096893] nil nil) (node [524287,786431] nil (node [524287,1048447] (node [1048573] (node [18874367] nil nil) (node [2096893,3145721] nil (node [2096893,3405823] (node [4194271,33554167] nil (node [4194271,36457951] (node [1166654431] nil nil) nil)) nil))) nil)))) (node [149503] nil (node [242797] nil (node [262111] nil nil)))) (node [16381,79823] nil (node [16381,131071] (node [242797] nil (node [249727,524287] (node [1048573] (node [18874367] nil (node [33548287] (node [33810431] nil (node [38273023] nil nil)) (node [33810431,67108351] (node [127860223,153064063,536866807] nil nil) (node [38273023] nil nil)))) (node [1498361,4194271] nil nil)) nil)) (node [16381,132071] nil nil)))) nil)
set_option maxHeartbeats 0 in
theorem c1119 : Closed s1119 := forest1119.certify _

def forest1107 := (node [1951,4127] (node [8191,131071] (node [196583] nil (node [249727,524287] nil (node [262111,524287] nil (node [264127] (node [524287,1048447,2096893] (node [4194271,33554167] (node [248625151] nil nil) nil) nil) nil)))) (node [8191,149503] nil (node [8191,242797] nil nil))) (graft c1119 (node [1951,6143] (node [8191,15607] (node [36857] nil (node [66047,131071] nil (node [79823] nil nil))) (node [8191,16381] (node [33023] nil (node [36857] nil nil)) (node [8191,24571] (node [25111] (node [131071,249727] nil (node [131071,262111] nil (node [131071,524287] (node [786271,786431,1048447,1048573] nil nil) nil))) (node [28031] nil (node [33023,131071,149503] nil nil))) (node [8191,25111,36857,50221,131071] nil (node [9343] nil nil))))) (node [1951,6277,8191,12553] (node [131071] (node [249727] (node [262111] (node [524287] (node [1048573] (node [67108351] nil nil) (node [1606783,3405823] nil (node [1606783,4194271] nil nil))) nil) nil) (node [262111] (node [524221] nil nil) nil)) nil) (node [1951,8191] (node [9343,15607,16381,79823] nil nil) (node [2063] (node [6143,8191,9343] (node [131071,262111,524287] nil (node [131071,499711] nil nil)) nil) (node [2927] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c1107 : Closed s1107 := forest1107.certify _

def forest1089 := (node [71] (node [1663,3181,8191,25447,50893] nil (node [1951] nil nil)) (node [73] (node [773,8191,16381] nil (node [1031] (node [1951] (node [131071,524287,1048573] nil nil) (node [6143] (node [7591] nil nil) nil)) (node [1117] (node [1951,15607,131071] nil (node [2927] nil nil)) (node [1151] (node [1663] nil (node [4603] (node [6277] nil nil) nil)) (graft c1107 (node [1951,2063,6143] (node [7591,8191,15607,131071] nil (node [7591,8191,24571] nil nil)) nil)))))) (graft c1191 (node [103,257] (node [823] (node [3083] nil (node [4937] (node [8191,131071,315967,524287] nil nil) (node [6143,8191,24571] (node [131071] (node [262111] nil (node [499711,524287] nil (node [524287] (node [786271,974431] nil (node [786271,1048447,1048573] nil (node [974431,1048447,1048573] nil nil))) nil))) nil) (node [7103] nil nil)))) (node [887,4111] (node [8191,32887] nil nil) nil)) (graft c1245 (node [103,443] nil (node [103,487,617] nil (graft c1431 nil))))))))
set_option maxHeartbeats 0 in
theorem c1089 : Closed s1089 := forest1089.certify _

def forest1037 := (node [991,7927] nil (node [991,8191,131071] (node [246271] nil (node [262111,340903] (node [524221] nil nil) (node [262111,445183] nil (node [262111,524221] (node [524287,633151] nil (node [524287,770047] nil nil)) (node [262111,524287] nil (node [340903] nil nil)))))) (node [1663] (node [3181,8191,16381] (node [25447,131071,524287,770047] nil nil) (node [3967] (node [7933,8191,27823,131071,524287,1015423] nil nil) nil)) nil)))
set_option maxHeartbeats 0 in
theorem c1037 : Closed s1037 := forest1037.certify _

def forest1012 := (node [5503] (node [6007,6143] (node [7933,8191,9397] (node [131071,262111] (node [524287] (node [1048573] (node [67108351] nil nil) nil) nil) (node [131071,524287,572311] (node [1015423,1048447] nil nil) nil)) (node [7933,8191,15391,24571] (node [123127] nil (node [131071,492511] (node [524287,786271] nil nil) nil)) (node [7933,8191,15391,30781,61561] nil (node [7933,8191,16381] (node [24571] (node [63463,524287] (node [786271] nil nil) nil) nil) (node [8191] (node [9397,16381,18793,126943] (node [131071,150343,524287,1048573,1202743] (node [4194271,33554167] nil nil) (node [131071,150343,524287,1202743] nil nil)) nil) nil))))) (node [6143] nil nil)) nil)
set_option maxHeartbeats 0 in
theorem c1012 : Closed s1012 := forest1012.certify _

def forest987 := (node [3967,4127] (node [6007,8191] nil nil) (node [3967,5503] (node [6007] (node [8191,16381] (node [26407,131071,13520383] nil nil) (node [8191,23801] nil nil)) (node [6143] (node [7933,24571,26407,63463] nil (node [8191,16381,26407,131071,524287] (node [1048573,1174231] nil (node [1048573,2031103,4194271,6152191] (node [25161727] nil nil) nil)) (node [8191,24571] (node [26407,52813,131071,524287,786271] nil nil) nil))) (node [7103] nil (node [7933,8191,16381,26407,52813] nil nil)))) (node [3967,6007,7103] nil (node [3967,6007,7933] nil (node [3967,6143] nil nil)))))
set_option maxHeartbeats 0 in
theorem c987 : Closed s987 := forest987.certify _

def forest934 := (node [3301] (node [3967,6007] nil (node [3967,6143] nil (node [3967,7933,8191] (node [131071,262111] (node [524287] (node [1048573] nil nil) nil) (node [131071,524287] nil nil)) (node [3967,8191] (node [16381,25447,26407] nil (node [16381,25447,50893,126943,131071,524287] nil (node [23801,25447,26407,95203] nil (node [25447] nil nil)))) (node [6007] (node [6143] (node [8191,26407] nil nil) (node [6361,8191,16381] (node [253951] nil nil) (node [6361,8191,26407,52813] (node [131071,524287] (node [1048447] (node [1048573,2096893] nil nil) nil) (node [253951] nil nil)) (node [6361,8191,26407,63487,131071,262111] nil nil)))) (node [6143] (node [6361,8191,16381,131071,524287,1048573,1572607,4194271] nil (node [6361,8191,26407] (node [52813,131071,253951,262111] nil (node [52813,131071,253951,524287] (node [1048447,1048573] nil (node [1048447,1572607] nil nil)) (node [52813,131071,262111] (node [524221,524287,3256831] nil nil) nil))) (node [8191] nil nil))) (node [6361] nil nil))))))) (node [3967,6007,6143] (node [8191] (node [16381,24571,131071] (node [524287] (node [786271,1048573] (node [2031103,6514687,49209343] nil nil) nil) nil) (node [24571,25447,50893] (node [131071,262111,524287] nil (node [131071,412567] nil nil)) nil)) nil) (node [3967,6007,6361,8191] nil (node [3967,6007,7933] (node [8191,16381,25447,50893] (node [63463,131071,195071] nil nil) nil) (node [3967,6143] (node [6361,8191,12721,24571,524287] nil (node [7933,8191,16381,24571] nil nil)) (node [3967,6361] nil nil))))))
set_option maxHeartbeats 0 in
theorem c934 : Closed s934 := forest934.certify _

def forest871 := (node [18793,131071,144167] (node [253951,524287,1048573] nil nil) (node [18793,131071,150343] (node [253951,507901,1202743] nil (node [253951,524287] (node [1048573] (node [3405823] (node [8126431,67108351] (node [260045791] nil nil) nil) (node [4194271] (node [8126431] (node [33548287] (node [33554167] (node [65011447] (node [319668511] nil (node [590512127] nil nil)) nil) nil) (node [33554167,49209343] nil nil)) nil) nil)) (node [1153343] nil (node [1202743] (node [2288287] nil (node [3145721] nil (node [3405823] (node [4194271] (node [33548287] nil nil) (node [8126431,9621943] nil nil)) (node [4194271] (node [8126431] (node [9621943] (node [16252861,33554167] nil (node [16777183] (node [33548287] nil (node [33554167,260045791] nil (node [49209343] nil nil))) (node [33548287] (node [33554167,49209343,65011447] nil nil) nil))) (node [16252861] nil nil)) (node [8454143] nil nil)) (node [4226297] nil nil))))) nil))) (node [253951,528383] nil nil))) (node [18793,144167] nil nil)))
set_option maxHeartbeats 0 in
theorem c871 : Closed s871 := forest871.certify _

def forest788 := (node [6143] (node [131071] nil nil) (node [8191,37591,63487] (node [131071] nil nil) (node [8191,37591,75181] (node [79823] nil (node [131071] (node [132071] nil (node [144167,253951,1048447] (node [2405791] nil nil) (node [144167,262111] nil (node [196583] (node [253951,524287,1048573,2405791,3145327] nil (node [253951,524287,1048573,2405791,3405823] nil nil)) (node [253951] (node [262111,507901,524287] (node [2405791] (node [3405823,4194271,4811581,9623161] nil nil) nil) (node [262111,524221] (node [524287,1048573] (node [4194271] (node [8126431] (node [33554167] (node [49209343,65011447,1073733343] nil (node [54493183] nil nil)) nil) nil) nil) (node [524287,2405791] (node [3145721,4194271] nil (node [3405823] (node [4194271,4811581,8126431,16777183] nil (node [4194271,4811581,9623161] nil nil)) nil)) nil)) (node [262111,524287] (node [786431,1048573,2405791,3405823] nil nil) nil))) nil))))) nil)) (node [9397] (node [18793,131071] (node [150343,253951,524287] nil nil) nil) nil))))
set_option maxHeartbeats 0 in
theorem c788 : Closed s788 := forest788.certify _

def forest787 := (graft c788 (node [6143] (node [8191] (node [16381] (node [524287] (node [1048573] (node [6152191,25161727] nil (node [6152191,33548287] nil nil)) (node [1397761,2795521] nil (node [1572607] nil nil))) nil) (node [24571] (node [131071] (node [186247] nil (node [190753] nil (node [253951,262111,407221,507901] nil (node [253951,262111,407221,524221,524287,786271,4194271] nil (node [253951,262111,407221,524221,524287,1048573] nil (node [253951,262111,507901] (node [524221,524287,786271] nil nil) nil)))))) nil) (node [37591,63487,75181,131071] nil nil))) nil) (node [7103,8191,16381,113647] (node [131071,253951,524287] nil nil) (node [7103,8191,28411] nil (node [7873,8191] nil (node [8191,9011] (node [9397] nil nil) (node [8191,9397,16381,18793,253951] (node [524287,6152191,8126431,16777183] nil nil) nil)))))))
set_option maxHeartbeats 0 in
theorem c787 : Closed s787 := forest787.certify _

def forest702 := (node [699007] nil (node [786431] (node [6152191] (node [196870111,6920634367] nil nil) nil) (node [1048573] (node [2288287] nil (node [3405823] (node [5457817] nil (node [6152191] (node [49217527] nil (node [67108351] (node [90166183] (node [536866807] nil nil) (node [100650623] nil (node [196870111] nil nil))) nil)) nil)) (node [4194271] (node [4696261] (node [33554167] nil nil) (node [5457817] nil (node [6152191] (node [18785047] (node [33554167] (node [1073733343,2147483647] nil nil) (node [49217527] (node [98435053] (node [2147477503] nil nil) nil) nil)) (node [19396213] (node [33554167] nil nil) (node [33554167] (node [36612607] (node [73225213] nil nil) (node [49217527] (node [54493183,90166183] (node [326959097] nil (node [386870447] nil nil)) (node [54493183,98435053] (node [201325001] nil nil) (node [90166183] nil nil))) nil)) (node [36612607] nil nil)))) (node [6291437] nil (node [11184127] nil nil))))) (node [4696261] (node [6152191] (node [9392521] (node [300560671] nil nil) nil) (node [6291437] nil (node [6758431] nil nil))) (node [6152191] nil nil))))) (node [1144523] nil (node [1689607] (node [4194271] nil nil) (node [2097023] nil nil))))))
set_option maxHeartbeats 0 in
theorem c702 : Closed s702 := forest702.certify _

def forest676 := (node [8191] (node [37591] (node [524287] (node [682237] nil (node [1015423] nil (node [1048447,2096893] nil nil))) nil) (node [48767,131071] (node [524287] (node [4194271] nil nil) nil) (node [63463] (node [79823] nil (node [131071] (node [190753] (node [524287] nil (node [1048447,2096893] nil nil)) (node [193757] nil (node [195071] (node [1048447,2096893] nil nil) (node [196583] (node [524287] (node [6152191] nil nil) nil) (node [262111] (node [380777] nil (node [524221] (node [786431] nil nil) (graft c702 nil))) (node [262127] (node [524287,1048447] nil (node [524287,1048507] nil nil)) (node [288383] (node [524287,699007] nil (node [524287,1048447] (node [2096893] nil nil) nil)) (node [305471] nil (node [380777,524287] (node [699007,1048573] nil (node [699007,1523107] nil (node [1048447] (node [1048573,1523107] nil (node [1048573,2096893,6152191] (node [24369727] (node [49217527] nil nil) nil) (node [1523107] (node [2096893,4194271,6152191,16777183] nil nil) nil))) nil))) (node [404113] nil (node [524287] (node [699007] nil nil) nil))))))))))) (node [190753] nil nil))) (node [66047] nil (node [76367] nil (node [79823] (node [131071,262111,524221,524287,699007] nil nil) nil)))))) nil)
set_option maxHeartbeats 0 in
theorem c676 : Closed s676 := forest676.certify _

def forest629 := (node [6007] (node [25447,131071] (node [524287,1048573] (node [6463537] nil (node [13028863] nil nil)) (node [524287,1153343] nil nil)) nil) (node [6143,24571,131071] nil (node [6143,25447] (node [131071,253951,524287] (node [1572607,8126431] nil (node [1689607] nil (node [3120643] nil (node [3405823] (node [4194271,6152191] nil nil) (node [4194271] nil nil))))) nil) (node [8191] (node [11903,131071] (node [524287,3047167,4194271] nil nil) (node [16381] (node [48767] nil nil) (node [25447,48767] (node [50893,131071,253951] (node [524287,1048447,4194271] nil (node [524287,1048447,6152191] nil (node [524287,1048573] (node [4194271] nil (node [6152191] nil nil)) nil))) nil) (node [25447,50893,63487] nil nil)))) nil))))
set_option maxHeartbeats 0 in
theorem c629 : Closed s629 := forest629.certify _

def forest627 := (node [2063] nil (graft c629 (node [3967] (node [4127] nil (node [5503] nil (node [6143] nil (node [7103] (node [7933,131071] (node [524287,1015423,1048573] nil nil) (node [8191,113647] nil (node [8191,126943,131071] (node [4194271] nil (node [6152191] nil nil)) (node [8191,131071] (node [262111] (node [524221,524287] (node [2031103] nil (node [3405823] nil (node [4194271,6152191] nil nil))) (node [524287,1048573] nil nil)) nil) nil)))) (graft c676 (node [8191,9011] (node [37591,75181] nil nil) (node [8191,9397] (node [33023] (node [126943,131071,524287,1048447,2096893] nil nil) nil) (node [8191,16381] nil nil)))))))) (graft c787 (node [6007] (node [6143,8191] (node [16381] (node [63487,524287] (node [1572607] (node [16777183] nil nil) nil) (node [98641] nil (node [131071,253951,444517] (node [507901,524287,1572607] nil (node [524287] (node [699007,1048573] nil nil) nil)) nil))) (node [24571,37591,131071,524287] (node [786271,1048447] (node [4194271] (node [16777183,33554167] (node [54493183] nil nil) nil) nil) (node [1048447] nil nil)) (node [24571,37591,253951] nil nil))) (node [7103] nil (node [7873] nil (graft c871 nil)))) (node [6143,8191] (node [9397,16381] nil (node [10663,16381,24571,37591,75181] nil nil)) (node [7103] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c627 : Closed s627 := forest627.certify _

def forest576 := (node [3967] nil (node [5503] (node [6007,8191] (node [524287] nil nil) (node [6091] (node [8191] (node [194911] (node [524287] nil nil) (node [253951] (node [524287] (node [1048447,2096893] nil (node [1048573] nil nil)) nil) (node [262111] (node [524287,572311] nil nil) nil))) (node [15391,30781,61561,131071,253951,492487] nil nil)) nil)) (node [6007] (node [6091,8191] (node [71551] nil (node [98641] nil (node [131071] (node [194911] (node [246271] (node [262111,524287] nil nil) (node [253951] (node [262111] (node [507901,4194271] nil (node [524221,4194271] nil (node [524287] (node [4194271,16777183] (node [24948607] nil (node [32505727] nil nil)) (node [4194271,18792373] nil (node [4194271,19396213] nil (node [4194271,24948607] nil (node [4579327] nil (node [8126431] (node [16252861] nil nil) nil)))))) nil))) (node [444517,524287,1048447,2096893] nil (node [507901] (node [524287,851863] nil (node [524287,1048447,1048573,4194271,24948607] nil (node [524287,1048447,1048573,4194271,33554167,49209343] nil nil))) nil))) (node [262111,444517] nil nil))) (node [246271] nil (node [253951] (node [262111,444517] nil nil) nil))) nil))) (node [8191] nil nil)) (node [6091,8191,10663,15391,85303,131071] nil (node [6091,8191,15391] (node [16381,30781,61561] nil nil) nil)))))
set_option maxHeartbeats 0 in
theorem c576 : Closed s576 := forest576.certify _

def forest537 := (node [6143] (node [24571,82657] nil nil) (node [8191] (node [9397] (node [131071] nil (node [253951] (node [524287] (node [1048447,1048573,2096893] nil nil) nil) (node [262111] nil nil))) (node [11903] nil (node [14207] nil (node [16381] (node [37591] (node [63487,131071,524287,571903] nil (node [75181] (node [131071] (node [214463] nil (node [253951] (node [507901] nil (node [524287] (node [2405791] nil (node [3145721] nil (node [4194271] (node [6152191] nil (node [8126431] (node [16777183] nil nil) nil)) (node [6152191,8126431,9623167,16777183] (node [33548287] nil nil) nil)))) (node [571903,2405791] (node [6152191] nil nil) (node [571903,4194271,6152191,8126431] nil (node [786431] nil nil))))) (node [288383] nil (node [393143] nil (node [524287] nil nil))))) nil) nil)) nil) nil)))) nil))
set_option maxHeartbeats 0 in
theorem c537 : Closed s537 := forest537.certify _

def forest507 := (node [8191] (node [851863] nil (node [1048447] (node [6152191] (node [15761407] nil nil) nil) (node [1173343] (node [6152191] nil nil) (node [2029567] nil nil)))) (node [9011,131071] (node [524287,576703] (node [1173343] nil nil) nil) (node [9397,131071] nil (node [15391] (node [30781,61561] (node [123121] nil (node [131071] (node [699007] nil (node [786431] nil nil)) (node [190753] nil nil))) nil) nil))))
set_option maxHeartbeats 0 in
theorem c507 : Closed s507 := forest507.certify _

def forest505 := (node [887] nil (graft c507 (node [1031] (node [8191] (node [37591,131071] (node [253951,524287] (node [6152191] nil nil) (node [253951,1048447] nil (node [262111,524287] nil nil))) (node [53611] nil (node [63487] nil (node [65983,131071] nil nil)))) nil) (graft c537 (node [1487] (node [6007] (node [8191,9397,18793,131071] nil nil) nil) (graft c576 (graft c627 (node [2063] (node [3301] (node [6007,8191,26407,131071,253951] (node [262111] (node [524287,2112511] nil nil) (node [444517] nil nil)) nil) (node [3847,3967,8191] nil (node [3967] (node [6007] (node [8191,16381] (node [37591,126943,131071,524287] nil nil) nil) (node [7933,8191,15391,16381,123127,131071,524287,528127,1015423] nil (node [7933,8191,15391,30781] (node [61561,63463,131071] nil nil) nil))) nil))) (node [2293] (node [3301] (node [5503] nil nil) (node [5503,6007,6143,8191,24571] nil nil)) (graft c934 (graft c987 (node [3847] (node [3967,5503,6007,7933] (node [8191,131071] nil nil) (node [3967,5503,6143,7933,8191,63463,131071] nil nil)) (graft c1012 nil)))))))))))))
set_option maxHeartbeats 0 in
theorem c505 : Closed s505 := forest505.certify _

def forest480 := (node [1117] (node [8191,11887,131071] (node [262111] (node [524221,524287,1048573] nil (node [524287] nil nil)) (node [380383,524287,571903] nil nil)) nil) (node [1663] (node [2971,8191,23767] (node [131071,262111] (node [524221] (node [524287,4194271] nil nil) (node [524287] nil nil)) nil) (node [2971,8191,27823] (node [95071,131071,524287] (node [1048447] nil nil) nil) (node [2971,8191,37591,75181] (node [95071,524287] nil (node [131071] (node [262111,380287] nil nil) nil)) (node [2971,9397] nil (node [3181] (node [8191,25447] nil nil) nil))))) (node [2971] (node [3181] nil nil) nil)))
set_option maxHeartbeats 0 in
theorem c480 : Closed s480 := forest480.certify _

def forest430 := (node [5503] (node [7933] (node [8191] (node [262111,524287] nil (node [524287] (node [1015423,1048447] nil nil) nil)) (node [9007] nil nil)) (node [8191,9007] (node [103141] nil (node [126943] (node [131071,234181] nil (node [131071,407221] (node [524287,1048447] nil nil) (node [131071,524287] (node [572311] (node [1048447] (node [1144621,16248703] nil nil) nil) (node [1048447,1048573,1397761,2096893,2795521] nil nil)) nil))) (node [131071,234181] nil nil))) (node [8191,15391] (node [30781,61561,123121,131071] nil (node [30781,61561,126943] (node [131071,524287] (node [1048573] nil nil) nil) (node [30781,61561,131071] nil nil))) nil))) (node [7933,8191,9007] (node [15391] (node [131071] (node [524287] nil nil) nil) (node [16381] (node [131071,234181] nil (node [131071,246271,524287,1015423] nil nil)) (node [18013,63463] nil (node [18013,131071] (node [144103,246271] nil (node [144103,262111] nil (node [144103,524287] (node [699007,1015423] nil nil) (node [246271] nil nil)))) nil)))) (node [7933,8191,9397] nil (node [7933,8191,15391,16381,30781,61561,131071,492487,524287] nil (node [7933,9007] nil (node [8191] (node [9007,15391] (node [16381] (node [18013] nil nil) (node [18013,30781,61561,123121,126943,131071,144103] nil (node [18013,30781,61561,123121,131071] nil nil))) nil) nil))))))
set_option maxHeartbeats 0 in
theorem c430 : Closed s430 := forest430.certify _

def forest397 := (node [2251] (node [5503] (node [37591,72031,75181] nil nil) (node [8191] (node [9397,131071] (node [253951,524287,774343] nil (node [253951,524287,1048447] nil (node [262111] nil nil))) (node [10663] (node [72031,131071] nil nil) (node [15391] (node [30781,61561] nil (node [30781,72031] (node [144061] nil nil) (node [30781,131071] nil nil))) (node [16381] (node [37591,72031] nil nil) nil)))) nil)) (node [2293] nil (node [3181] (node [3301,26407] nil (node [3967,9007,131071] (node [524287,2031103] nil nil) (node [6361,8191] (node [12721,131071,253951] (node [524287] nil nil) nil) (node [7873] nil (node [8191] (node [9007,16381,18013] nil nil) nil))))) (node [3301] (node [5503] nil nil) (node [3847] (node [5503] nil nil) (graft c430 (node [5503,7873] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c397 : Closed s397 := forest397.certify _

def forest384 := (node [443,5503] (node [92143] nil nil) (node [443,8191] (node [16381] (node [71551] nil (node [92143] (node [131071,253951,524287,8126431] nil nil) nil)) (node [23311] nil (node [28351,39103] nil (node [28351,56701,63487] (node [131071,262111,524221] (node [524287,1048573] nil nil) nil) nil)))) (graft c397 (graft c480 (graft c505 (graft c1037 (node [887] (node [991] (node [5503] (node [8191,56767,524287] (node [745231] nil (node [770047] nil nil)) nil) nil) (node [1117] nil (node [1663,3547] (node [3967,5503] (node [126943,131071,524287,1048573] (node [3405823,4194271,16248703,33554167,682840063] nil nil) nil) (node [3967,8191,16381,126943,131071] (node [524287] (node [14415007] nil (node [16248703] nil nil)) (node [770047] nil nil)) nil)) (node [3301,3547,3967] nil nil)))) (node [991] (node [1031,3301] nil (node [1117] (node [6143,8191] nil nil) (node [1523] (node [1663,8191] (node [16381,131071,340903] nil (node [16381,131071,445183] nil nil)) (node [3181,6091] (node [7927,8191,16381,131071,524287] nil (node [7927,8191,25447,50893] (node [131071,524287,1048447] nil nil) nil)) nil)) (node [1663] (node [2063] (node [7927,8191,9397,131071,262111] nil nil) (node [3181,6143,6361,8191] (node [12721,131071,262111,524221,524287,745231] nil nil) nil)) nil)))) (node [1523] nil nil)))))))))
set_option maxHeartbeats 0 in
theorem c384 : Closed s384 := forest384.certify _

def forest302 := (node [6143] nil (node [7933] (node [13183] nil nil) (node [8191] (node [13183] (node [126943] (node [524287,1048447] nil nil) (node [131071] (node [262111] nil (node [407221] nil (node [445183] nil (node [524287] (node [770047] (node [786431] nil (node [1048447] (node [3902167] nil (node [4194271,16777183,33554167] (node [402603647] nil nil) nil)) nil)) (node [1048447] (node [1048573] (node [2478403,4194271,33554167] nil nil) (node [2031103] nil nil)) nil)) nil)))) (node [262111] nil nil))) (node [14207,126943] nil (node [14207,131071,262111] nil (node [16381] (node [79103] nil (node [121951,126943] (node [131071,524287,1048573,4194271] nil nil) (node [126943] (node [131071,210943] nil nil) nil))) (node [18047] nil nil))))) nil)))
set_option maxHeartbeats 0 in
theorem c302 : Closed s302 := forest302.certify _

def forest296 := (node [4127] (node [8191] (node [126943] (node [131071,262111] nil nil) nil) nil) (node [4943] nil (graft c302 (node [6143,7933,13183] nil (node [6143,8191] (node [16381,27823] nil nil) (node [7103,8191] (node [13183] nil nil) (node [7621] (node [7933] (node [8191,131071] (node [262111] nil (node [524287] (node [682237] nil (node [761567] nil (node [770047] (node [1015423] nil nil) (node [1015423] (node [1048447,2096893] nil nil) (node [1048447,1048573] nil nil))))) (node [682237] nil nil))) (node [8191,144383] nil (node [8191,243871] (node [262111] (node [524287] nil nil) (node [487741] nil nil)) nil))) (node [8191,15241] (node [16381] (node [131071] (node [524287,770047] (node [1048573] nil nil) (node [524287,1048573] nil nil)) nil) nil) nil)) (node [7933] (node [8191,13183] (node [16381] (node [393143] nil (node [524287] nil nil)) (node [18047,131071] nil (node [27823,63463] nil nil))) (node [8191,14207,16381,131071,524287] (node [682237] nil (node [770047] nil nil)) (node [8191,16381] (node [18047] nil nil) nil))) nil))))))))
set_option maxHeartbeats 0 in
theorem c296 : Closed s296 := forest296.certify _

def forest271 := (node [43,47] (node [103,2063,8191] nil (node [103,2293] (node [8191] (node [13183,131071] (node [524287] nil nil) (node [13183,262111] nil (node [13757] nil (node [16381] nil nil)))) nil) (node [103,3181] (node [3967,25447] nil (node [4943] nil (node [6143] (node [6361] nil (node [8191,25447] nil nil)) (node [6361,8191] nil (node [6361,12721] nil (node [8191] (node [9887] nil (node [13183] (node [16381,25447] (node [50893,131071] (node [524287,1048573] nil nil) nil) (node [18047] nil nil)) nil)) nil)))))) (graft c296 (node [103,5503] (node [5827,6143] nil (node [6143] (node [7621] nil nil) (node [7103] nil nil))) (node [103,5827] (node [6143,7621,8191,24571,131071] nil nil) (node [103,6143] nil (graft c384 nil)))))))) (graft c1089 (node [43,71,73,283,8191] (node [9343] (node [131071] (node [524287,1048447] (node [4194271] nil nil) (node [524287,1048573] nil (node [579583] nil nil))) (node [253951] nil nil)) (node [10663,85303] nil (node [16381] nil nil))) (graft c1826 (graft c3522 (graft c4198 nil))))))
set_option maxHeartbeats 0 in
theorem c271 : Closed s271 := forest271.certify _

def forest270 := (graft c271 (node [43,47] (node [61,103,113] (node [487,8191] (node [15583,524287] nil (node [28927] nil nil)) (node [751] (node [1951,5503,8191] nil (node [1951,6007] (node [8191,15607] (node [28927,131071] (node [524287] nil nil) nil) (node [8191,16381,28927,131071,249727] nil nil)) nil)) nil)) (graft c4461 (graft c5300 (node [61,103,191,607,751,823,1213,1951,6007,8191,131071] (node [262111] (node [524287,16777183] nil nil) nil) (node [61,103,383] nil (node [61,113] (node [127,487,751,1663,15583,131071,524287,699007] nil (node [127,487,751,3301] (node [6007] nil nil) nil)) (graft c5460 nil))))))) (node [43,61,71,103,127,151,283] (node [8191] (node [71881,131071] (node [524287] nil nil) (node [131071] (node [210943,262111,294751] nil nil) nil)) nil) (node [43,61,71,103,127,151,487,823,4831] (node [8191,15583] (node [131071] (node [154591] nil (node [262111] (node [524287] nil nil) nil)) (node [154591,262111] (node [524221] nil nil) nil)) (node [8191,16381,131071,154591,524287] nil nil)) nil))))
set_option maxHeartbeats 0 in
theorem c270 : Closed s270 := forest270.certify _

def forest195 := (node [541] (node [5503] nil (node [6793] (node [8191,131071] (node [210943] nil nil) nil) (node [8191] (node [10111] (node [16381] nil (node [26161] (node [52321] (node [131071] nil nil) (node [69247,131071,262111] nil nil)) (node [31231] nil nil))) (node [13183,15493,69247] (node [131071,524287,1294177] nil nil) (node [13183,16381] nil (node [16273] nil (node [16381] nil nil))))) nil))) (node [631,1951,34687,131071] (node [524287,4194271] nil nil) (node [823] (node [1951,5503,8191,10111] nil (node [1951,5503,8191,15607] (node [34687,131071,499423] nil (node [34687,131071,524287] (node [1397761] nil nil) nil)) (node [1951,5503,8191,16381,34687,131071,249727,524287,2588671] nil nil))) nil)))
set_option maxHeartbeats 0 in
theorem c195 : Closed s195 := forest195.certify _

def forest141 := (node [127,487,823] (node [5503] (node [8191] (node [110281] nil (node [131071] (node [262111] nil (node [441127] nil (node [524287] (node [1048447] (node [1048573] (node [1685503] nil (node [2096893] (node [4194271,532610821] nil nil) nil)) (node [1310719,2096893,4194271,10485751,16777183] nil (node [1397761] (node [1685503] nil nil) nil))) (node [1048573,1397761] nil nil)) nil))) (node [261031,262111] nil (node [262111] nil nil)))) nil) (node [8191,9739] (node [19477,34303] (node [131071] nil nil) (node [19477,38953,131071] nil nil)) (node [8191,15583,16381] nil nil))) (node [127,487,859,6871] (node [8191,13183] nil (node [8191,15583] (node [68071] nil nil) (node [8191,26161] nil nil))) (node [127,487,859,8191,13183,15583,16381] (node [34303,131071,274423,524287,1759231] nil nil) (node [127,487,1279] (node [2143,8191,15583] nil (node [2557] (node [5113,8191] (node [34303] (node [131071,524287] (node [1048447] nil (node [1048573,4194271] nil nil)) (node [262111] nil (node [274423] nil nil))) (node [40903,131071] (node [210943] nil (node [261031] nil (node [262111] (node [524221] (node [524287,4194271] (node [10389361] nil nil) nil) (node [524287,1048573] nil nil)) nil))) (node [65257] nil nil))) (node [5503] (node [8191,34303] nil nil) nil)) nil)) (node [127,823] nil nil)))))
set_option maxHeartbeats 0 in
theorem c141 : Closed s141 := forest141.certify _

def forest111 := (node [79,127,1663,20983] nil (node [79,127,1951] (node [8191] (node [68071] (node [131071,249727,524287] (node [1048447,2096893] nil (node [1294177] nil nil)) (node [131071,262111,524221] nil nil)) (node [71551] (node [131071,249727] nil nil) (node [80263] (node [131071,249727] nil nil) (node [88321] nil nil)))) nil) (node [79,127,2053] (node [8191,34303] nil nil) (node [79,127,2143] (node [8191] (node [15493] (node [131071,524287,1048447] nil (node [131071,524287,1048573] nil nil)) (node [16381] nil nil)) nil) (node [79,127,3301] (node [5503,8191] nil (node [8191] (node [10111,16381,26407,31231] nil nil) nil)) (node [79,127,5503] (node [6343] nil nil) (node [79,157] (node [487] nil nil) (graft c141 nil))))))))
set_option maxHeartbeats 0 in
theorem c111 : Closed s111 := forest111.certify _

def forest110 := (graft c111 (graft c195 (node [43,61,79,103,157,271,313] nil (node [43,61,79,103,157,271,487] nil (node [43,61,79,103,157,271,541,823,4327] (node [5023,8191,131071,262111] (node [524287] nil nil) (node [5023,8191,131071,283111] nil nil)) (node [43,61,79,127] (node [157,271,313,487] (node [8191,15583] (node [131071] (node [262111,318007] nil nil) nil) (node [8191,34687] nil nil)) (node [157,271,313,541,2503,131071] (node [524287] (node [699007] (node [4194271] nil (node [4431871,16777183] nil nil)) (node [1048573] (node [1786381] nil nil) nil)) nil) (node [157,271,313,541,3301] nil (node [157,271,313,541,4327] (node [8191,20983] nil (node [8191,31231,112501] nil nil)) (node [157,271,313,541,5503] (node [8191,15493,40063] nil (node [8191,16381,31231] nil (node [8191,16381,40063,56263] nil (node [8191,16381,40063,101503] nil nil)))) nil))))) (node [43,67] (node [79,103,127,157,2143] (node [3967,5503] (node [131071,517471] nil nil) (node [3967,8191] (node [16381] (node [126943,524287] nil (node [131071,524287] (node [638047] nil (node [672901] nil nil)) nil)) (node [26161,52321,131071] nil nil)) (node [5023] nil (node [5503] (node [7873] nil (node [8191,13183] nil nil)) nil)))) (node [79,103,127,157,3967,5023,5503,7933] (node [8191,34303,524287,1015423] nil (node [8191,63463] nil nil)) nil)) (node [61,67,79,103,127,157,313,487] nil nil))))))))
set_option maxHeartbeats 0 in
theorem c110 : Closed s110 := forest110.certify _

def forest71 := (node [271,541] (node [3343,3967] (node [7933,8191,69247] nil nil) (node [3967,4327,7933,8191,13183,131071] (node [190387,524287] nil (node [262111] (node [349051] nil (node [524221] (node [524287] (node [1048573] (node [23065723] nil nil) nil) nil) (node [524287,657703] nil nil))) nil)) (node [3967,4327,7933,8191,16381,63463] (node [131071,210943,524287,1048573] nil nil) (node [3967,4327,7933,8191,26161] nil nil)))) (node [271,607] (node [1213] (node [8191,13183,524287] nil (node [8191,16381,131071] (node [190783] nil (node [210943] nil (node [253951] (node [308101,524287] (node [8126431,67108351] nil nil) nil) nil))) (node [8191,18127] nil (node [8191,26161] (node [34687,131071,524287] (node [1048447] nil nil) (node [52321] (node [131071,190783,253951] nil (node [131071,253951] (node [262111,524221,524287,1048573,4194271] nil nil) nil)) nil)) nil)))) nil) nil))
set_option maxHeartbeats 0 in
theorem c71 : Closed s71 := forest71.certify _

def forest29 := (node [127,991,8191] (node [16381] (node [131071] (node [1649023] nil (node [2029567,4194271] (node [13697023] nil nil) nil)) nil) (node [34303,37657] nil nil)) (node [127,1663] (node [2143,8191] (node [131071] (node [524287] (node [1170751] nil (node [1508671] (node [12069367] nil nil) (node [1689607] (node [4194271] nil nil) (node [2923051] nil (node [3405823] nil nil))))) nil) (node [253951,262111] (node [524287] (node [1689607] nil nil) nil) nil)) (node [3967] (node [7933,8191,16381,34303] (node [131071] (node [1015423] (node [33548287] nil (node [34851847] nil nil)) nil) (node [274423,524287,622477] nil nil)) nil) nil)) (node [127,2143,3301] (node [3967,8191,26407,126943] (node [131071,524287,1048447] (node [4194271,13520383,16777183] nil nil) (node [131071,524287,1048573] nil nil)) nil) (node [127,3301] nil (node [151] (node [571,3967] (node [4831,8191,16381] nil nil) (node [571,4567] (node [4831,8191,9133] (node [63487] nil (node [73063,131071,154591] nil nil)) nil) nil)) nil)))))
set_option maxHeartbeats 0 in
theorem c29 : Closed s29 := forest29.certify _

def forest0 := (node [5,7,11,13,17,19,31] (node [43] (node [1663] nil nil) (node [61] (node [151] (node [1951] (node [4831,8191,14143] (node [15607,113143] nil nil) nil) nil) (node [271,487] (node [607,8191] (node [15583] nil (node [19423] (node [34687] (node [131071] (node [262111] nil nil) nil) nil) nil)) nil) (node [271,541,607,4327] (node [8191,16381,131071] (node [31981567] nil (node [33548287] nil nil)) (node [8191,19423,131071] (node [155383] (node [524287,1048447] (node [4194271] nil nil) (node [524287,1048573] (node [4194271] nil nil) nil)) nil) nil)) (node [271,541,607,8191] nil (node [271,571] (node [607,4567,8191,9133,19423,131071] nil nil) nil))))) (graft c29 (graft c71 (node [103,151,271,541,823,3967,4831] nil nil))))) (node [5,7,11,13,17,19,37] (node [73] (node [103,271] (node [541,8191,131071,210943] nil nil) nil) nil) (node [5,7,11,13,17,19,43,67,103,127] nil (graft c110 (graft c270 (node [5,7,11,17] (node [19,31,37,43,61,67] nil (node [19,31,37,43,61,73,127,223,271,487,5503] (node [8191,15583] (node [74167,131071] nil (node [131071] nil nil)) nil) (node [19,31,37,43,61,73,127,223,271,541] (node [1783] (node [69247] (node [100447] nil (node [131071] (node [149503] nil nil) nil)) nil) (node [1951] (node [15607,131071] nil (node [18541] nil nil)) (node [4327,5503,8191] (node [18541,262111] nil nil) (node [4327,6277] nil nil)))) (node [19,31,37,43,61,73,127,271] nil nil)))) (node [5,7,13,17,19,31,37,47,61,67,73,103,127,1951] nil nil)))))))
set_option maxHeartbeats 0 in
theorem c0 : Closed s0 := forest0.certify _

end FeFull

namespace SevenFullBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

theorem pure_bound (hc : FeCert.Refuted (FeCert.oddCfg 7 5 75) FeCheck.rootState) : SevenPureReduction.H2 := by
  refine ⟨72, ?_⟩
  intro t Q ht0 qp h23 h137 h547 E
  by_contra above
  have ht : 2 ≤ t := by omega
  let F := 2^(2^t)+1
  have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have f3 : F%3=2 := by
    obtain ⟨k,hk⟩:=ev
    dsimp [F]
    rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  have fodd : ¬2∣F := by
    have two : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F]; omega
  have info (r : ℕ) (rp : r.Prime) (div : r∣F) : 3<r := by
    have := rp.two_le
    by_contra! low
    rcases (show r=2 ∨ r=3 by omega) with rfl|rfl
    · exact fodd div
    · omega
  obtain ⟨_,seed,_,_,simple,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have mem (r : ℕ) (rp : r.Prime) (div : r∣F) : r∈Q := by
    have l:=info r rp div
    exact seed r rp (by omega) (by simp; omega) div
  have prog (r : ℕ) (rp : r.Prime) (div : r∣F) : 2^(t+2)∣r-1 := by
    obtain ⟨k,hk⟩:=Nat.fermat_primeFactors_one_lt t r (by omega) rp div
    exact ⟨k,by rw [hk,Nat.add_sub_cancel,Nat.mul_comm]⟩
  obtain ⟨r,rp,rd,res⟩:=exists_prime_mod3 _ f3
  have hrQ := mem r rp rd
  have hrpow := prog r rp rd
  have hP : ∀ p ∈ Q, p.Prime ∧ 3 < p := fun p hp => by
    obtain ⟨pr, h2, h3⟩ := qp p hp
    have := pr.two_le
    exact ⟨pr, by omega⟩
  have hr := (hP r hrQ).1
  have hl := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hrpow
  have hb : 2^75 < r := by
    have hpow : 2^75 ≤ 2^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcap : 152 ≤ 2^t := le_trans (by decide : 152 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
  have ha : 2^75 * (2^75+2) < 2^(2^t) :=
    lt_of_lt_of_le (by decide : 2^75 * (2^75+2) < 2^152) (Nat.pow_le_pow_right (by decide) hcap)
  have e' : (2^(2^t)+1) * 2^(7+1) * ∏ q ∈ Q, (q+1) = 2^(2^t+1) * 3^5 * ∏ q ∈ Q, q := by
    simpa only [show (2:ℕ)^(7+1) = 256 by decide, show (3:ℕ)^5 = 243 by decide] using E
  have core := FermatErase.erase_core hP e' (by positivity) hr rd res hb ha
  have data := FeCert.Data.of_core core fun p hp => ⟨fun eq => h23 (eq ▸ Finset.mem_of_mem_erase hp),
    fun eq => h137 (eq ▸ Finset.mem_of_mem_erase hp), fun eq => h547 (eq ▸ Finset.mem_of_mem_erase hp)⟩
  exact FeCert.false_of_odd (by decide) hc data
end SevenFullBound


theorem SevenFullBound.certified : FeCert.Refuted (FeCert.oddCfg 7 5 75) FeCheck.rootState := by
  unfold FeCert.oddCfg
  rw [FeTab.tab_7_5_75_ok]
  exact FeFull.c0

theorem SevenFullBound.pureLevels : SevenPureReduction.H2 := SevenFullBound.pure_bound SevenFullBound.certified

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 :=
  SevenPureReduction.main SevenOddCofactorBound_from_53959 SevenFullBound.pureLevels

