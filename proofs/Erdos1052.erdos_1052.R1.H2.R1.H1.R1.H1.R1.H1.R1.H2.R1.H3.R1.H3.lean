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

namespace FeCheck

open TernaryCheck (Cand fermat jump)
open SharpCheck (Cfg)
def excl : List Nat := [23, 137, 547]

def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 547 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r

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
  unfold keep
  rw [blt_iff.mpr h3, hex, fermat_ok Nat.prime_two hr, fermat_ok Nat.prime_three hr,
    fermat_ok Nat.prime_five hr, fermat_ok (by norm_num : Nat.Prime 7) hr]
  rfl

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
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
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
  cases Nat.blt 3 r <;> cases Nat.blt 547 r <;> cases FeCheck.excl.contains r <;>
    cases TernaryCheck.fermat 2 r <;> cases TernaryCheck.fermat 3 r <;>
    cases TernaryCheck.fermat 5 r <;> cases TernaryCheck.fermat 7 r <;> rfl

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

def state0 : FeFast.State := (1, 1, [], 4, 0)

def state1 := follow state0 [5, 7, 11, 13, 17, 19, 31, 61, 271]
def state2 := follow state1 [541]
def state3 := follow state0 [5, 7, 11, 13, 17, 19, 31, 67]
def state4 := follow state3 [127, 1663]
def state5 := follow state4 [2143, 8191, 262111]
def state6 := follow state4 [3343]
def state7 := follow state4 [3967]
def state8 := follow state3 [127, 2143]
def state9 := follow state3 [151]
def state10 := follow state0 [5, 7, 11, 13, 17, 19, 31, 103]
def state11 := follow state10 [127, 271, 541, 3967, 4327]
def state12 := follow state11 [7933, 8191, 16381]
def state13 := follow state10 [127, 271, 607, 1213]
def state14 := follow state13 [8191, 26161]
def state15 := follow state0 [5, 7, 11, 13, 17, 19, 37]
def state16 := follow state0 [5, 7, 11, 13, 17, 31]
def state17 := follow state16 [43, 61, 67, 79, 127, 1951, 8191]
def state18 := follow state16 [43, 61, 67, 79, 127, 3301]
def state19 := follow state16 [43, 61, 67, 79, 127, 5503]
def state20 := follow state16 [43, 61, 67, 79, 157]
def state21 := follow state16 [43, 61, 67, 103]
def state22 := follow state21 [127, 487, 823, 5503, 8191, 131071, 524287]
def state23 := follow state21 [127, 487, 823, 8191]
def state24 := follow state21 [127, 487, 859]
def state25 := follow state21 [127, 487, 1279, 2557]
def state26 := follow state25 [5113, 8191, 40903]
def state27 := follow state25 [8191]
def state28 := follow state21 [127, 823]
def state29 := follow state16 [43, 61, 79]
def state30 := follow state29 [103, 127, 271, 541, 8191]
def state31 := follow state30 [13183]
def state32 := follow state29 [103, 127, 271, 823]
def state33 := follow state29 [103, 157]
def state34 := follow state29 [127]
def state35 := follow state34 [157, 271, 313, 541]
def state36 := follow state35 [4327]
def state37 := follow state35 [5503]
def state38 := follow state16 [43, 67, 79, 103]
def state39 := follow state38 [127, 157, 2143, 5503]
def state40 := follow state38 [127, 157, 3967]
def state41 := follow state16 [61]
def state42 := follow state0 [5, 7, 11, 13, 19]
def state43 := follow state42 [31, 37, 43, 47, 103, 3181]
def state44 := follow state43 [8191]
def state45 := follow state42 [31, 37, 43, 47, 103, 3967]
def state46 := follow state45 [5503, 8191]
def state47 := follow state46 [13183, 131071, 524287]
def state48 := follow state47 [1048573]
def state49 := follow state46 [14207]
def state50 := follow state46 [16381]
def state51 := follow state45 [6143]
def state52 := follow state45 [7621]
def state53 := follow state52 [7933, 8191, 196583]
def state54 := follow state52 [7933, 8191, 243871]
def state55 := follow state52 [7933, 8191, 262111]
def state56 := follow state52 [8191]
def state57 := follow state45 [7933, 8191]
def state58 := follow state45 [8191]
def state59 := follow state42 [31, 37, 43, 47, 103, 5503]
def state60 := follow state42 [31, 37, 43, 47, 103, 5827]
def state61 := follow state42 [31, 37, 43, 47, 127]
def state62 := follow state61 [443, 8191]
def state63 := follow state61 [563]
def state64 := follow state63 [2251, 8191]
def state65 := follow state64 [15391]
def state66 := follow state63 [3181]
def state67 := follow state63 [3967]
def state68 := follow state67 [5503, 8191]
def state69 := follow state68 [9007, 126943]
def state70 := follow state67 [7933]
def state71 := follow state70 [8191, 9007, 18013]
def state72 := follow state67 [8191]
def state73 := follow state61 [743]
def state74 := follow state73 [1663]
def state75 := follow state74 [2971, 8191, 37591]
def state76 := follow state74 [5503]
def state77 := follow state61 [751]
def state78 := follow state77 [991]
def state79 := follow state78 [9397]
def state80 := follow state78 [15391]
def state81 := follow state77 [1031]
def state82 := follow state77 [1117]
def state83 := follow state82 [8191, 16381]
def state84 := follow state83 [37591, 75181, 131071, 253951]
def state85 := follow state84 [571903]
def state86 := follow state77 [1523]
def state87 := follow state86 [5503, 6091]
def state88 := follow state86 [6007]
def state89 := follow state88 [6091, 8191, 131071, 194911, 253951]
def state90 := follow state89 [262111, 524287]
def state91 := follow state88 [6091, 8191, 194911]
def state92 := follow state88 [6091, 15391]
def state93 := follow state88 [8191]
def state94 := follow state77 [1663]
def state95 := follow state94 [3181]
def state96 := follow state95 [6143]
def state97 := follow state95 [8191, 25447]
def state98 := follow state94 [3967]
def state99 := follow state98 [7103, 8191, 131071]
def state100 := follow state98 [7933]
def state101 := follow state100 [8191, 63463]
def state102 := follow state101 [131071, 262111]
def state103 := follow state102 [524287, 1048573]
def state104 := follow state103 [4194271]
def state105 := follow state104 [6152191]
def state106 := follow state105 [33554167]
def state107 := follow state103 [4696261]
def state108 := follow state101 [131071, 262127]
def state109 := follow state101 [131071, 288383]
def state110 := follow state101 [131071, 380777]
def state111 := follow state101 [131071, 524287]
def state112 := follow state101 [190753]
def state113 := follow state101 [262111]
def state114 := follow state101 [262127]
def state115 := follow state101 [288383]
def state116 := follow state101 [305471]
def state117 := follow state101 [380777]
def state118 := follow state100 [8191, 79823]
def state119 := follow state100 [8191, 131071]
def state120 := follow state100 [9011]
def state121 := follow state100 [9397]
def state122 := follow state98 [8191]
def state123 := follow state94 [5503]
def state124 := follow state123 [6007, 8191, 37591, 75181]
def state125 := follow state124 [131071, 253951]
def state126 := follow state125 [262111, 524221]
def state127 := follow state126 [524287, 2405791]
def state128 := follow state123 [6143]
def state129 := follow state128 [8191, 24571]
def state130 := follow state123 [7103]
def state131 := follow state123 [8191]
def state132 := follow state94 [6007]
def state133 := follow state132 [6143, 8191, 24571]
def state134 := follow state132 [8191]
def state135 := follow state134 [9397, 16381, 18793, 131071, 150343]
def state136 := follow state135 [253951, 524287, 1048573]
def state137 := follow state135 [253951, 524287, 1202743, 4194271]
def state138 := follow state137 [9621943]
def state139 := follow state135 [253951, 528383]
def state140 := follow state135 [253951, 576671]
def state141 := follow state135 [393143]
def state142 := follow state77 [2063]
def state143 := follow state142 [3967]
def state144 := follow state77 [3181]
def state145 := follow state144 [3301, 3967, 8191]
def state146 := follow state144 [3301, 6007]
def state147 := follow state146 [8191]
def state148 := follow state144 [3301, 6143]
def state149 := follow state144 [3967]
def state150 := follow state149 [6007, 6361]
def state151 := follow state149 [6007, 7933]
def state152 := follow state149 [6143]
def state153 := follow state149 [6361]
def state154 := follow state77 [3301]
def state155 := follow state154 [3967, 5503, 6143]
def state156 := follow state154 [3967, 6007]
def state157 := follow state154 [3967, 6143]
def state158 := follow state77 [3847]
def state159 := follow state77 [3967]
def state160 := follow state159 [5503, 6007, 6143, 7933, 8191, 15391]
def state161 := follow state159 [5503, 6007, 6143, 7933, 8191, 16381]
def state162 := follow state159 [5503, 6007, 6143, 8191]
def state163 := follow state61 [761, 991, 8191]
def state164 := follow state61 [887]
def state165 := follow state164 [1663]
def state166 := follow state61 [991]
def state167 := follow state166 [1523]
def state168 := follow state61 [1523]
def state169 := follow state42 [31, 37, 43, 61]
def state170 := follow state169 [73]
def state171 := follow state170 [1151]
def state172 := follow state170 [1663]
def state173 := follow state172 [1951, 4127, 8191, 242797]
def state174 := follow state172 [1951, 4127, 9343]
def state175 := follow state172 [1951, 5503]
def state176 := follow state175 [8191, 15607, 131071, 524287]
def state177 := follow state175 [8191, 16381]
def state178 := follow state177 [131071, 249727]
def state179 := follow state172 [1951, 6143]
def state180 := follow state179 [8191, 24571]
def state181 := follow state172 [1951, 6277]
def state182 := follow state172 [1951, 8191]
def state183 := follow state172 [2063]
def state184 := follow state172 [2927]
def state185 := follow state170 [1951]
def state186 := follow state169 [103]
def state187 := follow state186 [191, 8191]
def state188 := follow state187 [13183, 131071, 262111]
def state189 := follow state188 [524221]
def state190 := follow state187 [16381]
def state191 := follow state186 [257]
def state192 := follow state191 [823, 6143]
def state193 := follow state186 [383]
def state194 := follow state193 [487, 3181]
def state195 := follow state194 [6361]
def state196 := follow state193 [617]
def state197 := follow state196 [2467]
def state198 := follow state193 [823]
def state199 := follow state198 [1531]
def state200 := follow state199 [1951, 3181]
def state201 := follow state200 [25447]
def state202 := follow state199 [1951, 5503]
def state203 := follow state199 [3061]
def state204 := follow state203 [3181, 6361]
def state205 := follow state203 [4127]
def state206 := follow state203 [4513]
def state207 := follow state203 [4937]
def state208 := follow state203 [5503]
def state209 := follow state208 [6121, 7103]
def state210 := follow state208 [6121, 8191]
def state211 := follow state210 [12241, 16381]
def state212 := follow state210 [12241, 24481]
def state213 := follow state212 [31231, 132071]
def state214 := follow state212 [31231, 262111]
def state215 := follow state212 [39503]
def state216 := follow state203 [6121]
def state217 := follow state216 [6143, 8191, 12241, 20983]
def state218 := follow state216 [7103]
def state219 := follow state193 [887]
def state220 := follow state193 [1031]
def state221 := follow state169 [127]
def state222 := follow state221 [191, 887]
def state223 := follow state222 [1951]
def state224 := follow state223 [5503, 8191, 16381]
def state225 := follow state221 [191, 1031]
def state226 := follow state221 [191, 1523]
def state227 := follow state221 [191, 1663]
def state228 := follow state221 [233]
def state229 := follow state221 [257]
def state230 := follow state229 [383]
def state231 := follow state230 [1663]
def state232 := follow state231 [8191, 37591, 131071]
def state233 := follow state232 [499711]
def state234 := follow state230 [1951]
def state235 := follow state234 [8191, 15607]
def state236 := follow state234 [8191, 16381]
def state237 := follow state234 [8191, 16447]
def state238 := follow state234 [9397]
def state239 := follow state234 [15391]
def state240 := follow state230 [3847]
def state241 := follow state230 [4111]
def state242 := follow state229 [487]
def state243 := follow state242 [1523]
def state244 := follow state243 [4111, 8191]
def state245 := follow state242 [1663]
def state246 := follow state245 [4111, 6143]
def state247 := follow state245 [4111, 8191]
def state248 := follow state221 [311]
def state249 := follow state248 [383, 1531, 3061, 6121, 8191, 12241]
def state250 := follow state249 [31231]
def state251 := follow state221 [383]
def state252 := follow state251 [443, 1531]
def state253 := follow state252 [1663, 1951, 3061, 6121, 8191, 131071, 453631]
def state254 := follow state252 [1951]
def state255 := follow state254 [3061, 3301, 6121]
def state256 := follow state251 [487]
def state257 := follow state256 [761, 1663]
def state258 := follow state256 [887]
def state259 := follow state258 [1531, 1663, 8191, 15583, 56767]
def state260 := follow state259 [131071, 699007]
def state261 := follow state259 [195967]
def state262 := follow state258 [1531, 3061]
def state263 := follow state262 [6121]
def state264 := follow state258 [1531, 3301]
def state265 := follow state256 [1031]
def state266 := follow state265 [1531, 3061]
def state267 := follow state256 [1117]
def state268 := follow state267 [1531, 3061, 6121]
def state269 := follow state268 [7103]
def state270 := follow state256 [1523]
def state271 := follow state270 [1531, 3061]
def state272 := follow state271 [3181, 6091, 6121, 8191]
def state273 := follow state272 [12241, 16381]
def state274 := follow state272 [12241, 24481]
def state275 := follow state272 [15583]
def state276 := follow state256 [1531]
def state277 := follow state276 [1663, 3061]
def state278 := follow state277 [3181, 6121]
def state279 := follow state278 [6143, 8191]
def state280 := follow state279 [12241, 16381]
def state281 := follow state278 [6361]
def state282 := follow state281 [8191, 12241, 15583]
def state283 := follow state221 [443]
def state284 := follow state221 [487]
def state285 := follow state221 [761]
def state286 := follow state42 [31, 37, 43, 71]
def state287 := follow state42 [31, 37, 43, 73]
def state288 := follow state287 [103, 127]
def state289 := follow state288 [5503]
def state290 := follow state289 [26161]
def state291 := follow state289 [28031]
def state292 := follow state289 [39551]
def state293 := follow state289 [48767]
def state294 := follow state289 [74167]
def state295 := follow state289 [90227]
def state296 := follow state288 [6143]
def state297 := follow state296 [13183, 131071, 524287]
def state298 := follow state297 [13393927]
def state299 := follow state297 [16777183]
def state300 := follow state297 [27209711]
def state301 := follow state297 [27807743]
def state302 := follow state297 [30795487]
def state303 := follow state296 [18541]
def state304 := follow state296 [24571]
def state305 := follow state304 [53147]
def state306 := follow state304 [63487]
def state307 := follow state304 [100447]
def state308 := follow state304 [131063]
def state309 := follow state304 [131071]
def state310 := follow state296 [25111]
def state311 := follow state296 [26161]
def state312 := follow state296 [39551]
def state313 := follow state296 [48767]
def state314 := follow state296 [53147]
def state315 := follow state296 [54311]
def state316 := follow state296 [63487]
def state317 := follow state296 [66047]
def state318 := follow state288 [6277]
def state319 := follow state288 [7873]
def state320 := follow state288 [8191]
def state321 := follow state320 [9343, 63487, 896927]
def state322 := follow state320 [9343, 66047]
def state323 := follow state320 [9343, 73727]
def state324 := follow state320 [9343, 76631]
def state325 := follow state320 [9343, 79103]
def state326 := follow state320 [9343, 95231]
def state327 := follow state320 [9343, 98297]
def state328 := follow state320 [9343, 131063]
def state329 := follow state320 [9343, 131071]
def state330 := follow state329 [195071]
def state331 := follow state330 [253951]
def state332 := follow state331 [786431]
def state333 := follow state331 [803497]
def state334 := follow state331 [896927]
def state335 := follow state329 [196583]
def state336 := follow state335 [253951, 524287]
def state337 := follow state336 [3145327, 4194271, 8126431]
def state338 := follow state337 [33554167, 306151423]
def state339 := follow state337 [46191791]
def state340 := follow state337 [49938431]
def state341 := follow state337 [54001663]
def state342 := follow state336 [3145721]
def state343 := follow state336 [4194271]
def state344 := follow state329 [210943]
def state345 := follow state344 [253951, 524287]
def state346 := follow state345 [1048447]
def state347 := follow state346 [18874367]
def state348 := follow state346 [19283951]
def state349 := follow state346 [25362431]
def state350 := follow state346 [30375791]
def state351 := follow state346 [32505727]
def state352 := follow state346 [33292033]
def state353 := follow state345 [1048573, 24966167]
def state354 := follow state345 [1265657]
def state355 := follow state345 [2097023]
def state356 := follow state345 [3047411]
def state357 := follow state345 [3145721]
def state358 := follow state345 [3587711]
def state359 := follow state345 [4194271]
def state360 := follow state344 [253951, 786431]
def state361 := follow state344 [253951, 896927]
def state362 := follow state344 [262111]
def state363 := follow state362 [524287]
def state364 := follow state344 [338581]
def state365 := follow state344 [524287]
def state366 := follow state344 [528383]
def state367 := follow state344 [699007]
def state368 := follow state344 [755903]
def state369 := follow state344 [780287]
def state370 := follow state344 [786431]
def state371 := follow state329 [253951]
def state372 := follow state371 [262111, 507901]
def state373 := follow state372 [524287]
def state374 := follow state373 [54001663]
def state375 := follow state374 [1560271871]
def state376 := follow state374 [1622991311]
def state377 := follow state374 [2147483647]
def state378 := follow state374 [2733836543]
def state379 := follow state374 [3196035263]
def state380 := follow state374 [3221219327]
def state381 := follow state374 [4261412863]
def state382 := follow state374 [4644143017]
def state383 := follow state373 [67108351]
def state384 := follow state383 [972028097]
def state385 := follow state383 [1073676287]
def state386 := follow state383 [1082128367]
def state387 := follow state383 [1108603007]
def state388 := follow state383 [1198371491]
def state389 := follow state383 [1295876783]
def state390 := follow state383 [1306165247]
def state391 := follow state383 [1324164703]
def state392 := follow state383 [1560271871]
def state393 := follow state372 [528383]
def state394 := follow state372 [699007]
def state395 := follow state372 [786431]
def state396 := follow state372 [896927]
def state397 := follow state371 [262111, 524221]
def state398 := follow state397 [524287, 16777183]
def state399 := follow state397 [786431]
def state400 := follow state397 [896927]
def state401 := follow state397 [2097023]
def state402 := follow state397 [2551103]
def state403 := follow state397 [2690783]
def state404 := follow state397 [3047411]
def state405 := follow state371 [262111, 524287]
def state406 := follow state405 [699007]
def state407 := follow state405 [786431]
def state408 := follow state405 [803497]
def state409 := follow state405 [896927]
def state410 := follow state405 [1048573]
def state411 := follow state405 [3047411]
def state412 := follow state405 [3145721]
def state413 := follow state371 [294911]
def state414 := follow state371 [507901]
def state415 := follow state414 [524287, 566911]
def state416 := follow state414 [524287, 699007]
def state417 := follow state414 [524287, 786431]
def state418 := follow state414 [524287, 803497]
def state419 := follow state414 [524287, 896927]
def state420 := follow state414 [524287, 1048447]
def state421 := follow state414 [528383]
def state422 := follow state414 [566911]
def state423 := follow state414 [699007]
def state424 := follow state414 [780287]
def state425 := follow state414 [786431]
def state426 := follow state371 [524287]
def state427 := follow state426 [786431]
def state428 := follow state329 [262111]
def state429 := follow state428 [408703]
def state430 := follow state428 [524221]
def state431 := follow state320 [9343, 141731]
def state432 := follow state320 [9343, 156971]
def state433 := follow state320 [9343, 195071]
def state434 := follow state320 [9343, 196583]
def state435 := follow state320 [9343, 210943]
def state436 := follow state320 [9343, 253951]
def state437 := follow state320 [9343, 262111]
def state438 := follow state320 [9887]
def state439 := follow state438 [74167]
def state440 := follow state439 [253951]
def state441 := follow state438 [100447]
def state442 := follow state438 [131071]
def state443 := follow state442 [149503, 262111]
def state444 := follow state442 [237287]
def state445 := follow state442 [253951]
def state446 := follow state320 [10663]
def state447 := follow state446 [63977]
def state448 := follow state447 [195071]
def state449 := follow state447 [210943]
def state450 := follow state447 [240607]
def state451 := follow state447 [255907]
def state452 := follow state446 [74167]
def state453 := follow state446 [85303]
def state454 := follow state453 [131071]
def state455 := follow state454 [196583]
def state456 := follow state454 [210943]
def state457 := follow state454 [240607]
def state458 := follow state320 [11903]
def state459 := follow state320 [13183]
def state460 := follow state459 [25111]
def state461 := follow state460 [131071, 786431]
def state462 := follow state460 [196583]
def state463 := follow state460 [253951]
def state464 := follow state460 [262111]
def state465 := follow state460 [301331]
def state466 := follow state459 [28031, 131071]
def state467 := follow state466 [253951, 524287]
def state468 := follow state467 [1048447, 4821331]
def state469 := follow state467 [1048447, 8126431]
def state470 := follow state467 [1048573]
def state471 := follow state470 [6802427]
def state472 := follow state470 [7231997]
def state473 := follow state470 [8126431]
def state474 := follow state470 [8454143]
def state475 := follow state470 [10763903]
def state476 := follow state470 [11184127]
def state477 := follow state470 [12189647]
def state478 := follow state470 [13393927]
def state479 := follow state467 [1793983]
def state480 := follow state466 [262111]
def state481 := follow state480 [524287]
def state482 := follow state466 [316391]
def state483 := follow state466 [338581]
def state484 := follow state466 [524287]
def state485 := follow state459 [33023]
def state486 := follow state485 [131071]
def state487 := follow state486 [195071]
def state488 := follow state486 [253951]
def state489 := follow state488 [262111, 524221, 524287, 2113471, 4194271]
def state490 := follow state488 [262111, 524287]
def state491 := follow state486 [262111]
def state492 := follow state459 [48767]
def state493 := follow state459 [63487]
def state494 := follow state459 [66047]
def state495 := follow state320 [13577]
def state496 := follow state320 [14831]
def state497 := follow state320 [16381]
def state498 := follow state497 [18541]
def state499 := follow state498 [131071, 524287, 786431]
def state500 := follow state499 [4194271]
def state501 := follow state498 [131071, 524287, 1048573]
def state502 := follow state501 [2373247]
def state503 := follow state498 [210943]
def state504 := follow state498 [253951]
def state505 := follow state497 [25111]
def state506 := follow state505 [63487]
def state507 := follow state497 [26161]
def state508 := follow state507 [52321, 253951]
def state509 := follow state508 [524287]
def state510 := follow state507 [63487]
def state511 := follow state507 [100447]
def state512 := follow state507 [131071]
def state513 := follow state497 [26573]
def state514 := follow state497 [28031]
def state515 := follow state497 [33023]
def state516 := follow state515 [74167]
def state517 := follow state515 [79103]
def state518 := follow state497 [48767]
def state519 := follow state497 [53147]
def state520 := follow state497 [63487]
def state521 := follow state497 [90227]
def state522 := follow state320 [18287]
def state523 := follow state320 [18541]
def state524 := follow state320 [19157]
def state525 := follow state320 [21023]
def state526 := follow state320 [23993]
def state527 := follow state320 [24767]
def state528 := follow state320 [25111]
def state529 := follow state528 [26161, 52321]
def state530 := follow state320 [26161]
def state531 := follow state320 [26573]
def state532 := follow state320 [28031]
def state533 := follow state320 [29663]
def state534 := follow state320 [31991]
def state535 := follow state320 [33023]
def state536 := follow state320 [39551]
def state537 := follow state320 [48767]
def state538 := follow state320 [53147]
def state539 := follow state288 [9343]
def state540 := follow state288 [13183]
def state541 := follow state288 [19157]
def state542 := follow state288 [21023]
def state543 := follow state288 [23993]
def state544 := follow state288 [24767]
def state545 := follow state288 [25111]
def state546 := follow state287 [103, 191, 383, 8191]
def state547 := follow state546 [13183]
def state548 := follow state287 [103, 191, 617]
def state549 := follow state287 [103, 191, 823]
def state550 := follow state287 [103, 257]
def state551 := follow state550 [383, 823, 3967, 8191]
def state552 := follow state551 [149503]
def state553 := follow state551 [262111]
def state554 := follow state550 [383, 991]
def state555 := follow state550 [383, 1531]
def state556 := follow state555 [3061, 3967, 6121, 8191]
def state557 := follow state555 [3061, 4111]
def state558 := follow state557 [6121, 8221]
def state559 := follow state555 [3061, 6121]
def state560 := follow state555 [3967]
def state561 := follow state287 [127]
def state562 := follow state561 [191, 257, 1663, 8191, 16381, 131071]
def state563 := follow state562 [223087]
def state564 := follow state562 [242797]
def state565 := follow state562 [253951]
def state566 := follow state561 [191, 257, 1663, 8191, 16447]
def state567 := follow state566 [131071, 253951]
def state568 := follow state567 [388111]
def state569 := follow state561 [191, 257, 3301, 4111]
def state570 := follow state561 [191, 257, 3967]
def state571 := follow state570 [4111, 8191]
def state572 := follow state571 [8221, 18541]
def state573 := follow state572 [131071, 524287, 1048447]
def state574 := follow state573 [2096893]
def state575 := follow state571 [9343]
def state576 := follow state571 [16381]
def state577 := follow state561 [191, 257, 4111]
def state578 := follow state561 [191, 383]
def state579 := follow state578 [991, 1531]
def state580 := follow state579 [5503, 8191]
def state581 := follow state580 [9343, 388111]
def state582 := follow state580 [9343, 524287]
def state583 := follow state580 [9931]
def state584 := follow state580 [16381]
def state585 := follow state580 [18541]
def state586 := follow state579 [6277]
def state587 := follow state579 [7591]
def state588 := follow state579 [7927, 8191, 9931]
def state589 := follow state588 [25111]
def state590 := follow state578 [1117, 1531, 3967]
def state591 := follow state590 [7933, 8191, 48991, 262111]
def state592 := follow state590 [7933, 8191, 63463]
def state593 := follow state590 [7933, 8191, 131071]
def state594 := follow state590 [7933, 9343]
def state595 := follow state578 [1531]
def state596 := follow state595 [1663, 3061, 3967, 8191]
def state597 := follow state596 [9343, 131071]
def state598 := follow state596 [16381]
def state599 := follow state595 [1663, 3061, 5503]
def state600 := follow state599 [6121, 8191, 63487, 131071, 262111]
def state601 := follow state599 [6121, 8191, 74167]
def state602 := follow state601 [131071, 262111]
def state603 := follow state599 [6121, 12241]
def state604 := follow state599 [7873]
def state605 := follow state599 [8191]
def state606 := follow state595 [1663, 3061, 6121]
def state607 := follow state606 [7873]
def state608 := follow state607 [8191, 16381]
def state609 := follow state606 [8191]
def state610 := follow state609 [9343, 12241]
def state611 := follow state610 [97927]
def state612 := follow state611 [131071, 253951, 524287]
def state613 := follow state612 [1048447]
def state614 := follow state611 [131071, 262111]
def state615 := follow state611 [131071, 388111]
def state616 := follow state611 [253951]
def state617 := follow state610 [131071]
def state618 := follow state617 [253951, 262111, 388111, 391711, 524287]
def state619 := follow state617 [253951, 262111, 391711]
def state620 := follow state617 [262111]
def state621 := follow state609 [10663]
def state622 := follow state609 [12241]
def state623 := follow state622 [16381, 18541, 131071]
def state624 := follow state623 [253951, 391711, 524287, 783421, 4194271]
def state625 := follow state623 [253951, 391711, 524287, 1048573]
def state626 := follow state622 [16381, 25111]
def state627 := follow state626 [50221, 253951]
def state628 := follow state626 [63487]
def state629 := follow state622 [24481]
def state630 := follow state595 [1663, 3967]
def state631 := follow state630 [5503, 7933, 8191, 16381]
def state632 := follow state630 [6277]
def state633 := follow state595 [3061]
def state634 := follow state633 [3301, 3967, 6121]
def state635 := follow state634 [7933]
def state636 := follow state635 [8191, 12241, 26407]
def state637 := follow state636 [131071, 391711]
def state638 := follow state636 [149503]
def state639 := follow state636 [262111]
def state640 := follow state634 [8191, 9343, 12241, 26407, 52813, 131071]
def state641 := follow state633 [3967]
def state642 := follow state641 [5503, 6121, 7933]
def state643 := follow state642 [8191, 9931]
def state644 := follow state643 [12241, 16381, 131071, 524287]
def state645 := follow state643 [12241, 19861]
def state646 := follow state643 [12241, 24481]
def state647 := follow state641 [5503, 6121, 8191]
def state648 := follow state641 [6121]
def state649 := follow state648 [6277, 7933, 8191, 12241]
def state650 := follow state641 [6277]
def state651 := follow state561 [257]
def state652 := follow state651 [383, 991, 1531, 1663, 3061, 4111, 6121, 8191]
def state653 := follow state42 [31, 37, 47]
def state654 := follow state653 [61, 73, 383]
def state655 := follow state654 [1531, 8191]
def state656 := follow state655 [31231]
def state657 := follow state655 [42943]
def state658 := follow state655 [48991]
def state659 := follow state654 [1663]
def state660 := follow state659 [8191, 16381]
def state661 := follow state654 [1951, 8191]
def state662 := follow state661 [9151, 18301]
def state663 := follow state661 [9343]
def state664 := follow state663 [15607, 131071]
def state665 := follow state664 [405781]
def state666 := follow state664 [499423]
def state667 := follow state661 [15607]
def state668 := follow state653 [61, 73, 487, 1033]
def state669 := follow state653 [61, 73, 563]
def state670 := follow state653 [61, 73, 571]
def state671 := follow state670 [751, 6143]
def state672 := follow state653 [61, 73, 751]
def state673 := follow state653 [61, 103]
def state674 := follow state673 [191, 751]
def state675 := follow state674 [1951, 6007, 8191, 131071]
def state676 := follow state673 [383]
def state677 := follow state676 [487, 751, 1531, 3061, 6121]
def state678 := follow state677 [12241]
def state679 := follow state676 [487, 823]
def state680 := follow state676 [751]
def state681 := follow state653 [61, 127]
def state682 := follow state681 [131, 751, 8191, 15391]
def state683 := follow state681 [191]
def state684 := follow state683 [487, 751]
def state685 := follow state683 [571]
def state686 := follow state683 [751]
def state687 := follow state681 [383]
def state688 := follow state687 [487, 571, 751, 1531, 3061, 6121, 8191, 12241]
def state689 := follow state688 [16381]
def state690 := follow state687 [487, 571, 751, 1531, 4567]
def state691 := follow state653 [73]
def state692 := follow state691 [103, 127, 563, 8191]
def state693 := follow state692 [9007, 9343, 18013]
def state694 := follow state692 [9007, 18013]
def state695 := follow state691 [103, 127, 617]
def state696 := follow state695 [3967]
def state697 := follow state696 [7933, 8191, 18541]
def state698 := follow state697 [157951]
def state699 := follow state691 [103, 127, 751]
def state700 := follow state699 [1523]
def state701 := follow state700 [8191, 16381]
def state702 := follow state701 [131071, 253951, 524287]
def state703 := follow state701 [131071, 290047]
def state704 := follow state701 [149503]
def state705 := follow state701 [210943]
def state706 := follow state701 [240607]
def state707 := follow state701 [253951]
def state708 := follow state701 [290047]
def state709 := follow state701 [349183]
def state710 := follow state699 [2111]
def state711 := follow state710 [6007]
def state712 := follow state710 [8191]
def state713 := follow state699 [3967]
def state714 := follow state713 [6007]
def state715 := follow state714 [6143, 7933, 8191, 63463, 240607]
def state716 := follow state714 [6143, 7933, 8191, 63463, 262111]
def state717 := follow state714 [6143, 7933, 8191, 74167]
def state718 := follow state714 [6143, 7933, 8191, 131071]
def state719 := follow state718 [149503, 290047]
def state720 := follow state718 [210943]
def state721 := follow state714 [6143, 8191]
def state722 := follow state721 [16381]
def state723 := follow state714 [7933]
def state724 := follow state723 [8191, 9343]
def state725 := follow state724 [13183, 524287]
def state726 := follow state725 [1396207]
def state727 := follow state725 [1644367]
def state728 := follow state724 [16381, 131071]
def state729 := follow state724 [26161]
def state730 := follow state723 [8191, 9887]
def state731 := follow state723 [8191, 13183]
def state732 := follow state723 [8447]
def state733 := follow state714 [8191]
def state734 := follow state714 [8447]
def state735 := follow state713 [6143]
def state736 := follow state735 [7933, 8191, 9343, 24571]
def state737 := follow state735 [7933, 8191, 9343, 26161]
def state738 := follow state735 [7933, 8191, 13183]
def state739 := follow state738 [16381, 24571]
def state740 := follow state739 [131071, 524287, 786271, 1015423, 1048573, 4194271]
def state741 := follow state691 [103, 127, 823]
def state742 := follow state741 [1523, 6091]
def state743 := follow state742 [8191, 120157]
def state744 := follow state742 [8191, 131071]
def state745 := follow state744 [149503]
def state746 := follow state744 [154723]
def state747 := follow state744 [194911]
def state748 := follow state742 [8191, 149503]
def state749 := follow state741 [2111]
def state750 := follow state691 [103, 127, 991]
def state751 := follow state750 [1033, 8191]
def state752 := follow state751 [16381]
def state753 := follow state751 [18541]
def state754 := follow state751 [26161]
def state755 := follow state691 [103, 127, 1033]
def state756 := follow state755 [1523, 6091]
def state757 := follow state691 [103, 131]
def state758 := follow state757 [823]
def state759 := follow state691 [127]
def state760 := follow state759 [131, 523, 751, 1663, 3967, 8191, 66943, 131071, 524287, 1048573]
def state761 := follow state759 [131, 523, 751, 1663, 3967, 8191, 74167]
def state762 := follow state759 [131, 523, 751, 1663, 3967, 8191, 126943]
def state763 := follow state759 [131, 523, 751, 1663, 6007]
def state764 := follow state759 [131, 523, 751, 3301]
def state765 := follow state42 [31, 37, 61]
def state766 := follow state765 [73]
def state767 := follow state766 [103, 127, 191, 617, 8191, 131071, 262111]
def state768 := follow state766 [103, 127, 191, 617, 8191, 131071, 388111, 524287]
def state769 := follow state768 [1048573]
def state770 := follow state766 [103, 127, 191, 617, 8191, 131071, 499711]
def state771 := follow state766 [103, 127, 191, 617, 8191, 157951]
def state772 := follow state766 [103, 127, 191, 617, 9871]
def state773 := follow state766 [103, 127, 191, 761]
def state774 := follow state766 [103, 127, 191, 823]
def state775 := follow state774 [1951, 67231]
def state776 := follow state774 [1951, 120157]
def state777 := follow state774 [1951, 131071]
def state778 := follow state774 [2111]
def state779 := follow state774 [2683]
def state780 := follow state774 [2927]
def state781 := follow state774 [4201]
def state782 := follow state781 [6143, 8191, 131071, 262111]
def state783 := follow state781 [8191]
def state784 := follow state774 [4583]
def state785 := follow state774 [4937]
def state786 := follow state774 [6143]
def state787 := follow state766 [103, 127, 191, 1523]
def state788 := follow state766 [103, 127, 197]
def state789 := follow state766 [103, 127, 263]
def state790 := follow state789 [487]
def state791 := follow state790 [1523]
def state792 := follow state789 [823]
def state793 := follow state766 [103, 127, 383]
def state794 := follow state793 [487, 823]
def state795 := follow state794 [1531, 4937]
def state796 := follow state794 [1531, 5843]
def state797 := follow state794 [1531, 6143]
def state798 := follow state797 [8191, 15583]
def state799 := follow state797 [8191, 16381]
def state800 := follow state794 [1531, 8191]
def state801 := follow state793 [487, 1523]
def state802 := follow state801 [1531, 3061, 6091, 6121, 8191, 12241]
def state803 := follow state802 [13183, 16381]
def state804 := follow state802 [15583]
def state805 := follow state804 [18127]
def state806 := follow state793 [761]
def state807 := follow state766 [103, 131]
def state808 := follow state807 [383]
def state809 := follow state766 [127]
def state810 := follow state42 [31, 43]
def state811 := follow state810 [47]
def state812 := follow state811 [61, 103, 127]
def state813 := follow state812 [383, 1951, 13183, 131071, 524287]
def state814 := follow state812 [383, 1951, 15607]
def state815 := follow state812 [383, 3571]
def state816 := follow state815 [5503, 8191, 131071]
def state817 := follow state816 [210943, 524287]
def state818 := follow state816 [262111, 499711]
def state819 := follow state816 [262111, 524221]
def state820 := follow state819 [524287, 1397761]
def state821 := follow state816 [457087]
def state822 := follow state816 [499711]
def state823 := follow state812 [487]
def state824 := follow state812 [563]
def state825 := follow state812 [607]
def state826 := follow state825 [751, 6007]
def state827 := follow state826 [19423]
def state828 := follow state827 [131071, 499711]
def state829 := follow state827 [131071, 524287]
def state830 := follow state827 [144167]
def state831 := follow state827 [155383]
def state832 := follow state827 [210943]
def state833 := follow state827 [499711]
def state834 := follow state826 [48767]
def state835 := follow state826 [50263]
def state836 := follow state826 [53147]
def state837 := follow state826 [58271]
def state838 := follow state826 [66047]
def state839 := follow state825 [751, 6143]
def state840 := follow state839 [19423]
def state841 := follow state840 [131071, 155383, 524287, 1048573, 4194271]
def state842 := follow state840 [131071, 210943]
def state843 := follow state839 [26161, 52321]
def state844 := follow state825 [751, 8191]
def state845 := follow state844 [13183]
def state846 := follow state845 [52201]
def state847 := follow state846 [131071, 288383]
def state848 := follow state846 [131071, 316391]
def state849 := follow state846 [131071, 374783]
def state850 := follow state846 [131071, 499711]
def state851 := follow state846 [288383]
def state852 := follow state846 [316391]
def state853 := follow state845 [58271]
def state854 := follow state853 [233083]
def state855 := follow state845 [91621]
def state856 := follow state844 [16381]
def state857 := follow state856 [26161, 131071, 524287]
def state858 := follow state857 [4194271]
def state859 := follow state858 [6152191, 7995391]
def state860 := follow state859 [13394431]
def state861 := follow state859 [19886533]
def state862 := follow state857 [4226297]
def state863 := follow state857 [6152191]
def state864 := follow state856 [26573]
def state865 := follow state856 [31231, 131071]
def state866 := follow state865 [500167]
def state867 := follow state865 [524287]
def state868 := follow state856 [33023]
def state869 := follow state856 [50263]
def state870 := follow state856 [52201]
def state871 := follow state856 [131063]
def state872 := follow state856 [131071]
def state873 := follow state844 [19423]
def state874 := follow state873 [26161]
def state875 := follow state874 [116537]
def state876 := follow state874 [131071]
def state877 := follow state876 [155383, 499711]
def state878 := follow state876 [262111]
def state879 := follow state873 [26573]
def state880 := follow state879 [106291, 131071, 524287, 1048573]
def state881 := follow state879 [131071]
def state882 := follow state873 [31231]
def state883 := follow state882 [116537]
def state884 := follow state882 [131071]
def state885 := follow state884 [155383, 262111]
def state886 := follow state884 [190753]
def state887 := follow state884 [195071]
def state888 := follow state884 [210943]
def state889 := follow state884 [262111]
def state890 := follow state873 [33023]
def state891 := follow state844 [20983]
def state892 := follow state844 [26161]
def state893 := follow state825 [751, 9011]
def state894 := follow state825 [761]
def state895 := follow state894 [8191]
def state896 := follow state825 [823]
def state897 := follow state896 [5503, 8191]
def state898 := follow state897 [31231, 131071, 524287]
def state899 := follow state898 [786431]
def state900 := follow state898 [1048447]
def state901 := follow state898 [1048573]
def state902 := follow state897 [39503]
def state903 := follow state897 [58271]
def state904 := follow state896 [6143]
def state905 := follow state904 [8191, 16381, 524287]
def state906 := follow state904 [8191, 19423]
def state907 := follow state906 [131071, 499711]
def state908 := follow state907 [770047]
def state909 := follow state907 [1048447]
def state910 := follow state906 [131071, 524287]
def state911 := follow state910 [1048447]
def state912 := follow state911 [1048573]
def state913 := follow state912 [11184127]
def state914 := follow state912 [16426687]
def state915 := follow state912 [23982271]
def state916 := follow state912 [25161727]
def state917 := follow state912 [26612527]
def state918 := follow state912 [26726047]
def state919 := follow state911 [1685503]
def state920 := follow state919 [4194271]
def state921 := follow state911 [2069503]
def state922 := follow state911 [2096893]
def state923 := follow state910 [1048573]
def state924 := follow state923 [1685503]
def state925 := follow state906 [131071, 699007]
def state926 := follow state906 [131071, 770047]
def state927 := follow state906 [154723]
def state928 := follow state906 [155383]
def state929 := follow state906 [183487]
def state930 := follow state906 [262111]
def state931 := follow state906 [283111]
def state932 := follow state904 [8191, 20983]
def state933 := follow state904 [8191, 24571, 131071]
def state934 := follow state933 [208807]
def state935 := follow state933 [262111]
def state936 := follow state904 [8191, 31231]
def state937 := follow state896 [8191]
def state938 := follow state825 [1031]
def state939 := follow state825 [1213]
def state940 := follow state939 [1951, 8191]
def state941 := follow state940 [13183]
def state942 := follow state941 [249727]
def state943 := follow state941 [262111]
def state944 := follow state941 [262127]
def state945 := follow state940 [15607]
def state946 := follow state945 [53147]
def state947 := follow state945 [66047]
def state948 := follow state940 [18047]
def state949 := follow state940 [26161]
def state950 := follow state939 [2063]
def state951 := follow state825 [1523]
def state952 := follow state812 [617]
def state953 := follow state812 [751]
def state954 := follow state953 [823]
def state955 := follow state954 [1951]
def state956 := follow state955 [8191, 58367]
def state957 := follow state956 [131071, 524287, 1048447]
def state958 := follow state957 [1132447]
def state959 := follow state957 [1685503]
def state960 := follow state957 [2096893]
def state961 := follow state955 [8191, 66047]
def state962 := follow state955 [8191, 115823]
def state963 := follow state955 [8191, 131071]
def state964 := follow state954 [5503]
def state965 := follow state953 [911]
def state966 := follow state965 [1951, 8191, 15607]
def state967 := follow state953 [1523]
def state968 := follow state812 [823]
def state969 := follow state811 [61, 103, 151]
def state970 := follow state969 [257, 4111, 8191]
def state971 := follow state969 [383]
def state972 := follow state971 [751, 4831, 6007]
def state973 := follow state972 [8191, 131071, 154591, 524287]
def state974 := follow state973 [1236727]
def state975 := follow state973 [1568767]
def state976 := follow state972 [8191, 131071, 210943]
def state977 := follow state972 [8191, 131071, 262111]
def state978 := follow state972 [8191, 154591]
def state979 := follow state971 [751, 4831, 8191]
def state980 := follow state971 [823]
def state981 := follow state971 [1531]
def state982 := follow state981 [1951, 3061, 4831, 8191]
def state983 := follow state982 [131071, 154591, 262111]
def state984 := follow state982 [131071, 154591, 366787]
def state985 := follow state982 [131071, 154591, 524287]
def state986 := follow state982 [131071, 210943]
def state987 := follow state982 [131071, 262111]
def state988 := follow state982 [154591]
def state989 := follow state982 [210943]
def state990 := follow state981 [1951, 4831]
def state991 := follow state981 [3061]
def state992 := follow state991 [4831, 5503, 6121, 8191, 12241]
def state993 := follow state969 [487]
def state994 := follow state993 [751]
def state995 := follow state969 [617]
def state996 := follow state811 [61, 103, 191]
def state997 := follow state811 [61, 103, 383]
def state998 := follow state811 [61, 113]
def state999 := follow state811 [61, 127]
def state1000 := follow state999 [151, 191, 1663, 4831, 8191]
def state1001 := follow state1000 [9661, 131071, 262111, 770047]
def state1002 := follow state1000 [9661, 131071, 312643]
def state1003 := follow state1000 [9661, 131071, 388111]
def state1004 := follow state1003 [524287]
def state1005 := follow state1000 [9661, 131071, 499711]
def state1006 := follow state1000 [9661, 131071, 524287]
def state1007 := follow state1006 [1026667]
def state1008 := follow state1006 [1048447]
def state1009 := follow state1000 [9661, 131071, 699007]
def state1010 := follow state1000 [9661, 183487]
def state1011 := follow state1000 [9661, 262111]
def state1012 := follow state1000 [9661, 312643]
def state1013 := follow state1000 [9661, 388111]
def state1014 := follow state1000 [11467]
def state1015 := follow state1000 [15493]
def state1016 := follow state1000 [16381]
def state1017 := follow state999 [151, 191, 1951]
def state1018 := follow state1017 [4831]
def state1019 := follow state1018 [5503, 8191, 131071, 154591, 249727, 388111]
def state1020 := follow state1018 [5503, 8191, 131071, 154591, 249727, 524287]
def state1021 := follow state1020 [770047, 1048447]
def state1022 := follow state1021 [1048573, 1236727, 2473453, 67108351, 257239111]
def state1023 := follow state1021 [1236727]
def state1024 := follow state1020 [1048447]
def state1025 := follow state1018 [5503, 8191, 131071, 154591, 262111]
def state1026 := follow state1025 [524221]
def state1027 := follow state1025 [524287]
def state1028 := follow state1018 [5503, 8191, 131071, 154591, 388111]
def state1029 := follow state1018 [5503, 8191, 131071, 249727]
def state1030 := follow state1018 [5503, 8191, 131071, 262111]
def state1031 := follow state1018 [5503, 8191, 154591]
def state1032 := follow state1018 [5503, 9661]
def state1033 := follow state1018 [8191]
def state1034 := follow state1018 [9661]
def state1035 := follow state1017 [5503]
def state1036 := follow state999 [151, 257]
def state1037 := follow state1036 [751, 1951]
def state1038 := follow state1036 [751, 3301]
def state1039 := follow state1038 [4111, 4831, 8191, 8221, 26407, 131071]
def state1040 := follow state1039 [154591, 499711]
def state1041 := follow state999 [151, 383]
def state1042 := follow state1041 [487, 1531]
def state1043 := follow state1042 [3061]
def state1044 := follow state1043 [4831]
def state1045 := follow state1044 [5503, 8191]
def state1046 := follow state1044 [6121, 8191, 12241]
def state1047 := follow state1046 [24481, 131071, 262111]
def state1048 := follow state1046 [24481, 154591]
def state1049 := follow state1046 [39103]
def state1050 := follow state1046 [50647]
def state1051 := follow state1044 [6121, 8191, 15583]
def state1052 := follow state1044 [6121, 9661]
def state1053 := follow state1043 [5503]
def state1054 := follow state1053 [6121, 8191, 12241, 15583, 131071]
def state1055 := follow state1054 [251263, 524287]
def state1056 := follow state1054 [262111]
def state1057 := follow state1056 [391711, 524287]
def state1058 := follow state1057 [783421, 1994623]
def state1059 := follow state1056 [391711, 625663]
def state1060 := follow state1056 [391711, 770047]
def state1061 := follow state1056 [391711, 783421]
def state1062 := follow state1056 [405157]
def state1063 := follow state1056 [524221]
def state1064 := follow state1063 [524287, 1397761]
def state1065 := follow state1056 [524287]
def state1066 := follow state1056 [572311]
def state1067 := follow state1056 [625663]
def state1068 := follow state1054 [391711]
def state1069 := follow state1068 [524287]
def state1070 := follow state1069 [770047]
def state1071 := follow state1069 [783421]
def state1072 := follow state1053 [6121, 8191, 12241, 16381]
def state1073 := follow state1072 [97927, 147073]
def state1074 := follow state1072 [131071]
def state1075 := follow state1074 [202591]
def state1076 := follow state1074 [251263]
def state1077 := follow state1053 [6121, 8191, 12241, 24481]
def state1078 := follow state1053 [6121, 8191, 12241, 28387]
def state1079 := follow state1053 [6121, 8191, 15583]
def state1080 := follow state1042 [3301]
def state1081 := follow state1041 [751]
def state1082 := follow state1081 [1117, 1531, 3061, 6121]
def state1083 := follow state1081 [1531]
def state1084 := follow state1083 [1663, 1951, 4831]
def state1085 := follow state1084 [6007, 8191, 16381]
def state1086 := follow state1085 [131071, 3405823]
def state1087 := follow state1085 [154591]
def state1088 := follow state1085 [195967]
def state1089 := follow state1084 [8191]
def state1090 := follow state1083 [1663, 1951, 5503]
def state1091 := follow state1083 [1663, 3061]
def state1092 := follow state1091 [4831, 5503, 6121, 8191, 16381]
def state1093 := follow state1092 [131071, 154591, 1236727, 4194271]
def state1094 := follow state1092 [131071, 154591, 1397761]
def state1095 := follow state1092 [131071, 499711]
def state1096 := follow state1091 [4831, 5503, 6121, 9661]
def state1097 := follow state1096 [12241, 131071, 391711]
def state1098 := follow state1097 [1178641]
def state1099 := follow state1091 [4831, 5503, 8191]
def state1100 := follow state1091 [4831, 6007]
def state1101 := follow state1100 [6121, 8191, 12241, 131071, 524287]
def state1102 := follow state1101 [4194271]
def state1103 := follow state1100 [6121, 8191, 12241, 154591]
def state1104 := follow state1103 [524287]
def state1105 := follow state1100 [6121, 8191, 12241, 262111]
def state1106 := follow state1091 [4831, 6121]
def state1107 := follow state1106 [8191, 9661, 12241, 16381, 131071]
def state1108 := follow state1107 [391711, 783421]
def state1109 := follow state1108 [6152191]
def state1110 := follow state1107 [499711]
def state1111 := follow state1107 [524287, 1048573]
def state1112 := follow state1106 [8191, 12241]
def state1113 := follow state1091 [5503]
def state1114 := follow state1083 [1951]
def state1115 := follow state1114 [3061, 3301, 5503]
def state1116 := follow state1114 [3061, 3301, 6007]
def state1117 := follow state1114 [3061, 3301, 6121]
def state1118 := follow state1114 [3061, 4831]
def state1119 := follow state1118 [5503, 6121, 8191, 12241, 15607, 131071]
def state1120 := follow state1119 [154591, 391711, 783421]
def state1121 := follow state1119 [154591, 405781]
def state1122 := follow state1119 [154591, 499423]
def state1123 := follow state1122 [524287, 1048573]
def state1124 := follow state1122 [524287, 1236727]
def state1125 := follow state1122 [524287, 1397761]
def state1126 := follow state1122 [851863]
def state1127 := follow state1122 [1048447]
def state1128 := follow state1122 [1236727]
def state1129 := follow state1119 [154591, 524287]
def state1130 := follow state1129 [1048447]
def state1131 := follow state1130 [1048573, 1397761]
def state1132 := follow state1130 [1236727]
def state1133 := follow state1132 [2096893]
def state1134 := follow state1132 [2289247]
def state1135 := follow state1130 [1397761]
def state1136 := follow state1129 [1048573]
def state1137 := follow state1119 [190753]
def state1138 := follow state1119 [262111]
def state1139 := follow state1138 [391711, 524221]
def state1140 := follow state1138 [391711, 524287]
def state1141 := follow state1138 [499423]
def state1142 := follow state1119 [391711]
def state1143 := follow state1118 [5503, 6121, 8191, 12241, 15607, 154591]
def state1144 := follow state1143 [262111]
def state1145 := follow state1118 [5503, 6121, 8191, 12241, 16381]
def state1146 := follow state1145 [131071]
def state1147 := follow state1146 [154591, 249727, 524287, 1048573]
def state1148 := follow state1147 [1397761]
def state1149 := follow state1147 [1566847]
def state1150 := follow state1146 [154591, 249727, 524287, 1236727]
def state1151 := follow state1150 [1397761, 2795521]
def state1152 := follow state1150 [1566847]
def state1153 := follow state1150 [2289247]
def state1154 := follow state1146 [154591, 391711]
def state1155 := follow state1154 [524287, 783421]
def state1156 := follow state1155 [1048573, 1236727, 2473453]
def state1157 := follow state1156 [4194271, 6267367]
def state1158 := follow state1155 [1048573, 1236727, 3995647]
def state1159 := follow state1155 [1048573, 1397761, 2795521, 4194271]
def state1160 := follow state1155 [1236727]
def state1161 := follow state1160 [1397761, 2473453, 2795521, 6152191]
def state1162 := follow state1160 [1397761, 2473453, 4194271]
def state1163 := follow state1160 [1397761, 2795521]
def state1164 := follow state1118 [6007]
def state1165 := follow state1164 [6121, 8191, 9661, 15607]
def state1166 := follow state1165 [131071, 499423, 524287, 1048447]
def state1167 := follow state1165 [131071, 499423, 524287, 1048573]
def state1168 := follow state1165 [131071, 524287]
def state1169 := follow state1165 [262111]
def state1170 := follow state1165 [405781]
def state1171 := follow state1165 [499423]
def state1172 := follow state1164 [6121, 8191, 12241, 15607, 97927]
def state1173 := follow state1164 [6121, 9661]
def state1174 := follow state1114 [3061, 5503]
def state1175 := follow state1114 [3301]
def state1176 := follow state1083 [3061]
def state1177 := follow state811 [103]
def state1178 := follow state811 [113]
def state1179 := follow state811 [127]
def state1180 := follow state810 [61, 71, 103, 127, 151, 487]
def state1181 := follow state0 [5, 7, 11, 17]
def state1182 := follow state1181 [19, 31, 37, 43, 61, 73, 127, 223, 271, 541]
def state1183 := follow state1182 [6277]

theorem closed1183 : Closed state1183 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1182 : Closed state1182 :=
  close (fr := [state1183]) (by decide +kernel) ⟨closed1183, trivial⟩
theorem closed1180 : Closed state1180 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1172 : Closed state1172 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1166 : Closed state1166 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1167 : Closed state1167 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1168 : Closed state1168 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1169 : Closed state1169 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1170 : Closed state1170 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1171 : Closed state1171 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1165 : Closed state1165 :=
  close (fr := [state1166, state1167, state1168, state1169, state1170, state1171]) (by decide +kernel) ⟨closed1166, closed1167, closed1168, closed1169, closed1170, closed1171, trivial⟩
theorem closed1173 : Closed state1173 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1161 : Closed state1161 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1162 : Closed state1162 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1163 : Closed state1163 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1159 : Closed state1159 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1157 : Closed state1157 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1156 : Closed state1156 :=
  close (fr := [state1157]) (by decide +kernel) ⟨closed1157, trivial⟩
theorem closed1158 : Closed state1158 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1160 : Closed state1160 :=
  close (fr := [state1161, state1162, state1163]) (by decide +kernel) ⟨closed1161, closed1162, closed1163, trivial⟩
theorem closed1155 : Closed state1155 :=
  close (fr := [state1156, state1158, state1159, state1160]) (by decide +kernel) ⟨closed1156, closed1158, closed1159, closed1160, trivial⟩
theorem closed1151 : Closed state1151 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1152 : Closed state1152 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1153 : Closed state1153 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1148 : Closed state1148 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1149 : Closed state1149 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1147 : Closed state1147 :=
  close (fr := [state1148, state1149]) (by decide +kernel) ⟨closed1148, closed1149, trivial⟩
theorem closed1150 : Closed state1150 :=
  close (fr := [state1151, state1152, state1153]) (by decide +kernel) ⟨closed1151, closed1152, closed1153, trivial⟩
theorem closed1154 : Closed state1154 :=
  close (fr := [state1155]) (by decide +kernel) ⟨closed1155, trivial⟩
theorem closed1146 : Closed state1146 :=
  close (fr := [state1147, state1150, state1154]) (by decide +kernel) ⟨closed1147, closed1150, closed1154, trivial⟩
theorem closed1144 : Closed state1144 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1139 : Closed state1139 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1140 : Closed state1140 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1141 : Closed state1141 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1133 : Closed state1133 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1134 : Closed state1134 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1131 : Closed state1131 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1132 : Closed state1132 :=
  close (fr := [state1133, state1134]) (by decide +kernel) ⟨closed1133, closed1134, trivial⟩
theorem closed1135 : Closed state1135 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1130 : Closed state1130 :=
  close (fr := [state1131, state1132, state1135]) (by decide +kernel) ⟨closed1131, closed1132, closed1135, trivial⟩
theorem closed1136 : Closed state1136 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1123 : Closed state1123 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1124 : Closed state1124 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1125 : Closed state1125 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1126 : Closed state1126 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1127 : Closed state1127 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1128 : Closed state1128 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1120 : Closed state1120 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1121 : Closed state1121 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1122 : Closed state1122 :=
  close (fr := [state1123, state1124, state1125, state1126, state1127, state1128]) (by decide +kernel) ⟨closed1123, closed1124, closed1125, closed1126, closed1127, closed1128, trivial⟩
theorem closed1129 : Closed state1129 :=
  close (fr := [state1130, state1136]) (by decide +kernel) ⟨closed1130, closed1136, trivial⟩
theorem closed1137 : Closed state1137 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1138 : Closed state1138 :=
  close (fr := [state1139, state1140, state1141]) (by decide +kernel) ⟨closed1139, closed1140, closed1141, trivial⟩
theorem closed1142 : Closed state1142 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1119 : Closed state1119 :=
  close (fr := [state1120, state1121, state1122, state1129, state1137, state1138, state1142]) (by decide +kernel) ⟨closed1120, closed1121, closed1122, closed1129, closed1137, closed1138, closed1142, trivial⟩
theorem closed1143 : Closed state1143 :=
  close (fr := [state1144]) (by decide +kernel) ⟨closed1144, trivial⟩
theorem closed1145 : Closed state1145 :=
  close (fr := [state1146]) (by decide +kernel) ⟨closed1146, trivial⟩
theorem closed1164 : Closed state1164 :=
  close (fr := [state1165, state1172, state1173]) (by decide +kernel) ⟨closed1165, closed1172, closed1173, trivial⟩
theorem closed1115 : Closed state1115 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1116 : Closed state1116 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1117 : Closed state1117 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1118 : Closed state1118 :=
  close (fr := [state1119, state1143, state1145, state1164]) (by decide +kernel) ⟨closed1119, closed1143, closed1145, closed1164, trivial⟩
theorem closed1174 : Closed state1174 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1175 : Closed state1175 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1111 : Closed state1111 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1109 : Closed state1109 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1108 : Closed state1108 :=
  close (fr := [state1109]) (by decide +kernel) ⟨closed1109, trivial⟩
theorem closed1110 : Closed state1110 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1107 : Closed state1107 :=
  close (fr := [state1108, state1110, state1111]) (by decide +kernel) ⟨closed1108, closed1110, closed1111, trivial⟩
theorem closed1112 : Closed state1112 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1104 : Closed state1104 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1102 : Closed state1102 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1101 : Closed state1101 :=
  close (fr := [state1102]) (by decide +kernel) ⟨closed1102, trivial⟩
theorem closed1103 : Closed state1103 :=
  close (fr := [state1104]) (by decide +kernel) ⟨closed1104, trivial⟩
theorem closed1105 : Closed state1105 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1098 : Closed state1098 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1097 : Closed state1097 :=
  close (fr := [state1098]) (by decide +kernel) ⟨closed1098, trivial⟩
theorem closed1093 : Closed state1093 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1094 : Closed state1094 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1095 : Closed state1095 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1092 : Closed state1092 :=
  close (fr := [state1093, state1094, state1095]) (by decide +kernel) ⟨closed1093, closed1094, closed1095, trivial⟩
theorem closed1096 : Closed state1096 :=
  close (fr := [state1097]) (by decide +kernel) ⟨closed1097, trivial⟩
theorem closed1099 : Closed state1099 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1100 : Closed state1100 :=
  close (fr := [state1101, state1103, state1105]) (by decide +kernel) ⟨closed1101, closed1103, closed1105, trivial⟩
theorem closed1106 : Closed state1106 :=
  close (fr := [state1107, state1112]) (by decide +kernel) ⟨closed1107, closed1112, trivial⟩
theorem closed1113 : Closed state1113 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1086 : Closed state1086 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1087 : Closed state1087 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1088 : Closed state1088 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1085 : Closed state1085 :=
  close (fr := [state1086, state1087, state1088]) (by decide +kernel) ⟨closed1086, closed1087, closed1088, trivial⟩
theorem closed1089 : Closed state1089 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1084 : Closed state1084 :=
  close (fr := [state1085, state1089]) (by decide +kernel) ⟨closed1085, closed1089, trivial⟩
theorem closed1090 : Closed state1090 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1091 : Closed state1091 :=
  close (fr := [state1092, state1096, state1099, state1100, state1106, state1113]) (by decide +kernel) ⟨closed1092, closed1096, closed1099, closed1100, closed1106, closed1113, trivial⟩
theorem closed1114 : Closed state1114 :=
  close (fr := [state1115, state1116, state1117, state1118, state1174, state1175]) (by decide +kernel) ⟨closed1115, closed1116, closed1117, closed1118, closed1174, closed1175, trivial⟩
theorem closed1176 : Closed state1176 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1082 : Closed state1082 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1083 : Closed state1083 :=
  close (fr := [state1084, state1090, state1091, state1114, state1176]) (by decide +kernel) ⟨closed1084, closed1090, closed1091, closed1114, closed1176, trivial⟩
theorem closed1075 : Closed state1075 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1076 : Closed state1076 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1073 : Closed state1073 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1074 : Closed state1074 :=
  close (fr := [state1075, state1076]) (by decide +kernel) ⟨closed1075, closed1076, trivial⟩
theorem closed1070 : Closed state1070 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1071 : Closed state1071 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1069 : Closed state1069 :=
  close (fr := [state1070, state1071]) (by decide +kernel) ⟨closed1070, closed1071, trivial⟩
theorem closed1064 : Closed state1064 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1058 : Closed state1058 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1057 : Closed state1057 :=
  close (fr := [state1058]) (by decide +kernel) ⟨closed1058, trivial⟩
theorem closed1059 : Closed state1059 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1060 : Closed state1060 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1061 : Closed state1061 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1062 : Closed state1062 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1063 : Closed state1063 :=
  close (fr := [state1064]) (by decide +kernel) ⟨closed1064, trivial⟩
theorem closed1065 : Closed state1065 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1066 : Closed state1066 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1067 : Closed state1067 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1055 : Closed state1055 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1056 : Closed state1056 :=
  close (fr := [state1057, state1059, state1060, state1061, state1062, state1063, state1065, state1066, state1067]) (by decide +kernel) ⟨closed1057, closed1059, closed1060, closed1061, closed1062, closed1063, closed1065, closed1066, closed1067, trivial⟩
theorem closed1068 : Closed state1068 :=
  close (fr := [state1069]) (by decide +kernel) ⟨closed1069, trivial⟩
theorem closed1054 : Closed state1054 :=
  close (fr := [state1055, state1056, state1068]) (by decide +kernel) ⟨closed1055, closed1056, closed1068, trivial⟩
theorem closed1072 : Closed state1072 :=
  close (fr := [state1073, state1074]) (by decide +kernel) ⟨closed1073, closed1074, trivial⟩
theorem closed1077 : Closed state1077 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1078 : Closed state1078 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1079 : Closed state1079 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1047 : Closed state1047 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1048 : Closed state1048 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1049 : Closed state1049 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1050 : Closed state1050 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1046 : Closed state1046 :=
  close (fr := [state1047, state1048, state1049, state1050]) (by decide +kernel) ⟨closed1047, closed1048, closed1049, closed1050, trivial⟩
theorem closed1051 : Closed state1051 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1052 : Closed state1052 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1045 : Closed state1045 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1044 : Closed state1044 :=
  close (fr := [state1045, state1046, state1051, state1052]) (by decide +kernel) ⟨closed1045, closed1046, closed1051, closed1052, trivial⟩
theorem closed1053 : Closed state1053 :=
  close (fr := [state1054, state1072, state1077, state1078, state1079]) (by decide +kernel) ⟨closed1054, closed1072, closed1077, closed1078, closed1079, trivial⟩
theorem closed1043 : Closed state1043 :=
  close (fr := [state1044, state1053]) (by decide +kernel) ⟨closed1044, closed1053, trivial⟩
theorem closed1080 : Closed state1080 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1042 : Closed state1042 :=
  close (fr := [state1043, state1080]) (by decide +kernel) ⟨closed1043, closed1080, trivial⟩
theorem closed1081 : Closed state1081 :=
  close (fr := [state1082, state1083]) (by decide +kernel) ⟨closed1082, closed1083, trivial⟩
theorem closed1040 : Closed state1040 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1039 : Closed state1039 :=
  close (fr := [state1040]) (by decide +kernel) ⟨closed1040, trivial⟩
theorem closed1037 : Closed state1037 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1038 : Closed state1038 :=
  close (fr := [state1039]) (by decide +kernel) ⟨closed1039, trivial⟩
theorem closed1026 : Closed state1026 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1027 : Closed state1027 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1022 : Closed state1022 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1023 : Closed state1023 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1021 : Closed state1021 :=
  close (fr := [state1022, state1023]) (by decide +kernel) ⟨closed1022, closed1023, trivial⟩
theorem closed1024 : Closed state1024 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1019 : Closed state1019 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1020 : Closed state1020 :=
  close (fr := [state1021, state1024]) (by decide +kernel) ⟨closed1021, closed1024, trivial⟩
theorem closed1025 : Closed state1025 :=
  close (fr := [state1026, state1027]) (by decide +kernel) ⟨closed1026, closed1027, trivial⟩
theorem closed1028 : Closed state1028 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1029 : Closed state1029 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1030 : Closed state1030 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1031 : Closed state1031 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1032 : Closed state1032 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1033 : Closed state1033 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1034 : Closed state1034 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1018 : Closed state1018 :=
  close (fr := [state1019, state1020, state1025, state1028, state1029, state1030, state1031, state1032, state1033, state1034]) (by decide +kernel) ⟨closed1019, closed1020, closed1025, closed1028, closed1029, closed1030, closed1031, closed1032, closed1033, closed1034, trivial⟩
theorem closed1035 : Closed state1035 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1007 : Closed state1007 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1008 : Closed state1008 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1004 : Closed state1004 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1001 : Closed state1001 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1002 : Closed state1002 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1003 : Closed state1003 :=
  close (fr := [state1004]) (by decide +kernel) ⟨closed1004, trivial⟩
theorem closed1005 : Closed state1005 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1006 : Closed state1006 :=
  close (fr := [state1007, state1008]) (by decide +kernel) ⟨closed1007, closed1008, trivial⟩
theorem closed1009 : Closed state1009 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1010 : Closed state1010 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1011 : Closed state1011 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1012 : Closed state1012 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1013 : Closed state1013 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1014 : Closed state1014 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1015 : Closed state1015 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1016 : Closed state1016 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1000 : Closed state1000 :=
  close (fr := [state1001, state1002, state1003, state1005, state1006, state1009, state1010, state1011, state1012, state1013, state1014, state1015, state1016]) (by decide +kernel) ⟨closed1001, closed1002, closed1003, closed1005, closed1006, closed1009, closed1010, closed1011, closed1012, closed1013, closed1014, closed1015, closed1016, trivial⟩
theorem closed1017 : Closed state1017 :=
  close (fr := [state1018, state1035]) (by decide +kernel) ⟨closed1018, closed1035, trivial⟩
theorem closed1036 : Closed state1036 :=
  close (fr := [state1037, state1038]) (by decide +kernel) ⟨closed1037, closed1038, trivial⟩
theorem closed1041 : Closed state1041 :=
  close (fr := [state1042, state1081]) (by decide +kernel) ⟨closed1042, closed1081, trivial⟩
theorem closed994 : Closed state994 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed992 : Closed state992 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed983 : Closed state983 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed984 : Closed state984 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed985 : Closed state985 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed986 : Closed state986 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed987 : Closed state987 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed988 : Closed state988 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed989 : Closed state989 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed982 : Closed state982 :=
  close (fr := [state983, state984, state985, state986, state987, state988, state989]) (by decide +kernel) ⟨closed983, closed984, closed985, closed986, closed987, closed988, closed989, trivial⟩
theorem closed990 : Closed state990 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed991 : Closed state991 :=
  close (fr := [state992]) (by decide +kernel) ⟨closed992, trivial⟩
theorem closed974 : Closed state974 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed975 : Closed state975 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed973 : Closed state973 :=
  close (fr := [state974, state975]) (by decide +kernel) ⟨closed974, closed975, trivial⟩
theorem closed976 : Closed state976 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed977 : Closed state977 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed978 : Closed state978 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed972 : Closed state972 :=
  close (fr := [state973, state976, state977, state978]) (by decide +kernel) ⟨closed973, closed976, closed977, closed978, trivial⟩
theorem closed979 : Closed state979 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed980 : Closed state980 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed981 : Closed state981 :=
  close (fr := [state982, state990, state991]) (by decide +kernel) ⟨closed982, closed990, closed991, trivial⟩
theorem closed970 : Closed state970 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed971 : Closed state971 :=
  close (fr := [state972, state979, state980, state981]) (by decide +kernel) ⟨closed972, closed979, closed980, closed981, trivial⟩
theorem closed993 : Closed state993 :=
  close (fr := [state994]) (by decide +kernel) ⟨closed994, trivial⟩
theorem closed995 : Closed state995 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed966 : Closed state966 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed958 : Closed state958 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed959 : Closed state959 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed960 : Closed state960 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed957 : Closed state957 :=
  close (fr := [state958, state959, state960]) (by decide +kernel) ⟨closed958, closed959, closed960, trivial⟩
theorem closed956 : Closed state956 :=
  close (fr := [state957]) (by decide +kernel) ⟨closed957, trivial⟩
theorem closed961 : Closed state961 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed962 : Closed state962 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed963 : Closed state963 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed955 : Closed state955 :=
  close (fr := [state956, state961, state962, state963]) (by decide +kernel) ⟨closed956, closed961, closed962, closed963, trivial⟩
theorem closed964 : Closed state964 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed954 : Closed state954 :=
  close (fr := [state955, state964]) (by decide +kernel) ⟨closed955, closed964, trivial⟩
theorem closed965 : Closed state965 :=
  close (fr := [state966]) (by decide +kernel) ⟨closed966, trivial⟩
theorem closed967 : Closed state967 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed946 : Closed state946 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed947 : Closed state947 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed942 : Closed state942 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed943 : Closed state943 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed944 : Closed state944 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed941 : Closed state941 :=
  close (fr := [state942, state943, state944]) (by decide +kernel) ⟨closed942, closed943, closed944, trivial⟩
theorem closed945 : Closed state945 :=
  close (fr := [state946, state947]) (by decide +kernel) ⟨closed946, closed947, trivial⟩
theorem closed948 : Closed state948 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed949 : Closed state949 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed940 : Closed state940 :=
  close (fr := [state941, state945, state948, state949]) (by decide +kernel) ⟨closed941, closed945, closed948, closed949, trivial⟩
theorem closed950 : Closed state950 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed934 : Closed state934 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed935 : Closed state935 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed933 : Closed state933 :=
  close (fr := [state934, state935]) (by decide +kernel) ⟨closed934, closed935, trivial⟩
theorem closed924 : Closed state924 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed920 : Closed state920 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed913 : Closed state913 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed914 : Closed state914 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed915 : Closed state915 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed916 : Closed state916 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed917 : Closed state917 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed918 : Closed state918 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed912 : Closed state912 :=
  close (fr := [state913, state914, state915, state916, state917, state918]) (by decide +kernel) ⟨closed913, closed914, closed915, closed916, closed917, closed918, trivial⟩
theorem closed919 : Closed state919 :=
  close (fr := [state920]) (by decide +kernel) ⟨closed920, trivial⟩
theorem closed921 : Closed state921 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed922 : Closed state922 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed911 : Closed state911 :=
  close (fr := [state912, state919, state921, state922]) (by decide +kernel) ⟨closed912, closed919, closed921, closed922, trivial⟩
theorem closed923 : Closed state923 :=
  close (fr := [state924]) (by decide +kernel) ⟨closed924, trivial⟩
theorem closed908 : Closed state908 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed909 : Closed state909 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed907 : Closed state907 :=
  close (fr := [state908, state909]) (by decide +kernel) ⟨closed908, closed909, trivial⟩
theorem closed910 : Closed state910 :=
  close (fr := [state911, state923]) (by decide +kernel) ⟨closed911, closed923, trivial⟩
theorem closed925 : Closed state925 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed926 : Closed state926 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed927 : Closed state927 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed928 : Closed state928 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed929 : Closed state929 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed930 : Closed state930 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed931 : Closed state931 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed905 : Closed state905 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed906 : Closed state906 :=
  close (fr := [state907, state910, state925, state926, state927, state928, state929, state930, state931]) (by decide +kernel) ⟨closed907, closed910, closed925, closed926, closed927, closed928, closed929, closed930, closed931, trivial⟩
theorem closed932 : Closed state932 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed936 : Closed state936 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed899 : Closed state899 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed900 : Closed state900 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed901 : Closed state901 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed898 : Closed state898 :=
  close (fr := [state899, state900, state901]) (by decide +kernel) ⟨closed899, closed900, closed901, trivial⟩
theorem closed902 : Closed state902 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed903 : Closed state903 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed897 : Closed state897 :=
  close (fr := [state898, state902, state903]) (by decide +kernel) ⟨closed898, closed902, closed903, trivial⟩
theorem closed904 : Closed state904 :=
  close (fr := [state905, state906, state932, state933, state936]) (by decide +kernel) ⟨closed905, closed906, closed932, closed933, closed936, trivial⟩
theorem closed937 : Closed state937 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed895 : Closed state895 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed885 : Closed state885 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed886 : Closed state886 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed887 : Closed state887 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed888 : Closed state888 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed889 : Closed state889 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed883 : Closed state883 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed884 : Closed state884 :=
  close (fr := [state885, state886, state887, state888, state889]) (by decide +kernel) ⟨closed885, closed886, closed887, closed888, closed889, trivial⟩
theorem closed880 : Closed state880 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed881 : Closed state881 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed877 : Closed state877 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed878 : Closed state878 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed875 : Closed state875 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed876 : Closed state876 :=
  close (fr := [state877, state878]) (by decide +kernel) ⟨closed877, closed878, trivial⟩
theorem closed874 : Closed state874 :=
  close (fr := [state875, state876]) (by decide +kernel) ⟨closed875, closed876, trivial⟩
theorem closed879 : Closed state879 :=
  close (fr := [state880, state881]) (by decide +kernel) ⟨closed880, closed881, trivial⟩
theorem closed882 : Closed state882 :=
  close (fr := [state883, state884]) (by decide +kernel) ⟨closed883, closed884, trivial⟩
theorem closed890 : Closed state890 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed866 : Closed state866 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed867 : Closed state867 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed865 : Closed state865 :=
  close (fr := [state866, state867]) (by decide +kernel) ⟨closed866, closed867, trivial⟩
theorem closed860 : Closed state860 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed861 : Closed state861 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed859 : Closed state859 :=
  close (fr := [state860, state861]) (by decide +kernel) ⟨closed860, closed861, trivial⟩
theorem closed858 : Closed state858 :=
  close (fr := [state859]) (by decide +kernel) ⟨closed859, trivial⟩
theorem closed862 : Closed state862 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed863 : Closed state863 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed857 : Closed state857 :=
  close (fr := [state858, state862, state863]) (by decide +kernel) ⟨closed858, closed862, closed863, trivial⟩
theorem closed864 : Closed state864 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed868 : Closed state868 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed869 : Closed state869 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed870 : Closed state870 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed871 : Closed state871 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed872 : Closed state872 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed854 : Closed state854 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed847 : Closed state847 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed848 : Closed state848 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed849 : Closed state849 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed850 : Closed state850 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed851 : Closed state851 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed852 : Closed state852 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed846 : Closed state846 :=
  close (fr := [state847, state848, state849, state850, state851, state852]) (by decide +kernel) ⟨closed847, closed848, closed849, closed850, closed851, closed852, trivial⟩
theorem closed853 : Closed state853 :=
  close (fr := [state854]) (by decide +kernel) ⟨closed854, trivial⟩
theorem closed855 : Closed state855 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed845 : Closed state845 :=
  close (fr := [state846, state853, state855]) (by decide +kernel) ⟨closed846, closed853, closed855, trivial⟩
theorem closed856 : Closed state856 :=
  close (fr := [state857, state864, state865, state868, state869, state870, state871, state872]) (by decide +kernel) ⟨closed857, closed864, closed865, closed868, closed869, closed870, closed871, closed872, trivial⟩
theorem closed873 : Closed state873 :=
  close (fr := [state874, state879, state882, state890]) (by decide +kernel) ⟨closed874, closed879, closed882, closed890, trivial⟩
theorem closed891 : Closed state891 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed892 : Closed state892 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed843 : Closed state843 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed841 : Closed state841 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed842 : Closed state842 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed840 : Closed state840 :=
  close (fr := [state841, state842]) (by decide +kernel) ⟨closed841, closed842, trivial⟩
theorem closed828 : Closed state828 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed829 : Closed state829 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed830 : Closed state830 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed831 : Closed state831 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed832 : Closed state832 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed833 : Closed state833 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed827 : Closed state827 :=
  close (fr := [state828, state829, state830, state831, state832, state833]) (by decide +kernel) ⟨closed828, closed829, closed830, closed831, closed832, closed833, trivial⟩
theorem closed834 : Closed state834 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed835 : Closed state835 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed836 : Closed state836 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed837 : Closed state837 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed838 : Closed state838 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed826 : Closed state826 :=
  close (fr := [state827, state834, state835, state836, state837, state838]) (by decide +kernel) ⟨closed827, closed834, closed835, closed836, closed837, closed838, trivial⟩
theorem closed839 : Closed state839 :=
  close (fr := [state840, state843]) (by decide +kernel) ⟨closed840, closed843, trivial⟩
theorem closed844 : Closed state844 :=
  close (fr := [state845, state856, state873, state891, state892]) (by decide +kernel) ⟨closed845, closed856, closed873, closed891, closed892, trivial⟩
theorem closed893 : Closed state893 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed894 : Closed state894 :=
  close (fr := [state895]) (by decide +kernel) ⟨closed895, trivial⟩
theorem closed896 : Closed state896 :=
  close (fr := [state897, state904, state937]) (by decide +kernel) ⟨closed897, closed904, closed937, trivial⟩
theorem closed938 : Closed state938 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed939 : Closed state939 :=
  close (fr := [state940, state950]) (by decide +kernel) ⟨closed940, closed950, trivial⟩
theorem closed951 : Closed state951 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed820 : Closed state820 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed818 : Closed state818 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed819 : Closed state819 :=
  close (fr := [state820]) (by decide +kernel) ⟨closed820, trivial⟩
theorem closed817 : Closed state817 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed821 : Closed state821 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed822 : Closed state822 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed816 : Closed state816 :=
  close (fr := [state817, state818, state819, state821, state822]) (by decide +kernel) ⟨closed817, closed818, closed819, closed821, closed822, trivial⟩
theorem closed813 : Closed state813 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed814 : Closed state814 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed815 : Closed state815 :=
  close (fr := [state816]) (by decide +kernel) ⟨closed816, trivial⟩
theorem closed823 : Closed state823 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed824 : Closed state824 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed825 : Closed state825 :=
  close (fr := [state826, state839, state844, state893, state894, state896, state938, state939, state951]) (by decide +kernel) ⟨closed826, closed839, closed844, closed893, closed894, closed896, closed938, closed939, closed951, trivial⟩
theorem closed952 : Closed state952 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed953 : Closed state953 :=
  close (fr := [state954, state965, state967]) (by decide +kernel) ⟨closed954, closed965, closed967, trivial⟩
theorem closed968 : Closed state968 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed812 : Closed state812 :=
  close (fr := [state813, state814, state815, state823, state824, state825, state952, state953, state968]) (by decide +kernel) ⟨closed813, closed814, closed815, closed823, closed824, closed825, closed952, closed953, closed968, trivial⟩
theorem closed969 : Closed state969 :=
  close (fr := [state970, state971, state993, state995]) (by decide +kernel) ⟨closed970, closed971, closed993, closed995, trivial⟩
theorem closed996 : Closed state996 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed997 : Closed state997 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed998 : Closed state998 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed999 : Closed state999 :=
  close (fr := [state1000, state1017, state1036, state1041]) (by decide +kernel) ⟨closed1000, closed1017, closed1036, closed1041, trivial⟩
theorem closed1177 : Closed state1177 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1178 : Closed state1178 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1179 : Closed state1179 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed811 : Closed state811 :=
  close (fr := [state812, state969, state996, state997, state998, state999, state1177, state1178, state1179]) (by decide +kernel) ⟨closed812, closed969, closed996, closed997, closed998, closed999, closed1177, closed1178, closed1179, trivial⟩
theorem closed808 : Closed state808 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed805 : Closed state805 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed803 : Closed state803 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed804 : Closed state804 :=
  close (fr := [state805]) (by decide +kernel) ⟨closed805, trivial⟩
theorem closed802 : Closed state802 :=
  close (fr := [state803, state804]) (by decide +kernel) ⟨closed803, closed804, trivial⟩
theorem closed798 : Closed state798 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed799 : Closed state799 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed795 : Closed state795 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed796 : Closed state796 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed797 : Closed state797 :=
  close (fr := [state798, state799]) (by decide +kernel) ⟨closed798, closed799, trivial⟩
theorem closed800 : Closed state800 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed794 : Closed state794 :=
  close (fr := [state795, state796, state797, state800]) (by decide +kernel) ⟨closed795, closed796, closed797, closed800, trivial⟩
theorem closed801 : Closed state801 :=
  close (fr := [state802]) (by decide +kernel) ⟨closed802, trivial⟩
theorem closed806 : Closed state806 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed791 : Closed state791 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed790 : Closed state790 :=
  close (fr := [state791]) (by decide +kernel) ⟨closed791, trivial⟩
theorem closed792 : Closed state792 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed782 : Closed state782 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed783 : Closed state783 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed775 : Closed state775 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed776 : Closed state776 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed777 : Closed state777 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed778 : Closed state778 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed779 : Closed state779 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed780 : Closed state780 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed781 : Closed state781 :=
  close (fr := [state782, state783]) (by decide +kernel) ⟨closed782, closed783, trivial⟩
theorem closed784 : Closed state784 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed785 : Closed state785 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed786 : Closed state786 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed769 : Closed state769 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed768 : Closed state768 :=
  close (fr := [state769]) (by decide +kernel) ⟨closed769, trivial⟩
theorem closed767 : Closed state767 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed770 : Closed state770 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed771 : Closed state771 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed772 : Closed state772 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed773 : Closed state773 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed774 : Closed state774 :=
  close (fr := [state775, state776, state777, state778, state779, state780, state781, state784, state785, state786]) (by decide +kernel) ⟨closed775, closed776, closed777, closed778, closed779, closed780, closed781, closed784, closed785, closed786, trivial⟩
theorem closed787 : Closed state787 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed788 : Closed state788 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed789 : Closed state789 :=
  close (fr := [state790, state792]) (by decide +kernel) ⟨closed790, closed792, trivial⟩
theorem closed793 : Closed state793 :=
  close (fr := [state794, state801, state806]) (by decide +kernel) ⟨closed794, closed801, closed806, trivial⟩
theorem closed807 : Closed state807 :=
  close (fr := [state808]) (by decide +kernel) ⟨closed808, trivial⟩
theorem closed809 : Closed state809 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed766 : Closed state766 :=
  close (fr := [state767, state768, state770, state771, state772, state773, state774, state787, state788, state789, state793, state807, state809]) (by decide +kernel) ⟨closed767, closed768, closed770, closed771, closed772, closed773, closed774, closed787, closed788, closed789, closed793, closed807, closed809, trivial⟩
theorem closed760 : Closed state760 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed761 : Closed state761 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed762 : Closed state762 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed763 : Closed state763 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed764 : Closed state764 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed758 : Closed state758 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed756 : Closed state756 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed752 : Closed state752 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed753 : Closed state753 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed754 : Closed state754 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed751 : Closed state751 :=
  close (fr := [state752, state753, state754]) (by decide +kernel) ⟨closed752, closed753, closed754, trivial⟩
theorem closed745 : Closed state745 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed746 : Closed state746 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed747 : Closed state747 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed743 : Closed state743 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed744 : Closed state744 :=
  close (fr := [state745, state746, state747]) (by decide +kernel) ⟨closed745, closed746, closed747, trivial⟩
theorem closed748 : Closed state748 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed742 : Closed state742 :=
  close (fr := [state743, state744, state748]) (by decide +kernel) ⟨closed743, closed744, closed748, trivial⟩
theorem closed749 : Closed state749 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed740 : Closed state740 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed739 : Closed state739 :=
  close (fr := [state740]) (by decide +kernel) ⟨closed740, trivial⟩
theorem closed736 : Closed state736 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed737 : Closed state737 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed738 : Closed state738 :=
  close (fr := [state739]) (by decide +kernel) ⟨closed739, trivial⟩
theorem closed728 : Closed state728 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed726 : Closed state726 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed727 : Closed state727 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed725 : Closed state725 :=
  close (fr := [state726, state727]) (by decide +kernel) ⟨closed726, closed727, trivial⟩
theorem closed729 : Closed state729 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed724 : Closed state724 :=
  close (fr := [state725, state728, state729]) (by decide +kernel) ⟨closed725, closed728, closed729, trivial⟩
theorem closed730 : Closed state730 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed731 : Closed state731 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed732 : Closed state732 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed722 : Closed state722 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed719 : Closed state719 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed720 : Closed state720 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed715 : Closed state715 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed716 : Closed state716 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed717 : Closed state717 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed718 : Closed state718 :=
  close (fr := [state719, state720]) (by decide +kernel) ⟨closed719, closed720, trivial⟩
theorem closed721 : Closed state721 :=
  close (fr := [state722]) (by decide +kernel) ⟨closed722, trivial⟩
theorem closed723 : Closed state723 :=
  close (fr := [state724, state730, state731, state732]) (by decide +kernel) ⟨closed724, closed730, closed731, closed732, trivial⟩
theorem closed733 : Closed state733 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed734 : Closed state734 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed714 : Closed state714 :=
  close (fr := [state715, state716, state717, state718, state721, state723, state733, state734]) (by decide +kernel) ⟨closed715, closed716, closed717, closed718, closed721, closed723, closed733, closed734, trivial⟩
theorem closed735 : Closed state735 :=
  close (fr := [state736, state737, state738]) (by decide +kernel) ⟨closed736, closed737, closed738, trivial⟩
theorem closed711 : Closed state711 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed712 : Closed state712 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed702 : Closed state702 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed703 : Closed state703 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed704 : Closed state704 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed705 : Closed state705 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed706 : Closed state706 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed707 : Closed state707 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed708 : Closed state708 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed709 : Closed state709 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed701 : Closed state701 :=
  close (fr := [state702, state703, state704, state705, state706, state707, state708, state709]) (by decide +kernel) ⟨closed702, closed703, closed704, closed705, closed706, closed707, closed708, closed709, trivial⟩
theorem closed700 : Closed state700 :=
  close (fr := [state701]) (by decide +kernel) ⟨closed701, trivial⟩
theorem closed710 : Closed state710 :=
  close (fr := [state711, state712]) (by decide +kernel) ⟨closed711, closed712, trivial⟩
theorem closed713 : Closed state713 :=
  close (fr := [state714, state735]) (by decide +kernel) ⟨closed714, closed735, trivial⟩
theorem closed698 : Closed state698 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed697 : Closed state697 :=
  close (fr := [state698]) (by decide +kernel) ⟨closed698, trivial⟩
theorem closed696 : Closed state696 :=
  close (fr := [state697]) (by decide +kernel) ⟨closed697, trivial⟩
theorem closed693 : Closed state693 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed694 : Closed state694 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed692 : Closed state692 :=
  close (fr := [state693, state694]) (by decide +kernel) ⟨closed693, closed694, trivial⟩
theorem closed695 : Closed state695 :=
  close (fr := [state696]) (by decide +kernel) ⟨closed696, trivial⟩
theorem closed699 : Closed state699 :=
  close (fr := [state700, state710, state713]) (by decide +kernel) ⟨closed700, closed710, closed713, trivial⟩
theorem closed741 : Closed state741 :=
  close (fr := [state742, state749]) (by decide +kernel) ⟨closed742, closed749, trivial⟩
theorem closed750 : Closed state750 :=
  close (fr := [state751]) (by decide +kernel) ⟨closed751, trivial⟩
theorem closed755 : Closed state755 :=
  close (fr := [state756]) (by decide +kernel) ⟨closed756, trivial⟩
theorem closed757 : Closed state757 :=
  close (fr := [state758]) (by decide +kernel) ⟨closed758, trivial⟩
theorem closed759 : Closed state759 :=
  close (fr := [state760, state761, state762, state763, state764]) (by decide +kernel) ⟨closed760, closed761, closed762, closed763, closed764, trivial⟩
theorem closed689 : Closed state689 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed688 : Closed state688 :=
  close (fr := [state689]) (by decide +kernel) ⟨closed689, trivial⟩
theorem closed690 : Closed state690 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed684 : Closed state684 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed685 : Closed state685 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed686 : Closed state686 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed682 : Closed state682 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed683 : Closed state683 :=
  close (fr := [state684, state685, state686]) (by decide +kernel) ⟨closed684, closed685, closed686, trivial⟩
theorem closed687 : Closed state687 :=
  close (fr := [state688, state690]) (by decide +kernel) ⟨closed688, closed690, trivial⟩
theorem closed678 : Closed state678 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed677 : Closed state677 :=
  close (fr := [state678]) (by decide +kernel) ⟨closed678, trivial⟩
theorem closed679 : Closed state679 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed680 : Closed state680 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed675 : Closed state675 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed674 : Closed state674 :=
  close (fr := [state675]) (by decide +kernel) ⟨closed675, trivial⟩
theorem closed676 : Closed state676 :=
  close (fr := [state677, state679, state680]) (by decide +kernel) ⟨closed677, closed679, closed680, trivial⟩
theorem closed671 : Closed state671 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed668 : Closed state668 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed665 : Closed state665 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed666 : Closed state666 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed664 : Closed state664 :=
  close (fr := [state665, state666]) (by decide +kernel) ⟨closed665, closed666, trivial⟩
theorem closed662 : Closed state662 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed663 : Closed state663 :=
  close (fr := [state664]) (by decide +kernel) ⟨closed664, trivial⟩
theorem closed667 : Closed state667 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed661 : Closed state661 :=
  close (fr := [state662, state663, state667]) (by decide +kernel) ⟨closed662, closed663, closed667, trivial⟩
theorem closed660 : Closed state660 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed656 : Closed state656 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed657 : Closed state657 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed658 : Closed state658 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed655 : Closed state655 :=
  close (fr := [state656, state657, state658]) (by decide +kernel) ⟨closed656, closed657, closed658, trivial⟩
theorem closed659 : Closed state659 :=
  close (fr := [state660]) (by decide +kernel) ⟨closed660, trivial⟩
theorem closed654 : Closed state654 :=
  close (fr := [state655, state659, state661]) (by decide +kernel) ⟨closed655, closed659, closed661, trivial⟩
theorem closed669 : Closed state669 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed670 : Closed state670 :=
  close (fr := [state671]) (by decide +kernel) ⟨closed671, trivial⟩
theorem closed672 : Closed state672 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed673 : Closed state673 :=
  close (fr := [state674, state676]) (by decide +kernel) ⟨closed674, closed676, trivial⟩
theorem closed681 : Closed state681 :=
  close (fr := [state682, state683, state687]) (by decide +kernel) ⟨closed682, closed683, closed687, trivial⟩
theorem closed691 : Closed state691 :=
  close (fr := [state692, state695, state699, state741, state750, state755, state757, state759]) (by decide +kernel) ⟨closed692, closed695, closed699, closed741, closed750, closed755, closed757, closed759, trivial⟩
theorem closed652 : Closed state652 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed649 : Closed state649 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed644 : Closed state644 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed645 : Closed state645 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed646 : Closed state646 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed643 : Closed state643 :=
  close (fr := [state644, state645, state646]) (by decide +kernel) ⟨closed644, closed645, closed646, trivial⟩
theorem closed642 : Closed state642 :=
  close (fr := [state643]) (by decide +kernel) ⟨closed643, trivial⟩
theorem closed647 : Closed state647 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed648 : Closed state648 :=
  close (fr := [state649]) (by decide +kernel) ⟨closed649, trivial⟩
theorem closed650 : Closed state650 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed640 : Closed state640 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed637 : Closed state637 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed638 : Closed state638 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed639 : Closed state639 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed636 : Closed state636 :=
  close (fr := [state637, state638, state639]) (by decide +kernel) ⟨closed637, closed638, closed639, trivial⟩
theorem closed635 : Closed state635 :=
  close (fr := [state636]) (by decide +kernel) ⟨closed636, trivial⟩
theorem closed634 : Closed state634 :=
  close (fr := [state635, state640]) (by decide +kernel) ⟨closed635, closed640, trivial⟩
theorem closed641 : Closed state641 :=
  close (fr := [state642, state647, state648, state650]) (by decide +kernel) ⟨closed642, closed647, closed648, closed650, trivial⟩
theorem closed631 : Closed state631 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed632 : Closed state632 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed627 : Closed state627 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed628 : Closed state628 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed624 : Closed state624 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed625 : Closed state625 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed623 : Closed state623 :=
  close (fr := [state624, state625]) (by decide +kernel) ⟨closed624, closed625, trivial⟩
theorem closed626 : Closed state626 :=
  close (fr := [state627, state628]) (by decide +kernel) ⟨closed627, closed628, trivial⟩
theorem closed629 : Closed state629 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed618 : Closed state618 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed619 : Closed state619 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed620 : Closed state620 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed613 : Closed state613 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed612 : Closed state612 :=
  close (fr := [state613]) (by decide +kernel) ⟨closed613, trivial⟩
theorem closed614 : Closed state614 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed615 : Closed state615 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed616 : Closed state616 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed611 : Closed state611 :=
  close (fr := [state612, state614, state615, state616]) (by decide +kernel) ⟨closed612, closed614, closed615, closed616, trivial⟩
theorem closed617 : Closed state617 :=
  close (fr := [state618, state619, state620]) (by decide +kernel) ⟨closed618, closed619, closed620, trivial⟩
theorem closed610 : Closed state610 :=
  close (fr := [state611, state617]) (by decide +kernel) ⟨closed611, closed617, trivial⟩
theorem closed621 : Closed state621 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed622 : Closed state622 :=
  close (fr := [state623, state626, state629]) (by decide +kernel) ⟨closed623, closed626, closed629, trivial⟩
theorem closed608 : Closed state608 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed607 : Closed state607 :=
  close (fr := [state608]) (by decide +kernel) ⟨closed608, trivial⟩
theorem closed609 : Closed state609 :=
  close (fr := [state610, state621, state622]) (by decide +kernel) ⟨closed610, closed621, closed622, trivial⟩
theorem closed602 : Closed state602 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed600 : Closed state600 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed601 : Closed state601 :=
  close (fr := [state602]) (by decide +kernel) ⟨closed602, trivial⟩
theorem closed603 : Closed state603 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed604 : Closed state604 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed605 : Closed state605 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed597 : Closed state597 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed598 : Closed state598 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed596 : Closed state596 :=
  close (fr := [state597, state598]) (by decide +kernel) ⟨closed597, closed598, trivial⟩
theorem closed599 : Closed state599 :=
  close (fr := [state600, state601, state603, state604, state605]) (by decide +kernel) ⟨closed600, closed601, closed603, closed604, closed605, trivial⟩
theorem closed606 : Closed state606 :=
  close (fr := [state607, state609]) (by decide +kernel) ⟨closed607, closed609, trivial⟩
theorem closed630 : Closed state630 :=
  close (fr := [state631, state632]) (by decide +kernel) ⟨closed631, closed632, trivial⟩
theorem closed633 : Closed state633 :=
  close (fr := [state634, state641]) (by decide +kernel) ⟨closed634, closed641, trivial⟩
theorem closed591 : Closed state591 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed592 : Closed state592 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed593 : Closed state593 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed594 : Closed state594 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed590 : Closed state590 :=
  close (fr := [state591, state592, state593, state594]) (by decide +kernel) ⟨closed591, closed592, closed593, closed594, trivial⟩
theorem closed589 : Closed state589 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed588 : Closed state588 :=
  close (fr := [state589]) (by decide +kernel) ⟨closed589, trivial⟩
theorem closed581 : Closed state581 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed582 : Closed state582 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed583 : Closed state583 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed584 : Closed state584 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed585 : Closed state585 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed580 : Closed state580 :=
  close (fr := [state581, state582, state583, state584, state585]) (by decide +kernel) ⟨closed581, closed582, closed583, closed584, closed585, trivial⟩
theorem closed586 : Closed state586 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed587 : Closed state587 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed579 : Closed state579 :=
  close (fr := [state580, state586, state587, state588]) (by decide +kernel) ⟨closed580, closed586, closed587, closed588, trivial⟩
theorem closed595 : Closed state595 :=
  close (fr := [state596, state599, state606, state630, state633]) (by decide +kernel) ⟨closed596, closed599, closed606, closed630, closed633, trivial⟩
theorem closed574 : Closed state574 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed573 : Closed state573 :=
  close (fr := [state574]) (by decide +kernel) ⟨closed574, trivial⟩
theorem closed572 : Closed state572 :=
  close (fr := [state573]) (by decide +kernel) ⟨closed573, trivial⟩
theorem closed575 : Closed state575 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed576 : Closed state576 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed571 : Closed state571 :=
  close (fr := [state572, state575, state576]) (by decide +kernel) ⟨closed572, closed575, closed576, trivial⟩
theorem closed569 : Closed state569 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed568 : Closed state568 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed567 : Closed state567 :=
  close (fr := [state568]) (by decide +kernel) ⟨closed568, trivial⟩
theorem closed563 : Closed state563 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed564 : Closed state564 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed565 : Closed state565 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed562 : Closed state562 :=
  close (fr := [state563, state564, state565]) (by decide +kernel) ⟨closed563, closed564, closed565, trivial⟩
theorem closed566 : Closed state566 :=
  close (fr := [state567]) (by decide +kernel) ⟨closed567, trivial⟩
theorem closed570 : Closed state570 :=
  close (fr := [state571]) (by decide +kernel) ⟨closed571, trivial⟩
theorem closed577 : Closed state577 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed578 : Closed state578 :=
  close (fr := [state579, state590, state595]) (by decide +kernel) ⟨closed579, closed590, closed595, trivial⟩
theorem closed651 : Closed state651 :=
  close (fr := [state652]) (by decide +kernel) ⟨closed652, trivial⟩
theorem closed558 : Closed state558 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed556 : Closed state556 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed557 : Closed state557 :=
  close (fr := [state558]) (by decide +kernel) ⟨closed558, trivial⟩
theorem closed559 : Closed state559 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed560 : Closed state560 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed552 : Closed state552 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed553 : Closed state553 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed551 : Closed state551 :=
  close (fr := [state552, state553]) (by decide +kernel) ⟨closed552, closed553, trivial⟩
theorem closed554 : Closed state554 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed555 : Closed state555 :=
  close (fr := [state556, state557, state559, state560]) (by decide +kernel) ⟨closed556, closed557, closed559, closed560, trivial⟩
theorem closed547 : Closed state547 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed546 : Closed state546 :=
  close (fr := [state547]) (by decide +kernel) ⟨closed547, trivial⟩
theorem closed548 : Closed state548 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed549 : Closed state549 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed529 : Closed state529 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed516 : Closed state516 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed517 : Closed state517 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed509 : Closed state509 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed508 : Closed state508 :=
  close (fr := [state509]) (by decide +kernel) ⟨closed509, trivial⟩
theorem closed510 : Closed state510 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed511 : Closed state511 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed512 : Closed state512 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed506 : Closed state506 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed502 : Closed state502 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed500 : Closed state500 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed499 : Closed state499 :=
  close (fr := [state500]) (by decide +kernel) ⟨closed500, trivial⟩
theorem closed501 : Closed state501 :=
  close (fr := [state502]) (by decide +kernel) ⟨closed502, trivial⟩
theorem closed503 : Closed state503 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed504 : Closed state504 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed498 : Closed state498 :=
  close (fr := [state499, state501, state503, state504]) (by decide +kernel) ⟨closed499, closed501, closed503, closed504, trivial⟩
theorem closed505 : Closed state505 :=
  close (fr := [state506]) (by decide +kernel) ⟨closed506, trivial⟩
theorem closed507 : Closed state507 :=
  close (fr := [state508, state510, state511, state512]) (by decide +kernel) ⟨closed508, closed510, closed511, closed512, trivial⟩
theorem closed513 : Closed state513 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed514 : Closed state514 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed515 : Closed state515 :=
  close (fr := [state516, state517]) (by decide +kernel) ⟨closed516, closed517, trivial⟩
theorem closed518 : Closed state518 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed519 : Closed state519 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed520 : Closed state520 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed521 : Closed state521 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed489 : Closed state489 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed490 : Closed state490 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed487 : Closed state487 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed488 : Closed state488 :=
  close (fr := [state489, state490]) (by decide +kernel) ⟨closed489, closed490, trivial⟩
theorem closed491 : Closed state491 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed486 : Closed state486 :=
  close (fr := [state487, state488, state491]) (by decide +kernel) ⟨closed487, closed488, closed491, trivial⟩
theorem closed481 : Closed state481 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed471 : Closed state471 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed472 : Closed state472 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed473 : Closed state473 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed474 : Closed state474 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed475 : Closed state475 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed476 : Closed state476 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed477 : Closed state477 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed478 : Closed state478 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed468 : Closed state468 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed469 : Closed state469 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed470 : Closed state470 :=
  close (fr := [state471, state472, state473, state474, state475, state476, state477, state478]) (by decide +kernel) ⟨closed471, closed472, closed473, closed474, closed475, closed476, closed477, closed478, trivial⟩
theorem closed479 : Closed state479 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed467 : Closed state467 :=
  close (fr := [state468, state469, state470, state479]) (by decide +kernel) ⟨closed468, closed469, closed470, closed479, trivial⟩
theorem closed480 : Closed state480 :=
  close (fr := [state481]) (by decide +kernel) ⟨closed481, trivial⟩
theorem closed482 : Closed state482 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed483 : Closed state483 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed484 : Closed state484 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed466 : Closed state466 :=
  close (fr := [state467, state480, state482, state483, state484]) (by decide +kernel) ⟨closed467, closed480, closed482, closed483, closed484, trivial⟩
theorem closed461 : Closed state461 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed462 : Closed state462 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed463 : Closed state463 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed464 : Closed state464 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed465 : Closed state465 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed460 : Closed state460 :=
  close (fr := [state461, state462, state463, state464, state465]) (by decide +kernel) ⟨closed461, closed462, closed463, closed464, closed465, trivial⟩
theorem closed485 : Closed state485 :=
  close (fr := [state486]) (by decide +kernel) ⟨closed486, trivial⟩
theorem closed492 : Closed state492 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed493 : Closed state493 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed494 : Closed state494 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed455 : Closed state455 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed456 : Closed state456 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed457 : Closed state457 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed454 : Closed state454 :=
  close (fr := [state455, state456, state457]) (by decide +kernel) ⟨closed455, closed456, closed457, trivial⟩
theorem closed448 : Closed state448 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed449 : Closed state449 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed450 : Closed state450 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed451 : Closed state451 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed447 : Closed state447 :=
  close (fr := [state448, state449, state450, state451]) (by decide +kernel) ⟨closed448, closed449, closed450, closed451, trivial⟩
theorem closed452 : Closed state452 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed453 : Closed state453 :=
  close (fr := [state454]) (by decide +kernel) ⟨closed454, trivial⟩
theorem closed443 : Closed state443 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed444 : Closed state444 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed445 : Closed state445 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed440 : Closed state440 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed439 : Closed state439 :=
  close (fr := [state440]) (by decide +kernel) ⟨closed440, trivial⟩
theorem closed441 : Closed state441 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed442 : Closed state442 :=
  close (fr := [state443, state444, state445]) (by decide +kernel) ⟨closed443, closed444, closed445, trivial⟩
theorem closed429 : Closed state429 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed430 : Closed state430 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed427 : Closed state427 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed415 : Closed state415 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed416 : Closed state416 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed417 : Closed state417 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed418 : Closed state418 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed419 : Closed state419 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed420 : Closed state420 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed421 : Closed state421 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed422 : Closed state422 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed423 : Closed state423 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed424 : Closed state424 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed425 : Closed state425 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed406 : Closed state406 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed407 : Closed state407 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed408 : Closed state408 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed409 : Closed state409 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed410 : Closed state410 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed411 : Closed state411 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed412 : Closed state412 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed398 : Closed state398 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed399 : Closed state399 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed400 : Closed state400 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed401 : Closed state401 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed402 : Closed state402 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed403 : Closed state403 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed404 : Closed state404 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed384 : Closed state384 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed385 : Closed state385 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed386 : Closed state386 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed387 : Closed state387 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed388 : Closed state388 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed389 : Closed state389 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed390 : Closed state390 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed391 : Closed state391 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed392 : Closed state392 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed375 : Closed state375 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed376 : Closed state376 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed377 : Closed state377 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed378 : Closed state378 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed379 : Closed state379 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed380 : Closed state380 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed381 : Closed state381 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed382 : Closed state382 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed374 : Closed state374 :=
  close (fr := [state375, state376, state377, state378, state379, state380, state381, state382]) (by decide +kernel) ⟨closed375, closed376, closed377, closed378, closed379, closed380, closed381, closed382, trivial⟩
theorem closed383 : Closed state383 :=
  close (fr := [state384, state385, state386, state387, state388, state389, state390, state391, state392]) (by decide +kernel) ⟨closed384, closed385, closed386, closed387, closed388, closed389, closed390, closed391, closed392, trivial⟩
theorem closed373 : Closed state373 :=
  close (fr := [state374, state383]) (by decide +kernel) ⟨closed374, closed383, trivial⟩
theorem closed393 : Closed state393 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed394 : Closed state394 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed395 : Closed state395 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed396 : Closed state396 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed372 : Closed state372 :=
  close (fr := [state373, state393, state394, state395, state396]) (by decide +kernel) ⟨closed373, closed393, closed394, closed395, closed396, trivial⟩
theorem closed397 : Closed state397 :=
  close (fr := [state398, state399, state400, state401, state402, state403, state404]) (by decide +kernel) ⟨closed398, closed399, closed400, closed401, closed402, closed403, closed404, trivial⟩
theorem closed405 : Closed state405 :=
  close (fr := [state406, state407, state408, state409, state410, state411, state412]) (by decide +kernel) ⟨closed406, closed407, closed408, closed409, closed410, closed411, closed412, trivial⟩
theorem closed413 : Closed state413 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed414 : Closed state414 :=
  close (fr := [state415, state416, state417, state418, state419, state420, state421, state422, state423, state424, state425]) (by decide +kernel) ⟨closed415, closed416, closed417, closed418, closed419, closed420, closed421, closed422, closed423, closed424, closed425, trivial⟩
theorem closed426 : Closed state426 :=
  close (fr := [state427]) (by decide +kernel) ⟨closed427, trivial⟩
theorem closed363 : Closed state363 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed353 : Closed state353 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed347 : Closed state347 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed348 : Closed state348 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed349 : Closed state349 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed350 : Closed state350 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed351 : Closed state351 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed352 : Closed state352 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed346 : Closed state346 :=
  close (fr := [state347, state348, state349, state350, state351, state352]) (by decide +kernel) ⟨closed347, closed348, closed349, closed350, closed351, closed352, trivial⟩
theorem closed354 : Closed state354 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed355 : Closed state355 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed356 : Closed state356 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed357 : Closed state357 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed358 : Closed state358 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed359 : Closed state359 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed345 : Closed state345 :=
  close (fr := [state346, state353, state354, state355, state356, state357, state358, state359]) (by decide +kernel) ⟨closed346, closed353, closed354, closed355, closed356, closed357, closed358, closed359, trivial⟩
theorem closed360 : Closed state360 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed361 : Closed state361 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed362 : Closed state362 :=
  close (fr := [state363]) (by decide +kernel) ⟨closed363, trivial⟩
theorem closed364 : Closed state364 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed365 : Closed state365 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed366 : Closed state366 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed367 : Closed state367 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed368 : Closed state368 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed369 : Closed state369 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed370 : Closed state370 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed338 : Closed state338 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed339 : Closed state339 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed340 : Closed state340 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed341 : Closed state341 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed337 : Closed state337 :=
  close (fr := [state338, state339, state340, state341]) (by decide +kernel) ⟨closed338, closed339, closed340, closed341, trivial⟩
theorem closed342 : Closed state342 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed343 : Closed state343 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed336 : Closed state336 :=
  close (fr := [state337, state342, state343]) (by decide +kernel) ⟨closed337, closed342, closed343, trivial⟩
theorem closed332 : Closed state332 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed333 : Closed state333 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed334 : Closed state334 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed331 : Closed state331 :=
  close (fr := [state332, state333, state334]) (by decide +kernel) ⟨closed332, closed333, closed334, trivial⟩
theorem closed330 : Closed state330 :=
  close (fr := [state331]) (by decide +kernel) ⟨closed331, trivial⟩
theorem closed335 : Closed state335 :=
  close (fr := [state336]) (by decide +kernel) ⟨closed336, trivial⟩
theorem closed344 : Closed state344 :=
  close (fr := [state345, state360, state361, state362, state364, state365, state366, state367, state368, state369, state370]) (by decide +kernel) ⟨closed345, closed360, closed361, closed362, closed364, closed365, closed366, closed367, closed368, closed369, closed370, trivial⟩
theorem closed371 : Closed state371 :=
  close (fr := [state372, state397, state405, state413, state414, state426]) (by decide +kernel) ⟨closed372, closed397, closed405, closed413, closed414, closed426, trivial⟩
theorem closed428 : Closed state428 :=
  close (fr := [state429, state430]) (by decide +kernel) ⟨closed429, closed430, trivial⟩
theorem closed321 : Closed state321 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed322 : Closed state322 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed323 : Closed state323 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed324 : Closed state324 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed325 : Closed state325 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed326 : Closed state326 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed327 : Closed state327 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed328 : Closed state328 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed329 : Closed state329 :=
  close (fr := [state330, state335, state344, state371, state428]) (by decide +kernel) ⟨closed330, closed335, closed344, closed371, closed428, trivial⟩
theorem closed431 : Closed state431 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed432 : Closed state432 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed433 : Closed state433 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed434 : Closed state434 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed435 : Closed state435 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed436 : Closed state436 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed437 : Closed state437 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed438 : Closed state438 :=
  close (fr := [state439, state441, state442]) (by decide +kernel) ⟨closed439, closed441, closed442, trivial⟩
theorem closed446 : Closed state446 :=
  close (fr := [state447, state452, state453]) (by decide +kernel) ⟨closed447, closed452, closed453, trivial⟩
theorem closed458 : Closed state458 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed459 : Closed state459 :=
  close (fr := [state460, state466, state485, state492, state493, state494]) (by decide +kernel) ⟨closed460, closed466, closed485, closed492, closed493, closed494, trivial⟩
theorem closed495 : Closed state495 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed496 : Closed state496 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed497 : Closed state497 :=
  close (fr := [state498, state505, state507, state513, state514, state515, state518, state519, state520, state521]) (by decide +kernel) ⟨closed498, closed505, closed507, closed513, closed514, closed515, closed518, closed519, closed520, closed521, trivial⟩
theorem closed522 : Closed state522 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed523 : Closed state523 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed524 : Closed state524 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed525 : Closed state525 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed526 : Closed state526 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed527 : Closed state527 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed528 : Closed state528 :=
  close (fr := [state529]) (by decide +kernel) ⟨closed529, trivial⟩
theorem closed530 : Closed state530 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed531 : Closed state531 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed532 : Closed state532 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed533 : Closed state533 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed534 : Closed state534 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed535 : Closed state535 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed536 : Closed state536 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed537 : Closed state537 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed538 : Closed state538 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed305 : Closed state305 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed306 : Closed state306 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed307 : Closed state307 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed308 : Closed state308 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed309 : Closed state309 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed298 : Closed state298 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed299 : Closed state299 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed300 : Closed state300 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed301 : Closed state301 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed302 : Closed state302 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed297 : Closed state297 :=
  close (fr := [state298, state299, state300, state301, state302]) (by decide +kernel) ⟨closed298, closed299, closed300, closed301, closed302, trivial⟩
theorem closed303 : Closed state303 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed304 : Closed state304 :=
  close (fr := [state305, state306, state307, state308, state309]) (by decide +kernel) ⟨closed305, closed306, closed307, closed308, closed309, trivial⟩
theorem closed310 : Closed state310 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed311 : Closed state311 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed312 : Closed state312 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed313 : Closed state313 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed314 : Closed state314 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed315 : Closed state315 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed316 : Closed state316 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed317 : Closed state317 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed290 : Closed state290 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed291 : Closed state291 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed292 : Closed state292 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed293 : Closed state293 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed294 : Closed state294 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed295 : Closed state295 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed289 : Closed state289 :=
  close (fr := [state290, state291, state292, state293, state294, state295]) (by decide +kernel) ⟨closed290, closed291, closed292, closed293, closed294, closed295, trivial⟩
theorem closed296 : Closed state296 :=
  close (fr := [state297, state303, state304, state310, state311, state312, state313, state314, state315, state316, state317]) (by decide +kernel) ⟨closed297, closed303, closed304, closed310, closed311, closed312, closed313, closed314, closed315, closed316, closed317, trivial⟩
theorem closed318 : Closed state318 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed319 : Closed state319 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed320 : Closed state320 :=
  close (fr := [state321, state322, state323, state324, state325, state326, state327, state328, state329, state431, state432, state433, state434, state435, state436, state437, state438, state446, state458, state459, state495, state496, state497, state522, state523, state524, state525, state526, state527, state528, state530, state531, state532, state533, state534, state535, state536, state537, state538]) (by decide +kernel) ⟨closed321, closed322, closed323, closed324, closed325, closed326, closed327, closed328, closed329, closed431, closed432, closed433, closed434, closed435, closed436, closed437, closed438, closed446, closed458, closed459, closed495, closed496, closed497, closed522, closed523, closed524, closed525, closed526, closed527, closed528, closed530, closed531, closed532, closed533, closed534, closed535, closed536, closed537, closed538, trivial⟩
theorem closed539 : Closed state539 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed540 : Closed state540 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed541 : Closed state541 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed542 : Closed state542 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed543 : Closed state543 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed544 : Closed state544 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed545 : Closed state545 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed288 : Closed state288 :=
  close (fr := [state289, state296, state318, state319, state320, state539, state540, state541, state542, state543, state544, state545]) (by decide +kernel) ⟨closed289, closed296, closed318, closed319, closed320, closed539, closed540, closed541, closed542, closed543, closed544, closed545, trivial⟩
theorem closed550 : Closed state550 :=
  close (fr := [state551, state554, state555]) (by decide +kernel) ⟨closed551, closed554, closed555, trivial⟩
theorem closed561 : Closed state561 :=
  close (fr := [state562, state566, state569, state570, state577, state578, state651]) (by decide +kernel) ⟨closed562, closed566, closed569, closed570, closed577, closed578, closed651, trivial⟩
theorem closed282 : Closed state282 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed280 : Closed state280 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed279 : Closed state279 :=
  close (fr := [state280]) (by decide +kernel) ⟨closed280, trivial⟩
theorem closed281 : Closed state281 :=
  close (fr := [state282]) (by decide +kernel) ⟨closed282, trivial⟩
theorem closed278 : Closed state278 :=
  close (fr := [state279, state281]) (by decide +kernel) ⟨closed279, closed281, trivial⟩
theorem closed277 : Closed state277 :=
  close (fr := [state278]) (by decide +kernel) ⟨closed278, trivial⟩
theorem closed273 : Closed state273 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed274 : Closed state274 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed275 : Closed state275 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed272 : Closed state272 :=
  close (fr := [state273, state274, state275]) (by decide +kernel) ⟨closed273, closed274, closed275, trivial⟩
theorem closed271 : Closed state271 :=
  close (fr := [state272]) (by decide +kernel) ⟨closed272, trivial⟩
theorem closed269 : Closed state269 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed268 : Closed state268 :=
  close (fr := [state269]) (by decide +kernel) ⟨closed269, trivial⟩
theorem closed266 : Closed state266 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed263 : Closed state263 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed260 : Closed state260 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed261 : Closed state261 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed259 : Closed state259 :=
  close (fr := [state260, state261]) (by decide +kernel) ⟨closed260, closed261, trivial⟩
theorem closed262 : Closed state262 :=
  close (fr := [state263]) (by decide +kernel) ⟨closed263, trivial⟩
theorem closed264 : Closed state264 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed257 : Closed state257 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed258 : Closed state258 :=
  close (fr := [state259, state262, state264]) (by decide +kernel) ⟨closed259, closed262, closed264, trivial⟩
theorem closed265 : Closed state265 :=
  close (fr := [state266]) (by decide +kernel) ⟨closed266, trivial⟩
theorem closed267 : Closed state267 :=
  close (fr := [state268]) (by decide +kernel) ⟨closed268, trivial⟩
theorem closed270 : Closed state270 :=
  close (fr := [state271]) (by decide +kernel) ⟨closed271, trivial⟩
theorem closed276 : Closed state276 :=
  close (fr := [state277]) (by decide +kernel) ⟨closed277, trivial⟩
theorem closed255 : Closed state255 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed253 : Closed state253 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed254 : Closed state254 :=
  close (fr := [state255]) (by decide +kernel) ⟨closed255, trivial⟩
theorem closed252 : Closed state252 :=
  close (fr := [state253, state254]) (by decide +kernel) ⟨closed253, closed254, trivial⟩
theorem closed256 : Closed state256 :=
  close (fr := [state257, state258, state265, state267, state270, state276]) (by decide +kernel) ⟨closed257, closed258, closed265, closed267, closed270, closed276, trivial⟩
theorem closed250 : Closed state250 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed249 : Closed state249 :=
  close (fr := [state250]) (by decide +kernel) ⟨closed250, trivial⟩
theorem closed246 : Closed state246 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed247 : Closed state247 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed244 : Closed state244 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed243 : Closed state243 :=
  close (fr := [state244]) (by decide +kernel) ⟨closed244, trivial⟩
theorem closed245 : Closed state245 :=
  close (fr := [state246, state247]) (by decide +kernel) ⟨closed246, closed247, trivial⟩
theorem closed235 : Closed state235 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed236 : Closed state236 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed237 : Closed state237 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed238 : Closed state238 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed239 : Closed state239 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed233 : Closed state233 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed232 : Closed state232 :=
  close (fr := [state233]) (by decide +kernel) ⟨closed233, trivial⟩
theorem closed231 : Closed state231 :=
  close (fr := [state232]) (by decide +kernel) ⟨closed232, trivial⟩
theorem closed234 : Closed state234 :=
  close (fr := [state235, state236, state237, state238, state239]) (by decide +kernel) ⟨closed235, closed236, closed237, closed238, closed239, trivial⟩
theorem closed240 : Closed state240 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed241 : Closed state241 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed230 : Closed state230 :=
  close (fr := [state231, state234, state240, state241]) (by decide +kernel) ⟨closed231, closed234, closed240, closed241, trivial⟩
theorem closed242 : Closed state242 :=
  close (fr := [state243, state245]) (by decide +kernel) ⟨closed243, closed245, trivial⟩
theorem closed224 : Closed state224 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed223 : Closed state223 :=
  close (fr := [state224]) (by decide +kernel) ⟨closed224, trivial⟩
theorem closed222 : Closed state222 :=
  close (fr := [state223]) (by decide +kernel) ⟨closed223, trivial⟩
theorem closed225 : Closed state225 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed226 : Closed state226 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed227 : Closed state227 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed228 : Closed state228 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed229 : Closed state229 :=
  close (fr := [state230, state242]) (by decide +kernel) ⟨closed230, closed242, trivial⟩
theorem closed248 : Closed state248 :=
  close (fr := [state249]) (by decide +kernel) ⟨closed249, trivial⟩
theorem closed251 : Closed state251 :=
  close (fr := [state252, state256]) (by decide +kernel) ⟨closed252, closed256, trivial⟩
theorem closed283 : Closed state283 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed284 : Closed state284 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed285 : Closed state285 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed217 : Closed state217 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed218 : Closed state218 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed213 : Closed state213 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed214 : Closed state214 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed215 : Closed state215 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed211 : Closed state211 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed212 : Closed state212 :=
  close (fr := [state213, state214, state215]) (by decide +kernel) ⟨closed213, closed214, closed215, trivial⟩
theorem closed209 : Closed state209 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed210 : Closed state210 :=
  close (fr := [state211, state212]) (by decide +kernel) ⟨closed211, closed212, trivial⟩
theorem closed204 : Closed state204 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed205 : Closed state205 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed206 : Closed state206 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed207 : Closed state207 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed208 : Closed state208 :=
  close (fr := [state209, state210]) (by decide +kernel) ⟨closed209, closed210, trivial⟩
theorem closed216 : Closed state216 :=
  close (fr := [state217, state218]) (by decide +kernel) ⟨closed217, closed218, trivial⟩
theorem closed201 : Closed state201 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed200 : Closed state200 :=
  close (fr := [state201]) (by decide +kernel) ⟨closed201, trivial⟩
theorem closed202 : Closed state202 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed203 : Closed state203 :=
  close (fr := [state204, state205, state206, state207, state208, state216]) (by decide +kernel) ⟨closed204, closed205, closed206, closed207, closed208, closed216, trivial⟩
theorem closed199 : Closed state199 :=
  close (fr := [state200, state202, state203]) (by decide +kernel) ⟨closed200, closed202, closed203, trivial⟩
theorem closed197 : Closed state197 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed195 : Closed state195 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed194 : Closed state194 :=
  close (fr := [state195]) (by decide +kernel) ⟨closed195, trivial⟩
theorem closed196 : Closed state196 :=
  close (fr := [state197]) (by decide +kernel) ⟨closed197, trivial⟩
theorem closed198 : Closed state198 :=
  close (fr := [state199]) (by decide +kernel) ⟨closed199, trivial⟩
theorem closed219 : Closed state219 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed220 : Closed state220 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed192 : Closed state192 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed189 : Closed state189 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed188 : Closed state188 :=
  close (fr := [state189]) (by decide +kernel) ⟨closed189, trivial⟩
theorem closed190 : Closed state190 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed187 : Closed state187 :=
  close (fr := [state188, state190]) (by decide +kernel) ⟨closed188, closed190, trivial⟩
theorem closed191 : Closed state191 :=
  close (fr := [state192]) (by decide +kernel) ⟨closed192, trivial⟩
theorem closed193 : Closed state193 :=
  close (fr := [state194, state196, state198, state219, state220]) (by decide +kernel) ⟨closed194, closed196, closed198, closed219, closed220, trivial⟩
theorem closed180 : Closed state180 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed178 : Closed state178 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed176 : Closed state176 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed177 : Closed state177 :=
  close (fr := [state178]) (by decide +kernel) ⟨closed178, trivial⟩
theorem closed173 : Closed state173 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed174 : Closed state174 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed175 : Closed state175 :=
  close (fr := [state176, state177]) (by decide +kernel) ⟨closed176, closed177, trivial⟩
theorem closed179 : Closed state179 :=
  close (fr := [state180]) (by decide +kernel) ⟨closed180, trivial⟩
theorem closed181 : Closed state181 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed182 : Closed state182 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed183 : Closed state183 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed184 : Closed state184 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed171 : Closed state171 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed172 : Closed state172 :=
  close (fr := [state173, state174, state175, state179, state181, state182, state183, state184]) (by decide +kernel) ⟨closed173, closed174, closed175, closed179, closed181, closed182, closed183, closed184, trivial⟩
theorem closed185 : Closed state185 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed170 : Closed state170 :=
  close (fr := [state171, state172, state185]) (by decide +kernel) ⟨closed171, closed172, closed185, trivial⟩
theorem closed186 : Closed state186 :=
  close (fr := [state187, state191, state193]) (by decide +kernel) ⟨closed187, closed191, closed193, trivial⟩
theorem closed221 : Closed state221 :=
  close (fr := [state222, state225, state226, state227, state228, state229, state248, state251, state283, state284, state285]) (by decide +kernel) ⟨closed222, closed225, closed226, closed227, closed228, closed229, closed248, closed251, closed283, closed284, closed285, trivial⟩
theorem closed167 : Closed state167 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed165 : Closed state165 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed163 : Closed state163 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed160 : Closed state160 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed161 : Closed state161 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed162 : Closed state162 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed155 : Closed state155 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed156 : Closed state156 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed157 : Closed state157 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed150 : Closed state150 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed151 : Closed state151 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed152 : Closed state152 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed153 : Closed state153 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed147 : Closed state147 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed145 : Closed state145 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed146 : Closed state146 :=
  close (fr := [state147]) (by decide +kernel) ⟨closed147, trivial⟩
theorem closed148 : Closed state148 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed149 : Closed state149 :=
  close (fr := [state150, state151, state152, state153]) (by decide +kernel) ⟨closed150, closed151, closed152, closed153, trivial⟩
theorem closed143 : Closed state143 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed138 : Closed state138 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed137 : Closed state137 :=
  close (fr := [state138]) (by decide +kernel) ⟨closed138, trivial⟩
theorem closed136 : Closed state136 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed139 : Closed state139 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed140 : Closed state140 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed141 : Closed state141 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed135 : Closed state135 :=
  close (fr := [state136, state137, state139, state140, state141]) (by decide +kernel) ⟨closed136, closed137, closed139, closed140, closed141, trivial⟩
theorem closed133 : Closed state133 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed134 : Closed state134 :=
  close (fr := [state135]) (by decide +kernel) ⟨closed135, trivial⟩
theorem closed129 : Closed state129 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed127 : Closed state127 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed126 : Closed state126 :=
  close (fr := [state127]) (by decide +kernel) ⟨closed127, trivial⟩
theorem closed125 : Closed state125 :=
  close (fr := [state126]) (by decide +kernel) ⟨closed126, trivial⟩
theorem closed124 : Closed state124 :=
  close (fr := [state125]) (by decide +kernel) ⟨closed125, trivial⟩
theorem closed128 : Closed state128 :=
  close (fr := [state129]) (by decide +kernel) ⟨closed129, trivial⟩
theorem closed130 : Closed state130 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed131 : Closed state131 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed106 : Closed state106 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed105 : Closed state105 :=
  close (fr := [state106]) (by decide +kernel) ⟨closed106, trivial⟩
theorem closed104 : Closed state104 :=
  close (fr := [state105]) (by decide +kernel) ⟨closed105, trivial⟩
theorem closed107 : Closed state107 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed103 : Closed state103 :=
  close (fr := [state104, state107]) (by decide +kernel) ⟨closed104, closed107, trivial⟩
theorem closed102 : Closed state102 :=
  close (fr := [state103]) (by decide +kernel) ⟨closed103, trivial⟩
theorem closed108 : Closed state108 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed109 : Closed state109 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed110 : Closed state110 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed111 : Closed state111 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed112 : Closed state112 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed113 : Closed state113 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed114 : Closed state114 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed115 : Closed state115 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed116 : Closed state116 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed117 : Closed state117 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed101 : Closed state101 :=
  close (fr := [state102, state108, state109, state110, state111, state112, state113, state114, state115, state116, state117]) (by decide +kernel) ⟨closed102, closed108, closed109, closed110, closed111, closed112, closed113, closed114, closed115, closed116, closed117, trivial⟩
theorem closed118 : Closed state118 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed119 : Closed state119 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed120 : Closed state120 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed121 : Closed state121 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed99 : Closed state99 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed100 : Closed state100 :=
  close (fr := [state101, state118, state119, state120, state121]) (by decide +kernel) ⟨closed101, closed118, closed119, closed120, closed121, trivial⟩
theorem closed122 : Closed state122 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed97 : Closed state97 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed96 : Closed state96 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed95 : Closed state95 :=
  close (fr := [state96, state97]) (by decide +kernel) ⟨closed96, closed97, trivial⟩
theorem closed98 : Closed state98 :=
  close (fr := [state99, state100, state122]) (by decide +kernel) ⟨closed99, closed100, closed122, trivial⟩
theorem closed123 : Closed state123 :=
  close (fr := [state124, state128, state130, state131]) (by decide +kernel) ⟨closed124, closed128, closed130, closed131, trivial⟩
theorem closed132 : Closed state132 :=
  close (fr := [state133, state134]) (by decide +kernel) ⟨closed133, closed134, trivial⟩
theorem closed90 : Closed state90 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed89 : Closed state89 :=
  close (fr := [state90]) (by decide +kernel) ⟨closed90, trivial⟩
theorem closed91 : Closed state91 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed92 : Closed state92 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed93 : Closed state93 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed87 : Closed state87 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed88 : Closed state88 :=
  close (fr := [state89, state91, state92, state93]) (by decide +kernel) ⟨closed89, closed91, closed92, closed93, trivial⟩
theorem closed85 : Closed state85 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed84 : Closed state84 :=
  close (fr := [state85]) (by decide +kernel) ⟨closed85, trivial⟩
theorem closed83 : Closed state83 :=
  close (fr := [state84]) (by decide +kernel) ⟨closed84, trivial⟩
theorem closed79 : Closed state79 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed80 : Closed state80 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed78 : Closed state78 :=
  close (fr := [state79, state80]) (by decide +kernel) ⟨closed79, closed80, trivial⟩
theorem closed81 : Closed state81 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed82 : Closed state82 :=
  close (fr := [state83]) (by decide +kernel) ⟨closed83, trivial⟩
theorem closed86 : Closed state86 :=
  close (fr := [state87, state88]) (by decide +kernel) ⟨closed87, closed88, trivial⟩
theorem closed94 : Closed state94 :=
  close (fr := [state95, state98, state123, state132]) (by decide +kernel) ⟨closed95, closed98, closed123, closed132, trivial⟩
theorem closed142 : Closed state142 :=
  close (fr := [state143]) (by decide +kernel) ⟨closed143, trivial⟩
theorem closed144 : Closed state144 :=
  close (fr := [state145, state146, state148, state149]) (by decide +kernel) ⟨closed145, closed146, closed148, closed149, trivial⟩
theorem closed154 : Closed state154 :=
  close (fr := [state155, state156, state157]) (by decide +kernel) ⟨closed155, closed156, closed157, trivial⟩
theorem closed158 : Closed state158 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed159 : Closed state159 :=
  close (fr := [state160, state161, state162]) (by decide +kernel) ⟨closed160, closed161, closed162, trivial⟩
theorem closed75 : Closed state75 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed76 : Closed state76 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed74 : Closed state74 :=
  close (fr := [state75, state76]) (by decide +kernel) ⟨closed75, closed76, trivial⟩
theorem closed71 : Closed state71 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed69 : Closed state69 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed68 : Closed state68 :=
  close (fr := [state69]) (by decide +kernel) ⟨closed69, trivial⟩
theorem closed70 : Closed state70 :=
  close (fr := [state71]) (by decide +kernel) ⟨closed71, trivial⟩
theorem closed72 : Closed state72 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed65 : Closed state65 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed64 : Closed state64 :=
  close (fr := [state65]) (by decide +kernel) ⟨closed65, trivial⟩
theorem closed66 : Closed state66 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed67 : Closed state67 :=
  close (fr := [state68, state70, state72]) (by decide +kernel) ⟨closed68, closed70, closed72, trivial⟩
theorem closed62 : Closed state62 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed63 : Closed state63 :=
  close (fr := [state64, state66, state67]) (by decide +kernel) ⟨closed64, closed66, closed67, trivial⟩
theorem closed73 : Closed state73 :=
  close (fr := [state74]) (by decide +kernel) ⟨closed74, trivial⟩
theorem closed77 : Closed state77 :=
  close (fr := [state78, state81, state82, state86, state94, state142, state144, state154, state158, state159]) (by decide +kernel) ⟨closed78, closed81, closed82, closed86, closed94, closed142, closed144, closed154, closed158, closed159, trivial⟩
theorem closed164 : Closed state164 :=
  close (fr := [state165]) (by decide +kernel) ⟨closed165, trivial⟩
theorem closed166 : Closed state166 :=
  close (fr := [state167]) (by decide +kernel) ⟨closed167, trivial⟩
theorem closed168 : Closed state168 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed57 : Closed state57 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed53 : Closed state53 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed54 : Closed state54 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed55 : Closed state55 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed56 : Closed state56 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed48 : Closed state48 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed47 : Closed state47 :=
  close (fr := [state48]) (by decide +kernel) ⟨closed48, trivial⟩
theorem closed49 : Closed state49 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed50 : Closed state50 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed46 : Closed state46 :=
  close (fr := [state47, state49, state50]) (by decide +kernel) ⟨closed47, closed49, closed50, trivial⟩
theorem closed51 : Closed state51 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed52 : Closed state52 :=
  close (fr := [state53, state54, state55, state56]) (by decide +kernel) ⟨closed53, closed54, closed55, closed56, trivial⟩
theorem closed58 : Closed state58 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed44 : Closed state44 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed43 : Closed state43 :=
  close (fr := [state44]) (by decide +kernel) ⟨closed44, trivial⟩
theorem closed45 : Closed state45 :=
  close (fr := [state46, state51, state52, state57, state58]) (by decide +kernel) ⟨closed46, closed51, closed52, closed57, closed58, trivial⟩
theorem closed59 : Closed state59 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed60 : Closed state60 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed61 : Closed state61 :=
  close (fr := [state62, state63, state73, state77, state163, state164, state166, state168]) (by decide +kernel) ⟨closed62, closed63, closed73, closed77, closed163, closed164, closed166, closed168, trivial⟩
theorem closed169 : Closed state169 :=
  close (fr := [state170, state186, state221]) (by decide +kernel) ⟨closed170, closed186, closed221, trivial⟩
theorem closed286 : Closed state286 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed287 : Closed state287 :=
  close (fr := [state288, state546, state548, state549, state550, state561]) (by decide +kernel) ⟨closed288, closed546, closed548, closed549, closed550, closed561, trivial⟩
theorem closed653 : Closed state653 :=
  close (fr := [state654, state668, state669, state670, state672, state673, state681, state691]) (by decide +kernel) ⟨closed654, closed668, closed669, closed670, closed672, closed673, closed681, closed691, trivial⟩
theorem closed765 : Closed state765 :=
  close (fr := [state766]) (by decide +kernel) ⟨closed766, trivial⟩
theorem closed810 : Closed state810 :=
  close (fr := [state811, state1180]) (by decide +kernel) ⟨closed811, closed1180, trivial⟩
theorem closed39 : Closed state39 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed40 : Closed state40 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed38 : Closed state38 :=
  close (fr := [state39, state40]) (by decide +kernel) ⟨closed39, closed40, trivial⟩
theorem closed36 : Closed state36 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed37 : Closed state37 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed35 : Closed state35 :=
  close (fr := [state36, state37]) (by decide +kernel) ⟨closed36, closed37, trivial⟩
theorem closed31 : Closed state31 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed30 : Closed state30 :=
  close (fr := [state31]) (by decide +kernel) ⟨closed31, trivial⟩
theorem closed32 : Closed state32 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed33 : Closed state33 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed34 : Closed state34 :=
  close (fr := [state35]) (by decide +kernel) ⟨closed35, trivial⟩
theorem closed26 : Closed state26 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed27 : Closed state27 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed25 : Closed state25 :=
  close (fr := [state26, state27]) (by decide +kernel) ⟨closed26, closed27, trivial⟩
theorem closed22 : Closed state22 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed23 : Closed state23 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed24 : Closed state24 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed28 : Closed state28 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed17 : Closed state17 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed18 : Closed state18 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed19 : Closed state19 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed20 : Closed state20 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed21 : Closed state21 :=
  close (fr := [state22, state23, state24, state25, state28]) (by decide +kernel) ⟨closed22, closed23, closed24, closed25, closed28, trivial⟩
theorem closed29 : Closed state29 :=
  close (fr := [state30, state32, state33, state34]) (by decide +kernel) ⟨closed30, closed32, closed33, closed34, trivial⟩
theorem closed41 : Closed state41 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed14 : Closed state14 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed13 : Closed state13 :=
  close (fr := [state14]) (by decide +kernel) ⟨closed14, trivial⟩
theorem closed12 : Closed state12 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed11 : Closed state11 :=
  close (fr := [state12]) (by decide +kernel) ⟨closed12, trivial⟩
theorem closed5 : Closed state5 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed6 : Closed state6 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed7 : Closed state7 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed4 : Closed state4 :=
  close (fr := [state5, state6, state7]) (by decide +kernel) ⟨closed5, closed6, closed7, trivial⟩
theorem closed8 : Closed state8 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed9 : Closed state9 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed2 : Closed state2 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed1 : Closed state1 :=
  close (fr := [state2]) (by decide +kernel) ⟨closed2, trivial⟩
theorem closed3 : Closed state3 :=
  close (fr := [state4, state8, state9]) (by decide +kernel) ⟨closed4, closed8, closed9, trivial⟩
theorem closed10 : Closed state10 :=
  close (fr := [state11, state13]) (by decide +kernel) ⟨closed11, closed13, trivial⟩
theorem closed15 : Closed state15 :=
  close (fr := []) (by decide +kernel) trivial
theorem closed16 : Closed state16 :=
  close (fr := [state17, state18, state19, state20, state21, state29, state38, state41]) (by decide +kernel) ⟨closed17, closed18, closed19, closed20, closed21, closed29, closed38, closed41, trivial⟩
theorem closed42 : Closed state42 :=
  close (fr := [state43, state45, state59, state60, state61, state169, state286, state287, state653, state765, state810]) (by decide +kernel) ⟨closed43, closed45, closed59, closed60, closed61, closed169, closed286, closed287, closed653, closed765, closed810, trivial⟩
theorem closed1181 : Closed state1181 :=
  close (fr := [state1182]) (by decide +kernel) ⟨closed1182, trivial⟩
theorem closed0 : Closed state0 :=
  close (fr := [state1, state3, state10, state15, state16, state42, state1181]) (by decide +kernel) ⟨closed1, closed3, closed10, closed15, closed16, closed42, closed1181, trivial⟩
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
  exact FeFull.closed0

theorem SevenFullBound.pureLevels : SevenPureReduction.H2 := SevenFullBound.pure_bound SevenFullBound.certified

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 :=
  SevenPureReduction.main SevenOddCofactorBound_from_53959 SevenFullBound.pureLevels

