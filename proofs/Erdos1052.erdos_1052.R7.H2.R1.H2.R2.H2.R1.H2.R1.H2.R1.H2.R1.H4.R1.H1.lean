import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-! If the split sum is tiny, each small odd row uses a power of two
and a subset of previously unused odd powers. A telescoping estimate
bounds the remaining Euler product, including arbitrarily large split
primes. It gives a finite cutoff at every node. The kernel verifies
both a plan with those cutoffs and the implication for every physical n.
No bound on the number of prime factors, paths or exponents is assumed. -/

namespace UnorderedChain

abbrev Known (n : ℕ) := n=6 ∨ n=60 ∨ n=90

structure Data (xs : List ℕ) : Prop where
  power : ∀ x∈xs, IsPrimePow x
  large : ∀ x∈xs, 2≤x
  cop : xs.Pairwise Nat.Coprime
  perfect : (xs.map (·+1)).prod=2*xs.prod

theorem Data.perm {xs ys : List ℕ} (h : Data xs) (p : xs.Perm ys) : Data ys where
  power x m := h.power x (p.mem_iff.mpr m)
  large x m := h.large x (p.mem_iff.mpr m)
  cop := (p.pairwise_iff (fun h => Nat.Coprime.symm h)).mp h.cop
  perfect := (p.map (·+1)).prod_eq.symm.trans (h.perfect.trans (congrArg (2*·) p.prod_eq))

theorem Data.nodup {xs : List ℕ} (h : Data xs) : xs.Nodup :=
  h.cop.imp_of_mem (fun {a b} ha _ cp eq => by
    subst b
    rw [Nat.coprime_self] at cp
    have := h.large a ha
    omega)

def sorting (xs : List ℕ) : List ℕ := xs.mergeSort (·≤·)

theorem sorted_perm (xs : List ℕ) : (sorting xs).Perm xs := List.mergeSort_perm _ _

theorem sorted_inc {xs : List ℕ} (h : Data xs) : (sorting xs).Pairwise (·<·) := by
  have le : (sorting xs).Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have nd := (h.perm (sorted_perm xs).symm).nodup
  exact (le.and nd).imp (fun ⟨v,n⟩ => lt_of_le_of_ne v n)

private theorem triple_table : ∀ x : Fin 4, ∀ y : Fin 7, ∀ z : Fin 31,
    2≤x.val → x.val<y.val → y.val<z.val → x.val.Coprime y.val →
    x.val.Coprime z.val → y.val.Coprime z.val →
    (x.val+1)*(y.val+1)*(z.val+1)=2*(x.val*y.val*z.val) →
    Known (x.val*y.val*z.val) := by decide +kernel

private theorem triple (x y z : ℕ) (x2 : 2≤x) (xy : x<y) (yz : y<z)
    (c1 : x.Coprime y) (c2 : x.Coprime z) (c3 : y.Coprime z)
    (eq : (x+1)*(y+1)*(z+1)=2*(x*y*z)) : Known (x*y*z) := by
  have pos : 0<x*y*z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hx : x<4 := by
    by_contra! high
    have a : 4*(x+1)≤5*x := by omega
    have b : 4*(y+1)≤5*y := by omega
    have c : 4*(z+1)≤5*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hy : y<7 := by
    by_contra! high
    have a : 2*(x+1)≤3*x := by omega
    have b : 7*(y+1)≤8*y := by omega
    have c : 7*(z+1)≤8*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hxy : (x+1)*(y+1)<2*x*y := by
    by_contra! le
    nlinarith only [Nat.mul_le_mul_right z le,eq,show 0<(x+1)*(y+1) by positivity]
  have bnd := Nat.mul_le_mul_right z (show (x+1)*(y+1)+1≤2*x*y by omega)
  have hz : z<31 := by
    have product := Nat.mul_le_mul (show x+1≤4 by omega) (show y+1≤7 by omega)
    nlinarith only [eq,bnd,product]
  exact triple_table ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ x2 xy yz c1 c2 c3 eq

theorem tiny {xs : List ℕ} (h : Data xs) (size : xs.length≤3) : Known xs.prod := by
  let ys := sorting xs
  have p : ys.Perm xs := sorted_perm _
  have o : ys.Pairwise (·<·) := sorted_inc h
  have d := h.perm p.symm
  have b : ys.length≤3 := p.length_eq.trans_le size
  rw [←p.prod_eq]
  obtain _|⟨x,ys⟩ := ys
  · have := d.perfect; simp at this
  have x2 := d.large x (by simp)
  obtain _|⟨y,ys⟩ := ys
  · have := d.perfect; simp at this; omega
  have xy := (List.pairwise_cons.mp o).1 y (by simp)
  obtain _|⟨z,ys⟩ := ys
  · have eq := d.perfect
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
    have hx : x≤2 := by
      by_contra! hi
      have a : 3*(x+1)≤4*x := by omega
      have b' : 3*(y+1)≤4*y := by omega
      nlinarith [Nat.mul_le_mul a b',eq,show 0<x*y by exact Nat.mul_pos (by omega) (by omega)]
    have xv : x=2 := by omega
    subst x
    have yv : y=3 := by nlinarith [eq]
    subst y
    decide
  have nil : ys=[] := by apply List.length_eq_zero_iff.mp; simp at b; omega
  subst ys
  have yz := (List.pairwise_cons.mp (List.pairwise_cons.mp o).2).1 z (by simp)
  have c := d.cop
  have eq := d.perfect
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
  obtain ⟨cx,cy⟩ := List.pairwise_cons.mp c
  simpa [Nat.mul_assoc] using triple x y z x2 xy yz (cx y (by simp)) (cx z (by simp))
    ((List.pairwise_cons.mp cy).1 z (by simp)) (by simpa [Nat.mul_assoc] using eq)

end UnorderedChain

namespace PhysicalPrimePowerInventory
open Finset

/-- The increasing list has one entry for every prime dividing the original n. -/
def denominators (n : ℕ) : List ℕ :=
  (n.primeFactors.image (fun p => p^n.factorization p)).sort

private theorem facts {n p : ℕ} (hm : p∈n.primeFactors) :
    p.Prime ∧ 0<n.factorization p := by
  obtain ⟨prime,div,non⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨prime,prime.factorization_pos_of_dvd non div⟩

private theorem distinct {n p q : ℕ} (hp : p∈n.primeFactors) (hq : q∈n.primeFactors)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (facts hp).1 (facts hq).1).mpr ne).pow_left _).pow_right _

private theorem injective_on (n : ℕ) :
    Set.InjOn (fun p => p^n.factorization p) (↑n.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  change p^n.factorization p=q^n.factorization q at eq
  by_contra ne
  have cp := distinct hp hq ne
  rw [←eq,Nat.coprime_self] at cp
  exact (ne_of_gt (one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne')) cp

private theorem mem_iff {x n : ℕ} :
    x∈denominators n ↔ ∃ p∈n.primeFactors, p^n.factorization p=x := by
  simp [denominators]

private theorem list_product (n : ℕ) (f : ℕ → ℕ) :
    ((denominators n).map f).prod=∏ p∈n.primeFactors, f (p^n.factorization p) := by
  have nd := (n.primeFactors.image (fun p => p^n.factorization p)).sort_nodup (· ≤ ·)
  rw [denominators,←List.prod_toFinset f nd,Finset.sort_toFinset]
  exact Finset.prod_image (fun p hp q hq eq => injective_on n hp hq eq)

theorem inventory {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let xs := denominators n
    xs.Pairwise (· < ·) ∧ (∀ x∈xs,IsPrimePow x) ∧ (∀ x∈xs,2≤x) ∧
    xs.Pairwise Nat.Coprime ∧ (xs.map (·+1)).prod=2*xs.prod ∧ xs.prod=n := by
  have values : (denominators n).prod=n := by
    simpa using (list_product n id).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have pp (x) (hx : x∈denominators n) : IsPrimePow x := by
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact (isPrimePow_nat_iff _).mpr ⟨p,_,(facts hp).1,(facts hp).2,rfl⟩
  refine ⟨(Finset.sortedLT_sort _).pairwise,pp,?_,?_,?_,values⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne'
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_iff.mp hy
    exact distinct hp hq (fun e => ne (e ▸ rfl))
  · rw [list_product,values]
    simpa only [Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R7_H2_R1.prod_eq_two_mul hn

end PhysicalPrimePowerInventory

namespace TwoPathPhysicalGraph
theorem odd_edge_increases {x y : ℕ} (large : 2≤y) (xo : Odd x) (yo : Odd y)
    (edge : x∣y+1) : x<y := by
  obtain ⟨k,hk⟩ := edge
  have xodd := Nat.odd_iff.mp xo
  have yodd := Nat.odd_iff.mp yo
  have kge : 2≤k := by
    by_contra! small
    interval_cases k
    · simp only [Nat.mul_zero] at hk
      omega
    · simp only [Nat.mul_one] at hk
      omega
  have bound := Nat.mul_le_mul_left x kge
  omega

end TwoPathPhysicalGraph

namespace SourceFlowCount
open Finset
def outgoing (X : Finset ℕ) (x : ℕ) := (X.filter (fun y => x∣y+1)).card
end SourceFlowCount

namespace PhysicalSourceFlow
open PhysicalPrimePowerInventory
private theorem dyadic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (big : 3<(denominators n).length) :
    2∣n := by
  by_contra no
  obtain ⟨_,_,_,_,bal,prod⟩ := inventory hn
  have od (y : ℕ) (ym : y∈denominators n) : Odd y := Nat.odd_iff.mpr (by
    have yn : y∣n := prod ▸ List.dvd_prod ym
    have ev : ¬2∣y := fun h => no (h.trans yn)
    omega)
  cases e : denominators n with
  | nil => simp [e] at big
  | cons x xs =>
    cases xs with
    | nil => simp [e] at big
    | cons y ys =>
      obtain ⟨u,hu⟩ := od x (by simp [e])
      obtain ⟨v,hv⟩ := od y (by simp [e])
      rw [prod,e] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      apply no
      refine ⟨(u+1)*(v+1)*(ys.map (·+1)).prod,?_⟩
      rw [hu,hv] at bal
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      linear_combination -bal

end PhysicalSourceFlow

/- A full odd Euler denominator is a sink exactly when its prime occurs in two numerators. -/

namespace PrimeFlowSupport
open Finset PhysicalPrimePowerInventory SourceFlowCount

abbrev X (n : ℕ) := (denominators n).toFinset
abbrev Split (n p : ℕ) := 2≤((X n).filter (fun y => p∣y+1)).card

private theorem concentration (S : Finset ℕ) (f : ℕ → ℕ) {e : ℕ} (pos : 0<e)
    (total : ∑ x∈S,f x=e) :
    (S.filter (fun x => 0<f x)).card≤1 ↔ ∃ r∈S, e≤f r := by
  classical
  constructor
  · intro small
    obtain ⟨r,rm,rp⟩ : ∃ r∈S,0<f r := by
      by_contra! no
      have zero : ∑ x∈S,f x=0 := Finset.sum_eq_zero (fun x xm => by have := no x xm; omega)
      omega
    refine ⟨r,rm,?_⟩
    have only (x : ℕ) (xm : x∈S) (ne : x≠r) : f x=0 := by
      by_contra! high
      exact ne (Finset.card_le_one.mp small x (Finset.mem_filter.mpr ⟨xm,by omega⟩) r
        (Finset.mem_filter.mpr ⟨rm,rp⟩))
    rw [Finset.sum_eq_single_of_mem r rm only] at total
    omega
  · rintro ⟨r,rm,hr⟩
    apply Finset.card_le_one.mpr
    have one (v : ℕ) (m : v∈S.filter (fun x => 0<f x)) : v=r := by
      by_contra ne
      have sum := Finset.sum_erase_add S f rm
      have h := Finset.single_le_sum (f:=f) (fun i (_ : i∈S.erase r) => Nat.zero_le (f i))
        (Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp m).1⟩)
      have := (Finset.mem_filter.mp m).2
      omega
    exact fun x hx y hy => (one x hx).trans (one y hy).symm

theorem valuation {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime) (odd : p≠2) :
    ∑ y∈X n, (y+1).factorization p=n.factorization p := by
  obtain ⟨sorted,_,_,_,bal,prod⟩ := inventory hn
  have eq : (∏ y∈X n, (y+1))=2*n := by
    exact (List.prod_toFinset (fun x : ℕ => x+1) sorted.nodup).trans (bal.trans (congrArg (2*·) prod))
  rw [←Nat.factorization_prod_apply (g:=fun y => y+1) (fun _ _ => by omega),eq,
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply]
  have notDiv : ¬p∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  rw [Nat.factorization_eq_zero_of_not_dvd notDiv,zero_add]

theorem odd_sink {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : p∈n.primeFactors)
    (odd : p≠2) : outgoing (X n) (p^n.factorization p)=0 ↔ Split n p := by
  obtain ⟨pr,pn,nz⟩ := Nat.mem_primeFactors.mp pm
  have eq := valuation hn pr odd
  have spec := concentration (X n) (fun y => (y+1).factorization p)
    (pr.factorization_pos_of_dvd nz pn) eq
  have same : (X n).filter (fun x => 0<(x+1).factorization p) =
      (X n).filter (fun x => p∣x+1) := by
    ext y
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => ⟨fun h => by
      by_contra no; rw [Nat.factorization_eq_zero_of_not_dvd no] at h; omega,
      fun h => pr.factorization_pos_of_dvd (by omega) h⟩)
  rw [same] at spec
  have exists_full : 0<outgoing (X n) (p^n.factorization p) ↔
      ∃ r∈X n, n.factorization p≤(r+1).factorization p := by
    simp only [outgoing,Finset.card_pos,Finset.filter_nonempty_iff]
    exact exists_congr (fun r => and_congr_right (fun _ => pr.pow_dvd_iff_le_factorization (by omega)))
  unfold Split
  constructor
  · intro zero
    by_contra! small
    have pos := exists_full.mpr (spec.mp (by omega))
    omega
  · intro many
    by_contra! pos
    have few := spec.mpr (exists_full.mp (by omega))
    omega

end PrimeFlowSupport

namespace PhysicalSourceFlow
def splitPrimes (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ PrimeFlowSupport.Split n p)
end PhysicalSourceFlow

/- An upper bound independent of the number of unused dyadic starts. -/
namespace MersenneTail
open Finset

private def cap (r : ℚ) : ℚ := r^3 / ((r-2)*(r-1)^2)

private theorem initial {r : ℚ} (hr : 4 ≤ r) : 1 ≤ cap r := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r - 2 := by linarith
  unfold cap
  apply (one_le_div (by positivity)).2
  nlinarith

private theorem doubling {r : ℚ} (hr : 4 ≤ r) :
    r/(r-2) * cap (2*r) ≤ cap r := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r - 2 := by linarith
  have h3 : 0 < 2*r - 1 := by linarith
  have h4 : 0 < 2*r - 2 := by linarith
  have eq : r/(r-2) * cap (2*r) = cap r * (((2*r-1)^2-1)/(2*r-1)^2) := by
    unfold cap
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  rw [eq]
  apply mul_le_of_le_one_right (zero_le_one.trans (initial hr))
  exact (div_le_one (by positivity)).mpr (sub_le_self _ (by norm_num))

private theorem gap {x y : ℕ} (lt : x < y)
    (hx : ∃ e : ℕ, x+1=2^e) (hy : ∃ e : ℕ, y+1=2^e) :
    2*(x+1) ≤ y+1 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have ij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  rw [hi,hj,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) ij

/-- Arbitrarily many distinct roots can be charged a single factor.
The threshold r need not itself be a power of two. -/
theorem product_bound {S : Finset ℕ} {r : ℕ} (hr : 4 ≤ r)
    (lower : ∀ x ∈ S, r ≤ x+1)
    (dyadic : ∀ x ∈ S, ∃ e : ℕ, x+1=2^e) :
    (∏ x ∈ S, ((x:ℚ)+1)/(x-1)) ≤ (r:ℚ)^3 / ((r-2)*(r-1)^2) := by
  change _ ≤ cap r
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    have hr' : (4:ℚ) ≤ r := by exact_mod_cast hr
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h,prod_empty]
      exact initial hr'
    let x := S.min' h
    have hx : x ∈ S := S.min'_mem h
    have low : (r:ℚ) ≤ x+1 := by exact_mod_cast lower x hx
    have tail {y : ℕ} (hy : y ∈ S.erase x) : 2*r ≤ y+1 := by
      obtain ⟨ne,m⟩ := mem_erase.mp hy
      have xy : x < y := lt_of_le_of_ne (S.min'_le y m) (Ne.symm ne)
      exact (Nat.mul_le_mul_left 2 (lower x hx)).trans
        (gap xy (dyadic x hx) (dyadic y m))
    have rem := ih (S.erase x) (Finset.erase_ssubset hx) (r := 2*r)
      (by omega) (fun _ hy => tail hy) (fun y hy => dyadic y (mem_erase.mp hy).2)
    push_cast at rem
    have x1 : 0 < (x:ℚ)-1 := by linarith
    have r2 : 0 < (r:ℚ)-2 := by linarith
    have first : ((x:ℚ)+1)/(x-1) ≤ (r:ℚ)/(r-2) := by
      apply (div_le_div_iff₀ x1 r2).mpr
      nlinarith
    rw [←Finset.mul_prod_erase S _ hx]
    exact (mul_le_mul_of_nonneg_left rem (by positivity)).trans
      ((mul_le_mul_of_nonneg_right first (zero_le_one.trans (initial (by linarith)))).trans
        (doubling hr'))

end MersenneTail

/- An exact harmonic estimate for non-dyadic starts with finite prime support. -/
namespace SplitReciprocal
open Finset

def weight (x : ℕ) : ℚ := 1 / (x:ℚ)
def mass (s : Finset ℕ) : ℚ := ∑ x∈s, weight x

private theorem pos (x : ℕ) : 0 ≤ weight x := by unfold weight; positivity

private theorem cover (s p t : Finset ℕ)
    (h : ∀ x∈s, ∃ a∈p, ∃ b∈t, x=a*b) :
    mass s ≤ mass p * mass t := by
  let g (z : ℕ × ℕ) := z.1*z.2
  have sub : s ⊆ (p ×ˢ t).image g := by
    intro x xm
    obtain ⟨a,am,b,bm,rfl⟩ := h x xm
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨am,bm⟩,rfl⟩
  unfold mass
  calc
    _ ≤ ∑ x∈(p ×ˢ t).image g, weight x := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)
    _ ≤ ∑ z∈p ×ˢ t, weight (g z) := sum_image_le_of_nonneg (fun x _ => pos x)
    _ = _ := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp [g,weight,mul_inv_rev,mul_comm]

/-- Any finite set of distinct m=(x+1)/2 for non-Mersenne odd starts.
The input P can be the whole split-prime set. No count or height bound. -/
theorem estimate (R P : Finset ℕ)
    (nonzero : ∀ m∈R, 0 < m)
    (marked : ∀ m∈R, ∃ p∈P, p∣m)
    (support : ∀ m∈R, ∀ q : ℕ, q.Prime → q∣m → q=2 ∨ q∈P)
    (small : mass P < 1) :
    mass R ≤ 2 * mass P / (1 - mass P) := by
  classical
  let T := (R.biUnion Nat.divisors)
  let bad (m : ℕ) := ∃ p∈P, p∣m
  let D := T.filter (fun m => ¬bad m)
  let S := T.filter bad
  have info {x : ℕ} (xm : x∈T) : 0<x ∧ ∀ q : ℕ, q.Prime → q∣x → q=2 ∨ q∈P := by
    obtain ⟨m,mm,div⟩ := mem_biUnion.mp xm
    obtain ⟨d,h⟩ := Nat.mem_divisors.mp div
    exact ⟨Nat.pos_of_dvd_of_pos d (nonzero m mm), fun q pr dq => support m mm q pr (dq.trans d)⟩
  have down {x y : ℕ} (xm : x∈T) (d : y∣x) : y∈T := by
    obtain ⟨m,mm,div⟩ := mem_biUnion.mp xm
    exact mem_biUnion.mpr ⟨m,mm,Nat.mem_divisors.mpr ⟨d.trans (Nat.mem_divisors.mp div).1,(nonzero m mm).ne'⟩⟩
  have bound : mass D ≤ 2 := by
    have half : mass (D.erase 1) ≤ mass {2} * mass D := by
      apply cover
      intro x xm
      obtain ⟨ne,dx⟩ := mem_erase.mp xm
      obtain ⟨xt,nb⟩ := mem_filter.mp dx
      obtain ⟨q,pr,qx⟩ := Nat.exists_prime_and_dvd ne
      have q2 := ((info xt).2 q pr qx).resolve_right (fun qm => nb ⟨q,qm,qx⟩)
      subst q
      obtain ⟨y,e⟩ := qx
      have yx : y∣x := e.symm ▸ dvd_mul_left y 2
      refine ⟨2,by simp,y,mem_filter.mpr ⟨down xt yx,?_⟩,e⟩
      rintro ⟨p,pm,d⟩
      exact nb ⟨p,pm,d.trans yx⟩
    have two : mass {2}=1/2 := by norm_num [mass,weight]
    rw [two] at half
    by_cases one : 1∈D
    · have add : mass (D.erase 1)+1=mass D := by
        simpa [mass,show weight 1=1 by norm_num [weight]] using sum_erase_add D weight one
      linarith
    rw [erase_eq_of_notMem one] at half
    linarith
  have pay : mass S ≤ mass P * mass T := by
    apply cover
    intro x xm
    obtain ⟨xt,p,pm,y,e⟩ := mem_filter.mp xm
    have yx : y∣x := e.symm ▸ dvd_mul_left y p
    exact ⟨p,pm,y,down xt yx,e⟩
  have add : mass S + mass D = mass T := sum_filter_add_sum_filter_not T bad weight
  have sub : R ⊆ S := by
    intro m mm
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨m,mm,Nat.mem_divisors.mpr ⟨dvd_refl _,(nonzero m mm).ne'⟩⟩,marked _ mm⟩
  have le : mass R ≤ mass S := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)
  have nn : 0 ≤ mass P := sum_nonneg (fun x _ => pos x)
  apply le.trans
  rw [le_div_iff₀ (by linarith : 0 < 1 - mass P)]
  nlinarith [mul_le_mul_of_nonneg_left bound nn,congrArg (fun z => mass P * z) add]

theorem split_bound (R P : Finset ℕ)
    (nonzero : ∀ m∈R, 0 < m)
    (marked : ∀ m∈R, ∃ p∈P, p∣m)
    (support : ∀ m∈R, ∀ q : ℕ, q.Prime → q∣m → q=2 ∨ q∈P)
    (h : 2 / (10^12 - 1 : ℚ) < mass R) :
    1 / (10^12 : ℚ) < mass P := by
  by_contra! low
  have sm : mass P < 1 := by linarith
  have b := h.trans_le (estimate R P nonzero marked support sm)
  rw [lt_div_iff₀ (by linarith : 0 < 1 - mass P)] at b
  linarith

end SplitReciprocal

/- Joint Euler bound for all paths starting after a given odd prefix. -/
namespace RootTail
open Finset SplitReciprocal

private theorem union (R : Finset ℕ) (large : ∀ m∈R, 1 < m) :
    1 - mass R ≤ ∏ m∈R, (1 - weight m) := by
  induction R using Finset.induction_on with
  | empty => simp [mass]
  | @insert m R fresh ih =>
    have gt : (1:ℚ) < m := by exact_mod_cast large m (by simp)
    have low : 0 ≤ 1 - weight m := by
      unfold weight
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (m:ℚ))]
      linarith
    have nn : 0 ≤ weight m * mass R := by
      have : 0 ≤ mass R := Finset.sum_nonneg (fun x _ => by unfold weight; positivity)
      unfold weight
      positivity
    have e : mass (insert m R) = weight m + mass R := sum_insert fresh
    rw [e,prod_insert fresh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun x xm => large x (mem_insert_of_mem xm))) low)
    linarith

theorem non_dyadic (R : Finset ℕ) (large : ∀ m∈R, 1 < m)
    (small : mass R ≤ 2/(10^12-1 : ℚ)) :
    (∏ m∈R, (m:ℚ)/(m-1)) ≤ (10^12-1 : ℚ)/(10^12-3) := by
  have prod : (∏ m∈R, (m:ℚ)/(m-1)) = 1/(∏ m∈R, (1-weight m)) := by
    rw [one_div,← Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro m mm
    have gt : (1:ℚ) < m := by exact_mod_cast large m mm
    unfold weight
    rw [show 1-1/(m:ℚ)=(m-1)/m by field_simp]
    simp
  rw [prod]
  have h := union R large
  have pos : 0 < ∏ m∈R, (1 - weight m) := by linarith
  rw [div_le_div_iff₀ pos (by norm_num : (0:ℚ) < 10^12-3)]
  linarith

/-- For each non-dyadic start x, put (x+1)/2 in R.
For each remaining start put x in S. P can be the full set of split primes. -/
theorem combined (R P S : Finset ℕ) {r : ℕ} (hr : 4 ≤ r)
    (lower : ∀ x∈S, r≤x+1)
    (dyadic : ∀ x∈S, ∃ e : ℕ, x+1=2^e)
    (large : ∀ m∈R, 1 < m)
    (marked : ∀ m∈R, ∃ p∈P, p∣m)
    (support : ∀ m∈R, ∀ q : ℕ, q.Prime → q∣m → q=2 ∨ q∈P)
    (small : mass P ≤ 1/(10^12 : ℚ)) :
    (∏ m∈R, (m:ℚ)/(m-1)) * (∏ x∈S, ((x:ℚ)+1)/(x-1)) ≤
    ((10^12-1 : ℚ)/(10^12-3))*((r:ℚ)^3/((r-2)*(r-1)^2)) := by
  have sm : mass R ≤ 2/(10^12-1 : ℚ) := by
    by_contra! high
    exact small.not_gt (split_bound R P (fun m h => Nat.zero_lt_of_lt (large m h)) marked support high)
  have nn : 0 ≤ ∏ x∈S, ((x:ℚ)+1)/(x-1) := by
    apply prod_nonneg
    intro x m
    have lo : (2:ℚ)≤x := by exact_mod_cast (show 2≤x by have := lower x m; omega)
    exact div_nonneg (by positivity) (by linarith)
  exact mul_le_mul (non_dyadic R large sm) (MersenneTail.product_bound hr lower dyadic) nn (by norm_num)

end RootTail

/- Exact odd prefix of a unitary-perfect integer below the first split prime. -/

namespace UnsplitPrefix
open Finset PhysicalPrimePowerInventory PrimeFlowSupport

def Unsplit (n L : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p≠2 → p≤L → ¬Split n p

/-- Odd exact powers appearing as whole factors of the numerator. -/
def used (n x : ℕ) := (X n).filter (fun z => Odd z ∧ z∣x+1)

/-- Odd exact powers preceding the threshold, irrespective of the position of 2^a. -/
def before (n t : ℕ) := (X n).filter (fun z => Odd z ∧ z<t)

/-- The powers still available when the next odd row is processed. -/
def heads (n t : ℕ) :=
  (before n t).filter (fun z => ∀ y∈before n t, z∉used n y)

theorem mem_used {n x z : ℕ} : z∈used n x ↔ z∈X n ∧ Odd z ∧ z∣x+1 :=
  Finset.mem_filter

theorem mem_before {n t z : ℕ} : z∈before n t ↔ z∈X n ∧ Odd z ∧ z<t :=
  Finset.mem_filter

theorem mem_heads {n t z : ℕ} :
    z∈heads n t ↔ z∈before n t ∧ ∀ y∈before n t, z∉used n y :=
  Finset.mem_filter

theorem earlier {n x z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈X n) (xo : Odd x) (zm : z∈used n x) : z∈before n x := by
  obtain ⟨m,o,d⟩ := mem_used.mp zm
  have hi := (inventory hn).2.2.1 x (List.mem_toFinset.mp xm)
  exact mem_before.mpr ⟨m,o,TwoPathPhysicalGraph.odd_edge_increases hi o xo d⟩

/-- Even partial reuse at a different row (including the binary row) is impossible. -/
theorem permanent {n x y z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈X n) (zm : z∈used n x) (ym : y∈X n) (ne : y≠x) :
    z.Coprime (y+1) := by
  obtain ⟨m,o,d⟩ := mem_used.mp zm
  obtain ⟨p,pm,rfl⟩ := PhysicalPrimePowerInventory.mem_iff.mp (List.mem_toFinset.mp m)
  obtain ⟨pr,pn,nz⟩ := Nat.mem_primeFactors.mp pm
  have odd : p≠2 := by
    rintro rfl
    have dv := dvd_pow_self 2 (pr.factorization_pos_of_dvd nz pn).ne'
    have := Nat.odd_iff.mp o
    omega
  apply Nat.Coprime.pow_left
  apply pr.coprime_iff_not_dvd.mpr
  intro hit
  have total := valuation hn pr odd
  rw [←Finset.sum_erase_add (X n) (fun v => (v+1).factorization p) xm] at total
  have child := Finset.single_le_sum (f:=fun v : ℕ => (v+1).factorization p)
    (fun v (_ : v∈(X n).erase x) => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,ym⟩)
  have full := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp d
  have pos := pr.factorization_pos_of_dvd (by omega : y+1≠0) hit
  omega

theorem disjoint {n x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈X n) (ym : y∈X n) (ne : x≠y) : Disjoint (used n x) (used n y) := by
  refine Finset.disjoint_left.mpr (fun z zx zy => ?_)
  have ⟨m,_,d⟩ := mem_used.mp zy
  have hi := (inventory hn).2.2.1 z (List.mem_toFinset.mp m)
  exact (Nat.not_coprime_of_dvd_of_dvd hi (dvd_refl z) d) (permanent hn xm zx ym ne.symm)

theorem available {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈X n) (xo : Odd x) : used n x ⊆ heads n x := by
  intro z zm
  refine mem_heads.mpr ⟨earlier hn xm xo zm,fun y ym => ?_⟩
  obtain ⟨m,_,lt⟩ := mem_before.mp ym
  exact Finset.disjoint_left.mp (disjoint hn xm m lt.ne') zm

theorem before_succ {n x : ℕ} (xm : x∈X n) (xo : Odd x) :
    before n (x+1) = insert x (before n x) := by
  ext z
  simp only [mem_before,Finset.mem_insert]
  constructor
  · rintro ⟨m,o,lt⟩
    exact or_iff_not_imp_left.mpr (fun ne => ⟨m,o,by omega⟩)
  · rintro (rfl|⟨m,o,lt⟩)
    · exact ⟨xm,xo,by omega⟩
    exact ⟨m,o,by omega⟩

theorem step {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xm : x∈X n) (xo : Odd x) :
    heads n (x+1) = insert x (heads n x \ used n x) := by
  ext z
  rw [mem_heads,before_succ xm xo,Finset.mem_insert,Finset.mem_insert,Finset.mem_sdiff,mem_heads]
  constructor
  · rintro ⟨eq|m,all⟩
    · exact Or.inl eq
    exact Or.inr ⟨⟨m,fun y ym => all y (Finset.mem_insert_of_mem ym)⟩,
      all _ (Finset.mem_insert_self _ _)⟩
  · rintro (rfl|⟨⟨m,all⟩,no⟩)
    · refine ⟨Or.inl rfl,fun y ym hit => ?_⟩
      rw [←before_succ xm xo] at ym
      obtain ⟨m,o,lt⟩ := mem_before.mp ym
      have := (mem_before.mp (earlier hn m o hit)).2.2
      omega
    refine ⟨Or.inr m,fun y ym => ?_⟩
    rcases Finset.mem_insert.mp ym with rfl | h
    · exact no
    exact all y h

private theorem factor {n L x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (xm : x∈X n) (xo : Odd x) (xl : x≤2*L)
    (pm : p∈(x+1).primeFactors.erase 2) :
    p∈n.primeFactors ∧ (x+1).factorization p=n.factorization p := by
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp pm
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp m
  have two : 2∣x+1 := by have := Nat.odd_iff.mp xo; omega
  have dbl := (pr.odd_of_ne_two ne).coprime_two_left.mul_dvd_of_dvd_of_dvd two dv
  have le := Nat.le_of_dvd (Nat.succ_pos x) dbl
  have small : ((X n).filter (fun y => p∣y+1)).card≤1 :=
    Nat.le_of_lt_succ (Nat.lt_of_not_ge (hs p pr ne (by omega)))
  have only (y : ℕ) (ym : y∈X n) (diff : y≠x) : (y+1).factorization p=0 := by
    refine Nat.factorization_eq_zero_of_not_dvd (fun hit => diff ?_)
    exact Finset.card_le_one.mp small y (Finset.mem_filter.mpr ⟨ym,hit⟩)
      x (Finset.mem_filter.mpr ⟨xm,dv⟩)
  have eq := valuation hn pr ne
  rw [Finset.sum_eq_single_of_mem x xm only] at eq
  have pos := pr.factorization_pos_of_dvd nz dv
  rw [eq] at pos
  exact ⟨Nat.mem_primeFactors.mpr
    ⟨pr,(dvd_pow_self p pos.ne').trans (Nat.ordProj_dvd n p),hn.2.ne'⟩,eq⟩

/-- The odd part is a product of distinct exact powers. The index set is a subset of
the current heads, and distinct rows use disjoint subsets. -/
theorem physical {n L x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (xm : x∈X n) (xo : Odd x) (xl : x≤2*L) :
    x+1 = 2^((x+1).factorization 2) * ∏ z∈used n x,z := by
  have info := fun p pm => factor (p:=p) hn hs xm xo xl pm
  have eq : used n x = ((x+1).primeFactors.erase 2).image (fun p => p^n.factorization p) := by
    ext z
    rw [mem_used,Finset.mem_image]
    constructor
    · rintro ⟨m,o,d⟩
      obtain ⟨p,pm,rfl⟩ := PhysicalPrimePowerInventory.mem_iff.mp (List.mem_toFinset.mp m)
      obtain ⟨pr,pn,nz⟩ := Nat.mem_primeFactors.mp pm
      have dvd := dvd_pow_self p (pr.factorization_pos_of_dvd nz pn).ne'
      refine ⟨p,Finset.mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr
        ⟨pr,dvd.trans d,Nat.succ_ne_zero x⟩⟩,rfl⟩
      rintro rfl
      have := Nat.odd_iff.mp o
      omega
    · rintro ⟨p,pm,rfl⟩
      have ⟨m,f⟩ := info p pm
      have po := (Nat.prime_of_mem_primeFactors m).odd_of_ne_two (Finset.mem_erase.mp pm).1
      refine ⟨List.mem_toFinset.mpr (PhysicalPrimePowerInventory.mem_iff.mpr ⟨p,m,rfl⟩),
        po.pow,?_⟩
      rw [←f]
      exact Nat.ordProj_dvd _ _
  have tm : 2∈(x+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    by have := Nat.odd_iff.mp xo; omega,Nat.succ_ne_zero x⟩
  rw [eq,Finset.prod_image (fun p hp q hq e =>
    PhysicalPrimePowerInventory.injective_on n (info p hp).1 (info q hq).1 e)]
  refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero x)).trans ?_
  rw [←Finset.mul_prod_erase _ (fun p => p^(x+1).factorization p) tm]
  exact congrArg _ (Finset.prod_congr rfl (fun p m => by rw [(info p m).2]))

end UnsplitPrefix

/- The integer invariant of the odd prefix, with the binary vertex kept separate. -/

namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalPrimePowerInventory

def k (x : ℕ) := 2^((x+1).factorization 2)
def Q (n t : ℕ) := ∏ x∈before n t, k x
def T (n t : ℕ) := ∏ h∈heads n t, h
def A (n t : ℕ) := ∏ x∈before n t, (x+1)
def B (n t : ℕ) := ∏ x∈before n t, x

theorem k_ge {x : ℕ} (xo : Odd x) : 2≤k x := by
  have d : 2∣x+1 := by have := Nat.odd_iff.mp xo; omega
  exact one_lt_pow₀ (by decide : 1<2)
    (Nat.prime_two.factorization_pos_of_dvd (by omega : x+1≠0) d).ne'

theorem initial (n : ℕ) :
    heads n 0=∅ ∧ Q n 0=1 ∧ T n 0=1 ∧ A n 0=1 ∧ B n 0=1 := by
  have empty : before n 0=∅ := by ext; simp [mem_before]
  simp [Q,T,A,B,heads,empty]

theorem B_pos {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0<B n t := by
  apply Finset.prod_pos
  intro x m
  exact lt_of_lt_of_le (by decide : 0<2)
    ((inventory hn).2.2.1 x (List.mem_toFinset.mp (mem_before.mp m).1))

theorem T_pos {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0<T n t := by
  apply Finset.prod_pos
  intro x m
  exact lt_of_lt_of_le (by decide : 0<2)
    ((inventory hn).2.2.1 x (List.mem_toFinset.mp (mem_before.mp (mem_heads.mp m).1).1))

theorem fresh (n x : ℕ) : x∉before n x := fun h => (mem_before.mp h).2.2.false

theorem update {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xm : x∈X n) (xo : Odd x) :
    Q n (x+1)=k x*Q n x ∧ T n (x+1)*(∏ z∈used n x,z)=x*T n x ∧
    A n (x+1)=(x+1)*A n x ∧ B n (x+1)=x*B n x := by
  have no : x∉heads n x \ used n x :=
    fun h => fresh n x (mem_heads.mp (Finset.mem_sdiff.mp h).1).1
  simp only [Q,T,A,B,before_succ xm xo,step hn xm xo,Finset.prod_insert (fresh n x),
    Finset.prod_insert no, mul_assoc, Finset.prod_sdiff (available hn xm xo),and_self]

theorem move {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xm : x∈X n) (xo : Odd x) :
    T n (x+1)=T n x/(∏ z∈used n x,z)*x := by
  have pos : 0<∏ z∈used n x,z := Finset.prod_pos (fun z m => lt_of_lt_of_le
    (by decide : 0<2) ((inventory hn).2.2.1 z (List.mem_toFinset.mp (mem_used.mp m).1)))
  have eq := Finset.prod_sdiff (f:=fun z : ℕ => z) (available hn xm xo)
  have no : x∉heads n x \ used n x :=
    fun h => fresh n x (mem_heads.mp (Finset.mem_sdiff.mp h).1).1
  unfold T
  rw [step hn xm xo,Finset.prod_insert no,←eq,Nat.mul_div_cancel _ pos,mul_comm]

theorem invariant {n L t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (bound : t≤2*L+1) : A n t*T n t = Q n t*B n t := by
  induction t with
  | zero =>
    obtain ⟨_,q,r,a,b⟩ := initial n
    rw [q,r,a,b]
  | succ x ih =>
    have prev := ih (by omega)
    by_cases active : x∈X n ∧ Odd x
    · obtain ⟨xm,xo⟩ := active
      obtain ⟨q,r,a,b⟩ := update hn xm xo
      have eq : x+1=k x*(∏ z∈used n x,z) := physical hn hs xm xo (by omega)
      change A n (x+1)*T n (x+1)=Q n (x+1)*B n (x+1)
      rw [q,a,b]
      calc
        _ = (k x*A n x)*(T n (x+1)*(∏ z∈used n x,z)) := by
          conv_lhs => lhs; lhs; rw [eq]
          ac_rfl
        _ = k x*x*(A n x*T n x) := by rw [r]; ac_rfl
        _ = _ := by rw [prev]; ac_rfl
    have same : before n (x+1)=before n x := by
      ext z
      rw [mem_before,mem_before]
      constructor
      · rintro ⟨m,o,lt⟩
        have ne : z≠x := by rintro rfl; exact active ⟨m,o⟩
        exact ⟨m,o,by omega⟩
      · exact fun ⟨m,o,lt⟩ => ⟨m,o,by omega⟩
    simpa only [A,T,heads,Q,B,same] using prev

end UnsplitPrefix

/- Stopping and continuation tests for a prefix of odd exact powers. The next
unexposed vertex can be arbitrarily large. -/
namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalPrimePowerInventory

def b (n : ℕ) := 2^n.factorization 2

theorem binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    b n∈X n ∧ 2∣b n ∧ 2≤b n := by
  have even : 2∣n := by
    by_cases big : 3<(denominators n).length
    · exact PhysicalSourceFlow.dyadic hn big
    obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
    have known := UnorderedChain.tiny (show UnorderedChain.Data _ from ⟨pp,large,cop,bal⟩)
      (by omega)
    rw [prod] at known
    rcases known with rfl|rfl|rfl <;> decide
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' even
  exact ⟨List.mem_toFinset.mpr (PhysicalPrimePowerInventory.mem_iff.mpr
    ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,hn.2.ne'⟩,rfl⟩),
    dvd_pow_self 2 pos.ne',one_lt_pow₀ (by decide : 1<2) pos.ne'⟩

theorem totals {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ z∈X n,z)=n ∧ (∏ z∈X n,(z+1))=2*n ∧ (∏ z∈X n,k z)=2*b n := by
  obtain ⟨ord,_,_,_,bal,prod⟩ := inventory hn
  have a : (∏ z∈X n,(z+1))=2*n :=
    (List.prod_toFinset (fun z : ℕ => z+1) ord.nodup).trans (bal.trans (congrArg (2*·) prod))
  refine ⟨?_,a,?_⟩
  · simpa using (List.prod_toFinset id ord.nodup).trans (by simpa using prod :
      ((denominators n).map id).prod=n)
  unfold k b
  rw [Finset.prod_pow_eq_pow_sum,←Nat.factorization_prod_apply (g:=fun z => z+1)
    (fun _ _ => by omega),a,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self,pow_add,pow_one]

theorem strict {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    A n t<2*B n t := by
  obtain ⟨m,d,_⟩ := binary hn
  have om : b n∈X n \ before n t := Finset.mem_sdiff.mpr ⟨m,fun mem => by
    have := Nat.odd_iff.mp (mem_before.mp mem).2.1; omega⟩
  have lt : (∏ z∈X n \ before n t,z) < ∏ z∈X n \ before n t,(z+1) := by
    refine Finset.prod_lt_prod ?_ (fun z _ => by omega) ⟨b n,om,by omega⟩
    intro z zm
    have := (inventory hn).2.2.1 z (List.mem_toFinset.mp (Finset.mem_sdiff.mp zm).1)
    omega
  have sub : before n t ⊆ X n := Finset.filter_subset _ _
  have pos : 0<A n t := Finset.prod_pos (fun _ _ => by omega)
  have eq := totals hn
  apply Nat.lt_of_mul_lt_mul_left (a:=∏ z∈X n \ before n t,z)
  calc
    _ < (∏ z∈X n \ before n t,(z+1))*A n t := Nat.mul_lt_mul_of_pos_right lt pos
    _ = 2*n := (Finset.prod_sdiff sub).trans eq.2.1
    _ = _ := by rw [mul_left_comm _ 2 (B n t),B,Finset.prod_sdiff sub,eq.1]

theorem terminal {n t L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Unsplit n L)
    (bound : t≤2*L+1) (done : ∀ x∈X n, Odd x → x<t) :
    Q n t=2*b n ∧ T n t=Q n t/2+1 ∧ n=B n t*(Q n t/2) := by
  obtain ⟨bm,bd,_⟩ := binary hn
  have absent : b n∉before n t := fun m => by
    have := Nat.odd_iff.mp (mem_before.mp m).2.1
    omega
  have complete : X n=insert (b n) (before n t) := by
    ext x
    rw [Finset.mem_insert,mem_before]
    constructor
    · intro xm
      by_cases o : Odd x
      · exact Or.inr ⟨xm,o,done x xm o⟩
      have d : 2∣x := by rw [Nat.odd_iff] at o; omega
      obtain ⟨p,pm,rfl⟩ := PhysicalPrimePowerInventory.mem_iff.mp (List.mem_toFinset.mp xm)
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors pm)).mp
        (Nat.prime_two.dvd_of_dvd_pow d)
      subst p
      exact Or.inl rfl
    · rintro (rfl|⟨m,_,_⟩)
      · exact bm
      exact m
  have one : k (b n)=1 := by
    unfold k
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣b n+1),pow_zero]
  obtain ⟨den,num,q⟩ := totals hn
  rw [complete,Finset.prod_insert absent] at den num q
  rw [one,one_mul] at q
  change Q n t=2*b n at q
  change b n*B n t=n at den
  change (b n+1)*A n t=2*n at num
  refine ⟨q,?_,?_⟩
  · rw [q,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    apply Nat.eq_of_mul_eq_mul_left (by exact Finset.prod_pos (fun _ _ => by omega) : 0<A n t)
    rw [invariant hn hs bound,q,mul_assoc,den,mul_comm (A n t),num]
  · rw [q,Nat.mul_div_cancel_left _ (by decide : 0<2),mul_comm,den]

/-- The lower bound on the next odd row uses the exact decomposition only for
earlier rows. There is no upper bound on x among the hypotheses. -/
theorem continuation {n t x L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : Unsplit n L)
    (bound : t≤2*L+1) (xm : x∈X n) (xo : Odd x) (next : before n x=before n t) :
    max 2 (Q n t) ≤ b n ∧ Q n t*(x+1)<2*T n t*x ∧ Q n t<2*T n t ∧
    Q n t/(2*T n t-Q n t)<x := by
  have inv := invariant hn hs bound
  have le : Q n (x+1)≤2*b n := by
    rw [←(totals hn).2.2]
    exact Nat.le_of_dvd (Finset.prod_pos (fun z _ => by unfold k; positivity))
      (Finset.prod_dvd_prod_of_subset _ _ k (Finset.filter_subset _ _))
  obtain ⟨q,_,a,d⟩ := update hn xm xo
  have lt := strict hn (x+1)
  rw [q,Q,next] at le
  rw [a,d,A,B,next] at lt
  change k x*Q n t≤2*b n at le
  change (x+1)*A n t<2*(x*B n t) at lt
  have gap : Q n t*(x+1)<2*T n t*x := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B n t)
    calc
      _ = (x+1)*(Q n t*B n t) := by ac_rfl
      _ = ((x+1)*A n t)*T n t := by rw [←inv]; ac_rfl
      _ < 2*(x*B n t)*T n t := Nat.mul_lt_mul_of_pos_right lt (T_pos hn)
      _ = _ := by ac_rfl
  have small : Q n t<2*T n t := by
    by_contra! bad
    have := Nat.mul_le_mul_right x bad
    rw [mul_add,mul_one] at gap
    omega
  refine ⟨max_le (binary hn).2.2 ?_,gap,small,?_⟩
  · exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (k_ge xo)).trans le) (by decide)
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt small)).mpr
  rw [Nat.mul_sub,mul_comm x,mul_comm x]
  rw [mul_add,mul_one] at gap
  omega

end UnsplitPrefix

/- Multiplicative cancellation over all remaining odd powers. A full incoming
divisor can be chosen independently at each target because it never repeats. -/
namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalPrimePowerInventory

def late (n t : ℕ) := (X n).filter (fun x => Odd x ∧ t≤x)
def roots (n t : ℕ) := (late n t).filter (fun x => used n x=∅)
def euler (x : ℕ) := ((x:ℚ)+1)/x
def env (x : ℕ) := ((x:ℚ)+1)/(x-1)
def spare (x : ℕ) := (x:ℚ)/(x-1)
def w (z h : ℕ) := max z (2*h-1)
private def allow (z t h : ℕ) := if h<t then env (w z h) else spare h

theorem mem_late {n t x : ℕ} : x∈late n t ↔ x∈X n ∧ Odd x ∧ t≤x :=
  Finset.mem_filter

theorem mem_roots {n t x : ℕ} : x∈roots n t ↔ x∈late n t ∧ used n x=∅ :=
  Finset.mem_filter

theorem env_one {x : ℕ} (lo : 2≤x) : 1≤env x := by
  have hi : (2:ℚ)≤x := by exact_mod_cast lo
  exact (one_le_div (by linarith : 0<(x:ℚ)-1)).mpr (by linarith)

private theorem spare_one {x : ℕ} (lo : 2≤x) : 1 ≤ spare x := by
  have hi : (2:ℚ)≤x := by exact_mod_cast lo
  exact (one_le_div (by linarith : 0<(x:ℚ)-1)).mpr (by linarith)

private theorem supply {n t y h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ym : y∈late n t) (m : h∈used n y) :
    h∈heads n t ∪ late n t ∧ 2*h≤y+1 := by
  obtain ⟨xm,xo,lo⟩ := mem_late.mp ym
  obtain ⟨hm,ho,d⟩ := mem_used.mp m
  have two : 2∣y+1 := by have := Nat.odd_iff.mp xo; omega
  refine ⟨?_,Nat.le_of_dvd (Nat.succ_pos y)
    (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd two d)⟩
  by_cases small : h<t
  · apply Finset.mem_union_left
    refine mem_heads.mpr ⟨mem_before.mpr ⟨hm,ho,small⟩,fun a am => ?_⟩
    obtain ⟨ma,_,lt⟩ := mem_before.mp am
    exact Finset.disjoint_left.mp (UnsplitPrefix.disjoint hn xm ma (by omega)) m
  exact Finset.mem_union_right _ (mem_late.mpr ⟨hm,ho,by omega⟩)

private theorem price {y t h z : ℕ} (lo : 3≤z) (hz : z≤y)
    (large : 2≤h) (d : 2*h≤y+1) : env y ≤ allow z t h := by
  have yl : (2:ℚ)≤y := by exact_mod_cast (by omega : 2≤y)
  have hl : (2:ℚ)≤h := by exact_mod_cast large
  unfold allow env spare
  split
  · have wl : (2:ℚ)≤w z h := by exact_mod_cast (by unfold w; omega : 2≤w z h)
    have wy : (w z h:ℚ)≤y := by exact_mod_cast (by unfold w; omega : w z h≤y)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · have hy : 2*(h:ℚ)≤y+1 := by exact_mod_cast d
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

private theorem paid {n t z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : 3≤z) (hz : ∀ y∈late n t, z≤y) :
    (∏ y∈late n t \ roots n t,env y) ≤
      (∏ h∈heads n t,env (w z h))*(∏ y∈late n t,spare y) := by
  classical
  let S := late n t \ roots n t
  let U := heads n t ∪ late n t
  have choose_one (y : ℕ) (m : y∈S) : ∃ h, h∈used n y := by
    obtain ⟨ym,no⟩ := Finset.mem_sdiff.mp m
    exact Finset.nonempty_iff_ne_empty.mpr (fun e => no (mem_roots.mpr ⟨ym,e⟩))
  choose! f good using choose_one
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ma b mb e
    by_contra ne
    have xa := (mem_late.mp (Finset.mem_sdiff.mp ma).1).1
    have xb := (mem_late.mp (Finset.mem_sdiff.mp mb).1).1
    exact Finset.disjoint_left.mp (UnsplitPrefix.disjoint hn xa xb ne) (good a ma)
      (e.symm ▸ good b mb)
  have edge (y : ℕ) (m : y∈S) : f y∈U ∧ 2*f y≤y+1 :=
    supply hn (Finset.mem_sdiff.mp m).1 (good y m)
  have sub : S.image f ⊆ U := by
    intro h hm
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp hm
    exact (edge y m).1
  have large (h : ℕ) (m : h∈U) : 2≤h := by
    apply (inventory hn).2.2.1
    apply List.mem_toFinset.mp
    rcases Finset.mem_union.mp m with hm|hm
    · exact (mem_before.mp (mem_heads.mp hm).1).1
    exact (mem_late.mp hm).1
  have one (h : ℕ) (m : h∈U) : 1≤allow z t h := by
    unfold allow
    split
    · exact env_one (by unfold w; omega)
    exact spare_one (large h m)
  have dj : Disjoint (heads n t) (late n t) := by
    refine Finset.disjoint_left.mpr (fun y ym yl => ?_)
    exact (mem_before.mp (mem_heads.mp ym).1).2.2.not_ge (mem_late.mp yl).2.2
  calc
    _ ≤ ∏ y∈S,allow z t (f y) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro y m
        have := hz y (Finset.mem_sdiff.mp m).1
        exact zero_le_one.trans (env_one (by omega))
      intro y m
      exact price lo (hz y (Finset.mem_sdiff.mp m).1) (large _ (edge y m).1) (edge y m).2
    _ = ∏ h∈S.image f, allow z t h := (Finset.prod_image inj).symm
    _ ≤ ∏ h∈U,allow z t h := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun h m => zero_le_one.trans (one h (sub m))) (fun h m _ => one h m)
    _ = _ := by
      rw [Finset.prod_union dj]
      congr 1
      · exact Finset.prod_congr rfl (fun h m => if_pos (mem_before.mp (mem_heads.mp m).1).2.2)
      exact Finset.prod_congr rfl (fun h m => if_neg (mem_late.mp m).2.2.not_gt)

theorem telescope {n t z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : 3≤z) (hz : ∀ y∈late n t, z≤y) :
    (∏ y∈late n t,euler y) ≤
      (∏ y∈roots n t,env y)*(∏ h∈heads n t,env (w z h)) := by
  have big (y : ℕ) (m : y∈late n t) : 2≤y := by have := hz y m; omega
  have pos : 0<∏ y∈late n t,spare y :=
    zero_lt_one.trans_le (Finset.one_le_prod (fun y m => spare_one (big y m)))
  have sub : roots n t ⊆ late n t := Finset.filter_subset _ _
  have nn : 0≤∏ y∈roots n t,env y :=
    zero_le_one.trans (Finset.one_le_prod (fun y m => env_one (big y (sub m))))
  apply le_of_mul_le_mul_right _ pos
  rw [←Finset.prod_mul_distrib,mul_assoc]
  calc
    _ = ∏ y∈late n t,env y := by
      refine Finset.prod_congr rfl ?_
      intro y m
      unfold env euler spare
      rw [div_mul_div_cancel₀ (by exact_mod_cast (by have := big y m; omega : y≠0) : (y:ℚ)≠0)]
    _ = (∏ y∈roots n t,env y)*(∏ y∈late n t \ roots n t,env y) :=
      by rw [mul_comm,Finset.prod_sdiff sub]
    _ ≤ _ := mul_le_mul_of_nonneg_left (paid hn lo hz) nn

end UnsplitPrefix

/- All non-dyadic roots are supported by actual split primes. -/
namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalPrimePowerInventory PhysicalSourceFlow SourceFlowCount

private def half (x : ℕ) := (x+1)/2
private def dyad (x : ℕ) : Prop := ∃ e : ℕ, x+1=2^e

private theorem halves {n t x : ℕ} (m : x∈roots n t) : 2*half x=x+1 :=
  Nat.mul_div_cancel' (by have := Nat.odd_iff.mp (mem_late.mp (mem_roots.mp m).1).2.1; omega)

theorem prime_at_root {n t x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m : x∈roots n t) (pr : p.Prime) (ne : p≠2) (d : p∣x+1) :
    p∈splitPrimes n := by
  obtain ⟨lm,empty⟩ := mem_roots.mp m
  have xm := (mem_late.mp lm).1
  have den : p∣n := by
    have total := (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) xm)
    rw [(totals hn).2.1] at total
    exact (pr.dvd_mul.mp (d.trans total)).resolve_left
      (mt (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ne)
  have pm := Nat.mem_primeFactors.mpr ⟨pr,den,hn.2.ne'⟩
  refine Finset.mem_filter.mpr ⟨pm,ne,(odd_sink hn pm ne).mp ?_⟩
  by_contra nz
  obtain ⟨y,ym⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨ym,div⟩ := Finset.mem_filter.mp ym
  have mem : p^n.factorization p∈used n y := mem_used.mpr ⟨List.mem_toFinset.mpr
    (PhysicalPrimePowerInventory.mem_iff.mpr ⟨p,pm,rfl⟩),(pr.odd_of_ne_two ne).pow,div⟩
  by_cases eq : x=y
  · subst y
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  have cp := permanent hn ym mem xm eq
  exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt
    (dvd_pow_self p (pr.factorization_pos_of_dvd hn.2.ne' den).ne') d) cp

private theorem marked_half {n t x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (m : x∈roots n t) (no : ¬dyad x) : ∃ p∈splitPrimes n, p∣half x := by
  have two : 2∣x+1 := ⟨half x,(halves m).symm⟩
  have tm : 2∈(x+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,by omega⟩
  by_contra h
  have only : (x+1).primeFactors={2} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro pm
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp pm
      by_contra ne
      refine h ⟨p,prime_at_root hn m pr ne d,?_⟩
      rw [←halves m] at d
      exact (pr.dvd_mul.mp d).resolve_left (mt (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ne)
    · rintro rfl
      exact tm
  apply no
  refine ⟨(x+1).factorization 2,?_⟩
  have eq := Nat.prod_primeFactors_pow_factorization (by omega : x+1≠0)
  rw [only,Finset.prod_singleton] at eq
  exact eq

private theorem threshold {x r z : ℕ} (hz : z≤x) (rp : ∃ e:ℕ, r=2^e)
    (rz : r≤2*z) (dy : dyad x) : r≤x+1 := by
  obtain ⟨i,hi⟩ := rp
  obtain ⟨j,hj⟩ := dy
  by_contra! lt
  have ji : j < i := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have bound : 2*(x+1)≤r := by
    rw [hi,hj,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) ji
  omega

theorem root_product {n t z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : SplitReciprocal.mass (splitPrimes n) ≤ 1/(10^12:ℚ))
    (lo : 3≤z) (hz : ∀ x∈late n t,z≤x) (rr : 4≤r)
    (rp : ∃ e:ℕ, r=2^e) (rz : r≤2*z) :
    (∏ x∈roots n t,env x) ≤ ((10^12-1 : ℚ)/(10^12-3))*((r:ℚ)^3/((r-2)*(r-1)^2)) := by
  classical
  let S := (roots n t).filter dyad
  let F := roots n t \ S
  let R := F.image half
  have info {x : ℕ} (m : x∈F) : x∈roots n t ∧ ¬dyad x := by
    obtain ⟨xm,h⟩ := Finset.mem_sdiff.mp m
    exact ⟨xm,fun dy => h (Finset.mem_filter.mpr ⟨xm,dy⟩)⟩
  have hi (x : ℕ) (m : x∈roots n t) : 3≤x := lo.trans (hz _ (mem_roots.mp m).1)
  have inj : Set.InjOn half (↑F : Set ℕ) := by
    intro x m y h eq
    have := halves (info m).1
    have := halves (info h).1
    omega
  have eq : (∏ x∈roots n t,env x) =
      (∏ m∈R, (m:ℚ)/(m-1)) * (∏ x∈S, ((x:ℚ)+1)/(x-1)) := by
    have sub : S ⊆ roots n t := Finset.filter_subset _ _
    rw [←Finset.prod_sdiff (f:=env) sub,Finset.prod_image inj]
    apply congrArg (· * ∏ x∈S,env x)
    refine Finset.prod_congr rfl ?_
    intro x m
    have ht : 2*(half x : ℚ)=x+1 := by exact_mod_cast halves (info m).1
    have xl : (3:ℚ)≤x := by exact_mod_cast hi x (info m).1
    unfold env
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    nlinarith
  rw [eq]
  refine RootTail.combined R (splitPrimes n) S rr ?_ ?_ ?_ ?_ ?_ small
  · intro x m
    obtain ⟨xm,d⟩ := Finset.mem_filter.mp m
    exact threshold (hz _ (mem_roots.mp xm).1) rp rz d
  · exact fun x m => (Finset.mem_filter.mp m).2
  · intro y ym
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp ym
    have := hi x (info m).1
    have := halves (info m).1
    omega
  · intro y ym
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp ym
    exact marked_half hn (info m).1 (info m).2
  · intro y ym p pr d
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp ym
    apply or_iff_not_imp_left.mpr
    intro ne
    exact prime_at_root hn (info m).1 pr ne
      (d.trans (by rw [←halves (info m).1]; exact dvd_mul_left _ _))

end UnsplitPrefix

/- The rational tail inequality, with the actual binary Euler factor. -/
namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalPrimePowerInventory PhysicalSourceFlow

private theorem euler_prod (S : Finset ℕ) :
    (∏ y∈S,euler y) = ((∏ y∈S,(y+1):ℕ):ℚ)/((∏ y∈S,y:ℕ):ℚ) := by
  simp only [euler,Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_add,Nat.cast_one]

private theorem euler_factor {n t L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (bound : t≤2*L+1) :
    2 = (Q n t:ℚ)/T n t * euler (b n) * ∏ y∈late n t,euler y := by
  obtain ⟨bm,bd,_⟩ := binary hn
  have odd (x : ℕ) (m : x∈before n t ∪ late n t) : Odd x := by
    rcases Finset.mem_union.mp m with u|u
    · exact (mem_before.mp u).2.1
    exact (mem_late.mp u).2.1
  have absent : b n∉before n t ∪ late n t := fun m => by
    have := Nat.odd_iff.mp (odd _ m)
    omega
  have complete : X n=insert (b n) (before n t ∪ late n t) := by
    ext x
    rw [Finset.mem_insert,Finset.mem_union,mem_before,mem_late]
    constructor
    · intro xm
      by_cases o : Odd x
      · exact Or.inr ((lt_or_ge x t).imp (fun l => ⟨xm,o,l⟩) (fun l => ⟨xm,o,l⟩))
      have d : 2∣x := by rw [Nat.odd_iff] at o; omega
      obtain ⟨p,pm,rfl⟩ := PhysicalPrimePowerInventory.mem_iff.mp (List.mem_toFinset.mp xm)
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors pm)).mp
        (Nat.prime_two.dvd_of_dvd_pow d)
      subst p
      exact Or.inl rfl
    · rintro (rfl|⟨m,_,_⟩|⟨m,_,_⟩)
      · exact bm
      · exact m
      exact m
  have dj : Disjoint (before n t) (late n t) :=
    Finset.disjoint_left.mpr (fun y m h => (mem_before.mp m).2.2.not_ge (mem_late.mp h).2.2)
  have eq : (∏ y∈X n,euler y)=2 := by
    rw [euler_prod,(totals hn).1,(totals hn).2.1,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.2.ne')
  have mass : (∏ y∈before n t,euler y)=(Q n t:ℚ)/T n t := by
    rw [euler_prod]
    change (A n t:ℚ)/B n t = _
    have bp : 0<(B n t:ℚ) := by exact_mod_cast B_pos hn
    have tp : 0<(T n t:ℚ) := by exact_mod_cast T_pos hn
    apply (div_eq_div_iff bp.ne' tp.ne').mpr
    exact_mod_cast invariant hn hs bound
  rw [complete,Finset.prod_insert absent,Finset.prod_union dj,mass] at eq
  exact eq.symm.trans (by ac_rfl)

theorem binary_lower {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (more : ∃ x∈X n, Odd x ∧ t≤x) : max 2 (Q n t) ≤ b n := by
  obtain ⟨x,xm,xo,xt⟩ := more
  have sub : insert x (before n t) ⊆ X n :=
    Finset.insert_subset_iff.mpr ⟨xm,Finset.filter_subset _ _⟩
  have le : (∏ y∈insert x (before n t),k y) ≤ 2*b n := by
    rw [←(totals hn).2.2]
    exact Nat.le_of_dvd (Finset.prod_pos (fun z _ => by unfold k; positivity))
      (Finset.prod_dvd_prod_of_subset _ _ k sub)
  rw [Finset.prod_insert (fun m => (mem_before.mp m).2.2.not_ge xt)] at le
  exact max_le (binary hn).2.2
    (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (k_ge xo)).trans le) (by decide))

theorem tail_rat {n t L z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (bound : t≤2*L+1)
    (small : SplitReciprocal.mass (splitPrimes n) ≤ 1/(10^12:ℚ))
    (lo : 3≤z) (hz : ∀ x∈X n, Odd x → t≤x → z≤x) (more : ∃ x∈X n, Odd x ∧ t≤x)
    (rr : 4≤r) (rp : ∃ e:ℕ, r=2^e) (rz : r≤2*z) :
    2 ≤ (Q n t:ℚ)/T n t * euler (max 2 (Q n t)) *
      (((10^12-1:ℚ)/(10^12-3))*((r:ℚ)^3/((r-2)*(r-1)^2))*
        ∏ h∈heads n t,env (w z h)) := by
  have late_lo (y : ℕ) (m : y∈late n t) : z≤y := by
    obtain ⟨ym,o,l⟩ := mem_late.mp m
    exact hz y ym o l
  have eb : euler (b n) ≤ euler (max 2 (Q n t)) := by
    have hi : ((max 2 (Q n t):ℕ):ℚ) ≤ b n := by exact_mod_cast binary_lower hn more
    have low : (2:ℚ) ≤ ((max 2 (Q n t) : ℕ):ℚ) := by exact_mod_cast le_max_left 2 (Q n t)
    unfold euler
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have nn : 0≤∏ h∈heads n t,env (w z h) := zero_le_one.trans
    (Finset.one_le_prod (fun h _ => env_one (by unfold w; omega)))
  refine (euler_factor hn hs bound).le.trans ?_
  apply mul_le_mul (mul_le_mul_of_nonneg_left eb (by positivity))
  · exact (telescope hn lo late_lo).trans
      (mul_le_mul_of_nonneg_right (root_product hn small lo late_lo rr rp rz) nn)
  · exact Finset.prod_nonneg (fun x _ => by unfold euler; positivity)
  · unfold euler
    positivity

end UnsplitPrefix

/- Integer version of the tail test used by the prefix search. -/
namespace UnsplitPrefix
open Finset PrimeFlowSupport PhysicalSourceFlow

private theorem clear_products {q t c r u v : ℕ} (tp : 0<t) (cp : 0<c)
    (rr : 4≤r) (vp : 0<v)
    (h : 2 ≤ (q:ℚ)/t * euler c *
      (((10^12-1:ℚ)/(10^12-3))*((r:ℚ)^3/((r-2)*(r-1)^2))*((u:ℚ)/v))) :
    2*t*(r-2)*(r-1)*(r-1)*c*(10^12-3)*v ≤ q*r*r*r*(c+1)*(10^12-1)*u := by
  have rp : (4:ℚ)≤r := by exact_mod_cast rr
  have r2 : 0<(r:ℚ)-2 := by linarith
  have r1 : 0<(r:ℚ)-1 := by linarith
  have big : 0<(10^12-3:ℚ) := by norm_num
  unfold euler at h
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    le_div_iff₀ (by positivity)] at h
  have hc : (2:ℚ)*t*((r-2:ℕ):ℚ)*((r-1:ℕ):ℚ)*((r-1:ℕ):ℚ)*c*((10^12-3:ℕ):ℚ)*v ≤
      (q:ℚ)*r*r*r*(c+1)*((10^12-1:ℕ):ℚ)*u := by
    rw [Nat.cast_sub (by omega : 2≤r),Nat.cast_sub (by omega : 1≤r),
      Nat.cast_sub (by decide : 3≤10^12),Nat.cast_sub (by decide : 1≤10^12)]
    push_cast
    calc
      _ = (2:ℚ)*(t*c*((10^12-3)*((r-2)*(r-1)^2)*v)) := by ring
      _ ≤ (q:ℚ)*(c+1)*((10^12-1)*r^3*u) := h
      _ = _ := by ring
  exact_mod_cast hc

theorem tail {n t L z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : Unsplit n L) (bound : t≤2*L+1)
    (small : SplitReciprocal.mass (splitPrimes n) ≤ 1/(10^12:ℚ))
    (lo : 3≤z) (hz : ∀ x∈X n, Odd x → t≤x → z≤x) (more : ∃ x∈X n, Odd x ∧ t≤x)
    (rr : 4≤r) (rp : ∃ e:ℕ, r=2^e) (rz : r≤2*z) :
    let b0 := max 2 (Q n t)
    2*T n t*(r-2)*(r-1)*(r-1)*b0*(10^12-3)*(∏ h∈heads n t,(max z (2*h-1)-1)) ≤
      Q n t*r*r*r*(b0+1)*(10^12-1)*(∏ h∈heads n t,(max z (2*h-1)+1)) := by
  have vp : 0 < ∏ h∈heads n t,(w z h-1) := Finset.prod_pos (fun h _ => by unfold w; omega)
  have eq : (∏ h∈heads n t,env (w z h)) =
      ((∏ h∈heads n t,(w z h+1):ℕ):ℚ) / ((∏ h∈heads n t,(w z h-1):ℕ):ℚ) := by
    simp only [env,Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro h _
    rw [Nat.cast_sub (by unfold w; omega),Nat.cast_one]
  have h := tail_rat hn hs bound small lo hz more rr rp rz
  rw [eq] at h
  exact clear_products (T_pos hn) (by omega) rr vp h

end UnsplitPrefix

/- A proof certificate for a finite Euler search. The integers in a Plan
are hints only. Each upper bound and composite witness must pass the test. -/
namespace SplitCheck

abbrev Test := ℕ → ℕ → ℕ → ℕ → List ℕ → Bool

def done (q d b : ℕ) : Bool :=
  q < 4 || d != q/2+1 || b*(q/2)==6 || b*(q/2)==60 || b*(q/2)==87360

def stop (z r q d : ℕ) (hs : List ℕ) : Bool :=
  let u := max 2 q
  decide (q*r*r*r*(u+1)*(10^12-1)*(hs.map (fun h => max z (2*h-1)+1)).prod <
    2*d*(r-2)*(r-1)*(r-1)*u*(10^12-3)*(hs.map (fun h => max z (2*h-1)-1)).prod)

def scalars (next : Test) (lo z q d b f : ℕ) (rs : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, k =>
    let x := k*f-1
    if z ≤ x then true else
    (if lo ≤ x ∧ x.gcd b = 1 then next (x+1) (k*q) (d/f*x) (x*b) (x::rs) else true) &&
      scalars next lo z q d b f rs fuel (2*k)

def branches (next : Test) (lo z q d b : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], f, rs => scalars next lo z q d b f rs 40 2
  | h::hs, f, rs =>
    branches next lo z q d b hs f (h::rs) &&
    (if 2*(h*f) ≤ z then branches next lo z q d b hs (h*f) rs else true)

def layer (z j : ℕ) (next : Test) : Test := fun t q d b hs =>
  done q d b && decide (3≤z ∧ z≤10^12 ∧ 2≤j ∧ 2^j≤2*z) &&
  stop z (2^j) q d hs &&
  (let lo := max (max t 3) (q/(2*d-q)+1)
   if z≤lo then true else branches next lo z q d b hs 1 [])

def reject (m t : ℕ) : Bool :=
  let x := t-1
  decide (1 < m ∧ 1 < x/m ∧ x%m=0 ∧ m.gcd (x/m)=1)

inductive Plan where
  | fail
  | composite (m : ℕ)
  | select (t : ℕ) (yes no : Plan)
  | node (z j : ℕ) (more : Plan)

def run : Plan → Test
  | .fail => fun _ _ _ _ _ => false
  | .composite m => fun t _ _ _ _ => reject m t
  | .select s yes no => fun t q d b hs =>
    if t=s then run yes t q d b hs else run no t q d b hs
  | .node z j more => layer z j (run more)

end SplitCheck

/- Soundness of the product-subset scan and the dyadic multiplier scan. -/
namespace SplitCheck

variable {next : Test} {lo z q d b f : ℕ} {rs : List ℕ}

theorem take_scale {fuel u : ℕ} (ok : scalars next lo z q d b f rs fuel u = true)
    {e : ℕ} (pos : 0<z) (size : e<fuel) (hi : u*2^e*f≤z)
    (low : lo≤u*2^e*f-1) (cop : (u*2^e*f-1).gcd b=1) :
    let k := u*2^e
    let x := k*f-1
    next (x+1) (k*q) (d/f*x) (x*b) (x::rs)=true := by
  induction fuel generalizing e u with
  | zero => omega
  | succ fuel ih =>
    have lb := Nat.mul_le_mul_right f (Nat.le_mul_of_pos_right u (by positivity : 0<2^e))
    rw [scalars,if_neg (show ¬z≤u*f-1 by omega),Bool.and_eq_true] at ok
    cases e with
    | zero =>
      simp only [pow_zero,mul_one] at low cop ⊢
      simpa only [if_pos (And.intro low cop)] using ok.1
    | succ e =>
      have step : u*2^(e+1)=2*u*2^e := by rw [pow_succ]; ac_rfl
      simp only [step] at hi low cop ⊢
      exact ih ok.2 (by omega) hi low cop

theorem subset (sel : ℕ → Bool) (hs : List ℕ) (k : ℕ) (kp : 2≤k) (positive : ∀ x∈hs, 0<x)
    (ok : branches next lo z q d b hs f rs=true)
    (hi : k*((hs.filter sel).prod*f)≤z) :
    scalars next lo z q d b ((hs.filter sel).prod*f)
      ((hs.filter fun x => !sel x).reverse ++ rs) 40 2=true := by
  induction hs generalizing f rs with
  | nil => simpa [branches] using ok
  | cons h hs ih =>
    rw [branches,Bool.and_eq_true] at ok
    cases he : sel h with
    | false =>
      simp only [List.filter_cons,he,Bool.false_eq_true,↓reduceIte,Bool.not_false,
        List.reverse_cons,List.append_assoc,List.singleton_append] at hi ⊢
      exact ih (fun x m => positive x (by simp [m])) ok.1 hi
    | true =>
      simp only [List.filter_cons,he,↓reduceIte,Bool.not_true,Bool.false_eq_true,
        List.prod_cons] at hi ⊢
      have eq : h*(hs.filter sel).prod*f=(hs.filter sel).prod*(h*f) := by ac_rfl
      rw [eq] at hi ⊢
      have pos : 0<(hs.filter sel).prod := by
        exact List.prod_pos (fun a m => positive a (List.mem_cons_of_mem _ (List.mem_filter.mp m).1))
      have bound : 2*(h*f)≤z :=
        (Nat.mul_le_mul kp (Nat.le_mul_of_pos_left _ pos)).trans hi
      exact ih (fun x m => positive x (by simp [m])) (by simpa only [if_pos bound] using ok.2) hi

theorem no_factor {t m : ℕ} (pp : IsPrimePow (t-1)) (bad : reject m t=true) : False := by
  obtain ⟨a,c,pr,_,eq⟩ := (isPrimePow_nat_iff _).mp pp
  simp only [reject,decide_eq_true_eq] at bad
  obtain ⟨gt,hi,rem,gcd⟩ := bad
  have divides : m∣t-1 := Nat.dvd_of_mod_eq_zero rem
  have same {v : ℕ} (large : 1 < v) (dv : v∣t-1) : a∣v := by
    obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd large.ne'
    have d := pv.trans dv
    rw [←eq] at d
    rwa [←(Nat.prime_dvd_prime_iff_eq hp pr).mp (hp.dvd_of_dvd_pow d)]
  exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt (same gt divides) (same hi (Nat.div_dvd_of_dvd divides)) gcd

end SplitCheck

/- Every physical continuation below the proved bound occurs in the scan. -/
namespace SplitCheck
open PrimeFlowSupport UnsplitPrefix PhysicalPrimePowerInventory Finset
open PhysicalSourceFlow SplitReciprocal

def Outcome (n : ℕ) := n=6 ∨ n=60 ∨ n=87360

abbrev L : ℕ := 10^12

theorem absent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (tiny : mass (splitPrimes n) < 1/(10^12 : ℚ)) : Unsplit n L := by
  intro p pr odd low split
  obtain ⟨x,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) split)
  obtain ⟨xm,dv⟩ := Finset.mem_filter.mp m
  have mul : p∣2*n := dv.trans (by
    rw [←(totals hn).2.1]
    exact Finset.dvd_prod_of_mem (fun y => y+1) xm)
  have pn := (pr.dvd_mul.mp mul).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp odd)
  have mem : p∈splitPrimes n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩,odd,split⟩
  have single : weight p ≤ mass (splitPrimes n) :=
    single_le_sum (f:=weight) (fun x _ => by unfold weight; positivity) mem
  have v : (p:ℚ)≤10^12 := by exact_mod_cast low
  have pp : 0<(p:ℚ) := by exact_mod_cast pr.pos
  exact tiny.not_ge ((one_div_le_one_div_of_le pp v).trans single)

def Safe (test : Test) : Prop :=
  ∀ {n t : ℕ} {hs : List ℕ}, Erdos1052.IsUnitaryPerfect n →
    mass (splitPrimes n) < 1/(10^12 : ℚ) →
    t≤L+1 → (t=0 ∨ IsPrimePow (t-1)) →
    hs.Nodup → hs.toFinset = heads n t →
    test t (Q n t) (T n t) (B n t) hs=true → Outcome n

private theorem coprime {n x t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xm : x∈X n) (next : before n x=before n t) : x.gcd (B n t)=1 := by
  change Nat.Coprime x _
  unfold B
  rw [←next]
  apply Nat.coprime_prod_right_iff.mpr
  intro y ym
  have pair := (inventory hn).2.2.2.1
  obtain ⟨m,_,lt⟩ := mem_before.mp ym
  have move := List.perm_cons_erase (List.mem_toFinset.mp xm)
  have first := (List.pairwise_cons.mp (move.pairwise_iff (fun h => Nat.Coprime.symm h) |>.mp pair)).1
  exact first y ((List.mem_erase_of_ne lt.ne).mpr (List.mem_toFinset.mp m))

theorem advance {n t x z : ℕ} {hs : List ℕ} {test : Test}
    (hn : Erdos1052.IsUnitaryPerfect n) (tiny : mass (splitPrimes n) < 1/(10^12 : ℚ))
    (nd : hs.Nodup) (set : hs.toFinset=heads n t)
    (xm : x∈X n) (xo : Odd x) (next : before n x=before n t)
    (safe : Safe test) {lo : ℕ} (low : lo≤x) (high : x<z) (zl : z≤L)
    (ok : branches test lo z (Q n t) (T n t) (B n t) hs 1 []=true) :
    Outcome n := by
  have av := available hn xm xo
  rw [show heads n x=heads n t by unfold heads; rw [next]] at av
  have pp := (inventory hn).2.1 x (List.mem_toFinset.mp xm)
  let U := used n x
  let pick (a : ℕ) := decide (a∈U)
  let keep := hs.filter (fun a => !pick a)
  let f := ∏ z∈U,z
  have pos (y : ℕ) (m : y∈hs) : 0<y := by
    have h : y∈heads n t := set ▸ List.mem_toFinset.mpr m
    have v := (inventory hn).2.2.1 y (List.mem_toFinset.mp (mem_before.mp (mem_heads.mp h).1).1)
    omega
  have chosen : (hs.filter pick).toFinset=U := by
    ext y
    simp only [List.mem_toFinset,List.mem_filter,pick,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun m => List.mem_toFinset.mp (set.symm ▸ av m))
  have rem : keep.toFinset=heads n x \ U := by
    have h : heads n x=heads n t := by unfold heads; rw [next]
    rw [h,←set]
    ext y
    simp [keep,pick]
  have fp : (hs.filter pick).prod=f := by
    have e := List.prod_toFinset (fun y : ℕ => y) (nd.filter pick)
    rw [chosen] at e
    simpa [f] using e.symm
  have eq : x+1=k x*f := physical hn (absent hn tiny) xm xo (by omega)
  obtain ⟨e,ke⟩ : ∃ e : ℕ, k x=2*2^e := by
    unfold k
    have kp := k_ge xo
    unfold k at kp
    cases h : (x+1).factorization 2 with
    | zero => rw [h,pow_zero] at kp; omega
    | succ e => exact ⟨e,pow_succ' _ _⟩
  have kp := k_ge xo
  have size : e<40 := by
    by_contra! le
    have h : 2^40≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide) le
    have h1 : 1≤f := by by_contra! no; rw [show f=0 by omega,mul_zero] at eq; omega
    have := Nat.le_mul_of_pos_right (k x) h1
    unfold L at zl
    omega
  have scales := subset pick hs (k x) kp pos ok (by rw [fp,mul_one,←eq]; omega)
  rw [fp,mul_one,List.append_nil] at scales
  have val : 2*2^e*f-1=x := by rw [←ke,←eq]; omega
  have hit := take_scale scales (by omega) size (by rw [←ke,←eq]; omega)
    (by rwa [val]) (by rw [val]; exact coprime hn xm next)
  change test (2*2^e*f-1+1) (2*2^e*Q n t) (T n t/f*(2*2^e*f-1)) ((2*2^e*f-1)*B n t)
    ((2*2^e*f-1)::keep.reverse)=true at hit
  rw [val,←ke] at hit
  have freshx : x∉keep.reverse := by
    intro m
    have hm := List.mem_toFinset.mpr (List.mem_reverse.mp m)
    rw [rem] at hm
    exact fresh n x (mem_heads.mp (Finset.mem_sdiff.mp hm).1).1
  have list : (x::keep.reverse).toFinset=heads n (x+1) := by
    rw [step hn xm xo,List.toFinset_cons,List.toFinset_reverse,rem]
  have nt : T n x=T n t := by unfold T heads; rw [next]
  have nq : Q n x=Q n t := by unfold Q; rw [next]
  have nb : B n x=B n t := by unfold B; rw [next]
  obtain ⟨q,_,_,b⟩ := update hn xm xo
  apply safe hn tiny (show x+1≤L+1 by omega) (Or.inr (by simpa using pp))
    (List.nodup_cons.mpr ⟨freshx,List.nodup_reverse.mpr (nd.filter _)⟩) list
  rw [q,move hn xm xo,b,nq,nt,nb]
  exact hit

end SplitCheck

/- Generated hints. The theorem below evaluates every node with kernel reduction. -/
namespace SplitCheck

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch53 : Plan :=
  (.node 412420 19 (.select 32762 (.node 8972585 24 (.select 8321294 (.node 8388608 24 (.composite 178481)) (.select 4193408 (.composite 246671) (.select 1048352 (.composite 1039) (.select 1625984 (.composite 8513) (.select 1397762 (.node 16777216 25 (.select 2795522 (.node 36334679 26 (.select 5591042 (.node 112485778 27 (.select 11182082 (.composite 385589) (.select 67094528 (.node 134217728 28 (.select 134189054 (.composite 131687) (.select 100709384 (.composite 977761) (.composite 572213)))) (.select 100709384 (.composite 977761) (.composite 877651))))) (.select 4193408 (.composite 246671) (.select 32473088 (.composite 877651) (.composite 178481))))) (.select 4193408 (.composite 246671) (.select 1625984 (.composite 8513) (.select 2029568 (.node 69579223 27 (.select 64946144 (.node 71274055 27 (.node 73565363 27 .fail)) (.select 44728352 (.node 85394079 27 (.select 64946144 (.node 97048244 27 (.select 89456702 (.composite 11251) (.node 124936632 27 (.composite 11251)))) (.node 95524705 27 (.composite 11251)))) (.select 67094528 (.node 70448862 27 .fail) (.composite 178481))))) (.composite 178481)))))) (.select 2029568 (.node 16082595 24 (.select 8321294 (.node 15729744 24 (.composite 178481)) (.select 4193408 (.composite 246671) (.select 12906248 (.composite 759191) (.composite 178481))))) (.select 1040384 (.composite 61199) (.composite 178481))))))))) (.select 101624 (.composite 673) (.select 31712 (.composite 1669) (.node 587302 20 (.select 524192 (.composite 27589) (.select 507392 (.composite 7573) (.node 722121 20 .fail))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch89 : Plan :=
  (.node 60182 16 (.select 16382 (.node 73727 17 (.select 32762 (.node 95136 17 (.select 65522 (.node 107256 17 (.composite 1061)) (.select 34142 (.node 105509 17 (.select 68282 (.node 128943 17 .fail) (.node 131072 18 (.select 131042 (.node 131072 18 (.node 132455 18 .fail)) (.select 68282 (.node 131072 18 (.select 131042 (.node 131072 18 (.node 195738 18 (.composite 8033))) (.node 174233 18 (.composite 8033)))) (.node 132099 18 .fail)))))) (.composite 1061)))) (.node 75226 17 (.node 77866 17 .fail)))) (.select 15854 (.composite 191) (.select 34142 (.node 55772 16 .fail) (.select 12704 (.node 84773 17 (.select 16382 (.node 138549 18 (.select 32762 (.node 240077 18 (.select 65522 (.node 293939 19 (.select 131042 (.node 378938 19 (.select 262082 (.composite 1913) (.select 253664 (.composite 8747) (.select 174752 (.composite 4723) (.node 531566 20 (.select 262082 (.composite 1913) (.select 253664 (.composite 8747) (.select 174752 (.composite 4723) (.node 639655 20 .fail))))))))) (.select 101624 (.composite 673) (.select 253664 (.composite 8747) (.select 174752 (.composite 4723) (.select 88064 (.composite 1061) (.node 454696 19 (.select 253664 (.composite 8747) (.composite 4723))))))))) (.select 101624 (.composite 673) (.select 174752 (.composite 4723) (.select 88064 (.composite 1061) (.node 288092 19 (.select 253664 (.composite 8747) (.composite 4723)))))))) (.select 101624 (.composite 673) (.select 88064 (.composite 1061) (.node 175691 18 (.composite 4723)))))) (.composite 191))) (.composite 163))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch38 : Plan :=
  (.node 22641 15 (.select 7928 (.node 32768 16 (.select 15854 (.composite 191) (.select 12704 (.node 38183 16 (.composite 191)) (.select 10922 (.composite 163) branch89)))) (.select 12704 (.node 29131 15 .fail) (.select 10922 (.composite 163) (.select 4064 (.composite 239) (.select 5504 (.node 34382 16 (.select 31712 (.composite 1669) (.select 7928 (.node 65536 17 (.select 15854 (.composite 191) (.select 12704 (.node 131072 18 (.select 101624 (.composite 673) (.select 15854 (.composite 191) (.node 137133 18 .fail)))) (.node 264083 19 (.select 262112 (.node 264581 19 .fail) (.select 253664 (.composite 8747) (.select 203264 (.composite 1123) (.node 396859 19 (.select 262112 (.node 442339 19 .fail) (.select 253664 (.composite 8747) (.composite 1123))))))))))) (.select 12704 (.node 51961 16 (.composite 1669)) (.node 70861 17 (.select 16382 (.node 124880 17 (.select 32762 (.node 154292 18 (.select 65522 (.node 201815 18 (.select 131042 (.node 233318 18 (.node 286265 19 (.composite 1913))) (.node 262144 19 .fail))) (.node 201802 18 .fail))) (.composite 1669))) (.select 31712 (.composite 1669) (.node 131072 18 (.select 101624 (.composite 673) (.select 16382 branch53 (.select 31712 (.composite 1669) (.node 160248 18 .fail)))))))))))) (.node 34211 16 (.select 16382 (.node 43242 16 (.select 32762 (.node 47000 16 (.node 35832 16 .fail)) (.select 31712 (.composite 1669) (.node 34747 16 .fail)))) (.select 31712 (.composite 1669) (.select 34142 (.node 34142 16 .fail) (.select 12704 (.node 46820 16 (.select 16382 (.node 65536 17 (.select 32762 (.node 65558 17 (.node 65567 17 .fail)) (.composite 1669))) (.composite 1669))) (.composite 163))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch183 : Plan :=
  (.node 115980 17 (.select 97550 (.node 97550 17 .fail) (.select 62432 (.composite 419) (.select 15608 (.node 524288 20 (.select 499424 (.node 524288 20 (.node 589655 20 (.composite 1987))) (.select 88064 (.composite 1061) (.select 524288 (.node 556161 20 (.composite 1987)) (.node 1048576 21 (.select 780350 (.composite 41071) (.select 499424 (.node 1163031 21 (.select 550400 (.composite 1987) (.select 819200 (.composite 4289) (.node 2011574 21 (.select 1048574 (.node 2097152 22 .fail) (.select 550400 (.composite 1987) (.composite 4289))))))) (.select 550400 (.composite 1987) (.select 819200 (.composite 4289) (.node 1433992 21 (.select 1048574 (.node 1579098 21 .fail) (.select 780350 (.composite 41071) (.select 550400 (.composite 1987) (.composite 4289)))))))))))))) (.select 34400 (.composite 839) (.select 88064 (.composite 1061) (.select 51200 (.node 131072 18 (.select 102398 (.node 142009 18 (.node 262144 19 (.select 204794 (.node 262144 19 (.node 262144 19 .fail)) (.node 262144 19 .fail)))) (.select 62432 (.composite 419) (.select 88064 (.composite 1061) (.node 184956 18 .fail))))) (.node 2097152 22 (.select 1100714 (.composite 29749) (.select 1638272 (.composite 3257) (.select 409568 (.composite 487) (.select 998912 (.composite 1033) (.select 249728 (.node 25231880 25 (.select 17611424 (.composite 926917) (.select 6553088 (.composite 92297) (.select 22544384 (.composite 549863) (.composite 178481))))) (.node 4194304 23 (.select 1048574 (.node 7816257 23 (.select 1100714 (.composite 29749) (.select 6553088 (.composite 92297) (.select 1638272 (.composite 3257) (.node 8388608 24 (.select 7991294 (.composite 3019) (.select 6553088 (.composite 92297) (.composite 178481)))))))) (.select 1100714 (.composite 29749) (.select 1638272 (.composite 3257) (.select 3995648 (.node 4194304 23 .fail) (.composite 1033)))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch214 : Plan :=
  (.node 217280 18 (.select 195128 (.node 230356 18 .fail) (.select 48782 (.node 406945 19 (.select 97562 (.node 722126 20 (.select 195122 (.node 1178515 21 (.select 390242 (.composite 1081) (.select 524192 (.composite 27589) (.node 2097152 22 (.select 1048574 (.node 2512718 22 (.select 1560968 (.node 3145673 22 (.select 3121934 (.node 3153667 22 .fail) (.composite 8999))) (.composite 8999))) (.select 1560968 (.node 2100676 22 (.composite 8999)) (.composite 8999))))))) (.select 524192 (.composite 27589) (.select 524288 (.node 1048576 21 (.node 1048576 21 .fail)) (.node 2259620 22 (.select 2096768 (.composite 8999) (.select 524192 (.composite 27589) (.node 4739547 23 (.select 1048574 (.node 8388608 24 (.select 4194272 (.node 8648812 24 (.composite 178481)) (.select 2096768 (.composite 8999) (.composite 178481)))) (.select 4194272 (.node 4898762 23 .fail) (.composite 8999))))))))))) (.select 88064 (.composite 1061) (.node 731975 20 (.select 524192 (.composite 27589) (.node 1048576 21 (.node 1048576 21 .fail))))))) (.select 32762 (.node 703014 20 (.select 195128 (.node 1128414 21 (.select 390254 (.composite 13457) (.select 1048352 (.composite 1039) (.node 2097152 22 (.select 1048574 (.node 2346146 22 .fail) (.composite 1039)))))) (.select 88064 (.composite 1061) (.select 524288 (.node 1048576 21 (.select 1048574 (.node 1048576 21 .fail) (.select 1048352 (.composite 1039) (.composite 13229)))) (.node 2124097 22 (.select 1048352 (.composite 1039) (.select 780512 (.composite 13229) (.node 4281201 23 (.select 1048574 (.node 7235279 23 (.select 4194272 (.node 8388608 24 (.composite 178481)) (.select 4193408 (.composite 246671) (.composite 4639)))) (.select 4194272 (.node 4303500 23 .fail) (.select 4193408 (.composite 246671) (.select 1048352 (.composite 1039) (.select 3122048 (.composite 4639) (.composite 13229)))))))))))))) (.select 88064 (.composite 1061) (.node 289706 19 (.node 345534 19 .fail)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch137 : Plan :=
  (.node 16384 15 (.select 3050 (.node 28348 15 (.select 24392 (.node 32028 15 .fail) (.select 5504 (.node 73069 17 (.node 137788 18 (.select 48782 (.node 262144 19 (.select 97562 (.node 524288 20 (.select 195122 (.node 868995 20 (.select 390242 (.composite 1081) (.node 1303360 21 (.node 1483607 21 .fail)))) (.select 524288 (.node 676385 20 .fail) (.node 1497595 21 (.select 195122 (.node 10902251 24 (.select 6243872 (.node 15377201 24 (.composite 178481)) (.select 1560968 (.node 67108864 27 (.select 67108352 (.node 67108864 27 .fail) (.select 16777088 (.composite 236297) (.composite 178481)))) (.select 4194272 (.node 16777216 25 (.select 6243872 (.node 22142108 25 (.composite 178481)) (.composite 178481))) (.composite 178481))))) (.node 2620588 22 (.node 3811205 22 .fail))))))) (.node 524288 20 (.node 703045 20 .fail)))) (.node 262144 19 (.node 262144 19 .fail))))) (.node 65536 17 (.select 16382 (.node 112459 17 (.select 32762 (.node 157529 18 (.select 65522 (.node 262144 19 (.select 131042 (.node 262876 19 (.select 262082 (.composite 1913) (.node 524288 20 (.select 262082 (.composite 1913) (.node 526485 20 .fail))))) (.select 88064 (.composite 1061) (.node 350473 19 .fail)))) (.select 88064 (.composite 1061) (.node 262144 19 .fail)))) (.select 24392 branch214 (.composite 1061)))) (.node 81745 17 (.node 113422 17 (.select 97562 (.node 123457 17 .fail) (.composite 1061))))))))) (.select 7808 (.composite 211) (.select 1952 branch183 (.select 8600 (.node 16384 15 .fail) (.select 5504 (.node 20613 15 (.select 7808 (.composite 211) (.select 12800 (.node 28168 15 .fail) (.node 34768 16 (.select 16382 (.node 47322 16 (.select 32762 (.node 55552 16 (.select 48800 (.node 48800 16 .fail) (.node 58019 16 .fail))) (.node 57135 16 (.select 32762 (.node 65536 17 (.select 65522 (.node 65536 17 .fail) (.node 65536 17 (.node 65536 17 .fail)))) (.node 60650 16 .fail))))) (.select 31232 (.node 36132 16 .fail) (.node 52642 16 (.select 16382 (.node 65874 17 (.select 32762 (.node 87988 17 (.node 99343 17 .fail)) (.node 89460 17 (.node 131072 18 (.select 65522 (.node 135825 18 (.select 131042 (.node 137499 18 (.node 211432 18 .fail)) (.select 102392 (.composite 6023) (.node 183317 18 .fail)))) (.select 102392 (.composite 6023) (.node 135818 18 .fail))))))) (.node 65536 17 .fail))))))))) (.select 12800 (.node 16384 15 .fail) (.select 8192 (.node 22808 15 (.select 16382 (.node 26239 15 (.node 20984 15 .fail)) (.select 20984 (.node 20984 15 .fail) (.select 8600 (.node 25589 15 (.select 17198 (.composite 593) (.node 32768 16 (.select 32762 (.node 32768 16 .fail) (.select 17198 (.composite 593) (.node 32768 16 (.node 32768 16 .fail))))))) (.node 29344 15 (.select 16382 (.node 32768 16 (.select 32762 (.node 32768 16 .fail) (.select 20984 (.node 32768 16 (.node 32768 16 .fail)) (.node 32768 16 (.node 32768 16 .fail))))) (.node 20984 15 .fail))))))) (.composite 89)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch10 : Plan :=
  (.node 64 7 (.select 26 (.node 105 7 (.select 44 (.node 128 8 (.node 233 8 (.node 256 9 .fail))) (.node 249 8 (.select 62 (.node 382 9 (.select 200 (.node 512 10 (.select 398 (.node 512 10 (.node 512 10 .fail)) (.node 512 10 .fail))) (.node 677 10 (.select 488 (.node 777 10 (.composite 37)) (.node 1024 11 (.select 398 (.node 1279 11 (.select 488 (.node 1902 11 (.composite 37)) (.composite 37))) (.select 488 (.node 1190 11 (.composite 37)) (.composite 37)))))))) (.select 200 (.node 256 9 .fail) (.select 44 (.node 512 10 (.select 62 branch137 (.select 200 (.node 757 10 (.node 1024 11 (.node 1024 11 .fail))) (.node 1134 11 (.select 992 (.node 1191 11 .fail) (.select 800 (.composite 47) (.node 2647 12 (.select 398 (.node 8035 13 (.select 7874 (.node 7874 13 .fail) (.select 4064 (.composite 239) (.select 5504 (.node 8192 14 (.select 7874 (.node 7874 13 .fail) (.node 9491 14 .fail))) (.select 3968 (.node 8192 14 (.select 7934 (.node 8192 14 (.node 12208 14 (.composite 163))) (.select 4064 (.composite 239) (.select 5504 (.node 9610 14 (.select 7934 (.node 10746 14 (.node 16384 15 (.select 16382 (.node 16384 15 .fail) (.node 16384 15 (.node 16384 15 .fail))))) (.node 14237 14 (.node 14834 14 .fail)))) (.node 10759 14 .fail))))) (.select 992 branch38 (.composite 89))))))) (.select 992 (.node 3972 12 (.composite 89)) (.composite 89)))))))))) (.node 331 9 (.node 418 9 (.node 425 9 .fail))))))))) (.select 44 (.node 64 7 .fail) (.node 127 7 (.select 62 (.node 128 8 (.select 104 (.node 145 8 (.node 256 9 (.composite 41))) (.node 192 8 .fail))) (.select 104 (.node 128 8 (.node 142 8 .fail)) (.node 149 8 (.select 86 (.composite 17) (.select 62 (.node 249 8 (.select 86 (.composite 17) (.select 104 (.node 269 9 (.select 206 (.composite 41) (.node 512 10 (.select 206 (.composite 41) (.node 512 10 .fail))))) (.node 332 9 .fail)))) (.select 104 (.node 191 8 (.node 261 9 (.composite 41))) (.node 244 8 .fail)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch421 : Plan :=
  (.node 24126004 25 (.select 1825784 (.composite 107399) (.select 16777088 (.composite 236297) (.select 4194272 (.node 37667992 26 (.select 33554168 (.node 38614847 26 .fail) (.select 29212544 (.node 39982548 26 (.select 33554168 (.node 41993867 26 (.select 38845568 (.node 38845568 26 .fail) (.composite 2402063))) (.select 38845568 (.node 38845568 26 .fail) (.composite 288283)))) (.select 31422848 (.composite 288283) (.select 7855712 (.node 52280215 26 (.select 33554168 (.node 60757109 26 .fail) (.select 29212544 (.node 63675984 26 (.node 67108864 27 (.composite 3947549))) (.select 20578304 (.composite 8753) (.composite 178481))))) (.select 10208768 (.composite 6449) (.select 20578304 (.composite 8753) (.select 16646144 (.composite 147311) (.composite 178481))))))))) (.select 2427848 (.node 67108864 27 (.select 57968642 (.composite 541763) (.select 29212544 (.node 71085199 27 (.select 33292034 (.node 72307204 27 .fail) (.node 72154165 27 .fail))) (.select 33292034 (.node 67108864 27 .fail) (.select 67108352 (.node 67108864 27 .fail) (.select 16777088 (.composite 236297) (.select 16646144 (.composite 147311) (.composite 178481)))))))) (.select 7855712 (.node 27020256 25 (.select 16777088 (.composite 236297) (.select 20578304 (.composite 8753) (.composite 178481)))) (.select 3958784 (.composite 208357) (.select 10208768 (.composite 6449) (.select 2552192 (.node 60542522 26 (.select 20417528 (.composite 1570579) (.select 5104382 (.composite 28201) (.select 29212544 (.node 67108864 27 (.node 67108864 27 .fail)) (.select 16777088 (.composite 236297) (.composite 178481)))))) (.select 20578304 (.composite 8753) (.select 16646144 (.composite 147311) (.composite 178481))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch407 : Plan :=
  (.node 9009984 24 (.select 1048574 branch421 (.select 1825784 (.composite 107399) (.select 4194272 (.node 10974585 24 (.select 7855712 (.node 9536938 24 (.composite 178481)) (.select 10208768 (.composite 6449) (.composite 178481)))) (.select 2427848 (.node 10869938 24 (.select 4855694 (.composite 285629) (.select 4194272 (.node 14672481 24 (.select 4855694 (.composite 285629) (.composite 178481))) (.composite 178481)))) (.select 7855712 (.node 8388608 24 (.composite 178481)) (.select 3958784 (.composite 208357) (.select 2552192 (.node 10637893 24 (.select 5104382 (.composite 28201) (.select 4194272 (.node 14252824 24 (.select 5104382 (.composite 28201) (.composite 178481))) (.select 3958784 (.composite 208357) (.composite 178481))))) (.select 638048 (.node 4294967296 33 (.select 2026893542 (.node 4294967296 33 (.select 4053787082 (.composite 109561813) (.select 4294934528 (.composite 330379579) (.node 6375890486 33 (.select 4294967294 (.composite 464773) (.select 4053787082 (.composite 109561813) (.composite 330379579))))))) (.select 4294959104 (.composite 72795917) (.select 3529240472 (.node 4013163116 32 .fail) (.select 882310118 (.composite 67870009) (.select 2026881944 (.composite 106677997) (.select 4294934528 (.composite 330379579) (.select 1073733632 (.composite 120091) (.select 1013448704 (.composite 34946507) (.select 2147483648 (.node 5820229997 33 (.select 4294967294 (.composite 464773) (.select 4294959104 (.composite 72795917) (.select 3529240472 (.node 5350884155 33 (.select 4294967294 (.composite 464773) (.select 4294959104 (.composite 72795917) (.composite 330379579)))) (.composite 330379579))))) (.composite 2304167))))))))))) (.select 1286144 (.composite 1699) (.select 1040384 (.composite 61199) (.composite 178481))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch384 : Plan :=
  (.node 1680123 21 (.select 606962 (.node 1858566 21 (.select 1213922 (.node 2097152 22 (.node 1811528 21 .fail)) (.select 1811528 (.node 1811528 21 .fail) (.composite 61199)))) (.select 490982 (.composite 21347) (.select 559862 (.composite 32933) (.select 228224 (.node 3962043 22 (.select 1825784 (.composite 107399) (.select 2427848 (.node 3529048 22 .fail) (.select 606962 (.node 5911752 23 (.select 4855688 (.composite 34933) (.select 1213922 (.node 10418309 24 (.select 9711368 (.node 10677398 24 .fail) (.select 2427842 (.composite 186757) (.select 1825784 (.composite 107399) (.select 4194272 (.node 15109777 24 (.select 9711368 (.node 16777216 25 (.composite 147311)) (.composite 178481))) (.composite 178481)))))) (.select 1825784 (.composite 107399) (.select 4194272 (.node 6846221 23 (.composite 34933)) (.composite 61199)))))) (.select 490982 (.composite 21347) (.select 3958784 (.composite 208357) (.select 2552192 (.node 3447662 22 .fail) (.select 638048 (.node 5580722 23 (.select 1825784 (.composite 107399) (.select 4194272 (.node 6271786 23 .fail) (.composite 208357)))) (.select 1286144 (.composite 1699) (.select 1040384 (.composite 61199) branch407)))))))))) (.select 638048 (.node 1824542 21 .fail) (.select 1286144 (.composite 1699) (.select 1040384 (.composite 61199) (.node 2400831 22 (.select 1048574 (.node 2966924 22 (.select 2427848 (.node 2483842 22 .fail) (.select 1811528 (.node 2720578 22 (.node 2427848 22 .fail)) (.select 2552192 (.node 2552192 22 .fail) (.composite 1699))))) (.select 606962 (.node 2984435 22 (.select 1213922 (.node 3957352 22 (.select 2427842 (.composite 186757) (.node 4050793 22 (.composite 186757)))) (.select 1048574 (.node 4171809 22 (.select 1213922 (.node 4877804 23 (.select 2427842 (.composite 186757) (.select 4194272 (.node 5084976 23 .fail) (.node 5340160 23 (.select 2427842 (.composite 186757) (.node 5875201 23 .fail)))))) (.node 4194304 23 (.node 4194304 23 .fail)))) (.select 1811528 (.node 2670610 22 .fail) (.composite 61199))))) (.select 559862 (.composite 32933) (.select 1811528 (.node 2097152 22 .fail) (.select 638048 (.node 2914613 22 (.node 4036634 22 (.composite 208357))) (.select 1286144 (.composite 1699) (.composite 61199))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch366 : Plan :=
  (.node 9421 14 (.select 1934 (.node 17617 15 (.select 5024 (.node 31367 15 (.select 28544 (.composite 1679) (.node 51545 16 (.select 16382 (.node 65536 17 (.select 32762 (.node 75213 17 (.select 65522 (.node 78102 17 .fail) (.composite 4357))) (.select 56642 (.composite 4357) (.composite 1679)))) (.composite 1679))))) (.select 4064 (.composite 239) (.select 8192 (.node 30118 15 (.select 16382 (.node 32768 16 (.select 32762 (.node 32768 16 .fail) (.composite 1679))) (.composite 1679))) (.composite 89))))) (.select 1784 (.node 19484 15 (.select 14264 (.composite 839) (.select 1934 (.node 685283 20 (.select 606962 (.node 606962 20 .fail) (.select 490982 (.composite 21347) (.select 559862 (.composite 32933) (.select 228224 (.node 1048576 21 (.select 606962 (.node 1000690 20 .fail) (.select 490982 (.composite 21347) (.select 638048 (.node 962052 20 .fail) (.select 1040384 (.composite 61199) (.node 1371301 21 (.select 1048574 (.node 1485610 21 (.composite 1699)) (.select 606962 (.node 1417235 21 (.select 1213922 (.node 1501035 21 .fail) (.select 1048574 (.node 1605376 21 (.node 1913977 21 (.composite 107399))) (.composite 61199)))) (.select 638048 (.node 1397364 21 (.node 1571622 21 .fail)) (.select 1286144 (.composite 1699) (.composite 61199))))))))))) (.select 638048 (.node 638048 20 .fail) (.select 524288 (.node 1017901 20 (.select 606962 (.node 876385 20 .fail) (.select 559862 (.composite 32933) (.node 846606 20 .fail)))) branch384))))))) (.select 5024 (.node 32768 16 (.select 14264 (.composite 839) (.node 65536 17 (.select 16382 (.node 83347 17 (.node 111785 17 (.node 131072 18 (.select 131042 (.node 131072 18 (.node 135748 18 .fail)) (.node 134780 18 .fail))))) (.composite 839))))) (.select 4064 (.composite 239) (.select 8192 (.node 32768 16 (.select 16382 (.node 34659 16 (.node 35169 16 .fail)) (.composite 839))) (.composite 89))))))) (.select 5024 (.node 12305 14 (.node 16384 15 (.node 16384 15 .fail))) (.select 4064 (.composite 239) (.select 8192 (.node 13222 14 .fail) (.composite 89)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch364 : Plan :=
  (.node 1722 11 (.select 314 (.node 3286 12 (.select 2504 (.node 3669 12 (.node 3713 12 .fail)) (.select 1778 (.node 3056 12 (.select 2504 (.node 3728 12 .fail) (.composite 89))) (.select 1694 (.node 3192 12 (.select 2504 (.node 3828 12 .fail) (.composite 89))) (.select 968 (.node 4234 13 (.select 1934 (.node 5830 13 (.select 4382 (.composite 337) (.select 2504 (.node 8192 14 (.select 7112 (.composite 547) (.select 4064 (.composite 239) (.select 3584 (.node 8529 14 (.select 4064 (.composite 239) (.node 11530 14 .fail))) (.node 8223 14 .fail))))) (.select 4064 (.composite 239) (.select 3584 (.node 7318 13 (.composite 239)) (.composite 89)))))) (.select 2504 (.node 5369 13 (.select 4064 (.composite 239) (.node 6439 13 (.composite 239)))) (.select 1778 (.node 4522 13 (.select 1934 (.node 7410 13 (.select 2504 (.node 9168 14 (.node 14623 14 .fail)) (.composite 89))) (.select 2504 (.node 6469 13 .fail) (.composite 89)))) (.select 4064 (.composite 239) (.select 3584 (.node 4507 13 (.composite 239)) (.composite 89))))))) (.composite 89)))))) (.select 1694 (.node 1694 11 .fail) (.select 968 (.node 2048 12 (.select 1934 (.node 2048 12 (.composite 89)) (.select 1778 (.node 1778 11 .fail) (.composite 89)))) (.select 242 (.node 4096 13 (.select 3374 (.node 4096 13 (.composite 239)) (.select 1928 (.composite 47) (.select 482 (.composite 37) (.select 2198 (.node 4096 13 (.composite 239)) (.select 1778 (.node 4257 13 (.select 1928 (.composite 47) (.composite 89))) (.select 4064 (.composite 239) (.select 3584 (.node 4244 13 (.composite 239)) (.composite 89))))))))) (.node 4883 13 (.select 1784 (.node 7422 13 (.select 5024 (.node 8192 14 (.node 8827 14 .fail)) (.select 4064 (.composite 239) (.composite 89)))) (.select 4064 (.composite 239) (.select 968 branch366 (.composite 89))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch351 : Plan :=
  (.node 463 9 (.select 242 (.node 512 10 (.composite 37)) (.select 158 (.node 570 10 (.select 314 (.node 818 10 .fail) (.select 242 (.node 939 10 (.select 482 (.composite 37) (.node 1164 11 (.composite 37)))) (.node 990 10 (.select 314 (.node 1244 11 (.node 1451 11 .fail)) (.select 968 (.node 1002 10 .fail) (.node 1549 11 (.select 482 (.composite 37) (.node 3609 12 (.select 2504 (.node 4096 13 .fail) (.select 1928 (.composite 47) (.select 482 (.composite 37) (.select 1784 (.node 4096 13 (.select 2504 (.node 5038 13 .fail) (.select 1928 (.composite 47) (.composite 89)))) (.composite 89)))))))))))))) (.select 224 (.node 512 10 (.node 726 10 (.select 482 (.composite 37) (.node 785 10 .fail)))) (.node 885 10 (.select 242 (.node 1167 11 (.select 482 (.composite 37) (.node 1518 11 (.composite 97)))) (.select 632 (.node 1022 10 (.node 1024 11 .fail)) (.select 158 branch364 (.node 1227 11 (.select 968 (.node 1348 11 .fail) (.select 242 (.node 2382 12 (.select 1928 (.composite 47) (.select 482 (.composite 37) (.select 1784 (.node 2683 12 (.select 1928 (.composite 47) (.composite 89))) (.select 632 (.node 4096 13 (.select 1262 (.composite 97) (.select 1928 (.composite 47) (.select 1784 (.node 4698 13 (.select 1928 (.composite 47) (.select 4064 (.composite 239) (.composite 89)))) (.select 4064 (.composite 239) (.composite 89)))))) (.composite 89)))))) (.node 1620 11 (.select 1262 (.composite 97) (.node 2048 12 (.select 1934 (.node 2048 12 (.composite 89)) (.select 1262 (.composite 97) (.select 1784 (.node 2048 12 (.select 1934 (.node 2048 12 (.composite 89)) (.composite 89))) (.composite 89))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch329 : Plan :=
  (.node 234 8 (.select 122 (.node 256 9 (.select 242 (.node 256 9 .fail) (.select 140 (.node 256 9 (.node 256 9 .fail)) (.select 224 (.node 256 9 (.node 256 9 .fail)) (.node 452 9 (.select 242 (.node 512 10 (.composite 37)) (.select 140 (.node 512 10 (.select 278 (.node 554 10 .fail) (.node 582 10 (.select 482 (.composite 37) (.node 895 10 (.composite 37)))))) (.node 512 10 (.node 616 10 (.composite 37)))))))))) (.select 140 (.node 175 8 .fail) (.select 224 (.node 236 8 .fail) (.select 80 (.node 284 9 (.select 158 (.node 405 9 (.select 314 (.node 473 9 .fail) (.node 512 10 (.select 314 (.node 512 10 (.node 528 10 .fail)) (.node 512 10 .fail))))) (.select 122 branch351 (.select 224 (.node 328 9 .fail) (.node 512 10 (.select 254 (.composite 23) (.select 158 (.node 733 10 (.select 314 (.node 1024 11 (.select 854 (.node 854 10 .fail) (.node 1048 11 .fail))) (.select 254 (.composite 23) (.select 488 (.node 881 10 .fail) (.node 1024 11 (.select 314 (.node 1535 11 (.node 2048 12 (.select 1784 (.node 2048 12 (.composite 89)) (.composite 89)))) (.select 254 (.composite 23) (.node 1260 11 .fail)))))))) (.select 488 (.node 512 10 .fail) (.node 626 10 (.select 254 (.composite 23) (.node 691 10 (.node 725 10 .fail)))))))))))) (.node 309 9 (.select 254 (.composite 23) (.select 140 (.node 320 9 (.select 278 (.node 347 9 .fail) (.composite 23))) (.node 354 9 (.select 254 (.composite 23) (.composite 29)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch617 : Plan :=
  (.node 5961428 23 (.select 1048574 (.node 9247252 24 (.select 4193768 (.composite 102287) (.select 1243064 (.composite 13967) (.select 4194272 (.node 11328638 24 (.select 7077128 (.node 10300493 24 (.composite 178481)) (.select 7307264 (.composite 429839) (.composite 178481)))) (.select 7077128 (.node 8388608 24 (.composite 178481)) (.select 1769282 (.node 13652219 24 (.select 3538562 (.composite 272197) (.select 4193768 (.composite 102287) (.select 4194272 (.node 16777216 25 (.select 14154248 (.node 16950223 25 (.composite 11593)) (.select 16775072 (.composite 11593) (.composite 178481)))) (.composite 178481))))) (.select 2031104 (.node 14900545 24 (.select 4193768 (.composite 102287) (.select 4194272 (.node 17489435 25 (.select 16248824 (.node 17760643 25 (.composite 11593)) (.select 16775072 (.composite 11593) (.select 7307264 (.composite 429839) (.composite 178481))))) (.select 7307264 (.composite 429839) (.composite 178481))))) (.select 7307264 (.composite 429839) (.composite 178481))))))))) (.select 4193768 (.composite 102287) (.select 1048442 (.composite 61673) (.select 1243064 (.composite 13967) (.select 4194272 (.node 6509994 23 .fail) (.select 1048568 (.composite 80659) (.select 1769282 (.node 6907320 23 (.select 3538562 (.composite 272197) (.select 4193768 (.composite 102287) (.node 8239789 23 .fail)))) (.node 7891634 23 (.select 4193768 (.composite 102287) (.select 4194272 (.node 8388608 24 (.select 7307264 (.composite 429839) (.composite 178481))) (.composite 429839))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch587 : Plan :=
  (.node 1217651 21 (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1048448 (.node 1268843 21 (.select 1243064 (.composite 13967) (.composite 80659))) (.select 262112 (.node 2097152 22 (.select 2096888 (.composite 161299) (.select 524222 (.node 2904061 22 (.select 1048442 (.composite 61673) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 1769282 (.node 2593977 22 .fail) (.select 2031104 (.node 3253663 22 .fail) branch617)))))) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1769282 (.node 1836566 21 .fail) (.select 2031104 (.node 2097152 22 (.composite 161299)) (.node 3484631 22 (.select 1048574 (.node 4194304 23 (.select 2096888 (.composite 161299) (.select 1243064 (.composite 13967) (.select 4194272 (.node 4194304 23 .fail) (.select 1769282 (.node 4194304 23 (.select 3538562 (.composite 272197) (.select 2096888 (.composite 161299) (.node 4194304 23 .fail)))) (.node 4849442 23 (.select 2096888 (.composite 161299) (.node 5005830 23 .fail)))))))) (.select 2096888 (.composite 161299) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 1769282 (.node 3458276 22 (.composite 161299)) (.node 4065935 22 (.composite 161299)))))))))))))))) (.node 1903195 21 (.select 1048574 (.node 2097152 22 (.select 1243064 (.composite 13967) (.select 1769282 (.node 1836305 21 .fail) (.node 2097152 22 .fail)))) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 1048448 (.node 2097152 22 (.select 2096894 (.node 2097152 22 .fail) (.select 1048574 (.node 2242406 22 (.select 2096894 (.node 2273966 22 .fail) (.select 1243064 (.composite 13967) (.select 1769282 (.node 2097152 22 (.node 2097152 22 .fail)) (.node 2290054 22 (.node 2344036 22 .fail)))))) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 1769282 (.node 1836433 21 .fail) (.node 2097152 22 (.node 2097152 22 .fail)))))))) (.node 1769282 21 .fail)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch668 : Plan :=
  (.node 851004972 30 (.select 536866808 (.node 963794444 30 (.select 554410112 (.node 886496190 30 .fail) (.select 636452864 (.node 1073741824 31 (.select 1073733614 (.composite 37025297) (.composite 24967549))) (.composite 2304167)))) (.select 129989624 (.composite 58057) (.select 467663558 (.composite 95189) (.select 134217344 (.composite 10324411) (.select 268401152 (.composite 15788303) (.select 554410112 (.node 762373994 30 .fail) (.select 636452864 (.node 912528765 30 .fail) (.select 116916224 (.node 1619326679 31 (.select 935329784 (.composite 55019399) (.select 536866808 (.node 2147483648 32 (.select 1073733614 (.composite 37025297) (.select 935329784 (.composite 55019399) (.select 2079833984 (.node 2147483648 32 (.select 2147477504 (.node 2147483648 32 (.node 2188849808 32 .fail)) (.node 2180448307 32 .fail))) (.select 2147477504 (.node 2147483648 32 (.node 2166141867 32 .fail)) (.select 1073604608 (.composite 24967549) (.select 636452864 (.node 2445016494 32 (.select 1073733614 (.composite 37025297) (.select 935329784 (.composite 55019399) (.select 2079833984 (.node 2534001782 32 (.select 2147477504 (.node 2653397997 32 (.node 3839362375 32 .fail)) (.node 3316744565 32 .fail))) (.select 2147477504 (.node 2514700238 32 (.node 3283754617 32 .fail)) (.select 1073604608 (.composite 24967549) (.node 3017638264 32 .fail))))))) (.select 2147483648 (.node 2163008642 32 .fail) (.composite 2304167))))))))) (.select 129989624 (.composite 58057) (.select 134217344 (.composite 10324411) (.select 1073604608 (.composite 24967549) (.select 268401152 (.composite 15788303) (.select 636452864 (.node 2055048176 31 (.select 935329784 (.composite 55019399) (.composite 24967549))) (.composite 2304167))))))))) (.composite 2304167))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch650 : Plan :=
  (.node 14823436 24 (.select 1048574 (.node 151191101 28 (.select 134217344 (.composite 10324411) (.select 67100288 (.composite 2313803) (.select 16775072 (.composite 11593) (.select 67108352 (.node 186137486 28 (.select 134217344 (.composite 10324411) (.node 211138796 28 (.composite 10324411)))) (.select 16777088 (.composite 236297) (.select 56616578 (.composite 959603) (.select 16248704 (.node 474740636 29 (.select 129989624 (.composite 58057) (.select 467663558 (.composite 95189) (.select 134217344 (.composite 10324411) (.select 268401152 (.composite 15788303) (.select 67100288 (.composite 2313803) (.select 268433408 (.composite 24403037) (.select 67108352 branch668 (.select 34650632 (.composite 357223) (.select 39778304 (.composite 14771) (.node 586822397 30 (.select 129989624 (.composite 58057) (.select 134217344 (.composite 10324411) (.select 268401152 (.composite 15788303) (.select 268433408 (.composite 24403037) (.composite 2304167)))))))))))))))) (.select 34650632 (.composite 357223) (.select 39778304 (.composite 14771) (.node 160607779 28 (.composite 10324411)))))))))))) (.select 4193768 (.composite 102287) (.select 1048442 (.composite 61673) (.select 4194272 (.node 17383299 25 (.select 16777184 (.node 17509816 25 .fail) (.select 16775072 (.composite 11593) (.select 16248704 (.node 17629501 25 (.select 16777184 (.node 17856286 25 .fail) (.composite 11593))) (.select 8662658 (.node 17394942 25 (.select 17325314 (.node 17412437 25 .fail) (.select 16777184 (.node 17556556 25 (.node 17635015 25 .fail)) (.select 16775072 (.composite 11593) (.node 17707224 25 (.select 17325314 (.node 17838297 25 .fail) (.select 16777184 (.node 18040583 25 (.node 18420832 25 .fail)) (.composite 11593)))))))) (.select 7307264 (.composite 429839) (.composite 178481))))))) (.select 1048568 (.composite 80659) (.select 1015544 (.composite 4813) (.select 8662658 (.node 13825215 24 .fail) (.select 2486144 (.composite 226013) (.select 7307264 (.composite 429839) (.composite 178481)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch706 : Plan :=
  (.node 2777190405 32 (.select 1073733344 (.node 3540257714 32 (.select 2079833984 (.node 4118669525 32 (.select 3741312032 (.composite 34965533) (.select 3740862464 (.composite 287758651) (.node 4813020780 33 (.select 4294967294 (.composite 464773) (.select 3741312032 (.composite 34965533) (.select 4294959104 (.composite 72795917) (.select 4435252352 (.composite 228869) (.select 3740862464 (.composite 287758651) (.composite 127807)))))))))) (.select 1108813088 (.node 4019747430 32 (.select 2079833984 (.node 4294967296 33 (.select 4294959104 (.composite 72795917) (.select 4294443008 (.composite 127807) (.node 5979338748 33 (.select 4294967294 (.composite 464773) (.select 4294959104 (.composite 72795917) (.composite 127807))))))) (.node 4823696915 33 (.select 4294967294 (.composite 464773) (.select 4294959104 (.composite 72795917) (.composite 127807)))))) (.select 1870659584 (.composite 143896891) (.node 4294967296 33 (.select 4294967294 (.composite 464773) (.select 3741312032 (.composite 34965533) (.select 4294959104 (.composite 72795917) (.select 3740862464 (.composite 287758651) (.composite 127807)))))))))) (.select 2079833984 (.node 2976812008 32 (.node 4118657048 32 (.select 3741312032 (.composite 34965533) (.composite 287758651)))) (.select 935328008 (.composite 8277239) (.select 233832002 (.composite 17987077) (.select 1108813088 (.node 2924790402 32 (.select 2079833984 (.node 3255429276 32 (.node 4294967296 33 (.select 4294967294 (.composite 464773) (.select 4294959104 (.composite 72795917) (.composite 127807))))) (.node 4019735545 32 .fail))) (.select 318224384 (.composite 8600659) (.select 233803904 (.node 13471332747 34 (.select 1870431224 (.composite 39796409) (.select 1073733344 (.node 274877906944 39 (.composite 3288479)) (.select 2079833984 (.node 26460292871 35 (.select 16638671864 (.composite 1512606533) (.select 17179733504 (.composite 1010572559) (.select 4294959104 (.composite 72795917) (.select 5091590144 (.node 41713571814 36 (.select 40732721144 (.composite 144956303) (.select 16638671864 (.composite 1512606533) (.composite 1010572559)))) (.node 549755813888 40 (.select 266218749824 (.composite 20478365371) (.select 478830393344 (.node 549755813888 40 .fail) (.select 274875736064 (.composite 3479439697) (.composite 3288479)))))))))) (.select 4294959104 (.composite 72795917) (.select 5091590144 (.node 17179869184 35 (.composite 1010572559)) (.node 30528829107 35 (.select 4294967294 (.composite 464773) (.select 17179733504 (.composite 1010572559) (.select 4294959104 (.composite 72795917) (.node 47081635142 36 (.select 40732721144 (.composite 144956303) (.composite 1010572559))))))))))))) (.select 1870659584 (.composite 143896891) (.select 2147483648 (.node 3540250031 32 .fail) (.composite 2304167)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch753 : Plan :=
  (.node 4294967296 33 (.select 2079834104 (.composite 517243) (.select 1073733344 (.node 6162075136 33 (.select 2079834104 (.composite 517243) (.select 2147479424 (.composite 126322319) (.select 4435252352 (.composite 228869) (.select 1108813088 (.node 8589934592 34 (.select 8589866744 (.composite 505286279) (.select 2079834104 (.composite 517243) (.select 2147479424 (.composite 126322319) (.select 4294443008 (.composite 127807) (.node 14765595746 34 (.select 4294967294 (.composite 464773) (.select 8589866744 (.composite 505286279) (.composite 127807))))))))) (.select 5091590144 (.node 6432558713 33 .fail) (.select 3740862464 (.composite 287758651) (.select 4294443008 (.composite 127807) (.select 1870659584 (.composite 143896891) (.node 8589934592 34 (.select 4294967294 (.composite 464773) (.select 8589866744 (.composite 505286279) (.select 4435252352 (.composite 228869) (.select 5091590144 (.node 9078799311 34 (.composite 505286279)) (.select 3740862464 (.composite 287758651) (.composite 127807)))))))))))))))) (.select 2147479424 (.composite 126322319) (.select 1108813088 (.node 5058525632 33 (.select 2079834104 (.composite 517243) (.select 2147479424 (.composite 126322319) (.select 4294443008 (.composite 127807) (.node 7940712999 33 (.select 4294967294 (.composite 464773) (.composite 127807))))))) (.select 318224384 (.composite 8600659) (.select 3740862464 (.composite 287758651) (.select 4294443008 (.composite 127807) (.select 1870659584 (.composite 143896891) (.select 2147483648 (.node 5801751099 33 (.select 4294967294 (.composite 464773) (.select 4435252352 (.composite 228869) (.select 5091590144 (.node 5939829609 33 .fail) (.select 3740862464 (.composite 287758651) (.composite 127807)))))) (.composite 2304167)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch737 : Plan :=
  (.node 2147483648 32 (.select 1073733344 (.node 2252169716 32 (.select 2147479424 (.composite 126322319) (.select 1108813088 (.node 2259207966 32 (.select 2147479424 (.composite 126322319) (.node 2861224249 32 .fail))) (.select 1870659584 (.composite 143896891) (.node 2729212525 32 .fail))))) (.select 2147479424 (.composite 126322319) (.select 1108813088 (.node 2147483648 32 (.select 2147479424 (.composite 126322319) (.node 2259204212 32 .fail))) (.select 318224384 (.composite 8600659) (.select 226466312 (.composite 74471) (.select 259979264 branch753 (.select 233803904 (.node 4294967296 33 (.select 1870431224 (.composite 39796409) (.select 1073733344 (.node 6592966136 33 (.select 1870431224 (.composite 39796409) (.select 2147479424 (.composite 126322319) (.select 5091590144 (.node 7117669510 33 .fail) (.select 4159668224 (.node 7722302795 33 (.node 8589934592 34 (.composite 505286279))) (.node 9346250442 34 (.select 4294967294 (.composite 464773) (.select 8589866744 (.composite 505286279) (.select 5091590144 (.node 11034127128 34 (.composite 505286279)) (.node 11499390603 34 (.select 4294967294 (.composite 464773) (.select 8589866744 (.composite 505286279) (.node 14165455275 34 (.composite 505286279)))))))))))))) (.select 2147479424 (.composite 126322319) (.select 4159668224 (.node 4294967296 33 .fail) (.select 2147483648 (.node 6053156906 33 (.select 4294967294 (.composite 464773) (.select 5091590144 (.node 6290763995 33 .fail) (.node 6659434269 33 (.select 4294967294 (.composite 464773) (.node 7214848039 33 .fail)))))) (.composite 2304167))))))) (.select 1870659584 (.composite 143896891) (.select 2147483648 (.node 2252166607 32 .fail) (.composite 2304167)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch701 : Plan :=
  (.node 146884212 28 (.select 134216672 (.composite 586099) (.select 33554168 (.node 231238616 28 (.select 67108334 (.composite 3947549) (.select 69300818 (.composite 3013079) (.select 226466312 (.composite 74471) (.select 56616578 (.composite 959603) (.select 67100672 (.composite 554551) (.node 268435456 29 (.node 268435456 29 .fail)))))))) (.select 16777184 (.node 406190005 29 (.select 134216672 (.composite 586099) (.select 33554168 branch737 (.select 69300818 (.composite 3013079) (.select 318224384 (.composite 8600659) (.select 226466312 (.composite 74471) (.select 56616578 (.composite 959603) (.select 259979264 (.node 457667932 29 (.composite 8600659)) (.select 233803904 (.node 381158437 29 (.select 318224384 (.composite 8600659) (.node 451272835 29 (.composite 8600659)))) (.select 67100672 (.composite 554551) (.node 536870912 30 (.select 134216672 (.composite 586099) (.select 318224384 (.composite 8600659) (.select 259979264 (.node 575028766 30 (.select 318224384 (.composite 8600659) (.composite 2304167))) (.composite 2304167))))))))))))))) (.select 69300818 (.composite 3013079) (.select 56616578 (.composite 959603) (.select 16248704 (.node 434716253 29 (.select 129989624 (.composite 58057) (.select 134216672 (.composite 586099) (.select 33554168 branch706 (.select 233832002 (.composite 17987077) (.select 69300818 (.composite 3013079) (.select 318224384 (.composite 8600659) (.select 233803904 (.node 419946717 29 (.composite 8600659)) (.select 67100672 (.composite 554551) (.node 536870912 30 (.select 129989624 (.composite 58057) (.select 134216672 (.composite 586099) (.select 318224384 (.composite 8600659) (.composite 2304167)))))))))))))) (.select 14612744 (.composite 394939) (.select 67100672 (.composite 554551) (.select 16775168 (.composite 10957) (.node 154820959 28 (.composite 586099))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch637 : Plan :=
  (.node 1476951 21 (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1015544 (.composite 4813) (.select 155384 (.node 5664016 23 (.select 1243064 (.composite 13967) (.select 4194272 (.node 6207850 23 .fail) (.select 1048568 (.composite 80659) (.select 1015544 (.composite 4813) (.select 1048448 (.node 9522366 24 (.select 2096894 (.node 16777216 25 (.select 16777088 (.composite 236297) (.select 4194272 (.node 22023901 25 (.select 16248704 (.node 24171709 25 .fail) (.select 7307264 (.composite 429839) (.composite 178481)))) (.select 16248704 (.node 16777216 25 (.composite 236297)) (.select 7307264 (.composite 429839) (.composite 178481)))))) (.select 1243064 (.composite 13967) (.select 4194272 (.node 12319234 24 (.select 7307264 (.composite 429839) (.composite 178481))) (.select 1048568 (.composite 80659) (.select 7307264 (.composite 429839) (.composite 178481))))))) (.node 43570779 26 (.select 16777184 (.node 55604677 26 .fail) (.select 16777088 (.composite 236297) (.select 4194272 branch701 (.select 16248704 (.node 56108701 26 (.select 16777184 (.node 67108864 27 (.select 67108352 (.node 67108864 27 .fail) (.composite 554551))) (.select 16777088 (.composite 236297) (.composite 10957)))) (.select 14612744 (.composite 394939) (.select 16775168 (.composite 10957) (.select 7307264 (.composite 429839) (.composite 178481))))))))))))))) (.select 1048448 (.node 1645033 21 (.composite 80659)) (.select 262112 (.node 2558059 22 (.select 2096888 (.composite 161299) (.select 524222 (.node 4194304 23 (.select 4193768 (.composite 102287) (.select 1048442 (.composite 61673) (.select 4194272 (.node 4194304 23 .fail) (.select 1048568 (.composite 80659) (.select 1015544 (.composite 4813) (.select 2486144 (.composite 226013) branch650))))))) (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1015544 (.composite 4813) (.select 2486144 (.composite 226013) (.node 4841246 23 (.select 1048574 (.node 7868728 23 (.select 2096888 (.composite 161299) (.select 4194272 (.node 8388608 24 (.select 8387552 (.composite 61223) (.select 7307264 (.composite 429839) (.composite 178481)))) (.select 2486144 (.composite 226013) (.composite 429839))))) (.select 2096888 (.composite 161299) (.select 4194272 (.node 4995355 23 .fail) (.select 1048568 (.composite 80659) (.select 1015544 (.composite 4813) (.composite 226013)))))))))))))) (.node 2097152 22 (.select 1048574 (.node 2467432 22 .fail) (.select 1048568 (.composite 80659) (.select 1015544 (.composite 4813) (.node 2467490 22 (.select 2096894 (.node 2557905 22 (.composite 226013)) (.select 1048574 (.node 3069395 22 (.select 2096894 (.node 3383209 22 (.composite 226013)) (.composite 226013))) (.composite 80659)))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch636 : Plan :=
  (.node 640370 20 (.select 155384 (.node 1048576 21 (.select 1015544 (.composite 4813) (.select 1048448 (.node 1048576 21 .fail) (.select 262112 (.node 1928049 21 (.select 524222 (.node 2503633 22 (.select 1048442 (.composite 61673) (.select 1243064 (.composite 13967) (.select 1015544 (.composite 4813) (.node 5666223 23 (.select 1048574 (.node 9527565 24 (.select 4193768 (.composite 102287) (.select 1243064 (.composite 13967) (.select 7307264 (.composite 429839) (.composite 178481))))) (.select 4193768 (.composite 102287) (.select 1048442 (.composite 61673) (.select 1243064 (.composite 13967) (.composite 4813)))))))))) (.select 1243064 (.composite 13967) (.select 1015544 (.composite 4813) (.node 3129306 22 (.select 1048574 (.node 4194304 23 (.select 2096888 (.composite 161299) (.composite 13967))) (.select 2096888 (.composite 161299) (.select 1243064 (.composite 13967) (.composite 4813))))))))) (.node 1650958 21 (.select 1048574 (.node 1927833 21 (.composite 13967)) (.select 1243064 (.composite 13967) (.select 1015544 (.composite 4813) (.node 1927939 21 (.select 1048574 (.node 2097152 22 (.select 2096894 (.node 2097152 22 .fail) (.composite 13967))) (.composite 13967))))))))))) (.select 262112 (.node 921913 20 (.select 524222 (.node 1048576 21 (.select 1048442 (.composite 61673) (.select 1015544 (.composite 4813) (.node 1477101 21 (.select 1048574 (.node 1645188 21 .fail) (.select 1048442 (.composite 61673) (.composite 4813))))))) (.node 1152391 21 (.select 1048574 (.node 1181639 21 .fail) (.composite 4813))))) (.select 524288 (.node 921864 20 .fail) branch637))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch572 : Plan :=
  (.node 132428 18 (.select 16382 (.node 740066 20 (.select 126944 (.node 1652999 21 (.select 1015544 (.composite 4813) (.select 1082888 (.composite 83299) (.select 270722 (.composite 24611) (.node 2573332 22 (.select 1048574 (.node 3410250 22 (.select 2096768 (.composite 8999) (.composite 83299))) (.select 1015544 (.composite 4813) (.select 2096768 (.composite 8999) (.composite 83299))))))))) (.select 270722 (.composite 24611) (.select 524288 (.node 1048576 21 (.node 1048576 21 .fail)) (.node 1965492 21 (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1769282 (.node 1769282 21 .fail) (.select 1082888 (.composite 83299) (.select 270722 (.composite 24611) (.node 2902681 22 (.select 1048574 (.node 3773071 22 (.select 2096768 (.composite 8999) (.select 1769282 (.node 3823752 22 (.select 3538562 (.composite 272197) (.composite 8999))) (.select 2031104 (.node 4194304 23 (.select 4194272 (.node 4194304 23 .fail) (.composite 8999))) (.composite 83299))))) (.select 1048568 (.composite 80659) (.select 2096768 (.composite 8999) (.select 1769282 (.node 2663376 22 (.composite 8999)) (.select 2031104 (.node 3175185 22 (.composite 8999)) (.composite 83299))))))))))))))))) (.select 126944 (.node 134364 18 (.node 204109 18 .fail)) (.select 19424 (.node 483221 19 (.select 155384 (.node 574110 20 (.select 262112 (.node 790558 20 (.select 524222 (.node 951738 20 (.node 1217753 21 (.select 1048574 (.node 1268936 21 (.composite 13967)) (.composite 61673)))) (.node 1048576 21 (.node 1048576 21 .fail)))) (.node 790521 20 .fail))) (.select 262112 (.node 524288 20 (.select 524222 (.node 524288 20 (.node 672251 20 .fail)) (.node 627923 20 .fail))) (.select 126944 branch636 (.node 784876 20 (.select 262142 (.composite 23831) (.select 155384 branch587 (.select 262112 (.node 1048576 21 (.select 524222 (.node 1120390 21 (.select 1048442 (.composite 61673) (.select 1048568 (.composite 80659) (.node 1709860 21 (.select 1048574 (.node 1956655 21 (.node 1769282 21 .fail)) (.select 1048442 (.composite 61673) (.composite 80659))))))) (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.node 1344432 21 (.select 1048574 (.node 1424836 21 .fail) (.composite 80659))))))) (.node 1048576 21 (.select 1048574 (.node 1048576 21 .fail) (.select 1048568 (.composite 80659) (.node 1048576 21 (.select 1048574 (.node 1048576 21 .fail) (.composite 80659)))))))))))))) (.select 28544 (.composite 1679) (.node 177183 18 .fail))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch571 : Plan :=
  (.node 43889 16 (.select 7934 (.node 131072 18 (.select 63464 (.node 147482 18 (.node 235996 18 .fail)) (.select 19424 (.node 476737 19 (.select 155384 (.node 602132 20 (.node 975626 20 .fail)) (.select 63464 (.node 2097152 22 (.node 4194304 23 (.select 1048574 (.node 7142595 23 (.composite 226013)) (.composite 226013)))) (.node 912111 20 (.select 262142 (.composite 23831) (.select 155384 (.node 1885667 21 (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.select 262142 (.composite 23831) (.select 1015424 (.node 2097152 22 (.select 1243064 (.composite 13967) (.composite 80659))) (.node 3040572 22 (.select 1048574 (.node 4194304 23 (.select 1243064 (.composite 13967) (.select 4194272 (.node 4194304 23 .fail) (.composite 321647)))) (.select 1243064 (.composite 13967) (.select 1048568 (.composite 80659) (.node 4194304 23 (.select 1048574 (.node 5472838 23 (.select 1243064 (.composite 13967) (.node 5924325 23 .fail))) (.select 1243064 (.composite 13967) (.select 4194272 (.node 4194304 23 .fail) (.composite 80659)))))))))))))) (.node 1140138 21 (.select 1048574 (.node 1165584 21 .fail) (.select 1048568 (.composite 80659) (.node 1176255 21 (.select 1048574 (.node 1226018 21 .fail) (.composite 80659)))))))))))) (.select 28544 (.composite 1679) (.node 145698 18 .fail))))) (.select 19424 (.node 65536 17 (.composite 1679)) (.select 28544 (.composite 1679) branch572))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch560 : Plan :=
  (.node 4096 13 (.select 1784 (.node 5735 13 (.select 3968 (.node 7371 13 .fail) (.select 2432 (.composite 221) (.composite 89)))) (.select 1178 (.composite 107) (.select 3968 (.node 4096 13 .fail) (.select 992 (.node 8192 14 (.select 7928 (.node 8192 14 (.node 11538 14 (.select 8474 (.composite 229) (.composite 137)))) (.select 1784 (.node 16384 15 (.select 14264 (.composite 839) (.select 7928 (.node 21552 15 (.select 15854 (.composite 191) (.select 14264 (.composite 839) (.select 9728 (.composite 137) (.node 36806 16 (.select 16382 (.node 51179 16 (.select 32762 (.node 62981 16 (.composite 233)) (.composite 233))) (.select 15854 (.composite 191) (.select 14264 (.composite 839) (.composite 137))))))))) (.select 9728 (.composite 137) (.select 2432 (.composite 221) (.select 8192 (.node 28322 15 (.select 16382 (.node 32768 16 (.node 32768 16 .fail)) (.select 14264 (.composite 839) (.composite 137)))) (.composite 89))))))) (.select 2432 (.composite 221) (.select 8192 (.node 10017 14 (.select 8474 (.composite 229) (.composite 137))) (.composite 89)))))) (.select 2432 (.composite 221) (.select 608 (.node 18315 15 (.select 15872 (.composite 269) (.select 3968 branch571 (.node 32768 16 (.select 16382 (.node 38904 16 (.select 32762 (.node 41498 16 (.node 37634 16 .fail)) (.select 37634 (.node 37634 16 .fail) (.select 19424 (.node 51897 16 (.select 32762 (.node 64444 16 (.select 55304 (.composite 1907) (.node 64934 16 .fail))) (.composite 1679))) (.composite 1679))))) (.select 19424 (.node 36651 16 (.composite 1679)) (.select 28544 (.composite 1679) (.composite 269)))))))) (.composite 89))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private def branch314 : Plan :=
  (.node 94 7 (.select 14 (.node 1024 11 (.select 104 (.node 1374 11 (.select 824 (.node 1497 11 (.node 1802 11 .fail)) (.select 1280 (.node 1280 11 .fail) (.composite 29)))) (.select 320 (.composite 29) (.select 80 (.node 2739 12 (.select 2054 (.node 2054 12 .fail) (.select 632 (.node 5048 13 (.select 1664 (.node 8192 14 (.select 8192 (.node 15848 14 (.composite 251)) (.composite 89))) (.composite 89))) (.select 1664 (.node 2695 12 (.composite 89)) (.composite 89))))) (.node 1063 11 (.select 254 (.composite 23) (.select 1040 (.node 1040 11 .fail) (.composite 29)))))))) (.select 80 (.node 80 7 .fail) (.select 20 (.node 214 8 (.select 152 (.node 225 8 (.node 224 8 .fail)) (.select 38 (.node 691 10 (.select 518 (.composite 47) (.select 224 (.node 1024 11 .fail) (.node 2132 12 (.select 1778 (.node 2048 12 (.composite 89)) (.select 518 (.composite 47) (.composite 89))))))) (.select 128 (.node 266 9 (.select 254 (.composite 23) (.select 152 (.node 374 9 (.select 254 (.composite 23) (.node 512 10 (.composite 23)))) (.node 293 9 (.composite 23))))) (.node 1336 11 (.select 1178 (.composite 107) (.select 434 (.node 1779 11 (.node 2442 12 (.select 1214 (.node 4096 13 (.select 3464 (.node 4096 13 .fail) (.composite 89))) (.composite 89)))) (.select 992 (.node 1542 11 (.node 1064 11 .fail)) (.select 1064 (.node 1064 11 .fail) (.select 608 (.node 2023 11 (.select 1214 (.node 2048 12 (.composite 89)) (.node 2048 12 (.select 1214 (.node 2838 12 (.composite 89)) (.composite 89))))) branch560)))))))))) (.node 144 8 (.select 62 branch329 (.select 140 (.node 140 8 .fail) (.select 80 (.node 203 8 (.select 158 (.node 238 8 (.node 253 8 (.composite 19))) (.node 271 9 (.select 254 (.composite 23) (.select 158 (.node 344 9 (.select 314 (.node 356 9 .fail) (.select 254 (.composite 23) (.select 248 (.composite 19) (.node 420 9 (.select 314 (.node 484 9 .fail) (.select 254 (.composite 23) (.composite 19)))))))) (.select 248 (.composite 19) (.node 291 9 (.select 254 (.composite 23) (.composite 19))))))))) (.node 227 8 (.select 140 (.node 166 8 .fail) (.node 229 8 .fail)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
def certificate : Plan := (.node 8 4 (.select 8 (.node 8 4 .fail) (.node 32 6 (.select 24 (.node 24 5 .fail) (.select 12 (.node 16 5 .fail) (.select 6 (.node 48 6 (.select 20 (.node 32 6 (.node 47 6 (.node 64 7 (.node 64 7 .fail)))) (.select 32 (.node 32 6 .fail) branch314))) (.select 32 (.node 32 6 .fail) (.node 32 6 (.select 14 (.node 34 6 (.select 26 (.node 43 6 (.node 64 7 (.select 62 (.node 64 7 .fail) (.node 76 7 (.node 97 7 .fail))))) (.select 24 (.node 44 6 (.select 26 (.node 64 7 (.node 114 7 (.node 128 8 (.select 122 (.node 128 8 (.node 200 8 (.node 200 8 .fail))) (.node 164 8 .fail))))) (.node 66 7 (.node 68 7 .fail)))) (.node 58 6 (.node 64 7 (.node 64 7 .fail)))))) (.select 24 (.node 32 6 (.node 36 6 .fail)) (.select 12 (.node 36 6 (.select 14 branch10 (.node 64 7 (.select 62 (.node 64 7 .fail) (.node 64 7 (.node 64 7 .fail)))))) (.node 32 6 .fail))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem passed : run certificate 0 1 1 1 [] = true := by decide +kernel

end SplitCheck

/- The certificate implies a numerical lower bound for every physical n. -/
namespace SplitCheck
open UnsplitPrefix PrimeFlowSupport PhysicalSourceFlow PhysicalPrimePowerInventory
open SplitReciprocal

private theorem step_safe {test : Test} (good : Safe test) (z j : ℕ) :
    Safe (layer z j test) := by
  classical
  intro n t hs hn tiny lt _ nd set ok
  simp only [layer,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨finish,low,zl,exp,rle⟩,no⟩,visit⟩ := ok
  have ns := absent hn tiny
  have bound : t≤2*L+1 := by omega
  by_cases more : ∃ x∈X n, Odd x ∧ t≤x
  · let x := Nat.find more
    obtain ⟨xm,xo,tx⟩ : x∈X n ∧ Odd x ∧ t≤x := Nat.find_spec more
    have least (y : ℕ) (m : y∈X n) (o : Odd y) (ty : t≤y) : x≤y :=
      Nat.find_min' more ⟨m,o,ty⟩
    have next : before n x=before n t := by
      ext y
      rw [mem_before,mem_before]
      constructor
      · rintro ⟨m,o,lt⟩
        exact ⟨m,o,lt_of_not_ge (fun le => lt.not_ge (least y m o le))⟩
      exact fun ⟨m,o,lt⟩ => ⟨m,o,lt.trans_le tx⟩
    have high : x<z := by
      by_contra! far
      have rr : 4≤(2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0<2) exp
      have needed := UnsplitPrefix.tail hn ns bound tiny.le low
        (fun y ym yo ty => far.trans (least y ym yo ty)) more rr ⟨j,rfl⟩ rle
      have pr (f : ℕ → ℕ) : (hs.map f).prod = ∏ h∈heads n t,f h :=
        (List.prod_toFinset f nd).symm.trans (by rw [set])
      simp only [stop,decide_eq_true_eq,pr] at no
      exact no.not_ge needed
    have le := (continuation hn ns bound xm xo next).2.2.2
    have large := (inventory hn).2.2.1 x (List.mem_toFinset.mp xm)
    have odd := Nat.odd_iff.mp xo
    let lo := max (max t 3) (Q n t/(2*T n t-Q n t)+1)
    have lox : lo≤x := by unfold lo; omega
    have gate : ¬z≤lo := by omega
    apply advance hn tiny nd set xm xo next good lox high zl
    rw [if_neg gate] at visit
    exact visit
  · have all (x : ℕ) (m : x∈X n) (o : Odd x) : x<t :=
      lt_of_not_ge (fun tx => more ⟨x,m,o,tx⟩)
    obtain ⟨q,d,b⟩ := terminal hn ns bound all
    have lb := (binary hn).2.2
    have g : ¬Q n t < 4 := by omega
    simp [done,d,g] at finish
    unfold Outcome
    rw [b]
    tauto

theorem sound (p : Plan) : Safe (run p) := by
  induction p with
  | fail =>
    intro _ _ _ _ _ _ _ _ _ ok
    simp [run] at ok
  | composite m =>
    intro n t hs hn tiny lt valid nd set ok
    rw [run] at ok
    rcases valid with rfl|pp
    · simp [reject] at ok
    exact (no_factor pp ok).elim
  | select s yes no hy hn =>
    intro n t hs h tiny lt pp nd set ok
    simp only [run] at ok
    split at ok
    · exact hy h tiny lt pp nd set ok
    · exact hn h tiny lt pp nd set ok
  | node z j child ih =>
    rw [run]
    exact step_safe ih z j

theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (tiny : mass (splitPrimes n) < 1/(10^12 : ℚ)) : Outcome n := by
  obtain ⟨set,q,d,_,b⟩ := initial n
  apply sound certificate (t:=0) (hs:=[]) hn tiny (by decide) (Or.inl rfl) (by simp) (by simp [set])
  rw [q,d,b]
  exact passed

theorem reciprocal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ne : ¬(n=6 ∨ n=60 ∨ n=87360)) :
    1/(10^12 : ℚ) ≤ ∑ p∈splitPrimes n, 1/(p:ℚ) :=
  le_of_not_gt (fun h => ne (classify hn h))

end SplitCheck

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn ne
  exact SplitCheck.reciprocal hn ne
