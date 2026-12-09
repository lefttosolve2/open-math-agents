import Research.CoprimeFibonacciRows
import Research.ExteriorFibonacciRecipients

namespace FibonacciPairReservations
open FibonacciRecipientPacking FibonacciInertPayments FibonacciQuarticDirections

/-- Odd prime factors of genuine residual cofactors, above the ramified prime. -/
noncomputable def residualPrimes (n : ℕ) (I : Finset ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (fun q => 5<q ∧ q%4=1 ∧ ∃ b u, ReducedSource I b u ∧ q∣(3*u).fib)

namespace MaxPairFamily
variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem row_data {b u : ℕ} (src : ReducedSource I b u) :
    b∈pairPool I ∧ 1<u ∧ ¬2∣u ∧ ¬3∣u ∧ ¬5∣u ∧ (3*u).fib∣b^2+1 := by
  obtain ⟨i,hi,h⟩ := src
  have br := C.branch i hi
  obtain ⟨left,right⟩ := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),by omega,by omega,by omega,by omega,?_⟩
    rw [left,show 3*((i-2)/3)=i-2 by omega]
    exact dvd_mul_right ..
  · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),by omega,by omega,by omega,by omega,?_⟩
    rw [right,show 3*((i+4)/3)=i+4 by omega]
    exact dvd_mul_left ..

omit C in
private theorem get_source {b : ℕ} (mem : b∈pairPool I) : ∃ u, ReducedSource I b u := by
  rcases Finset.mem_union.mp mem with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,i,hi,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,i,hi,Or.inr ⟨rfl,rfl⟩⟩

private theorem two_in_row {b u : ℕ} (src : ReducedSource I b u) :
    ∃ f : Fin 2 ↪ ℕ, ∀ j, f j∈residualPrimes n I ∧ f j∣(3*u).fib := by
  classical
  obtain ⟨mem,high,no2,no3,no5,cofactor⟩ := C.row_data src
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd high.ne'
  have gt : 5<p := by
    by_contra! low
    have tbl : ∀ r : Fin 6, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 := by decide
    rcases tbl ⟨p,by omega⟩ pp with h|h|h <;> change p=_ at h <;> subst p <;> contradiction
  obtain ⟨⟨q,qp,qb,qr⟩,⟨r,rp,rb,rr⟩⟩ := primitive_prime_and_triple pp gt
  have diff : q≠r := by rintro rfl; have := qr.unique rr; omega
  have supply : (3*u).fib∣2*n := by
    have bm : b∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.exactTwo _ mem]; decide)
    have row := Finset.dvd_prod_of_mem (fun i => i^(n.factorization i)+1) bm
    rw [C.balance,C.exactTwo _ mem] at row
    exact cofactor.trans row
  have build {z d : ℕ} (prime : z.Prime) (big : 2<z) (lo : 5<d) (odd : Odd d)
      (rank : PrimitiveAt z d) (div : d∣3*u) : z∈residualPrimes n I ∧ z∣(3*u).fib := by
    have zd := rank.2.1.trans (Nat.fib_dvd _ _ div)
    have inN := (prime.dvd_mul.mp (zd.trans supply)).resolve_left
      (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
    have mod4 := FibonacciSplitRanks.odd_index_prime_mod_four prime big odd rank.2.1
    have not5 : z≠5 := by rintro rfl; exact rank.2.2 5 (by decide) lo (by decide)
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,inN,C.positive.ne'⟩,by omega,mod4,b,u,src,zd⟩,zd⟩
  let f : Fin 2 → ℕ := ![q,r]
  have inj : Function.Injective f := by
    intro a b eq; fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨⟨f,inj⟩,?_⟩
  intro j
  have odd := pp.odd_of_ne_two (by omega)
  fin_cases j
  · exact build qp qb gt odd qr (pd.trans (dvd_mul_left ..))
  · exact build rp rb (by omega) ((by decide : Odd 3).mul odd) rr (Nat.mul_dvd_mul_left 3 pd)

/-- The 54 distinct square rows give two distinct odd prime divisors each. -/
theorem residual_prime_count {a : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a) :
    108 ≤ (residualPrimes n I).card := by
  classical
  have data (b : ↥(pairPool I)) : ∃ u, ReducedSource I b.val u ∧ ∃ f : Fin 2 ↪ ℕ,
      ∀ j, f j ∈ residualPrimes n I ∧ f j ∣ (3*u).fib := by
    obtain ⟨u,src⟩ := get_source b.property
    exact ⟨u,src,C.two_in_row src⟩
  choose u src f spec using data
  let g (v : ↥(pairPool I) × Fin 2) : ↥(residualPrimes n I) := ⟨f v.1 v.2,(spec v.1 v.2).1⟩
  have inj : Function.Injective g := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    have same : f b i=f c j := congrArg Subtype.val eq
    have mem := (spec b i).1
    obtain ⟨m,high,rest⟩ := Finset.mem_filter.mp mem
    have dc := (spec c j).2
    rw [←same] at dc
    have bases := C.residual_divisor_unique sixteen binary (by omega : 2<f b i)
      (src b) (src c) (spec b i).2 dc
    obtain rfl : b=c := Subtype.ext bases
    obtain rfl := (f b).injective same
    rfl
  have h := Fintype.card_le_of_injective g inj
  simpa [Fintype.card_prod,Fintype.card_coe,pairPool_card I C.branch,C.count] using h

/-- The two largest paired bases cannot occur in any residual cofactor. Their
prime ranks exceed the reduced index of every row in the family. -/
theorem residual_simple_count {a : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a) :
    53 ≤ ((residualPrimes n I).filter (fun q => n.factorization q=1)).card := by
  classical
  let R := residualPrimes n I
  have nonempty : I.Nonempty := Finset.card_pos.mp (by rw [C.count]; decide)
  let t := I.max' nonempty
  have tm : t∈I := Finset.max'_mem _ _
  have top := C.branch t tm
  have high : 5≤t := by have := Nat.mod_le t 90; omega
  have biggest (r : ℕ) (rp : r.Prime) (lb : t≤r) : r.fib ∉ R := by
    intro member
    obtain ⟨_,_,_,b,u,src,dv⟩ := Finset.mem_filter.mp member
    obtain ⟨_,up,_,_,_,_⟩ := C.row_data src
    have rd := rank_dvd_index (fibonacci_own_rank (i:=r) (by omega)) dv (by omega)
    have cop : r.Coprime 3 := rp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega)
    have low := Nat.le_of_dvd (by omega : 0<u) (cop.dvd_mul_left.mp rd)
    obtain ⟨i,hi,h⟩ := src
    have lim : i≤t := Finset.le_max' _ _ hi
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  let B : Finset ℕ := {t.fib,(t+2).fib}
  have dis : t.fib ≠ (t+2).fib := ((Nat.fib_lt_fib (by omega : 2 ≤ t)).mpr (by omega : t<t+2)).ne
  have size : B.card=2 := by simp [B,dis]
  have sub : B⊆S := Finset.insert_subset (C.pairs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ tm)))
    (Finset.singleton_subset_iff.mpr (C.pairs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ tm))))
  have spare := Finset.card_sdiff_add_card_eq_card sub
  have a₁ := biggest t (C.pairPrimes t tm).1 le_rfl
  have a₂ := biggest (t+2) (C.pairPrimes t tm).2 (by omega)
  have cross : R∩S ⊆ S\B := by
    intro q h
    obtain ⟨inR,inS⟩ := Finset.mem_inter.mp h
    refine Finset.mem_sdiff.mpr ⟨inS,?_⟩
    intro inB
    rcases Finset.mem_insert.mp inB with rfl|rest
    · exact a₁ inR
    · exact a₂ ((Finset.mem_singleton.mp rest) ▸ inR)
  have tally := Finset.card_sdiff_add_card_inter R S
  have cap := C.cap
  have cover := Finset.card_le_card cross
  have prior : 108≤R.card := C.residual_prime_count sixteen binary
  have simple : R\S ⊆ R.filter (fun q => n.factorization q=1) := by
    intro q h
    obtain ⟨inR,out⟩ := Finset.mem_sdiff.mp h
    obtain ⟨mem,big,_⟩ := Finset.mem_filter.mp inR
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors mem)
    refine Finset.mem_filter.mpr ⟨inR,?_⟩
    by_contra! bad
    exact out (C.repeated q pp (by omega) (by omega))
  have final := Finset.card_le_card simple
  change 53 ≤ (R.filter (fun q => n.factorization q=1)).card
  omega

open scoped Classical in
/-- At least 51 different simple exterior nonseeds occur in the residual
cofactors. The binary row cannot also pay a simple prime supplied by a square row. -/
theorem residual_exterior_count {a : ℕ} (sixteen : 16∣a) (binary : BinaryWitness S a)
    (two : 2∈n.primeFactors) :
    51 ≤ ((residualPrimes n I).filter (ExteriorNonseed n x y)).card := by
  classical
  let R := residualPrimes n I
  let T := R.filter (fun q => n.factorization q=1)
  let K : Finset ℕ := {2*x-1,2*y-1}
  have cap : K.card≤2 := by by_cases eq : 2*x-1=2*y-1 <;> simp [K,eq]
  have tally := Finset.card_sdiff_add_card_inter T K
  have common := Finset.card_le_card (Finset.inter_subset_right (s₁:=T) (s₂:=K))
  have bound : 53≤T.card := C.residual_simple_count sixteen binary
  have sub : T\K ⊆ R.filter (ExteriorNonseed n x y) := by
    intro q h
    obtain ⟨inT,notK⟩ := Finset.mem_sdiff.mp h
    obtain ⟨inR,once⟩ := Finset.mem_filter.mp inT
    obtain ⟨mem,big,mod4,b,u,src,div⟩ := Finset.mem_filter.mp inR
    have qp := Nat.prime_of_mem_primeFactors mem
    obtain ⟨bm,_,_,_,_,row⟩ := C.row_data src
    have bmN : b∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [C.exactTwo _ bm]; decide)
    have paid : q∣b^(n.factorization b)+1 := by rw [C.exactTwo _ bm]; exact div.trans row
    refine Finset.mem_filter.mpr ⟨inR,mem,by omega,once,?_,?_⟩
    · simp only [K,Finset.mem_insert,Finset.mem_singleton,not_or] at notK
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      have avoid (s : ℕ) (hs : s%4≠1) (eq : q=s) : False := hs (eq ▸ mod4)
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h
      all_goals first | exact notK.1 h | exact notK.2 h | exact (ne_of_gt big) h | exact avoid _ (by decide) h
    · intro d
      have eq := simple_row_unique C.positive qp (by omega) once C.balance bmN two paid d
      have high := pairPool_large C.branch bm
      omega
  have result := Finset.card_le_card sub
  change 51 ≤ (R.filter (ExteriorNonseed n x y)).card
  omega

end MaxPairFamily
end FibonacciPairReservations
