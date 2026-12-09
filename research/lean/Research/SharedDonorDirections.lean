import Research.EmptyPairedSquareRows

namespace FibonacciPairReservations
open FibonacciRecipientPacking FibonacciQuarticDirections FibonacciInertPayments

private theorem primitive_triple_of_new {p b : ℕ} (pp : p.Prime) (gt : 5<p) (large : 2<b)
    (full : b∣(3*p).fib) (old : ¬b∣p.fib) : PrimitiveAt b (3*p) := by
  refine ⟨by positivity,full,?_⟩
  intro k kpos less h
  let g := k.gcd (3*p)
  have gd : g∣3*p := Nat.gcd_dvd_right ..
  have gl : g<3*p := (Nat.le_of_dvd kpos (Nat.gcd_dvd_left ..)).trans_lt less
  have bg : b∣g.fib := by dsimp [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd h full
  by_cases d3 : 3∣g
  · obtain ⟨m,hm⟩ := d3
    rw [hm] at gd
    have dp := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) gd
    rcases pp.eq_one_or_self_of_dvd m dp with h1|hp
    · rw [hm,h1] at bg
      have le := Nat.le_of_dvd (by decide : 0<(3*1).fib) bg
      change b≤2 at le
      omega
    · omega
  · have cop : g.Coprime 3 := Nat.prime_three.coprime_iff_not_dvd.mpr d3 |>.symm
    exact old (bg.trans (Nat.fib_dvd _ _ (cop.dvd_mul_left.mp gd)))

/-- Both ranks p and 3p have an odd primitive divisor for every prime p>5. -/
theorem primitive_prime_and_triple {p : ℕ} (pp : p.Prime) (gt : 5<p) :
    (∃ b : ℕ, b.Prime ∧ 2<b ∧ PrimitiveAt b p) ∧
    (∃ b : ℕ, b.Prime ∧ 2<b ∧ PrimitiveAt b (3*p)) := by
  have odd := pp.odd_of_ne_two (by omega)
  have bigFib : 1<p.fib := (by decide : 1<Nat.fib 5).trans_le (Nat.fib_mono (by omega))
  have ne2 {b d : ℕ} (bp : b.Prime) (rank : PrimitiveAt b d) (hi : 3<d) : 2<b := by
    have diff : b≠2 := fun h => rank.2.2 3 (by decide) hi (h ▸ (by decide : 2∣Nat.fib 3))
    have := bp.two_le
    omega
  constructor
  · obtain ⟨b,bp,bd⟩ := Nat.exists_prime_and_dvd bigFib.ne'
    have pr : PrimitiveAt b p := by
      simpa [PrimitiveAt] using FibonacciPrimePowerLayers.prime_power_layer_primitive pp odd (by omega) 0 bp (by simpa using bd)
    exact ⟨b,bp,ne2 bp pr (by omega),pr⟩
  let Q := (3*p).fib / p.fib
  have dv : p.fib ∣ (3*p).fib := Nat.fib_dvd _ _ (dvd_mul_left ..)
  have prod : p.fib*Q=(3*p).fib := Nat.mul_div_cancel' dv
  have lim := Nat.fib_lt_fib_succ (by omega : 2≤p)
  have near := Nat.fib_mono (by omega : p+2≤3*p)
  rw [Nat.fib_add_two] at near
  have qgt : 2<Q := by nlinarith
  have no4 : ¬4∣(3*p).fib := by
    have o := Nat.odd_iff.mp odd
    have cases : (3*p)%24=3 ∨ (3*p)%24=9 ∨ (3*p)%24=15 ∨ (3*p)%24=21 := by omega
    have tab := fibonacci_mod_sixteen (3*p)
    have small : ((3*p)%24).fib%16 %4 = 2 := by
      rcases cases with h|h|h|h <;> rw [h] <;> decide
    rw [←tab] at small
    omega
  have get : ∃ b : ℕ, b.Prime ∧ 2<b ∧ b∣Q := by
    by_cases two : 2∣Q
    · have neq : Q/2≠1 := by omega
      obtain ⟨b,bp,bd⟩ := Nat.exists_prime_and_dvd neq
      have big : b≠2 := by
        rintro rfl
        have d : 4∣Q := (Nat.dvd_div_iff_mul_dvd two).mp bd
        exact no4 (d.trans (prod ▸ dvd_mul_left ..))
      exact ⟨b,bp,by have := bp.two_le; omega,bd.trans (Nat.div_dvd_of_dvd two)⟩
    · obtain ⟨b,bp,bd⟩ := Nat.exists_prime_and_dvd (by omega : Q≠1)
      exact ⟨b,bp,by have := bp.two_le; by_contra h; exact two ((by omega : b=2) ▸ bd),bd⟩
  obtain ⟨b,bp,large,bd⟩ := get
  have full : b∣(3*p).fib := bd.trans (prod ▸ dvd_mul_left ..)
  have old : ¬b∣p.fib := by
    intro d
    have three : b∣3 := FibonacciPrimePowerLayers.common_quotient_prime bp pp.pos d (by simpa [Q,Nat.mul_comm] using bd)
    have eq := (Nat.prime_dvd_prime_iff_eq bp Nat.prime_three).mp three
    have p3 : PrimitiveAt 3 4 := ⟨by decide,by decide,by intro k lo hi; interval_cases k <;> decide⟩
    have div4 := rank_dvd_index p3 (eq ▸ d) pp.pos
    obtain ⟨k,hk⟩ := odd
    omega
  exact ⟨b,bp,large,primitive_triple_of_new pp gt large full old⟩

/-- An odd prime factor of the full tripled cofactor in a shared direction
has the square-row residue required by the donor table. -/
theorem shared_factor_mod_four {p q : ℕ} (pp : p.Prime) (gt : 5<p) (qp : q.Prime)
    (big : 2<q) (div : q∣(3*p).fib) : q%4=1 :=
  FibonacciSplitRanks.odd_index_prime_mod_four qp big
    ((by decide : Odd 3).mul (pp.odd_of_ne_two (by omega))) div

/-- The source base and reduced cofactor index of one of the two paired square rows. -/
def ReducedSource (I : Finset ℕ) (b u : ℕ) : Prop :=
  ∃ i∈I, (b=i.fib ∧ u=(i-2)/3) ∨ (b=(i+2).fib ∧ u=(i+4)/3)

/-- A prime recurring in reduced cofactor indices of two distinct source rows. -/
def SharesReducedRows (I : Finset ℕ) (p : ℕ) : Prop :=
  ∃ b c u v, b≠c ∧ ReducedSource I b u ∧ ReducedSource I c v ∧ p∣u ∧ p∣v

namespace MaxPairFamily
variable {n x y : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem mem_of_pair {b : ℕ} (h : b∈pairPool I) : b∈n.primeFactors :=
  Finsupp.mem_support_iff.mpr (by rw [C.exactTwo b h]; decide)

private theorem source_data {b u : ℕ} (h : ReducedSource I b u) :
    b∈n.primeFactors ∧ (3*u).fib ∣ b^(n.factorization b)+1 ∧ 0<u ∧
    ∃ k, 3*u-2≤k ∧ b=k.fib := by
  obtain ⟨i,hi,origin⟩ := h
  have br := C.branch i hi
  obtain ⟨left,right⟩ := odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)
  rcases origin with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have m : i.fib∈pairPool I := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    refine ⟨C.mem_of_pair m,?_,by omega,i,by omega,rfl⟩
    rw [C.exactTwo _ m,left,show 3*((i-2)/3)=i-2 by omega]
    exact dvd_mul_right ..
  · have m : (i+2).fib∈pairPool I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    refine ⟨C.mem_of_pair m,?_,by omega,i+2,by omega,rfl⟩
    rw [C.exactTwo _ m,right,show 3*((i+4)/3)=i+4 by omega]
    exact dvd_mul_left ..

private theorem companion {q r : ℕ} (h : q∈pairPool I) (rank : PrimitiveAt q r) :
    r.Prime ∧ ∃ k, 5≤k ∧ k≤r+2 ∧ k.fib∈n.primeFactors ∧ q∣k.fib^(n.factorization k.fib)+1 := by
  rcases Finset.mem_union.mp h with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    have br := C.branch i hi
    have eq := rank.unique (fibonacci_own_rank (i:=i) (by omega))
    subst r
    have m : (i+2).fib∈pairPool I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    refine ⟨(C.pairPrimes i hi).1,i+2,by omega,le_rfl,C.mem_of_pair m,?_⟩
    rw [C.exactTwo _ m,(odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)).2]
    exact dvd_mul_right ..
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    have br := C.branch i hi
    have eq := rank.unique (fibonacci_own_rank (i:=i+2) (by omega))
    have m : i.fib∈pairPool I := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    refine ⟨eq ▸ (C.pairPrimes i hi).2,i,by omega,by omega,C.mem_of_pair m,?_⟩
    rw [C.exactTwo _ m,(odd_fibonacci_pair_rows (i:=i) (Nat.odd_iff.mpr (by omega)) (by omega)).1]
    exact dvd_mul_left ..

private theorem payer_card_le {q : ℕ} (qp : q.Prime) (big : 2<q) (T : Finset ℕ)
    (sub : T⊆n.primeFactors) (pays : ∀ b∈T,q∣b^(n.factorization b)+1) : T.card≤n.factorization q := by
  classical
  let row (b : ℕ) := b^(n.factorization b)+1
  have h := congrArg (fun m : ℕ => m.factorization q) C.balance
  change (∏ b∈n.primeFactors,row b).factorization q=(2*n).factorization q at h
  have no : ¬q∣2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega
  rw [Nat.factorization_prod_apply (by intro b _; simp [row]),Nat.factorization_mul (by decide) C.positive.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at h
  calc
    _ = ∑ _b∈T,1 := by simp
    _ ≤ ∑ b∈T,(row b).factorization q := Finset.sum_le_sum (fun b hb =>
      qp.factorization_pos_of_dvd (by simp [row]) (pays b hb))
    _ ≤ ∑ b∈n.primeFactors,(row b).factorization q := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := h

/-- At each of the two primitive ranks forced by a shared cofactor prime,
the recipient is repeated and cannot be one of the paired bases. -/
theorem shared_rank_outside_pairs {p q r : ℕ} (gt : 5<p) (share : SharesReducedRows I p)
    (qp : q.Prime) (big : 2<q) (rank : PrimitiveAt q r) (level : r=p ∨ r=3*p) :
    q∈S \ pairPool I := by
  classical
  obtain ⟨b,c,u,v,ne,srcB,srcC,du,dv⟩ := share
  obtain ⟨bm,bd,up,kb,lb,eqb⟩ := C.source_data srcB
  obtain ⟨cm,cd,vp,kc,lc,eqc⟩ := C.source_data srcC
  have pay (w : ℕ) (h : p∣w) : q∣(3*w).fib := by
    apply rank.2.1.trans (Nat.fib_dvd _ _ ?_)
    rcases level with rfl|rfl
    · exact h.trans (dvd_mul_left ..)
    · exact Nat.mul_dvd_mul_left 3 h
  have payB := (pay u du).trans bd
  have payC := (pay v dv).trans cd
  have two := C.payer_card_le qp big {b,c} (Finset.insert_subset bm (Finset.singleton_subset_iff.mpr cm)) (by simpa using And.intro payB payC)
  simp [ne] at two
  refine Finset.mem_sdiff.mpr ⟨C.repeated q qp big two,?_⟩
  intro paired
  obtain ⟨rp,k,kl,ku,km,kd⟩ := C.companion paired rank
  rcases level with rfl|rfl
  · have ub := Nat.le_of_dvd up du
    have vb := Nat.le_of_dvd vp dv
    have nB : b≠k.fib := eqb ▸ ((Nat.fib_lt_fib (by omega : 2≤k)).mpr (by omega : k<kb)).ne'
    have nC : c≠k.fib := eqc ▸ ((Nat.fib_lt_fib (by omega : 2≤k)).mpr (by omega : k<kc)).ne'
    have three := C.payer_card_le qp big {b,c,k.fib} (Finset.insert_subset bm (Finset.insert_subset cm (Finset.singleton_subset_iff.mpr km)))
      (by simpa using And.intro payB (And.intro payC kd))
    simp [ne,nB,nC,C.exactTwo _ paired] at three
  · exact (Nat.not_prime_mul (by decide : 3≠1) (by omega : p≠1)) rp

/-- Sharing a prime divisor in two reduced rows forces an exact Fibonacci
rank at one of the two bounded donors. -/
theorem shared_prime_donor_rank {p : ℕ} (pp : p.Prime) (gt : 5<p) (share : SharesReducedRows I p) :
    (PrimitiveAt x p ∨ PrimitiveAt x (3*p)) ∨ (PrimitiveAt y p ∨ PrimitiveAt y (3*p)) := by
  classical
  obtain ⟨⟨b,bp,big,base⟩,⟨c,cp,large,triple⟩⟩ := primitive_prime_and_triple pp gt
  have hb := Finset.mem_sdiff.mp (C.shared_rank_outside_pairs gt share bp big base (Or.inl rfl))
  have hc := Finset.mem_sdiff.mp (C.shared_rank_outside_pairs gt share cp large triple (Or.inr rfl))
  by_contra no
  have nb : b≠x ∧ b≠y := by constructor <;> rintro rfl <;> tauto
  have nc : c≠x ∧ c≠y := by constructor <;> rintro rfl <;> tauto
  let B := insert x (insert y (pairPool I))
  have outside (z : ℕ) (hi : z≤63472) : z∉pairPool I := fun m => (not_lt_of_ge hi) (pairPool_large C.branch m)
  have count : B.card=56 := by simp [B,C.distinct,outside x C.donorX.high,outside y C.donorY.high,pairPool_card I C.branch,C.count]
  have sub : B⊆S := Finset.insert_subset C.xMem (Finset.insert_subset C.yMem C.pairs)
  have rem := Finset.card_sdiff_add_card_eq_card sub
  have bound : (S \ B).card≤1 := by have := C.cap; omega
  have eq := (Finset.card_le_one.mp bound) b (Finset.mem_sdiff.mpr ⟨hb.1,by simp [B,nb.1,nb.2,hb.2]⟩)
    c (Finset.mem_sdiff.mpr ⟨hc.1,by simp [B,nc.1,nc.2,hc.2]⟩)
  rw [eq] at base
  have := base.unique triple
  omega

/-- At a repeated cofactor prime, all odd divisors of the full tripled
Fibonacci cofactor are among the two donors and the exceptional prime. -/
theorem shared_factor_support {p q l : ℕ} (pp : p.Prime) (gt : 5<p) (share : SharesReducedRows I p)
    (slot : S \ insert x (insert y (pairPool I)) = {l})
    (qp : q.Prime) (big : 2<q) (div : q∣(3*p).fib) : q=x ∨ q=y ∨ q=l := by
  classical
  by_cases dx : q=x
  · exact Or.inl dx
  by_cases dy : q=y
  · exact Or.inr (Or.inl dy)
  right; right
  have out : q∈S \ pairPool I := by
    by_cases old : q∣p.fib
    · have rank : PrimitiveAt q p := by simpa [PrimitiveAt] using
          FibonacciPrimePowerLayers.prime_power_layer_primitive pp (pp.odd_of_ne_two (by omega)) (by omega) 0 qp (by simpa using old)
      exact C.shared_rank_outside_pairs gt share qp big rank (Or.inl rfl)
    · exact C.shared_rank_outside_pairs gt share qp big (primitive_triple_of_new pp gt big div old) (Or.inr rfl)
  obtain ⟨mem,np⟩ := Finset.mem_sdiff.mp out
  have inE : q∈S \ insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr ⟨mem,by simp [dx,dy,np]⟩
  simpa only [slot,Finset.mem_singleton] using inE

/-- The same donor identified by the rank condition is one modulo four,
as required by the finite donor sieve. -/
theorem shared_prime_donor_mod_four {p : ℕ} (pp : p.Prime) (gt : 5<p) (share : SharesReducedRows I p) :
    (x%4=1 ∧ (PrimitiveAt x p ∨ PrimitiveAt x (3*p))) ∨
    (y%4=1 ∧ (PrimitiveAt y p ∨ PrimitiveAt y (3*p))) := by
  have odd := pp.odd_of_ne_two (by omega)
  have four {b : ℕ} (donor : BoundedDonor b) (rank : PrimitiveAt b p ∨ PrimitiveAt b (3*p)) : b%4=1 := by
    have big := donor.low
    rcases rank with h|h
    · exact FibonacciSplitRanks.odd_index_prime_mod_four donor.prime (by omega) odd h.2.1
    · exact FibonacciSplitRanks.odd_index_prime_mod_four donor.prime (by omega) ((by decide : Odd 3).mul odd) h.2.1
  rcases C.shared_prime_donor_rank pp gt share with h|h
  · exact Or.inl ⟨four C.donorX h,h⟩
  · exact Or.inr ⟨four C.donorY h,h⟩

/-- Reduced pair indices have no factor 2, 3, or 5. Thus excluding all
shared prime directions above five is enough for pairwise coprimality. -/
theorem coprime_of_no_shared_large
    (exclude : ∀ p : ℕ, p.Prime → 5<p → ¬SharesReducedRows I p)
    {b c u v : ℕ} (ne : b≠c) (left : ReducedSource I b u) (right : ReducedSource I c v) : u.Coprime v := by
  apply Nat.coprime_of_dvd
  intro p prime du dv
  apply exclude p prime _ ⟨b,c,u,v,ne,left,right,du,dv⟩
  by_contra! small
  obtain ⟨i,hi,h⟩ := left
  have branch := C.branch i hi
  have table : ∀ r : Fin 6, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 := by decide
  have cases := table ⟨p,by omega⟩ prime
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases cases with rfl|rfl|rfl <;> omega

end MaxPairFamily
end FibonacciPairReservations
