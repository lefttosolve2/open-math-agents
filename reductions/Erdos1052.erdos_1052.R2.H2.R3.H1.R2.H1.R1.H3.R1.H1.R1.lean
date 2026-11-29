import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

/-!
# Unitary perfect numbers: seed endpoints above Mersenne leaves

The successor graph and the fixed-core exceptional bound are from the
parent reduction (PR #65845). Along any path of positive unary shifts
starting at `2^m-1`, a seed endpoint dividing `2^k+1` requires
`k ≥ 2*m + (sum of shift exponents) - 1`. Along multiplier-two shifts,
different first parents cannot reach the same vertex.

These facts remove bounded-degree exceptional exits, small seed endpoints,
and controlled initial exponent rows. The two remaining hypotheses concern
the other first exits and the surviving unit tails, respectively.
-/

-- Credit: @meteorite6
-- uses note #349850
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R1
namespace Straight
open Finset

/-- Once the remaining shifts have multiplier two, the seed prime has this
form even when the intermediate primality conditions are dropped. -/
theorem tail_of_chain {a p L : ℕ} (big : 1<p) (x : ℕ → ℕ) (start : x 0=p)
    (step : ∀ i<L, x (i+1)+1=2*x i) (prime : (x L).Prime) (seed : x L∣2^a+1) :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    Tail a p := by
  intro Tail
  refine ⟨L,x L,prime,seed,?_⟩
  have form (i : ℕ) : i≤L → x i=2^i*(p-1)+1 := by
    induction i with
    | zero => intro _; simp [start]; omega
    | succ i ih =>
      intro le
      have h := step i le
      rw [ih (Nat.le_of_succ_le le)] at h
      rw [pow_succ]
      nlinarith
  exact form L le_rfl

theorem two_nonzero {w : ℕ} (wp : w.Prime) (w2 : w≠2) : (2:ZMod w)≠0 := by
  intro h
  exact w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 w).mp (by simpa only [Nat.cast_ofNat] using h)))

/-- For a prime exponent layer, use the order of `-2^t` rather than an
assumption on the factorization of the cyclotomic value. -/
theorem seed_layer {w t r : ℕ} (wp : w.Prime) (w2 : w≠2) (rp : r.Prime) (r2 : r≠2)
    (seed : r∣2^(t*w)+1) : r∣2^t+1 ∨ w∣r-1 := by
  let : Fact w.Prime := ⟨wp⟩
  let : Fact r.Prime := ⟨rp⟩
  have nz := two_nonzero rp r2
  have minus : (2:ZMod r)^(t*w)=-1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at h
    linear_combination h
  by_cases small : r∣2^t+1
  · exact Or.inl small
  have diff : -((2:ZMod r)^t)≠1 := by
    intro h
    apply small
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have per : (-((2:ZMod r)^t))^w=1 := by
    rw [(wp.odd_of_ne_two w2).neg_pow,←pow_mul,minus,neg_neg]
  have order : orderOf (-((2:ZMod r)^t))=w := orderOf_eq_prime per diff
  exact Or.inr (order ▸ ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr (pow_ne_zero t nz)))

/-- If a terminal prime does not come from the smaller seed, the first
parent is one modulo the new prime layer. -/
theorem tail_layer {w t p : ℕ} (wp : w.Prime) (w2 : w≠2) (pbig : 2<p) :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    Tail (t*w) p →
    (∃ r : ℕ, r.Prime ∧ r∣2^t+1 ∧ p≤r) ∨ w∣p-1 := by
  intro Tail tail
  obtain ⟨l,r,rp,seed,re⟩ := tail
  have le : p≤r := by
    have h := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0<(2:ℕ)) l)
    omega
  rcases seed_layer wp w2 rp (by omega) seed with low|high
  · exact Or.inl ⟨r,rp,low,le⟩
  · have prod : r-1=2^l*(p-1) := by omega
    rw [prod] at high
    exact Or.inr ((wp.dvd_mul.mp high).resolve_left (fun h => w2
      ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp (wp.dvd_of_dvd_pow h))))

/-- The relation in the prime field retains both shift exponents. -/
theorem layer_equation {w e m p q : ℕ} (pbig : 0<p) (hit : w∣p-1)
    (parent : 1+p=2^e*q) (child : 1+q=2^m) :
    (2:ZMod w)^e*((2:ZMod w)^m-1)=2 := by
  have eq := (ZMod.natCast_eq_zero_iff (p-1) w).mpr hit
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at eq
  have pp : (p:ZMod w)=1 := sub_eq_zero.mp eq
  have par := congrArg (fun z : ℕ => (z:ZMod w)) parent
  have ch := congrArg (fun z : ℕ => (z:ZMod w)) child
  push_cast at par ch
  rw [pp] at par
  linear_combination -par-(2:ZMod w)^e*ch

theorem period_finite {w : ℕ} (wp : w.Prime) (w2 : w≠2) :
    IsOfFinOrder (2:ZMod w) := by
  let : Fact w.Prime := ⟨wp⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨w-1,by have := wp.two_le; omega,ZMod.pow_card_sub_one_eq_one (two_nonzero wp w2)⟩

/-- Within each residue class of the first shift exponent, the Mersenne
exponents occupy at most one residue class of the same period. -/
theorem residue_unique {w e f m n : ℕ} (wp : w.Prime) (w2 : w≠2)
    (ef : e % orderOf (2:ZMod w)=f % orderOf (2:ZMod w))
    (one : (2:ZMod w)^e*((2:ZMod w)^m-1)=2)
    (two : (2:ZMod w)^f*((2:ZMod w)^n-1)=2) :
    m % orderOf (2:ZMod w)=n % orderOf (2:ZMod w) := by
  let : Fact w.Prime := ⟨wp⟩
  have fin := period_finite wp w2
  rw [←fin.pow_inj_mod.mpr ef] at two
  have eq := mul_left_cancel₀ (pow_ne_zero e (two_nonzero wp w2)) (one.trans two.symm)
  exact fin.pow_inj_mod.mp (sub_left_inj.mp eq)

/-- A prime on a unit tail also divides the seed with the odd exponent
replaced by its gcd with the odd part available in `r-1`. -/
theorem contract_seed {b A r l v : ℕ} (ao : Odd A) (rp : r.Prime) (r2 : r≠2)
    (seed : r∣2^(b*A)+1) (shape : r-1=2^l*v) :
    r∣2^(b*Nat.gcd A v)+1 := by
  let : Fact r.Prime := ⟨rp⟩
  let z := -((2:ZMod r)^b)
  have sign : (2:ZMod r)^(b*A)=-1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at h
    linear_combination h
  have one : z^A=1 := by
    dsimp [z]
    rw [ao.neg_pow,←pow_mul,sign,neg_neg]
  have da := orderOf_dvd_of_pow_eq_one one
  have od := Odd.of_dvd_nat ao da
  have dr : orderOf z ∣ 2^l*v := shape ▸ ZMod.orderOf_dvd_card_sub_one
    (neg_ne_zero.mpr (pow_ne_zero b (two_nonzero rp r2)))
  have dv := ((Nat.coprime_two_right.mpr od).pow_right l).dvd_of_dvd_mul_left dr
  have final := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd da dv)
  have go := Odd.of_dvd_nat ao (Nat.gcd_dvd_left A v)
  change (-((2:ZMod r)^b))^(A.gcd v)=1 at final
  rw [go.neg_pow,←pow_mul] at final
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -final

/-- A divisor just below a power of two also divides the much smaller
number obtained by reducing the top binary power modulo that divisor. -/
theorem deficit_gap {m B r D k : ℕ} (m3 : 3 ≤ m) (deficit : D<2^(B+1))
    (shape : r+D=2^(m+B)) (div : r∣2^k+1) : 2*m+B-1≤k := by
  have half : 2^(m+B)=2*2^(m-1+B) := by
    rw [show m+B=(m-1+B)+1 by omega,pow_succ,Nat.mul_comm]
  have cap : 2^(B+1+1)≤(2:ℕ)^(m-1+B) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at cap
  have pos : 0<(2:ℕ)^(B+1) := by positivity
  have mid : 2^(m-1+B)+1<r := by omega
  have size := Nat.le_of_dvd (by positivity : 0<2^k+1) div
  have mk : m+B≤k := by
    by_contra! low
    have u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k ≤ m-1+B by omega)
    omega
  let t := k-(m+B)
  have kt : k=t+(m+B) := by dsimp [t]; omega
  have exp : 2^k+1=2^t*r+(2^t*D+1) := by
    calc 2^k+1 = 2^t*2^(m+B)+1 := by conv_lhs => rw [kt,pow_add]
         _ = _ := by rw [←shape]; ring
  rw [exp] at div
  have small := Nat.le_of_dvd (by positivity : 0<2^t*D+1)
    ((Nat.dvd_add_iff_right (dvd_mul_left r (2^t))).mpr div)
  by_contra! tooLow
  have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t+(B+1) ≤ m-1+B by omega)
  rw [pow_add] at up
  have strict := Nat.mul_lt_mul_of_pos_left deficit (by positivity : 0<(2:ℕ)^t)
  omega

/-- All unary paths satisfy the estimate, allowing different positive
shift exponents at every vertex and without any primality assumptions. -/
theorem unary_path_gap {m L k : ℕ} (m3 : 3 ≤ m) (x j : ℕ → ℕ)
    (start : x 0+1=2^m) (steps : ∀ i<L, 0<j i ∧ x (i+1)+1=2^(j i)*x i)
    (seed : x L∣2^k+1) : 2*m+(∑ i∈range L,j i)-1≤k := by
  let B (i : ℕ) := ∑ n∈range i,j n
  have form (i : ℕ) : i≤L → ∃ D : ℕ, D<2^(B i+1) ∧ x i+D=2^(m+B i) := by
    induction i with
    | zero => intro _; exact ⟨1,by simp [B],by simpa [B] using start⟩
    | succ i ih =>
      intro le
      obtain ⟨D,cap,eq⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨positive,edge⟩ := steps i le
      have n := Nat.le_self_pow positive.ne' 2
      have next : B (i+1)=B i+j i := sum_range_succ _ _
      refine ⟨2^(j i)*D+1,?_,?_⟩
      · rw [next,show B i+j i+1=j i+(B i+1) by omega,pow_add]
        have h := Nat.mul_le_mul_left (2^(j i)) cap
        rw [Nat.mul_add_one] at h
        omega
      · rw [next,show m+(B i+j i)=j i+(m+B i) by omega,pow_add,←eq,Nat.mul_add]
        omega
  obtain ⟨D,cap,eq⟩ := form L le_rfl
  exact deficit_gap m3 cap eq seed

/-- Apply the binary deficit directly to a first edge of exponent `e`
followed by `l` shifts of multiplier two. -/
theorem tail_gap {m e l p q r k : ℕ} (m3 : 3 ≤ m) (ep : 0<e)
    (child : 1+q=2^m) (parent : 1+p=2^e*q)
    (root : r=2^l*(p-1)+1) (seed : r∣2^k+1) : 2*m+(e+l)-1≤k := by
  have mq : 8≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) m3
  have ev := Nat.le_self_pow ep.ne' 2
  have pq := Nat.le_mul_of_pos_left q (pow_pos (by decide : 0<(2:ℕ)) e)
  have cn : p-1+2=2^e*q := by omega
  have res : 0<2^l*(2^e+2) := by positivity
  have delta : 2^l*(2^e+2)-1<2^(e+l+1) := by
    have pos : 0<(2:ℕ)^l := by positivity
    have h := Nat.mul_le_mul_left (2^l) (show 2^e+2≤2^e*2 by omega)
    rw [show e+l+1=l+(e+1) by omega,pow_add,pow_succ]
    omega
  apply deficit_gap (B:=e+l) m3 delta _ seed
  have val : 2^e*(1+q)=2^e+(p-1+2) := by rw [Nat.mul_add,mul_one,cn]
  rw [root,show m+(e+l)=l+(e+m) by omega,pow_add,pow_add,←child,val]
  calc 2^l*(p-1)+1+(2^l*(2^e+2)-1) = 2^l*(p-1)+2^l*(2^e+2) := by omega
       _ = _ := by ring


theorem edge (p : ℕ) :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    1+p=2^(shift p)*child p := by
  intro shift child
  exact (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm
theorem same_parent {p s : ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    MersenneChild s →
    shift p=shift s →
    exponent p=exponent s →
    p=s := by
  intro shift child exponent MersenneChild ph sh es ms
  have cq : child p=child s := by have h := ph.2.2.trans (ms ▸ sh.2.2.symm); omega
  have h : 1+p=2^(shift p)*child p := edge p
  have t : 1+s=2^(shift s)*child s := edge s
  rw [es,cq,←t] at h
  omega

/-- The initial shift exponents may be any selected finite set of rows.
Their magnitudes need not be bounded. -/
theorem count_rows {a B : ℕ} {P W : Finset ℕ} :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    let Sector (a B : ℕ) : Prop :=
      ∃ t w : ℕ, a=t*w ∧ w.Prime ∧ w≠2 ∧ t≤B ∧ a≤2*B*orderOf (2:ZMod w)
    Sector a B →
    (∀ p∈P, MersenneChild p ∧ Tail a p ∧ shift p∈W) →
    P.card≤2*(B+1)*W.card := by
  intro Tail shift child exponent MersenneChild Sector sector data
  classical
  obtain ⟨t,w,aw,wp,w2,tB,ab⟩ := sector
  let O := orderOf (2:ZMod w)
  have op : 0<O := (period_finite wp w2).orderOf_pos
  let low := P.filter (fun p => exponent p≤B)
  let high := P.filter (fun p => B<exponent p)
  have cover : P⊆low∪high := by
    intro p hp
    by_cases le : exponent p≤B
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,le⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega⟩)
  have lowCard : low.card≤(W×ˢrange (B+1)).card := by
    apply card_le_card_of_injOn (fun p => (shift p,exponent p))
    · intro p hp
      obtain ⟨mem,le⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨(data p mem).2.2,mem_range.mpr (Nat.lt_succ_of_le le)⟩
    · intro p hp s hs eq
      exact same_parent (data p (mem_filter.mp hp).1).1 (data s (mem_filter.mp hs).1).1
        (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have info {p : ℕ} (hh : p∈high) :
      (2:ZMod w)^(shift p)*((2:ZMod w)^(exponent p)-1)=2 ∧ (exponent p)/O≤B := by
    obtain ⟨mem,large⟩ := mem_filter.mp hh
    obtain ⟨⟨m3,ep,ch⟩,⟨l,r,rp,seed,root⟩,_⟩ := data p mem
    have qbig : 8≤2^(exponent p) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) m3
    have pq := Nat.le_mul_of_pos_left (child p) (pow_pos (by decide : 0<(2:ℕ)) (shift p))
    have pe : 1+p=2^(shift p)*child p := edge p
    have pr := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0<(2:ℕ)) l)
    have r2 : r≠2 := by omega
    have size := tail_gap m3 ep ch pe root seed
    have mO : exponent p≤B*O := by
      change a≤2*B*O at ab
      have rel : 2*B*O=2*(B*O) := by ring
      omega
    have bound : exponent p / O ≤ B := (Nat.div_le_div_right mO).trans (by rw [Nat.mul_div_cancel _ op])
    rw [aw] at seed
    rcases seed_layer wp w2 rp r2 seed with small|big
    · have impossible := tail_gap m3 ep ch pe root small
      omega
    · have sv : r-1=2^l*(p-1) := by omega
      rw [sv] at big
      have hit := (wp.dvd_mul.mp big).resolve_left (fun h => w2
        ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp (wp.dvd_of_dvd_pow h)))
      exact ⟨layer_equation (by omega) hit pe ch,bound⟩
  have highCard : high.card≤(W×ˢrange (B+1)).card := by
    apply card_le_card_of_injOn (fun p => (shift p,exponent p/O))
    · intro p hp
      exact mem_product.mpr ⟨(data p (mem_filter.mp hp).1).2.2,mem_range.mpr (Nat.lt_succ_of_le (info hp).2)⟩
    · intro p hp s hs eq
      obtain ⟨es,ds⟩ := Prod.mk.inj eq
      have rs := residue_unique wp w2 (congrArg (fun n => n%O) es) (info hp).1 (info hs).1
      change exponent p%O=exponent s%O at rs
      have u := Nat.mod_add_div (exponent p) O
      have v := Nat.mod_add_div (exponent s) O
      rw [rs,ds] at u
      exact same_parent (data p (mem_filter.mp hp).1).1 (data s (mem_filter.mp hs).1).1 es (u.symm.trans v)
  have n := (card_le_card cover).trans (card_union_le ..)
  simp only [card_product,card_range] at lowCard highCard
  calc P.card ≤ W.card*(B+1)+W.card*(B+1) := by omega
       _ = _ := by ring

theorem low_bits {p : ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    3<p ∧ Odd p ∧ 7≤child p ∧ child p%4=3 ∧ ¬8∣p-1 := by
  intro shift child exponent MersenneChild h
  obtain ⟨m3,ep,ch⟩ := h
  have qe := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) m3
  have d4 : 4∣2^exponent p := pow_dvd_pow 2 (by omega : 2 ≤ exponent p)
  have sd : 2∣2^(shift p) := dvd_pow_self 2 ep.ne'
  have ed : 1+p=2^(shift p)*child p := edge p
  have d2 : 2∣1+p := ed ▸ sd.mul_right (child p)
  have pq := Nat.le_mul_of_pos_left (child p) (pow_pos (by decide : 0<(2:ℕ)) (shift p))
  refine ⟨by omega,Nat.odd_iff.mpr (by omega),by omega,by omega,?_⟩
  by_cases unit : shift p=1
  · rw [unit,pow_one] at ed
    omega
  · have four : 4∣2^(shift p) := pow_dvd_pow 2 (by omega : 2 ≤ shift p)
    have whole : 4∣1+p := ed ▸ four.mul_right (child p)
    omega

theorem parent_not_pure {p : ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    ∀ (k : ℕ),
    1+p≠2^k := by
  intro shift child exponent MersenneChild h k eq
  have d : child p∣2^k := eq ▸ Nat.ordCompl_dvd (1+p) 2
  have bits : 3<p ∧ Odd p ∧ 7≤child p ∧ child p%4=3 ∧ ¬8∣p-1 := low_bits h
  have cop := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega) : Odd (child p))
  have one := (cop.pow_right k).eq_one_of_dvd d
  omega

/-- Two different first parents of Mersenne leaves cannot share an
endpoint reached by multiplier-two edges, even without a length bound. -/
theorem lines_disjoint {p s l k : ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    MersenneChild s →
    2^l*(p-1)=2^k*(s-1) →
    p=s := by
  intro shift child exponent MersenneChild ph sh hit
  wlog le : l≤k generalizing p s l k
  · exact (this sh ph hit.symm (by omega)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,Nat.mul_assoc] at hit
  have eq := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(2:ℕ)) l) hit
  obtain ⟨pb,_,_,_,p8⟩ := low_bits ph
  obtain ⟨sb,so,_,_,_⟩ := low_bits sh
  rcases d with _|d
  · simp at eq
    omega
  rcases d with _|d
  · have par : 1+p=2^1*s := by norm_num at eq ⊢; omega
    have co : child p=s := by
      dsimp only [child]
      rw [par,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (by have := Nat.odd_iff.mp so; omega)]
    exact (parent_not_pure sh (exponent p) (co ▸ ph.2.2)).elim
  · have four : 4∣2^(d+1+1) := pow_dvd_pow 2 (by omega : 2≤d+1+1)
    have two : 2∣s-1 := by have := Nat.odd_iff.mp so; omega
    exact (p8 (eq ▸ Nat.mul_dvd_mul four two)).elim


theorem line_endpoint {S : Finset ℕ} {p s : ℕ} (pb : 1<p) :
    let UnitStep (S : Finset ℕ) (r t : ℕ) : Prop := t∈S ∧ 1+t=2*r
    Relation.ReflTransGen (UnitStep S) p s →
    ∃ l : ℕ, s=2^l*(p-1)+1 := by
  intro UnitStep path
  induction path with
  | refl => exact ⟨0,by simp; omega⟩
  | tail _ edge ih =>
    obtain ⟨l,eq⟩ := ih
    have h := edge.2
    rw [eq] at h
    exact ⟨l+1,by rw [pow_succ]; nlinarith⟩

theorem first_exit {a σ p : ℕ} {S : Finset ℕ} (ps : p∈S) (pb : 2<p) (above : σ<p) (σpos : 0<σ)
    (hp : ∀ r∈S,r.Prime ∧ r≠2) :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    let UnitStep (S : Finset ℕ) (r t : ℕ) : Prop := t∈S ∧ 1+t=2*r
    let Exit (a p s t : ℕ) (S : Finset ℕ) : Prop :=
      s∈S ∧ t∈S ∧ Relation.ReflTransGen (UnitStep S) p s ∧ ¬s∣2^a+1 ∧
        s<t ∧ s∣1+t ∧ 4*s≤1+t
    ¬Tail a p →
    (∀ r∈S, ¬r∣2^a+1 → r∣σ ∨ ∃ t∈S, r<t ∧ r∣1+t) →
    ∃ s t, Exit a p s t S := by
  intro Tail UnitStep Exit non trace
  classical
  let U := S.filter (fun r => Relation.ReflTransGen (UnitStep S) p r)
  have pin : p∈U := mem_filter.mpr ⟨ps,Relation.ReflTransGen.refl⟩
  let s := U.max' ⟨p,pin⟩
  obtain ⟨ss,path⟩ := mem_filter.mp (U.max'_mem ⟨p,pin⟩)
  have peak : ∀ z∈U, z ≤ s := fun z h => le_max' U z h
  have ple := peak p pin
  obtain ⟨l,eq⟩ := line_endpoint (by omega : 1<p) path
  have ns : ¬s∣2^a+1 := fun seed => non ⟨l,s,(hp s ss).1,seed,eq⟩
  rcases trace s ss ns with core|⟨t,st,lt,dt⟩
  · have cap := Nat.le_of_dvd σpos core
    omega
  have notunit : 1+t≠2*s := by
    intro edge
    have member : t∈U := mem_filter.mpr ⟨st,path.tail (show UnitStep S s t from ⟨st,edge⟩)⟩
    exact lt.not_ge (peak t member)
  obtain ⟨k,ek⟩ := dt
  have odds := Nat.odd_iff.mp ((hp s ss).1.odd_of_ne_two (hp s ss).2)
  have oddt := Nat.odd_iff.mp ((hp t st).1.odd_of_ne_two (hp t st).2)
  have even : 2∣s*k := by rw [←ek]; omega
  have dk : 2∣k := (Nat.prime_two.dvd_mul.mp even).resolve_left (by omega)
  have k4 : 4≤k := by
    by_contra! lo
    have choices : k=0 ∨ k=2 := by omega
    rcases choices with rfl|rfl
    · simp at ek
    · exact notunit (by simpa [Nat.mul_comm] using ek)
  exact ⟨s,t,ss,st,path,ns,lt,⟨k,ek⟩,by rw [ek,Nat.mul_comm]; exact Nat.mul_le_mul_left s k4⟩

/-- An exceptional exit of bounded degree has only boundedly many first
parents. The bound counts its actual simple children, not its path length. -/
theorem count_exits {P E S : Finset ℕ} {a D : ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    let UnitStep (S : Finset ℕ) (r t : ℕ) : Prop := t∈S ∧ 1+t=2*r
    let Exit (a p s t : ℕ) (S : Finset ℕ) : Prop :=
      s∈S ∧ t∈S ∧ Relation.ReflTransGen (UnitStep S) p s ∧ ¬s∣2^a+1 ∧
        s<t ∧ s∣1+t ∧ 4*s≤1+t
    (∀ p∈P, MersenneChild p ∧ ∃ s t, Exit a p s t S ∧ t∈E ∧
      (S.filter (fun r => r∣1+t)).card≤D) →
    P.card≤E.card*D := by
  intro shift child exponent MersenneChild UnitStep Exit exits
  classical
  let F := E.filter (fun t => (S.filter (fun r => r∣1+t)).card≤D)
  let U := F.biUnion (fun t => S.filter (fun r => r∣1+t))
  have chooseS (p) (hp : p∈P) :
      ∃ s∈U, ∃ l : ℕ, s=2^l*(p-1)+1 := by
    obtain ⟨ph,s,t,⟨ss,_,path,_,_,dvd,_⟩,ft,deg⟩ := exits p hp
    exact ⟨s,mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ft,deg⟩,mem_filter.mpr ⟨ss,dvd⟩⟩,
      line_endpoint (by have := (low_bits ph).1; omega) path⟩
  let pick (p : ℕ) := if h : p∈P then (chooseS p h).choose else 0
  have good {p} (h : p∈P) : pick p∈U ∧ ∃ l : ℕ, pick p=2^l*(p-1)+1 := by
    simpa only [pick,dif_pos h] using (chooseS p h).choose_spec
  have n : P.card≤U.card := by
    apply card_le_card_of_injOn pick (fun p h => (good h).1)
    intro p hp s hs eq
    obtain ⟨l,lp⟩ := (good hp).2
    obtain ⟨k,ks⟩ := (good hs).2
    apply lines_disjoint (exits p hp).1 (exits s hs).1 (l:=l) (k:=k)
    omega
  calc P.card ≤ U.card := n
       _ ≤ ∑ t∈F,(S.filter (fun r => r∣1+t)).card := card_biUnion_le
       _ ≤ ∑ _t∈F,D := sum_le_sum (fun t ht => (mem_filter.mp ht).2)
       _ = F.card*D := by simp
       _ ≤ E.card*D := Nat.mul_le_mul_right D (card_le_card (filter_subset ..))

/-- At initial exponent one the entire new order must divide `m-1`.
Combining this with `m` equal to one modulo four gives a length obstruction. -/
theorem unit_layer {t w p l r : ℕ} (wp : w.Prime) (w2 : w≠2) :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    shift p=1 →
    exponent p%4=1 →
    r.Prime →
    r∣2^(t*w)+1 →
    r=2^l*(p-1)+1 →
    r∣2^t+1 ∨ (Nat.lcm (orderOf (2:ZMod w)) 4 ∣ exponent p-1 ∧
      2*Nat.lcm (orderOf (2:ZMod w)) 4+2+l≤t*w) := by
  intro shift child exponent MersenneChild ph unit four rp seed root
  let : Fact w.Prime := ⟨wp⟩
  have ed : 1+p=2^(shift p)*child p := edge p
  have bits := low_bits ph
  let m := exponent p
  have m3 : 3 ≤ m := ph.1
  have ch : 1+child p=2^m := ph.2.2
  have size := tail_gap m3 ph.2.1 ch ed root seed
  have pr := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0<(2:ℕ)) l)
  have r2 : r≠2 := by omega
  rcases seed_layer wp w2 rp r2 seed with small|large
  · exact Or.inl small
  have hmul : r-1=2^l*(p-1) := by omega
  rw [hmul] at large
  have hit := (wp.dvd_mul.mp large).resolve_left (fun h => w2
    ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp (wp.dvd_of_dvd_pow h)))
  have layer : (2:ZMod w)^(shift p)*((2:ZMod w)^m-1)=2 := layer_equation (by omega : 0<p) hit ed ch
  rw [unit,pow_one] at layer
  have half : (2:ZMod w)^(m-1)=1 := by
    have pow : (2:ZMod w)^m=(2:ZMod w)^(m-1)*2 := by rw [←pow_succ,show m-1+1=m by omega]
    rw [pow] at layer
    apply mul_left_cancel₀ (pow_ne_zero 2 (two_nonzero wp w2))
    linear_combination layer
  change m%4=1 at four
  have dvd := Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one half) (by omega : 4∣m-1)
  have bound := Nat.le_of_dvd (by omega : 0 < m-1) dvd
  exact Or.inr ⟨dvd,by omega⟩

theorem no_high_order_unit {w p : ℕ} (wp : w.Prime) (w2 : w≠2)
    (large : w≤2*Nat.lcm (orderOf (2:ZMod w)) 4+1) :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    exponent p%4=1 →
    shift p=1 →
    ¬Tail w p := by
  intro Tail shift child exponent MersenneChild ph four unit
  rintro ⟨l,r,rp,seed,root⟩
  have sq : r∣2^((1:ℕ)*w)+1 := by simpa using seed
  rcases unit_layer wp w2 ph unit four rp sq root with small|⟨_,size⟩
  · have gap := tail_gap ph.1 ph.2.1 ph.2.2 (edge p) root small
    have low := ph.1
    omega
  · rw [one_mul] at size
    omega

/-- The odd part of the binary seed exponent can be replaced by a gcd
depending on the first parent only; the resulting exponent still has to
pay for every subsequent multiplier-two shift. -/
theorem contracted_tail {a p l r : ℕ} (apos : 0<a) :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    MersenneChild p →
    r.Prime →
    r∣2^a+1 →
    r=2^l*(p-1)+1 →
    let b := 2^(a.factorization 2)
    let A := ordCompl[2] a
    let k := b*Nat.gcd A (p-1)
    r∣2^k+1 ∧ 2*exponent p+(shift p+l)-1≤k := by
  intro shift child exponent MersenneChild ph rp seed root b A k
  have eq : b*A=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ao : Odd A := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two apos.ne'
    (even_iff_two_dvd.mp ev))
  have pr := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0<(2:ℕ)) l)
  have bits := low_bits ph
  have short : r∣2^k+1 := contract_seed ao rp (by omega) (eq ▸ seed) (by omega : r-1=2^l*(p-1))
  exact ⟨short,tail_gap ph.1 ph.2.1 ph.2.2 (edge p) root short⟩

/-- A small seed reachable along a unit tail can be charged once per
prime divisor, simultaneously across all first shift exponents. -/
theorem count_small_seed {P : Finset ℕ} {b : ℕ} :
    let Tail (a p : ℕ) : Prop :=
      ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    (∀ p∈P, MersenneChild p ∧ Tail b p) →
    P.card≤(2^b+1).primeFactors.card := by
  intro Tail shift child exponent MersenneChild data
  classical
  have witness (p) (hp : p∈P) : ∃ r∈(2^b+1).primeFactors, ∃ l : ℕ, r=2^l*(p-1)+1 := by
    obtain ⟨l,r,rp,div,eq⟩ := (data p hp).2
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,div,by positivity⟩,l,eq⟩
  let pick (p : ℕ) := if h : p∈P then (witness p h).choose else 0
  have good {p} (h : p∈P) : pick p∈(2^b+1).primeFactors ∧ ∃ l : ℕ, pick p=2^l*(p-1)+1 := by
    simpa only [pick,dif_pos h] using (witness p h).choose_spec
  apply card_le_card_of_injOn pick (fun _ h => (good h).1)
  intro p hp s hs eq
  obtain ⟨l,lp⟩ := (good hp).2
  obtain ⟨k,ks⟩ := (good hs).2
  exact lines_disjoint (data p hp).1 (data s hs).1 (l:=l) (k:=k) (by omega)

end Straight

open Finset Straight
open scoped Classical


/- The candidate set of the parent reduction, with the first child and
shift functions written explicitly. -/
theorem candidate_info {c a h p : ℕ} {S : Finset ℕ} :
    let shift (p : ℕ) := (1+p).factorization 2
    let child (p : ℕ) := ordCompl[2](1+p)
    let exponent (p : ℕ) := shift (child p)
    let MersenneChild (p : ℕ) : Prop :=
      3 ≤ exponent p ∧ 0<shift p ∧ 1+child p=2^exponent p
    let sigma (c : ℕ) := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let exceptional (S : Finset ℕ) := S.filter (fun v =>
      v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let neighborhood (S : Finset ℕ) (h : ℕ) :=
      let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
      (range (h+1)).biUnion (fun i => up^[i] (exceptional S))
    let candidates (c a h : ℕ) (S : Finset ℕ) : Finset ℕ :=
      S.filter (fun p => sigma c<p ∧ p∉neighborhood S h ∧ p%3=1 ∧ Odd (shift p) ∧
        (¬p∣2^a+1 ∧ ∃ t∈S, p<t ∧ p∣1+t) ∧
        let q := child p
        let m := shift q
        q∈S ∧ 3<q ∧ 1+q=2^m ∧ m%4=1)
    p∈candidates c a h S →
    p∈S ∧ sigma c<p ∧ MersenneChild p := by
  intro shift child exponent MersenneChild sigma exceptional neighborhood candidates v
  obtain ⟨ps,above,_,_,odd,_,_,qb,ch,_⟩ := mem_filter.mp v
  refine ⟨ps,above,?_,odd.pos,ch⟩
  by_contra! short
  have ub := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show exponent p≤2 by omega)
  change 1+child p=2^(exponent p) at ch
  omega


/-- Count parents whose arithmetic line misses the seed and whose first
nonunit edge ends outside the exceptional set or at a vertex of high degree. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let j := fun v : ℕ => (1+v).factorization 2
    let d := fun v : ℕ => ordCompl[2](1+v)
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let P := S.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧
      (¬p∣2^a+1 ∧ ∃ t∈S, p<t ∧ p∣1+t) ∧ d p∈S ∧ 3<d p ∧ 1+d p=2^(j (d p)) ∧ j (d p)%4=1)
    let tail := fun n p : ℕ => ∃ l r : ℕ, r.Prime ∧ r∣2^n+1 ∧ r=2^l*(p-1)+1
    (5≤a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ p∈S,p.Prime ∧ ¬p∣b) ∧
      u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p)) →
    (P.filter (fun p => ¬tail a p ∧ ∃ s t, (s∈S ∧ t∈S ∧
      Relation.ReflTransGen (fun r v => v∈S ∧ 1+v=2*r) p s ∧ ¬s∣2^a+1 ∧
      s<t ∧ s∣1+t ∧ 4*s≤1+t) ∧ (t∉E ∨ c<(S.filter (fun r => r∣1+t)).card))).card≤K


/-- Count straight tails only outside the small seed and the controlled
exponent rows. The endpoint also has to survive the contracted exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let j := fun v : ℕ => (1+v).factorization 2
    let d := fun v : ℕ => ordCompl[2](1+v)
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let P := S.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧
      (¬p∣2^a+1 ∧ ∃ t∈S, p<t ∧ p∣1+t) ∧ d p∈S ∧ 3<d p ∧ 1+d p=2^(j (d p)) ∧ j (d p)%4=1)
    let tail := fun n p : ℕ => ∃ l r : ℕ, r.Prime ∧ r∣2^n+1 ∧ r=2^l*(p-1)+1
    (5≤a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ p∈S,p.Prime ∧ ¬p∣b) ∧
      u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p)) →
    let B := 2^(a.factorization 2)
    (P.filter (fun p => (∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1 ∧
      let k := B*Nat.gcd (ordCompl[2] a) (p-1)
      r∣2^k+1 ∧ 2*j (d p)+(j p+l)-1≤k ∧ (j p=1 → ∀ t w : ℕ, a=t*w → w.Prime → w≠2 →
        r∣2^t+1 ∨ (Nat.lcm (orderOf (2:ZMod w)) 4∣j (d p)-1 ∧ 2*Nat.lcm (orderOf (2:ZMod w)) 4+2+l≤a))) ∧
      ¬(B≤c ∧ tail B p) ∧
      ¬((∃ t w : ℕ, a=t*w ∧ w.Prime ∧ w≠2 ∧ t≤c ∧ a≤2*c*orderOf (2:ZMod w)) ∧
        j p∈Icc 1 (max 7 c)) ∧ (a.Prime → a≤2*Nat.lcm (orderOf (2:ZMod a)) 4+1 → j p≠1))).card≤K


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.H1 := by
  classical
  let Tail (a p : ℕ) : Prop :=
    ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1
  let shift (p : ℕ) := (1+p).factorization 2
  let child (p : ℕ) := ordCompl[2](1+p)
  let exponent (p : ℕ) := shift (child p)
  let Sector (a B : ℕ) : Prop :=
    ∃ t w : ℕ, a=t*w ∧ w.Prime ∧ w≠2 ∧ t≤B ∧ a≤2*B*orderOf (2:ZMod w)
  let UnitStep (S : Finset ℕ) (r t : ℕ) : Prop := t∈S ∧ 1+t=2*r
  let Exit (a p s t : ℕ) (S : Finset ℕ) : Prop :=
    s∈S ∧ t∈S ∧ Relation.ReflTransGen (UnitStep S) p s ∧ ¬s∣2^a+1 ∧
      s<t ∧ s∣1+t ∧ 4*s≤1+t
  let sigma (c : ℕ) := ∏ v∈c.primeFactors,(1+v^c.factorization v)
  let Balanced (a c : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    5≤a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ p∈S, p.Prime ∧ ¬p∣b) ∧
      u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p)
  let exceptional (S : Finset ℕ) := S.filter (fun v =>
    v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
  let neighborhood (S : Finset ℕ) (h : ℕ) :=
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    (range (h+1)).biUnion (fun i => up^[i] (exceptional S))
  let candidates (c a h : ℕ) (S : Finset ℕ) : Finset ℕ :=
    S.filter (fun p => sigma c<p ∧ p∉neighborhood S h ∧ p%3=1 ∧ Odd (shift p) ∧
      (¬p∣2^a+1 ∧ ∃ t∈S, p<t ∧ p∣1+t) ∧
      let q := child p
      let m := shift q
      q∈S ∧ 3<q ∧ 1+q=2^m ∧ m%4=1)
  let rows (c : ℕ) : Finset ℕ := Icc 1 (max 7 c)
  let base (a : ℕ) := 2^(a.factorization 2)
  let Window (a p : ℕ) : Prop :=
    ∃ l r : ℕ, r.Prime ∧ r∣2^a+1 ∧ r=2^l*(p-1)+1 ∧
      let k := base a * Nat.gcd (ordCompl[2] a) (p-1)
      r∣2^k+1 ∧ 2*exponent p+(shift p+l)-1≤k ∧
      (shift p=1 → ∀ t w : ℕ, a=t*w → w.Prime → w≠2 →
        r∣2^t+1 ∨ (Nat.lcm (orderOf (2:ZMod w)) 4∣exponent p-1 ∧ 2*Nat.lcm (orderOf (2:ZMod w)) 4+2+l≤a))
  let UnchargedExit (a c p : ℕ) (S : Finset ℕ) : Prop :=
    ∃ s t, Exit a p s t S ∧ (t∉exceptional S ∨ c<(S.filter (fun r => r∣1+t)).card)
  intro first second c hc powerful
  obtain ⟨h₁,K₁,hF⟩ := first c hc powerful
  obtain ⟨h₂,K₂,hG⟩ := second c hc powerful
  let H := max h₁ h₂
  let cost := (∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2
  refine ⟨H,K₁+K₂+(2^c+1)+2*(c+1)*(rows c).card+cost*c,?_⟩
  intro a S b σ u d j E up N X ha sz bounds hp bal
  let P := candidates c a H S
  suffices smallSet : P.card≤K₁+K₂+(2^c+1)+2*(c+1)*(rows c).card+cost*c by
    apply (card_le_card ?_).trans smallSet
    intro p vp
    obtain ⟨px,above,out,r3,odd,q,qs,qb,_,_,cq,ch,_,_,_,_,_,_,_,m4,_⟩ := mem_filter.mp vp
    obtain ⟨ps,non,_,further⟩ := mem_filter.mp px
    refine mem_filter.mpr ⟨ps,above,out,r3,odd,⟨non,further⟩,?_⟩
    change child p=q at cq
    change child p∈S ∧ 3<child p ∧ 1+child p=2^(shift (child p)) ∧ (shift (child p))%4=1
    rw [cq]
    exact ⟨qs,qb,ch,m4⟩
  have balanced : Balanced a c S := ⟨ha,sz,bounds,hp,bal⟩
  let F := (candidates c a h₁ S).filter (fun p => ¬Tail a p ∧ UnchargedExit a c p S)
  let G := (candidates c a h₂ S).filter (fun p => Window a p ∧ ¬(base a≤c ∧ Tail (base a) p) ∧
    ¬(Sector a c ∧ shift p∈rows c) ∧ (a.Prime → a≤2*Nat.lcm (orderOf (2:ZMod a)) 4+1 → shift p≠1))
  have fbound : F.card≤K₁ := by
    apply (card_le_card ?_).trans (hF a S balanced)
    intro p op
    exact mem_filter.mpr (mem_filter.mp op)
  have gbound : G.card≤K₂ := by
    apply (card_le_card ?_).trans (hG a S balanced)
    intro p op
    exact mem_filter.mpr (mem_filter.mp op)
  have smaller {i : ℕ} (le : i≤H) : P ⊆ candidates c a i S := by
    intro p vp
    obtain ⟨px,above,out,rest⟩ := mem_filter.mp vp
    refine mem_filter.mpr ⟨px,above,fun hi => out ?_,rest⟩
    obtain ⟨k,kr,mem⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by have := mem_range.mp kr; omega),mem⟩
  have rp (r) (rs : r∈S) : r.Prime ∧ r≠2 :=
    ⟨(hp r rs).1,by have := (mem_Icc.mp (bounds rs)).1; omega⟩
  have σpos : 0<sigma c := prod_pos (fun v _ => by omega)
  have nz : u≠0 := (prod_pos (fun v _ => by omega) : 0<u).ne'
  have decomposition : u=(2^a+1)*sigma c :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times (by omega) hc
  have trace (r) (rs : r∈S) := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.trace_vertex
    rp rs decomposition bal
  have exceptionBound : (exceptional S).card≤cost :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1.exceptional_count hc.pos.ne' nz hp bal
  let U := P.filter (fun p => Sector a c ∧ Tail a p ∧ shift p∈rows c)
  let V := P.filter (fun p => base a≤c ∧ Tail (base a) p)
  let Z := P.filter (fun p => ∃ s t, Exit a p s t S ∧ t∈exceptional S ∧
    (S.filter (fun r => r∣1+t)).card≤c)
  have ub : U.card≤2*(c+1)*(rows c).card := by
    by_cases sec : Sector a c
    · apply count_rows sec
      intro p h
      obtain ⟨vp,_,tt,row⟩ := mem_filter.mp h
      exact ⟨(candidate_info vp).2.2,tt,row⟩
    · have em : U=∅ := eq_empty_iff_forall_notMem.mpr (fun p h => sec (mem_filter.mp h).2.1)
      simp [em]
  have vb : V.card≤2^c+1 := by
    by_cases bsmall : base a≤c
    · have n : V.card≤(2^(base a)+1).primeFactors.card := count_small_seed (fun p h =>
        ⟨(candidate_info (mem_filter.mp h).1).2.2,(mem_filter.mp h).2.2⟩)
      have s := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bsmall
      have box : (2^(base a)+1).primeFactors ⊆ Icc 1 (2^c+1) := by
        intro p hit
        have dv := Nat.le_of_dvd (by positivity : 0<2^(base a)+1) (Nat.dvd_of_mem_primeFactors hit)
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hit).one_le,by omega⟩
      exact n.trans (by simpa using card_le_card box)
    · have em : V=∅ := eq_empty_iff_forall_notMem.mpr (fun p h => bsmall (mem_filter.mp h).2.1)
      simp [em]
  have zb : Z.card≤cost*c := by
    have zbound : Z.card≤(exceptional S).card*c := count_exits (fun p h =>
      ⟨(candidate_info (mem_filter.mp h).1).2.2,(mem_filter.mp h).2⟩)
    exact zbound.trans (Nat.mul_le_mul_right _ exceptionBound)
  have cover : P⊆F∪G∪V∪U∪Z := by
    intro p vp
    obtain ⟨ps,above,ph⟩ := candidate_info vp
    simp only [mem_union]
    by_cases tail : Tail a p
    · by_cases small : base a≤c ∧ Tail (base a) p
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨vp,small⟩)))
      by_cases cheap : Sector a c ∧ shift p∈rows c
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨vp,cheap.1,tail,cheap.2⟩))
      obtain ⟨_,_,_,_,_,_,_,_,_,four⟩ := mem_filter.mp vp
      refine Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨smaller (le_max_right ..) vp,?_,small,cheap,?_⟩))))
      · obtain ⟨l,r,pr,seed,rt⟩ := tail
        obtain ⟨sd,sz⟩ := contracted_tail (by omega) ph pr seed rt
        refine ⟨l,r,pr,seed,rt,sd,sz,?_⟩
        rintro unit t w aw wp w2
        rw [aw] at seed ⊢
        exact unit_layer wp w2 ph unit four pr seed rt
      · intro prime large unit
        exact no_high_order_unit prime (by omega) large ph four unit tail
    · obtain ⟨s,t,exit⟩ := first_exit ps (by have := (low_bits ph).1; omega) above σpos rp tail trace
      by_cases bad : t∉exceptional S ∨ c<(S.filter (fun r => r∣1+t)).card
      · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨smaller (le_max_left ..) vp,tail,s,t,exit,bad⟩))))
      · push Not at bad
        exact Or.inr (mem_filter.mpr ⟨vp,s,t,exit,bad⟩)
  have size := card_le_card cover
  have z := card_union_le (F∪G∪V∪U) Z
  have u' := card_union_le (F∪G∪V) U
  have v := card_union_le (F∪G) V
  have g := card_union_le F G
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R1
