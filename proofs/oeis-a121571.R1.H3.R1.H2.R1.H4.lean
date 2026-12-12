import OMAReductions.R_oeis_a121571_R1_H3_R1_H2_R1

/-! Count missing sums of distinct prime fourth powers in the eight residue
classes 145 through 152. For a prime p at least seven write p⁴=240w+1.
The small primes leave three possible cardinalities in these classes.
A dynamic program stores the sums in a binary integer per cardinality.
Subtracting the least possible sum in a row and discarding bits outside
the backward-propagated cutoffs keeps the certified calculation finite.
Above each cutoff, overlapping translated intervals of subset sums
supply a representation at every quotient. Credit: @Oceanswave. -/


namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 32000000 8 seedList)[8]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
def seed_check :
    (seedWord >>> 15976560) &&& ((1 <<< 16023440)-1)=((1 <<< 16023440)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 15976560≤q) (hi : q≤31999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=8 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 32000000 (whole seedList 8) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 32000000 seedPrimes 8 q (by omega)
  apply (row_spec 32000000 seedPrimes (by decide +kernel) 8 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

def seedSet := seedPrimes.toFinset

theorem seed_complement (q : ℕ) (lo : 142836280≤q) (hi : q≤158859719) :
    ∃ T ⊆ seedSet, T.card=44 ∧ ∑ p ∈ T, W p=q := by
  have total : ∑ p ∈ seedSet, W p=174836279 := by decide +kernel
  have count : seedSet.card=52 := by decide +kernel
  obtain ⟨s,sub,card,sum⟩ := seed_reach (174836279-q) (by omega) (by omega)
  change s⊆seedSet at sub
  have e := Finset.sum_sdiff sub (f:=W)
  rw [total,sum] at e
  exact ⟨seedSet \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,count,card],by omega⟩

end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

private theorem seed_sub : seedSet⊆primes.toFinset := by
  rw [primes_explicit]
  decide +kernel

def legit (k z : ℕ) (ps : List ℕ) : Bool :=
  let F:=ps.toFinset
  decide (44+F.card=k ∧ (∑ p ∈ F, W p)=z ∧ Disjoint seedSet F ∧ F⊆primeList.toFinset)

private theorem shift_seed {k z : ℕ} {ps : List ℕ} (ok : legit k z ps=true)
    (q : ℕ) (low : z+142836280≤q) (high : q≤z+158859719) : Reach k q := by
  let F:=ps.toFinset
  obtain ⟨size,weight,disj,subset⟩ := of_decide_eq_true ok
  obtain ⟨T,sub,card,sum⟩ := seed_complement (q-z) (by omega) (by omega)
  have d : Disjoint T F := disj.mono_left sub
  have subs : F⊆primes.toFinset := by rw [primes_explicit];exact subset
  refine ⟨T∪F,Finset.union_subset (sub.trans seed_sub) subs,?_,?_⟩
  · rw [Finset.card_union_of_disjoint d,card];exact size
  · rw [Finset.sum_union d,sum,weight];omega

def chain (k last atQ : ℕ) : List (ℕ×List ℕ) → Bool
  | [] => decide (last<atQ)
  | (z,ps)::xs =>
    legit k z ps && decide (z+142836280≤atQ ∧ atQ≤z+158859719) &&
      chain k last (z+158859720) xs

theorem all_reach {k last start : ℕ} (xs : List (ℕ×List ℕ)) (ok : chain k last start xs=true)
    (q : ℕ) (lo : start≤q) (hi : q≤last) : Reach k q := by
  induction xs generalizing start with
  | nil =>
    have e := of_decide_eq_true ok
    omega
  | cons a xs ih =>
    obtain ⟨z,ps⟩ := a
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good,range⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨low,_⟩ := of_decide_eq_true range
    by_cases cap : q≤z+158859719
    · exact shift_seed good _ (by omega) cap
    · exact ih rest (by omega)

theorem rep_of_reach (r q : ℕ) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752)
    (reaches : Reach (r-97) q) : OMA.S_oeis_a121571.Rep (240*q+r) := by
  apply (special_rows r q hr lim).mpr
  apply Or.inl
  exact (row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reaches

end PrimeFourthCover

namespace PrimeFourthCover.Extra
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 160000000 9 seedList)[9]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
def seed_check :
    (seedWord >>> 82015052) &&& ((1 <<< 77984948)-1)=((1 <<< 77984948)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 82015052≤q) (hi : q≤159999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=9 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 160000000 (whole seedList 9) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 160000000 seedPrimes 9 q (by omega)
  apply (row_spec 160000000 seedPrimes (by decide +kernel) 9 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

def seedSet := seedPrimes.toFinset

theorem seed_complement (q : ℕ) (lo : 395077637≤q) (hi : q≤473062584) :
    ∃ T ⊆ seedSet, T.card=55 ∧ ∑ p ∈ T, W p=q := by
  have total : ∑ p ∈ seedSet, W p=555077636 := by decide +kernel
  have count : seedSet.card=64 := by decide +kernel
  obtain ⟨s,sub,card,sum⟩ := seed_reach (555077636-q) (by omega) (by omega)
  change s⊆seedSet at sub
  have e := Finset.sum_sdiff sub (f:=W)
  rw [total,sum] at e
  exact ⟨seedSet \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,count,card],by omega⟩

theorem top152 {q : ℕ} (lo : 395077637≤q) (hi : q≤473062584) : OMA.S_oeis_a121571.Rep (240*q+152) := by
  obtain ⟨t,sub,ct,wt⟩ := seed_complement q lo hi
  have contain : seedSet⊆PrimeFourthRows.primes.toFinset := by rw [primes_explicit];decide +kernel
  apply rep_of_reach 152 q (by decide) (by omega)
  exact ⟨t,sub.trans contain,ct,wt⟩

end PrimeFourthCover.Extra

namespace PrimeFourthCover
def values48 : List (ℕ×List ℕ) := [(88755770,[263, 269, 271, 277]),(104216543,[263, 269, 271, 313]),(120023842,[263, 269, 277, 337]),(135492152,[263, 269, 277, 359]),(150194926,[263, 269, 271, 379]),(164542600,[263, 271, 283, 389]),(180197822,[263, 269, 293, 401]),(195118406,[263, 269, 271, 421]),(210692377,[263, 269, 271, 433]),(224698814,[263, 269, 271, 443]),(240537088,[263, 277, 283, 449]),(255700473,[263, 269, 271, 463]),(271294974,[263, 271, 293, 467]),(287076987,[263, 269, 281, 479]),(302849364,[263, 269, 283, 487]),(318788706,[263, 281, 293, 491]),(334453577,[263, 269, 281, 503]),(348813098,[263, 271, 283, 509]),(364162228,[263, 271, 317, 509]),(380128685,[263, 271, 281, 523]),(395569241,[263, 269, 317, 523]),(411396757,[263, 281, 337, 523]),(426059778,[263, 271, 283, 541]),(441503077,[263, 269, 283, 547]),(457508316,[263, 271, 317, 547]),(473520657,[263, 269, 293, 557]),(487756358,[263, 271, 283, 563]),(503693565,[263, 271, 277, 569]),(519549894,[263, 281, 293, 571]),(534957087,[263, 271, 293, 577]),(550576486,[263, 283, 317, 577]),(565890557,[263, 277, 283, 587]),(581520098,[263, 269, 277, 593]),(596980871,[263, 269, 313, 593]),(612743089,[263, 271, 283, 601]),(628092219,[263, 271, 317, 601]),(643013812,[263, 283, 293, 607]),(657477168,[263, 271, 283, 613]),(672984557,[263, 271, 283, 617]),(688339970,[263, 281, 293, 619]),(704141232,[263, 271, 331, 619]),(718823691,[263, 271, 353, 619]),(733667349,[263, 271, 293, 631]),(749286748,[263, 283, 317, 631]),(764773319,[263, 271, 349, 631]),(780728285,[263, 269, 283, 643]),(796422080,[263, 269, 277, 647]),(811882853,[263, 269, 313, 647]),(826736726,[263, 271, 283, 653]),(842085856,[263, 271, 317, 653]),(857024687,[263, 277, 283, 659]),(872785873,[263, 283, 293, 661]),(887839600,[263, 271, 331, 661]),(902522059,[263, 271, 353, 661]),(918478208,[263, 271, 373, 661]),(934189517,[263, 271, 307, 673]),(948389392,[263, 271, 293, 677]),(964008791,[263, 283, 317, 677]),(979833204,[263, 271, 293, 683]),(995452603,[263, 283, 317, 683]),(1010939174,[263, 271, 349, 683]),(1026572276,[263, 281, 293, 691]),(1042373538,[263, 271, 331, 691]),(1057055997,[263, 271, 353, 691]),(1072428113,[263, 269, 277, 701]),(1087888886,[263, 269, 313, 701]),(1102294965,[263, 271, 337, 701]),(1117092638,[263, 269, 271, 709]),(1132287470,[263, 271, 307, 709]),(1147347877,[263, 277, 331, 709]),(1162030336,[263, 277, 353, 709]),(1177761337,[263, 269, 271, 719]),(1192956169,[263, 271, 307, 719]),(1208016576,[263, 277, 331, 719]),(1222699035,[263, 277, 353, 719]),(1237045357,[263, 271, 293, 727]),(1252664756,[263, 283, 317, 727]),(1267056312,[263, 269, 271, 733])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c48 : chain 48 1417710523 231592050 values48=true := by decide +kernel
def values49 : List (ℕ×List ℕ) := [(114734268,[263, 269, 271, 277, 281]),(130195041,[263, 269, 271, 281, 313]),(144692546,[263, 269, 271, 283, 337]),(160160856,[263, 269, 271, 283, 359]),(176173424,[263, 269, 271, 281, 379]),(190342255,[263, 269, 271, 293, 389]),(205351324,[263, 269, 271, 277, 409]),(221096904,[263, 269, 271, 281, 421]),(236670875,[263, 269, 271, 281, 433]),(251424847,[263, 269, 271, 283, 443]),(266992852,[263, 271, 277, 293, 449]),(282426506,[263, 269, 271, 283, 463]),(298021007,[263, 271, 283, 293, 467]),(313803020,[263, 269, 281, 283, 479]),(329305128,[263, 269, 271, 293, 487]),(343404033,[263, 269, 271, 307, 491]),(357674364,[263, 269, 271, 283, 503]),(373343679,[263, 271, 277, 283, 509]),(388692809,[263, 271, 277, 317, 509]),(402693363,[263, 269, 271, 283, 523]),(418042493,[263, 269, 271, 317, 523]),(433961435,[263, 269, 283, 337, 523]),(449934250,[263, 269, 277, 283, 541]),(463976329,[263, 269, 271, 283, 547]),(479325459,[263, 269, 271, 317, 547]),(494724835,[263, 271, 277, 283, 557]),(509573501,[263, 269, 271, 283, 563]),(525510708,[263, 269, 271, 277, 569]),(541367037,[263, 269, 281, 293, 571]),(556774230,[263, 269, 271, 293, 577]),(572393629,[263, 269, 283, 317, 577]),(588363809,[263, 271, 277, 283, 587]),(603993350,[263, 269, 271, 277, 593]),(619454123,[263, 269, 271, 313, 593]),(634560232,[263, 269, 271, 283, 601]),(649909362,[263, 269, 271, 317, 601]),(665487064,[263, 271, 283, 293, 607]),(681351640,[263, 269, 277, 283, 613]),(696859029,[263, 269, 277, 283, 617]),(711560757,[263, 271, 283, 293, 619]),(725958375,[263, 269, 271, 331, 619]),(740640834,[263, 269, 271, 353, 619]),(755484492,[263, 269, 271, 293, 631]),(771103891,[263, 269, 283, 317, 631]),(786590462,[263, 269, 271, 349, 631]),(802454002,[263, 269, 271, 281, 643]),(816466858,[263, 269, 271, 313, 643]),(831376726,[263, 269, 271, 307, 647]),(846358417,[263, 269, 271, 277, 653]),(861819190,[263, 269, 271, 313, 653]),(876784501,[263, 269, 271, 283, 659]),(892407564,[263, 269, 277, 293, 661]),(906625743,[263, 271, 283, 317, 661]),(921456205,[263, 269, 271, 349, 661]),(937287047,[263, 269, 277, 367, 661]),(953208476,[263, 269, 281, 293, 673]),(968937461,[263, 271, 277, 283, 677]),(984286591,[263, 271, 277, 317, 677]),(999725164,[263, 269, 277, 283, 683]),(1015730403,[263, 271, 277, 317, 683]),(1031351499,[263, 269, 271, 347, 683]),(1046941502,[263, 269, 277, 293, 691]),(1061159681,[263, 271, 283, 317, 691]),(1075990143,[263, 269, 271, 349, 691]),(1091820985,[263, 269, 277, 367, 691]),(1107382759,[263, 269, 271, 307, 701]),(1123099275,[263, 271, 277, 331, 701]),(1138573542,[263, 269, 281, 353, 701]),(1154104613,[263, 269, 271, 307, 709]),(1169821129,[263, 271, 277, 331, 709]),(1185295396,[263, 269, 281, 353, 709]),(1201251545,[263, 269, 281, 373, 709]),(1216740303,[263, 269, 271, 311, 719]),(1231502661,[263, 269, 271, 337, 719]),(1246970971,[263, 269, 271, 359, 719]),(1262367746,[263, 269, 281, 293, 727])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c49 : chain 49 1417710523 257570548 values49=true := by decide +kernel
def values50 : List (ℕ×List ℕ) := [(141460301,[263, 269, 271, 277, 281, 283]),(156809431,[263, 269, 271, 277, 281, 317]),(172728373,[263, 269, 277, 281, 283, 337]),(188673949,[263, 269, 271, 277, 293, 359]),(204391196,[263, 269, 271, 277, 281, 383]),(218984290,[263, 269, 271, 277, 283, 397]),(233525274,[263, 269, 271, 281, 283, 409]),(247822937,[263, 269, 271, 281, 283, 421]),(263396908,[263, 269, 271, 281, 283, 433]),(277403345,[263, 269, 271, 281, 283, 443]),(293062776,[263, 269, 277, 283, 293, 449]),(308405004,[263, 269, 271, 281, 283, 463]),(323946128,[263, 269, 271, 277, 307, 467]),(338810867,[263, 269, 271, 277, 293, 479]),(353835709,[263, 269, 271, 277, 293, 487]),(369382531,[263, 269, 271, 281, 307, 491]),(383652862,[263, 269, 271, 281, 283, 503]),(399143334,[263, 269, 271, 277, 293, 509]),(414762733,[263, 269, 277, 283, 317, 509]),(430729190,[263, 269, 277, 281, 283, 523]),(444768526,[263, 269, 271, 283, 317, 523]),(460417199,[263, 269, 271, 293, 337, 523]),(476390014,[263, 269, 271, 277, 293, 541]),(492012156,[263, 269, 277, 281, 283, 547]),(506051492,[263, 269, 271, 283, 317, 547]),(521972407,[263, 269, 271, 281, 293, 557]),(537609328,[263, 269, 277, 281, 283, 563]),(552236741,[263, 269, 271, 277, 283, 569]),(568093070,[263, 269, 281, 283, 293, 571]),(583500263,[263, 269, 271, 283, 293, 577]),(598849393,[263, 269, 271, 293, 317, 577]),(614163464,[263, 269, 271, 277, 293, 587]),(629971848,[263, 269, 271, 277, 281, 593]),(645432621,[263, 269, 271, 281, 313, 593]),(660538730,[263, 269, 271, 281, 283, 601]),(675887860,[263, 269, 271, 281, 317, 601]),(691412185,[263, 269, 271, 277, 307, 607]),(707330138,[263, 269, 277, 281, 283, 613]),(723314793,[263, 269, 271, 277, 293, 617]),(738933795,[263, 269, 271, 281, 307, 619]),(754215227,[263, 269, 271, 277, 337, 619]),(769683537,[263, 269, 271, 277, 359, 619]),(784923963,[263, 271, 277, 283, 293, 631]),(800769498,[263, 269, 271, 281, 331, 631]),(816199492,[263, 269, 271, 283, 353, 631]),(831714630,[263, 269, 271, 277, 293, 643]),(847069282,[263, 269, 271, 281, 283, 647]),(862418412,[263, 269, 271, 281, 317, 647]),(877066962,[263, 269, 271, 277, 293, 653]),(892686361,[263, 269, 277, 283, 317, 653]),(907493046,[263, 269, 271, 283, 293, 659]),(923151237,[263, 269, 271, 277, 311, 661]),(937913595,[263, 269, 271, 277, 337, 661]),(953381905,[263, 269, 271, 277, 359, 661]),(969078713,[263, 269, 277, 283, 373, 661]),(984964537,[263, 269, 271, 281, 313, 673]),(1000437814,[263, 269, 281, 283, 293, 677]),(1016239076,[263, 269, 271, 283, 331, 677]),(1031881626,[263, 269, 281, 283, 293, 683]),(1047682888,[263, 269, 271, 283, 331, 683]),(1062365347,[263, 269, 271, 283, 353, 683]),(1077685175,[263, 269, 271, 277, 311, 691]),(1092447533,[263, 269, 271, 277, 337, 691]),(1107915843,[263, 269, 271, 277, 359, 691]),(1123075315,[263, 269, 271, 281, 283, 701]),(1138424445,[263, 269, 271, 281, 317, 701]),(1154343387,[263, 269, 281, 283, 337, 701]),(1169797169,[263, 269, 271, 281, 283, 709]),(1185146299,[263, 269, 271, 281, 317, 709]),(1201065241,[263, 269, 281, 283, 337, 709]),(1217010817,[263, 269, 271, 293, 359, 709]),(1233000463,[263, 269, 271, 277, 293, 719]),(1248619862,[263, 269, 277, 283, 317, 719]),(1264106433,[263, 269, 271, 277, 349, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c50 : chain 50 1417710523 284296581 values50=true := by decide +kernel
def values51 : List (ℕ×List ℕ) := [(172168846,[263, 269, 271, 277, 281, 283, 293]),(187517976,[263, 269, 271, 277, 281, 293, 317]),(203274816,[263, 269, 271, 277, 281, 283, 349]),(217048329,[263, 269, 271, 277, 281, 283, 367]),(231117229,[263, 269, 271, 277, 281, 283, 383]),(244962788,[263, 269, 271, 277, 281, 283, 397]),(258055855,[263, 269, 271, 277, 281, 283, 409]),(272353518,[263, 269, 271, 277, 281, 283, 421]),(287927489,[263, 269, 271, 277, 281, 283, 433]),(301933926,[263, 269, 271, 277, 281, 283, 443]),(316983945,[263, 269, 271, 281, 283, 293, 449]),(332935585,[263, 269, 271, 277, 281, 283, 463]),(348530086,[263, 271, 277, 281, 283, 293, 467]),(360806853,[263, 269, 271, 277, 281, 283, 479]),(375831695,[263, 269, 271, 277, 281, 283, 487]),(389805134,[263, 269, 271, 281, 283, 293, 491]),(404529923,[263, 269, 271, 277, 283, 293, 499]),(420436376,[263, 269, 271, 277, 281, 311, 503]),(435152176,[263, 269, 271, 277, 283, 313, 509]),(448461203,[263, 269, 271, 277, 281, 283, 521]),(464235919,[263, 269, 271, 277, 283, 307, 523]),(480217733,[263, 269, 271, 277, 281, 337, 523]),(495686043,[263, 269, 271, 277, 281, 359, 523]),(511651321,[263, 269, 271, 277, 281, 313, 541]),(527485876,[263, 269, 271, 277, 283, 311, 547]),(542520476,[263, 269, 271, 277, 281, 283, 557]),(557869606,[263, 269, 271, 277, 281, 317, 557]),(573347901,[263, 269, 271, 277, 281, 313, 563]),(589118405,[263, 269, 271, 277, 283, 293, 571]),(603300797,[263, 269, 271, 277, 281, 283, 577]),(618649927,[263, 269, 271, 277, 281, 317, 577]),(634568869,[263, 269, 277, 281, 283, 337, 577]),(650172306,[263, 269, 271, 277, 283, 313, 587]),(665589283,[263, 271, 277, 281, 283, 293, 593]),(677869291,[263, 269, 271, 277, 281, 283, 599]),(693304604,[263, 269, 277, 281, 283, 293, 601]),(707104741,[263, 269, 271, 277, 281, 283, 607]),(722453871,[263, 269, 271, 277, 281, 317, 607]),(738038683,[263, 269, 277, 281, 283, 293, 613]),(753178434,[263, 269, 271, 277, 281, 283, 619]),(768527564,[263, 269, 271, 277, 281, 317, 619]),(784446506,[263, 269, 277, 281, 283, 337, 619]),(800392082,[263, 269, 271, 277, 293, 359, 619]),(816023915,[263, 269, 271, 277, 283, 313, 631]),(831221802,[263, 269, 271, 281, 283, 337, 631]),(844890285,[263, 269, 271, 277, 281, 283, 641]),(859888580,[263, 269, 271, 281, 283, 293, 643]),(875582375,[263, 269, 271, 277, 281, 293, 647]),(891201774,[263, 269, 277, 281, 283, 317, 647]),(905240912,[263, 269, 271, 281, 283, 293, 653]),(920590042,[263, 269, 271, 281, 293, 317, 653]),(936184982,[263, 271, 277, 281, 283, 293, 659]),(950889658,[263, 269, 271, 277, 283, 313, 661]),(966087545,[263, 269, 271, 281, 283, 337, 661]),(981555855,[263, 269, 271, 281, 283, 359, 661]),(996229797,[263, 269, 271, 277, 281, 283, 673]),(1011578927,[263, 269, 271, 277, 281, 317, 673]),(1027019044,[263, 269, 271, 277, 281, 307, 677]),(1042217574,[263, 269, 271, 281, 283, 331, 677]),(1057068316,[263, 271, 277, 281, 283, 293, 683]),(1072213469,[263, 269, 271, 277, 283, 331, 683]),(1086895928,[263, 269, 271, 277, 283, 353, 683]),(1102444217,[263, 269, 271, 277, 283, 307, 691]),(1118426031,[263, 269, 271, 277, 281, 337, 691]),(1133894341,[263, 269, 271, 277, 281, 359, 691]),(1147605896,[263, 269, 271, 277, 281, 283, 701]),(1162955026,[263, 269, 271, 277, 281, 317, 701]),(1178873968,[263, 269, 277, 281, 283, 337, 701]),(1194327750,[263, 269, 271, 277, 281, 283, 709]),(1209676880,[263, 269, 271, 277, 281, 317, 709]),(1225595822,[263, 269, 277, 281, 283, 337, 709]),(1241541398,[263, 269, 271, 277, 293, 359, 709]),(1254996449,[263, 269, 271, 277, 281, 283, 719]),(1270345579,[263, 269, 271, 277, 281, 317, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c51 : chain 51 1417710523 315005126 values51=true := by decide +kernel
def values52 : List (ℕ×List ℕ) := [(209180821,[263, 269, 271, 277, 281, 283, 293, 307]),(222183899,[263, 269, 271, 277, 281, 283, 293, 331]),(236866358,[263, 269, 271, 277, 281, 283, 293, 353]),(252822507,[263, 269, 271, 277, 281, 283, 293, 373]),(267577367,[263, 269, 271, 277, 281, 283, 293, 389]),(279906186,[263, 269, 271, 277, 281, 283, 293, 401]),(295067830,[263, 269, 271, 277, 281, 283, 307, 409]),(309365493,[263, 269, 271, 277, 281, 283, 307, 421]),(324939464,[263, 269, 271, 277, 281, 283, 307, 433]),(340912892,[263, 269, 271, 277, 281, 283, 311, 443]),(353910116,[263, 269, 271, 277, 281, 283, 293, 457]),(363644130,[263, 269, 271, 277, 281, 283, 293, 463]),(379630038,[263, 269, 271, 277, 281, 283, 313, 467]),(391515398,[263, 269, 271, 277, 281, 283, 293, 479]),(406540240,[263, 269, 271, 277, 281, 283, 293, 487]),(420639145,[263, 269, 271, 277, 281, 283, 307, 491]),(430508421,[263, 269, 271, 277, 281, 283, 293, 499]),(445195418,[263, 269, 271, 277, 281, 283, 307, 503]),(461130674,[263, 269, 271, 277, 281, 283, 313, 509]),(474880644,[263, 269, 271, 277, 281, 283, 337, 509]),(490214417,[263, 269, 271, 277, 281, 283, 307, 523]),(503217495,[263, 269, 271, 277, 281, 283, 331, 523]),(517899954,[263, 269, 271, 277, 281, 283, 353, 523]),(529094545,[263, 269, 271, 277, 281, 283, 293, 541]),(544443675,[263, 269, 271, 277, 281, 293, 317, 541]),(556560571,[263, 269, 271, 277, 281, 283, 317, 547]),(572209244,[263, 269, 271, 277, 281, 293, 337, 547]),(584595639,[263, 269, 271, 277, 281, 283, 317, 557]),(600073934,[263, 269, 271, 277, 281, 283, 313, 563]),(615096903,[263, 269, 271, 277, 281, 283, 293, 571]),(630446033,[263, 269, 271, 277, 281, 293, 317, 571]),(645375960,[263, 269, 271, 277, 281, 283, 317, 577]),(661024633,[263, 269, 271, 277, 281, 293, 337, 577]),(676150804,[263, 269, 271, 277, 281, 283, 313, 587]),(687406426,[263, 269, 271, 277, 281, 283, 293, 593]),(702755556,[263, 269, 271, 277, 281, 293, 317, 593]),(715777856,[263, 269, 271, 277, 281, 283, 293, 601]),(731126986,[263, 269, 271, 277, 281, 293, 317, 601]),(747096095,[263, 269, 271, 277, 281, 283, 313, 607]),(760511935,[263, 269, 271, 277, 281, 283, 293, 613]),(776019324,[263, 269, 271, 277, 281, 283, 293, 617]),(790190409,[263, 269, 271, 277, 281, 283, 307, 619]),(803193487,[263, 269, 271, 277, 281, 283, 331, 619]),(817875946,[263, 269, 271, 277, 281, 283, 353, 619]),(832719604,[263, 269, 271, 277, 281, 283, 293, 631]),(848068734,[263, 269, 271, 277, 281, 293, 317, 631]),(863825574,[263, 269, 271, 277, 281, 283, 349, 631]),(875598830,[263, 269, 271, 277, 281, 283, 293, 641]),(890722591,[263, 269, 271, 277, 281, 283, 307, 643]),(902308408,[263, 269, 271, 277, 281, 283, 293, 647]),(917657538,[263, 269, 271, 277, 281, 293, 317, 647]),(929771493,[263, 269, 271, 277, 281, 283, 293, 653]),(945120623,[263, 269, 271, 277, 281, 293, 317, 653]),(958002125,[263, 269, 271, 277, 281, 283, 293, 659]),(973888777,[263, 269, 271, 277, 281, 283, 307, 661]),(986891855,[263, 269, 271, 277, 281, 283, 331, 661]),(1001574314,[263, 269, 271, 277, 281, 283, 353, 661]),(1017530463,[263, 269, 271, 277, 281, 283, 373, 661]),(1033241772,[263, 269, 271, 277, 281, 283, 307, 673]),(1047441647,[263, 269, 271, 277, 281, 283, 293, 677]),(1062790777,[263, 269, 271, 277, 281, 293, 317, 677]),(1078547617,[263, 269, 271, 277, 281, 283, 349, 677]),(1094234589,[263, 269, 271, 277, 281, 293, 317, 683]),(1109991429,[263, 269, 271, 277, 281, 283, 349, 683]),(1122119285,[263, 269, 271, 277, 281, 283, 293, 691]),(1137468415,[263, 269, 271, 277, 281, 293, 317, 691]),(1153225255,[263, 269, 271, 277, 281, 283, 349, 691]),(1166998768,[263, 269, 271, 277, 281, 283, 367, 691]),(1178314441,[263, 269, 271, 277, 281, 283, 293, 701]),(1193663571,[263, 269, 271, 277, 281, 293, 317, 701]),(1209420411,[263, 269, 271, 277, 281, 283, 349, 701]),(1225036295,[263, 269, 271, 277, 281, 283, 293, 709]),(1240385425,[263, 269, 271, 277, 281, 293, 317, 709]),(1256142265,[263, 269, 271, 277, 281, 283, 349, 709]),(1269915778,[263, 269, 271, 277, 281, 283, 367, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c52 : chain 52 1417710523 352017101 values52=true := by decide +kernel
def values53 : List (ℕ×List ℕ) := [(248159787,[263, 269, 271, 277, 281, 283, 293, 307, 311]),(262922145,[263, 269, 271, 277, 281, 283, 293, 307, 337]),(278390455,[263, 269, 271, 277, 281, 283, 293, 307, 359]),(292813861,[263, 269, 271, 277, 281, 283, 293, 313, 373]),(307568721,[263, 269, 271, 277, 281, 283, 293, 313, 389]),(321981349,[263, 269, 271, 277, 281, 283, 293, 317, 401]),(337604424,[263, 269, 271, 277, 281, 283, 293, 307, 419]),(352960609,[263, 269, 271, 277, 281, 283, 293, 307, 431]),(366915966,[263, 269, 271, 277, 281, 283, 293, 313, 439]),(381505880,[263, 269, 271, 277, 281, 283, 293, 313, 449]),(397369052,[263, 269, 271, 277, 281, 283, 293, 307, 461]),(412422392,[263, 269, 271, 277, 281, 283, 293, 317, 467]),(424088553,[263, 269, 271, 277, 281, 283, 293, 337, 467]),(439893991,[263, 269, 271, 277, 281, 283, 307, 317, 479]),(454327069,[263, 269, 271, 277, 281, 283, 293, 313, 491]),(469487387,[263, 269, 271, 277, 281, 283, 293, 311, 499]),(480967151,[263, 269, 271, 277, 281, 283, 293, 317, 503]),(493923028,[263, 269, 271, 277, 281, 283, 293, 317, 509]),(505589189,[263, 269, 271, 277, 281, 283, 293, 337, 509]),(520922962,[263, 269, 271, 277, 281, 283, 293, 307, 523]),(533926040,[263, 269, 271, 277, 281, 283, 293, 331, 523]),(548608499,[263, 269, 271, 277, 281, 283, 293, 353, 523]),(564564648,[263, 269, 271, 277, 281, 283, 293, 373, 523]),(579109598,[263, 269, 271, 277, 281, 283, 293, 331, 541]),(593572546,[263, 269, 271, 277, 281, 283, 307, 317, 547]),(607008468,[263, 269, 271, 277, 281, 283, 293, 349, 547]),(621607614,[263, 269, 271, 277, 281, 283, 307, 317, 557]),(632866288,[263, 269, 271, 277, 281, 283, 293, 317, 563]),(647902750,[263, 269, 271, 277, 281, 283, 293, 311, 569]),(663475496,[263, 269, 271, 277, 281, 283, 307, 317, 571]),(676084505,[263, 269, 271, 277, 281, 283, 293, 317, 577]),(687750666,[263, 269, 271, 277, 281, 283, 293, 337, 577]),(703218976,[263, 269, 271, 277, 281, 283, 293, 359, 577]),(716883048,[263, 269, 271, 277, 281, 283, 293, 331, 587]),(729481589,[263, 269, 271, 277, 281, 283, 293, 317, 593]),(741147750,[263, 269, 271, 277, 281, 283, 293, 337, 593]),(755769210,[263, 269, 271, 277, 281, 283, 293, 313, 601]),(769519180,[263, 269, 271, 277, 281, 283, 293, 337, 601]),(779888449,[263, 269, 271, 277, 281, 283, 293, 317, 607]),(791554610,[263, 269, 271, 277, 281, 283, 293, 337, 607]),(802587098,[263, 269, 271, 277, 281, 283, 293, 317, 613]),(818094487,[263, 269, 271, 277, 281, 283, 293, 317, 617]),(833902032,[263, 269, 271, 277, 281, 283, 293, 331, 619]),(848584491,[263, 269, 271, 277, 281, 283, 293, 353, 619]),(864540640,[263, 269, 271, 277, 281, 283, 293, 373, 619]),(874794767,[263, 269, 271, 277, 281, 283, 293, 317, 631]),(886460928,[263, 269, 271, 277, 281, 283, 293, 337, 631]),(901929238,[263, 269, 271, 277, 281, 283, 293, 359, 631]),(917673993,[263, 269, 271, 277, 281, 283, 293, 317, 641]),(932797754,[263, 269, 271, 277, 281, 283, 307, 317, 643]),(944383571,[263, 269, 271, 277, 281, 283, 293, 317, 647]),(956049732,[263, 269, 271, 277, 281, 283, 293, 337, 647]),(971846656,[263, 269, 271, 277, 281, 283, 293, 317, 653]),(983512817,[263, 269, 271, 277, 281, 283, 293, 337, 653]),(997993479,[263, 269, 271, 277, 281, 283, 293, 313, 659]),(1009660510,[263, 269, 271, 277, 281, 283, 293, 317, 661]),(1021326671,[263, 269, 271, 277, 281, 283, 293, 337, 661]),(1036794981,[263, 269, 271, 277, 281, 283, 293, 359, 661]),(1048239008,[263, 269, 271, 277, 281, 283, 293, 373, 661]),(1063950317,[263, 269, 271, 277, 281, 283, 293, 307, 673]),(1076953395,[263, 269, 271, 277, 281, 283, 293, 331, 673]),(1089516810,[263, 269, 271, 277, 281, 283, 293, 317, 677]),(1101182971,[263, 269, 271, 277, 281, 283, 293, 337, 677]),(1115897434,[263, 269, 271, 277, 281, 283, 293, 307, 683]),(1128900512,[263, 269, 271, 277, 281, 283, 293, 331, 683]),(1143582971,[263, 269, 271, 277, 281, 283, 293, 353, 683]),(1159131260,[263, 269, 271, 277, 281, 283, 293, 307, 691]),(1172134338,[263, 269, 271, 277, 281, 283, 293, 331, 691]),(1186816797,[263, 269, 271, 277, 281, 283, 293, 353, 691]),(1202772946,[263, 269, 271, 277, 281, 283, 293, 373, 691]),(1218305795,[263, 269, 271, 277, 281, 283, 293, 313, 701]),(1232055765,[263, 269, 271, 277, 281, 283, 293, 337, 701]),(1247524075,[263, 269, 271, 277, 281, 283, 293, 359, 701]),(1262048270,[263, 269, 271, 277, 281, 283, 293, 307, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c53 : chain 53 1417710523 390996067 values53=true := by decide +kernel
def values54 : List (ℕ×List ℕ) := [(288151141,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313]),(302913499,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337]),(318381809,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359]),(334129524,[263, 269, 271, 277, 281, 283, 293, 307, 311, 379]),(349643884,[263, 269, 271, 277, 281, 283, 293, 313, 317, 389]),(364755341,[263, 269, 271, 277, 281, 283, 293, 307, 311, 409]),(380065392,[263, 269, 271, 277, 281, 283, 293, 307, 313, 421]),(395639363,[263, 269, 271, 277, 281, 283, 293, 307, 313, 433]),(411612791,[263, 269, 271, 277, 281, 283, 293, 311, 313, 443]),(423581043,[263, 269, 271, 277, 281, 283, 293, 313, 317, 449]),(439444215,[263, 269, 271, 277, 281, 283, 293, 307, 317, 461]),(452413746,[263, 269, 271, 277, 281, 283, 293, 313, 317, 467]),(467506339,[263, 269, 271, 277, 281, 283, 293, 307, 311, 479]),(482531181,[263, 269, 271, 277, 281, 283, 293, 307, 311, 487]),(496402232,[263, 269, 271, 277, 281, 283, 293, 313, 317, 491]),(511562550,[263, 269, 271, 277, 281, 283, 293, 311, 317, 499]),(525919016,[263, 269, 271, 277, 281, 283, 293, 307, 331, 503]),(541854272,[263, 269, 271, 277, 281, 283, 293, 313, 331, 509]),(556173077,[263, 269, 271, 277, 281, 283, 293, 307, 313, 521]),(570938015,[263, 269, 271, 277, 281, 283, 293, 307, 331, 523]),(585620474,[263, 269, 271, 277, 281, 283, 293, 307, 353, 523]),(601576623,[263, 269, 271, 277, 281, 283, 293, 307, 373, 523]),(616121573,[263, 269, 271, 277, 281, 283, 293, 307, 331, 541]),(627260470,[263, 269, 271, 277, 281, 283, 293, 313, 317, 547]),(642615625,[263, 269, 271, 277, 281, 283, 293, 307, 347, 547]),(655295538,[263, 269, 271, 277, 281, 283, 293, 313, 317, 557]),(669878263,[263, 269, 271, 277, 281, 283, 293, 307, 317, 563]),(684914725,[263, 269, 271, 277, 281, 283, 293, 307, 311, 569]),(697163420,[263, 269, 271, 277, 281, 283, 293, 313, 317, 571]),(713096480,[263, 269, 271, 277, 281, 283, 293, 307, 317, 577]),(727742020,[263, 269, 271, 277, 281, 283, 293, 313, 337, 577]),(742858936,[263, 269, 271, 277, 281, 283, 293, 307, 311, 587]),(757621294,[263, 269, 271, 277, 281, 283, 293, 307, 337, 587]),(769472943,[263, 269, 271, 277, 281, 283, 293, 313, 317, 593]),(784568777,[263, 269, 271, 277, 281, 283, 293, 307, 311, 599]),(797844373,[263, 269, 271, 277, 281, 283, 293, 313, 317, 601]),(813804227,[263, 269, 271, 277, 281, 283, 293, 307, 311, 607]),(828566585,[263, 269, 271, 277, 281, 283, 293, 307, 337, 607]),(842578452,[263, 269, 271, 277, 281, 283, 293, 313, 317, 613]),(858085841,[263, 269, 271, 277, 281, 283, 293, 313, 317, 617]),(873893386,[263, 269, 271, 277, 281, 283, 293, 313, 331, 619]),(888575845,[263, 269, 271, 277, 281, 283, 293, 313, 353, 619]),(904531994,[263, 269, 271, 277, 281, 283, 293, 313, 373, 619]),(919746632,[263, 269, 271, 277, 281, 283, 293, 307, 331, 631]),(934429091,[263, 269, 271, 277, 281, 283, 293, 307, 353, 631]),(950385240,[263, 269, 271, 277, 281, 283, 293, 307, 373, 631]),(965473290,[263, 269, 271, 277, 281, 283, 293, 311, 317, 643]),(981395546,[263, 269, 271, 277, 281, 283, 293, 307, 317, 647]),(996041086,[263, 269, 271, 277, 281, 283, 293, 313, 337, 647]),(1011838010,[263, 269, 271, 277, 281, 283, 293, 313, 317, 653]),(1027193165,[263, 269, 271, 277, 281, 283, 293, 307, 347, 653]),(1040068642,[263, 269, 271, 277, 281, 283, 293, 313, 317, 659]),(1054612375,[263, 269, 271, 277, 281, 283, 293, 307, 331, 661]),(1069294834,[263, 269, 271, 277, 281, 283, 293, 307, 353, 661]),(1085250983,[263, 269, 271, 277, 281, 283, 293, 307, 373, 661]),(1100005843,[263, 269, 271, 277, 281, 283, 293, 307, 389, 661]),(1115932361,[263, 269, 271, 277, 281, 283, 293, 311, 331, 673]),(1129508164,[263, 269, 271, 277, 281, 283, 293, 313, 317, 677]),(1144863319,[263, 269, 271, 277, 281, 283, 293, 307, 347, 677]),(1159939588,[263, 269, 271, 277, 281, 283, 293, 311, 317, 683]),(1174701946,[263, 269, 271, 277, 281, 283, 293, 317, 337, 683]),(1190170256,[263, 269, 271, 277, 281, 283, 293, 317, 359, 683]),(1204185802,[263, 269, 271, 277, 281, 283, 293, 313, 317, 691]),(1219540957,[263, 269, 271, 277, 281, 283, 293, 307, 347, 691]),(1234719288,[263, 269, 271, 277, 281, 283, 293, 307, 367, 691]),(1248788188,[263, 269, 271, 277, 281, 283, 293, 307, 383, 691]),(1260380958,[263, 269, 271, 277, 281, 283, 293, 313, 317, 701])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c54 : chain 54 1417710523 430987421 values54=true := by decide +kernel
def values55 : List (ℕ×List ℕ) := [(330226304,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]),(344988662,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 337]),(360456972,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 359]),(376204687,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 379]),(391653628,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 397]),(406830504,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 409]),(422140555,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 421]),(437714526,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 433]),(453687954,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 443]),(468532908,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 449]),(482722622,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 463]),(497365611,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 467]),(512560881,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 479]),(527585723,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 487]),(543437906,[263, 269, 271, 277, 281, 283, 293, 307, 317, 331, 491]),(557970480,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 503]),(572893348,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 509]),(588248503,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 509]),(602989479,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 523]),(618706440,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 523]),(634174750,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 523]),(650140028,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 541]),(664272445,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 547]),(679989406,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 547]),(694274504,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 557]),(709869617,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 563]),(724906079,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 569]),(736142386,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 571]),(752075446,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 577]),(766837804,[263, 269, 271, 277, 281, 283, 293, 307, 317, 337, 577]),(782850290,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 587]),(797612648,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 587]),(813412420,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 593]),(827656328,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 599]),(842796238,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 601]),(856891778,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 607]),(872608739,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 607]),(887530317,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 613]),(902965471,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 619]),(918682432,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 619]),(934150742,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 619]),(948701899,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 631]),(963464257,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 631]),(978932567,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359, 631]),(994677322,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 641]),(1010425155,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 643]),(1023353891,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 647]),(1038709046,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 647]),(1050816976,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 653]),(1066172131,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 653]),(1079047608,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 659]),(1094603729,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 661]),(1109286188,[263, 269, 271, 277, 281, 283, 293, 307, 313, 353, 661]),(1125242337,[263, 269, 271, 277, 281, 283, 293, 307, 313, 373, 661]),(1139997197,[263, 269, 271, 277, 281, 283, 293, 307, 313, 389, 661]),(1155923715,[263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 673]),(1168487130,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 677]),(1183842285,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 677]),(1197963951,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 683]),(1213680912,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 683]),(1229149222,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 683]),(1243164768,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 691]),(1258519923,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 691]),(1273698254,[263, 269, 271, 277, 281, 283, 293, 307, 311, 367, 691])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
def c55 : chain 55 1417710523 473062584 values55=true := by decide +kernel
end PrimeFourthCover


namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

theorem finish_residue {r b z : ℕ} (hr : 145≤r ∧ r≤152) (cap : 240*b+r≤340250525752)
    (xs : List (ℕ×List ℕ)) (upper : chain (r-97) 1417710523 b xs=true)
    (low : ((range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))).card=z) : missed r=z := by
  rw [missed,←low]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨q0,le,_,no⟩
    refine ⟨?_,no⟩
    by_contra! high
    exact no (rep_of_reach r q hr le (all_reach xs upper q high (by omega)))
  · rintro ⟨qb,no⟩
    exact ⟨by omega,by omega,by omega,no⟩

theorem sum_eight (f : ℕ → ℕ) :
    (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0) =
      f 145+f 146+f 147+f 148+f 149+f 150+f 151+f 152 := by
  have reindex : (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0)=∑ k∈range 8,f (145+k) := by
    rw [←sum_filter]
    apply sum_bij (fun r _ => r-145)
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      have h := (mem_filter.mp hi).2
      have k := (mem_filter.mp hj).2
      omega
    · intro k hk
      have h := mem_range.mp hk
      exact ⟨145+k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact congrArg f (by omega)
  rw [reindex]
  simp only [sum_range_succ,sum_range_zero,zero_add]
end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal

namespace PrimeFourthCover.Large
open Finset PrimeFourthRows PrimeFourthBand PrimeFourthCover
private theorem seed_sub : Extra.seedSet⊆primes.toFinset := by
  rw [primes_explicit]
  decide +kernel

def legit (k z : ℕ) (ps : List ℕ) : Bool :=
  let F:=ps.toFinset
  decide (55+F.card=k ∧ (∑ p ∈ F, W p)=z ∧ Disjoint Extra.seedSet F ∧ F⊆primeList.toFinset)

private theorem shift_seed {k z : ℕ} {ps : List ℕ} (ok : legit k z ps=true)
    (q : ℕ) (low : z+395077637≤q) (high : q≤z+473062584) : Reach k q := by
  let F:=ps.toFinset
  obtain ⟨size,weight,disj,subset⟩ := of_decide_eq_true ok
  obtain ⟨T,sub,card,sum⟩ := Extra.seed_complement (q-z) (by omega) (by omega)
  have d : Disjoint T F := disj.mono_left sub
  have subs : F⊆primes.toFinset := by rw [primes_explicit];exact subset
  refine ⟨T∪F,Finset.union_subset (sub.trans seed_sub) subs,?_,?_⟩
  · rw [Finset.card_union_of_disjoint d,card];exact size
  · change (∑ p ∈ T, W p)=q-z at sum;rw [Finset.sum_union d,sum,weight];omega

def chain (k last atQ : ℕ) : List (ℕ×List ℕ) → Bool
  | [] => decide (last<atQ)
  | (z,ps)::xs =>
    legit k z ps && decide (z+395077637≤atQ ∧ atQ≤z+473062584) &&
      chain k last (z+473062585) xs

theorem all_reach {k last start : ℕ} (xs : List (ℕ×List ℕ)) (ok : chain k last start xs=true)
    (q : ℕ) (lo : start≤q) (hi : q≤last) : Reach k q := by
  induction xs generalizing start with
  | nil =>
    have e := of_decide_eq_true ok
    omega
  | cons a xs ih =>
    obtain ⟨z,ps⟩ := a
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good,range⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨low,_⟩ := of_decide_eq_true range
    by_cases cap : q≤z+473062584
    · exact shift_seed good _ (by omega) cap
    · exact ih rest (by omega)

end PrimeFourthCover.Large
namespace PrimeFourthCover
theorem tail52 : ∀ q, 352017101≤q → q≤1417710523 → Reach 52 q := all_reach values52 c52
theorem tail53 : ∀ q, 390996067≤q → q≤1417710523 → Reach 53 q := all_reach values53 c53
theorem tail54 : ∀ q, 430987421≤q → q≤1417710523 → Reach 54 q := all_reach values54 c54
theorem tail55 : ∀ q, 473062584≤q → q≤1417710523 → Reach 55 q := all_reach values55 c55
def large56 : List (ℕ×List ℕ) := [(53741324,[337]),(130893217,[421]),(198178383,[467]),(266723142,[503]),(311742141,[523]),(373025107,[547]),(442928057,[571]),(515237580,[593]),(588343089,[613]),(660550758,[631]),(730139562,[647]),(795416501,[661]),(854769496,[673]),(906716613,[683]),(949950439,[691])]
set_option maxRecDepth 10000 in
def lg56 : Large.chain 56 1417710523 448818961 large56=true := by decide +kernel
theorem tail56 : ∀ q, 448818961≤q → q≤1417710523 → Reach 56 q := Large.all_reach large56 lg56
def large57 : List (ℕ×List ℕ) := [(114151021,[337, 347]),(191302914,[347, 421]),(267388017,[359, 467]),(344376531,[353, 509]),(421623211,[353, 541]),(496669381,[337, 571]),(568978904,[337, 593]),(642084413,[337, 613]),(714292082,[337, 631]),(791954077,[349, 647]),(864626135,[359, 661]),(939970313,[353, 677]),(1014647951,[353, 691])]
set_option maxRecDepth 10000 in
def lg57 : Large.chain 57 1417710523 509228658 large57=true := by decide +kernel
theorem tail57 : ∀ q, 509228658≤q → q≤1417710523 → Reach 57 q := Large.all_reach large57 lg57
def large58 : List (ℕ×List ℕ) := [(175965536,[337, 347, 349]),(253844175,[337, 359, 421]),(327507735,[337, 367, 467]),(402629977,[337, 359, 509]),(479876657,[337, 359, 541]),(557079078,[337, 347, 571]),(633676416,[337, 353, 593]),(711294047,[337, 359, 613]),(783501716,[337, 359, 631]),(859468914,[337, 367, 647]),(935127562,[337, 379, 661]),(1009667786,[337, 373, 677])]
set_option maxRecDepth 10000 in
def lg58 : Large.chain 58 1417710523 571043173 large58=true := by decide +kernel
theorem tail58 : ∀ q, 571043173≤q → q≤1417710523 → Reach 58 q := Large.all_reach large58 lg58
def large59 : List (ℕ×List ℕ) := [(240663048,[337, 347, 349, 353]),(318541687,[337, 353, 359, 421]),(395312088,[337, 347, 349, 479]),(470822886,[337, 349, 367, 509]),(548069566,[337, 349, 367, 541]),(623181408,[337, 349, 353, 571]),(700003053,[337, 349, 359, 593]),(775991559,[337, 353, 359, 613]),(851694625,[337, 349, 367, 631]),(929232059,[337, 353, 373, 647]),(1006380861,[337, 349, 389, 661])]
set_option maxRecDepth 10000 in
def lg59 : Large.chain 59 1417710523 635740685 large59=true := by decide +kernel
theorem tail59 : ∀ q, 635740685≤q → q≤1417710523 → Reach 59 q := Large.all_reach large59 lg59
def large60 : List (ℕ×List ℕ) := [(309872682,[337, 347, 349, 353, 359]),(387130236,[337, 347, 349, 353, 433]),(464521722,[337, 347, 349, 359, 479]),(541614292,[337, 347, 349, 379, 509]),(618200277,[337, 347, 349, 359, 547]),(694481621,[337, 347, 349, 367, 571]),(771856777,[337, 347, 349, 373, 593]),(849025648,[337, 347, 349, 359, 617]),(926173222,[337, 347, 349, 383, 631]),(1002777817,[337, 347, 349, 359, 653])]
set_option maxRecDepth 10000 in
def lg60 : Large.chain 60 1417710523 704950319 large60=true := by decide +kernel
theorem tail60 : ∀ q, 704950319≤q → q≤1417710523 → Reach 60 q := Large.all_reach large60 lg60
def large61 : List (ℕ×List ℕ) := [(385460710,[337, 347, 349, 353, 359, 367]),(462718264,[337, 347, 349, 353, 367, 433]),(540663261,[337, 347, 349, 353, 373, 479]),(616873584,[337, 347, 349, 353, 359, 521]),(694341816,[337, 347, 349, 353, 373, 547]),(771713178,[337, 347, 349, 353, 359, 577]),(846281672,[337, 347, 349, 353, 359, 599]),(921590815,[337, 347, 349, 353, 359, 619]),(996622327,[337, 347, 349, 353, 389, 631])]
set_option maxRecDepth 10000 in
def lg61 : Large.chain 61 1417710523 780538347 large61=true := by decide +kernel
theorem tail61 : ∀ q, 780538347≤q → q≤1417710523 → Reach 61 q := Large.all_reach large61 lg61
def large62 : List (ℕ×List ℕ) := [(466114371,[337, 347, 349, 353, 359, 367, 373]),(540216476,[337, 347, 349, 353, 359, 367, 439]),(615188971,[337, 347, 349, 353, 359, 379, 479]),(692461612,[337, 347, 349, 353, 359, 367, 521]),(768867526,[337, 347, 349, 353, 359, 379, 547]),(842457667,[337, 347, 349, 353, 359, 383, 571]),(914767190,[337, 347, 349, 353, 359, 383, 593]),(989311188,[337, 347, 349, 353, 359, 367, 617])]
set_option maxRecDepth 10000 in
def lg62 : Large.chain 62 1417710523 861192008 large62=true := by decide +kernel
theorem tail62 : ∀ q, 861192008≤q → q≤1417710523 → Reach 62 q := Large.all_reach large62 lg62
def large63 : List (ℕ×List ℕ) := [(552084108,[337, 347, 349, 353, 359, 367, 373, 379]),(626587996,[337, 347, 349, 353, 359, 367, 373, 443]),(700485765,[337, 347, 349, 353, 359, 367, 373, 487]),(777856512,[337, 347, 349, 353, 359, 367, 373, 523]),(853894338,[337, 347, 349, 353, 359, 367, 389, 547]),(927954867,[337, 347, 349, 353, 359, 367, 373, 577]),(1002523361,[337, 347, 349, 353, 359, 367, 373, 599])]
set_option maxRecDepth 10000 in
def lg63 : Large.chain 63 1417710523 947161745 large63=true := by decide +kernel
theorem tail63 : ∀ q, 947161745≤q → q≤1417710523 → Reach 63 q := Large.all_reach large63 lg63
def large64 : List (ℕ×List ℕ) := [(641741036,[337, 347, 349, 353, 359, 367, 373, 379, 383]),(716244924,[337, 347, 349, 353, 359, 367, 373, 383, 443]),(790142693,[337, 347, 349, 353, 359, 367, 373, 383, 487]),(867513440,[337, 347, 349, 353, 359, 367, 373, 383, 523]),(942641965,[337, 347, 349, 353, 359, 367, 373, 397, 547]),(1017611795,[337, 347, 349, 353, 359, 367, 373, 383, 577])]
set_option maxRecDepth 10000 in
def lg64 : Large.chain 64 1417710523 1036818673 large64=true := by decide +kernel
theorem tail64 : ∀ q, 1036818673≤q → q≤1417710523 → Reach 64 q := Large.all_reach large64 lg64
end PrimeFourthCover

namespace Pure63
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([392084119,442099162])
def s2 := mk 61 ([338342856,392084170,442099162])
def s3 := mk 119 ([277933278,338342965,392084228,442099162])
def s4 := mk 348 ([216119111,277933616,338343252,392084457,442099162])
def s5 := mk 543 ([151422142,216119644,277934098,338343676,392084652,442099162])
def s6 := mk 1166 ([82213674,151423298,216120749,277935145,338344494,392085275,442099162])
def s7 := mk 2947 ([6628593,82216611,151426184,216123577,277937744,338346898,392087056,442099162])
def s8 := mk 3848 ([0,6632431,82220398,151429913,216127077,277941049,338349580,392087957,442099162])
def s9 := mk 7809 ([0,0,6640179,82228088,151437374,216134343,277947692,338354442,392091918,442099162])
def s10 := mk 11774 ([0,0,0,6651834,82239514,151448605,216144951,277956519,338362368,392095883,442099162])
def s11 := mk 14245 (List.replicate 4 0 ++ [6665731,82253216,151461684,216156249,277966916,338368804,392098354,442099162])
def s12 := mk 20332 (List.replicate 5 0 ++ [6685520,82272382,151479069,216172733,277979439,338377362,392104441,442099162])
def s13 := mk 32877 (List.replicate 6 0 ++ [6717231,82302312,151508098,216197801,278000542,338395994,392116986,442099162])
def s14 := mk 50489 (List.replicate 7 0 ++ [6764773,82348953,151550778,216236516,278036786,338426151,392134598,442099162])
def s15 := mk 57691 (List.replicate 8 0 ++ [6818616,82398835,151596695,216279962,278074145,338450965,392141800,442099162])
def s16 := mk 83963 (List.replicate 9 0 ++ [6894770,82471024,151666413,216343593,278125231,338484439,392168072,442099162])
def s17 := mk 105882 (List.replicate 10 0 ++ [6988878,82562661,151751963,216416598,278180624,338532630,392189991,442099162])
def s18 := mk 118326 (List.replicate 11 0 ++ [7092959,82660655,151837412,216484435,278241259,338566993,392202435,442099162])
def s19 := mk 162292 (List.replicate 12 0 ++ [7234919,82790070,151949215,216589036,278319588,338623403,392246401,442099162])
def s20 := mk 197743 (List.replicate 13 0 ++ [7399785,82937324,152089267,216702816,278411449,338702820,392281852,442099162])
def s21 := mk 261426 (List.replicate 14 0 ++ [7610722,83141059,152266730,216858360,278554549,338801954,392345535,442099162])
def s22 := mk 368872 (List.replicate 15 0 ++ [7921903,83425968,152529720,217108906,278761129,338973083,392452981,442099162])
def s23 := mk 433585 (List.replicate 16 0 ++ [8271525,83753671,152844979,217380199,278996971,339145242,392517694,442099162])
def s24 := mk 468962 (List.replicate 17 0 ++ [8634605,84104307,153151649,217651418,279204507,339245332,392553071,442099162])
def s25 := mk 546165 (List.replicate 18 0 ++ [9062444,84488180,153500071,217936157,279381800,339357912,392630274,442099162])
def s26 := mk 588159 (List.replicate 19 0 ++ [9488311,84878596,153826804,218155444,279536374,339477109,392672268,442099162])
def s27 := mk 679364 (List.replicate 20 0 ++ [9969932,85296534,154137296,218401223,279746776,339610308,392763473,442099162])
def s28 := mk 1083936 (List.replicate 21 0 ++ [10792442,86011598,154787647,219016197,280284547,340106085,393168045,442099162])
def s29 := mk 1227083 (List.replicate 22 0 ++ [11650653,86805096,155545768,219697115,280923471,340653804,393311192,442099162])
def s30 := mk 1467814 (List.replicate 23 0 ++ [12684882,87803948,156467417,220576770,281711921,341037682,393551923,442099162])
def s31 := mk 1555421 (List.replicate 24 0 ++ [13771341,88813204,157434679,221452827,282183406,341366020,393639530,442099162])
def s32 := mk 2053685 (List.replicate 25 0 ++ [15278861,90278730,158809000,222422576,283010008,341951891,394137794,442099162])
def s33 := mk 2166190 (List.replicate 26 0 ++ [16856892,91765556,159891254,223361683,283708384,342562660,394250299,442099162])
def s34 := mk 2531555 (List.replicate 27 0 ++ [18709083,93213175,161195726,224425424,284684518,343040530,394615664,442099162])
def s35 := mk 2941299 (List.replicate 28 0 ++ [20566446,94927391,162669211,225811302,285572132,343815639,395025408,442099162])
def s36 := mk 3240818 (List.replicate 29 0 ++ [22580181,96700395,164354608,226998435,286646760,344524902,395324927,442099162])
def s37 := mk 3732271 (List.replicate 30 0 ++ [24844638,98877245,166033194,228564516,287847476,345315874,395816380,442099162])
def s38 := mk 4277607 (List.replicate 31 0 ++ [27566824,101101167,168144611,230310568,289183784,346352663,396361716,442099162])
def s39 := mk 4472013 (List.replicate 32 0 ++ [29985152,103406990,170085069,231841282,290414979,347092405,396556122,442099162])
def s40 := mk 5545264 (List.replicate 33 0 ++ [33364226,106420699,172689034,234145728,292227972,348360062,397629373,442099162])
def s41 := mk 5781200 (List.replicate 34 0 ++ [36613871,109260600,175229416,236194657,293731565,349669249,397865309,442099162])
def s42 := mk 6275577 (List.replicate 35 0 ++ [39948149,112295359,177772722,238192627,295535129,350399562,398359686,442099162])
def s43 := mk 6534330 (List.replicate 36 0 ++ [43241661,115097418,180029445,240254944,296524195,351152692,398618439,442099162])
def s44 := mk 8258831 (List.replicate 37 0 ++ [47768221,119078642,183816263,242968511,299001826,353135946,400342940,442099162])
def s45 := mk 10304056 (List.replicate 38 0 ++ [53794670,124910685,188575055,247491367,303030305,356905672,402388165,442099162])
def s46 := mk 11063491 (List.replicate 39 0 ++ [60386148,130428912,193857346,252279281,307559466,359710332,403147600,442099162])
def s47 := mk 11458577 (List.replicate 40 0 ++ [66299461,136106289,199040346,257203528,310759212,360864853,403542686,442099162])
def s48 := mk 12280398 (List.replicate 41 0 ++ [72798659,142111110,204786414,261225095,312735554,362081760,404364507,442099162])
def s49 := mk 13595036 (List.replicate 41 0 ++ [5740034,80118118,149171816,210122619,264516075,315267099,364218219,405679145,442099162])
def s50 := mk 14055844 (List.replicate 42 0 ++ [13520301,87639632,154968829,213874407,267508428,317864366,365993665,406139953,442099162])
def s51 := mk 16538025 (List.replicate 43 0 ++ [23523996,95918826,161202798,219348941,272587876,322121993,368936654,408622134,442099162])
def s52 := mk 18176960 (List.replicate 44 0 ++ [33442125,103791730,168316267,226067324,278484438,326703917,373057770,410261069,442099162])
def s53 := mk 19934794 (List.replicate 45 0 ++ [43072863,112663033,176792484,233721720,284824196,332582867,376454539,412018903,442099162])
def s54 := mk 21817143 (List.replicate 46 0 ++ [53826515,123021599,186329229,241943827,292585495,337861985,380094722,413901252,442099162])
def s55 := mk 22473252 (List.replicate 47 0 ++ [64841190,133214453,195207445,250361235,298520722,342158277,382633180,414557361,442099162])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,77091373,144149998,205682182,258353791,304874343,346754064,385346618,416614690,442099162])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,89474835,156072652,215122655,266155329,310918047,350915419,388851864,418062607,442099162])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,102145024,166260660,223671728,272946568,315826937,355168200,391047316,418810142,442099162])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,116315544,178792245,234445479,281837970,324062230,361346164,395777363,422792654,442099162])
def s60 := mk 37011975 (List.replicate 51 0 ++ [67357782,135150559,195869426,249640311,296376693,336543624,372379641,406063305,429096084,442099162])
def s61 := mk 38978966 (List.replicate 51 0 ++ [16679820,88159788,154194731,213031249,266146025,310825078,349544092,384632574,414333726,431063075,442099162])
def s62 := mk 39991354 (List.replicate 52 0 ++ [38494214,108216348,172368942,230549351,281606798,324837934,362809413,393915383,417313105,432075463,442099162])
def s63 := mk 42075163 (List.replicate 53 0 ++ [60634583,128474368,191970853,248093933,297703463,340187064,374176031,398978571,420409302,434159272,442099162])
def s64 := mk 50015053 (List.replicate 53 0 ++ [15241115,88832493,156016169,217455325,272130488,320992483,359493572,387179109,410014658,430433001,442099162,0])
def s65 := mk 53741324 (List.replicate 54 0 ++ [47165296,120100565,185226912,245218151,299145779,344025262,376222921,401941467,423764628,442099162,0,0])
def s66 := mk 60409697 (List.replicate 54 0 ++ [4072506,85101741,155979681,219658111,278901815,328846931,367422984,397653652,422359810,442099162,0,0,0])
def s67 := mk 61814515 (List.replicate 55 0 ++ [43413769,122385675,191815698,254746593,310007785,353649471,390258533,419476813,442099162] ++ List.replicate 4 0)
def s68 := mk 64697512 (List.replicate 55 0 ++ [373941,83580700,161104689,229787177,288735560,337693322,379368017,414964691,442099162] ++ List.replicate 5 0)
def s69 := mk 69209634 (List.replicate 56 0 ++ [45052994,126811836,203588290,268288266,320933219,367923990,408586297,442099162] ++ List.replicate 6 0)
def s70 := mk 75588028 (List.replicate 56 0 ++ [4045468,94662524,175673831,248467773,306864319,357542281,403520664,442099162] ++ List.replicate 7 0)
def s71 := mk 80653661 (List.replicate 57 0 ++ [58720631,148590152,225618947,292109459,348539014,398204588,442099162] ++ List.replicate 8 0)
def s72 := mk 85969737 (List.replicate 57 0 ++ [16266765,117964335,203851344,274576709,339100230,394517397,442099162] ++ List.replicate 9 0)
def s73 := mk 89656928 (List.replicate 58 0 ++ [79197660,176912718,256496297,325254671,388765804,442099162] ++ List.replicate 10 0)
def s74 := mk 95408521 (List.replicate 58 0 ++ [43712964,143897636,235309264,312925852,380671838,442099162] ++ List.replicate 11 0)
def s75 := mk 103502487 (List.replicate 58 0 ++ [3435663,116506906,210388148,299832785,376436985,442099162] ++ List.replicate 12 0)
def s76 := mk 107737340 (List.replicate 59 0 ++ [80464458,187232271,279146522,367578771,442099162] ++ List.replicate 12 0)
def s77 := mk 116595554 (List.replicate 59 0 ++ [50592824,160048037,264848859,355750722,442099162] ++ List.replicate 12 0)
def s78 := mk 128423603 (List.replicate 59 0 ++ [24260661,142004452,249492674,353281108,442099162] ++ List.replicate 12 0)
def s79 := mk 130893217 (List.replicate 60 0 ++ [118141903,233918703,340394537,442099162] ++ List.replicate 12 0)
def s80 := mk 143779788 (List.replicate 60 0 ++ [101448066,222942725,337707137,442099162] ++ List.replicate 12 0)
def s81 := mk 146467188 (List.replicate 60 0 ++ [78569574,208936288,329418559,442099162] ++ List.replicate 12 0)
def s82 := mk 154755766 (List.replicate 60 0 ++ [51584070,194346374,323700700,442099162] ++ List.replicate 12 0)
def s83 := mk 160473625 (List.replicate 60 0 ++ [23869464,173078729,314828645,442099162] ++ List.replicate 12 0)
def s84 := mk 169345680 (List.replicate 60 0 ++ [1739860,154236178,302433055,442099162] ++ List.replicate 12 0)
def s85 := mk 181741270 (List.replicate 61 0 ++ [144502164,295986094,442099162] ++ List.replicate 12 0)
def s86 := mk 188188231 (List.replicate 61 0 ++ [134512012,292699041,442099162] ++ List.replicate 12 0)
def s87 := mk 191475284 (List.replicate 61 0 ++ [106640744,285995942,442099162] ++ List.replicate 12 0)
def s88 := mk 198178383 (List.replicate 61 0 ++ [70447733,264827773,442099162] ++ List.replicate 12 0)
def s89 := mk 219346552 (List.replicate 61 0 ++ [47627416,249802931,442099162] ++ List.replicate 12 0)
def s90 := mk 234371394 (List.replicate 61 0 ++ [23659235,242007456,442099162] ++ List.replicate 12 0)
def s91 := mk 242166869 (List.replicate 62 0 ++ [225834750,442099162] ++ List.replicate 12 0)
def s92 := mk 258339575 (List.replicate 62 0 ++ [217451183,442099162] ++ List.replicate 12 0)
def s93 := mk 266723142 (List.replicate 62 0 ++ [204495306,442099162] ++ List.replicate 12 0)
def s94 := mk 279679019 (List.replicate 62 0 ++ [177173423,442099162] ++ List.replicate 12 0)
def s95 := mk 307000902 (List.replicate 62 0 ++ [172432184,442099162] ++ List.replicate 12 0)
def s96 := mk 311742141 (List.replicate 62 0 ++ [127248626,442099162] ++ List.replicate 12 0)
def s97 := mk 356925699 (List.replicate 62 0 ++ [111149218,442099162] ++ List.replicate 12 0)
def s98 := mk 373025107 (List.replicate 62 0 ++ [83114150,442099162] ++ List.replicate 12 0)
def s99 := mk 401060175 (List.replicate 62 0 ++ [65552046,442099162] ++ List.replicate 12 0)
def s100 := mk 418622279 (List.replicate 62 0 ++ [47419387,442099162] ++ List.replicate 12 0)
def s101 := mk 436754938 (List.replicate 62 0 ++ [41246268,442099162] ++ List.replicate 12 0)
def s102 := mk 442928057 (List.replicate 62 0 ++ [22333829,442099162] ++ List.replicate 12 0)
def s103 := mk 461840496 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s104 := mk 494699149 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s105 := mk 515237580 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s106 := mk 536408990 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s107 := mk 543609010 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s108 := mk 565644440 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s109 := mk 588343089 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s110 := mk 603850478 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s111 := mk 611718133 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s112 := mk 660550758 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s113 := mk 703429984 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s114 := mk 712250315 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s115 := mk 730139562 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s116 := mk 757602647 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s117 := mk 785833279 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s118 := mk 795416501 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s119 := mk 854769496 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s120 := mk 875272801 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s121 := mk 906716613 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s122 := mk 949950439 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s123 := mk 1006145595 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s124 := mk 1052867449 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s125 := mk 1113536148 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s126 := mk 1163928766 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s127 := mk 1202831123 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s128 := mk 1242700611 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s129 := mk 1269825410 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s130 := mk 1325404700 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s131 := mk 1368271485 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def s132 := mk 1397421386 (List.replicate 63 0 ++ [442099162] ++ List.replicate 12 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(442099162,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 75 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 75 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 75 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 75 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 75 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 75 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 75 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 75 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 75 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 75 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 75 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 75 base 73 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 75 base 76 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 75 base 76 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 75 base 76 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 75 base 76 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 75 base 76 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 75 base 76 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 75 base 76 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 75 base 76 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 75 base 76 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 75 base 76 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 75 base 76 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 75 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 75 base 76 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 75 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 75 base 76 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 75 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 75 base 76 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 75 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 75 base 76 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 75 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 75 base 76 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 75 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 75 base 76 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 75 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 75 base 76 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 75 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 75 base 76 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 75 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 75 base 73 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 75 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 75 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 75 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 75 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 75 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 75 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 75 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 75 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 75 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 75 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 75 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 75 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 75 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 75 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 75 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 75 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 75 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 75 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 75 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 75 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 75 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 75 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 75 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(442099162,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(442099162,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(442099162,0)] steps=true := both1.2
end Pure63

namespace Pure63
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 442099162 (answerWord steps 63 442099162)=n} := ⟨253352107,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count79 : PrimeFourthCover.missed 79=693809638 := by
  have result := bounded_count (r:=79) (b:=947161745) (k:=63) (h:=0) (K:=75) base (by decide) steps
    442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail63
  rw [show 947161745-base 63=442099162 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count224 : PrimeFourthCover.missed 224=693809640 := by
  have result := bounded_count (r:=224) (b:=947161745) (k:=63) (h:=2) (K:=75) base (by decide) steps
    442099162 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail63
  rw [show 947161745-base 63=442099162 by decide +kernel,population.property] at result
  exact result
end Pure63

namespace Pure64
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([427999723,481741037])
def s2 := mk 61 ([367590087,427999774,481741037])
def s3 := mk 119 ([305775691,367590196,427999832,481741037])
def s4 := mk 348 ([241078527,305776029,367590483,428000061,481741037])
def s5 := mk 543 ([171869436,241079060,305776511,367590907,428000256,481741037])
def s6 := mk 1166 ([96282574,171870592,241080165,305777558,367591725,428000879,481741037])
def s7 := mk 2947 ([15631860,96285511,171873478,241082993,305780157,367594129,428002660,481741037])
def s8 := mk 3848 ([0,15635698,96289298,171877207,241086493,305783462,367596811,428003561,481741037])
def s9 := mk 7809 ([0,0,15643446,96296988,171884668,241093759,305790105,367601673,428007522,481741037])
def s10 := mk 11774 ([0,0,0,15655101,96308414,171895899,241104367,305798932,367609599,428011487,481741037])
def s11 := mk 14245 (List.replicate 4 0 ++ [15668998,96322116,171908978,241115665,305809329,367616035,428013958,481741037])
def s12 := mk 20332 (List.replicate 5 0 ++ [15688787,96341282,171926363,241132149,305821852,367624593,428020045,481741037])
def s13 := mk 32877 (List.replicate 6 0 ++ [15720498,96371212,171955392,241157217,305842955,367643225,428032590,481741037])
def s14 := mk 50489 (List.replicate 7 0 ++ [15768040,96417853,171998072,241195932,305879199,367673382,428050202,481741037])
def s15 := mk 57691 (List.replicate 8 0 ++ [15821883,96467735,172043989,241239378,305916558,367698196,428057404,481741037])
def s16 := mk 83963 (List.replicate 9 0 ++ [15898037,96539924,172113707,241303009,305967644,367731670,428083676,481741037])
def s17 := mk 105882 (List.replicate 10 0 ++ [15992145,96631561,172199257,241376014,306023037,367779861,428105595,481741037])
def s18 := mk 118326 (List.replicate 11 0 ++ [16096226,96729555,172284706,241443851,306083672,367814224,428118039,481741037])
def s19 := mk 162292 (List.replicate 12 0 ++ [16238186,96858970,172396509,241548452,306162001,367870634,428162005,481741037])
def s20 := mk 197743 (List.replicate 13 0 ++ [16403052,97006224,172536561,241662232,306253862,367950051,428197456,481741037])
def s21 := mk 261426 (List.replicate 14 0 ++ [16613989,97209959,172714024,241817776,306396962,368049185,428261139,481741037])
def s22 := mk 368872 (List.replicate 15 0 ++ [16925170,97494868,172977014,242068322,306603542,368220314,428368585,481741037])
def s23 := mk 433585 (List.replicate 16 0 ++ [17274792,97822571,173292273,242339615,306839384,368392473,428433298,481741037])
def s24 := mk 468962 (List.replicate 17 0 ++ [17637872,98173207,173598943,242610834,307046920,368492563,428468675,481741037])
def s25 := mk 546165 (List.replicate 18 0 ++ [18065711,98557080,173947365,242895573,307224213,368605143,428545878,481741037])
def s26 := mk 588159 (List.replicate 19 0 ++ [18491578,98947496,174274098,243114860,307378787,368724340,428587872,481741037])
def s27 := mk 679364 (List.replicate 20 0 ++ [18973199,99365434,174584590,243360639,307589189,368857539,428679077,481741037])
def s28 := mk 1083936 (List.replicate 21 0 ++ [19795709,100080498,175234941,243975613,308126960,369353316,429083649,481741037])
def s29 := mk 1227083 (List.replicate 22 0 ++ [20653920,100873996,175993062,244656531,308765884,369901035,429226796,481741037])
def s30 := mk 1467814 (List.replicate 23 0 ++ [21688149,101872848,176914711,245536186,309554334,370284913,429467527,481741037])
def s31 := mk 1555421 (List.replicate 24 0 ++ [22774608,102882104,177881973,246412243,310025819,370613251,429555134,481741037])
def s32 := mk 2053685 (List.replicate 25 0 ++ [24282128,104347630,179256294,247381992,310852421,371199122,430053398,481741037])
def s33 := mk 2166190 (List.replicate 26 0 ++ [25860159,105834456,180338548,248321099,311550797,371809891,430165903,481741037])
def s34 := mk 2531555 (List.replicate 27 0 ++ [27712350,107282075,181643020,249384840,312526931,372287761,430531268,481741037])
def s35 := mk 2941299 (List.replicate 28 0 ++ [29569713,108996291,183116505,250770718,313414545,373062870,430941012,481741037])
def s36 := mk 3240818 (List.replicate 29 0 ++ [31583448,110769295,184801902,251957851,314489173,373772133,431240531,481741037])
def s37 := mk 3732271 (List.replicate 30 0 ++ [33847905,112946145,186480488,253523932,315689889,374563105,431731984,481741037])
def s38 := mk 4277607 (List.replicate 31 0 ++ [36570091,115170067,188591905,255269984,317026197,375599894,432277320,481741037])
def s39 := mk 4472013 (List.replicate 32 0 ++ [38988419,117475890,190532363,256800698,318257392,376339636,432471726,481741037])
def s40 := mk 5545264 (List.replicate 33 0 ++ [42367493,120489599,193136328,259105144,320070385,377607293,433544977,481741037])
def s41 := mk 5781200 (List.replicate 34 0 ++ [45617138,123329500,195676710,261154073,321573978,378916480,433780913,481741037])
def s42 := mk 6275577 (List.replicate 35 0 ++ [48951416,126364259,198220016,263152043,323377542,379646793,434275290,481741037])
def s43 := mk 6534330 (List.replicate 36 0 ++ [52244928,129166318,200476739,265214360,324366608,380399923,434534043,481741037])
def s44 := mk 8258831 (List.replicate 37 0 ++ [56771488,133147542,204263557,267927927,326844239,382383177,436258544,481741037])
def s45 := mk 10304056 (List.replicate 38 0 ++ [62797937,138979585,209022349,272450783,330872718,386152903,438303769,481741037])
def s46 := mk 11063491 (List.replicate 39 0 ++ [69389415,144497812,214304640,277238697,335401879,388957563,439063204,481741037])
def s47 := mk 11458577 (List.replicate 40 0 ++ [75302728,150175189,219487640,282162944,338601625,390112084,439458290,481741037])
def s48 := mk 12280398 (List.replicate 40 0 ++ [1613389,81801926,156180010,225233708,286184511,340577967,391328991,440280111,481741037])
def s49 := mk 13595036 (List.replicate 41 0 ++ [9427225,89121385,163240716,230569913,289475491,343109512,393465450,441594749,481741037])
def s50 := mk 14055844 (List.replicate 42 0 ++ [17207492,96642899,169037729,234321701,292467844,345706779,395240896,442055557,481741037])
def s51 := mk 16538025 (List.replicate 43 0 ++ [27211187,104922093,175271698,239796235,297547292,349964406,398183885,444537738,481741037])
def s52 := mk 18176960 (List.replicate 44 0 ++ [37129316,112794997,182385167,246514618,303443854,354546330,402305001,446176673,481741037])
def s53 := mk 19934794 (List.replicate 45 0 ++ [46760054,121666300,190861384,254169014,309783612,360425280,405701770,447934507,481741037])
def s54 := mk 21817143 (List.replicate 46 0 ++ [57513706,132024866,200398129,262391121,317544911,365704398,409341953,449816856,481741037])
def s55 := mk 22473252 (List.replicate 47 0 ++ [68528381,142217720,209276345,270808529,323480138,370000690,411880411,450472965,481741037])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,80778564,153153265,219751082,278801085,329833759,374596477,414593849,452530294,481741037])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,93162026,165075919,229191555,286602623,335877463,378757832,418099095,453978211,481741037])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,105832215,175263927,237740628,293393862,340786353,383010613,420294547,454725746,481741037])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,120002735,187795512,248514379,302285264,349021646,389188577,425024594,458708258,481741037])
def s60 := mk 37011975 (List.replicate 51 0 ++ [67357782,138837750,204872693,263709211,316823987,361503040,400222054,435310536,465011688,481741037])
def s61 := mk 38978966 (List.replicate 51 0 ++ [10928227,88159788,157881922,222034516,280214925,331272372,374503508,412474987,443580957,466978679,481741037])
def s62 := mk 39991354 (List.replicate 52 0 ++ [32742621,108216348,176056133,239552618,295675698,345285228,387768829,421757796,446560336,467991067,481741037])
def s63 := mk 42075163 (List.replicate 53 0 ++ [54882990,128474368,195658044,257097200,311772363,360634358,399135447,426820984,449656533,470074876,481741037])
def s64 := mk 50015053 (List.replicate 53 0 ++ [1395556,83080900,156016169,221142516,281133755,335061383,379940866,412138525,437857071,459680232,478014766,481741037])
def s65 := mk 53741324 (List.replicate 54 0 ++ [33319737,114348972,185226912,248905342,308149046,358094162,396670215,426900883,451607041,471346393,481741037,0])
def s66 := mk 60409697 (List.replicate 55 0 ++ [71256182,150228088,219658111,282589006,337850198,381491884,418100946,447319226,469941575,481741037,0,0])
def s67 := mk 61814515 (List.replicate 55 0 ++ [25333357,108540116,186064105,254746593,313694976,362652738,404327433,439924107,467058578,481741037,0,0,0])
def s68 := mk 64697512 (List.replicate 56 0 ++ [65500288,147259130,224035584,288735560,341380513,388371284,429033591,462546456,481741037] ++ List.replicate 4 0)
def s69 := mk 69209634 (List.replicate 56 0 ++ [18114368,108731424,189742731,262536673,320933219,371611181,417589564,456168062,481741037] ++ List.replicate 5 0)
def s70 := mk 75588028 (List.replicate 57 0 ++ [67723898,157593419,234622214,301112726,357542281,407207855,451102429,481741037] ++ List.replicate 6 0)
def s71 := mk 80653661 (List.replicate 57 0 ++ [19953956,121651526,207538535,278263900,342787421,398204588,445786353,481741037] ++ List.replicate 7 0)
def s72 := mk 85969737 (List.replicate 58 0 ++ [79197660,176912718,256496297,325254671,388765804,442099162,481741037] ++ List.replicate 8 0)
def s73 := mk 89656928 (List.replicate 58 0 ++ [37961371,138146043,229557671,307174259,374920245,436347569,481741037] ++ List.replicate 9 0)
def s74 := mk 95408521 (List.replicate 59 0 ++ [102661347,196542589,285987226,362591426,428253603,481741037] ++ List.replicate 10 0)
def s75 := mk 103502487 (List.replicate 59 0 ++ [62384046,169151859,261066110,349498359,424018750,481741037] ++ List.replicate 11 0)
def s76 := mk 107737340 (List.replicate 59 0 ++ [23654198,133109411,237910233,328812096,415160536,481741037] ++ List.replicate 11 0)
def s77 := mk 116595554 (List.replicate 60 0 ++ [103237777,210725999,314514433,403332487,481741037] ++ List.replicate 11 0)
def s78 := mk 128423603 (List.replicate 60 0 ++ [76905614,192682414,299158248,400862873,481741037] ++ List.replicate 11 0)
def s79 := mk 130893217 (List.replicate 60 0 ++ [47325206,168819865,283584277,387976302,481741037] ++ List.replicate 11 0)
def s80 := mk 143779788 (List.replicate 60 0 ++ [21759314,152126028,272608299,385288902,481741037] ++ List.replicate 11 0)
def s81 := mk 146467188 (List.replicate 61 0 ++ [129247536,258601862,377000324,481741037] ++ List.replicate 11 0)
def s82 := mk 154755766 (List.replicate 61 0 ++ [102262032,244011948,371282465,481741037] ++ List.replicate 11 0)
def s83 := mk 160473625 (List.replicate 61 0 ++ [74547426,222744303,362410410,481741037] ++ List.replicate 11 0)
def s84 := mk 169345680 (List.replicate 61 0 ++ [52417822,203901752,350014820,481741037] ++ List.replicate 11 0)
def s85 := mk 181741270 (List.replicate 61 0 ++ [35980709,194167738,343567859,481741037] ++ List.replicate 11 0)
def s86 := mk 188188231 (List.replicate 61 0 ++ [4822388,184177586,340280806,481741037] ++ List.replicate 11 0)
def s87 := mk 191475284 (List.replicate 62 0 ++ [156306318,333577707,481741037] ++ List.replicate 11 0)
def s88 := mk 198178383 (List.replicate 62 0 ++ [120113307,312409538,481741037] ++ List.replicate 11 0)
def s89 := mk 219346552 (List.replicate 62 0 ++ [97292990,297384696,481741037] ++ List.replicate 11 0)
def s90 := mk 234371394 (List.replicate 62 0 ++ [73324809,289589221,481741037] ++ List.replicate 11 0)
def s91 := mk 242166869 (List.replicate 62 0 ++ [48768536,273416515,481741037] ++ List.replicate 11 0)
def s92 := mk 258339575 (List.replicate 62 0 ++ [27429092,265032948,481741037] ++ List.replicate 11 0)
def s93 := mk 266723142 (List.replicate 63 0 ++ [252077071,481741037] ++ List.replicate 11 0)
def s94 := mk 279679019 (List.replicate 63 0 ++ [224755188,481741037] ++ List.replicate 11 0)
def s95 := mk 307000902 (List.replicate 63 0 ++ [220013949,481741037] ++ List.replicate 11 0)
def s96 := mk 311742141 (List.replicate 63 0 ++ [174830391,481741037] ++ List.replicate 11 0)
def s97 := mk 356925699 (List.replicate 63 0 ++ [158730983,481741037] ++ List.replicate 11 0)
def s98 := mk 373025107 (List.replicate 63 0 ++ [130695915,481741037] ++ List.replicate 11 0)
def s99 := mk 401060175 (List.replicate 63 0 ++ [113133811,481741037] ++ List.replicate 11 0)
def s100 := mk 418622279 (List.replicate 63 0 ++ [95001152,481741037] ++ List.replicate 11 0)
def s101 := mk 436754938 (List.replicate 63 0 ++ [88828033,481741037] ++ List.replicate 11 0)
def s102 := mk 442928057 (List.replicate 63 0 ++ [69915594,481741037] ++ List.replicate 11 0)
def s103 := mk 461840496 (List.replicate 63 0 ++ [37056941,481741037] ++ List.replicate 11 0)
def s104 := mk 494699149 (List.replicate 63 0 ++ [16518510,481741037] ++ List.replicate 11 0)
def s105 := mk 515237580 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s106 := mk 536408990 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s107 := mk 543609010 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s108 := mk 565644440 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s109 := mk 588343089 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s110 := mk 603850478 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s111 := mk 611718133 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s112 := mk 660550758 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s113 := mk 703429984 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s114 := mk 712250315 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s115 := mk 730139562 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s116 := mk 757602647 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s117 := mk 785833279 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s118 := mk 795416501 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s119 := mk 854769496 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s120 := mk 875272801 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s121 := mk 906716613 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s122 := mk 949950439 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s123 := mk 1006145595 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s124 := mk 1052867449 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s125 := mk 1113536148 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s126 := mk 1163928766 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s127 := mk 1202831123 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s128 := mk 1242700611 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s129 := mk 1269825410 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s130 := mk 1325404700 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s131 := mk 1368271485 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s132 := mk 1397421386 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(481741037,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 75 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 75 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 75 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 75 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 75 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 75 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 75 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 75 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 75 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 75 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 75 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 75 base 73 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 75 base 76 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 75 base 76 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 75 base 76 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 75 base 76 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 75 base 76 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 75 base 76 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 75 base 76 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 75 base 76 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 75 base 76 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 75 base 76 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 75 base 76 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 75 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 75 base 76 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 75 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 75 base 76 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 75 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 75 base 76 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 75 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 75 base 76 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 75 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 75 base 76 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 75 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 75 base 76 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 75 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 75 base 76 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 75 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 75 base 76 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 75 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 75 base 73 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 75 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 75 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 75 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 75 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 75 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 75 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 75 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 75 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 75 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 75 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 75 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 75 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 75 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 75 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 75 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 75 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 75 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 75 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 75 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 75 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 75 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 75 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 75 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(481741037,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(481741037,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(481741037,0)] steps=true := both1.2
end Pure64

namespace Pure64
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 481741037 (answerWord steps 64 481741037)=n} := ⟨281710877,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count80 : PrimeFourthCover.missed 80=755107796 := by
  have result := bounded_count (r:=80) (b:=1036818673) (k:=64) (h:=0) (K:=75) base (by decide) steps
    481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail64
  rw [show 1036818673-base 64=481741037 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count225 : PrimeFourthCover.missed 225=755107798 := by
  have result := bounded_count (r:=225) (b:=1036818673) (k:=64) (h:=2) (K:=75) base (by decide) steps
    481741037 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail64
  rw [show 1036818673-base 64=481741037 by decide +kernel,population.property] at result
  exact result
end Pure64

open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem grouped (f : ℕ → ℕ)
    (n79 : f 79=693809638)
    (n224 : f 224=693809640)
    (n80 : f 80=755107796)
    (n225 : f 225=755107798)
    : (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n79,n224,n80,n225]
open scoped Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872
  exact grouped f
    ((eq 79).trans Pure63.count79) ((eq 224).trans Pure63.count224)
    ((eq 80).trans Pure64.count80) ((eq 225).trans Pure64.count225)
