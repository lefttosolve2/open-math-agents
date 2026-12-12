import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R2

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

namespace R145
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([231592048,119121636])
def s2 : Shape := mk 61 ([231592048,105526661,119121636])
def s3 : Shape := mk 119 ([231592048,91470936,105526719,119121636])
def s4 : Shape := mk 348 ([231592048,74933259,91471223,105526948,119121636])
def s5 : Shape := mk 543 ([231592048,56756842,74933741,91471647,105527143,119121636])
def s6 : Shape := mk 1166 ([231592048,36823214,56757947,74934788,91472465,105527766,119121636])
def s7 : Shape := mk 2947 ([231592048,15009018,36826100,56760775,74937387,91474869,105529547,119121636])
def s8 : Shape := mk 3848 ([231592048,0,15012805,36829829,56764275,74940692,91477551,105530448,119121636])
def s9 : Shape := mk 7809 ([231592048,0,0,15020495,36837290,56771541,74947335,91482413,105534409,119121636])
def s10 : Shape := mk 11774 ([231592048,0,0,0,15031921,36848521,56782149,74956162,91490339,105538374,119121636])
def s11 : Shape := mk 14245 ([231592048] ++ List.replicate 4 0 ++ [15045623,36861600,56793447,74966559,91496775,105540845,119121636])
def s12 : Shape := mk 20332 ([231592048] ++ List.replicate 5 0 ++ [15064789,36878985,56809931,74979082,91505333,105546932,119121636])
def s13 : Shape := mk 32877 ([231592048] ++ List.replicate 6 0 ++ [15094719,36908014,56834999,75000185,91523965,105559477,119121636])
def s14 : Shape := mk 50489 ([231592048] ++ List.replicate 7 0 ++ [15141360,36950694,56873714,75036429,91554122,105577089,119121636])
def s15 : Shape := mk 57691 ([231592048] ++ List.replicate 8 0 ++ [15191242,36996611,56917160,75073788,91578936,105584291,119121636])
def s16 : Shape := mk 83963 ([231592048] ++ List.replicate 9 0 ++ [15263431,37066329,56980791,75124874,91612410,105610563,119121636])
def s17 : Shape := mk 105882 ([231592048] ++ List.replicate 10 0 ++ [15355068,37151879,57053796,75180267,91660601,105632482,119121636])
def s18 : Shape := mk 118326 ([231592048] ++ List.replicate 11 0 ++ [15453062,37237328,57121633,75240902,91694964,105644926,119121636])
def s19 : Shape := mk 162292 ([231592048] ++ List.replicate 12 0 ++ [15582477,37349131,57226234,75319231,91751374,105688892,119121636])
def s20 : Shape := mk 197743 ([231592048] ++ List.replicate 13 0 ++ [15729731,37489183,57340014,75411092,91830791,105724343,119121636])
def s21 : Shape := mk 261426 ([231592048] ++ List.replicate 14 0 ++ [15933466,37666646,57495558,75554192,91929925,105788026,119121636])
def s22 : Shape := mk 368872 ([231592048] ++ List.replicate 15 0 ++ [16218375,37929636,57746104,75760772,92101054,105895472,119121636])
def s23 : Shape := mk 433585 ([231592048] ++ List.replicate 16 0 ++ [16546078,38244895,58017397,75996614,92273213,105960185,119121636])
def s24 : Shape := mk 468962 ([231592048] ++ List.replicate 17 0 ++ [16896714,38551565,58288616,76204150,92373303,105995562,119121636])
def s25 : Shape := mk 546165 ([231592048] ++ List.replicate 18 0 ++ [17280587,38899987,58573355,76381443,92485883,106072765,119121636])
def s26 : Shape := mk 588159 ([231592048] ++ List.replicate 19 0 ++ [17671003,39226720,58792642,76536017,92605080,106114759,119121636])
def s27 : Shape := mk 679364 ([231592048] ++ List.replicate 20 0 ++ [18088941,39537212,59038421,76746419,92738279,106205964,119121636])
def s28 : Shape := mk 1083936 ([231592048] ++ List.replicate 21 0 ++ [18804005,40187563,59653395,77284190,93234056,106610536,119121636])
def s29 : Shape := mk 1227083 ([231592048] ++ List.replicate 22 0 ++ [19597503,40945684,60334313,77923114,93781775,106753683,119121636])
def s30 : Shape := mk 1467814 ([231592048] ++ List.replicate 23 0 ++ [20596355,41867333,61213968,78711564,94165653,106994414,119121636])
def s31 : Shape := mk 1555421 ([231592048] ++ List.replicate 24 0 ++ [21605611,42834595,62090025,79183049,94493991,107082021,119121636])
def s32 : Shape := mk 2053685 ([231592048] ++ List.replicate 24 0 ++ [1186044,23071137,44208916,63059774,80009651,95079862,107580285,119121636])
def s33 : Shape := mk 2166190 ([231592048] ++ List.replicate 25 0 ++ [2764075,24557963,45291170,63998881,80708027,95690631,107692790,119121636])
def s34 : Shape := mk 2531555 ([231592048] ++ List.replicate 26 0 ++ [4616266,26005582,46595642,65062622,81684161,96168501,108058155,119121636])
def s35 : Shape := mk 2941299 ([231592048] ++ List.replicate 27 0 ++ [6473629,27719798,48069127,66448500,82571775,96943610,108467899,119121636])
def s36 : Shape := mk 3240818 ([231592048] ++ List.replicate 28 0 ++ [8487364,29492802,49754524,67635633,83646403,97652873,108767418,119121636])
def s37 : Shape := mk 3732271 ([231592048] ++ List.replicate 29 0 ++ [10751821,31669652,51433110,69201714,84847119,98443845,109258871,119121636])
def s38 : Shape := mk 4277607 ([231592048] ++ List.replicate 30 0 ++ [13474007,33893574,53544527,70947766,86183427,99480634,109804207,119121636])
def s39 : Shape := mk 4472013 ([231592048] ++ List.replicate 31 0 ++ [15892335,36199397,55484985,72478480,87414622,100220376,109998613,119121636])
def s40 : Shape := mk 5545264 ([231592048] ++ List.replicate 32 0 ++ [19271409,39213106,58088950,74782926,89227615,101488033,111071864,119121636])
def s41 : Shape := mk 5781200 ([231592048] ++ List.replicate 32 0 ++ [522028,22521054,42053007,60629332,76831855,90731208,102797220,111307800,119121636])
def s42 : Shape := mk 6275577 ([231592048] ++ List.replicate 33 0 ++ [4266050,25855332,45087766,63172638,78829825,92534772,103527533,111802177,119121636])
def s43 : Shape := mk 6534330 ([231592048] ++ List.replicate 34 0 ++ [7859081,29148844,47889825,65429361,80892142,93523838,104280663,112060930,119121636])
def s44 : Shape := mk 8258831 ([231592048] ++ List.replicate 35 0 ++ [12877094,33675404,51871049,69216179,83605709,96001469,106263917,113785431,119121636])
def s45 : Shape := mk 10304056 ([231592048] ++ List.replicate 36 0 ++ [19448879,39701853,57703092,73974971,88128565,100029948,110033643,115830656,119121636])
def s46 : Shape := mk 11063491 ([231592048] ++ List.replicate 36 0 ++ [4533872,26234763,46293331,63221319,79257262,92916479,104559109,112838303,116590091,119121636])
def s47 : Shape := mk 11458577 ([231592048] ++ List.replicate 37 0 ++ [11714842,33221327,52206644,68898696,84440262,97840726,107758855,113992824,116985177,119121636])
def s48 : Shape := mk 12280398 ([231592048] ++ List.replicate 38 0 ++ [19523227,39956461,58705842,74903517,90186330,101862293,109735197,115209731,117806998,119121636])
def s49 : Shape := mk 13595036 ([231592048] ++ List.replicate 38 0 ++ [6392230,27572999,47770297,66025301,81964223,95522535,105153273,112266742,117346190,119121636,0])
def s50 : Shape := mk 14055844 ([231592048] ++ List.replicate 39 0 ++ [14902810,35847643,55550564,73546815,87761236,99274323,108145626,114864009,119121636,0,0])
def s51 : Shape := mk 16538025 ([231592048] ++ List.replicate 39 0 ++ [732290,25659635,46110091,65554259,81826009,93995205,104748857,113225074,119121636,0,0,0])
def s52 : Shape := mk 18176960 ([231592048] ++ List.replicate 40 0 ++ [13128050,37561018,57752721,75472388,89698913,101108674,111467240,119121636] ++ List.replicate 4 0)
def s53 : Shape := mk 19934794 ([231592048] ++ List.replicate 41 0 ++ [26787267,50961482,69428684,85103126,98570216,109584891,119121636] ++ List.replicate 5 0)
def s54 : Shape := mk 21817143 ([231592048] ++ List.replicate 41 0 ++ [11592435,42070080,64519794,80941771,95856778,108928782,119121636] ++ List.replicate 6 0)
def s55 : Shape := mk 22473252 ([231592048] ++ List.replicate 42 0 ++ [27531357,56284501,76688990,92351532,106871453,119121636] ++ List.replicate 7 0)
def s56 : Shape := mk 24530581 ([231592048] ++ List.replicate 42 0 ++ [13082972,43803107,70511026,90156080,105423536,119121636] ++ List.replicate 8 0)
def s57 : Shape := mk 25978498 ([231592048] ++ List.replicate 43 0 ++ [30802639,59477549,85426033,104676001,119121636] ++ List.replicate 9 0)
def s58 : Shape := mk 26726033 ([231592048] ++ List.replicate 43 0 ++ [17537318,47224616,75140091,100693489,119121636] ++ List.replicate 10 0)
def s59 : Shape := mk 30708545 ([231592048] ++ List.replicate 43 0 ++ [6170700,37941807,66869670,94390059,119121636] ++ List.replicate 11 0)
def s60 : Shape := mk 37011975 ([231592048] ++ List.replicate 44 0 ++ [32878619,63890291,92423068,119121636] ++ List.replicate 12 0)
def s61 : Shape := mk 38978966 ([231592048] ++ List.replicate 44 0 ++ [21842532,60794094,91410680,119121636] ++ List.replicate 13 0)
def s62 : Shape := mk 39991354 ([231592048] ++ List.replicate 44 0 ++ [8092562,50770395,89326871,119121636] ++ List.replicate 14 0)
def s63 : Shape := mk 42075163 ([231592048] ++ List.replicate 45 0 ++ [39104234,81386981,119121636] ++ List.replicate 15 0)
def s64 : Shape := mk 50015053 ([231592048] ++ List.replicate 45 0 ++ [28709590,77660710,119121636] ++ List.replicate 16 0)
def s65 : Shape := mk 53741324 ([231592048] ++ List.replicate 45 0 ++ [20636399,70992337,119121636] ++ List.replicate 16 0)
def s66 : Shape := mk 60409697 ([231592048] ++ List.replicate 45 0 ++ [16348584,69587519,119121636] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([231592048] ++ List.replicate 45 0 ++ [8953465,66704522,119121636] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([231592048] ++ List.replicate 46 0 ++ [62192400,119121636] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([231592048] ++ List.replicate 46 0 ++ [55814006,119121636] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([231592048] ++ List.replicate 46 0 ++ [50748373,119121636] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([231592048] ++ List.replicate 46 0 ++ [45432297,119121636] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([231592048] ++ List.replicate 46 0 ++ [41745106,119121636] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([231592048] ++ List.replicate 46 0 ++ [35993513,119121636] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([231592048] ++ List.replicate 46 0 ++ [27899547,119121636] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([231592048] ++ List.replicate 46 0 ++ [23664694,119121636] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([231592048] ++ List.replicate 46 0 ++ [14806480,119121636] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([231592048] ++ List.replicate 46 0 ++ [2978431,119121636] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([231592048] ++ List.replicate 46 0 ++ [508817,119121636] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 64 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(231592048,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 64 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 64 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 64 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 64 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 64 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 64 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 64 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 64 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 64 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 64 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 64 base 65 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 64 base 65 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 64 base 65 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 64 base 65 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 64 base 65 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 64 base 65 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 64 base 65 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 64 base 65 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 64 base 65 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 64 base 65 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 64 base 65 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 64 base 65 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 64 base 65 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 64 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 64 base 65 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 64 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 64 base 65 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 64 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 64 base 65 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 64 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 64 base 65 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 64 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 64 base 65 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 64 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 64 base 65 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 64 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 64 base 65 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 64 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 64 base 65 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 64 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 64 base 65 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 64 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 64 base 65 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 64 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 64 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 64 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 64 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 64 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 64 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 64 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 64 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 64 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 64 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 64 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 64 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 64 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 64 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 64 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 64 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 64 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 64 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 64 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 64 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 64 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 64 base 1 dd1 xx1=true ∧ validChain [(231592048,0)] xx1=true :=
  linkRules 64 base ds1 dd2 xs1 xx2 [(231592048,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 64 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(231592048,0)] steps=true := both1.2
end R145

namespace R145
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 64 231592048 231592050 145 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 231592050-ones 231592050 (marked 231592050 steps base 145)=n} := ⟨167580748,by
  decide +kernel⟩
theorem exact_count : 231592050-ones 231592050 (marked 231592050 steps base 145)=167580748 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 231592050).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+145))).card=167580748 :=
  (counted_below 64 231592048 231592050 145 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R145

namespace PrimeFourthCover
theorem missed145 : missed 145=167580748 :=
  finish_residue (b:=231592050) (by decide) (by decide) values48 c48 R145.low
end PrimeFourthCover

namespace R146
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([257570485,257570536])
def s2 : Shape := mk 61 ([257570427,257570536,131505098])
def s3 : Shape := mk 119 ([257570198,257570536,117449373,131505098])
def s4 : Shape := mk 348 ([257570003,257570536,100911696,117449602,131505098])
def s5 : Shape := mk 543 ([257569380,257570536,82735279,100912120,117449797,131505098])
def s6 : Shape := mk 1166 ([257567599,257570536,62801651,82736326,100912938,117450420,131505098])
def s7 : Shape := mk 2947 ([257566698,257570536,40987455,62804479,82738925,100915342,117452201,131505098])
def s8 : Shape := mk 3848 ([257562737,257570536,18518051,40991184,62807979,82742230,100918024,117453102,131505098])
def s9 : Shape := mk 7809 ([257558772,257570536,0,18525741,40998645,62815245,82748873,100922886,117457063,131505098])
def s10 : Shape := mk 11774 ([257556301,257570536,0,0,18537167,41009876,62825853,82757700,100930812,117461028,131505098])
def s11 : Shape := mk 14245 ([257550214,257570536,0,0,0,18550869,41022955,62837151,82768097,100937248,117463499,131505098])
def s12 : Shape := mk 20332 ([257537669,257570536] ++ List.replicate 4 0 ++ [18570035,41040340,62853635,82780620,100945806,117469586,131505098])
def s13 : Shape := mk 32877 ([257520057,257570536] ++ List.replicate 5 0 ++ [18599965,41069369,62878703,82801723,100964438,117482131,131505098])
def s14 : Shape := mk 50489 ([257512855,257570536] ++ List.replicate 6 0 ++ [18646606,41112049,62917418,82837967,100994595,117499743,131505098])
def s15 : Shape := mk 57691 ([257486583,257570536] ++ List.replicate 7 0 ++ [18696488,41157966,62960864,82875326,101019409,117506945,131505098])
def s16 : Shape := mk 83963 ([257464664,257570536] ++ List.replicate 8 0 ++ [18768677,41227684,63024495,82926412,101052883,117533217,131505098])
def s17 : Shape := mk 105882 ([257452220,257570536] ++ List.replicate 9 0 ++ [18860314,41313234,63097500,82981805,101101074,117555136,131505098])
def s18 : Shape := mk 118326 ([257408254,257570536] ++ List.replicate 10 0 ++ [18958308,41398683,63165337,83042440,101135437,117567580,131505098])
def s19 : Shape := mk 162292 ([257372803,257570536] ++ List.replicate 11 0 ++ [19087723,41510486,63269938,83120769,101191847,117611546,131505098])
def s20 : Shape := mk 197743 ([257309120,257570536] ++ List.replicate 12 0 ++ [19234977,41650538,63383718,83212630,101271264,117646997,131505098])
def s21 : Shape := mk 261426 ([257201674,257570536] ++ List.replicate 13 0 ++ [19438712,41828001,63539262,83355730,101370398,117710680,131505098])
def s22 : Shape := mk 368872 ([257136961,257570536] ++ List.replicate 14 0 ++ [19723621,42090991,63789808,83562310,101541527,117818126,131505098])
def s23 : Shape := mk 433585 ([257101584,257570536] ++ List.replicate 15 0 ++ [20051324,42406250,64061101,83798152,101713686,117882839,131505098])
def s24 : Shape := mk 468962 ([257024381,257570536] ++ List.replicate 16 0 ++ [20401960,42712920,64332320,84005688,101813776,117918216,131505098])
def s25 : Shape := mk 546165 ([256982387,257570536] ++ List.replicate 17 0 ++ [20785833,43061342,64617059,84182981,101926356,117995419,131505098])
def s26 : Shape := mk 588159 ([256891182,257570536] ++ List.replicate 18 0 ++ [21176249,43388075,64836346,84337555,102045553,118037413,131505098])
def s27 : Shape := mk 679364 ([256486610,257570536] ++ List.replicate 19 0 ++ [21594187,43698567,65082125,84547957,102178752,118128618,131505098])
def s28 : Shape := mk 1083936 ([256343463,257570536] ++ List.replicate 20 0 ++ [22309251,44348918,65697099,85085728,102674529,118533190,131505098])
def s29 : Shape := mk 1227083 ([256102732,257570536] ++ List.replicate 21 0 ++ [23102749,45107039,66378017,85724652,103222248,118676337,131505098])
def s30 : Shape := mk 1467814 ([256015125,257570536] ++ List.replicate 21 0 ++ [39982,24101601,46028688,67257672,86513102,103606126,118917068,131505098])
def s31 : Shape := mk 1555421 ([255516861,257570536] ++ List.replicate 22 0 ++ [1126441,25110857,46995950,68133729,86984587,103934464,119004675,131505098])
def s32 : Shape := mk 2053685 ([255404356,257570536] ++ List.replicate 23 0 ++ [2633961,26576383,48370271,69103478,87811189,104520335,119502939,131505098])
def s33 : Shape := mk 2166190 ([255038991,257570536] ++ List.replicate 24 0 ++ [4211992,28063209,49452525,70042585,88509565,105131104,119615444,131505098])
def s34 : Shape := mk 2531555 ([254629247,257570536] ++ List.replicate 25 0 ++ [6064183,29510828,50756997,71106326,89485699,105608974,119980809,131505098])
def s35 : Shape := mk 2941299 ([254329728,257570536] ++ List.replicate 26 0 ++ [7921546,31225044,52230482,72492204,90373313,106384083,120390553,131505098])
def s36 : Shape := mk 3240818 ([253838275,257570536] ++ List.replicate 27 0 ++ [9935281,32998048,53915879,73679337,91447941,107093346,120690072,131505098])
def s37 : Shape := mk 3732271 ([253292939,257570536] ++ List.replicate 28 0 ++ [12199738,35174898,55594465,75245418,92648657,107884318,121181525,131505098])
def s38 : Shape := mk 4277607 ([253098533,257570536] ++ List.replicate 29 0 ++ [14921924,37398820,57705882,76991470,93984965,108921107,121726861,131505098])
def s39 : Shape := mk 4472013 ([252025282,257570536] ++ List.replicate 30 0 ++ [17340252,39704643,59646340,78522184,95216160,109660849,121921267,131505098])
def s40 : Shape := mk 5545264 ([251789346,257570536] ++ List.replicate 31 0 ++ [20719326,42718352,62250305,80826630,97029153,110928506,122994518,131505098])
def s41 : Shape := mk 5781200 ([251294969,257570536] ++ List.replicate 31 0 ++ [522028,23968971,45558253,64790687,82875559,98532746,112237693,123230454,131505098])
def s42 : Shape := mk 6275577 ([251036216,257570536] ++ List.replicate 32 0 ++ [4266050,27303249,48593012,67333993,84873529,100336310,112968006,123724831,131505098])
def s43 : Shape := mk 6534330 ([249311715,257570536] ++ List.replicate 33 0 ++ [7859081,30596761,51395071,69590716,86935846,101325376,113721136,123983584,131505098])
def s44 : Shape := mk 8258831 ([247266490,257570536] ++ List.replicate 34 0 ++ [12877094,35123321,55376295,73377534,89649413,103803007,115704390,125708085,131505098])
def s45 : Shape := mk 10304056 ([246507055,257570536] ++ List.replicate 35 0 ++ [19448879,41149770,61208338,78136326,94172269,107831486,119474116,127753310,131505098])
def s46 : Shape := mk 11063491 ([246111969,257570536] ++ List.replicate 35 0 ++ [3786337,26234763,47741248,66726565,83418617,98960183,112360647,122278776,128512745,131505098])
def s47 : Shape := mk 11458577 ([245290148,257570536] ++ List.replicate 36 0 ++ [10967307,33221327,53654561,72403942,88601617,103884430,115560393,123433297,128907831,131505098])
def s48 : Shape := mk 12280398 ([243975510,257570536] ++ List.replicate 37 0 ++ [18775692,39956461,60153759,78408763,94347685,107905997,117536735,124650204,129729652,131505098])
def s49 : Shape := mk 13595036 ([243514702,257570536] ++ List.replicate 37 0 ++ [1662183,26825464,47770297,67473218,85469469,99683890,111196977,120068280,126786663,131044290,131505098])
def s50 : Shape := mk 14055844 ([241032521,257570536] ++ List.replicate 38 0 ++ [10172763,35100108,55550564,74994732,91266482,103435678,114189330,122665547,128562109,131505098,0])
def s51 : Shape := mk 16538025 ([239393586,257570536] ++ List.replicate 39 0 ++ [20929588,45362556,65554259,83273926,97500451,108910212,119268778,126923174,131505098,0,0])
def s52 : Shape := mk 18176960 ([237635752,257570536] ++ List.replicate 39 0 ++ [2094573,32830971,57005186,75472388,91146830,104613920,115628595,125165340,131505098,0,0,0])
def s53 : Shape := mk 19934794 ([235753403,257570536] ++ List.replicate 40 0 ++ [15753790,46231435,68681149,85103126,100018133,113090137,123282991,131505098] ++ List.replicate 4 0)
def s54 : Shape := mk 21817143 ([235097294,257570536] ++ List.replicate 41 0 ++ [31036603,59789747,80194236,95856778,110376699,122626882,131505098] ++ List.replicate 5 0)
def s55 : Shape := mk 22473252 ([233039965,257570536] ++ List.replicate 41 0 ++ [14530889,45251024,71958943,91603997,106871453,120569553,131505098] ++ List.replicate 6 0)
def s56 : Shape := mk 24530581 ([231592048,257570536] ++ List.replicate 42 0 ++ [30802639,59477549,85426033,104676001,119121636,131505098] ++ List.replicate 7 0)
def s57 : Shape := mk 25978498 ([230844513,257570536] ++ List.replicate 42 0 ++ [16789783,46477081,74392556,99945954,118374101,131505098] ++ List.replicate 8 0)
def s58 : Shape := mk 26726033 ([226862001,257570536] ++ List.replicate 42 0 ++ [1440653,33211760,62139623,89660012,114391589,131505098] ++ List.replicate 9 0)
def s59 : Shape := mk 30708545 ([220558571,257570536] ++ List.replicate 43 0 ++ [21845142,52856814,81389591,108088159,131505098] ++ List.replicate 10 0)
def s60 : Shape := mk 37011975 ([218591580,257570536] ++ List.replicate 43 0 ++ [8842064,47793626,78410212,106121168,131505098] ++ List.replicate 11 0)
def s61 : Shape := mk 38978966 ([217579192,257570536] ++ List.replicate 44 0 ++ [36757539,75314015,105108780,131505098] ++ List.replicate 12 0)
def s62 : Shape := mk 39991354 ([215495383,257570536] ++ List.replicate 44 0 ++ [23007569,65290316,103024971,131505098] ++ List.replicate 13 0)
def s63 : Shape := mk 42075163 ([207555493,257570536] ++ List.replicate 44 0 ++ [4673035,53624155,95085081,131505098] ++ List.replicate 14 0)
def s64 : Shape := mk 50015053 ([203829222,257570536] ++ List.replicate 45 0 ++ [43229511,91358810,131505098] ++ List.replicate 15 0)
def s65 : Shape := mk 53741324 ([197160849,257570536] ++ List.replicate 45 0 ++ [35156320,84690437,131505098] ++ List.replicate 16 0)
def s66 : Shape := mk 60409697 ([195756031,257570536] ++ List.replicate 45 0 ++ [30868505,83285619,131505098] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([192873034,257570536] ++ List.replicate 45 0 ++ [23473386,80402622,131505098] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([188360912,257570536] ++ List.replicate 45 0 ++ [12582870,75890500,131505098] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([181982518,257570536] ++ List.replicate 45 0 ++ [1138843,69512106,131505098] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([176916885,257570536] ++ List.replicate 46 0 ++ [64446473,131505098] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([171600809,257570536] ++ List.replicate 46 0 ++ [59130397,131505098] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([167913618,257570536] ++ List.replicate 46 0 ++ [55443206,131505098] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([162162025,257570536] ++ List.replicate 46 0 ++ [49691613,131505098] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([154068059,257570536] ++ List.replicate 46 0 ++ [41597647,131505098] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([149833206,257570536] ++ List.replicate 46 0 ++ [37362794,131505098] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([140974992,257570536] ++ List.replicate 46 0 ++ [28504580,131505098] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([129146943,257570536] ++ List.replicate 46 0 ++ [16676531,131505098] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([126677329,257570536] ++ List.replicate 46 0 ++ [14206917,131505098] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([113790758,257570536] ++ List.replicate 46 0 ++ [1320346,131505098] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([111103358,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([102814780,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([97096921,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([88224866,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([75829276,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([69382315,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([66095262,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([59392163,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([38223994,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([23199152,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([15403677,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 65 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(257570536,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 65 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 65 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 65 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 65 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 65 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 65 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 65 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 65 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 65 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 65 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 65 base 66 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 65 base 66 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 65 base 66 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 65 base 66 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 65 base 66 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 65 base 66 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 65 base 66 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 65 base 66 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 65 base 66 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 65 base 66 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 65 base 66 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 65 base 66 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 65 base 66 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 65 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 65 base 66 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 65 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 65 base 66 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 65 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 65 base 66 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 65 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 65 base 66 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 65 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 65 base 66 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 65 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 65 base 66 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 65 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 65 base 66 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 65 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 65 base 66 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 65 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 65 base 66 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 65 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 65 base 66 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 65 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 65 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 65 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 65 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 65 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 65 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 65 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 65 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 65 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 65 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 65 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 65 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 65 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 65 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 65 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 65 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 65 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 65 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 65 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 65 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 65 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 65 base 1 dd1 xx1=true ∧ validChain [(257570536,0)] xx1=true :=
  linkRules 65 base ds1 dd2 xs1 xx2 [(257570536,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 65 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(257570536,0)] steps=true := both1.2
end R146

namespace R146
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 65 257570536 257570548 146 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 257570548-ones 257570548 (marked 257570548 steps base 146)=n} := ⟨185810429,by
  decide +kernel⟩
theorem exact_count : 257570548-ones 257570548 (marked 257570548 steps base 146)=185810429 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 257570548).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card=185810429 :=
  (counted_below 65 257570536 257570548 146 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R146

namespace PrimeFourthCover
theorem missed146 : missed 146=185810429 :=
  finish_residue (b:=257570548) (by decide) (by decide) values49 c49 R146.low
end PrimeFourthCover

namespace R147
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([284296399,284296508])
def s2 : Shape := mk 61 ([284296112,284296450,284296508])
def s3 : Shape := mk 119 ([284295688,284296221,284296508,144175287])
def s4 : Shape := mk 348 ([284294870,284296026,284296508,127637610,144175287])
def s5 : Shape := mk 543 ([284292466,284295403,284296508,109461193,127637805,144175287])
def s6 : Shape := mk 1166 ([284289784,284293622,284296508,89527565,109462011,127638428,144175287])
def s7 : Shape := mk 2947 ([284284922,284292721,284296508,67713369,89530164,109464415,127640209,144175287])
def s8 : Shape := mk 3848 ([284276996,284288760,284296508,45243965,67716869,89533469,109467097,127641110,144175287])
def s9 : Shape := mk 7809 ([284270560,284284795,284296508,20721193,45251426,67724135,89540112,109471959,127645071,144175287])
def s10 : Shape := mk 11774 ([284262002,284282324,284296508,0,20732619,45262657,67734743,89548939,109479885,127649036,144175287])
def s11 : Shape := mk 14245 ([284243370,284276237,284296508,0,0,20746321,45275736,67746041,89559336,109486321,127651507,144175287])
def s12 : Shape := mk 20332 ([284213213,284263692,284296508,0,0,0,20765487,45293121,67762525,89571859,109494879,127657594,144175287])
def s13 : Shape := mk 32877 ([284188399,284246080,284296508] ++ List.replicate 4 0 ++ [20795417,45322150,67787593,89592962,109513511,127670139,144175287])
def s14 : Shape := mk 50489 ([284154925,284238878,284296508] ++ List.replicate 5 0 ++ [20842058,45364830,67826308,89629206,109543668,127687751,144175287])
def s15 : Shape := mk 57691 ([284106734,284212606,284296508] ++ List.replicate 6 0 ++ [20891940,45410747,67869754,89666565,109568482,127694953,144175287])
def s16 : Shape := mk 83963 ([284072371,284190687,284296508] ++ List.replicate 7 0 ++ [20964129,45480465,67933385,89717651,109601956,127721225,144175287])
def s17 : Shape := mk 105882 ([284015961,284178243,284296508] ++ List.replicate 8 0 ++ [21055766,45566015,68006390,89773044,109650147,127743144,144175287])
def s18 : Shape := mk 118326 ([283936544,284134277,284296508] ++ List.replicate 9 0 ++ [21153760,45651464,68074227,89833679,109684510,127755588,144175287])
def s19 : Shape := mk 162292 ([283837410,284098826,284296508] ++ List.replicate 10 0 ++ [21283175,45763267,68178828,89912008,109740920,127799554,144175287])
def s20 : Shape := mk 197743 ([283666281,284035143,284296508] ++ List.replicate 11 0 ++ [21430429,45903319,68292608,90003869,109820337,127835005,144175287])
def s21 : Shape := mk 261426 ([283494122,283927697,284296508] ++ List.replicate 12 0 ++ [21634164,46080782,68448152,90146969,109919471,127898688,144175287])
def s22 : Shape := mk 368872 ([283394032,283862984,284296508] ++ List.replicate 13 0 ++ [21919073,46343772,68698698,90353549,110090600,128006134,144175287])
def s23 : Shape := mk 433585 ([283281452,283827607,284296508] ++ List.replicate 14 0 ++ [22246776,46659031,68969991,90589391,110262759,128070847,144175287])
def s24 : Shape := mk 468962 ([283162255,283750404,284296508] ++ List.replicate 15 0 ++ [22597412,46965701,69241210,90796927,110362849,128106224,144175287])
def s25 : Shape := mk 546165 ([283029056,283708410,284296508] ++ List.replicate 16 0 ++ [22981285,47314123,69525949,90974220,110475429,128183427,144175287])
def s26 : Shape := mk 588159 ([282533279,283617205,284296508] ++ List.replicate 17 0 ++ [23371701,47640856,69745236,91128794,110594626,128225421,144175287])
def s27 : Shape := mk 679364 ([281985560,283212633,284296508] ++ List.replicate 18 0 ++ [23789639,47951348,69991015,91339196,110727825,128316626,144175287])
def s28 : Shape := mk 1083936 ([281601682,283069486,284296508] ++ List.replicate 19 0 ++ [24504703,48601699,70605989,91876967,111223602,128721198,144175287])
def s29 : Shape := mk 1227083 ([281273344,282828755,284296508] ++ List.replicate 20 0 ++ [25298201,49359820,71286907,92515891,111771321,128864345,144175287])
def s30 : Shape := mk 1467814 ([280687473,282741148,284296508] ++ List.replicate 20 0 ++ [787517,26297053,50281469,72166562,93304341,112155199,129105076,144175287])
def s31 : Shape := mk 1555421 ([280076704,282242884,284296508] ++ List.replicate 21 0 ++ [1873976,27306309,51248731,73042619,93775826,112483537,129192683,144175287])
def s32 : Shape := mk 2053685 ([279598834,282130379,284296508] ++ List.replicate 22 0 ++ [3381496,28771835,52623052,74012368,94602428,113069408,129690947,144175287])
def s33 : Shape := mk 2166190 ([278823725,281765014,284296508] ++ List.replicate 23 0 ++ [4959527,30258661,53705306,74951475,95300804,113680177,129803452,144175287])
def s34 : Shape := mk 2531555 ([278114462,281355270,284296508] ++ List.replicate 24 0 ++ [6811718,31706280,55009778,76015216,96276938,114158047,130168817,144175287])
def s35 : Shape := mk 2941299 ([277323490,281055751,284296508] ++ List.replicate 25 0 ++ [8669081,33420496,56483263,77401094,97164552,114933156,130578561,144175287])
def s36 : Shape := mk 3240818 ([276286701,280564298,284296508] ++ List.replicate 26 0 ++ [10682816,35193500,58168660,78588227,98239180,115642419,130878080,144175287])
def s37 : Shape := mk 3732271 ([275546959,280018962,284296508] ++ List.replicate 27 0 ++ [12947273,37370350,59847246,80154308,99439896,116433391,131369533,144175287])
def s38 : Shape := mk 4277607 ([274279302,279824556,284296508] ++ List.replicate 28 0 ++ [15669459,39594272,61958663,81900360,100776204,117470180,131914869,144175287])
def s39 : Shape := mk 4472013 ([272970115,278751305,284296508] ++ List.replicate 29 0 ++ [18087787,41900095,63899121,83431074,102007399,118209922,132109275,144175287])
def s40 : Shape := mk 5545264 ([272239802,278515369,284296508] ++ List.replicate 30 0 ++ [21466861,44913804,66503086,85735520,103820392,119477579,133182526,144175287])
def s41 : Shape := mk 5781200 ([271486672,278020992,284296508] ++ List.replicate 30 0 ++ [522028,24716506,47753705,69043468,87784449,105323985,120786766,133418462,144175287])
def s42 : Shape := mk 6275577 ([269503418,277762239,284296508] ++ List.replicate 31 0 ++ [4266050,28050784,50788464,71586774,89782419,107127549,121517079,133912839,144175287])
def s43 : Shape := mk 6534330 ([265733692,276037738,284296508] ++ List.replicate 32 0 ++ [7859081,31344296,53590523,73843497,91844736,108116615,122270209,134171592,144175287])
def s44 : Shape := mk 8258831 ([262929032,273992513,284296508] ++ List.replicate 33 0 ++ [12877094,35870856,57571747,77630315,94558303,110594246,124253463,135896093,144175287])
def s45 : Shape := mk 10304056 ([261774511,273233078,284296508] ++ List.replicate 34 0 ++ [19448879,41897305,63403790,82389107,99081159,114622725,128023189,137941318,144175287])
def s46 : Shape := mk 11063491 ([260557604,272837992,284296508] ++ List.replicate 35 0 ++ [26234763,48488783,68922017,87671398,103869073,119151886,130827849,138700753,144175287])
def s47 : Shape := mk 11458577 ([258421145,272016171,284296508] ++ List.replicate 35 0 ++ [6984795,33221327,54402096,74599394,92854398,108793320,122351632,131982370,139095839,144175287])
def s48 : Shape := mk 12280398 ([256645699,270701533,284296508] ++ List.replicate 36 0 ++ [14793180,39956461,60901294,80604215,98600466,112814887,124327974,133199277,139917660,144175287])
def s49 : Shape := mk 13595036 ([253702710,270240725,284296508] ++ List.replicate 37 0 ++ [22842952,47770297,68220753,87664921,103936671,116105867,126859519,135335736,141232298,144175287])
def s50 : Shape := mk 14055844 ([249581594,267758544,284296508] ++ List.replicate 38 0 ++ [31117596,55550564,75742267,93461934,107688459,119098220,129456786,137111182,141693106,144175287])
def s51 : Shape := mk 16538025 ([246184825,266119609,284296508] ++ List.replicate 38 0 ++ [10643646,41380044,65554259,84021461,99695903,113162993,124177668,133714413,140054171,144175287,0])
def s52 : Shape := mk 18176960 ([242544642,264361775,284296508] ++ List.replicate 39 0 ++ [22545029,53022674,75472388,91894365,106809372,119881376,130074230,138296337,144175287,0,0])
def s53 : Shape := mk 19934794 ([240006184,262479426,284296508] ++ List.replicate 39 0 ++ [3500857,35945493,64698637,85103126,100765668,115285589,127535772,136413988,144175287,0,0,0])
def s54 : Shape := mk 21817143 ([237292746,261823317,284296508] ++ List.replicate 40 0 ++ [18783670,49503805,76211724,95856778,111124234,124822334,135757879,144175287] ++ List.replicate 4 0)
def s55 : Shape := mk 22473252 ([233787500,259765988,284296508] ++ List.replicate 40 0 ++ [1265568,32998091,61673001,87621485,106871453,121317088,133700550,144175287] ++ List.replicate 5 0)
def s56 : Shape := mk 24530581 ([231592048,258318071,284296508] ++ List.replicate 41 0 ++ [17537318,47224616,75140091,100693489,119121636,132252633,144175287] ++ List.replicate 6 0)
def s57 : Shape := mk 25978498 ([226862001,257570536,284296508] ++ List.replicate 41 0 ++ [1440653,33211760,62139623,89660012,114391589,131505098,144175287] ++ List.replicate 7 0)
def s58 : Shape := mk 26726033 ([216576059,253588024,284296508] ++ List.replicate 42 0 ++ [17862630,48874302,77407079,104105647,127522586,144175287] ++ List.replicate 8 0)
def s59 : Shape := mk 30708545 ([208305638,247284594,284296508] ++ List.replicate 43 0 ++ [37507684,68124270,95835226,121219156,144175287] ++ List.replicate 9 0)
def s60 : Shape := mk 37011975 ([205326259,245317603,284296508] ++ List.replicate 43 0 ++ [24504606,63061082,92855847,119252165,144175287] ++ List.replicate 10 0)
def s61 : Shape := mk 38978966 ([202230062,244305215,284296508] ++ List.replicate 43 0 ++ [9742248,52024995,89759650,118239777,144175287] ++ List.replicate 11 0)
def s62 : Shape := mk 39991354 ([192206363,242221406,284296508] ++ List.replicate 44 0 ++ [38275025,79735951,116155968,144175287] ++ List.replicate 12 0)
def s63 : Shape := mk 42075163 ([180540202,234281516,284296508] ++ List.replicate 44 0 ++ [19940491,68069790,108216078,144175287] ++ List.replicate 13 0)
def s64 : Shape := mk 50015053 ([170145558,230555245,284296508] ++ List.replicate 44 0 ++ [8141029,57675146,104489807,144175287] ++ List.replicate 14 0)
def s65 : Shape := mk 53741324 ([162072367,223886872,284296508] ++ List.replicate 45 0 ++ [49601955,97821434,144175287] ++ List.replicate 15 0)
def s66 : Shape := mk 60409697 ([157784552,222482054,284296508] ++ List.replicate 45 0 ++ [45314140,96416616,144175287] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([150389433,219599057,284296508] ++ List.replicate 45 0 ++ [37919021,93533619,144175287] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([139498917,215086935,284296508] ++ List.replicate 45 0 ++ [27028505,89021497,144175287] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([128054890,208708541,284296508] ++ List.replicate 45 0 ++ [15584478,82643103,144175287] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([117673181,203642908,284296508] ++ List.replicate 45 0 ++ [5202769,77577470,144175287] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([108669914,198326832,284296508] ++ List.replicate 46 0 ++ [72261394,144175287] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([99231130,194639641,284296508] ++ List.replicate 46 0 ++ [68574203,144175287] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([85385571,188888048,284296508] ++ List.replicate 46 0 ++ [62822610,144175287] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([73056752,180794082,284296508] ++ List.replicate 46 0 ++ [54728644,144175287] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([59963685,176559229,284296508] ++ List.replicate 46 0 ++ [50493791,144175287] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([39277422,167701015,284296508] ++ List.replicate 46 0 ++ [41635577,144175287] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([24979759,155872966,284296508] ++ List.replicate 46 0 ++ [29807528,144175287] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([9623574,153403352,284296508] ++ List.replicate 46 0 ++ [27337914,144175287] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,140516781,284296508] ++ List.replicate 46 0 ++ [14451343,144175287] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,137829381,284296508] ++ List.replicate 46 0 ++ [11763943,144175287] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,129540803,284296508] ++ List.replicate 46 0 ++ [3475365,144175287] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,123822944,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,114950889,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,102555299,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,96108338,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,92821285,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,86118186,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,64950017,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,49925175,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,42129700,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,25956994,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,17573427,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,4617550,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 66 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(284296508,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 66 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 66 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 66 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 66 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 66 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 66 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 66 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 66 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 66 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 66 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 66 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 66 base 67 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 66 base 67 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 66 base 67 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 66 base 67 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 66 base 67 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 66 base 67 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 66 base 67 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 66 base 67 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 66 base 67 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 66 base 67 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 66 base 67 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 66 base 67 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 66 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 66 base 67 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 66 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 66 base 67 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 66 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 66 base 67 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 66 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 66 base 67 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 66 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 66 base 67 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 66 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 66 base 67 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 66 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 66 base 67 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 66 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 66 base 67 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 66 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 66 base 67 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 66 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 66 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 66 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 66 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 66 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 66 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 66 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 66 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 66 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 66 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 66 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 66 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 66 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 66 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 66 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 66 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 66 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 66 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 66 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 66 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 66 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 66 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 66 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 66 base 1 dd1 xx1=true ∧ validChain [(284296508,0)] xx1=true :=
  linkRules 66 base ds1 dd2 xs1 xx2 [(284296508,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 66 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(284296508,0)] steps=true := both1.2
end R147

namespace R147
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 66 284296508 284296581 147 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 284296581-ones 284296581 (marked 284296581 steps base 147)=n} := ⟨205687352,by
  decide +kernel⟩
theorem exact_count : 284296581-ones 284296581 (marked 284296581 steps base 147)=205687352 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 284296581).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card=205687352 :=
  (counted_below 66 284296508 284296581 147 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R147

namespace PrimeFourthCover
theorem missed147 : missed 147=205687352 :=
  finish_residue (b:=284296581) (by decide) (by decide) values50 c50 R147.low
end PrimeFourthCover

open PrimeFourthCover
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H1
  simp only [scalar,missed145,missed146,missed147]
