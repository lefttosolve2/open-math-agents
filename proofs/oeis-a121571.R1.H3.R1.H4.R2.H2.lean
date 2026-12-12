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

namespace R148
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([315004596,315004934])
def s2 : Shape := mk 61 ([315004114,315004647,315004934])
def s3 : Shape := mk 119 ([315003067,315004223,315004705,315004934])
def s4 : Shape := mk 348 ([315000468,315003405,315004510,315004934,158345807])
def s5 : Shape := mk 543 ([314997163,315001001,315003887,315004934,140169390,158345807])
def s6 : Shape := mk 1166 ([314990520,314998319,315002106,315004934,120235762,140170013,158345807])
def s7 : Shape := mk 2947 ([314981693,314993457,315001205,315004934,98421566,120238166,140171794,158345807])
def s8 : Shape := mk 3848 ([314971296,314985531,314997244,315004934,75952162,98424871,120240848,140172695,158345807])
def s9 : Shape := mk 7809 ([314958773,314979095,314993279,315004934,51429390,75959428,98431514,120245710,140176656,158345807])
def s10 : Shape := mk 11774 ([314937670,314970537,314990808,315004934,25462666,51440621,75970036,98440341,120253636,140180621,158345807])
def s11 : Shape := mk 14245 ([314901426,314951905,314984721,315004934,0,25476368,51453700,75981334,98450738,120260072,140183092,158345807])
def s12 : Shape := mk 20332 ([314864067,314921748,314972176,315004934,0,0,25495534,51471085,75997818,98463261,120268630,140189179,158345807])
def s13 : Shape := mk 32877 ([314812981,314896934,314954564,315004934,0,0,0,25525464,51500114,76022886,98484364,120287262,140201724,158345807])
def s14 : Shape := mk 50489 ([314757588,314863460,314947362,315004934] ++ List.replicate 4 0 ++ [25572105,51542794,76061601,98520608,120317419,140219336,158345807])
def s15 : Shape := mk 57691 ([314696953,314815269,314921090,315004934] ++ List.replicate 5 0 ++ [25621987,51588711,76105047,98557967,120342233,140226538,158345807])
def s16 : Shape := mk 83963 ([314618624,314780906,314899171,315004934] ++ List.replicate 6 0 ++ [25694176,51658429,76168678,98609053,120375707,140252810,158345807])
def s17 : Shape := mk 105882 ([314526763,314724496,314886727,315004934] ++ List.replicate 7 0 ++ [25785813,51743979,76241683,98664446,120423898,140274729,158345807])
def s18 : Shape := mk 118326 ([314383663,314645079,314842761,315004934] ++ List.replicate 8 0 ++ [25883807,51829428,76309520,98725081,120458261,140287173,158345807])
def s19 : Shape := mk 162292 ([314177083,314545945,314807310,315004934] ++ List.replicate 9 0 ++ [26013222,51941231,76414121,98803410,120514671,140331139,158345807])
def s20 : Shape := mk 197743 ([313941241,314374816,314743627,315004934] ++ List.replicate 10 0 ++ [26160476,52081283,76527901,98895271,120594088,140366590,158345807])
def s21 : Shape := mk 261426 ([313733705,314202657,314636181,315004934] ++ List.replicate 11 0 ++ [26364211,52258746,76683445,99038371,120693222,140430273,158345807])
def s22 : Shape := mk 368872 ([313556412,314102567,314571468,315004934] ++ List.replicate 11 0 ++ [7050,26649120,52521736,76933991,99244951,120864351,140537719,158345807])
def s23 : Shape := mk 433585 ([313401838,313989987,314536091,315004934] ++ List.replicate 12 0 ++ [356672,26976823,52836995,77205284,99480793,121036510,140602432,158345807])
def s24 : Shape := mk 468962 ([313191436,313870790,314458888,315004934] ++ List.replicate 13 0 ++ [719752,27327459,53143665,77476503,99688329,121136600,140637809,158345807])
def s25 : Shape := mk 546165 ([312653665,313737591,314416894,315004934] ++ List.replicate 14 0 ++ [1147591,27711332,53492087,77761242,99865622,121249180,140715012,158345807])
def s26 : Shape := mk 588159 ([312014741,313241814,314325689,315004934] ++ List.replicate 15 0 ++ [1573458,28101748,53818820,77980529,100020196,121368377,140757006,158345807])
def s27 : Shape := mk 679364 ([311226291,312694095,313921117,315004934] ++ List.replicate 16 0 ++ [2055079,28519686,54129312,78226308,100230598,121501576,140848211,158345807])
def s28 : Shape := mk 1083936 ([310754806,312310217,313777970,315004934] ++ List.replicate 17 0 ++ [2877589,29234750,54779663,78841282,100768369,121997353,141252783,158345807])
def s29 : Shape := mk 1227083 ([309928204,311981879,313537239,315004934] ++ List.replicate 18 0 ++ [3735800,30028248,55537784,79522200,101407293,122545072,141395930,158345807])
def s30 : Shape := mk 1467814 ([309229828,311396008,313449632,315004934] ++ List.replicate 19 0 ++ [4770029,31027100,56459433,80401855,102195743,122928950,141636661,158345807])
def s31 : Shape := mk 1555421 ([308253694,310785239,312951368,315004934] ++ List.replicate 20 0 ++ [5856488,32036356,57426695,81277912,102667228,123257288,141724268,158345807])
def s32 : Shape := mk 2053685 ([307366080,310307369,312838863,315004934] ++ List.replicate 21 0 ++ [7364008,33501882,58801016,82247661,103493830,123843159,142222532,158345807])
def s33 : Shape := mk 2166190 ([306291452,309532260,312473498,315004934] ++ List.replicate 22 0 ++ [8942039,34988708,59883270,83186768,104192206,124453928,142335037,158345807])
def s34 : Shape := mk 2531555 ([305090736,308822997,312063754,315004934] ++ List.replicate 23 0 ++ [10794230,36436327,61187742,84250509,105168340,124931798,142700402,158345807])
def s35 : Shape := mk 2941299 ([303754428,308032025,311764235,315004934] ++ List.replicate 24 0 ++ [12651593,38150543,62661227,85636387,106055954,125706907,143110146,158345807])
def s36 : Shape := mk 3240818 ([302523233,306995236,311272782,315004934] ++ List.replicate 25 0 ++ [14665328,39923547,64346624,86823520,107130582,126416170,143409665,158345807])
def s37 : Shape := mk 3732271 ([300710240,306255494,310727446,315004934] ++ List.replicate 26 0 ++ [16929785,42100397,66025210,88389601,108331298,127207142,143901118,158345807])
def s38 : Shape := mk 4277607 ([299206647,304987837,310533040,315004934] ++ List.replicate 27 0 ++ [19651971,44324319,68136627,90135653,109667606,128243931,144446454,158345807])
def s39 : Shape := mk 4472013 ([297403083,303678650,309459789,315004934] ++ List.replicate 28 0 ++ [22070299,46630142,70077085,91666367,110898801,128983673,144640860,158345807])
def s40 : Shape := mk 5545264 ([296414017,302948337,309223853,315004934] ++ List.replicate 29 0 ++ [25449373,49643851,72681050,93970813,112711794,130251330,145714111,158345807])
def s41 : Shape := mk 5781200 ([293936386,302195207,308729476,315004934] ++ List.replicate 29 0 ++ [522028,28699018,52483752,75221432,96019742,114215387,131560517,145950047,158345807])
def s42 : Shape := mk 6275577 ([289907907,300211953,308470723,315004934] ++ List.replicate 30 0 ++ [4266050,32033296,55518511,77764738,98017712,116018951,132290830,146444424,158345807])
def s43 : Shape := mk 6534330 ([285378746,296442227,306746222,315004934] ++ List.replicate 31 0 ++ [7859081,35326808,58320570,80021461,100080029,117008017,133043960,146703177,158345807])
def s44 : Shape := mk 8258831 ([282179000,293637567,304700997,315004934] ++ List.replicate 32 0 ++ [12877094,39853368,62301794,83808279,102793596,119485648,135027214,148427678,158345807])
def s45 : Shape := mk 10304056 ([280202658,292483046,303941562,315004934] ++ List.replicate 33 0 ++ [19448879,45879817,68133837,88567071,107316452,123514127,138796940,150472903,158345807])
def s46 : Shape := mk 11063491 ([277671113,291266139,303546476,315004934] ++ List.replicate 34 0 ++ [26234763,52471295,73652064,93849362,112104366,128043288,141601600,151232338,158345807])
def s47 : Shape := mk 11458577 ([275073846,289129680,302724655,315004934] ++ List.replicate 34 0 ++ [681365,33221327,58384608,79329441,99032362,117028613,131243034,142756121,151627424,158345807])
def s48 : Shape := mk 12280398 ([270816219,287354234,301410017,315004934] ++ List.replicate 35 0 ++ [8489750,39956461,64883806,85334262,104778430,121050180,133219376,143973028,152449245,158345807])
def s49 : Shape := mk 13595036 ([266234295,284411245,300949209,315004934] ++ List.replicate 36 0 ++ [16539522,47770297,72203265,92394968,110114635,124341160,135750921,146109487,153763883,158345807])
def s50 : Shape := mk 14055844 ([260355345,280290129,298467028,315004934] ++ List.replicate 37 0 ++ [24814166,55550564,79724779,98191981,113866423,127333513,138348188,147884933,154224691,158345807])
def s51 : Shape := mk 16538025 ([255076227,276893360,296828093,315004934] ++ List.replicate 37 0 ++ [2373225,35076614,65554259,88003973,104425950,119340957,132412961,142605815,150827922,156706872,158345807])
def s52 : Shape := mk 18176960 ([250779935,273253177,295070259,315004934] ++ List.replicate 38 0 ++ [14274608,46719244,75472388,95876877,111539419,126059340,138309523,147187739,154949038,158345807,0])
def s53 : Shape := mk 19934794 ([246184148,270714719,293187910,315004934] ++ List.replicate 39 0 ++ [27675072,58395207,85103126,104748180,120015636,133713736,144649281,153066689,158345807,0,0])
def s54 : Shape := mk 21817143 ([242022793,268001281,292531801,315004934] ++ List.replicate 39 0 ++ [9500861,41233384,69908294,95856778,115106746,129552381,141935843,152410580,158345807,0,0,0])
def s55 : Shape := mk 22473252 ([237770012,264496035,290474472,315004934] ++ List.replicate 40 0 ++ [23715282,53402580,81318055,106871453,125299600,138430597,150353251,158345807] ++ List.replicate 4 0)
def s56 : Shape := mk 24530581 ([231592048,262300583,289026555,315004934] ++ List.replicate 40 0 ++ [6170700,37941807,66869670,94390059,119121636,136235145,148905334,158345807] ++ List.replicate 5 0)
def s57 : Shape := mk 25978498 ([220558571,257570536,288279020,315004934] ++ List.replicate 41 0 ++ [21845142,52856814,81389591,108088159,131505098,148157799,158345807] ++ List.replicate 6 0)
def s58 : Shape := mk 26726033 ([208305638,247284594,284296508,315004934] ++ List.replicate 42 0 ++ [37507684,68124270,95835226,121219156,144175287,158345807] ++ List.replicate 7 0)
def s59 : Shape := mk 30708545 ([199022829,239014173,277993078,315004934] ++ List.replicate 42 0 ++ [18201176,56757652,86552417,112948735,137871857,158345807] ++ List.replicate 8 0)
def s60 : Shape := mk 37011975 ([193959641,236034794,276026087,315004934] ++ List.replicate 42 0 ++ [1471827,43754574,81489229,109969356,135904866,158345807] ++ List.replicate 9 0)
def s61 : Shape := mk 38978966 ([182923554,232938597,275013699,315004934] ++ List.replicate 43 0 ++ [28992216,70453142,106873159,134892478,158345807] ++ List.replicate 10 0)
def s62 : Shape := mk 39991354 ([169173584,222914898,272929890,315004934] ++ List.replicate 43 0 ++ [8573873,56703172,96849460,132808669,158345807] ++ List.replicate 11 0)
def s63 : Shape := mk 42075163 ([150839050,211248737,264990000,315004934] ++ List.replicate 44 0 ++ [38368638,85183299,124868779,158345807] ++ List.replicate 12 0)
def s64 : Shape := mk 50015053 ([139039588,200854093,261263729,315004934] ++ List.replicate 44 0 ++ [26569176,74788655,121142508,158345807] ++ List.replicate 13 0)
def s65 : Shape := mk 53741324 ([128083400,192780902,254595356,315004934] ++ List.replicate 44 0 ++ [15612988,66715464,114474135,158345807] ++ List.replicate 14 0)
def s66 : Shape := mk 60409697 ([119283463,188493087,253190538,315004934] ++ List.replicate 44 0 ++ [6813051,62427649,113069317,158345807] ++ List.replicate 15 0)
def s67 : Shape := mk 61814515 ([105509950,181097968,250307541,315004934] ++ List.replicate 45 0 ++ [55032530,110186320,158345807] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([89553801,170207452,245795419,315004934] ++ List.replicate 45 0 ++ [44142014,105674198,158345807] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([72793698,158763425,239417025,315004934] ++ List.replicate 45 0 ++ [32697987,99295804,158345807] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([58724798,148381716,234351392,315004934] ++ List.replicate 45 0 ++ [22316278,94230171,158345807] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([43969938,139378449,229035316,315004934] ++ List.replicate 45 0 ++ [13313011,88914095,158345807] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([26437188,129939665,225348125,315004934] ++ List.replicate 45 0 ++ [3874227,85226904,158345807] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([8356776,116094106,219596532,315004934] ++ List.replicate 46 0 ++ [79475311,158345807] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,103765287,211502566,315004934] ++ List.replicate 46 0 ++ [71381345,158345807] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,90672220,207267713,315004934] ++ List.replicate 46 0 ++ [67146492,158345807] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,69985957,198409499,315004934] ++ List.replicate 46 0 ++ [58288278,158345807] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,55688294,186581450,315004934] ++ List.replicate 46 0 ++ [46460229,158345807] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,40332109,184111836,315004934] ++ List.replicate 46 0 ++ [43990615,158345807] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,24758138,171225265,315004934] ++ List.replicate 46 0 ++ [31104044,158345807] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,13782160,168537865,315004934] ++ List.replicate 46 0 ++ [28416644,158345807] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,160249287,315004934] ++ List.replicate 46 0 ++ [20128066,158345807] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,154531428,315004934] ++ List.replicate 46 0 ++ [14410207,158345807] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,145659373,315004934] ++ List.replicate 46 0 ++ [5538152,158345807] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,133263783,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,126816822,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,123529769,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,0,116826670,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,0,95658501,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,0,80633659,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,0,72838184,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,0,56665478,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,0,48281911,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,0,35326034,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,8004151,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,3262912,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 67 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(315004934,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 67 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 67 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 67 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 67 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 67 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 67 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 67 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 67 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 67 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 67 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 67 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 67 base 68 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 67 base 68 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 67 base 68 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 67 base 68 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 67 base 68 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 67 base 68 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 67 base 68 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 67 base 68 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 67 base 68 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 67 base 68 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 67 base 68 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 67 base 68 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 67 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 67 base 68 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 67 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 67 base 68 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 67 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 67 base 68 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 67 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 67 base 68 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 67 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 67 base 68 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 67 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 67 base 68 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 67 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 67 base 68 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 67 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 67 base 68 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 67 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 67 base 68 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 67 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 67 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 67 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 67 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 67 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 67 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 67 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 67 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 67 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 67 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 67 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 67 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 67 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 67 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 67 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 67 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 67 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 67 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 67 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 67 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 67 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 67 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 67 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 67 base 1 dd1 xx1=true ∧ validChain [(315004934,0)] xx1=true :=
  linkRules 67 base ds1 dd2 xs1 xx2 [(315004934,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 67 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(315004934,0)] steps=true := both1.2
end R148

namespace R148
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 67 315004934 315005126 148 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 315005126-ones 315005126 (marked 315005126 steps base 148)=n} := ⟨227298024,by
  decide +kernel⟩
theorem exact_count : 315005126-ones 315005126 (marked 315005126 steps base 148)=227298024 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 315005126).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+148))).card=227298024 :=
  (counted_below 67 315004934 315005126 148 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R148

namespace PrimeFourthCover
theorem missed148 : missed 148=227298024 :=
  finish_residue (b:=315005126) (by decide) (by decide) values51 c51 R148.low
end PrimeFourthCover

namespace R149
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([352016028,352016561])
def s2 : Shape := mk 61 ([352014923,352016079,352016561])
def s3 : Shape := mk 119 ([352012095,352015032,352016137,352016561])
def s4 : Shape := mk 348 ([352008595,352012433,352015319,352016366,352016561])
def s5 : Shape := mk 543 ([352001329,352009128,352012915,352015743,352016561,177180822])
def s6 : Shape := mk 1166 ([351990721,352002485,352010233,352013962,352016561,157247194,177180822])
def s7 : Shape := mk 2947 ([351979423,351993658,352005371,352013061,352016561,135432998,157248975,177180822])
def s8 : Shape := mk 3848 ([351962939,351983261,351997445,352009100,352016561,112963594,135435680,157249876,177180822])
def s9 : Shape := mk 7809 ([351937871,351970738,351991009,352005135,352016561,88440822,112970237,135440542,157253837,177180822])
def s10 : Shape := mk 11774 ([351899156,351949635,351982451,352002664,352016561,62474098,88451430,112979064,135448468,157257802,177180822])
def s11 : Shape := mk 14245 ([351855710,351913391,351963819,351996577,352016561,35762310,62487177,88462728,112989461,135454904,157260273,177180822])
def s12 : Shape := mk 20332 ([351792079,351876032,351933662,351984032,352016561,5074097,35781476,62504562,88479212,113001984,135463462,157266360,177180822])
def s13 : Shape := mk 32877 ([351719074,351824946,351908848,351966420,352016561,0,5105808,35811406,62533591,88504280,113023087,135482094,157278905,177180822])
def s14 : Shape := mk 50489 ([351651237,351769553,351875374,351959218,352016561,0,0,5153350,35858047,62576271,88542995,113059331,135512251,157296517,177180822])
def s15 : Shape := mk 57691 ([351546636,351708918,351827183,351932946,352016561,0,0,0,5207193,35907929,62622188,88586441,113096690,135537065,157303719,177180822])
def s16 : Shape := mk 83963 ([351432856,351630589,351792820,351911027,352016561] ++ List.replicate 4 0 ++ [5283347,35980118,62691906,88650072,113147776,135570539,157329991,177180822])
def s17 : Shape := mk 105882 ([351277312,351538728,351736410,351898583,352016561] ++ List.replicate 5 0 ++ [5377455,36071755,62777456,88723077,113203169,135618730,157351910,177180822])
def s18 : Shape := mk 118326 ([351026766,351395628,351656993,351854617,352016561] ++ List.replicate 6 0 ++ [5481536,36169749,62862905,88790914,113263804,135653093,157364354,177180822])
def s19 : Shape := mk 162292 ([350755473,351189048,351557859,351819166,352016561] ++ List.replicate 7 0 ++ [5623496,36299164,62974708,88895515,113342133,135709503,157408320,177180822])
def s20 : Shape := mk 197743 ([350484254,350953206,351386730,351755483,352016561] ++ List.replicate 8 0 ++ [5788362,36446418,63114760,89009295,113433994,135788920,157443771,177180822])
def s21 : Shape := mk 261426 ([350199515,350745670,351214571,351648037,352016561] ++ List.replicate 9 0 ++ [5999299,36650153,63292223,89164839,113577094,135888054,157507454,177180822])
def s22 : Shape := mk 368872 ([349980228,350568377,351114481,351583324,352016561] ++ List.replicate 10 0 ++ [6310480,36935062,63555213,89415385,113783674,136059183,157614900,177180822])
def s23 : Shape := mk 433585 ([349734449,350413803,351001901,351547947,352016561] ++ List.replicate 11 0 ++ [6660102,37262765,63870472,89686678,114019516,136231342,157679613,177180822])
def s24 : Shape := mk 468962 ([349119475,350203401,350882704,351470744,352016561] ++ List.replicate 12 0 ++ [7023182,37613401,64177142,89957897,114227052,136331432,157714990,177180822])
def s25 : Shape := mk 546165 ([348438557,349665630,350749505,351428750,352016561] ++ List.replicate 13 0 ++ [7451021,37997274,64525564,90242636,114404345,136444012,157792193,177180822])
def s26 : Shape := mk 588159 ([347558902,349026706,350253728,351337545,352016561] ++ List.replicate 14 0 ++ [7876888,38387690,64852297,90461923,114558919,136563209,157834187,177180822])
def s27 : Shape := mk 679364 ([346682845,348238256,349706009,350932973,352016561] ++ List.replicate 15 0 ++ [8358509,38805628,65162789,90707702,114769321,136696408,157925392,177180822])
def s28 : Shape := mk 1083936 ([345713096,347766771,349322131,350789826,352016561] ++ List.replicate 16 0 ++ [9181019,39520692,65813140,91322676,115307092,137192185,158329964,177180822])
def s29 : Shape := mk 1227083 ([344773989,346940169,348993793,350549095,352016561] ++ List.replicate 17 0 ++ [10039230,40314190,66571261,92003594,115946016,137739904,158473111,177180822])
def s30 : Shape := mk 1467814 ([343710248,346241793,348407922,350461488,352016561] ++ List.replicate 18 0 ++ [11073459,41313042,67492910,92883249,116734466,138123782,158713842,177180822])
def s31 : Shape := mk 1555421 ([342324370,345265659,347797153,349963224,352016561] ++ List.replicate 19 0 ++ [12159918,42322298,68460172,93759306,117205951,138452120,158801449,177180822])
def s32 : Shape := mk 2053685 ([341137237,344378045,347319283,349850719,352016561] ++ List.replicate 20 0 ++ [13667438,43787824,69834493,94729055,118032553,139037991,159299713,177180822])
def s33 : Shape := mk 2166190 ([339571156,343303417,346544174,349485354,352016561] ++ List.replicate 21 0 ++ [15245469,45274650,70916747,95668162,118730929,139648760,159412218,177180822])
def s34 : Shape := mk 2531555 ([337825104,342102701,345834911,349075610,352016561] ++ List.replicate 22 0 ++ [17097660,46722269,72221219,96731903,119707063,140126630,159777583,177180822])
def s35 : Shape := mk 2941299 ([336294390,340766393,345043939,348776091,352016561] ++ List.replicate 23 0 ++ [18955023,48436485,73694704,98117781,120594677,140901739,160187327,177180822])
def s36 : Shape := mk 3240818 ([333989944,339535198,344007150,348284638,352016561] ++ List.replicate 24 0 ++ [20968758,50209489,75380101,99304914,121669305,141611002,160486846,177180822])
def s37 : Shape := mk 3732271 ([331941015,337722205,343267408,347739302,352016561] ++ List.replicate 25 0 ++ [23233215,52386339,77058687,100870995,122870021,142401974,160978299,177180822])
def s38 : Shape := mk 4277607 ([329943045,336218612,341999751,347544896,352016561] ++ List.replicate 26 0 ++ [25955401,54610261,79170104,102617047,124206329,143438763,161523635,177180822])
def s39 : Shape := mk 4472013 ([327880728,334415048,340690564,346471645,352016561] ++ List.replicate 27 0 ++ [28373729,56916084,81110562,104147761,125437524,144178505,161718041,177180822])
def s40 : Shape := mk 5545264 ([325167161,333425982,339960251,346235709,352016561] ++ List.replicate 28 0 ++ [31752803,59929793,83714527,106452207,127250517,145446162,162791292,177180822])
def s41 : Shape := mk 5781200 ([320644305,330948351,339207121,345741332,352016561] ++ List.replicate 28 0 ++ [522028,35002448,62769694,86254909,108501136,128754110,146755349,163027228,177180822])
def s42 : Shape := mk 6275577 ([315856391,326919872,337223867,345482579,352016561] ++ List.replicate 29 0 ++ [4266050,38336726,65804453,88798215,110499106,130557674,147485662,163521605,177180822])
def s43 : Shape := mk 6534330 ([310932144,322390711,333454141,343758078,352016561] ++ List.replicate 30 0 ++ [7859081,41630238,68606512,91054938,112561423,131546740,148238792,163780358,177180822])
def s44 : Shape := mk 8258831 ([306910577,319190965,330649481,341712853,352016561] ++ List.replicate 31 0 ++ [12877094,46156798,72587736,94841756,115274990,134024371,150222046,165504859,177180822])
def s45 : Shape := mk 10304056 ([303619597,317214623,329494960,340953418,352016561] ++ List.replicate 32 0 ++ [19448879,52183247,78419779,99600548,119797846,138052850,153991772,167550084,177180822])
def s46 : Shape := mk 11063491 ([300627244,314683078,328278053,340558332,352016561] ++ List.replicate 33 0 ++ [26234763,58774725,83938006,104882839,124585760,142582011,156796432,168309519,177180822])
def s47 : Shape := mk 11458577 ([295547796,312085811,326141594,339736511,352016561] ++ List.replicate 34 0 ++ [33221327,64688038,89615383,110065839,129510007,145781757,157950953,168704605,177180822])
def s48 : Shape := mk 12280398 ([289651234,307828184,324366148,338421873,352016561] ++ List.replicate 34 0 ++ [6522759,39956461,71187236,95620204,115811907,133531574,147758099,159167860,169526426,177180822])
def s49 : Shape := mk 13595036 ([283311476,303246260,321423159,337961065,352016561] ++ List.replicate 35 0 ++ [14572531,47770297,78506695,102680910,121148112,136822554,150289644,161304319,170841064,177180822])
def s50 : Shape := mk 14055844 ([275550177,297367310,317302043,335478884,352016561] ++ List.replicate 36 0 ++ [22847175,55550564,86028209,108477923,124899900,139814907,152886911,163079765,171301872,177180822])
def s51 : Shape := mk 16538025 ([269614950,292088192,313905274,333839949,352016561] ++ List.replicate 37 0 ++ [33109623,65554259,94307403,114711892,130374434,144894355,157144538,166022754,173784053,177180822])
def s52 : Shape := mk 18176960 ([263261329,287791900,310265091,332082115,352016561] ++ List.replicate 37 0 ++ [11295229,44752253,75472388,102180307,121825361,137092817,150790917,161726462,170143870,175422988,177180822])
def s53 : Shape := mk 19934794 ([257217625,283196113,307726633,330199766,352016561] ++ List.replicate 38 0 ++ [24695693,56428216,85103126,111051610,130301578,144747213,157130675,167605412,173540639,177180822,0])
def s54 : Shape := mk 21817143 ([252308735,279034758,305013195,329543657,352016561] ++ List.replicate 38 0 ++ [4437673,38254005,67941303,95856778,121410176,139838323,152969320,164891974,172884530,177180822,0,0])
def s55 : Shape := mk 22473252 ([244073442,274781977,301507949,327486328,352016561] ++ List.replicate 39 0 ++ [18652094,50423201,79351064,106871453,131603030,148716539,161386728,170827201,177180822,0,0,0])
def s56 : Shape := mk 24530581 ([231592048,268604013,299312497,326038411,352016561] ++ List.replicate 40 0 ++ [32878619,63890291,92423068,119121636,142538575,159191276,169379284,177180822] ++ List.replicate 4 0)
def s57 : Shape := mk 25978498 ([218591580,257570536,294582450,325290876,352016561] ++ List.replicate 40 0 ++ [8842064,47793626,78410212,106121168,131505098,154461229,168631749,177180822] ++ List.replicate 5 0)
def s58 : Shape := mk 26726033 ([205326259,245317603,284296508,321308364,352016561] ++ List.replicate 41 0 ++ [24504606,63061082,92855847,119252165,144175287,164649237,177180822] ++ List.replicate 6 0)
def s59 : Shape := mk 30708545 ([193959641,236034794,276026087,315004934,352016561] ++ List.replicate 41 0 ++ [1471827,43754574,81489229,109969356,135904866,158345807,177180822] ++ List.replicate 7 0)
def s60 : Shape := mk 37011975 ([180956563,230971606,273046708,313037943,352016561] ++ List.replicate 42 0 ++ [27025225,68486151,104906168,132925487,156378816,177180822] ++ List.replicate 8 0)
def s61 : Shape := mk 38978966 ([166194205,219935519,269950511,312025555,352016561] ++ List.replicate 42 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822] ++ List.replicate 9 0)
def s62 : Shape := mk 39991354 ([145775862,206185549,259926812,309941746,352016561] ++ List.replicate 43 0 ++ [33305450,80120111,119805591,153282619,177180822] ++ List.replicate 10 0)
def s63 : Shape := mk 42075163 ([126036510,187851015,248260651,302001856,352016561] ++ List.replicate 43 0 ++ [13566098,61785577,108139430,145342729,177180822] ++ List.replicate 11 0)
def s64 : Shape := mk 50015053 ([111354051,176051553,237866007,298275585,352016561] ++ List.replicate 44 0 ++ [49986115,97744786,141616458,177180822] ++ List.replicate 12 0)
def s65 : Shape := mk 53741324 ([95885741,165095365,229792816,291607212,352016561] ++ List.replicate 44 0 ++ [39029927,89671595,134948085,177180822] ++ List.replicate 13 0)
def s66 : Shape := mk 60409697 ([80707410,156295428,225505001,290202394,352016561] ++ List.replicate 44 0 ++ [30229990,85383780,133543267,177180822] ++ List.replicate 14 0)
def s67 : Shape := mk 61814515 ([61868264,142521915,218109882,287319397,352016561] ++ List.replicate 44 0 ++ [16456477,77988661,130660270,177180822] ++ List.replicate 15 0)
def s68 : Shape := mk 64697512 ([40596039,126565766,207219366,282807275,352016561] ++ List.replicate 44 0 ++ [500328,67098145,126148148,177180822] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([20148745,109805663,195775339,276428881,352016561] ++ List.replicate 45 0 ++ [55654118,119769754,177180822] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([328252,95736763,185393630,271363248,352016561] ++ List.replicate 45 0 ++ [45272409,114704121,177180822] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([0,80981903,176390363,266047172,352016561] ++ List.replicate 45 0 ++ [36269142,109388045,177180822] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([0,63449153,166951579,262359981,352016561] ++ List.replicate 45 0 ++ [26830358,105700854,177180822] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([0,45368741,153106020,256608388,352016561] ++ List.replicate 45 0 ++ [12984799,99949261,177180822] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,24181708,140777201,248514422,352016561] ++ List.replicate 45 0 ++ [655980,91855295,177180822] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,0,127684134,244279569,352016561] ++ List.replicate 46 0 ++ [87620442,177180822] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,0,106997871,235421355,352016561] ++ List.replicate 46 0 ++ [78762228,177180822] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,0,92700208,223593306,352016561] ++ List.replicate 46 0 ++ [66934179,177180822] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,0,77344023,221123692,352016561] ++ List.replicate 46 0 ++ [64464565,177180822] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,0,61770052,208237121,352016561] ++ List.replicate 46 0 ++ [51577994,177180822] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,0,50794074,205549721,352016561] ++ List.replicate 46 0 ++ [48890594,177180822] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,36787637,197261143,352016561] ++ List.replicate 46 0 ++ [40602016,177180822] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,22197723,191543284,352016561] ++ List.replicate 46 0 ++ [34884157,177180822] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,930078,182671229,352016561] ++ List.replicate 46 0 ++ [26012102,177180822] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,0,170275639,352016561] ++ List.replicate 46 0 ++ [13616512,177180822] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,0,163828678,352016561] ++ List.replicate 46 0 ++ [7169551,177180822] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,0,160541625,352016561] ++ List.replicate 46 0 ++ [3882498,177180822] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,0,0,153838526,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,0,0,132670357,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,0,0,117645515,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,0,0,109850040,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,0,0,93677334,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,0,0,85293767,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,0,0,72337890,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,0,45016007,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,0,40274768,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 68 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(352016561,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 68 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 68 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 68 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 68 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 68 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 68 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 68 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 68 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 68 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 68 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 68 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 68 base 69 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 68 base 69 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 68 base 69 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 68 base 69 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 68 base 69 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 68 base 69 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 68 base 69 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 68 base 69 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 68 base 69 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 68 base 69 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 68 base 69 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 68 base 69 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 68 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 68 base 69 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 68 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 68 base 69 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 68 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 68 base 69 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 68 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 68 base 69 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 68 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 68 base 69 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 68 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 68 base 69 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 68 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 68 base 69 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 68 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 68 base 69 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 68 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 68 base 69 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 68 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 68 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 68 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 68 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 68 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 68 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 68 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 68 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 68 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 68 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 68 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 68 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 68 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 68 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 68 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 68 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 68 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 68 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 68 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 68 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 68 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 68 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 68 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 68 base 1 dd1 xx1=true ∧ validChain [(352016561,0)] xx1=true :=
  linkRules 68 base ds1 dd2 xs1 xx2 [(352016561,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 68 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(352016561,0)] steps=true := both1.2
end R149

namespace R149
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 68 352016561 352017101 149 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 352017101-ones 352017101 (marked 352017101 steps base 149)=n} := ⟨249169768,by
  rw [←fastMarked_eq]
  decide +kernel⟩
theorem exact_count : 352017101-ones 352017101 (marked 352017101 steps base 149)=249169768 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 352017101).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card=249169768 :=
  (counted_below 68 352016561 352017101 149 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R149

namespace PrimeFourthCover
theorem missed149 : missed 149=249169768 :=
  finish_residue (b:=352017101) (by decide) (by decide) values52 c52 R149.low
end PrimeFourthCover

namespace R150
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([390993828,390994984])
def s2 : Shape := mk 61 ([390990942,390993879,390994984])
def s3 : Shape := mk 119 ([390987213,390991051,390993937,390994984])
def s4 : Shape := mk 348 ([390979752,390987551,390991338,390994166,390994984])
def s5 : Shape := mk 543 ([390968521,390980285,390988033,390991762,390994361,390994984])
def s6 : Shape := mk 1166 ([390955442,390969677,390981390,390989080,390992580,390994984,196224994])
def s7 : Shape := mk 2947 ([390938057,390958379,390972563,390984218,390991679,390994984,174410798,196224994])
def s8 : Shape := mk 3848 ([390909028,390941895,390962166,390976292,390987718,390994984,151941394,174411699,196224994])
def s9 : Shape := mk 7809 ([390866348,390916827,390949643,390969856,390983753,390994984,127418622,151946256,174415660,196224994])
def s10 : Shape := mk 11774 ([390820431,390878112,390928540,390961298,390981282,390994984,101451898,127427449,151954182,174419625,196224994])
def s11 : Shape := mk 14245 ([390750713,390834666,390892296,390942666,390975195,390994984,74740110,101463196,127437846,151960618,174422096,196224994])
def s12 : Shape := mk 20332 ([390665163,390771035,390854937,390912509,390962650,390994984,44051897,74757495,101479680,127450369,151969176,174428183,196224994])
def s13 : Shape := mk 32877 ([390579714,390698030,390803851,390887695,390945038,390994984,7072799,44081827,74786524,101504748,127471472,151987808,174440728,196224994])
def s14 : Shape := mk 50489 ([390467911,390630193,390748458,390854221,390937836,390994984,0,7120341,44128468,74829204,101543463,127507716,152017965,174458340,196224994])
def s15 : Shape := mk 57691 ([390327859,390525592,390687823,390806030,390911564,390994984,0,0,7174184,44178350,74875121,101586909,127545075,152042779,174465542,196224994])
def s16 : Shape := mk 83963 ([390150396,390411812,390609494,390771667,390889645,390994984,0,0,0,7250338,44250539,74944839,101650540,127596161,152076253,174491814,196224994])
def s17 : Shape := mk 105882 ([389887406,390256268,390517633,390715257,390877201,390994984] ++ List.replicate 4 0 ++ [7344446,44342176,75030389,101723545,127651554,152124444,174513733,196224994])
def s18 : Shape := mk 118326 ([389572147,390005722,390374533,390635840,390833235,390994984] ++ List.replicate 5 0 ++ [7448527,44440170,75115838,101791382,127712189,152158807,174526177,196224994])
def s19 : Shape := mk 162292 ([389265477,389734429,390167953,390536706,390797784,390994984] ++ List.replicate 6 0 ++ [7590487,44569585,75227641,101895983,127790518,152215217,174570143,196224994])
def s20 : Shape := mk 197743 ([388917055,389463210,389932111,390365577,390734101,390994984] ++ List.replicate 7 0 ++ [7755353,44716839,75367693,102009763,127882379,152294634,174605594,196224994])
def s21 : Shape := mk 261426 ([388590322,389178471,389724575,390193418,390626655,390994984] ++ List.replicate 8 0 ++ [7966290,44920574,75545156,102165307,128025479,152393768,174669277,196224994])
def s22 : Shape := mk 368872 ([388279830,388959184,389547282,390093328,390561942,390994984] ++ List.replicate 9 0 ++ [8277471,45205483,75808146,102415853,128232059,152564897,174776723,196224994])
def s23 : Shape := mk 433585 ([387629479,388713405,389392708,389980748,390526565,390994984] ++ List.replicate 10 0 ++ [8627093,45533186,76123405,102687146,128467901,152737056,174841436,196224994])
def s24 : Shape := mk 468962 ([386871358,388098431,389182306,389861551,390449362,390994984] ++ List.replicate 11 0 ++ [8990173,45883822,76430075,102958365,128675437,152837146,174876813,196224994])
def s25 : Shape := mk 546165 ([385949709,387417513,388644535,389728352,390407368,390994984] ++ List.replicate 12 0 ++ [9418012,46267695,76778497,103243104,128852730,152949726,174954016,196224994])
def s26 : Shape := mk 588159 ([384982447,386537858,388005611,389232575,390316163,390994984] ++ List.replicate 13 0 ++ [9843879,46658111,77105230,103462391,129007304,153068923,174996010,196224994])
def s27 : Shape := mk 679364 ([383608126,385661801,387217161,388684856,389911591,390994984] ++ List.replicate 14 0 ++ [10325500,47076049,77415722,103708170,129217706,153202122,175087215,196224994])
def s28 : Shape := mk 1083936 ([382525872,384692052,386745676,388300978,389768444,390994984] ++ List.replicate 15 0 ++ [11148010,47791113,78066073,104323144,129755477,153697899,175491787,196224994])
def s29 : Shape := mk 1227083 ([381221400,383752945,385919074,387972640,389527713,390994984] ++ List.replicate 16 0 ++ [12006221,48584611,78824194,105004062,130394401,154245618,175634934,196224994])
def s30 : Shape := mk 1467814 ([379747915,382689204,385220698,387386769,389440106,390994984] ++ List.replicate 17 0 ++ [13040450,49583463,79745843,105883717,131182851,154629496,175875665,196224994])
def s31 : Shape := mk 1555421 ([378062518,381303326,384244564,386776000,388941842,390994984] ++ List.replicate 18 0 ++ [14126909,50592719,80713105,106759774,131654336,154957834,175963272,196224994])
def s32 : Shape := mk 2053685 ([376383932,380116193,383356950,386298130,388829337,390994984] ++ List.replicate 19 0 ++ [15634429,52058245,82087426,107729523,132480938,155543705,176461536,196224994])
def s33 : Shape := mk 2166190 ([374272515,378550112,382282322,385523021,388463972,390994984] ++ List.replicate 20 0 ++ [17212460,53545071,83169680,108668630,133179314,156154474,176574041,196224994])
def s34 : Shape := mk 2531555 ([372332057,376804060,381081606,384813758,388054228,390994984] ++ List.replicate 21 0 ++ [19064651,54992690,84474152,109732371,134155448,156632344,176939406,196224994])
def s35 : Shape := mk 2941299 ([369728092,375273346,379745298,384022786,387754709,390994984] ++ List.replicate 22 0 ++ [20922014,56706906,85947637,111118249,135043062,157407453,177349150,196224994])
def s36 : Shape := mk 3240818 ([367187710,372968900,378514103,382985997,387263256,390994984] ++ List.replicate 23 0 ++ [22935749,58479910,87633034,112305382,136117690,158116716,177648669,196224994])
def s37 : Shape := mk 3732271 ([364644404,370919971,376701110,382246255,386717920,390994984] ++ List.replicate 24 0 ++ [25200206,60656760,89311620,113871463,137318406,158907688,178140122,196224994])
def s38 : Shape := mk 4277607 ([362387681,368922001,375197517,380978598,386523514,390994984] ++ List.replicate 25 0 ++ [27922392,62880682,91423037,115617515,138654714,159944477,178685458,196224994])
def s39 : Shape := mk 4472013 ([358600863,366859684,373393953,379669411,385450263,390994984] ++ List.replicate 26 0 ++ [30340720,65186505,93363495,117148229,139885909,160684219,178879864,196224994])
def s40 : Shape := mk 5545264 ([353842071,364146117,372404887,378939098,385214327,390994984] ++ List.replicate 27 0 ++ [33719794,68200214,95967460,119452675,141698902,161951876,179953115,196224994])
def s41 : Shape := mk 5781200 ([348559780,359623261,369927256,378185968,384719950,390994984] ++ List.replicate 27 0 ++ [522028,36969439,71040115,98507842,121501604,143202495,163261063,180189051,196224994])
def s42 : Shape := mk 6275577 ([343376780,354835347,365898777,376202714,384461197,390994984] ++ List.replicate 28 0 ++ [4266050,40303717,74074874,101051148,123499574,145006059,163991376,180683428,196224994])
def s43 : Shape := mk 6534330 ([337630712,349911100,361369616,372432988,382736696,390994984] ++ List.replicate 29 0 ++ [7859081,43597229,76876933,103307871,125561891,145995125,164744506,180942181,196224994])
def s44 : Shape := mk 8258831 ([332294507,345889533,358169870,369628328,380691471,390994984] ++ List.replicate 30 0 ++ [12877094,48123789,80858157,107094689,128275458,148472756,166727760,182666682,196224994])
def s45 : Shape := mk 10304056 ([328542719,342598553,356193528,368473807,379932036,390994984] ++ List.replicate 31 0 ++ [19448879,54150238,86690200,111853481,132798314,152501235,170497486,184711907,196224994])
def s46 : Shape := mk 11063491 ([323068185,339606200,353661983,367256900,379536950,390994984] ++ List.replicate 32 0 ++ [26234763,60741716,92208427,117135772,137586228,157030396,173302146,185471342,196224994])
def s47 : Shape := mk 11458577 ([316349802,334526752,351064716,365120441,378715129,390994984] ++ List.replicate 33 0 ++ [33221327,66655029,97885804,122318772,142510475,160230142,174456667,185866428,196224994])
def s48 : Shape := mk 12280398 ([308695406,328630190,346807089,363344995,377400491,390994984] ++ List.replicate 33 0 ++ [5510371,39956461,73154227,103890625,128064840,146532042,162206484,175673574,186688249,196224994])
def s49 : Shape := mk 13595036 ([300473299,322290432,342225165,360402006,376939683,390994984] ++ List.replicate 34 0 ++ [13560143,47770297,80473686,110951331,133401045,149823022,164738029,177810033,188002887,196224994])
def s50 : Shape := mk 14055844 ([292055891,314529133,336346215,356280890,374457502,390994984] ++ List.replicate 35 0 ++ [21834787,55550564,87995200,116748344,137152833,152815375,167335296,179585479,188463695,196224994])
def s51 : Shape := mk 16538025 ([284063335,308593906,331067097,352884121,372818567,390994984] ++ List.replicate 36 0 ++ [32097235,65554259,96274394,122982313,142627367,157894823,171592923,182528468,190945876,196224994])
def s52 : Shape := mk 18176960 ([276261797,302240285,326770805,349243938,371060733,390994984] ++ List.replicate 36 0 ++ [8199032,43739865,75472388,104147298,130095782,149345750,163791385,176174847,186649584,192584811,196224994])
def s53 : Shape := mk 19934794 ([269470558,296196581,322175018,346705480,369178384,390994984] ++ List.replicate 37 0 ++ [21599496,55415828,85103126,113018601,138571999,157000146,170131143,182053797,190046353,194342645,196224994])
def s54 : Shape := mk 21817143 ([260579156,291287691,318013663,343992042,368522275,390994984] ++ List.replicate 38 0 ++ [35157808,66928915,95856778,123377167,148108744,165222253,177892442,187332915,193686536,196224994,0])
def s55 : Shape := mk 22473252 ([246040433,283052398,313760882,340486796,366464946,390994984] ++ List.replicate 38 0 ++ [7616007,47327004,78338676,106871453,133570021,156986960,173639661,183827669,191629207,196224994,0,0])
def s56 : Shape := mk 24530581 ([231592048,270571004,307582918,338291344,365017029,390994984] ++ List.replicate 39 0 ++ [21842532,60794094,91410680,119121636,144505566,167461697,181632217,190181290,196224994,0,0,0])
def s57 : Shape := mk 25978498 ([217579192,257570536,296549441,333561297,364269494,390994984] ++ List.replicate 40 0 ++ [36757539,75314015,105108780,131505098,156428220,176902170,189433755,196224994] ++ List.replicate 4 0)
def s58 : Shape := mk 26726033 ([202230062,244305215,284296508,323275355,360286982,390994984] ++ List.replicate 40 0 ++ [9742248,52024995,89759650,118239777,144175287,166616228,185451243,196224994] ++ List.replicate 5 0)
def s59 : Shape := mk 30708545 ([182923554,232938597,275013699,315004934,353983552,390994984] ++ List.replicate 41 0 ++ [28992216,70453142,106873159,134892478,158345807,179147813,196224994] ++ List.replicate 6 0)
def s60 : Shape := mk 37011975 ([166194205,219935519,269950511,312025555,352016561,390994984] ++ List.replicate 41 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822,196224994] ++ List.replicate 7 0)
def s61 : Shape := mk 38978966 ([144763474,205173161,258914424,308929358,351004173,390994984] ++ List.replicate 42 0 ++ [32293062,79107723,118793203,152270231,176168434,196224994] ++ List.replicate 8 0)
def s62 : Shape := mk 39991354 ([122940313,184754818,245164454,298905659,348920364,390994984] ++ List.replicate 42 0 ++ [10469901,58689380,105043233,142246532,174084625,196224994] ++ List.replicate 9 0)
def s63 : Shape := mk 42075163 ([100317964,165015466,226829920,287239498,340980474,390994984] ++ List.replicate 43 0 ++ [38950028,86708699,130580371,166144735,196224994] ++ List.replicate 10 0)
def s64 : Shape := mk 50015053 ([81123383,150333007,215030458,276844854,337254203,390994984] ++ List.replicate 43 0 ++ [24267569,74909237,120185727,162418464,196224994] ++ List.replicate 11 0)
def s65 : Shape := mk 53741324 ([59276679,134864697,204074270,268771663,330585830,390994984] ++ List.replicate 43 0 ++ [8799259,63953049,112112536,155750091,196224994] ++ List.replicate 12 0)
def s66 : Shape := mk 60409697 ([39032715,119686366,195274333,264483848,329181012,390994984] ++ List.replicate 44 0 ++ [55153112,107824721,154345273,196224994] ++ List.replicate 13 0)
def s67 : Shape := mk 61814515 ([14877493,100847220,181500820,257088729,326298015,390994984] ++ List.replicate 44 0 ++ [41379599,100429602,151462276,196224994] ++ List.replicate 14 0)
def s68 : Shape := mk 64697512 ([0,79574995,165544671,246198213,321785893,390994984] ++ List.replicate 44 0 ++ [25423450,89539086,146950154,196224994] ++ List.replicate 15 0)
def s69 : Shape := mk 69209634 ([0,59127701,148784568,234754186,315407499,390994984] ++ List.replicate 44 0 ++ [8663347,78095059,140571760,196224994] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([0,39307208,134715668,224372477,310341866,390994984] ++ List.replicate 45 0 ++ [67713350,135506127,196224994] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([0,16458382,119960808,215369210,305025790,390994984] ++ List.replicate 45 0 ++ [58710083,130190051,196224994] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([0,0,102428058,205930426,301338599,390994984] ++ List.replicate 45 0 ++ [49271299,126502860,196224994] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([0,0,84347646,192084867,295587006,390994984] ++ List.replicate 45 0 ++ [35425740,120751267,196224994] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,0,63160613,179756048,287493040,390994984] ++ List.replicate 45 0 ++ [23096921,112657301,196224994] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,0,38239497,166662981,283258187,390994984] ++ List.replicate 45 0 ++ [10003854,108422448,196224994] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,0,15083620,145976718,274399973,390994984] ++ List.replicate 46 0 ++ [99564234,196224994] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,0,0,131679055,262571924,390994984] ++ List.replicate 46 0 ++ [87736185,196224994] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,0,0,116322870,260102310,390994984] ++ List.replicate 46 0 ++ [85266571,196224994] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,0,0,100748899,247215739,390994984] ++ List.replicate 46 0 ++ [72380000,196224994] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,0,0,89772921,244528339,390994984] ++ List.replicate 46 0 ++ [69692600,196224994] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,0,75766484,236239761,390994984] ++ List.replicate 46 0 ++ [61404022,196224994] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,0,61176570,230521902,390994984] ++ List.replicate 46 0 ++ [55686163,196224994] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,0,39908925,221649847,390994984] ++ List.replicate 46 0 ++ [46814108,196224994] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,0,21066374,209254257,390994984] ++ List.replicate 46 0 ++ [34418518,196224994] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,0,11332360,202807296,390994984] ++ List.replicate 46 0 ++ [27971557,196224994] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,0,1342208,199520243,390994984] ++ List.replicate 46 0 ++ [24684504,196224994] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 (List.replicate 4 0 ++ [192817144,390994984] ++ List.replicate 46 0 ++ [17981405,196224994] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 (List.replicate 4 0 ++ [171648975,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 (List.replicate 4 0 ++ [156624133,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 (List.replicate 4 0 ++ [148828658,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 (List.replicate 4 0 ++ [132655952,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 (List.replicate 4 0 ++ [124272385,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 (List.replicate 4 0 ++ [111316508,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 (List.replicate 4 0 ++ [83994625,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 (List.replicate 4 0 ++ [79253386,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 4 0 ++ [34069828,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 4 0 ++ [17970420,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 69 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(390994984,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 69 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 69 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 69 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 69 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 69 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 69 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 69 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 69 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 69 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 69 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 69 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 69 base 70 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 69 base 70 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 69 base 70 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 69 base 70 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 69 base 70 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 69 base 70 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 69 base 70 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 69 base 70 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 69 base 70 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 69 base 70 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 69 base 70 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 69 base 70 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 69 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 69 base 70 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 69 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 69 base 70 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 69 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 69 base 70 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 69 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 69 base 70 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 69 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 69 base 70 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 69 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 69 base 70 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 69 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 69 base 70 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 69 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 69 base 70 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 69 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 69 base 70 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 69 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 69 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 69 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 69 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 69 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 69 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 69 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 69 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 69 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 69 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 69 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 69 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 69 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 69 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 69 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 69 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 69 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 69 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 69 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 69 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 69 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 69 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 69 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 69 base 1 dd1 xx1=true ∧ validChain [(390994984,0)] xx1=true :=
  linkRules 69 base ds1 dd2 xs1 xx2 [(390994984,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 69 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(390994984,0)] steps=true := both1.2
end R150

namespace R150
open PrimeFourthWindows PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem wanted : ready 69 390994984 390996067 150 base steps=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def tally : {n : ℕ // 390996067-ones 390996067 (marked 390996067 steps base 150)=n} := ⟨247855669,by
  rw [←fastMarked_eq]
  decide +kernel⟩
theorem exact_count : 390996067-ones 390996067 (marked 390996067 steps base 150)=247855669 := tally.property
open scoped Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem low : ((range 390996067).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card=247855669 :=
  (counted_below 69 390994984 390996067 150 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R150

namespace PrimeFourthCover
theorem missed150 : missed 150=247855669 :=
  finish_residue (b:=390996067) (by decide) (by decide) values53 c53 R150.low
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

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H2
  simp only [scalar,missed148,missed149,missed150]
