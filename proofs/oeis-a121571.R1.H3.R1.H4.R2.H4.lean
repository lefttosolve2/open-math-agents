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

namespace R152
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([395068603,395072441])
def s2 : Shape := mk 61 ([395060855,395068654,395072441])
def s3 : Shape := mk 119 ([395049200,395060964,395068712,395072441])
def s4 : Shape := mk 348 ([395035303,395049538,395061251,395068941,395072441])
def s5 : Shape := mk 543 ([395015514,395035836,395050020,395061675,395069136,395072441])
def s6 : Shape := mk 1166 ([394983803,395016670,395036941,395051067,395062493,395069759,395072441])
def s7 : Shape := mk 2947 ([394936261,394986740,395019556,395039769,395053666,395064897,395071540,395072441])
def s8 : Shape := mk 3848 ([394882418,394940099,394990527,395023285,395043269,395056971,395067579,395072441,156016169])
def s9 : Shape := mk 7809 ([394806264,394890217,394947847,394998217,395030746,395050535,395063614,395072441,131493397,156016169])
def s10 : Shape := mk 11774 ([394712156,394818028,394901930,394959502,395009643,395041977,395061143,395072441,105526673,131497362,156016169])
def s11 : Shape := mk 14245 ([394608075,394726391,394832212,394916056,394973399,395023345,395055056,395072441,78814885,105533109,131499833,156016169])
def s12 : Shape := mk 20332 ([394466115,394628397,394746662,394852425,394936040,394993188,395042511,395072441,48126672,78827408,105541667,131505920,156016169])
def s13 : Shape := mk 32877 ([394301249,394498982,394661213,394779420,394884954,394968374,395024899,395072441,11147574,48151740,78848511,105560299,131518465,156016169])
def s14 : Shape := mk 50489 ([394090312,394351728,394549410,394711583,394829561,394934900,395017697,395072441,0,11190254,48190455,78884755,105590456,131536077,156016169])
def s15 : Shape := mk 57691 ([393779131,394147993,394409358,394606982,394768926,394886709,394991425,395072441,0,0,11236171,48233901,78922114,105615270,131543279,156016169])
def s16 : Shape := mk 83963 ([393429509,393863084,394231895,394493202,394690597,394852346,394969506,395072441,0,0,0,11305889,48297532,78973200,105648744,131569551,156016169])
def s17 : Shape := mk 105882 ([393066429,393535381,393968905,394337658,394598736,394795936,394957062,395072441] ++ List.replicate 4 0 ++ [11391439,48370537,79028593,105696935,131591470,156016169])
def s18 : Shape := mk 118326 ([392638590,393184745,393653646,394087112,394455636,394716519,394913096,395072441] ++ List.replicate 5 0 ++ [11476888,48438374,79089228,105731298,131603914,156016169])
def s19 : Shape := mk 162292 ([392212723,392800872,393346976,393815819,394249056,394617385,394877645,395072441] ++ List.replicate 6 0 ++ [11588691,48542975,79167557,105787708,131647880,156016169])
def s20 : Shape := mk 197743 ([391731102,392410456,392998554,393544600,394013214,394446256,394813962,395072441] ++ List.replicate 7 0 ++ [11728743,48656755,79259418,105867125,131683331,156016169])
def s21 : Shape := mk 261426 ([390908592,391992518,392671821,393259861,393805678,394274097,394706516,395072441] ++ List.replicate 8 0 ++ [11906206,48812299,79402518,105966259,131747014,156016169])
def s22 : Shape := mk 368872 ([390050381,391277454,392361329,393040574,393628385,394174007,394641803,395072441] ++ List.replicate 9 0 ++ [12169196,49062845,79609098,106137388,131854460,156016169])
def s23 : Shape := mk 433585 ([389016152,390483956,391710978,392794795,393473811,394061427,394606426,395072441] ++ List.replicate 10 0 ++ [12484455,49334138,79844940,106309547,131919173,156016169])
def s24 : Shape := mk 468962 ([387929693,389485104,390952857,392179821,393263409,393942230,394529223,395072441] ++ List.replicate 11 0 ++ [12791125,49605357,80052476,106409637,131954550,156016169])
def s25 : Shape := mk 546165 ([386422173,388475848,390031208,391498903,392725638,393809031,394487229,395072441] ++ List.replicate 12 0 ++ [13139547,49890096,80229769,106522217,132031753,156016169])
def s26 : Shape := mk 588159 ([384844142,387010322,389063946,390619248,392086714,393313254,394396024,395072441] ++ List.replicate 13 0 ++ [13466280,50109383,80384343,106641414,132073747,156016169])
def s27 : Shape := mk 679364 ([382991951,385523496,387689625,389743191,391298264,392765535,393991452,395072441] ++ List.replicate 14 0 ++ [13776772,50355162,80594745,106774613,132164952,156016169])
def s28 : Shape := mk 1083936 ([381134588,384075877,386607371,388773442,390826779,392381657,393848305,395072441] ++ List.replicate 15 0 ++ [14427123,50970136,81132516,107270390,132569524,156016169])
def s29 : Shape := mk 1227083 ([379120853,382361661,385302899,387834335,390000177,392053319,393607574,395072441] ++ List.replicate 16 0 ++ [15185244,51651054,81771440,107818109,132712671,156016169])
def s30 : Shape := mk 1467814 ([376856396,380588657,383829414,386770594,389301801,391467448,393519967,395072441] ++ List.replicate 17 0 ++ [16106893,52530709,82559890,108201987,132953402,156016169])
def s31 : Shape := mk 1555421 ([374134210,378411807,382144017,385384716,388325667,390856679,393021703,395072441] ++ List.replicate 18 0 ++ [17074155,53406766,83031375,108530325,133041009,156016169])
def s32 : Shape := mk 2053685 ([371715882,376187885,380465431,384197583,387438053,390378809,392909198,395072441] ++ List.replicate 19 0 ++ [18448476,54376515,83857977,109116196,133539273,156016169])
def s33 : Shape := mk 2166190 ([368336808,373882062,378354014,382631502,386363425,389603700,392543833,395072441] ++ List.replicate 20 0 ++ [19530730,55315622,84556353,109726965,133651778,156016169])
def s34 : Shape := mk 2531555 ([365087163,370868353,376413556,380885450,385162709,388894437,392134089,395072441] ++ List.replicate 21 0 ++ [20835202,56379363,85532487,110204835,134017143,156016169])
def s35 : Shape := mk 2941299 ([361752885,368028452,373809591,379354736,383826401,388103465,391834570,395072441] ++ List.replicate 22 0 ++ [22308687,57765241,86420101,110979944,134426887,156016169])
def s36 : Shape := mk 3240818 ([358459373,364993693,371269209,377050290,382595206,387066676,391343117,395072441] ++ List.replicate 23 0 ++ [23994084,58952374,87494729,111689207,134726406,156016169])
def s37 : Shape := mk 3732271 ([353932813,362191634,368725903,375001361,380782213,386326934,390797781,395072441] ++ List.replicate 24 0 ++ [25672670,60518455,88695445,112480179,135217859,156016169])
def s38 : Shape := mk 4277607 ([347906364,358210410,366469180,373003391,379278620,385059277,390603375,395072441] ++ List.replicate 25 0 ++ [27784087,62264507,90031753,113516968,135763195,156016169])
def s39 : Shape := mk 4472013 ([341314886,352378367,362682362,370941074,377475056,383750090,389530124,395072441] ++ List.replicate 26 0 ++ [29724545,63795221,91262948,114256710,135957601,156016169])
def s40 : Shape := mk 5545264 ([335401573,346860140,357923570,368227507,376485990,383019777,389294188,395072441] ++ List.replicate 27 0 ++ [32328510,66099667,93075941,115524367,137030852,156016169])
def s41 : Shape := mk 5781200 ([328902375,341182763,352641279,363704651,374008359,382266647,388799811,395072441] ++ List.replicate 28 0 ++ [34868892,68148596,94579534,116833554,137266788,156016169])
def s42 : Shape := mk 6275577 ([321582916,335177942,347458279,358916737,369979880,380283393,388541058,395072441] ++ List.replicate 28 0 ++ [2165503,37412198,70146566,96383098,117563867,137761165,156016169])
def s43 : Shape := mk 6534330 ([314061402,328117236,341712211,353992490,365450719,376513667,386816557,395072441] ++ List.replicate 29 0 ++ [4967562,39668921,72208883,97372164,118316997,138019918,156016169])
def s44 : Shape := mk 8258831 ([305782208,322320223,336376006,349970923,362250973,373709007,384771332,395072441] ++ List.replicate 30 0 ++ [8948786,43455739,74922450,99849795,120300251,139744419,156016169])
def s45 : Shape := mk 10304056 ([297909304,316086254,332624218,346679943,360274631,372554486,384011897,395072441] ++ List.replicate 31 0 ++ [14780829,48214531,79445306,103878274,124069977,141789644,156016169])
def s46 : Shape := mk 11063491 ([289038001,308972785,327149684,343687590,357743086,371337579,383616811,395072441] ++ List.replicate 32 0 ++ [20299056,53496822,84233220,108407435,126874637,142549079,156016169])
def s47 : Shape := mk 11458577 ([278679435,300496568,320431301,338608142,355145819,369201120,382794990,395072441] ++ List.replicate 33 0 ++ [25976433,58679822,89157467,111607181,128029158,142944165,156016169])
def s48 : Shape := mk 12280398 ([268486581,290959823,312776905,332711580,350888192,367425674,381480352,395072441] ++ List.replicate 34 0 ++ [31981254,64425890,93179034,113583523,129246065,143765986,156016169])
def s49 : Shape := mk 13595036 ([257551036,282081607,304554798,326371822,346306268,364482685,381019544,395072441] ++ List.replicate 34 0 ++ [5584936,39041960,69762095,96470014,116115068,131382524,145080624,156016169])
def s50 : Shape := mk 14055844 ([245628382,271606870,296137390,318610523,340427318,360361569,378537363,395072441] ++ List.replicate 35 0 ++ [13106450,44838973,73513883,99462367,118712335,133157970,145541432,156016169])
def s51 : Shape := mk 16538025 ([235440374,262166397,288144834,312675296,335148200,356964800,376898428,395072441] ++ List.replicate 36 0 ++ [21385644,51072942,78988417,104541815,122969962,136100959,148023613,156016169])
def s52 : Shape := mk 18176960 ([222908789,253617324,280343296,306321675,330851908,353324617,375140594,395072441] ++ List.replicate 37 0 ++ [29258548,58186411,85706800,110438377,127551886,140222075,149662548,156016169])
def s53 : Shape := mk 19934794 ([205831608,242843573,273552057,300277971,326256121,350786159,373258245,395072441] ++ List.replicate 37 0 ++ [7118179,38129851,66662628,93361196,116778135,133430836,143618844,151420382,156016169])
def s54 : Shape := mk 21817143 ([188669785,227648741,264660655,295369081,322094766,348072721,372602136,395072441] ++ List.replicate 38 0 ++ [17871831,48488417,76199373,101583303,124539434,138709954,147259027,153302731,156016169])
def s55 : Shape := mk 22473252 ([171151683,211143027,250121932,287133788,317841985,344567475,370544807,395072441] ++ List.replicate 39 0 ++ [28886506,58681271,85077589,110000711,130474661,143006246,149797485,153958840,156016169])
def s56 : Shape := mk 24530581 ([153607101,195682254,235673547,274652394,311664021,342372023,369096890,395072441] ++ List.replicate 39 0 ++ [3402034,41136689,69616816,95552326,117993267,136828282,147602033,152510923,156016169,0])
def s57 : Shape := mk 25978498 ([129570546,179585589,221660691,261651926,300630544,337641976,368349355,395072441] ++ List.replicate 40 0 ++ [17100134,53520151,81539470,104992799,125794805,142871986,151763388,156016169,0,0])
def s58 : Shape := mk 26726033 ([102555255,156296569,206311561,248386605,288377611,327356034,364366843,395072441] ++ List.replicate 41 0 ++ [30231131,66190340,91727478,113541872,132586044,147780876,156016169,0,0,0])
def s59 : Shape := mk 30708545 ([72854103,133263790,187005053,237019987,279094802,319085613,358063413,395072441] ++ List.replicate 41 0 ++ [7198352,46883832,80360860,104259063,124315623,141477446,156016169] ++ List.replicate 4 0)
def s60 : Shape := mk 37011975 ([48051563,109866068,170275704,224016909,274031614,316106234,356096422,395072441] ++ List.replicate 42 0 ++ [30154483,67357782,99195875,121336244,139510455,156016169] ++ List.replicate 5 0)
def s61 : Shape := mk 38978966 ([22333017,87030519,148844973,209254551,262995527,313010037,355084034,395072441] ++ List.replicate 42 0 ++ [8723752,52595424,88159788,118240047,138498067,156016169] ++ List.replicate 6 0)
def s62 : Shape := mk 39991354 ([0,62324361,127021812,188836208,249245557,302986338,353000225,395072441] ++ List.replicate 43 0 ++ [32177081,74409818,108216348,136414258,156016169] ++ List.replicate 7 0)
def s63 : Shape := mk 42075163 ([0,35189890,104399463,169096856,230911023,291320177,345060335,395072441] ++ List.replicate 43 0 ++ [12437729,56075284,96550187,128474368,156016169] ++ List.replicate 8 0)
def s64 : Shape := mk 50015053 ([0,9616915,85204882,154414397,219111561,280925533,341334064,395072441] ++ List.replicate 44 0 ++ [44275822,86155543,124748097,156016169] ++ List.replicate 9 0)
def s65 : Shape := mk 53741324 ([0,0,63358178,138946087,208155373,272852342,334665691,395072441] ++ List.replicate 44 0 ++ [33319634,78082352,118079724,156016169] ++ List.replicate 10 0)
def s66 : Shape := mk 60409697 ([0,0,43114214,123767756,199355436,268564527,333260873,395072441] ++ List.replicate 44 0 ++ [24519697,73794537,116674906,156016169] ++ List.replicate 11 0)
def s67 : Shape := mk 61814515 ([0,0,18958992,104928610,185581923,261169408,330377876,395072441] ++ List.replicate 44 0 ++ [10746184,66399418,113791909,156016169] ++ List.replicate 12 0)
def s68 : Shape := mk 64697512 ([0,0,0,83656385,169625774,250278892,325865754,395072441] ++ List.replicate 45 0 ++ [55508902,109279787,156016169] ++ List.replicate 13 0)
def s69 : Shape := mk 69209634 ([0,0,0,63209091,152865671,238834865,319487360,395072441] ++ List.replicate 45 0 ++ [44064875,102901393,156016169] ++ List.replicate 14 0)
def s70 : Shape := mk 75588028 ([0,0,0,43388598,138796771,228453156,314421727,395072441] ++ List.replicate 45 0 ++ [33683166,97835760,156016169] ++ List.replicate 15 0)
def s71 : Shape := mk 80653661 ([0,0,0,20539772,124041911,219449889,309105651,395072441] ++ List.replicate 45 0 ++ [24679899,92519684,156016169] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 (List.replicate 4 0 ++ [106509161,210011105,305418460,395072441] ++ List.replicate 45 0 ++ [15241115,88832493,156016169] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 (List.replicate 4 0 ++ [88428749,196165546,299666867,395072441] ++ List.replicate 45 0 ++ [1395556,83080900,156016169] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 (List.replicate 4 0 ++ [67241716,183836727,291572901,395072441] ++ List.replicate 46 0 ++ [74986934,156016169] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 (List.replicate 4 0 ++ [42320600,170743660,287338048,395072441] ++ List.replicate 46 0 ++ [70752081,156016169] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 (List.replicate 4 0 ++ [19164723,150057397,278479834,395072441] ++ List.replicate 46 0 ++ [61893867,156016169] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 (List.replicate 5 0 ++ [135759734,266651785,395072441] ++ List.replicate 46 0 ++ [50065818,156016169] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 (List.replicate 5 0 ++ [120403549,264182171,395072441] ++ List.replicate 46 0 ++ [47596204,156016169] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 (List.replicate 5 0 ++ [104829578,251295600,395072441] ++ List.replicate 46 0 ++ [34709633,156016169] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 (List.replicate 5 0 ++ [93853600,248608200,395072441] ++ List.replicate 46 0 ++ [32022233,156016169] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 (List.replicate 5 0 ++ [79847163,240319622,395072441] ++ List.replicate 46 0 ++ [23733655,156016169] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 (List.replicate 5 0 ++ [65257249,234601763,395072441] ++ List.replicate 46 0 ++ [18015796,156016169] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 (List.replicate 5 0 ++ [43989604,225729708,395072441] ++ List.replicate 46 0 ++ [9143741,156016169] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 (List.replicate 5 0 ++ [25147053,213334118,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 (List.replicate 5 0 ++ [15413039,206887157,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 (List.replicate 5 0 ++ [5422887,203600104,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 (List.replicate 6 0 ++ [196897005,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 (List.replicate 6 0 ++ [175728836,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 (List.replicate 6 0 ++ [160703994,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 (List.replicate 6 0 ++ [152908519,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 (List.replicate 6 0 ++ [136735813,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 (List.replicate 6 0 ++ [128352246,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 (List.replicate 6 0 ++ [115396369,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 (List.replicate 6 0 ++ [88074486,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 (List.replicate 6 0 ++ [83333247,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 6 0 ++ [38149689,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 6 0 ++ [22050281,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc1 : compatible 71 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss1 : validChain [(395072441,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc2 : compatible 71 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc3 : compatible 71 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc4 : compatible 71 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc5 : compatible 71 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc6 : compatible 71 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc7 : compatible 71 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc8 : compatible 71 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc9 : compatible 71 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc10 : compatible 71 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc11 : compatible 71 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc12 : compatible 71 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc13 : compatible 71 base 72 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc14 : compatible 71 base 72 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc15 : compatible 71 base 72 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc16 : compatible 71 base 72 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc17 : compatible 71 base 72 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc18 : compatible 71 base 72 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc19 : compatible 71 base 72 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc20 : compatible 71 base 72 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc21 : compatible 71 base 72 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cc22 : compatible 71 base 72 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both23 : compatible 71 base 72 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both22 : compatible 71 base 72 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 71 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both21 : compatible 71 base 72 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 71 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both20 : compatible 71 base 72 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 71 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both19 : compatible 71 base 72 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 71 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both18 : compatible 71 base 72 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 71 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both17 : compatible 71 base 72 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 71 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both16 : compatible 71 base 72 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 71 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both15 : compatible 71 base 72 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 71 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both14 : compatible 71 base 72 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 71 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both13 : compatible 71 base 72 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 71 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both12 : compatible 71 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 71 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both11 : compatible 71 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 71 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both10 : compatible 71 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 71 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both9 : compatible 71 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 71 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both8 : compatible 71 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 71 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both7 : compatible 71 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 71 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both6 : compatible 71 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 71 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both5 : compatible 71 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 71 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both4 : compatible 71 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 71 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both3 : compatible 71 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 71 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both2 : compatible 71 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 71 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem both1 : compatible 71 base 1 dd1 xx1=true ∧ validChain [(395072441,0)] xx1=true :=
  linkRules 71 base ds1 dd2 xs1 xx2 [(395072441,0)] cc1 ss1 both2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem compatible_data : compatible 71 base 1 inputs steps=true := both1.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem safe_data : validChain [(395072441,0)] steps=true := both1.2
end R152

namespace PrimeFourthWindows.SplitCount
open Finset PrimeFourthWide

def bits (x : ℕ) := x.bitIndices.toFinset
theorem mem_bits {x i : ℕ} : i∈bits x ↔ x.testBit i=true := by simp [bits,Nat.mem_bitIndices]
theorem card_bits (x : ℕ) : (bits x).card=x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem pop_separate (x y : ℕ) (dis : ∀ i,x.testBit i=true → y.testBit i=false) :
    (x ||| y).bitIndices.length=x.bitIndices.length+y.bitIndices.length := by
  have e : bits (x ||| y)=bits x ∪ bits y := by
    ext i
    simp [mem_bits,Nat.testBit_or]
  have no : Disjoint (bits x) (bits y) := by
    rw [Finset.disjoint_left]
    intro i a b
    have e := dis i (mem_bits.mp a)
    exact Bool.noConfusion (e.symm.trans (mem_bits.mp b))
  rw [←card_bits,←card_bits,←card_bits,e,Finset.card_union_of_disjoint no]

theorem pop_shift (x s : ℕ) : (x <<< s).bitIndices.length=x.bitIndices.length := by
  rw [←card_bits,←card_bits]
  symm
  apply card_bij (fun i _ => s+i)
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact mem_bits.mp hi
  · intros;omega
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Bool.and_eq_true] at hi
    refine ⟨i-s,mem_bits.mpr hi.2,?_⟩
    have := of_decide_eq_true hi.1
    omega

def mask (w : ℕ) := (1 <<< w)-1
theorem mask_bit (w i : ℕ) : (mask w).testBit i=decide (i<w) := by
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def holesAbove (b s low : ℕ) := (mask (b-s) ^^^ (low >>> s)) &&& mask (b-s)

theorem split_bits (b s low high extra h : ℕ) (late : b≤h) :
    let A:=low &&& mask b
    let D:=holesAbove b s A &&& high
    ((((high <<< s) ||| (extra <<< h) ||| low) &&& mask b).bitIndices.length)=
      A.bitIndices.length+D.bitIndices.length := by
  let A:=low &&& mask b
  let D:=holesAbove b s A &&& high
  change _=A.bitIndices.length+D.bitIndices.length
  have needed (i : ℕ) (seen : s≤ i) : D.testBit (i-s)=
      (decide (i<b) && (!(A.testBit i) && high.testBit (i-s))) := by
    dsimp only [D,holesAbove]
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,mask_bit,Nat.testBit_shiftRight,Nat.add_sub_of_le seen]
    have less : (i-s<b-s) ↔ i<b := by omega
    by_cases inside : i<b <;> cases A.testBit i <;> cases high.testBit (i-s) <;> simp [inside,less]
  have eq : (((high <<< s) ||| (extra <<< h) ||| low) &&& mask b)=A ||| (D <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases cut : i<b <;> by_cases seen : s≤ i
    · rw [needed i seen]
      have early : ¬h≤ i := by omega
      simp only [A,Nat.testBit_and,mask_bit,decide_eq_true cut,decide_eq_true seen,
        decide_eq_false early,Bool.false_and,Bool.or_false,Bool.and_true,Bool.true_and]
      cases low.testBit i <;> cases high.testBit (i-s) <;> decide
    · have early : ¬h≤ i := by omega
      simp [A,Nat.testBit_and,mask_bit,cut,seen,early]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen,needed i seen]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen]
  have dis (i : ℕ) (lo : A.testBit i=true) : (D <<< s).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases seen : s≤ i
    · simp [seen,needed i seen,lo]
    · simp [seen]
  rw [eq,pop_separate _ _ dis,pop_shift]

end PrimeFourthWindows.SplitCount

namespace PrimeFourthWindows.SplitCount
open PrimeFourthWindows PrimeFourthWide
theorem buffer_bit {a b : List Shape} {ka kb ga gb k q w : ℕ} {base : ℕ → ℕ} {ds : List ℕ}
    (zero : base 0=0) (ca : compatible ka base 1 ds a=true) (cb : compatible kb base 1 ds b=true)
    (sa : validChain [(ga,0)] a=true) (sb : validChain [(gb,0)] b=true)
    (pa : k≤ka ∧ k<(terminal [(ga,0)] a).length ∧ w≤(slot (terminal [(ga,0)] a) k).1)
    (pb : k≤kb ∧ k<(terminal [(gb,0)] b).length ∧ w≤(slot (terminal [(gb,0)] b) k).1)
    (hq : q<w) :
    (field (fastRow a) k).testBit q=(field (fastRow b) k).testBit q := by
  rw [fastRow_eq,fastRow_eq]
  exact (final_bit ka base zero ds a ca ga sa pa.1 pa.2.1 (hq.trans_le pa.2.2)).symm.trans
    (final_bit kb base zero ds b cb gb sb pb.1 pb.2.1 (hq.trans_le pb.2.2))
theorem marked_two {b t s h high extra low high₂ low₂ : ℕ} (late : b≤h)
    (hi : ∀ i<b-s,high.testBit i=high₂.testBit i)
    (lo : ∀ i<b-t,low.testBit i=low₂.testBit i) :
    (((high <<< s ||| extra <<< h ||| low <<< t) &&& mask b).bitIndices.length)=
      (low₂ <<< t &&& mask b).bitIndices.length+
      (holesAbove b s (low₂ <<< t &&& mask b) &&& high₂).bitIndices.length := by
  have eq : ((high <<< s ||| extra <<< h ||| low <<< t) &&& mask b)=
      ((high₂ <<< s ||| extra <<< h ||| low₂ <<< t) &&& mask b) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases iq : i<b
    · by_cases sh : s≤ i <;> by_cases th : t≤ i <;>
        simp only [show ¬h≤ i by omega,iq,sh,th,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false,Bool.false_or,Bool.and_true] <;> first
        | rw [hi _ (by omega),lo _ (by omega)]
        | rw [hi _ (by omega)]
        | rw [lo _ (by omega)]
    · simp [iq]
  rw [eq]
  exact split_bits b s (low₂ <<< t) high₂ extra h late
end PrimeFourthWindows.SplitCount

namespace Rare7
open PrimeFourthWindows FullCountInput R152

private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([395068603,395072441])
def s2 := mk 61 ([395060855,395068654,395072441])
def s3 := mk 119 ([395049200,395060964,395068712,395072441])
def s4 := mk 348 ([395035303,395049538,395061251,395068941,395072441])
def s5 := mk 543 ([395015514,395035836,395050020,395061675,395069136,395072441])
def s6 := mk 1166 ([394983803,395016670,395036941,395051067,395062493,395069759,395072441])
def s7 := mk 2947 ([394936261,394986740,395019556,395039769,395053666,395064897,395071540,395072441])
def s8 := mk 3848 ([394882418,394940099,394990527,395023285,395043269,395056971,395067579,395072441])
def s9 := mk 7809 ([394806264,394890217,394947847,394998217,395030746,395050535,395063614,395072441])
def s10 := mk 11774 ([394712156,394818028,394901930,394959502,395009643,395041977,395061143,395072441])
def s11 := mk 14245 ([394608075,394726391,394832212,394916056,394973399,395023345,395055056,395072441])
def s12 := mk 20332 ([394466115,394628397,394746662,394852425,394936040,394993188,395042511,395072441])
def s13 := mk 32877 ([394301249,394498982,394661213,394779420,394884954,394968374,395024899,395072441])
def s14 := mk 50489 ([394090312,394351728,394549410,394711583,394829561,394934900,395017697,395072441])
def s15 := mk 57691 ([393779131,394147993,394409358,394606982,394768926,394886709,394991425,395072441])
def s16 := mk 83963 ([393429509,393863084,394231895,394493202,394690597,394852346,394969506,395072441])
def s17 := mk 105882 ([393066429,393535381,393968905,394337658,394598736,394795936,394957062,395072441])
def s18 := mk 118326 ([392638590,393184745,393653646,394087112,394455636,394716519,394913096,395072441])
def s19 := mk 162292 ([392212723,392800872,393346976,393815819,394249056,394617385,394877645,395072441])
def s20 := mk 197743 ([391731102,392410456,392998554,393544600,394013214,394446256,394813962,395072441])
def s21 := mk 261426 ([390908592,391992518,392671821,393259861,393805678,394274097,394706516,395072441])
def s22 := mk 368872 ([390050381,391277454,392361329,393040574,393628385,394174007,394641803,395072441])
def s23 := mk 433585 ([389016152,390483956,391710978,392794795,393473811,394061427,394606426,395072441])
def s24 := mk 468962 ([387929693,389485104,390952857,392179821,393263409,393942230,394529223,395072441])
def s25 := mk 546165 ([386422173,388475848,390031208,391498903,392725638,393809031,394487229,395072441])
def s26 := mk 588159 ([384844142,387010322,389063946,390619248,392086714,393313254,394396024,395072441])
def s27 := mk 679364 ([382991951,385523496,387689625,389743191,391298264,392765535,393991452,395072441])
def s28 := mk 1083936 ([381134588,384075877,386607371,388773442,390826779,392381657,393848305,395072441])
def s29 := mk 1227083 ([379120853,382361661,385302899,387834335,390000177,392053319,393607574,395072441])
def s30 := mk 1467814 ([376856396,380588657,383829414,386770594,389301801,391467448,393519967,395072441])
def s31 := mk 1555421 ([374134210,378411807,382144017,385384716,388325667,390856679,393021703,395072441])
def s32 := mk 2053685 ([371715882,376187885,380465431,384197583,387438053,390378809,392909198,395072441])
def s33 := mk 2166190 ([368336808,373882062,378354014,382631502,386363425,389603700,392543833,395072441])
def s34 := mk 2531555 ([365087163,370868353,376413556,380885450,385162709,388894437,392134089,395072441])
def s35 := mk 2941299 ([361752885,368028452,373809591,379354736,383826401,388103465,391834570,395072441])
def s36 := mk 3240818 ([358459373,364993693,371269209,377050290,382595206,387066676,391343117,395072441])
def s37 := mk 3732271 ([353932813,362191634,368725903,375001361,380782213,386326934,390797781,395072441])
def s38 := mk 4277607 ([347906364,358210410,366469180,373003391,379278620,385059277,390603375,395072441])
def s39 := mk 4472013 ([341314886,352378367,362682362,370941074,377475056,383750090,389530124,395072441])
def s40 := mk 5545264 ([335401573,346860140,357923570,368227507,376485990,383019777,389294188,395072441])
def s41 := mk 5781200 ([328902375,341182763,352641279,363704651,374008359,382266647,388799811,395072441])
def s42 := mk 6275577 ([321582916,335177942,347458279,358916737,369979880,380283393,388541058,395072441])
def s43 := mk 6534330 ([314061402,328117236,341712211,353992490,365450719,376513667,386816557,395072441])
def s44 := mk 8258831 ([305782208,322320223,336376006,349970923,362250973,373709007,384771332,395072441])
def s45 := mk 10304056 ([297909304,316086254,332624218,346679943,360274631,372554486,384011897,395072441])
def s46 := mk 11063491 ([289038001,308972785,327149684,343687590,357743086,371337579,383616811,395072441])
def s47 := mk 11458577 ([278679435,300496568,320431301,338608142,355145819,369201120,382794990,395072441])
def s48 := mk 12280398 ([268486581,290959823,312776905,332711580,350888192,367425674,381480352,395072441])
def s49 := mk 13595036 ([257551036,282081607,304554798,326371822,346306268,364482685,381019544,395072441])
def s50 := mk 14055844 ([245628382,271606870,296137390,318610523,340427318,360361569,378537363,395072441])
def s51 := mk 16538025 ([235440374,262166397,288144834,312675296,335148200,356964800,376898428,395072441])
def s52 := mk 18176960 ([222908789,253617324,280343296,306321675,330851908,353324617,375140594,395072441])
def s53 := mk 19934794 ([205831608,242843573,273552057,300277971,326256121,350786159,373258245,395072441])
def s54 := mk 21817143 ([188669785,227648741,264660655,295369081,322094766,348072721,372602136,395072441])
def s55 := mk 22473252 ([171151683,211143027,250121932,287133788,317841985,344567475,370544807,395072441])
def s56 := mk 24530581 ([153607101,195682254,235673547,274652394,311664021,342372023,369096890,395072441])
def s57 := mk 25978498 ([129570546,179585589,221660691,261651926,300630544,337641976,368349355,395072441])
def s58 := mk 26726033 ([102555255,156296569,206311561,248386605,288377611,327356034,364366843,395072441])
def s59 := mk 30708545 ([72854103,133263790,187005053,237019987,279094802,319085613,358063413,395072441])
def s60 := mk 37011975 ([48051563,109866068,170275704,224016909,274031614,316106234,356096422,395072441])
def s61 := mk 38978966 ([22333017,87030519,148844973,209254551,262995527,313010037,355084034,395072441])
def s62 := mk 39991354 ([0,62324361,127021812,188836208,249245557,302986338,353000225,395072441])
def s63 := mk 42075163 ([0,35189890,104399463,169096856,230911023,291320177,345060335,395072441])
def s64 := mk 50015053 ([0,9616915,85204882,154414397,219111561,280925533,341334064,395072441])
def s65 := mk 53741324 ([0,0,63358178,138946087,208155373,272852342,334665691,395072441])
def s66 := mk 60409697 ([0,0,43114214,123767756,199355436,268564527,333260873,395072441])
def s67 := mk 61814515 ([0,0,18958992,104928610,185581923,261169408,330377876,395072441])
def s68 := mk 64697512 ([0,0,0,83656385,169625774,250278892,325865754,395072441])
def s69 := mk 69209634 ([0,0,0,63209091,152865671,238834865,319487360,395072441])
def s70 := mk 75588028 ([0,0,0,43388598,138796771,228453156,314421727,395072441])
def s71 := mk 80653661 ([0,0,0,20539772,124041911,219449889,309105651,395072441])
def s72 := mk 85969737 (List.replicate 4 0 ++ [106509161,210011105,305418460,395072441])
def s73 := mk 89656928 (List.replicate 4 0 ++ [88428749,196165546,299666867,395072441])
def s74 := mk 95408521 (List.replicate 4 0 ++ [67241716,183836727,291572901,395072441])
def s75 := mk 103502487 (List.replicate 4 0 ++ [42320600,170743660,287338048,395072441])
def s76 := mk 107737340 (List.replicate 4 0 ++ [19164723,150057397,278479834,395072441])
def s77 := mk 116595554 (List.replicate 5 0 ++ [135759734,266651785,395072441])
def s78 := mk 128423603 (List.replicate 5 0 ++ [120403549,264182171,395072441])
def s79 := mk 130893217 (List.replicate 5 0 ++ [104829578,251295600,395072441])
def s80 := mk 143779788 (List.replicate 5 0 ++ [93853600,248608200,395072441])
def s81 := mk 146467188 (List.replicate 5 0 ++ [79847163,240319622,395072441])
def s82 := mk 154755766 (List.replicate 5 0 ++ [65257249,234601763,395072441])
def s83 := mk 160473625 (List.replicate 5 0 ++ [43989604,225729708,395072441])
def s84 := mk 169345680 (List.replicate 5 0 ++ [25147053,213334118,395072441])
def s85 := mk 181741270 (List.replicate 5 0 ++ [15413039,206887157,395072441])
def s86 := mk 188188231 (List.replicate 5 0 ++ [5422887,203600104,395072441])
def s87 := mk 191475284 (List.replicate 6 0 ++ [196897005,395072441])
def s88 := mk 198178383 (List.replicate 6 0 ++ [175728836,395072441])
def s89 := mk 219346552 (List.replicate 6 0 ++ [160703994,395072441])
def s90 := mk 234371394 (List.replicate 6 0 ++ [152908519,395072441])
def s91 := mk 242166869 (List.replicate 6 0 ++ [136735813,395072441])
def s92 := mk 258339575 (List.replicate 6 0 ++ [128352246,395072441])
def s93 := mk 266723142 (List.replicate 6 0 ++ [115396369,395072441])
def s94 := mk 279679019 (List.replicate 6 0 ++ [88074486,395072441])
def s95 := mk 307000902 (List.replicate 6 0 ++ [83333247,395072441])
def s96 := mk 311742141 (List.replicate 6 0 ++ [38149689,395072441])
def s97 := mk 356925699 (List.replicate 6 0 ++ [22050281,395072441])
def s98 := mk 373025107 (List.replicate 7 0 ++ [395072441])
def s99 := mk 401060175 (List.replicate 7 0 ++ [395072441])
def s100 := mk 418622279 (List.replicate 7 0 ++ [395072441])
def s101 := mk 436754938 (List.replicate 7 0 ++ [395072441])
def s102 := mk 442928057 (List.replicate 7 0 ++ [395072441])
def s103 := mk 461840496 (List.replicate 7 0 ++ [395072441])
def s104 := mk 494699149 (List.replicate 7 0 ++ [395072441])
def s105 := mk 515237580 (List.replicate 7 0 ++ [395072441])
def s106 := mk 536408990 (List.replicate 7 0 ++ [395072441])
def s107 := mk 543609010 (List.replicate 7 0 ++ [395072441])
def s108 := mk 565644440 (List.replicate 7 0 ++ [395072441])
def s109 := mk 588343089 (List.replicate 7 0 ++ [395072441])
def s110 := mk 603850478 (List.replicate 7 0 ++ [395072441])
def s111 := mk 611718133 (List.replicate 7 0 ++ [395072441])
def s112 := mk 660550758 (List.replicate 7 0 ++ [395072441])
def s113 := mk 703429984 (List.replicate 7 0 ++ [395072441])
def s114 := mk 712250315 (List.replicate 7 0 ++ [395072441])
def s115 := mk 730139562 (List.replicate 7 0 ++ [395072441])
def s116 := mk 757602647 (List.replicate 7 0 ++ [395072441])
def s117 := mk 785833279 (List.replicate 7 0 ++ [395072441])
def s118 := mk 795416501 (List.replicate 7 0 ++ [395072441])
def s119 := mk 854769496 (List.replicate 7 0 ++ [395072441])
def s120 := mk 875272801 (List.replicate 7 0 ++ [395072441])
def s121 := mk 906716613 (List.replicate 7 0 ++ [395072441])
def s122 := mk 949950439 (List.replicate 7 0 ++ [395072441])
def s123 := mk 1006145595 (List.replicate 7 0 ++ [395072441])
def s124 := mk 1052867449 (List.replicate 7 0 ++ [395072441])
def s125 := mk 1113536148 (List.replicate 7 0 ++ [395072441])
def s126 := mk 1163928766 (List.replicate 7 0 ++ [395072441])
def s127 := mk 1202831123 (List.replicate 7 0 ++ [395072441])
def s128 := mk 1242700611 (List.replicate 7 0 ++ [395072441])
def s129 := mk 1269825410 (List.replicate 7 0 ++ [395072441])
def s130 := mk 1325404700 (List.replicate 7 0 ++ [395072441])
def s131 := mk 1368271485 (List.replicate 7 0 ++ [395072441])
def s132 := mk 1397421386 (List.replicate 7 0 ++ [395072441])
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 7 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(395072441,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 7 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 7 base 8 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 7 base 8 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 7 base 8 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 7 base 8 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 7 base 8 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 7 base 8 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 7 base 8 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 7 base 8 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 7 base 8 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 7 base 8 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 7 base 8 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 7 base 8 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 7 base 8 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 7 base 8 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 7 base 8 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 7 base 8 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 7 base 8 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 7 base 8 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 7 base 8 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 7 base 8 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 7 base 8 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 7 base 8 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 7 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 7 base 8 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 7 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 7 base 8 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 7 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 7 base 8 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 7 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 7 base 8 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 7 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 7 base 8 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 7 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 7 base 8 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 7 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 7 base 8 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 7 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 7 base 8 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 7 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 7 base 8 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 7 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 7 base 8 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 7 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 7 base 8 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 7 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 7 base 8 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 7 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 7 base 8 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 7 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 7 base 8 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 7 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 7 base 8 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 7 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 7 base 8 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 7 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 7 base 8 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 7 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 7 base 8 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 7 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 7 base 8 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 7 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 7 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 7 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 7 base 1 dd1 xx1=true ∧ validChain [(395072441,0)] xx1=true :=
  linkRules 7 base ds1 dd2 xs1 xx2 [(395072441,0)] c1 v1 both2
theorem aligned : compatible 7 base 1 inputs steps=true := both1.1
theorem safe : validChain [(395072441,0)] steps=true := both1.2
end Rare7

namespace Rare55
open PrimeFourthWindows FullCountInput R152

private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([131485598,156016169])
def s2 := mk 61 ([105507161,131485649,156016169])
def s3 := mk 119 ([78781247,105507270,131485707,156016169])
def s4 := mk 348 ([48073050,78781585,105507557,131485936,156016169])
def s5 := mk 543 ([11061618,48073583,78782067,105507981,131486131,156016169])
def s6 := mk 1166 ([0,11062774,48074688,78783114,105508799,131486754,156016169])
def s7 := mk 2947 ([0,0,11065660,48077516,78785713,105511203,131488535,156016169])
def s8 := mk 3848 ([0,0,0,11069389,48081016,78789018,105513885,131489436,156016169])
def s9 := mk 7809 (List.replicate 4 0 ++ [11076850,48088282,78795661,105518747,131493397,156016169])
def s10 := mk 11774 (List.replicate 5 0 ++ [11088081,48098890,78804488,105526673,131497362,156016169])
def s11 := mk 14245 (List.replicate 6 0 ++ [11101160,48110188,78814885,105533109,131499833,156016169])
def s12 := mk 20332 (List.replicate 7 0 ++ [11118545,48126672,78827408,105541667,131505920,156016169])
def s13 := mk 32877 (List.replicate 8 0 ++ [11147574,48151740,78848511,105560299,131518465,156016169])
def s14 := mk 50489 (List.replicate 9 0 ++ [11190254,48190455,78884755,105590456,131536077,156016169])
def s15 := mk 57691 (List.replicate 10 0 ++ [11236171,48233901,78922114,105615270,131543279,156016169])
def s16 := mk 83963 (List.replicate 11 0 ++ [11305889,48297532,78973200,105648744,131569551,156016169])
def s17 := mk 105882 (List.replicate 12 0 ++ [11391439,48370537,79028593,105696935,131591470,156016169])
def s18 := mk 118326 (List.replicate 13 0 ++ [11476888,48438374,79089228,105731298,131603914,156016169])
def s19 := mk 162292 (List.replicate 14 0 ++ [11588691,48542975,79167557,105787708,131647880,156016169])
def s20 := mk 197743 (List.replicate 15 0 ++ [11728743,48656755,79259418,105867125,131683331,156016169])
def s21 := mk 261426 (List.replicate 16 0 ++ [11906206,48812299,79402518,105966259,131747014,156016169])
def s22 := mk 368872 (List.replicate 17 0 ++ [12169196,49062845,79609098,106137388,131854460,156016169])
def s23 := mk 433585 (List.replicate 18 0 ++ [12484455,49334138,79844940,106309547,131919173,156016169])
def s24 := mk 468962 (List.replicate 19 0 ++ [12791125,49605357,80052476,106409637,131954550,156016169])
def s25 := mk 546165 (List.replicate 20 0 ++ [13139547,49890096,80229769,106522217,132031753,156016169])
def s26 := mk 588159 (List.replicate 21 0 ++ [13466280,50109383,80384343,106641414,132073747,156016169])
def s27 := mk 679364 (List.replicate 22 0 ++ [13776772,50355162,80594745,106774613,132164952,156016169])
def s28 := mk 1083936 (List.replicate 23 0 ++ [14427123,50970136,81132516,107270390,132569524,156016169])
def s29 := mk 1227083 (List.replicate 24 0 ++ [15185244,51651054,81771440,107818109,132712671,156016169])
def s30 := mk 1467814 (List.replicate 25 0 ++ [16106893,52530709,82559890,108201987,132953402,156016169])
def s31 := mk 1555421 (List.replicate 26 0 ++ [17074155,53406766,83031375,108530325,133041009,156016169])
def s32 := mk 2053685 (List.replicate 27 0 ++ [18448476,54376515,83857977,109116196,133539273,156016169])
def s33 := mk 2166190 (List.replicate 28 0 ++ [19530730,55315622,84556353,109726965,133651778,156016169])
def s34 := mk 2531555 (List.replicate 29 0 ++ [20835202,56379363,85532487,110204835,134017143,156016169])
def s35 := mk 2941299 (List.replicate 30 0 ++ [22308687,57765241,86420101,110979944,134426887,156016169])
def s36 := mk 3240818 (List.replicate 31 0 ++ [23994084,58952374,87494729,111689207,134726406,156016169])
def s37 := mk 3732271 (List.replicate 32 0 ++ [25672670,60518455,88695445,112480179,135217859,156016169])
def s38 := mk 4277607 (List.replicate 33 0 ++ [27784087,62264507,90031753,113516968,135763195,156016169])
def s39 := mk 4472013 (List.replicate 34 0 ++ [29724545,63795221,91262948,114256710,135957601,156016169])
def s40 := mk 5545264 (List.replicate 35 0 ++ [32328510,66099667,93075941,115524367,137030852,156016169])
def s41 := mk 5781200 (List.replicate 36 0 ++ [34868892,68148596,94579534,116833554,137266788,156016169])
def s42 := mk 6275577 (List.replicate 36 0 ++ [2165503,37412198,70146566,96383098,117563867,137761165,156016169])
def s43 := mk 6534330 (List.replicate 37 0 ++ [4967562,39668921,72208883,97372164,118316997,138019918,156016169])
def s44 := mk 8258831 (List.replicate 38 0 ++ [8948786,43455739,74922450,99849795,120300251,139744419,156016169])
def s45 := mk 10304056 (List.replicate 39 0 ++ [14780829,48214531,79445306,103878274,124069977,141789644,156016169])
def s46 := mk 11063491 (List.replicate 40 0 ++ [20299056,53496822,84233220,108407435,126874637,142549079,156016169])
def s47 := mk 11458577 (List.replicate 41 0 ++ [25976433,58679822,89157467,111607181,128029158,142944165,156016169])
def s48 := mk 12280398 (List.replicate 42 0 ++ [31981254,64425890,93179034,113583523,129246065,143765986,156016169])
def s49 := mk 13595036 (List.replicate 42 0 ++ [5584936,39041960,69762095,96470014,116115068,131382524,145080624,156016169])
def s50 := mk 14055844 (List.replicate 43 0 ++ [13106450,44838973,73513883,99462367,118712335,133157970,145541432,156016169])
def s51 := mk 16538025 (List.replicate 44 0 ++ [21385644,51072942,78988417,104541815,122969962,136100959,148023613,156016169])
def s52 := mk 18176960 (List.replicate 45 0 ++ [29258548,58186411,85706800,110438377,127551886,140222075,149662548,156016169])
def s53 := mk 19934794 (List.replicate 45 0 ++ [7118179,38129851,66662628,93361196,116778135,133430836,143618844,151420382,156016169])
def s54 := mk 21817143 (List.replicate 46 0 ++ [17871831,48488417,76199373,101583303,124539434,138709954,147259027,153302731,156016169])
def s55 := mk 22473252 (List.replicate 47 0 ++ [28886506,58681271,85077589,110000711,130474661,143006246,149797485,153958840,156016169])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,41136689,69616816,95552326,117993267,136828282,147602033,152510923,156016169])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,53520151,81539470,104992799,125794805,142871986,151763388,156016169])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,66190340,91727478,113541872,132586044,147780876,156016169])
def s59 := mk 30708545 (List.replicate 49 0 ++ [7198352,46883832,80360860,104259063,124315623,141477446,156016169])
def s60 := mk 37011975 (List.replicate 50 0 ++ [30154483,67357782,99195875,121336244,139510455,156016169])
def s61 := mk 38978966 (List.replicate 50 0 ++ [8723752,52595424,88159788,118240047,138498067,156016169])
def s62 := mk 39991354 (List.replicate 51 0 ++ [32177081,74409818,108216348,136414258,156016169])
def s63 := mk 42075163 (List.replicate 51 0 ++ [12437729,56075284,96550187,128474368,156016169])
def s64 := mk 50015053 (List.replicate 52 0 ++ [44275822,86155543,124748097,156016169])
def s65 := mk 53741324 (List.replicate 52 0 ++ [33319634,78082352,118079724,156016169])
def s66 := mk 60409697 (List.replicate 52 0 ++ [24519697,73794537,116674906,156016169])
def s67 := mk 61814515 (List.replicate 52 0 ++ [10746184,66399418,113791909,156016169])
def s68 := mk 64697512 (List.replicate 53 0 ++ [55508902,109279787,156016169])
def s69 := mk 69209634 (List.replicate 53 0 ++ [44064875,102901393,156016169])
def s70 := mk 75588028 (List.replicate 53 0 ++ [33683166,97835760,156016169])
def s71 := mk 80653661 (List.replicate 53 0 ++ [24679899,92519684,156016169])
def s72 := mk 85969737 (List.replicate 53 0 ++ [15241115,88832493,156016169])
def s73 := mk 89656928 (List.replicate 53 0 ++ [1395556,83080900,156016169])
def s74 := mk 95408521 (List.replicate 54 0 ++ [74986934,156016169])
def s75 := mk 103502487 (List.replicate 54 0 ++ [70752081,156016169])
def s76 := mk 107737340 (List.replicate 54 0 ++ [61893867,156016169])
def s77 := mk 116595554 (List.replicate 54 0 ++ [50065818,156016169])
def s78 := mk 128423603 (List.replicate 54 0 ++ [47596204,156016169])
def s79 := mk 130893217 (List.replicate 54 0 ++ [34709633,156016169])
def s80 := mk 143779788 (List.replicate 54 0 ++ [32022233,156016169])
def s81 := mk 146467188 (List.replicate 54 0 ++ [23733655,156016169])
def s82 := mk 154755766 (List.replicate 54 0 ++ [18015796,156016169])
def s83 := mk 160473625 (List.replicate 54 0 ++ [9143741,156016169])
def s84 := mk 169345680 (List.replicate 55 0 ++ [156016169])
def s85 := mk 181741270 (List.replicate 55 0 ++ [156016169])
def s86 := mk 188188231 (List.replicate 55 0 ++ [156016169])
def s87 := mk 191475284 (List.replicate 55 0 ++ [156016169])
def s88 := mk 198178383 (List.replicate 55 0 ++ [156016169])
def s89 := mk 219346552 (List.replicate 55 0 ++ [156016169])
def s90 := mk 234371394 (List.replicate 55 0 ++ [156016169])
def s91 := mk 242166869 (List.replicate 55 0 ++ [156016169])
def s92 := mk 258339575 (List.replicate 55 0 ++ [156016169])
def s93 := mk 266723142 (List.replicate 55 0 ++ [156016169])
def s94 := mk 279679019 (List.replicate 55 0 ++ [156016169])
def s95 := mk 307000902 (List.replicate 55 0 ++ [156016169])
def s96 := mk 311742141 (List.replicate 55 0 ++ [156016169])
def s97 := mk 356925699 (List.replicate 55 0 ++ [156016169])
def s98 := mk 373025107 (List.replicate 55 0 ++ [156016169])
def s99 := mk 401060175 (List.replicate 55 0 ++ [156016169])
def s100 := mk 418622279 (List.replicate 55 0 ++ [156016169])
def s101 := mk 436754938 (List.replicate 55 0 ++ [156016169])
def s102 := mk 442928057 (List.replicate 55 0 ++ [156016169])
def s103 := mk 461840496 (List.replicate 55 0 ++ [156016169])
def s104 := mk 494699149 (List.replicate 55 0 ++ [156016169])
def s105 := mk 515237580 (List.replicate 55 0 ++ [156016169])
def s106 := mk 536408990 (List.replicate 55 0 ++ [156016169])
def s107 := mk 543609010 (List.replicate 55 0 ++ [156016169])
def s108 := mk 565644440 (List.replicate 55 0 ++ [156016169])
def s109 := mk 588343089 (List.replicate 55 0 ++ [156016169])
def s110 := mk 603850478 (List.replicate 55 0 ++ [156016169])
def s111 := mk 611718133 (List.replicate 55 0 ++ [156016169])
def s112 := mk 660550758 (List.replicate 55 0 ++ [156016169])
def s113 := mk 703429984 (List.replicate 55 0 ++ [156016169])
def s114 := mk 712250315 (List.replicate 55 0 ++ [156016169])
def s115 := mk 730139562 (List.replicate 55 0 ++ [156016169])
def s116 := mk 757602647 (List.replicate 55 0 ++ [156016169])
def s117 := mk 785833279 (List.replicate 55 0 ++ [156016169])
def s118 := mk 795416501 (List.replicate 55 0 ++ [156016169])
def s119 := mk 854769496 (List.replicate 55 0 ++ [156016169])
def s120 := mk 875272801 (List.replicate 55 0 ++ [156016169])
def s121 := mk 906716613 (List.replicate 55 0 ++ [156016169])
def s122 := mk 949950439 (List.replicate 55 0 ++ [156016169])
def s123 := mk 1006145595 (List.replicate 55 0 ++ [156016169])
def s124 := mk 1052867449 (List.replicate 55 0 ++ [156016169])
def s125 := mk 1113536148 (List.replicate 55 0 ++ [156016169])
def s126 := mk 1163928766 (List.replicate 55 0 ++ [156016169])
def s127 := mk 1202831123 (List.replicate 55 0 ++ [156016169])
def s128 := mk 1242700611 (List.replicate 55 0 ++ [156016169])
def s129 := mk 1269825410 (List.replicate 55 0 ++ [156016169])
def s130 := mk 1325404700 (List.replicate 55 0 ++ [156016169])
def s131 := mk 1368271485 (List.replicate 55 0 ++ [156016169])
def s132 := mk 1397421386 (List.replicate 55 0 ++ [156016169])
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 55 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(156016169,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 55 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 55 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 55 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 55 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 55 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 55 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 55 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 55 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 55 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 55 base 56 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 55 base 56 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 55 base 56 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 55 base 56 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 55 base 56 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 55 base 56 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 55 base 56 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 55 base 56 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 55 base 56 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 55 base 56 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 55 base 56 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 55 base 56 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 55 base 56 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 55 base 56 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 55 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 55 base 56 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 55 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 55 base 56 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 55 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 55 base 56 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 55 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 55 base 56 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 55 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 55 base 56 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 55 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 55 base 56 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 55 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 55 base 56 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 55 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 55 base 56 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 55 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 55 base 56 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 55 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 55 base 56 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 55 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 55 base 56 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 55 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 55 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 55 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 55 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 55 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 55 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 55 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 55 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 55 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 55 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 55 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 55 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 55 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 55 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 55 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 55 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 55 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 55 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 55 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 55 base 1 dd1 xx1=true ∧ validChain [(156016169,0)] xx1=true :=
  linkRules 55 base ds1 dd2 xs1 xx2 [(156016169,0)] c1 v1 both2
theorem aligned : compatible 55 base 1 inputs steps=true := both1.1
theorem safe : validChain [(156016169,0)] steps=true := both1.2
end Rare55

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
theorem wanted : ready 71 395072441 395077637 152 base steps=true := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def lower := field (fastRow Rare7.steps) 7 <<< (base 7+2)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def A := lower &&& mask 395077637
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def high := field (fastRow Rare55.steps) 55
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def extra := field (fastRow Rare7.steps) 71
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def exceptions : ℕ := ((((((((1 ||| (1 <<< 218790)) ||| ((1 ||| ((1 ||| (1 <<< 291863)) <<< 348204)) <<< 311117)) ||| (((1 ||| (1 <<< 163985)) ||| ((1 ||| ((1 ||| (1 <<< 556009)) <<< 670463)) <<< 1523431)) <<< 1651234)) ||| ((((1 ||| (1 <<< 190893)) ||| ((1 ||| ((1 ||| (1 <<< 214382)) <<< 715632)) <<< 723690)) ||| (((1 ||| (1 <<< 717067)) ||| ((1 ||| ((1 ||| (1 <<< 429585)) <<< 201625)) <<< 1074611)) <<< 1855815)) <<< 4734925)) ||| (((((1 ||| (1 <<< 192882)) ||| ((1 ||| ((1 ||| (1 <<< 1236943)) <<< 315055)) <<< 314704)) ||| (((1 ||| (1 <<< 141446)) ||| ((1 ||| ((1 ||| (1 <<< 182858)) <<< 832780)) <<< 216970)) <<< 3685747)) ||| ((((1 ||| (1 <<< 800104)) ||| ((1 ||| ((1 ||| (1 <<< 313915)) <<< 364231)) <<< 1051274)) ||| (((1 ||| ((1 ||| (1 <<< 405100)) <<< 303009)) ||| ((1 ||| ((1 ||| (1 <<< 145847)) <<< 773955)) <<< 1338037)) <<< 1931635)) <<< 4933978)) <<< 8309600)) ||| ((((((1 ||| (1 <<< 219521)) ||| ((1 ||| ((1 ||| (1 <<< 212381)) <<< 104312)) <<< 472787)) ||| (((1 ||| (1 <<< 107848)) ||| ((1 ||| ((1 ||| (1 <<< 265891)) <<< 427869)) <<< 183365)) <<< 1706110)) ||| ((((1 ||| (1 <<< 600120)) ||| ((1 ||| ((1 ||| (1 <<< 851717)) <<< 1205385)) <<< 844298)) ||| (((1 ||| ((1 ||| (1 <<< 121108)) <<< 105339)) ||| ((1 ||| ((1 ||| (1 <<< 436764)) <<< 172159)) <<< 611208)) <<< 3541511)) <<< 2675144)) ||| (((((1 ||| (1 <<< 272493)) ||| ((1 ||| ((1 ||| (1 <<< 3495778)) <<< 1424634)) <<< 789266)) ||| (((1 ||| (1 <<< 240867)) ||| ((1 ||| ((1 ||| (1 <<< 79849)) <<< 930787)) <<< 1682905)) <<< 6917154)) ||| ((((1 ||| (1 <<< 1161264)) ||| ((1 ||| ((1 ||| (1 <<< 97426)) <<< 1081088)) <<< 1831142)) ||| (((1 ||| ((1 ||| (1 <<< 150711)) <<< 1382451)) ||| ((1 ||| ((1 ||| (1 <<< 1847213)) <<< 186235)) <<< 1706137)) <<< 3441304)) <<< 11057306)) <<< 7904432)) <<< 17726784)) ||| (((((((1 ||| (1 <<< 94265)) ||| ((1 ||| ((1 ||| (1 <<< 487567)) <<< 172849)) <<< 1344564)) ||| (((1 ||| (1 <<< 377767)) ||| ((1 ||| ((1 ||| (1 <<< 565539)) <<< 86541)) <<< 600093)) <<< 2243956)) ||| ((((1 ||| (1 <<< 509704)) ||| ((1 ||| ((1 ||| (1 <<< 639626)) <<< 842088)) <<< 1469065)) ||| (((1 ||| (1 <<< 2258008)) ||| ((1 ||| ((1 ||| (1 <<< 149708)) <<< 576277)) <<< 2439228)) <<< 3117674)) <<< 6011564)) ||| (((((1 ||| (1 <<< 411944)) ||| ((1 ||| ((1 ||| (1 <<< 2375189)) <<< 149124)) <<< 857208)) ||| (((1 ||| (1 <<< 621373)) ||| ((1 ||| ((1 ||| (1 <<< 2725970)) <<< 327196)) <<< 4570592)) <<< 3386683)) ||| ((((1 ||| (1 <<< 4316572)) ||| ((1 ||| ((1 ||| (1 <<< 438555)) <<< 1463098)) <<< 8261916)) ||| (((1 ||| ((1 ||| (1 <<< 82654)) <<< 1695603)) ||| ((1 ||| ((1 ||| (1 <<< 3179720)) <<< 882000)) <<< 2018614)) <<< 11085490)) <<< 12118093)) <<< 12617553)) ||| ((((((1 ||| (1 <<< 30810)) ||| ((1 ||| ((1 ||| (1 <<< 153465)) <<< 2467465)) <<< 293267)) ||| (((1 ||| (1 <<< 2551523)) ||| ((1 ||| ((1 ||| (1 <<< 233965)) <<< 725084)) <<< 3792139)) <<< 10650523)) ||| ((((1 ||| (1 <<< 4562851)) ||| ((1 ||| ((1 ||| (1 <<< 2169751)) <<< 142507)) <<< 6217686)) ||| (((1 ||| ((1 ||| (1 <<< 2346812)) <<< 62530)) ||| ((1 ||| ((1 ||| (1 <<< 268611)) <<< 457011)) <<< 4880564)) <<< 9010034)) <<< 15625148)) ||| (((((1 ||| (1 <<< 3293745)) ||| ((1 ||| ((1 ||| (1 <<< 2802869)) <<< 497063)) <<< 3321891)) ||| (((1 ||| (1 <<< 1131792)) ||| ((1 ||| ((1 ||| (1 <<< 1899767)) <<< 1558220)) <<< 1649153)) <<< 11178883)) ||| ((((1 ||| (1 <<< 138216)) ||| ((1 ||| ((1 ||| (1 <<< 101959)) <<< 6705582)) <<< 382200)) ||| (((1 ||| ((1 ||| (1 <<< 4900896)) <<< 1017393)) ||| ((1 ||| ((1 ||| (1 <<< 718601)) <<< 1638273)) <<< 6943157)) <<< 8200959)) <<< 16842631)) <<< 30702646)) <<< 42010904)) <<< 45116929)) <<< 644183)
end R152

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def lowWordProof : {n : ℕ // ones 395077637 (field (fastRow Rare7.steps) 7 <<< (base 7+2) &&& mask 395077637)=n} := ⟨392043476,by decide +kernel⟩
end R152

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def holesWordProof : {z : ℕ // holesAbove 395077637 239061468 (field (fastRow Rare7.steps) 7 <<< (base 7+2) &&& mask 395077637)=z} := ⟨exceptions,by decide +kernel⟩
end R152

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
def fillWordProof : {n : ℕ // ones 156016169 (exceptions &&& (field (fastRow Rare55.steps) 55))=n} := ⟨35,by decide +kernel⟩
end R152

namespace PrimeFourthWindows.SplitCount
open PrimeFourthWindows PrimeFourthWide
theorem fit_mask (x w : ℕ) : x &&& mask w < 2^w := by
  rw [mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem final_sum (b s top t l h extra l₂ h₂ ex lc hc : ℕ)
    (late : b≤top) (lo : ∀ i<b-t,l.testBit i=l₂.testBit i) (hi : ∀ i<b-s,h.testBit i=h₂.testBit i)
    (low : ones b (l₂ <<< t &&& mask b)=lc)
    (holes : holesAbove b s (l₂ <<< t &&& mask b)=ex)
    (high : ones (b-s) (ex &&& h₂)=hc) (size : b<4294967295) :
    ones b ((h <<< s ||| extra <<< top ||| l <<< t) &&& mask b)=lc+hc := by
  let a := l₂ <<< t &&& mask b
  have z : ex &&& h₂ < 2^(b-s) := by
    rw [←holes]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (fit_mask _ (b-s))
  have e := marked_two (b:=b) (t:=t) (s:=s) (h:=top) (extra:=extra) late hi lo
  change _=a.bitIndices.length+(holesAbove b s a &&& h₂).bitIndices.length at e
  change holesAbove b s a=ex at holes
  rw [holes] at e
  exact (ones_eq _ _ (fit_mask _ _) size).trans (e.trans (congrArg₂ (·+·)
    ((ones_eq _ _ (fit_mask _ _) size).symm.trans low)
    ((ones_eq _ _ z (by omega)).symm.trans high)))
end PrimeFourthWindows.SplitCount

namespace PrimeFourthWindows.SplitCount
open PrimeFourthWindows PrimeFourthWide
theorem fixed_direct (s t top l h extra l₂ h₂ ex : ℕ)
    (highShift : s=239061468) (lowShift : t=5196) (late : 395077637≤top)
    (lo : ∀ i<395072441,l.testBit i=l₂.testBit i)
    (hi : ∀ i<156016169,h.testBit i=h₂.testBit i)
    (low : ones 395077637 (l₂ <<< t &&& mask 395077637)=392043476) (holes : holesAbove 395077637 239061468 (l₂ <<< t &&& mask 395077637)=ex)
    (high : ones 156016169 (ex &&& h₂)=35) :
    ones 395077637 ((h <<< s ||| extra <<< top ||| l <<< t) &&& mask 395077637)=392043511 := by
  subst s
  subst t
  exact final_sum 395077637 239061468 top 5196 l h extra l₂ h₂ ex 392043476 35 late lo hi low holes high (by decide)
end PrimeFourthWindows.SplitCount

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
theorem c7 (i : ℕ) (hi : i<395072441) : (field (fastRow steps) 7).testBit i=(field (fastRow Rare7.steps) 7).testBit i :=
  buffer_bit (k:=7) (w:=395072441) (base:=base) (ds:=inputs) (by decide) compatible_data Rare7.aligned safe_data Rare7.safe
    (by decide +kernel) (by decide +kernel) hi
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
theorem c55 (i : ℕ) (hi : i<156016169) : (field (fastRow steps) 55).testBit i=(field (fastRow Rare55.steps) 55).testBit i :=
  buffer_bit (k:=55) (w:=156016169) (base:=base) (ds:=inputs) (by decide) compatible_data Rare55.aligned safe_data Rare55.safe
    (by decide +kernel) (by decide +kernel) hi
end R152

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
theorem joinedBare :
    ones 395077637 ((field (fastRow steps) 55 <<< base 55 |||
      field (fastRow steps) 71 <<< base 71 |||
      field (fastRow steps) 7 <<< (base 7+2)) &&& mask 395077637)=392043511 :=
  fixed_direct (base 55) (base 7+2) (base 71) (field (fastRow steps) 7) (field (fastRow steps) 55)
    (field (fastRow steps) 71) (field (fastRow Rare7.steps) 7) (field (fastRow Rare55.steps) 55) exceptions
    (by decide) (by decide) (by decide) c7 c55
    (show ones 395077637 (field (fastRow Rare7.steps) 7 <<< (base 7+2) &&& mask 395077637)=392043476 from lowWordProof.property)
    (show holesAbove 395077637 239061468 (field (fastRow Rare7.steps) 7 <<< (base 7+2) &&& mask 395077637)=exceptions from holesWordProof.property)
    (show ones 156016169 (exceptions &&& (field (fastRow Rare55.steps) 55))=35 from fillWordProof.property)
end R152

namespace R152
open PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide FullCountInput Finset
set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
theorem exact_count : 395077637-ones 395077637 (marked 395077637 steps base 152)=3034126 := by
  have form (ss : List Shape) (b : ℕ → ℕ) :
      marked 395077637 ss b 152 =
      ((field (fastRow ss) 55 <<< b 55 ||| field (fastRow ss) 71 <<< b 71 |||
        field (fastRow ss) 7 <<< (b 7+2)) &&& mask 395077637) := by
    rw [marked,fastRow_eq];rfl
  have folded := congrArg (fun v => 395077637-ones 395077637 v) (form steps base)
  refine folded.trans ?_
  exact congrArg (395077637-·) joinedBare
open scoped Classical in
theorem low : ((range 395077637).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+152))).card=3034126 :=
  (counted_below 71 395072441 395077637 152 base (by decide) inputs same steps compatible_data safe_data wanted (by decide) (by decide)).trans exact_count
end R152


namespace PrimeFourthCover
open Finset
open scoped Classical
set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem missed152 : missed 152=3034126 := by
  refine finish_residue (r:=152) (b:=473062584) (z:=3034126) (by decide) (by decide) values55 c55 ?_
  rw [←R152.low]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨lo,n⟩
    refine ⟨?_,n⟩
    by_contra! high
    exact n (Extra.top152 high lo.le)
  · rintro ⟨lo,n⟩
    exact ⟨by omega,n⟩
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

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H4 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H4
  simp only [scalar,missed152]
