import OMAReductions.R_oeis_a121571_R1_H3_R1
import Mathlib
/-! Directly count the missing values in the indicated residue classes from verified subset-sum certificates. Credit: @Oceanswave. -/
section
namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

theorem largeCheck : (widePow 112470414-1)%1009 = 308 := by decide +kernel

end PrimeFourthWide
end
section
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


def readRow (old : List (List ℕ)) (k j : ℕ) : ℕ := ((old[k]?.getD [])[j]?).getD 0

def memo (w n K : ℕ) (ds : List ℕ) : List (List ℕ) :=
  ds.foldr (fun d old => List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j =>
    readRow old k j ||| (if k.val=0 then 0 else shiftInto w d j (readRow old (k.val-1))))
    (List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j => if k.val=0 ∧ j.val=0 then 1 else 0)

private theorem lookup {C : Type*} (z : C) {n k : ℕ} (f : Fin n → C) (hk : k<n) :
    (List.ofFn f)[k]?.getD z=f ⟨k,hk⟩ := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk)]
  simp only [List.getElem_ofFn,Option.getD_some]

private theorem read_grid {n K k j : ℕ} (f : Fin K → Fin n → ℕ) (hk : k<K) (hj : j<n) :
    readRow (List.ofFn fun i => List.ofFn (f i)) k j=f ⟨k,hk⟩ ⟨j,hj⟩ := by
  rw [readRow,lookup _ _ hk,lookup _ _ hj]

private theorem at_start (w k j : ℕ) (hw : 0<w) :
    segment w (if k=0 then 1 else 0) j = (if k=0 ∧ j=0 then 1 else 0) := by
  by_cases hk : k=0
  · by_cases hj : j=0
    · simp [segment,hk,hj,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
    · have cut : 1<2^(j*w) := Nat.one_lt_two_pow (Nat.mul_ne_zero hj hw.ne')
      simp [segment,hk,hj,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt cut]
  · simp [segment,hk]

theorem memo_exact (w n K : ℕ) (ds : List ℕ) (hw : 0<w) {k j : ℕ} (hk : k≤K) (hj : j<n) :
    readRow (memo w n K ds) k j=chunk w ds k j := by
  induction ds generalizing k j with
  | nil =>
    simp only [memo,List.foldr_nil]
    rw [read_grid _ (by omega) hj,chunk,at_start w k j hw]
  | cons d ds ih =>
    change readRow (List.ofFn (n:=K+1) fun k => List.ofFn (n:=n) fun j =>
      readRow (memo w n K ds) k j ||| (if k.val=0 then 0 else shiftInto w d j (readRow (memo w n K ds) (k.val-1)))) k j=_
    rw [read_grid _ (by omega) hj,ih hk hj]
    cases k with
    | zero => simp [chunk]
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,chunk]
      have same : ∀ t<n, readRow (memo w n K ds) k t=chunk w ds k t :=
        fun t ht => ih (by omega) ht
      unfold shiftInto
      have h1 : j-d/w<n := lt_of_le_of_lt (Nat.sub_le _ _) hj
      have h2 : j-d/w-1<n := lt_of_le_of_lt (Nat.sub_le _ _) h1
      rw [same _ h1,same _ h2]

end PrimeFourthChunks
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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

theorem minimum48 {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (card : 48≤T.card) : 112470414 ≤ ∑ p ∈ T,p^4/240 := by
  classical
  let low := (Finset.Icc 7 233).filter Nat.Prime
  have subset : T.filter (· ≤ 233) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (12280398 - (p^4/240)) ≤ ∑ p ∈ low, (12280398-(p^4/240)) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤233) (fun p : ℕ => 12280398-(p^4/240))]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤233), (12280398-(p^4/240))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 233 ≤ i := by omega
      have power := Nat.pow_le_pow_left bound 4
      exact Nat.sub_eq_zero_of_le (Nat.div_le_div_right (c:=240) power)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (12280398-(p^4/240)) = 476988690 := by decide +kernel
  have offset : T.card * 12280398 ≤ (∑ p ∈ T,(p^4/240)) + (∑ p ∈ T,(12280398-(p^4/240))) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega




theorem low_prefix (r q : ℕ) (hr : 145≤r ∧ r≤152) (low : q<112470414) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true := by
  have small (k : ℕ) (hk : 48≤k) : (rows (340250525752/240) primes k).testBit q ≠ true := by
    intro yes
    obtain ⟨T,sub,card,sum⟩ := (row_spec _ _ (Finset.sort_nodup _ _) _ _ (by omega)).mp yes
    have lower := minimum48 (T:=T) (fun p hp => by
      have inList := sub hp
      simp [primes] at inList
      exact ⟨inList.1.1,inList.2⟩) (by omega)
    omega
  rw [special_rows _ _ hr (by omega)]
  simp only [small (r-97) (by omega),small (r-81) (by omega),Bool.false_eq_true,false_or]

end PrimeFourthRows
end
section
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
end
section
namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem low_band_count (w j k : ℕ) (pos : 0<w) (small : k≤7)
    (low : (j+1)*w+2≤112470414) :
    ((range w).filter (fun i => OMA.S_oeis_a121571.Rep (240*(j*w+i+2)+(145+k)))).card =
       (chunk w weights k j).bitIndices.length := by
  let word := chunk w weights k j
  have isWord : word=segment w (whole weights k) j := chunk_correct w pos weights k j
  have correspondence (i : ℕ) (hi : i<w) :
      OMA.S_oeis_a121571.Rep (240*(j*w+i+2)+(145+k)) ↔ word.testBit i=true := by
    have lim : j*w+i+2<112470414 := by rw [Nat.add_mul,one_mul] at low;omega
    rw [low_prefix (145+k) (j*w+i+2) (by omega) lim]
    simp only [Nat.add_sub_cancel,show 145+k-145=k by omega,show 2≤j*w+i+2 by omega,true_and]
    have bounded : j*w+i≤340250525752/240 := by omega
    rw [row_reverse _ _ _ bounded,rows_whole _ _ _ _ bounded,isWord,segment_bit]
    simp only [weights,decide_eq_true hi,Bool.true_and]
  change _=word.bitIndices.length
  rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word))]
  apply congrArg Finset.card
  ext i
  rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
  by_cases hi : i<w
  · simp only [hi,true_and,correspondence i hi]
  · simp [hi,isWord,segment_bit]

/-- Weights beyond the high end of a word contribute no set bits in it. -/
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
end
section
namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand
end
section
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
end
section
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
end
section
namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

def heavy : List ℕ := [1397421386, 1368271485, 1325404700, 1269825410, 1242700611, 1202831123, 1163928766, 1113536148, 1052867449, 1006145595, 949950439, 906716613, 875272801, 854769496, 795416501, 785833279, 757602647, 730139562, 712250315, 703429984, 660550758, 611718133, 603850478, 588343089, 565644440, 543609010, 536408990, 515237580, 494699149, 461840496, 442928057, 436754938, 418622279, 401060175, 373025107, 356925699, 311742141, 307000902, 279679019, 266723142, 258339575, 242166869, 234371394, 219346552, 198178383, 191475284, 188188231, 181741270, 169345680, 160473625, 154755766, 146467188, 143779788, 130893217, 128423603, 116595554, 107737340, 103502487, 95408521, 89656928, 85969737, 80653661, 75588028, 69209634, 64697512, 61814515, 60409697, 53741324, 50015053, 42075163, 39991354, 38978966, 37011975, 30708545, 26726033, 25978498, 24530581, 22473252, 21817143, 19934794, 18176960, 16538025, 14055844]
def light : List ℕ := [13595036, 12280398, 11458577, 11063491, 10304056, 8258831, 6534330, 6275577, 5781200, 5545264, 4472013, 4277607, 3732271, 3240818, 2941299, 2531555, 2166190, 2053685, 1555421, 1467814, 1227083, 1083936, 679364, 588159, 546165, 468962, 433585, 368872, 261426, 197743, 162292, 118326, 105882, 83963, 57691, 50489, 32877, 20332, 14245, 11774, 7809, 3848, 2947, 1166, 543, 348, 119, 61, 10]

theorem weights_split : weights=heavy++light := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel


end PrimeFourthBand
end
section
namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput
end
section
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
end
section
namespace Pure52
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([157246038,177180822])
def s2 := mk 61 ([135428956,157246089,177180822])
def s3 := mk 119 ([112955823,135429065,157246147,177180822])
def s4 := mk 348 ([88425590,112956161,135429352,157246376,177180822])
def s5 := mk 543 ([62447635,88426123,112956643,135429776,157246571,177180822])
def s6 := mk 1166 ([35722768,62448791,88427228,112957690,135430594,157247194,177180822])
def s7 := mk 2947 ([5017170,35725705,62451677,88430056,112960289,135432998,157248975,177180822])
def s8 := mk 3848 ([0,5021008,35729492,62455406,88433556,112963594,135435680,157249876,177180822])
def s9 := mk 7809 ([0,0,5028756,35737182,62462867,88440822,112970237,135440542,157253837,177180822])
def s10 := mk 11774 ([0,0,0,5040411,35748608,62474098,88451430,112979064,135448468,157257802,177180822])
def s11 := mk 14245 (List.replicate 4 0 ++ [5054308,35762310,62487177,88462728,112989461,135454904,157260273,177180822])
def s12 := mk 20332 (List.replicate 5 0 ++ [5074097,35781476,62504562,88479212,113001984,135463462,157266360,177180822])
def s13 := mk 32877 (List.replicate 6 0 ++ [5105808,35811406,62533591,88504280,113023087,135482094,157278905,177180822])
def s14 := mk 50489 (List.replicate 7 0 ++ [5153350,35858047,62576271,88542995,113059331,135512251,157296517,177180822])
def s15 := mk 57691 (List.replicate 8 0 ++ [5207193,35907929,62622188,88586441,113096690,135537065,157303719,177180822])
def s16 := mk 83963 (List.replicate 9 0 ++ [5283347,35980118,62691906,88650072,113147776,135570539,157329991,177180822])
def s17 := mk 105882 (List.replicate 10 0 ++ [5377455,36071755,62777456,88723077,113203169,135618730,157351910,177180822])
def s18 := mk 118326 (List.replicate 11 0 ++ [5481536,36169749,62862905,88790914,113263804,135653093,157364354,177180822])
def s19 := mk 162292 (List.replicate 12 0 ++ [5623496,36299164,62974708,88895515,113342133,135709503,157408320,177180822])
def s20 := mk 197743 (List.replicate 13 0 ++ [5788362,36446418,63114760,89009295,113433994,135788920,157443771,177180822])
def s21 := mk 261426 (List.replicate 14 0 ++ [5999299,36650153,63292223,89164839,113577094,135888054,157507454,177180822])
def s22 := mk 368872 (List.replicate 15 0 ++ [6310480,36935062,63555213,89415385,113783674,136059183,157614900,177180822])
def s23 := mk 433585 (List.replicate 16 0 ++ [6660102,37262765,63870472,89686678,114019516,136231342,157679613,177180822])
def s24 := mk 468962 (List.replicate 17 0 ++ [7023182,37613401,64177142,89957897,114227052,136331432,157714990,177180822])
def s25 := mk 546165 (List.replicate 18 0 ++ [7451021,37997274,64525564,90242636,114404345,136444012,157792193,177180822])
def s26 := mk 588159 (List.replicate 19 0 ++ [7876888,38387690,64852297,90461923,114558919,136563209,157834187,177180822])
def s27 := mk 679364 (List.replicate 20 0 ++ [8358509,38805628,65162789,90707702,114769321,136696408,157925392,177180822])
def s28 := mk 1083936 (List.replicate 21 0 ++ [9181019,39520692,65813140,91322676,115307092,137192185,158329964,177180822])
def s29 := mk 1227083 (List.replicate 22 0 ++ [10039230,40314190,66571261,92003594,115946016,137739904,158473111,177180822])
def s30 := mk 1467814 (List.replicate 23 0 ++ [11073459,41313042,67492910,92883249,116734466,138123782,158713842,177180822])
def s31 := mk 1555421 (List.replicate 24 0 ++ [12159918,42322298,68460172,93759306,117205951,138452120,158801449,177180822])
def s32 := mk 2053685 (List.replicate 25 0 ++ [13667438,43787824,69834493,94729055,118032553,139037991,159299713,177180822])
def s33 := mk 2166190 (List.replicate 26 0 ++ [15245469,45274650,70916747,95668162,118730929,139648760,159412218,177180822])
def s34 := mk 2531555 (List.replicate 27 0 ++ [17097660,46722269,72221219,96731903,119707063,140126630,159777583,177180822])
def s35 := mk 2941299 (List.replicate 28 0 ++ [18955023,48436485,73694704,98117781,120594677,140901739,160187327,177180822])
def s36 := mk 3240818 (List.replicate 29 0 ++ [20968758,50209489,75380101,99304914,121669305,141611002,160486846,177180822])
def s37 := mk 3732271 (List.replicate 30 0 ++ [23233215,52386339,77058687,100870995,122870021,142401974,160978299,177180822])
def s38 := mk 4277607 (List.replicate 31 0 ++ [25955401,54610261,79170104,102617047,124206329,143438763,161523635,177180822])
def s39 := mk 4472013 (List.replicate 32 0 ++ [28373729,56916084,81110562,104147761,125437524,144178505,161718041,177180822])
def s40 := mk 5545264 (List.replicate 33 0 ++ [31752803,59929793,83714527,106452207,127250517,145446162,162791292,177180822])
def s41 := mk 5781200 (List.replicate 33 0 ++ [522028,35002448,62769694,86254909,108501136,128754110,146755349,163027228,177180822])
def s42 := mk 6275577 (List.replicate 34 0 ++ [4266050,38336726,65804453,88798215,110499106,130557674,147485662,163521605,177180822])
def s43 := mk 6534330 (List.replicate 35 0 ++ [7859081,41630238,68606512,91054938,112561423,131546740,148238792,163780358,177180822])
def s44 := mk 8258831 (List.replicate 36 0 ++ [12877094,46156798,72587736,94841756,115274990,134024371,150222046,165504859,177180822])
def s45 := mk 10304056 (List.replicate 37 0 ++ [19448879,52183247,78419779,99600548,119797846,138052850,153991772,167550084,177180822])
def s46 := mk 11063491 (List.replicate 38 0 ++ [26234763,58774725,83938006,104882839,124585760,142582011,156796432,168309519,177180822])
def s47 := mk 11458577 (List.replicate 39 0 ++ [33221327,64688038,89615383,110065839,129510007,145781757,157950953,168704605,177180822])
def s48 := mk 12280398 (List.replicate 39 0 ++ [6522759,39956461,71187236,95620204,115811907,133531574,147758099,159167860,169526426,177180822])
def s49 := mk 13595036 (List.replicate 40 0 ++ [14572531,47770297,78506695,102680910,121148112,136822554,150289644,161304319,170841064,177180822])
def s50 := mk 14055844 (List.replicate 41 0 ++ [22847175,55550564,86028209,108477923,124899900,139814907,152886911,163079765,171301872,177180822])
def s51 := mk 16538025 (List.replicate 42 0 ++ [33109623,65554259,94307403,114711892,130374434,144894355,157144538,166022754,173784053,177180822])
def s52 := mk 18176960 (List.replicate 42 0 ++ [11295229,44752253,75472388,102180307,121825361,137092817,150790917,161726462,170143870,175422988,177180822])
def s53 := mk 19934794 (List.replicate 43 0 ++ [24695693,56428216,85103126,111051610,130301578,144747213,157130675,167605412,173540639,177180822,0])
def s54 := mk 21817143 (List.replicate 43 0 ++ [4437673,38254005,67941303,95856778,121410176,139838323,152969320,164891974,172884530,177180822,0,0])
def s55 := mk 22473252 (List.replicate 44 0 ++ [18652094,50423201,79351064,106871453,131603030,148716539,161386728,170827201,177180822,0,0,0])
def s56 := mk 24530581 (List.replicate 45 0 ++ [32878619,63890291,92423068,119121636,142538575,159191276,169379284,177180822] ++ List.replicate 4 0)
def s57 := mk 25978498 (List.replicate 45 0 ++ [8842064,47793626,78410212,106121168,131505098,154461229,168631749,177180822] ++ List.replicate 5 0)
def s58 := mk 26726033 (List.replicate 46 0 ++ [24504606,63061082,92855847,119252165,144175287,164649237,177180822] ++ List.replicate 6 0)
def s59 := mk 30708545 (List.replicate 46 0 ++ [1471827,43754574,81489229,109969356,135904866,158345807,177180822] ++ List.replicate 7 0)
def s60 := mk 37011975 (List.replicate 47 0 ++ [27025225,68486151,104906168,132925487,156378816,177180822] ++ List.replicate 8 0)
def s61 := mk 38978966 (List.replicate 47 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822] ++ List.replicate 9 0)
def s62 := mk 39991354 (List.replicate 48 0 ++ [33305450,80120111,119805591,153282619,177180822] ++ List.replicate 10 0)
def s63 := mk 42075163 (List.replicate 48 0 ++ [13566098,61785577,108139430,145342729,177180822] ++ List.replicate 11 0)
def s64 := mk 50015053 (List.replicate 49 0 ++ [49986115,97744786,141616458,177180822] ++ List.replicate 12 0)
def s65 := mk 53741324 (List.replicate 49 0 ++ [39029927,89671595,134948085,177180822] ++ List.replicate 13 0)
def s66 := mk 60409697 (List.replicate 49 0 ++ [30229990,85383780,133543267,177180822] ++ List.replicate 14 0)
def s67 := mk 61814515 (List.replicate 49 0 ++ [16456477,77988661,130660270,177180822] ++ List.replicate 15 0)
def s68 := mk 64697512 (List.replicate 49 0 ++ [500328,67098145,126148148,177180822] ++ List.replicate 16 0)
def s69 := mk 69209634 (List.replicate 50 0 ++ [55654118,119769754,177180822] ++ List.replicate 17 0)
def s70 := mk 75588028 (List.replicate 50 0 ++ [45272409,114704121,177180822] ++ List.replicate 18 0)
def s71 := mk 80653661 (List.replicate 50 0 ++ [36269142,109388045,177180822] ++ List.replicate 19 0)
def s72 := mk 85969737 (List.replicate 50 0 ++ [26830358,105700854,177180822] ++ List.replicate 20 0)
def s73 := mk 89656928 (List.replicate 50 0 ++ [12984799,99949261,177180822] ++ List.replicate 21 0)
def s74 := mk 95408521 (List.replicate 50 0 ++ [655980,91855295,177180822] ++ List.replicate 22 0)
def s75 := mk 103502487 (List.replicate 51 0 ++ [87620442,177180822] ++ List.replicate 23 0)
def s76 := mk 107737340 (List.replicate 51 0 ++ [78762228,177180822] ++ List.replicate 23 0)
def s77 := mk 116595554 (List.replicate 51 0 ++ [66934179,177180822] ++ List.replicate 23 0)
def s78 := mk 128423603 (List.replicate 51 0 ++ [64464565,177180822] ++ List.replicate 23 0)
def s79 := mk 130893217 (List.replicate 51 0 ++ [51577994,177180822] ++ List.replicate 23 0)
def s80 := mk 143779788 (List.replicate 51 0 ++ [48890594,177180822] ++ List.replicate 23 0)
def s81 := mk 146467188 (List.replicate 51 0 ++ [40602016,177180822] ++ List.replicate 23 0)
def s82 := mk 154755766 (List.replicate 51 0 ++ [34884157,177180822] ++ List.replicate 23 0)
def s83 := mk 160473625 (List.replicate 51 0 ++ [26012102,177180822] ++ List.replicate 23 0)
def s84 := mk 169345680 (List.replicate 51 0 ++ [13616512,177180822] ++ List.replicate 23 0)
def s85 := mk 181741270 (List.replicate 51 0 ++ [7169551,177180822] ++ List.replicate 23 0)
def s86 := mk 188188231 (List.replicate 51 0 ++ [3882498,177180822] ++ List.replicate 23 0)
def s87 := mk 191475284 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s88 := mk 198178383 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s89 := mk 219346552 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s90 := mk 234371394 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s91 := mk 242166869 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s92 := mk 258339575 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s93 := mk 266723142 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s94 := mk 279679019 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s95 := mk 307000902 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s96 := mk 311742141 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s97 := mk 356925699 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s98 := mk 373025107 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s99 := mk 401060175 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s100 := mk 418622279 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s101 := mk 436754938 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s102 := mk 442928057 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s103 := mk 461840496 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s104 := mk 494699149 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s105 := mk 515237580 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s106 := mk 536408990 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s107 := mk 543609010 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s108 := mk 565644440 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s109 := mk 588343089 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s110 := mk 603850478 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s111 := mk 611718133 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s112 := mk 660550758 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s113 := mk 703429984 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s114 := mk 712250315 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s115 := mk 730139562 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s116 := mk 757602647 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s117 := mk 785833279 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s118 := mk 795416501 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s119 := mk 854769496 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s120 := mk 875272801 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s121 := mk 906716613 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s122 := mk 949950439 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s123 := mk 1006145595 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s124 := mk 1052867449 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s125 := mk 1113536148 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s126 := mk 1163928766 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s127 := mk 1202831123 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s128 := mk 1242700611 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s129 := mk 1269825410 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s130 := mk 1325404700 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s131 := mk 1368271485 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def s132 := mk 1397421386 (List.replicate 52 0 ++ [177180822] ++ List.replicate 23 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(177180822,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(177180822,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(177180822,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(177180822,0)] steps=true := both1.2
end Pure52
end
section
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
end
section
namespace PrimeFourthCover
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 32000000 8 seedList)[8]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem seed_check :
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
namespace PrimeFourthCover
def values48 : List (ℕ×List ℕ) := [(88755770,[263, 269, 271, 277]),(104216543,[263, 269, 271, 313]),(120023842,[263, 269, 277, 337]),(135492152,[263, 269, 277, 359]),(150194926,[263, 269, 271, 379]),(164542600,[263, 271, 283, 389]),(180197822,[263, 269, 293, 401]),(195118406,[263, 269, 271, 421]),(210692377,[263, 269, 271, 433]),(224698814,[263, 269, 271, 443]),(240537088,[263, 277, 283, 449]),(255700473,[263, 269, 271, 463]),(271294974,[263, 271, 293, 467]),(287076987,[263, 269, 281, 479]),(302849364,[263, 269, 283, 487]),(318788706,[263, 281, 293, 491]),(334453577,[263, 269, 281, 503]),(348813098,[263, 271, 283, 509]),(364162228,[263, 271, 317, 509]),(380128685,[263, 271, 281, 523]),(395569241,[263, 269, 317, 523]),(411396757,[263, 281, 337, 523]),(426059778,[263, 271, 283, 541]),(441503077,[263, 269, 283, 547]),(457508316,[263, 271, 317, 547]),(473520657,[263, 269, 293, 557]),(487756358,[263, 271, 283, 563]),(503693565,[263, 271, 277, 569]),(519549894,[263, 281, 293, 571]),(534957087,[263, 271, 293, 577]),(550576486,[263, 283, 317, 577]),(565890557,[263, 277, 283, 587]),(581520098,[263, 269, 277, 593]),(596980871,[263, 269, 313, 593]),(612743089,[263, 271, 283, 601]),(628092219,[263, 271, 317, 601]),(643013812,[263, 283, 293, 607]),(657477168,[263, 271, 283, 613]),(672984557,[263, 271, 283, 617]),(688339970,[263, 281, 293, 619]),(704141232,[263, 271, 331, 619]),(718823691,[263, 271, 353, 619]),(733667349,[263, 271, 293, 631]),(749286748,[263, 283, 317, 631]),(764773319,[263, 271, 349, 631]),(780728285,[263, 269, 283, 643]),(796422080,[263, 269, 277, 647]),(811882853,[263, 269, 313, 647]),(826736726,[263, 271, 283, 653]),(842085856,[263, 271, 317, 653]),(857024687,[263, 277, 283, 659]),(872785873,[263, 283, 293, 661]),(887839600,[263, 271, 331, 661]),(902522059,[263, 271, 353, 661]),(918478208,[263, 271, 373, 661]),(934189517,[263, 271, 307, 673]),(948389392,[263, 271, 293, 677]),(964008791,[263, 283, 317, 677]),(979833204,[263, 271, 293, 683]),(995452603,[263, 283, 317, 683]),(1010939174,[263, 271, 349, 683]),(1026572276,[263, 281, 293, 691]),(1042373538,[263, 271, 331, 691]),(1057055997,[263, 271, 353, 691]),(1072428113,[263, 269, 277, 701]),(1087888886,[263, 269, 313, 701]),(1102294965,[263, 271, 337, 701]),(1117092638,[263, 269, 271, 709]),(1132287470,[263, 271, 307, 709]),(1147347877,[263, 277, 331, 709]),(1162030336,[263, 277, 353, 709]),(1177761337,[263, 269, 271, 719]),(1192956169,[263, 271, 307, 719]),(1208016576,[263, 277, 331, 719]),(1222699035,[263, 277, 353, 719]),(1237045357,[263, 271, 293, 727]),(1252664756,[263, 283, 317, 727]),(1267056312,[263, 269, 271, 733])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c48 : chain 48 1417710523 231592050 values48=true := by decide +kernel
def values49 : List (ℕ×List ℕ) := [(114734268,[263, 269, 271, 277, 281]),(130195041,[263, 269, 271, 281, 313]),(144692546,[263, 269, 271, 283, 337]),(160160856,[263, 269, 271, 283, 359]),(176173424,[263, 269, 271, 281, 379]),(190342255,[263, 269, 271, 293, 389]),(205351324,[263, 269, 271, 277, 409]),(221096904,[263, 269, 271, 281, 421]),(236670875,[263, 269, 271, 281, 433]),(251424847,[263, 269, 271, 283, 443]),(266992852,[263, 271, 277, 293, 449]),(282426506,[263, 269, 271, 283, 463]),(298021007,[263, 271, 283, 293, 467]),(313803020,[263, 269, 281, 283, 479]),(329305128,[263, 269, 271, 293, 487]),(343404033,[263, 269, 271, 307, 491]),(357674364,[263, 269, 271, 283, 503]),(373343679,[263, 271, 277, 283, 509]),(388692809,[263, 271, 277, 317, 509]),(402693363,[263, 269, 271, 283, 523]),(418042493,[263, 269, 271, 317, 523]),(433961435,[263, 269, 283, 337, 523]),(449934250,[263, 269, 277, 283, 541]),(463976329,[263, 269, 271, 283, 547]),(479325459,[263, 269, 271, 317, 547]),(494724835,[263, 271, 277, 283, 557]),(509573501,[263, 269, 271, 283, 563]),(525510708,[263, 269, 271, 277, 569]),(541367037,[263, 269, 281, 293, 571]),(556774230,[263, 269, 271, 293, 577]),(572393629,[263, 269, 283, 317, 577]),(588363809,[263, 271, 277, 283, 587]),(603993350,[263, 269, 271, 277, 593]),(619454123,[263, 269, 271, 313, 593]),(634560232,[263, 269, 271, 283, 601]),(649909362,[263, 269, 271, 317, 601]),(665487064,[263, 271, 283, 293, 607]),(681351640,[263, 269, 277, 283, 613]),(696859029,[263, 269, 277, 283, 617]),(711560757,[263, 271, 283, 293, 619]),(725958375,[263, 269, 271, 331, 619]),(740640834,[263, 269, 271, 353, 619]),(755484492,[263, 269, 271, 293, 631]),(771103891,[263, 269, 283, 317, 631]),(786590462,[263, 269, 271, 349, 631]),(802454002,[263, 269, 271, 281, 643]),(816466858,[263, 269, 271, 313, 643]),(831376726,[263, 269, 271, 307, 647]),(846358417,[263, 269, 271, 277, 653]),(861819190,[263, 269, 271, 313, 653]),(876784501,[263, 269, 271, 283, 659]),(892407564,[263, 269, 277, 293, 661]),(906625743,[263, 271, 283, 317, 661]),(921456205,[263, 269, 271, 349, 661]),(937287047,[263, 269, 277, 367, 661]),(953208476,[263, 269, 281, 293, 673]),(968937461,[263, 271, 277, 283, 677]),(984286591,[263, 271, 277, 317, 677]),(999725164,[263, 269, 277, 283, 683]),(1015730403,[263, 271, 277, 317, 683]),(1031351499,[263, 269, 271, 347, 683]),(1046941502,[263, 269, 277, 293, 691]),(1061159681,[263, 271, 283, 317, 691]),(1075990143,[263, 269, 271, 349, 691]),(1091820985,[263, 269, 277, 367, 691]),(1107382759,[263, 269, 271, 307, 701]),(1123099275,[263, 271, 277, 331, 701]),(1138573542,[263, 269, 281, 353, 701]),(1154104613,[263, 269, 271, 307, 709]),(1169821129,[263, 271, 277, 331, 709]),(1185295396,[263, 269, 281, 353, 709]),(1201251545,[263, 269, 281, 373, 709]),(1216740303,[263, 269, 271, 311, 719]),(1231502661,[263, 269, 271, 337, 719]),(1246970971,[263, 269, 271, 359, 719]),(1262367746,[263, 269, 281, 293, 727])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c49 : chain 49 1417710523 257570548 values49=true := by decide +kernel
def values50 : List (ℕ×List ℕ) := [(141460301,[263, 269, 271, 277, 281, 283]),(156809431,[263, 269, 271, 277, 281, 317]),(172728373,[263, 269, 277, 281, 283, 337]),(188673949,[263, 269, 271, 277, 293, 359]),(204391196,[263, 269, 271, 277, 281, 383]),(218984290,[263, 269, 271, 277, 283, 397]),(233525274,[263, 269, 271, 281, 283, 409]),(247822937,[263, 269, 271, 281, 283, 421]),(263396908,[263, 269, 271, 281, 283, 433]),(277403345,[263, 269, 271, 281, 283, 443]),(293062776,[263, 269, 277, 283, 293, 449]),(308405004,[263, 269, 271, 281, 283, 463]),(323946128,[263, 269, 271, 277, 307, 467]),(338810867,[263, 269, 271, 277, 293, 479]),(353835709,[263, 269, 271, 277, 293, 487]),(369382531,[263, 269, 271, 281, 307, 491]),(383652862,[263, 269, 271, 281, 283, 503]),(399143334,[263, 269, 271, 277, 293, 509]),(414762733,[263, 269, 277, 283, 317, 509]),(430729190,[263, 269, 277, 281, 283, 523]),(444768526,[263, 269, 271, 283, 317, 523]),(460417199,[263, 269, 271, 293, 337, 523]),(476390014,[263, 269, 271, 277, 293, 541]),(492012156,[263, 269, 277, 281, 283, 547]),(506051492,[263, 269, 271, 283, 317, 547]),(521972407,[263, 269, 271, 281, 293, 557]),(537609328,[263, 269, 277, 281, 283, 563]),(552236741,[263, 269, 271, 277, 283, 569]),(568093070,[263, 269, 281, 283, 293, 571]),(583500263,[263, 269, 271, 283, 293, 577]),(598849393,[263, 269, 271, 293, 317, 577]),(614163464,[263, 269, 271, 277, 293, 587]),(629971848,[263, 269, 271, 277, 281, 593]),(645432621,[263, 269, 271, 281, 313, 593]),(660538730,[263, 269, 271, 281, 283, 601]),(675887860,[263, 269, 271, 281, 317, 601]),(691412185,[263, 269, 271, 277, 307, 607]),(707330138,[263, 269, 277, 281, 283, 613]),(723314793,[263, 269, 271, 277, 293, 617]),(738933795,[263, 269, 271, 281, 307, 619]),(754215227,[263, 269, 271, 277, 337, 619]),(769683537,[263, 269, 271, 277, 359, 619]),(784923963,[263, 271, 277, 283, 293, 631]),(800769498,[263, 269, 271, 281, 331, 631]),(816199492,[263, 269, 271, 283, 353, 631]),(831714630,[263, 269, 271, 277, 293, 643]),(847069282,[263, 269, 271, 281, 283, 647]),(862418412,[263, 269, 271, 281, 317, 647]),(877066962,[263, 269, 271, 277, 293, 653]),(892686361,[263, 269, 277, 283, 317, 653]),(907493046,[263, 269, 271, 283, 293, 659]),(923151237,[263, 269, 271, 277, 311, 661]),(937913595,[263, 269, 271, 277, 337, 661]),(953381905,[263, 269, 271, 277, 359, 661]),(969078713,[263, 269, 277, 283, 373, 661]),(984964537,[263, 269, 271, 281, 313, 673]),(1000437814,[263, 269, 281, 283, 293, 677]),(1016239076,[263, 269, 271, 283, 331, 677]),(1031881626,[263, 269, 281, 283, 293, 683]),(1047682888,[263, 269, 271, 283, 331, 683]),(1062365347,[263, 269, 271, 283, 353, 683]),(1077685175,[263, 269, 271, 277, 311, 691]),(1092447533,[263, 269, 271, 277, 337, 691]),(1107915843,[263, 269, 271, 277, 359, 691]),(1123075315,[263, 269, 271, 281, 283, 701]),(1138424445,[263, 269, 271, 281, 317, 701]),(1154343387,[263, 269, 281, 283, 337, 701]),(1169797169,[263, 269, 271, 281, 283, 709]),(1185146299,[263, 269, 271, 281, 317, 709]),(1201065241,[263, 269, 281, 283, 337, 709]),(1217010817,[263, 269, 271, 293, 359, 709]),(1233000463,[263, 269, 271, 277, 293, 719]),(1248619862,[263, 269, 277, 283, 317, 719]),(1264106433,[263, 269, 271, 277, 349, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c50 : chain 50 1417710523 284296581 values50=true := by decide +kernel
def values51 : List (ℕ×List ℕ) := [(172168846,[263, 269, 271, 277, 281, 283, 293]),(187517976,[263, 269, 271, 277, 281, 293, 317]),(203274816,[263, 269, 271, 277, 281, 283, 349]),(217048329,[263, 269, 271, 277, 281, 283, 367]),(231117229,[263, 269, 271, 277, 281, 283, 383]),(244962788,[263, 269, 271, 277, 281, 283, 397]),(258055855,[263, 269, 271, 277, 281, 283, 409]),(272353518,[263, 269, 271, 277, 281, 283, 421]),(287927489,[263, 269, 271, 277, 281, 283, 433]),(301933926,[263, 269, 271, 277, 281, 283, 443]),(316983945,[263, 269, 271, 281, 283, 293, 449]),(332935585,[263, 269, 271, 277, 281, 283, 463]),(348530086,[263, 271, 277, 281, 283, 293, 467]),(360806853,[263, 269, 271, 277, 281, 283, 479]),(375831695,[263, 269, 271, 277, 281, 283, 487]),(389805134,[263, 269, 271, 281, 283, 293, 491]),(404529923,[263, 269, 271, 277, 283, 293, 499]),(420436376,[263, 269, 271, 277, 281, 311, 503]),(435152176,[263, 269, 271, 277, 283, 313, 509]),(448461203,[263, 269, 271, 277, 281, 283, 521]),(464235919,[263, 269, 271, 277, 283, 307, 523]),(480217733,[263, 269, 271, 277, 281, 337, 523]),(495686043,[263, 269, 271, 277, 281, 359, 523]),(511651321,[263, 269, 271, 277, 281, 313, 541]),(527485876,[263, 269, 271, 277, 283, 311, 547]),(542520476,[263, 269, 271, 277, 281, 283, 557]),(557869606,[263, 269, 271, 277, 281, 317, 557]),(573347901,[263, 269, 271, 277, 281, 313, 563]),(589118405,[263, 269, 271, 277, 283, 293, 571]),(603300797,[263, 269, 271, 277, 281, 283, 577]),(618649927,[263, 269, 271, 277, 281, 317, 577]),(634568869,[263, 269, 277, 281, 283, 337, 577]),(650172306,[263, 269, 271, 277, 283, 313, 587]),(665589283,[263, 271, 277, 281, 283, 293, 593]),(677869291,[263, 269, 271, 277, 281, 283, 599]),(693304604,[263, 269, 277, 281, 283, 293, 601]),(707104741,[263, 269, 271, 277, 281, 283, 607]),(722453871,[263, 269, 271, 277, 281, 317, 607]),(738038683,[263, 269, 277, 281, 283, 293, 613]),(753178434,[263, 269, 271, 277, 281, 283, 619]),(768527564,[263, 269, 271, 277, 281, 317, 619]),(784446506,[263, 269, 277, 281, 283, 337, 619]),(800392082,[263, 269, 271, 277, 293, 359, 619]),(816023915,[263, 269, 271, 277, 283, 313, 631]),(831221802,[263, 269, 271, 281, 283, 337, 631]),(844890285,[263, 269, 271, 277, 281, 283, 641]),(859888580,[263, 269, 271, 281, 283, 293, 643]),(875582375,[263, 269, 271, 277, 281, 293, 647]),(891201774,[263, 269, 277, 281, 283, 317, 647]),(905240912,[263, 269, 271, 281, 283, 293, 653]),(920590042,[263, 269, 271, 281, 293, 317, 653]),(936184982,[263, 271, 277, 281, 283, 293, 659]),(950889658,[263, 269, 271, 277, 283, 313, 661]),(966087545,[263, 269, 271, 281, 283, 337, 661]),(981555855,[263, 269, 271, 281, 283, 359, 661]),(996229797,[263, 269, 271, 277, 281, 283, 673]),(1011578927,[263, 269, 271, 277, 281, 317, 673]),(1027019044,[263, 269, 271, 277, 281, 307, 677]),(1042217574,[263, 269, 271, 281, 283, 331, 677]),(1057068316,[263, 271, 277, 281, 283, 293, 683]),(1072213469,[263, 269, 271, 277, 283, 331, 683]),(1086895928,[263, 269, 271, 277, 283, 353, 683]),(1102444217,[263, 269, 271, 277, 283, 307, 691]),(1118426031,[263, 269, 271, 277, 281, 337, 691]),(1133894341,[263, 269, 271, 277, 281, 359, 691]),(1147605896,[263, 269, 271, 277, 281, 283, 701]),(1162955026,[263, 269, 271, 277, 281, 317, 701]),(1178873968,[263, 269, 277, 281, 283, 337, 701]),(1194327750,[263, 269, 271, 277, 281, 283, 709]),(1209676880,[263, 269, 271, 277, 281, 317, 709]),(1225595822,[263, 269, 277, 281, 283, 337, 709]),(1241541398,[263, 269, 271, 277, 293, 359, 709]),(1254996449,[263, 269, 271, 277, 281, 283, 719]),(1270345579,[263, 269, 271, 277, 281, 317, 719])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c51 : chain 51 1417710523 315005126 values51=true := by decide +kernel
def values52 : List (ℕ×List ℕ) := [(209180821,[263, 269, 271, 277, 281, 283, 293, 307]),(222183899,[263, 269, 271, 277, 281, 283, 293, 331]),(236866358,[263, 269, 271, 277, 281, 283, 293, 353]),(252822507,[263, 269, 271, 277, 281, 283, 293, 373]),(267577367,[263, 269, 271, 277, 281, 283, 293, 389]),(279906186,[263, 269, 271, 277, 281, 283, 293, 401]),(295067830,[263, 269, 271, 277, 281, 283, 307, 409]),(309365493,[263, 269, 271, 277, 281, 283, 307, 421]),(324939464,[263, 269, 271, 277, 281, 283, 307, 433]),(340912892,[263, 269, 271, 277, 281, 283, 311, 443]),(353910116,[263, 269, 271, 277, 281, 283, 293, 457]),(363644130,[263, 269, 271, 277, 281, 283, 293, 463]),(379630038,[263, 269, 271, 277, 281, 283, 313, 467]),(391515398,[263, 269, 271, 277, 281, 283, 293, 479]),(406540240,[263, 269, 271, 277, 281, 283, 293, 487]),(420639145,[263, 269, 271, 277, 281, 283, 307, 491]),(430508421,[263, 269, 271, 277, 281, 283, 293, 499]),(445195418,[263, 269, 271, 277, 281, 283, 307, 503]),(461130674,[263, 269, 271, 277, 281, 283, 313, 509]),(474880644,[263, 269, 271, 277, 281, 283, 337, 509]),(490214417,[263, 269, 271, 277, 281, 283, 307, 523]),(503217495,[263, 269, 271, 277, 281, 283, 331, 523]),(517899954,[263, 269, 271, 277, 281, 283, 353, 523]),(529094545,[263, 269, 271, 277, 281, 283, 293, 541]),(544443675,[263, 269, 271, 277, 281, 293, 317, 541]),(556560571,[263, 269, 271, 277, 281, 283, 317, 547]),(572209244,[263, 269, 271, 277, 281, 293, 337, 547]),(584595639,[263, 269, 271, 277, 281, 283, 317, 557]),(600073934,[263, 269, 271, 277, 281, 283, 313, 563]),(615096903,[263, 269, 271, 277, 281, 283, 293, 571]),(630446033,[263, 269, 271, 277, 281, 293, 317, 571]),(645375960,[263, 269, 271, 277, 281, 283, 317, 577]),(661024633,[263, 269, 271, 277, 281, 293, 337, 577]),(676150804,[263, 269, 271, 277, 281, 283, 313, 587]),(687406426,[263, 269, 271, 277, 281, 283, 293, 593]),(702755556,[263, 269, 271, 277, 281, 293, 317, 593]),(715777856,[263, 269, 271, 277, 281, 283, 293, 601]),(731126986,[263, 269, 271, 277, 281, 293, 317, 601]),(747096095,[263, 269, 271, 277, 281, 283, 313, 607]),(760511935,[263, 269, 271, 277, 281, 283, 293, 613]),(776019324,[263, 269, 271, 277, 281, 283, 293, 617]),(790190409,[263, 269, 271, 277, 281, 283, 307, 619]),(803193487,[263, 269, 271, 277, 281, 283, 331, 619]),(817875946,[263, 269, 271, 277, 281, 283, 353, 619]),(832719604,[263, 269, 271, 277, 281, 283, 293, 631]),(848068734,[263, 269, 271, 277, 281, 293, 317, 631]),(863825574,[263, 269, 271, 277, 281, 283, 349, 631]),(875598830,[263, 269, 271, 277, 281, 283, 293, 641]),(890722591,[263, 269, 271, 277, 281, 283, 307, 643]),(902308408,[263, 269, 271, 277, 281, 283, 293, 647]),(917657538,[263, 269, 271, 277, 281, 293, 317, 647]),(929771493,[263, 269, 271, 277, 281, 283, 293, 653]),(945120623,[263, 269, 271, 277, 281, 293, 317, 653]),(958002125,[263, 269, 271, 277, 281, 283, 293, 659]),(973888777,[263, 269, 271, 277, 281, 283, 307, 661]),(986891855,[263, 269, 271, 277, 281, 283, 331, 661]),(1001574314,[263, 269, 271, 277, 281, 283, 353, 661]),(1017530463,[263, 269, 271, 277, 281, 283, 373, 661]),(1033241772,[263, 269, 271, 277, 281, 283, 307, 673]),(1047441647,[263, 269, 271, 277, 281, 283, 293, 677]),(1062790777,[263, 269, 271, 277, 281, 293, 317, 677]),(1078547617,[263, 269, 271, 277, 281, 283, 349, 677]),(1094234589,[263, 269, 271, 277, 281, 293, 317, 683]),(1109991429,[263, 269, 271, 277, 281, 283, 349, 683]),(1122119285,[263, 269, 271, 277, 281, 283, 293, 691]),(1137468415,[263, 269, 271, 277, 281, 293, 317, 691]),(1153225255,[263, 269, 271, 277, 281, 283, 349, 691]),(1166998768,[263, 269, 271, 277, 281, 283, 367, 691]),(1178314441,[263, 269, 271, 277, 281, 283, 293, 701]),(1193663571,[263, 269, 271, 277, 281, 293, 317, 701]),(1209420411,[263, 269, 271, 277, 281, 283, 349, 701]),(1225036295,[263, 269, 271, 277, 281, 283, 293, 709]),(1240385425,[263, 269, 271, 277, 281, 293, 317, 709]),(1256142265,[263, 269, 271, 277, 281, 283, 349, 709]),(1269915778,[263, 269, 271, 277, 281, 283, 367, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c52 : chain 52 1417710523 352017101 values52=true := by decide +kernel
def values53 : List (ℕ×List ℕ) := [(248159787,[263, 269, 271, 277, 281, 283, 293, 307, 311]),(262922145,[263, 269, 271, 277, 281, 283, 293, 307, 337]),(278390455,[263, 269, 271, 277, 281, 283, 293, 307, 359]),(292813861,[263, 269, 271, 277, 281, 283, 293, 313, 373]),(307568721,[263, 269, 271, 277, 281, 283, 293, 313, 389]),(321981349,[263, 269, 271, 277, 281, 283, 293, 317, 401]),(337604424,[263, 269, 271, 277, 281, 283, 293, 307, 419]),(352960609,[263, 269, 271, 277, 281, 283, 293, 307, 431]),(366915966,[263, 269, 271, 277, 281, 283, 293, 313, 439]),(381505880,[263, 269, 271, 277, 281, 283, 293, 313, 449]),(397369052,[263, 269, 271, 277, 281, 283, 293, 307, 461]),(412422392,[263, 269, 271, 277, 281, 283, 293, 317, 467]),(424088553,[263, 269, 271, 277, 281, 283, 293, 337, 467]),(439893991,[263, 269, 271, 277, 281, 283, 307, 317, 479]),(454327069,[263, 269, 271, 277, 281, 283, 293, 313, 491]),(469487387,[263, 269, 271, 277, 281, 283, 293, 311, 499]),(480967151,[263, 269, 271, 277, 281, 283, 293, 317, 503]),(493923028,[263, 269, 271, 277, 281, 283, 293, 317, 509]),(505589189,[263, 269, 271, 277, 281, 283, 293, 337, 509]),(520922962,[263, 269, 271, 277, 281, 283, 293, 307, 523]),(533926040,[263, 269, 271, 277, 281, 283, 293, 331, 523]),(548608499,[263, 269, 271, 277, 281, 283, 293, 353, 523]),(564564648,[263, 269, 271, 277, 281, 283, 293, 373, 523]),(579109598,[263, 269, 271, 277, 281, 283, 293, 331, 541]),(593572546,[263, 269, 271, 277, 281, 283, 307, 317, 547]),(607008468,[263, 269, 271, 277, 281, 283, 293, 349, 547]),(621607614,[263, 269, 271, 277, 281, 283, 307, 317, 557]),(632866288,[263, 269, 271, 277, 281, 283, 293, 317, 563]),(647902750,[263, 269, 271, 277, 281, 283, 293, 311, 569]),(663475496,[263, 269, 271, 277, 281, 283, 307, 317, 571]),(676084505,[263, 269, 271, 277, 281, 283, 293, 317, 577]),(687750666,[263, 269, 271, 277, 281, 283, 293, 337, 577]),(703218976,[263, 269, 271, 277, 281, 283, 293, 359, 577]),(716883048,[263, 269, 271, 277, 281, 283, 293, 331, 587]),(729481589,[263, 269, 271, 277, 281, 283, 293, 317, 593]),(741147750,[263, 269, 271, 277, 281, 283, 293, 337, 593]),(755769210,[263, 269, 271, 277, 281, 283, 293, 313, 601]),(769519180,[263, 269, 271, 277, 281, 283, 293, 337, 601]),(779888449,[263, 269, 271, 277, 281, 283, 293, 317, 607]),(791554610,[263, 269, 271, 277, 281, 283, 293, 337, 607]),(802587098,[263, 269, 271, 277, 281, 283, 293, 317, 613]),(818094487,[263, 269, 271, 277, 281, 283, 293, 317, 617]),(833902032,[263, 269, 271, 277, 281, 283, 293, 331, 619]),(848584491,[263, 269, 271, 277, 281, 283, 293, 353, 619]),(864540640,[263, 269, 271, 277, 281, 283, 293, 373, 619]),(874794767,[263, 269, 271, 277, 281, 283, 293, 317, 631]),(886460928,[263, 269, 271, 277, 281, 283, 293, 337, 631]),(901929238,[263, 269, 271, 277, 281, 283, 293, 359, 631]),(917673993,[263, 269, 271, 277, 281, 283, 293, 317, 641]),(932797754,[263, 269, 271, 277, 281, 283, 307, 317, 643]),(944383571,[263, 269, 271, 277, 281, 283, 293, 317, 647]),(956049732,[263, 269, 271, 277, 281, 283, 293, 337, 647]),(971846656,[263, 269, 271, 277, 281, 283, 293, 317, 653]),(983512817,[263, 269, 271, 277, 281, 283, 293, 337, 653]),(997993479,[263, 269, 271, 277, 281, 283, 293, 313, 659]),(1009660510,[263, 269, 271, 277, 281, 283, 293, 317, 661]),(1021326671,[263, 269, 271, 277, 281, 283, 293, 337, 661]),(1036794981,[263, 269, 271, 277, 281, 283, 293, 359, 661]),(1048239008,[263, 269, 271, 277, 281, 283, 293, 373, 661]),(1063950317,[263, 269, 271, 277, 281, 283, 293, 307, 673]),(1076953395,[263, 269, 271, 277, 281, 283, 293, 331, 673]),(1089516810,[263, 269, 271, 277, 281, 283, 293, 317, 677]),(1101182971,[263, 269, 271, 277, 281, 283, 293, 337, 677]),(1115897434,[263, 269, 271, 277, 281, 283, 293, 307, 683]),(1128900512,[263, 269, 271, 277, 281, 283, 293, 331, 683]),(1143582971,[263, 269, 271, 277, 281, 283, 293, 353, 683]),(1159131260,[263, 269, 271, 277, 281, 283, 293, 307, 691]),(1172134338,[263, 269, 271, 277, 281, 283, 293, 331, 691]),(1186816797,[263, 269, 271, 277, 281, 283, 293, 353, 691]),(1202772946,[263, 269, 271, 277, 281, 283, 293, 373, 691]),(1218305795,[263, 269, 271, 277, 281, 283, 293, 313, 701]),(1232055765,[263, 269, 271, 277, 281, 283, 293, 337, 701]),(1247524075,[263, 269, 271, 277, 281, 283, 293, 359, 701]),(1262048270,[263, 269, 271, 277, 281, 283, 293, 307, 709])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c53 : chain 53 1417710523 390996067 values53=true := by decide +kernel
def values54 : List (ℕ×List ℕ) := [(288151141,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313]),(302913499,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337]),(318381809,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359]),(334129524,[263, 269, 271, 277, 281, 283, 293, 307, 311, 379]),(349643884,[263, 269, 271, 277, 281, 283, 293, 313, 317, 389]),(364755341,[263, 269, 271, 277, 281, 283, 293, 307, 311, 409]),(380065392,[263, 269, 271, 277, 281, 283, 293, 307, 313, 421]),(395639363,[263, 269, 271, 277, 281, 283, 293, 307, 313, 433]),(411612791,[263, 269, 271, 277, 281, 283, 293, 311, 313, 443]),(423581043,[263, 269, 271, 277, 281, 283, 293, 313, 317, 449]),(439444215,[263, 269, 271, 277, 281, 283, 293, 307, 317, 461]),(452413746,[263, 269, 271, 277, 281, 283, 293, 313, 317, 467]),(467506339,[263, 269, 271, 277, 281, 283, 293, 307, 311, 479]),(482531181,[263, 269, 271, 277, 281, 283, 293, 307, 311, 487]),(496402232,[263, 269, 271, 277, 281, 283, 293, 313, 317, 491]),(511562550,[263, 269, 271, 277, 281, 283, 293, 311, 317, 499]),(525919016,[263, 269, 271, 277, 281, 283, 293, 307, 331, 503]),(541854272,[263, 269, 271, 277, 281, 283, 293, 313, 331, 509]),(556173077,[263, 269, 271, 277, 281, 283, 293, 307, 313, 521]),(570938015,[263, 269, 271, 277, 281, 283, 293, 307, 331, 523]),(585620474,[263, 269, 271, 277, 281, 283, 293, 307, 353, 523]),(601576623,[263, 269, 271, 277, 281, 283, 293, 307, 373, 523]),(616121573,[263, 269, 271, 277, 281, 283, 293, 307, 331, 541]),(627260470,[263, 269, 271, 277, 281, 283, 293, 313, 317, 547]),(642615625,[263, 269, 271, 277, 281, 283, 293, 307, 347, 547]),(655295538,[263, 269, 271, 277, 281, 283, 293, 313, 317, 557]),(669878263,[263, 269, 271, 277, 281, 283, 293, 307, 317, 563]),(684914725,[263, 269, 271, 277, 281, 283, 293, 307, 311, 569]),(697163420,[263, 269, 271, 277, 281, 283, 293, 313, 317, 571]),(713096480,[263, 269, 271, 277, 281, 283, 293, 307, 317, 577]),(727742020,[263, 269, 271, 277, 281, 283, 293, 313, 337, 577]),(742858936,[263, 269, 271, 277, 281, 283, 293, 307, 311, 587]),(757621294,[263, 269, 271, 277, 281, 283, 293, 307, 337, 587]),(769472943,[263, 269, 271, 277, 281, 283, 293, 313, 317, 593]),(784568777,[263, 269, 271, 277, 281, 283, 293, 307, 311, 599]),(797844373,[263, 269, 271, 277, 281, 283, 293, 313, 317, 601]),(813804227,[263, 269, 271, 277, 281, 283, 293, 307, 311, 607]),(828566585,[263, 269, 271, 277, 281, 283, 293, 307, 337, 607]),(842578452,[263, 269, 271, 277, 281, 283, 293, 313, 317, 613]),(858085841,[263, 269, 271, 277, 281, 283, 293, 313, 317, 617]),(873893386,[263, 269, 271, 277, 281, 283, 293, 313, 331, 619]),(888575845,[263, 269, 271, 277, 281, 283, 293, 313, 353, 619]),(904531994,[263, 269, 271, 277, 281, 283, 293, 313, 373, 619]),(919746632,[263, 269, 271, 277, 281, 283, 293, 307, 331, 631]),(934429091,[263, 269, 271, 277, 281, 283, 293, 307, 353, 631]),(950385240,[263, 269, 271, 277, 281, 283, 293, 307, 373, 631]),(965473290,[263, 269, 271, 277, 281, 283, 293, 311, 317, 643]),(981395546,[263, 269, 271, 277, 281, 283, 293, 307, 317, 647]),(996041086,[263, 269, 271, 277, 281, 283, 293, 313, 337, 647]),(1011838010,[263, 269, 271, 277, 281, 283, 293, 313, 317, 653]),(1027193165,[263, 269, 271, 277, 281, 283, 293, 307, 347, 653]),(1040068642,[263, 269, 271, 277, 281, 283, 293, 313, 317, 659]),(1054612375,[263, 269, 271, 277, 281, 283, 293, 307, 331, 661]),(1069294834,[263, 269, 271, 277, 281, 283, 293, 307, 353, 661]),(1085250983,[263, 269, 271, 277, 281, 283, 293, 307, 373, 661]),(1100005843,[263, 269, 271, 277, 281, 283, 293, 307, 389, 661]),(1115932361,[263, 269, 271, 277, 281, 283, 293, 311, 331, 673]),(1129508164,[263, 269, 271, 277, 281, 283, 293, 313, 317, 677]),(1144863319,[263, 269, 271, 277, 281, 283, 293, 307, 347, 677]),(1159939588,[263, 269, 271, 277, 281, 283, 293, 311, 317, 683]),(1174701946,[263, 269, 271, 277, 281, 283, 293, 317, 337, 683]),(1190170256,[263, 269, 271, 277, 281, 283, 293, 317, 359, 683]),(1204185802,[263, 269, 271, 277, 281, 283, 293, 313, 317, 691]),(1219540957,[263, 269, 271, 277, 281, 283, 293, 307, 347, 691]),(1234719288,[263, 269, 271, 277, 281, 283, 293, 307, 367, 691]),(1248788188,[263, 269, 271, 277, 281, 283, 293, 307, 383, 691]),(1260380958,[263, 269, 271, 277, 281, 283, 293, 313, 317, 701])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c54 : chain 54 1417710523 430987421 values54=true := by decide +kernel
def values55 : List (ℕ×List ℕ) := [(330226304,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]),(344988662,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 337]),(360456972,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 359]),(376204687,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 379]),(391653628,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 397]),(406830504,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 409]),(422140555,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 421]),(437714526,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 433]),(453687954,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 443]),(468532908,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 449]),(482722622,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 463]),(497365611,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 467]),(512560881,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 479]),(527585723,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 487]),(543437906,[263, 269, 271, 277, 281, 283, 293, 307, 317, 331, 491]),(557970480,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 503]),(572893348,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 509]),(588248503,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 509]),(602989479,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 523]),(618706440,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 523]),(634174750,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 523]),(650140028,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 541]),(664272445,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 547]),(679989406,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 547]),(694274504,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 557]),(709869617,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 563]),(724906079,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 569]),(736142386,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 571]),(752075446,[263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 577]),(766837804,[263, 269, 271, 277, 281, 283, 293, 307, 317, 337, 577]),(782850290,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 587]),(797612648,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 587]),(813412420,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 593]),(827656328,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 599]),(842796238,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 601]),(856891778,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 607]),(872608739,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 607]),(887530317,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 613]),(902965471,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 619]),(918682432,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 619]),(934150742,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 619]),(948701899,[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 631]),(963464257,[263, 269, 271, 277, 281, 283, 293, 307, 313, 337, 631]),(978932567,[263, 269, 271, 277, 281, 283, 293, 307, 313, 359, 631]),(994677322,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 641]),(1010425155,[263, 269, 271, 277, 281, 283, 293, 307, 311, 331, 643]),(1023353891,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 647]),(1038709046,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 647]),(1050816976,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 653]),(1066172131,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 653]),(1079047608,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 659]),(1094603729,[263, 269, 271, 277, 281, 283, 293, 307, 313, 331, 661]),(1109286188,[263, 269, 271, 277, 281, 283, 293, 307, 313, 353, 661]),(1125242337,[263, 269, 271, 277, 281, 283, 293, 307, 313, 373, 661]),(1139997197,[263, 269, 271, 277, 281, 283, 293, 307, 313, 389, 661]),(1155923715,[263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 673]),(1168487130,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 677]),(1183842285,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 677]),(1197963951,[263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 683]),(1213680912,[263, 269, 271, 277, 281, 283, 293, 311, 317, 337, 683]),(1229149222,[263, 269, 271, 277, 281, 283, 293, 311, 317, 359, 683]),(1243164768,[263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 691]),(1258519923,[263, 269, 271, 277, 281, 283, 293, 307, 311, 347, 691]),(1273698254,[263, 269, 271, 277, 281, 283, 293, 307, 311, 367, 691])]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem c55 : chain 55 1417710523 473062584 values55=true := by decide +kernel
end PrimeFourthCover
end
section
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
end
section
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
end
section
namespace PrimeFourthCover.Extra
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 160000000 9 seedList)[9]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem seed_check :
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
end
section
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
end
section
namespace Pure52
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 177180822 (answerWord steps 52 177180822)=n} := ⟨100917816,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count68 : PrimeFourthCover.missed 68=251099285 := by
  have result := bounded_count (r:=68) (b:=352017101) (k:=52) (h:=0) (K:=75) base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail52
  rw [show 352017101-base 52=177180822 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count213 : PrimeFourthCover.missed 213=251099287 := by
  have result := bounded_count (r:=213) (b:=352017101) (k:=52) (h:=2) (K:=75) base (by decide) steps
    177180822 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail52
  rw [show 352017101-base 52=177180822 by decide +kernel,population.property] at result
  exact result
end Pure52
end
section
namespace Pure53
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([174407861,196224994])
def s2 := mk 61 ([151934670,174407912,196224994])
def s3 := mk 119 ([127404208,151934779,174407970,196224994])
def s4 := mk 348 ([101426058,127404546,151935066,174408199,196224994])
def s5 := mk 543 ([74700568,101426591,127405028,151935490,174408394,196224994])
def s6 := mk 1166 ([43993189,74701724,101427696,127406075,151936308,174409017,196224994])
def s7 := mk 2947 ([6984161,43996126,74704610,101430524,127408674,151938712,174410798,196224994])
def s8 := mk 3848 ([0,6987999,43999913,74708339,101434024,127411979,151941394,174411699,196224994])
def s9 := mk 7809 ([0,0,6995747,44007603,74715800,101441290,127418622,151946256,174415660,196224994])
def s10 := mk 11774 ([0,0,0,7007402,44019029,74727031,101451898,127427449,151954182,174419625,196224994])
def s11 := mk 14245 (List.replicate 4 0 ++ [7021299,44032731,74740110,101463196,127437846,151960618,174422096,196224994])
def s12 := mk 20332 (List.replicate 5 0 ++ [7041088,44051897,74757495,101479680,127450369,151969176,174428183,196224994])
def s13 := mk 32877 (List.replicate 6 0 ++ [7072799,44081827,74786524,101504748,127471472,151987808,174440728,196224994])
def s14 := mk 50489 (List.replicate 7 0 ++ [7120341,44128468,74829204,101543463,127507716,152017965,174458340,196224994])
def s15 := mk 57691 (List.replicate 8 0 ++ [7174184,44178350,74875121,101586909,127545075,152042779,174465542,196224994])
def s16 := mk 83963 (List.replicate 9 0 ++ [7250338,44250539,74944839,101650540,127596161,152076253,174491814,196224994])
def s17 := mk 105882 (List.replicate 10 0 ++ [7344446,44342176,75030389,101723545,127651554,152124444,174513733,196224994])
def s18 := mk 118326 (List.replicate 11 0 ++ [7448527,44440170,75115838,101791382,127712189,152158807,174526177,196224994])
def s19 := mk 162292 (List.replicate 12 0 ++ [7590487,44569585,75227641,101895983,127790518,152215217,174570143,196224994])
def s20 := mk 197743 (List.replicate 13 0 ++ [7755353,44716839,75367693,102009763,127882379,152294634,174605594,196224994])
def s21 := mk 261426 (List.replicate 14 0 ++ [7966290,44920574,75545156,102165307,128025479,152393768,174669277,196224994])
def s22 := mk 368872 (List.replicate 15 0 ++ [8277471,45205483,75808146,102415853,128232059,152564897,174776723,196224994])
def s23 := mk 433585 (List.replicate 16 0 ++ [8627093,45533186,76123405,102687146,128467901,152737056,174841436,196224994])
def s24 := mk 468962 (List.replicate 17 0 ++ [8990173,45883822,76430075,102958365,128675437,152837146,174876813,196224994])
def s25 := mk 546165 (List.replicate 18 0 ++ [9418012,46267695,76778497,103243104,128852730,152949726,174954016,196224994])
def s26 := mk 588159 (List.replicate 19 0 ++ [9843879,46658111,77105230,103462391,129007304,153068923,174996010,196224994])
def s27 := mk 679364 (List.replicate 20 0 ++ [10325500,47076049,77415722,103708170,129217706,153202122,175087215,196224994])
def s28 := mk 1083936 (List.replicate 21 0 ++ [11148010,47791113,78066073,104323144,129755477,153697899,175491787,196224994])
def s29 := mk 1227083 (List.replicate 22 0 ++ [12006221,48584611,78824194,105004062,130394401,154245618,175634934,196224994])
def s30 := mk 1467814 (List.replicate 23 0 ++ [13040450,49583463,79745843,105883717,131182851,154629496,175875665,196224994])
def s31 := mk 1555421 (List.replicate 24 0 ++ [14126909,50592719,80713105,106759774,131654336,154957834,175963272,196224994])
def s32 := mk 2053685 (List.replicate 25 0 ++ [15634429,52058245,82087426,107729523,132480938,155543705,176461536,196224994])
def s33 := mk 2166190 (List.replicate 26 0 ++ [17212460,53545071,83169680,108668630,133179314,156154474,176574041,196224994])
def s34 := mk 2531555 (List.replicate 27 0 ++ [19064651,54992690,84474152,109732371,134155448,156632344,176939406,196224994])
def s35 := mk 2941299 (List.replicate 28 0 ++ [20922014,56706906,85947637,111118249,135043062,157407453,177349150,196224994])
def s36 := mk 3240818 (List.replicate 29 0 ++ [22935749,58479910,87633034,112305382,136117690,158116716,177648669,196224994])
def s37 := mk 3732271 (List.replicate 30 0 ++ [25200206,60656760,89311620,113871463,137318406,158907688,178140122,196224994])
def s38 := mk 4277607 (List.replicate 31 0 ++ [27922392,62880682,91423037,115617515,138654714,159944477,178685458,196224994])
def s39 := mk 4472013 (List.replicate 32 0 ++ [30340720,65186505,93363495,117148229,139885909,160684219,178879864,196224994])
def s40 := mk 5545264 (List.replicate 33 0 ++ [33719794,68200214,95967460,119452675,141698902,161951876,179953115,196224994])
def s41 := mk 5781200 (List.replicate 33 0 ++ [522028,36969439,71040115,98507842,121501604,143202495,163261063,180189051,196224994])
def s42 := mk 6275577 (List.replicate 34 0 ++ [4266050,40303717,74074874,101051148,123499574,145006059,163991376,180683428,196224994])
def s43 := mk 6534330 (List.replicate 35 0 ++ [7859081,43597229,76876933,103307871,125561891,145995125,164744506,180942181,196224994])
def s44 := mk 8258831 (List.replicate 36 0 ++ [12877094,48123789,80858157,107094689,128275458,148472756,166727760,182666682,196224994])
def s45 := mk 10304056 (List.replicate 37 0 ++ [19448879,54150238,86690200,111853481,132798314,152501235,170497486,184711907,196224994])
def s46 := mk 11063491 (List.replicate 38 0 ++ [26234763,60741716,92208427,117135772,137586228,157030396,173302146,185471342,196224994])
def s47 := mk 11458577 (List.replicate 39 0 ++ [33221327,66655029,97885804,122318772,142510475,160230142,174456667,185866428,196224994])
def s48 := mk 12280398 (List.replicate 39 0 ++ [5510371,39956461,73154227,103890625,128064840,146532042,162206484,175673574,186688249,196224994])
def s49 := mk 13595036 (List.replicate 40 0 ++ [13560143,47770297,80473686,110951331,133401045,149823022,164738029,177810033,188002887,196224994])
def s50 := mk 14055844 (List.replicate 41 0 ++ [21834787,55550564,87995200,116748344,137152833,152815375,167335296,179585479,188463695,196224994])
def s51 := mk 16538025 (List.replicate 42 0 ++ [32097235,65554259,96274394,122982313,142627367,157894823,171592923,182528468,190945876,196224994])
def s52 := mk 18176960 (List.replicate 42 0 ++ [8199032,43739865,75472388,104147298,130095782,149345750,163791385,176174847,186649584,192584811,196224994])
def s53 := mk 19934794 (List.replicate 43 0 ++ [21599496,55415828,85103126,113018601,138571999,157000146,170131143,182053797,190046353,194342645,196224994])
def s54 := mk 21817143 (List.replicate 44 0 ++ [35157808,66928915,95856778,123377167,148108744,165222253,177892442,187332915,193686536,196224994,0])
def s55 := mk 22473252 (List.replicate 44 0 ++ [7616007,47327004,78338676,106871453,133570021,156986960,173639661,183827669,191629207,196224994,0,0])
def s56 := mk 24530581 (List.replicate 45 0 ++ [21842532,60794094,91410680,119121636,144505566,167461697,181632217,190181290,196224994,0,0,0])
def s57 := mk 25978498 (List.replicate 46 0 ++ [36757539,75314015,105108780,131505098,156428220,176902170,189433755,196224994] ++ List.replicate 4 0)
def s58 := mk 26726033 (List.replicate 46 0 ++ [9742248,52024995,89759650,118239777,144175287,166616228,185451243,196224994] ++ List.replicate 5 0)
def s59 := mk 30708545 (List.replicate 47 0 ++ [28992216,70453142,106873159,134892478,158345807,179147813,196224994] ++ List.replicate 6 0)
def s60 := mk 37011975 (List.replicate 47 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822,196224994] ++ List.replicate 7 0)
def s61 := mk 38978966 (List.replicate 48 0 ++ [32293062,79107723,118793203,152270231,176168434,196224994] ++ List.replicate 8 0)
def s62 := mk 39991354 (List.replicate 48 0 ++ [10469901,58689380,105043233,142246532,174084625,196224994] ++ List.replicate 9 0)
def s63 := mk 42075163 (List.replicate 49 0 ++ [38950028,86708699,130580371,166144735,196224994] ++ List.replicate 10 0)
def s64 := mk 50015053 (List.replicate 49 0 ++ [24267569,74909237,120185727,162418464,196224994] ++ List.replicate 11 0)
def s65 := mk 53741324 (List.replicate 49 0 ++ [8799259,63953049,112112536,155750091,196224994] ++ List.replicate 12 0)
def s66 := mk 60409697 (List.replicate 50 0 ++ [55153112,107824721,154345273,196224994] ++ List.replicate 13 0)
def s67 := mk 61814515 (List.replicate 50 0 ++ [41379599,100429602,151462276,196224994] ++ List.replicate 14 0)
def s68 := mk 64697512 (List.replicate 50 0 ++ [25423450,89539086,146950154,196224994] ++ List.replicate 15 0)
def s69 := mk 69209634 (List.replicate 50 0 ++ [8663347,78095059,140571760,196224994] ++ List.replicate 16 0)
def s70 := mk 75588028 (List.replicate 51 0 ++ [67713350,135506127,196224994] ++ List.replicate 17 0)
def s71 := mk 80653661 (List.replicate 51 0 ++ [58710083,130190051,196224994] ++ List.replicate 18 0)
def s72 := mk 85969737 (List.replicate 51 0 ++ [49271299,126502860,196224994] ++ List.replicate 19 0)
def s73 := mk 89656928 (List.replicate 51 0 ++ [35425740,120751267,196224994] ++ List.replicate 20 0)
def s74 := mk 95408521 (List.replicate 51 0 ++ [23096921,112657301,196224994] ++ List.replicate 21 0)
def s75 := mk 103502487 (List.replicate 51 0 ++ [10003854,108422448,196224994] ++ List.replicate 22 0)
def s76 := mk 107737340 (List.replicate 52 0 ++ [99564234,196224994] ++ List.replicate 22 0)
def s77 := mk 116595554 (List.replicate 52 0 ++ [87736185,196224994] ++ List.replicate 22 0)
def s78 := mk 128423603 (List.replicate 52 0 ++ [85266571,196224994] ++ List.replicate 22 0)
def s79 := mk 130893217 (List.replicate 52 0 ++ [72380000,196224994] ++ List.replicate 22 0)
def s80 := mk 143779788 (List.replicate 52 0 ++ [69692600,196224994] ++ List.replicate 22 0)
def s81 := mk 146467188 (List.replicate 52 0 ++ [61404022,196224994] ++ List.replicate 22 0)
def s82 := mk 154755766 (List.replicate 52 0 ++ [55686163,196224994] ++ List.replicate 22 0)
def s83 := mk 160473625 (List.replicate 52 0 ++ [46814108,196224994] ++ List.replicate 22 0)
def s84 := mk 169345680 (List.replicate 52 0 ++ [34418518,196224994] ++ List.replicate 22 0)
def s85 := mk 181741270 (List.replicate 52 0 ++ [27971557,196224994] ++ List.replicate 22 0)
def s86 := mk 188188231 (List.replicate 52 0 ++ [24684504,196224994] ++ List.replicate 22 0)
def s87 := mk 191475284 (List.replicate 52 0 ++ [17981405,196224994] ++ List.replicate 22 0)
def s88 := mk 198178383 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s89 := mk 219346552 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s90 := mk 234371394 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s91 := mk 242166869 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s92 := mk 258339575 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s93 := mk 266723142 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s94 := mk 279679019 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s95 := mk 307000902 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s96 := mk 311742141 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s97 := mk 356925699 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s98 := mk 373025107 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s99 := mk 401060175 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s100 := mk 418622279 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s101 := mk 436754938 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s102 := mk 442928057 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s103 := mk 461840496 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s104 := mk 494699149 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s105 := mk 515237580 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s106 := mk 536408990 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s107 := mk 543609010 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s108 := mk 565644440 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s109 := mk 588343089 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s110 := mk 603850478 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s111 := mk 611718133 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s112 := mk 660550758 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s113 := mk 703429984 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s114 := mk 712250315 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s115 := mk 730139562 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s116 := mk 757602647 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s117 := mk 785833279 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s118 := mk 795416501 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s119 := mk 854769496 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s120 := mk 875272801 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s121 := mk 906716613 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s122 := mk 949950439 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s123 := mk 1006145595 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s124 := mk 1052867449 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s125 := mk 1113536148 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s126 := mk 1163928766 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s127 := mk 1202831123 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s128 := mk 1242700611 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s129 := mk 1269825410 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s130 := mk 1325404700 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s131 := mk 1368271485 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def s132 := mk 1397421386 (List.replicate 53 0 ++ [196224994] ++ List.replicate 22 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(196224994,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(196224994,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(196224994,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(196224994,0)] steps=true := both1.2
end Pure53
end
section
namespace Pure53
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 196224994 (answerWord steps 53 196224994)=n} := ⟨114026114,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count69 : PrimeFourthCover.missed 69=276969953 := by
  have result := bounded_count (r:=69) (b:=390996067) (k:=53) (h:=0) (K:=75) base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail53
  rw [show 390996067-base 53=196224994 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count214 : PrimeFourthCover.missed 214=276969955 := by
  have result := bounded_count (r:=214) (b:=390996067) (k:=53) (h:=2) (K:=75) base (by decide) steps
    196224994 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail53
  rw [show 390996067-base 53=196224994 by decide +kernel,population.property] at result
  exact result
end Pure53
end
section
namespace Pure54
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([191925963,214399205])
def s2 := mk 61 ([167395443,191926014,214399205])
def s3 := mk 119 ([141417064,167395552,191926072,214399205])
def s4 := mk 348 ([114691379,141417402,167395839,191926301,214399205])
def s5 := mk 543 ([83983377,114691912,141417884,167396263,191926496,214399205])
def s6 := mk 1166 ([46972568,83984533,114693017,141418931,167397081,191927119,214399205])
def s7 := mk 2947 ([7996549,46975505,83987419,114695845,141421530,167399485,191928900,214399205])
def s8 := mk 3848 ([0,8000387,46979292,83991148,114699345,141424835,167402167,191929801,214399205])
def s9 := mk 7809 ([0,0,8008135,46986982,83998609,114706611,141431478,167407029,191933762,214399205])
def s10 := mk 11774 ([0,0,0,8019790,46998408,84009840,114717219,141440305,167414955,191937727,214399205])
def s11 := mk 14245 (List.replicate 4 0 ++ [8033687,47012110,84022919,114728517,141450702,167421391,191940198,214399205])
def s12 := mk 20332 (List.replicate 5 0 ++ [8053476,47031276,84040304,114745001,141463225,167429949,191946285,214399205])
def s13 := mk 32877 (List.replicate 6 0 ++ [8085187,47061206,84069333,114770069,141484328,167448581,191958830,214399205])
def s14 := mk 50489 (List.replicate 7 0 ++ [8132729,47107847,84112013,114808784,141520572,167478738,191976442,214399205])
def s15 := mk 57691 (List.replicate 8 0 ++ [8186572,47157729,84157930,114852230,141557931,167503552,191983644,214399205])
def s16 := mk 83963 (List.replicate 9 0 ++ [8262726,47229918,84227648,114915861,141609017,167537026,192009916,214399205])
def s17 := mk 105882 (List.replicate 10 0 ++ [8356834,47321555,84313198,114988866,141664410,167585217,192031835,214399205])
def s18 := mk 118326 (List.replicate 11 0 ++ [8460915,47419549,84398647,115056703,141725045,167619580,192044279,214399205])
def s19 := mk 162292 (List.replicate 12 0 ++ [8602875,47548964,84510450,115161304,141803374,167675990,192088245,214399205])
def s20 := mk 197743 (List.replicate 13 0 ++ [8767741,47696218,84650502,115275084,141895235,167755407,192123696,214399205])
def s21 := mk 261426 (List.replicate 14 0 ++ [8978678,47899953,84827965,115430628,142038335,167854541,192187379,214399205])
def s22 := mk 368872 (List.replicate 15 0 ++ [9289859,48184862,85090955,115681174,142244915,168025670,192294825,214399205])
def s23 := mk 433585 (List.replicate 16 0 ++ [9639481,48512565,85406214,115952467,142480757,168197829,192359538,214399205])
def s24 := mk 468962 (List.replicate 17 0 ++ [10002561,48863201,85712884,116223686,142688293,168297919,192394915,214399205])
def s25 := mk 546165 (List.replicate 18 0 ++ [10430400,49247074,86061306,116508425,142865586,168410499,192472118,214399205])
def s26 := mk 588159 (List.replicate 19 0 ++ [10856267,49637490,86388039,116727712,143020160,168529696,192514112,214399205])
def s27 := mk 679364 (List.replicate 20 0 ++ [11337888,50055428,86698531,116973491,143230562,168662895,192605317,214399205])
def s28 := mk 1083936 (List.replicate 21 0 ++ [12160398,50770492,87348882,117588465,143768333,169158672,193009889,214399205])
def s29 := mk 1227083 (List.replicate 22 0 ++ [13018609,51563990,88107003,118269383,144407257,169706391,193153036,214399205])
def s30 := mk 1467814 (List.replicate 23 0 ++ [14052838,52562842,89028652,119149038,145195707,170090269,193393767,214399205])
def s31 := mk 1555421 (List.replicate 24 0 ++ [15139297,53572098,89995914,120025095,145667192,170418607,193481374,214399205])
def s32 := mk 2053685 (List.replicate 25 0 ++ [16646817,55037624,91370235,120994844,146493794,171004478,193979638,214399205])
def s33 := mk 2166190 (List.replicate 26 0 ++ [18224848,56524450,92452489,121933951,147192170,171615247,194092143,214399205])
def s34 := mk 2531555 (List.replicate 27 0 ++ [20077039,57972069,93756961,122997692,148168304,172093117,194457508,214399205])
def s35 := mk 2941299 (List.replicate 28 0 ++ [21934402,59686285,95230446,124383570,149055918,172868226,194867252,214399205])
def s36 := mk 3240818 (List.replicate 29 0 ++ [23948137,61459289,96915843,125570703,150130546,173577489,195166771,214399205])
def s37 := mk 3732271 (List.replicate 30 0 ++ [26212594,63636139,98594429,127136784,151331262,174368461,195658224,214399205])
def s38 := mk 4277607 (List.replicate 31 0 ++ [28934780,65860061,100705846,128882836,152667570,175405250,196203560,214399205])
def s39 := mk 4472013 (List.replicate 32 0 ++ [31353108,68165884,102646304,130413550,153898765,176144992,196397966,214399205])
def s40 := mk 5545264 (List.replicate 33 0 ++ [34732182,71179593,105250269,132717996,155711758,177412649,197471217,214399205])
def s41 := mk 5781200 (List.replicate 33 0 ++ [522028,37981827,74019494,107790651,134766925,157215351,178721836,197707153,214399205])
def s42 := mk 6275577 (List.replicate 34 0 ++ [4266050,41316105,77054253,110333957,136764895,159018915,179452149,198201530,214399205])
def s43 := mk 6534330 (List.replicate 35 0 ++ [7859081,44609617,79856312,112590680,138827212,160007981,180205279,198460283,214399205])
def s44 := mk 8258831 (List.replicate 36 0 ++ [12877094,49136177,83837536,116377498,141540779,162485612,182188533,200184784,214399205])
def s45 := mk 10304056 (List.replicate 37 0 ++ [19448879,55162626,89669579,121136290,146063635,166514091,185958259,202230009,214399205])
def s46 := mk 11063491 (List.replicate 38 0 ++ [26234763,61754104,95187806,126418581,150851549,171043252,188762919,202989444,214399205])
def s47 := mk 11458577 (List.replicate 39 0 ++ [33221327,67667417,100865183,131601581,155775796,174242998,189917440,203384530,214399205])
def s48 := mk 12280398 (List.replicate 39 0 ++ [3426562,39956461,74166615,106870004,137347649,159797363,176219340,191134347,204206351,214399205])
def s49 := mk 13595036 (List.replicate 40 0 ++ [11476334,47770297,81486074,113930710,142683854,163088343,178750885,193270806,205520989,214399205])
def s50 := mk 14055844 (List.replicate 41 0 ++ [19750978,55550564,89007588,119727723,146435642,166080696,181348152,195046252,205981797,214399205])
def s51 := mk 16538025 (List.replicate 42 0 ++ [30013426,65554259,97286782,125961692,151910176,171160144,185605779,197989241,208463978,214399205])
def s52 := mk 18176960 (List.replicate 43 0 ++ [41656056,75472388,105159686,133075161,158628559,177056706,190187703,202110357,210102913,214399205])
def s53 := mk 19934794 (List.replicate 43 0 ++ [11575797,53332019,85103126,114030989,141551378,166282955,183396464,196066653,205507126,211860747,214399205])
def s54 := mk 21817143 (List.replicate 44 0 ++ [25134109,64845106,95856778,124389555,151088123,174505062,191157763,201345771,209147309,213743096,214399205])
def s55 := mk 22473252 (List.replicate 45 0 ++ [37303305,76254867,106871453,134582409,159966339,182922470,197092990,205642063,211685767,214399205,0])
def s56 := mk 24530581 (List.replicate 45 0 ++ [8092562,50770395,89326871,119121636,145517954,170441076,190915026,203446611,210237850,214399205,0,0])
def s57 := mk 25978498 (List.replicate 46 0 ++ [23007569,65290316,103024971,131505098,157440608,179881549,198716564,209490315,214399205,0,0,0])
def s58 := mk 26726033 (List.replicate 47 0 ++ [38275025,79735951,116155968,144175287,167628616,188430622,205507803,214399205] ++ List.replicate 4 0)
def s59 := mk 30708545 (List.replicate 47 0 ++ [8573873,56703172,96849460,132808669,158345807,180160201,199204373,214399205] ++ List.replicate 5 0)
def s60 := mk 37011975 (List.replicate 48 0 ++ [33305450,80120111,119805591,153282619,177180822,197237382,214399205] ++ List.replicate 6 0)
def s61 := mk 38978966 (List.replicate 48 0 ++ [10469901,58689380,105043233,142246532,174084625,196224994,214399205] ++ List.replicate 7 0)
def s62 := mk 39991354 (List.replicate 49 0 ++ [36866219,84624890,128496562,164060926,194141185,214399205] ++ List.replicate 8 0)
def s63 := mk 42075163 (List.replicate 49 0 ++ [14243870,64885538,110162028,152394765,186201295,214399205] ++ List.replicate 9 0)
def s64 := mk 50015053 (List.replicate 50 0 ++ [50203079,98362566,142000121,182475024,214399205] ++ List.replicate 10 0)
def s65 := mk 53741324 (List.replicate 50 0 ++ [34734769,87406378,133926930,175806651,214399205] ++ List.replicate 11 0)
def s66 := mk 60409697 (List.replicate 50 0 ++ [19556438,78606441,129639115,174401833,214399205] ++ List.replicate 12 0)
def s67 := mk 61814515 (List.replicate 50 0 ++ [717292,64832928,122243996,171518836,214399205] ++ List.replicate 13 0)
def s68 := mk 64697512 (List.replicate 51 0 ++ [48876779,111353480,167006714,214399205] ++ List.replicate 14 0)
def s69 := mk 69209634 (List.replicate 51 0 ++ [32116676,99909453,160628320,214399205] ++ List.replicate 15 0)
def s70 := mk 75588028 (List.replicate 51 0 ++ [18047776,89527744,155562687,214399205] ++ List.replicate 16 0)
def s71 := mk 80653661 (List.replicate 51 0 ++ [3292916,80524477,150246611,214399205] ++ List.replicate 17 0)
def s72 := mk 85969737 (List.replicate 52 0 ++ [71085693,146559420,214399205] ++ List.replicate 18 0)
def s73 := mk 89656928 (List.replicate 52 0 ++ [57240134,140807827,214399205] ++ List.replicate 19 0)
def s74 := mk 95408521 (List.replicate 52 0 ++ [44911315,132713861,214399205] ++ List.replicate 20 0)
def s75 := mk 103502487 (List.replicate 52 0 ++ [31818248,128479008,214399205] ++ List.replicate 21 0)
def s76 := mk 107737340 (List.replicate 52 0 ++ [11131985,119620794,214399205] ++ List.replicate 21 0)
def s77 := mk 116595554 (List.replicate 53 0 ++ [107792745,214399205] ++ List.replicate 21 0)
def s78 := mk 128423603 (List.replicate 53 0 ++ [105323131,214399205] ++ List.replicate 21 0)
def s79 := mk 130893217 (List.replicate 53 0 ++ [92436560,214399205] ++ List.replicate 21 0)
def s80 := mk 143779788 (List.replicate 53 0 ++ [89749160,214399205] ++ List.replicate 21 0)
def s81 := mk 146467188 (List.replicate 53 0 ++ [81460582,214399205] ++ List.replicate 21 0)
def s82 := mk 154755766 (List.replicate 53 0 ++ [75742723,214399205] ++ List.replicate 21 0)
def s83 := mk 160473625 (List.replicate 53 0 ++ [66870668,214399205] ++ List.replicate 21 0)
def s84 := mk 169345680 (List.replicate 53 0 ++ [54475078,214399205] ++ List.replicate 21 0)
def s85 := mk 181741270 (List.replicate 53 0 ++ [48028117,214399205] ++ List.replicate 21 0)
def s86 := mk 188188231 (List.replicate 53 0 ++ [44741064,214399205] ++ List.replicate 21 0)
def s87 := mk 191475284 (List.replicate 53 0 ++ [38037965,214399205] ++ List.replicate 21 0)
def s88 := mk 198178383 (List.replicate 53 0 ++ [16869796,214399205] ++ List.replicate 21 0)
def s89 := mk 219346552 (List.replicate 53 0 ++ [1844954,214399205] ++ List.replicate 21 0)
def s90 := mk 234371394 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s91 := mk 242166869 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s92 := mk 258339575 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s93 := mk 266723142 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s94 := mk 279679019 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s95 := mk 307000902 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s96 := mk 311742141 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s97 := mk 356925699 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s98 := mk 373025107 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s99 := mk 401060175 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s100 := mk 418622279 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s101 := mk 436754938 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s102 := mk 442928057 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s103 := mk 461840496 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s104 := mk 494699149 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s105 := mk 515237580 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s106 := mk 536408990 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s107 := mk 543609010 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s108 := mk 565644440 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s109 := mk 588343089 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s110 := mk 603850478 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s111 := mk 611718133 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s112 := mk 660550758 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s113 := mk 703429984 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s114 := mk 712250315 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s115 := mk 730139562 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s116 := mk 757602647 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s117 := mk 785833279 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s118 := mk 795416501 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s119 := mk 854769496 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s120 := mk 875272801 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s121 := mk 906716613 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s122 := mk 949950439 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s123 := mk 1006145595 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s124 := mk 1052867449 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s125 := mk 1113536148 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s126 := mk 1163928766 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s127 := mk 1202831123 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s128 := mk 1242700611 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s129 := mk 1269825410 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s130 := mk 1325404700 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s131 := mk 1368271485 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def s132 := mk 1397421386 (List.replicate 54 0 ++ [214399205] ++ List.replicate 21 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(214399205,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(214399205,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(214399205,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(214399205,0)] steps=true := both1.2
end Pure54
end
section
namespace Pure54
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 214399205 (answerWord steps 54 214399205)=n} := ⟨125784090,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count70 : PrimeFourthCover.missed 70=305203331 := by
  have result := bounded_count (r:=70) (b:=430987421) (k:=54) (h:=0) (K:=75) base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail54
  rw [show 430987421-base 54=214399205 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count215 : PrimeFourthCover.missed 215=305203333 := by
  have result := bounded_count (r:=215) (b:=430987421) (k:=54) (h:=2) (K:=75) base (by decide) steps
    214399205 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail54
  rw [show 430987421-base 54=214399205 by decide +kernel,population.property] at result
  exact result
end Pure54
end
section
namespace Pure55
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([209470545,234001116])
def s2 := mk 61 ([183492108,209470596,234001116])
def s3 := mk 119 ([156766194,183492217,209470654,234001116])
def s4 := mk 348 ([126057997,156766532,183492504,209470883,234001116])
def s5 := mk 543 ([89046565,126058530,156767014,183492928,209471078,234001116])
def s6 := mk 1166 ([50068765,89047721,126059635,156768061,183493746,209471701,234001116])
def s7 := mk 2947 ([10080358,50071702,89050607,126062463,156770660,183496150,209473482,234001116])
def s8 := mk 3848 ([0,10084196,50075489,89054336,126065963,156773965,183498832,209474383,234001116])
def s9 := mk 7809 ([0,0,10091944,50083179,89061797,126073229,156780608,183503694,209478344,234001116])
def s10 := mk 11774 ([0,0,0,10103599,50094605,89073028,126083837,156789435,183511620,209482309,234001116])
def s11 := mk 14245 (List.replicate 4 0 ++ [10117496,50108307,89086107,126095135,156799832,183518056,209484780,234001116])
def s12 := mk 20332 (List.replicate 5 0 ++ [10137285,50127473,89103492,126111619,156812355,183526614,209490867,234001116])
def s13 := mk 32877 (List.replicate 6 0 ++ [10168996,50157403,89132521,126136687,156833458,183545246,209503412,234001116])
def s14 := mk 50489 (List.replicate 7 0 ++ [10216538,50204044,89175201,126175402,156869702,183575403,209521024,234001116])
def s15 := mk 57691 (List.replicate 8 0 ++ [10270381,50253926,89221118,126218848,156907061,183600217,209528226,234001116])
def s16 := mk 83963 (List.replicate 9 0 ++ [10346535,50326115,89290836,126282479,156958147,183633691,209554498,234001116])
def s17 := mk 105882 (List.replicate 10 0 ++ [10440643,50417752,89376386,126355484,157013540,183681882,209576417,234001116])
def s18 := mk 118326 (List.replicate 11 0 ++ [10544724,50515746,89461835,126423321,157074175,183716245,209588861,234001116])
def s19 := mk 162292 (List.replicate 12 0 ++ [10686684,50645161,89573638,126527922,157152504,183772655,209632827,234001116])
def s20 := mk 197743 (List.replicate 13 0 ++ [10851550,50792415,89713690,126641702,157244365,183852072,209668278,234001116])
def s21 := mk 261426 (List.replicate 14 0 ++ [11062487,50996150,89891153,126797246,157387465,183951206,209731961,234001116])
def s22 := mk 368872 (List.replicate 15 0 ++ [11373668,51281059,90154143,127047792,157594045,184122335,209839407,234001116])
def s23 := mk 433585 (List.replicate 16 0 ++ [11723290,51608762,90469402,127319085,157829887,184294494,209904120,234001116])
def s24 := mk 468962 (List.replicate 17 0 ++ [12086370,51959398,90776072,127590304,158037423,184394584,209939497,234001116])
def s25 := mk 546165 (List.replicate 18 0 ++ [12514209,52343271,91124494,127875043,158214716,184507164,210016700,234001116])
def s26 := mk 588159 (List.replicate 19 0 ++ [12940076,52733687,91451227,128094330,158369290,184626361,210058694,234001116])
def s27 := mk 679364 (List.replicate 20 0 ++ [13421697,53151625,91761719,128340109,158579692,184759560,210149899,234001116])
def s28 := mk 1083936 (List.replicate 21 0 ++ [14244207,53866689,92412070,128955083,159117463,185255337,210554471,234001116])
def s29 := mk 1227083 (List.replicate 22 0 ++ [15102418,54660187,93170191,129636001,159756387,185803056,210697618,234001116])
def s30 := mk 1467814 (List.replicate 23 0 ++ [16136647,55659039,94091840,130515656,160544837,186186934,210938349,234001116])
def s31 := mk 1555421 (List.replicate 24 0 ++ [17223106,56668295,95059102,131391713,161016322,186515272,211025956,234001116])
def s32 := mk 2053685 (List.replicate 25 0 ++ [18730626,58133821,96433423,132361462,161842924,187101143,211524220,234001116])
def s33 := mk 2166190 (List.replicate 26 0 ++ [20308657,59620647,97515677,133300569,162541300,187711912,211636725,234001116])
def s34 := mk 2531555 (List.replicate 27 0 ++ [22160848,61068266,98820149,134364310,163517434,188189782,212002090,234001116])
def s35 := mk 2941299 (List.replicate 28 0 ++ [24018211,62782482,100293634,135750188,164405048,188964891,212411834,234001116])
def s36 := mk 3240818 (List.replicate 29 0 ++ [26031946,64555486,101979031,136937321,165479676,189674154,212711353,234001116])
def s37 := mk 3732271 (List.replicate 30 0 ++ [28296403,66732336,103657617,138503402,166680392,190465126,213202806,234001116])
def s38 := mk 4277607 (List.replicate 31 0 ++ [31018589,68956258,105769034,140249454,168016700,191501915,213748142,234001116])
def s39 := mk 4472013 (List.replicate 32 0 ++ [33436917,71262081,107709492,141780168,169247895,192241657,213942548,234001116])
def s40 := mk 5545264 (List.replicate 33 0 ++ [36815991,74275790,110313457,144084614,171060888,193509314,215015799,234001116])
def s41 := mk 5781200 (List.replicate 33 0 ++ [522028,40065636,77115691,112853839,146133543,172564481,194818501,215251735,234001116])
def s42 := mk 6275577 (List.replicate 34 0 ++ [4266050,43399914,80150450,115397145,148131513,174368045,195548814,215746112,234001116])
def s43 := mk 6534330 (List.replicate 35 0 ++ [7859081,46693426,82952509,117653868,150193830,175357111,196301944,216004865,234001116])
def s44 := mk 8258831 (List.replicate 36 0 ++ [12877094,51219986,86933733,121440686,152907397,177834742,198285198,217729366,234001116])
def s45 := mk 10304056 (List.replicate 37 0 ++ [19448879,57246435,92765776,126199478,157430253,181863221,202054924,219774591,234001116])
def s46 := mk 11063491 (List.replicate 38 0 ++ [26234763,63837913,98284003,131481769,162218167,186392382,204859584,220534026,234001116])
def s47 := mk 11458577 (List.replicate 39 0 ++ [33221327,69751226,103961380,136664769,167142414,189592128,206014105,220929112,234001116])
def s48 := mk 12280398 (List.replicate 40 0 ++ [39956461,76250424,109966201,142410837,171163981,191568470,207231012,221750933,234001116])
def s49 := mk 13595036 (List.replicate 40 0 ++ [3536444,47770297,83569883,117026907,147747042,174454961,194100015,209367471,223065571,234001116])
def s50 := mk 14055844 (List.replicate 41 0 ++ [11811088,55550564,91091397,122823920,151498830,177447314,196697282,211142917,223526379,234001116])
def s51 := mk 16538025 (List.replicate 42 0 ++ [22073536,65554259,99370591,129057889,156973364,182526762,200954909,214085906,226008560,234001116])
def s52 := mk 18176960 (List.replicate 43 0 ++ [33716166,75472388,107243495,136171358,163691747,188423324,205536833,218207022,227647495,234001116])
def s53 := mk 19934794 (List.replicate 44 0 ++ [45392129,85103126,116114798,144647575,171346143,194763082,211415783,221603791,229405329,234001116])
def s54 := mk 21817143 (List.replicate 44 0 ++ [13467948,56905216,95856778,126473364,154184320,179568250,202524381,216694901,225243974,231287678,234001116])
def s55 := mk 22473252 (List.replicate 45 0 ++ [25637144,68314977,106871453,136666218,163062536,187985658,208459608,220991193,227782432,231943787,234001116])
def s56 := mk 24530581 (List.replicate 46 0 ++ [39104234,81386981,119121636,147601763,173537273,195978214,214813229,225586980,230495870,234001116,0])
def s57 := mk 25978498 (List.replicate 46 0 ++ [4673035,53624155,95085081,131505098,159524417,182977746,203779752,220856933,229748335,234001116,0,0])
def s58 := mk 26726033 (List.replicate 47 0 ++ [19940491,68069790,108216078,144175287,169712425,191526819,210570991,225765823,234001116,0,0,0])
def s59 := mk 30708545 (List.replicate 48 0 ++ [38368638,85183299,124868779,158345807,182244010,202300570,219462393,234001116] ++ List.replicate 4 0)
def s60 := mk 37011975 (List.replicate 48 0 ++ [13566098,61785577,108139430,145342729,177180822,199321191,217495402,234001116] ++ List.replicate 5 0)
def s61 := mk 38978966 (List.replicate 49 0 ++ [38950028,86708699,130580371,166144735,196224994,216483014,234001116] ++ List.replicate 6 0)
def s62 := mk 39991354 (List.replicate 49 0 ++ [14243870,64885538,110162028,152394765,186201295,214399205,234001116] ++ List.replicate 7 0)
def s63 := mk 42075163 (List.replicate 50 0 ++ [42263189,90422676,134060231,174535134,206459315,234001116] ++ List.replicate 8 0)
def s64 := mk 50015053 (List.replicate 50 0 ++ [23068608,75740217,122260769,164140490,202733044,234001116] ++ List.replicate 9 0)
def s65 := mk 53741324 (List.replicate 50 0 ++ [1221904,60271907,111304581,156067299,196064671,234001116] ++ List.replicate 10 0)
def s66 := mk 60409697 (List.replicate 51 0 ++ [45093576,102504644,151779484,194659853,234001116] ++ List.replicate 11 0)
def s67 := mk 61814515 (List.replicate 51 0 ++ [26254430,88731131,144384365,191776856,234001116] ++ List.replicate 12 0)
def s68 := mk 64697512 (List.replicate 51 0 ++ [4982205,72774982,133493849,187264734,234001116] ++ List.replicate 13 0)
def s69 := mk 69209634 (List.replicate 52 0 ++ [56014879,122049822,180886340,234001116] ++ List.replicate 14 0)
def s70 := mk 75588028 (List.replicate 52 0 ++ [41945979,111668113,175820707,234001116] ++ List.replicate 15 0)
def s71 := mk 80653661 (List.replicate 52 0 ++ [27191119,102664846,170504631,234001116] ++ List.replicate 16 0)
def s72 := mk 85969737 (List.replicate 52 0 ++ [9658369,93226062,166817440,234001116] ++ List.replicate 17 0)
def s73 := mk 89656928 (List.replicate 53 0 ++ [79380503,161065847,234001116] ++ List.replicate 18 0)
def s74 := mk 95408521 (List.replicate 53 0 ++ [67051684,152971881,234001116] ++ List.replicate 19 0)
def s75 := mk 103502487 (List.replicate 53 0 ++ [53958617,148737028,234001116] ++ List.replicate 20 0)
def s76 := mk 107737340 (List.replicate 53 0 ++ [33272354,139878814,234001116] ++ List.replicate 20 0)
def s77 := mk 116595554 (List.replicate 53 0 ++ [18974691,128050765,234001116] ++ List.replicate 20 0)
def s78 := mk 128423603 (List.replicate 53 0 ++ [3618506,125581151,234001116] ++ List.replicate 20 0)
def s79 := mk 130893217 (List.replicate 54 0 ++ [112694580,234001116] ++ List.replicate 20 0)
def s80 := mk 143779788 (List.replicate 54 0 ++ [110007180,234001116] ++ List.replicate 20 0)
def s81 := mk 146467188 (List.replicate 54 0 ++ [101718602,234001116] ++ List.replicate 20 0)
def s82 := mk 154755766 (List.replicate 54 0 ++ [96000743,234001116] ++ List.replicate 20 0)
def s83 := mk 160473625 (List.replicate 54 0 ++ [87128688,234001116] ++ List.replicate 20 0)
def s84 := mk 169345680 (List.replicate 54 0 ++ [74733098,234001116] ++ List.replicate 20 0)
def s85 := mk 181741270 (List.replicate 54 0 ++ [68286137,234001116] ++ List.replicate 20 0)
def s86 := mk 188188231 (List.replicate 54 0 ++ [64999084,234001116] ++ List.replicate 20 0)
def s87 := mk 191475284 (List.replicate 54 0 ++ [58295985,234001116] ++ List.replicate 20 0)
def s88 := mk 198178383 (List.replicate 54 0 ++ [37127816,234001116] ++ List.replicate 20 0)
def s89 := mk 219346552 (List.replicate 54 0 ++ [22102974,234001116] ++ List.replicate 20 0)
def s90 := mk 234371394 (List.replicate 54 0 ++ [14307499,234001116] ++ List.replicate 20 0)
def s91 := mk 242166869 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s92 := mk 258339575 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s93 := mk 266723142 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s94 := mk 279679019 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s95 := mk 307000902 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s96 := mk 311742141 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s97 := mk 356925699 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s98 := mk 373025107 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s99 := mk 401060175 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s100 := mk 418622279 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s101 := mk 436754938 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s102 := mk 442928057 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s103 := mk 461840496 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s104 := mk 494699149 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s105 := mk 515237580 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s106 := mk 536408990 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s107 := mk 543609010 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s108 := mk 565644440 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s109 := mk 588343089 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s110 := mk 603850478 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s111 := mk 611718133 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s112 := mk 660550758 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s113 := mk 703429984 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s114 := mk 712250315 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s115 := mk 730139562 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s116 := mk 757602647 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s117 := mk 785833279 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s118 := mk 795416501 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s119 := mk 854769496 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s120 := mk 875272801 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s121 := mk 906716613 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s122 := mk 949950439 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s123 := mk 1006145595 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s124 := mk 1052867449 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s125 := mk 1113536148 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s126 := mk 1163928766 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s127 := mk 1202831123 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s128 := mk 1242700611 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s129 := mk 1269825410 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s130 := mk 1325404700 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s131 := mk 1368271485 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def s132 := mk 1397421386 (List.replicate 55 0 ++ [234001116] ++ List.replicate 20 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(234001116,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(234001116,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(234001116,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(234001116,0)] steps=true := both1.2
end Pure55
end
section
namespace Pure55
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 234001116 (answerWord steps 55 234001116)=n} := ⟨137099427,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count71 : PrimeFourthCover.missed 71=335963157 := by
  have result := bounded_count (r:=71) (b:=473062584) (k:=55) (h:=0) (K:=75) base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail55
  rw [show 473062584-base 55=234001116 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count216 : PrimeFourthCover.missed 216=335963159 := by
  have result := bounded_count (r:=216) (b:=473062584) (k:=55) (h:=2) (K:=75) base (by decide) steps
    234001116 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail55
  rw [show 473062584-base 55=234001116 by decide +kernel,population.property] at result
  exact result
end Pure55
end
section
namespace Pure56
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([159248424,185226912])
def s2 := mk 61 ([132522452,159248475,185226912])
def s3 := mk 119 ([101814026,132522561,159248533,185226912])
def s4 := mk 348 ([64802399,101814364,132522848,159248762,185226912])
def s5 := mk 543 ([25823976,64802932,101814846,132523272,159248957,185226912])
def s6 := mk 1166 ([0,25825132,64804037,101815893,132524090,159249580,185226912])
def s7 := mk 2947 ([0,0,25828018,64806865,101818492,132526494,159251361,185226912])
def s8 := mk 3848 ([0,0,0,25831747,64810365,101821797,132529176,159252262,185226912])
def s9 := mk 7809 (List.replicate 4 0 ++ [25839208,64817631,101828440,132534038,159256223,185226912])
def s10 := mk 11774 (List.replicate 5 0 ++ [25850439,64828239,101837267,132541964,159260188,185226912])
def s11 := mk 14245 (List.replicate 6 0 ++ [25863518,64839537,101847664,132548400,159262659,185226912])
def s12 := mk 20332 (List.replicate 7 0 ++ [25880903,64856021,101860187,132556958,159268746,185226912])
def s13 := mk 32877 (List.replicate 8 0 ++ [25909932,64881089,101881290,132575590,159281291,185226912])
def s14 := mk 50489 (List.replicate 9 0 ++ [25952612,64919804,101917534,132605747,159298903,185226912])
def s15 := mk 57691 (List.replicate 10 0 ++ [25998529,64963250,101954893,132630561,159306105,185226912])
def s16 := mk 83963 (List.replicate 11 0 ++ [26068247,65026881,102005979,132664035,159332377,185226912])
def s17 := mk 105882 (List.replicate 12 0 ++ [26153797,65099886,102061372,132712226,159354296,185226912])
def s18 := mk 118326 (List.replicate 13 0 ++ [26239246,65167723,102122007,132746589,159366740,185226912])
def s19 := mk 162292 (List.replicate 14 0 ++ [26351049,65272324,102200336,132802999,159410706,185226912])
def s20 := mk 197743 (List.replicate 15 0 ++ [26491101,65386104,102292197,132882416,159446157,185226912])
def s21 := mk 261426 (List.replicate 16 0 ++ [26668564,65541648,102435297,132981550,159509840,185226912])
def s22 := mk 368872 (List.replicate 17 0 ++ [26931554,65792194,102641877,133152679,159617286,185226912])
def s23 := mk 433585 (List.replicate 18 0 ++ [27246813,66063487,102877719,133324838,159681999,185226912])
def s24 := mk 468962 (List.replicate 19 0 ++ [27553483,66334706,103085255,133424928,159717376,185226912])
def s25 := mk 546165 (List.replicate 20 0 ++ [27901905,66619445,103262548,133537508,159794579,185226912])
def s26 := mk 588159 (List.replicate 21 0 ++ [28228638,66838732,103417122,133656705,159836573,185226912])
def s27 := mk 679364 (List.replicate 22 0 ++ [28539130,67084511,103627524,133789904,159927778,185226912])
def s28 := mk 1083936 (List.replicate 23 0 ++ [29189481,67699485,104165295,134285681,160332350,185226912])
def s29 := mk 1227083 (List.replicate 24 0 ++ [29947602,68380403,104804219,134833400,160475497,185226912])
def s30 := mk 1467814 (List.replicate 25 0 ++ [30869251,69260058,105592669,135217278,160716228,185226912])
def s31 := mk 1555421 (List.replicate 26 0 ++ [31836513,70136115,106064154,135545616,160803835,185226912])
def s32 := mk 2053685 (List.replicate 27 0 ++ [33210834,71105864,106890756,136131487,161302099,185226912])
def s33 := mk 2166190 (List.replicate 28 0 ++ [34293088,72044971,107589132,136742256,161414604,185226912])
def s34 := mk 2531555 (List.replicate 29 0 ++ [35597560,73108712,108565266,137220126,161779969,185226912])
def s35 := mk 2941299 (List.replicate 30 0 ++ [37071045,74494590,109452880,137995235,162189713,185226912])
def s36 := mk 3240818 (List.replicate 30 0 ++ [320509,38756442,75681723,110527508,138704498,162489232,185226912])
def s37 := mk 3732271 (List.replicate 31 0 ++ [2497359,40435028,77247804,111728224,139495470,162980685,185226912])
def s38 := mk 4277607 (List.replicate 32 0 ++ [4721281,42546445,78993856,113064532,140532259,163526021,185226912])
def s39 := mk 4472013 (List.replicate 33 0 ++ [7027104,44486903,80524570,114295727,141272001,163720427,185226912])
def s40 := mk 5545264 (List.replicate 34 0 ++ [10040813,47090868,82829016,116108720,142539658,164793678,185226912])
def s41 := mk 5781200 (List.replicate 35 0 ++ [12880714,49631250,84877945,117612313,143848845,165029614,185226912])
def s42 := mk 6275577 (List.replicate 36 0 ++ [15915473,52174556,86875915,119415877,144579158,165523991,185226912])
def s43 := mk 6534330 (List.replicate 37 0 ++ [18717532,54431279,88938232,120404943,145332288,165782744,185226912])
def s44 := mk 8258831 (List.replicate 38 0 ++ [22698756,58218097,91651799,122882574,147315542,167507245,185226912])
def s45 := mk 10304056 (List.replicate 39 0 ++ [28530799,62976889,96174655,126911053,151085268,169552470,185226912])
def s46 := mk 11063491 (List.replicate 40 0 ++ [34049026,68259180,100962569,131440214,153889928,170311905,185226912])
def s47 := mk 11458577 (List.replicate 40 0 ++ [3432440,39726403,73442180,105886816,134639960,155044449,170706991,185226912])
def s48 := mk 12280398 (List.replicate 41 0 ++ [9931638,45731224,79188248,109908383,136616302,156261356,171528812,185226912])
def s49 := mk 13595036 (List.replicate 42 0 ++ [17251097,52791930,84524453,113199363,139147847,158397815,172843450,185226912])
def s50 := mk 14055844 (List.replicate 43 0 ++ [24772611,58588943,88276241,116191716,141745114,160173261,173304258,185226912])
def s51 := mk 16538025 (List.replicate 44 0 ++ [33051805,64822912,93750775,121271164,146002741,163116250,175786439,185226912])
def s52 := mk 18176960 (List.replicate 44 0 ++ [1213712,40924709,71936381,100469158,127167726,150584665,167237366,177425374,185226912])
def s53 := mk 19934794 (List.replicate 45 0 ++ [10844450,49796012,80412598,108123554,133507484,156463615,170634135,179183208,185226912])
def s54 := mk 21817143 (List.replicate 46 0 ++ [21598102,60154578,89949343,116345661,141268783,161742733,174274318,181065557,185226912])
def s55 := mk 22473252 (List.replicate 47 0 ++ [32612777,70347432,98827559,124763069,147204010,166039025,176812776,181721666,185226912])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,44862960,81282977,109302296,132755625,153557631,170634812,179526214,183778995,185226912])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,57246422,93205631,118742769,140557163,159601335,174796167,183031460,185226912,0])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,69916611,103393639,127291842,147348402,164510225,179048948,185226912,0,0])
def s59 := mk 30708545 (List.replicate 49 0 ++ [529979,46883832,84087131,115925224,138065593,156239804,172745518,185226912,0,0,0])
def s60 := mk 37011975 (List.replicate 50 0 ++ [23486110,67357782,102922146,133002405,153260425,170778527,185226912] ++ List.replicate 4 0)
def s61 := mk 38978966 (List.replicate 50 0 ++ [650561,45927051,88159788,121966318,150164228,169766139,185226912] ++ List.replicate 5 0)
def s62 := mk 39991354 (List.replicate 51 0 ++ [24103890,67741445,108216348,140140529,167682330,185226912] ++ List.replicate 6 0)
def s63 := mk 42075163 (List.replicate 51 0 ++ [1481541,48002093,89881814,128474368,159742440,185226912] ++ List.replicate 7 0)
def s64 := mk 50015053 (List.replicate 52 0 ++ [33319634,78082352,118079724,156016169,185226912] ++ List.replicate 8 0)
def s65 := mk 53741324 (List.replicate 52 0 ++ [17851324,67126164,110006533,149347796,185226912] ++ List.replicate 9 0)
def s66 := mk 60409697 (List.replicate 52 0 ++ [2672993,58326227,105718718,147942978,185226912] ++ List.replicate 10 0)
def s67 := mk 61814515 (List.replicate 53 0 ++ [44552714,98323599,145059981,185226912] ++ List.replicate 11 0)
def s68 := mk 64697512 (List.replicate 53 0 ++ [28596565,87433083,140547859,185226912] ++ List.replicate 12 0)
def s69 := mk 69209634 (List.replicate 53 0 ++ [11836462,75989056,134169465,185226912] ++ List.replicate 13 0)
def s70 := mk 75588028 (List.replicate 54 0 ++ [65607347,129103832,185226912] ++ List.replicate 14 0)
def s71 := mk 80653661 (List.replicate 54 0 ++ [56604080,123787756,185226912] ++ List.replicate 15 0)
def s72 := mk 85969737 (List.replicate 54 0 ++ [47165296,120100565,185226912] ++ List.replicate 16 0)
def s73 := mk 89656928 (List.replicate 54 0 ++ [33319737,114348972,185226912] ++ List.replicate 17 0)
def s74 := mk 95408521 (List.replicate 54 0 ++ [20990918,106255006,185226912] ++ List.replicate 18 0)
def s75 := mk 103502487 (List.replicate 54 0 ++ [7897851,102020153,185226912] ++ List.replicate 19 0)
def s76 := mk 107737340 (List.replicate 55 0 ++ [93161939,185226912] ++ List.replicate 19 0)
def s77 := mk 116595554 (List.replicate 55 0 ++ [81333890,185226912] ++ List.replicate 19 0)
def s78 := mk 128423603 (List.replicate 55 0 ++ [78864276,185226912] ++ List.replicate 19 0)
def s79 := mk 130893217 (List.replicate 55 0 ++ [65977705,185226912] ++ List.replicate 19 0)
def s80 := mk 143779788 (List.replicate 55 0 ++ [63290305,185226912] ++ List.replicate 19 0)
def s81 := mk 146467188 (List.replicate 55 0 ++ [55001727,185226912] ++ List.replicate 19 0)
def s82 := mk 154755766 (List.replicate 55 0 ++ [49283868,185226912] ++ List.replicate 19 0)
def s83 := mk 160473625 (List.replicate 55 0 ++ [40411813,185226912] ++ List.replicate 19 0)
def s84 := mk 169345680 (List.replicate 55 0 ++ [28016223,185226912] ++ List.replicate 19 0)
def s85 := mk 181741270 (List.replicate 55 0 ++ [21569262,185226912] ++ List.replicate 19 0)
def s86 := mk 188188231 (List.replicate 55 0 ++ [18282209,185226912] ++ List.replicate 19 0)
def s87 := mk 191475284 (List.replicate 55 0 ++ [11579110,185226912] ++ List.replicate 19 0)
def s88 := mk 198178383 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s89 := mk 219346552 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s90 := mk 234371394 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s91 := mk 242166869 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s92 := mk 258339575 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s93 := mk 266723142 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s94 := mk 279679019 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s95 := mk 307000902 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s96 := mk 311742141 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s97 := mk 356925699 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s98 := mk 373025107 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s99 := mk 401060175 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s100 := mk 418622279 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s101 := mk 436754938 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s102 := mk 442928057 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s103 := mk 461840496 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s104 := mk 494699149 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s105 := mk 515237580 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s106 := mk 536408990 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s107 := mk 543609010 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s108 := mk 565644440 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s109 := mk 588343089 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s110 := mk 603850478 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s111 := mk 611718133 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s112 := mk 660550758 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s113 := mk 703429984 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s114 := mk 712250315 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s115 := mk 730139562 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s116 := mk 757602647 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s117 := mk 785833279 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s118 := mk 795416501 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s119 := mk 854769496 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s120 := mk 875272801 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s121 := mk 906716613 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s122 := mk 949950439 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s123 := mk 1006145595 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s124 := mk 1052867449 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s125 := mk 1113536148 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s126 := mk 1163928766 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s127 := mk 1202831123 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s128 := mk 1242700611 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s129 := mk 1269825410 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s130 := mk 1325404700 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s131 := mk 1368271485 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def s132 := mk 1397421386 (List.replicate 56 0 ++ [185226912] ++ List.replicate 19 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(185226912,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(185226912,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(185226912,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(185226912,0)] steps=true := both1.2
end Pure56
end
section
namespace Pure56
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 185226912 (answerWord steps 56 185226912)=n} := ⟨79391736,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count72 : PrimeFourthCover.missed 72=369427225 := by
  have result := bounded_count (r:=72) (b:=448818961) (k:=56) (h:=0) (K:=75) base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail56
  rw [show 448818961-base 56=185226912 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count217 : PrimeFourthCover.missed 217=369427227 := by
  have result := bounded_count (r:=217) (b:=448818961) (k:=56) (h:=2) (K:=75) base (by decide) steps
    185226912 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail56
  rw [show 448818961-base 56=185226912 by decide +kernel,population.property] at result
  exact result
end Pure56
end
section
namespace Pure57
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([192932088,219658111])
def s2 := mk 61 ([162223604,192932139,219658111])
def s3 := mk 119 ([125211748,162223713,192932197,219658111])
def s4 := mk 348 ([86233130,125212086,162224000,192932426,219658111])
def s5 := mk 543 ([46242319,86233663,125212568,162224424,192932621,219658111])
def s6 := mk 1166 ([4168322,46243475,86234768,125213615,162225242,192933244,219658111])
def s7 := mk 2947 ([0,4171259,46246361,86237596,125216214,162227646,192935025,219658111])
def s8 := mk 3848 ([0,0,4175046,46250090,86241096,125219519,162230328,192935926,219658111])
def s9 := mk 7809 ([0,0,0,4182736,46257551,86248362,125226162,162235190,192939887,219658111])
def s10 := mk 11774 (List.replicate 4 0 ++ [4194162,46268782,86258970,125234989,162243116,192943852,219658111])
def s11 := mk 14245 (List.replicate 5 0 ++ [4207864,46281861,86270268,125245386,162249552,192946323,219658111])
def s12 := mk 20332 (List.replicate 6 0 ++ [4227030,46299246,86286752,125257909,162258110,192952410,219658111])
def s13 := mk 32877 (List.replicate 7 0 ++ [4256960,46328275,86311820,125279012,162276742,192964955,219658111])
def s14 := mk 50489 (List.replicate 8 0 ++ [4303601,46370955,86350535,125315256,162306899,192982567,219658111])
def s15 := mk 57691 (List.replicate 9 0 ++ [4353483,46416872,86393981,125352615,162331713,192989769,219658111])
def s16 := mk 83963 (List.replicate 10 0 ++ [4425672,46486590,86457612,125403701,162365187,193016041,219658111])
def s17 := mk 105882 (List.replicate 11 0 ++ [4517309,46572140,86530617,125459094,162413378,193037960,219658111])
def s18 := mk 118326 (List.replicate 12 0 ++ [4615303,46657589,86598454,125519729,162447741,193050404,219658111])
def s19 := mk 162292 (List.replicate 13 0 ++ [4744718,46769392,86703055,125598058,162504151,193094370,219658111])
def s20 := mk 197743 (List.replicate 14 0 ++ [4891972,46909444,86816835,125689919,162583568,193129821,219658111])
def s21 := mk 261426 (List.replicate 15 0 ++ [5095707,47086907,86972379,125833019,162682702,193193504,219658111])
def s22 := mk 368872 (List.replicate 16 0 ++ [5380616,47349897,87222925,126039599,162853831,193300950,219658111])
def s23 := mk 433585 (List.replicate 17 0 ++ [5708319,47665156,87494218,126275441,163025990,193365663,219658111])
def s24 := mk 468962 (List.replicate 18 0 ++ [6058955,47971826,87765437,126482977,163126080,193401040,219658111])
def s25 := mk 546165 (List.replicate 19 0 ++ [6442828,48320248,88050176,126660270,163238660,193478243,219658111])
def s26 := mk 588159 (List.replicate 20 0 ++ [6833244,48646981,88269463,126814844,163357857,193520237,219658111])
def s27 := mk 679364 (List.replicate 21 0 ++ [7251182,48957473,88515242,127025246,163491056,193611442,219658111])
def s28 := mk 1083936 (List.replicate 22 0 ++ [7966246,49607824,89130216,127563017,163986833,194016014,219658111])
def s29 := mk 1227083 (List.replicate 23 0 ++ [8759744,50365945,89811134,128201941,164534552,194159161,219658111])
def s30 := mk 1467814 (List.replicate 24 0 ++ [9758596,51287594,90690789,128990391,164918430,194399892,219658111])
def s31 := mk 1555421 (List.replicate 25 0 ++ [10767852,52254856,91566846,129461876,165246768,194487499,219658111])
def s32 := mk 2053685 (List.replicate 26 0 ++ [12233378,53629177,92536595,130288478,165832639,194985763,219658111])
def s33 := mk 2166190 (List.replicate 27 0 ++ [13720204,54711431,93475702,130986854,166443408,195098268,219658111])
def s34 := mk 2531555 (List.replicate 28 0 ++ [15167823,56015903,94539443,131962988,166921278,195463633,219658111])
def s35 := mk 2941299 (List.replicate 29 0 ++ [16882039,57489388,95925321,132850602,167696387,195873377,219658111])
def s36 := mk 3240818 (List.replicate 30 0 ++ [18655043,59174785,97112454,133925230,168405650,196172896,219658111])
def s37 := mk 3732271 (List.replicate 31 0 ++ [20831893,60853371,98678535,135125946,169196622,196664349,219658111])
def s38 := mk 4277607 (List.replicate 32 0 ++ [23055815,62964788,100424587,136462254,170233411,197209685,219658111])
def s39 := mk 4472013 (List.replicate 33 0 ++ [25361638,64905246,101955301,137693449,170973153,197404091,219658111])
def s40 := mk 5545264 (List.replicate 34 0 ++ [28375347,67509211,104259747,139506442,172240810,198477342,219658111])
def s41 := mk 5781200 (List.replicate 35 0 ++ [31215248,70049593,106308676,141010035,173549997,198713278,219658111])
def s42 := mk 6275577 (List.replicate 36 0 ++ [34250007,72592899,108306646,142813599,174280310,199207655,219658111])
def s43 := mk 6534330 (List.replicate 37 0 ++ [37052066,74849622,110368963,143802665,175033440,199466408,219658111])
def s44 := mk 8258831 (List.replicate 38 0 ++ [41033290,78636440,113082530,146280296,177016694,201190909,219658111])
def s45 := mk 10304056 (List.replicate 38 0 ++ [1322293,46865333,83395232,117605386,150308775,180786420,203236134,219658111])
def s46 := mk 11063491 (List.replicate 39 0 ++ [7913771,52383560,88677523,122393300,154837936,183591080,203995569,219658111])
def s47 := mk 11458577 (List.replicate 40 0 ++ [13827084,58060937,93860523,127317547,158037682,184745601,204390655,219658111])
def s48 := mk 12280398 (List.replicate 41 0 ++ [20326282,64065758,99606591,131339114,160014024,185962508,205212476,219658111])
def s49 := mk 13595036 (List.replicate 42 0 ++ [27645741,71126464,104942796,134630094,162545569,188098967,206527114,219658111])
def s50 := mk 14055844 (List.replicate 43 0 ++ [35167255,76923477,108694584,137622447,165142836,189874413,206987922,219658111])
def s51 := mk 16538025 (List.replicate 44 0 ++ [43446449,83157446,114169118,142701895,169400463,192817402,209470103,219658111])
def s52 := mk 18176960 (List.replicate 44 0 ++ [7882085,51319353,90270915,120887501,148598457,173982387,196938518,211109038,219658111])
def s53 := mk 19934794 (List.replicate 45 0 ++ [17512823,60190656,98747132,128541897,154938215,179861337,200335287,212866872,219658111])
def s54 := mk 21817143 (List.replicate 46 0 ++ [28266475,70549222,108283877,136764004,162699514,185140455,203975470,214749221,219658111])
def s55 := mk 22473252 (List.replicate 47 0 ++ [39281150,80742076,117162093,145181412,168634741,189436747,206513928,215405330,219658111])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,51531333,91677621,127636830,153173968,174988362,194032534,209227366,217462659,219658111])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,63914795,103600275,137077303,160975506,181032066,198193889,212732612,218910576,219658111])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,76584984,113788283,145626376,167766745,185940956,202446670,214928064,219658111,0])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,90755504,126319868,156400127,176658147,194176249,208624634,219658111,0,0])
def s60 := mk 37011975 (List.replicate 50 0 ++ [22081292,67357782,109590519,143397049,171594959,191196870,206657643,219658111,0,0,0])
def s61 := mk 38978966 (List.replicate 51 0 ++ [44522233,88159788,128634691,160558872,188100673,205645255,219658111] ++ List.replicate 4 0)
def s62 := mk 39991354 (List.replicate 51 0 ++ [19816075,66336627,108216348,146808902,178076974,203561446,219658111] ++ List.replicate 5 0)
def s63 := mk 42075163 (List.replicate 52 0 ++ [43714278,88476996,128474368,166410813,195621556,219658111] ++ List.replicate 6 0)
def s64 := mk 50015053 (List.replicate 52 0 ++ [24519697,73794537,116674906,156016169,191895285,219658111] ++ List.replicate 7 0)
def s65 := mk 53741324 (List.replicate 52 0 ++ [2672993,58326227,105718718,147942978,185226912,219658111] ++ List.replicate 8 0)
def s66 := mk 60409697 (List.replicate 53 0 ++ [43147896,96918781,143655163,183822094,219658111] ++ List.replicate 9 0)
def s67 := mk 61814515 (List.replicate 53 0 ++ [24308750,83145268,136260044,180939097,219658111] ++ List.replicate 10 0)
def s68 := mk 64697512 (List.replicate 53 0 ++ [3036525,67189119,125369528,176426975,219658111] ++ List.replicate 11 0)
def s69 := mk 69209634 (List.replicate 54 0 ++ [50429016,113925501,170048581,219658111] ++ List.replicate 12 0)
def s70 := mk 75588028 (List.replicate 54 0 ++ [36360116,103543792,164982948,219658111] ++ List.replicate 13 0)
def s71 := mk 80653661 (List.replicate 54 0 ++ [21605256,94540525,159666872,219658111] ++ List.replicate 14 0)
def s72 := mk 85969737 (List.replicate 54 0 ++ [4072506,85101741,155979681,219658111] ++ List.replicate 15 0)
def s73 := mk 89656928 (List.replicate 55 0 ++ [71256182,150228088,219658111] ++ List.replicate 16 0)
def s74 := mk 95408521 (List.replicate 55 0 ++ [58927363,142134122,219658111] ++ List.replicate 17 0)
def s75 := mk 103502487 (List.replicate 55 0 ++ [45834296,137899269,219658111] ++ List.replicate 18 0)
def s76 := mk 107737340 (List.replicate 55 0 ++ [25148033,129041055,219658111] ++ List.replicate 18 0)
def s77 := mk 116595554 (List.replicate 55 0 ++ [10850370,117213006,219658111] ++ List.replicate 18 0)
def s78 := mk 128423603 (List.replicate 56 0 ++ [114743392,219658111] ++ List.replicate 18 0)
def s79 := mk 130893217 (List.replicate 56 0 ++ [101856821,219658111] ++ List.replicate 18 0)
def s80 := mk 143779788 (List.replicate 56 0 ++ [99169421,219658111] ++ List.replicate 18 0)
def s81 := mk 146467188 (List.replicate 56 0 ++ [90880843,219658111] ++ List.replicate 18 0)
def s82 := mk 154755766 (List.replicate 56 0 ++ [85162984,219658111] ++ List.replicate 18 0)
def s83 := mk 160473625 (List.replicate 56 0 ++ [76290929,219658111] ++ List.replicate 18 0)
def s84 := mk 169345680 (List.replicate 56 0 ++ [63895339,219658111] ++ List.replicate 18 0)
def s85 := mk 181741270 (List.replicate 56 0 ++ [57448378,219658111] ++ List.replicate 18 0)
def s86 := mk 188188231 (List.replicate 56 0 ++ [54161325,219658111] ++ List.replicate 18 0)
def s87 := mk 191475284 (List.replicate 56 0 ++ [47458226,219658111] ++ List.replicate 18 0)
def s88 := mk 198178383 (List.replicate 56 0 ++ [26290057,219658111] ++ List.replicate 18 0)
def s89 := mk 219346552 (List.replicate 56 0 ++ [11265215,219658111] ++ List.replicate 18 0)
def s90 := mk 234371394 (List.replicate 56 0 ++ [3469740,219658111] ++ List.replicate 18 0)
def s91 := mk 242166869 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s92 := mk 258339575 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s93 := mk 266723142 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s94 := mk 279679019 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s95 := mk 307000902 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s96 := mk 311742141 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s97 := mk 356925699 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s98 := mk 373025107 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s99 := mk 401060175 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s100 := mk 418622279 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s101 := mk 436754938 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s102 := mk 442928057 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s103 := mk 461840496 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s104 := mk 494699149 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s105 := mk 515237580 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s106 := mk 536408990 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s107 := mk 543609010 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s108 := mk 565644440 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s109 := mk 588343089 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s110 := mk 603850478 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s111 := mk 611718133 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s112 := mk 660550758 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s113 := mk 703429984 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s114 := mk 712250315 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s115 := mk 730139562 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s116 := mk 757602647 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s117 := mk 785833279 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s118 := mk 795416501 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s119 := mk 854769496 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s120 := mk 875272801 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s121 := mk 906716613 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s122 := mk 949950439 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s123 := mk 1006145595 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s124 := mk 1052867449 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s125 := mk 1113536148 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s126 := mk 1163928766 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s127 := mk 1202831123 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s128 := mk 1242700611 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s129 := mk 1269825410 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s130 := mk 1325404700 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s131 := mk 1368271485 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def s132 := mk 1397421386 (List.replicate 57 0 ++ [219658111] ++ List.replicate 18 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(219658111,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(219658111,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(219658111,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(219658111,0)] steps=true := both1.2
end Pure57
end
section
namespace Pure57
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 219658111 (answerWord steps 57 219658111)=n} := ⟨103454123,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count73 : PrimeFourthCover.missed 73=405774535 := by
  have result := bounded_count (r:=73) (b:=509228658) (k:=57) (h:=0) (K:=75) base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail57
  rw [show 509228658-base 57=219658111 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count218 : PrimeFourthCover.missed 218=405774537 := by
  have result := bounded_count (r:=218) (b:=509228658) (k:=57) (h:=2) (K:=75) base (by decide) steps
    219658111 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail57
  rw [show 509228658-base 57=219658111 by decide +kernel,population.property] at result
  exact result
end Pure57
end
section
namespace Pure58
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([224038058,254746593])
def s2 := mk 61 ([187026144,224038109,254746593])
def s3 := mk 119 ([148047297,187026253,224038167,254746593])
def s4 := mk 348 ([108056291,148047635,187026540,224038396,254746593])
def s5 := mk 543 ([65981671,108056824,148048117,187026964,224038591,254746593])
def s6 := mk 1166 ([15967784,65982827,108057929,148049164,187027782,224039214,254746593])
def s7 := mk 2947 ([0,15970721,65985713,108060757,148051763,187030186,224040995,254746593])
def s8 := mk 3848 ([0,0,15974508,65989442,108064257,148055068,187032868,224041896,254746593])
def s9 := mk 7809 ([0,0,0,15982198,65996903,108071523,148061711,187037730,224045857,254746593])
def s10 := mk 11774 (List.replicate 4 0 ++ [15993624,66008134,108082131,148070538,187045656,224049822,254746593])
def s11 := mk 14245 (List.replicate 5 0 ++ [16007326,66021213,108093429,148080935,187052092,224052293,254746593])
def s12 := mk 20332 (List.replicate 6 0 ++ [16026492,66038598,108109913,148093458,187060650,224058380,254746593])
def s13 := mk 32877 (List.replicate 7 0 ++ [16056422,66067627,108134981,148114561,187079282,224070925,254746593])
def s14 := mk 50489 (List.replicate 8 0 ++ [16103063,66110307,108173696,148150805,187109439,224088537,254746593])
def s15 := mk 57691 (List.replicate 9 0 ++ [16152945,66156224,108217142,148188164,187134253,224095739,254746593])
def s16 := mk 83963 (List.replicate 10 0 ++ [16225134,66225942,108280773,148239250,187167727,224122011,254746593])
def s17 := mk 105882 (List.replicate 11 0 ++ [16316771,66311492,108353778,148294643,187215918,224143930,254746593])
def s18 := mk 118326 (List.replicate 12 0 ++ [16414765,66396941,108421615,148355278,187250281,224156374,254746593])
def s19 := mk 162292 (List.replicate 13 0 ++ [16544180,66508744,108526216,148433607,187306691,224200340,254746593])
def s20 := mk 197743 (List.replicate 14 0 ++ [16691434,66648796,108639996,148525468,187386108,224235791,254746593])
def s21 := mk 261426 (List.replicate 15 0 ++ [16895169,66826259,108795540,148668568,187485242,224299474,254746593])
def s22 := mk 368872 (List.replicate 16 0 ++ [17180078,67089249,109046086,148875148,187656371,224406920,254746593])
def s23 := mk 433585 (List.replicate 17 0 ++ [17507781,67404508,109317379,149110990,187828530,224471633,254746593])
def s24 := mk 468962 (List.replicate 18 0 ++ [17858417,67711178,109588598,149318526,187928620,224507010,254746593])
def s25 := mk 546165 (List.replicate 19 0 ++ [18242290,68059600,109873337,149495819,188041200,224584213,254746593])
def s26 := mk 588159 (List.replicate 20 0 ++ [18632706,68386333,110092624,149650393,188160397,224626207,254746593])
def s27 := mk 679364 (List.replicate 21 0 ++ [19050644,68696825,110338403,149860795,188293596,224717412,254746593])
def s28 := mk 1083936 (List.replicate 22 0 ++ [19765708,69347176,110953377,150398566,188789373,225121984,254746593])
def s29 := mk 1227083 (List.replicate 23 0 ++ [20559206,70105297,111634295,151037490,189337092,225265131,254746593])
def s30 := mk 1467814 (List.replicate 24 0 ++ [21558058,71026946,112513950,151825940,189720970,225505862,254746593])
def s31 := mk 1555421 (List.replicate 25 0 ++ [22567314,71994208,113390007,152297425,190049308,225593469,254746593])
def s32 := mk 2053685 (List.replicate 26 0 ++ [24032840,73368529,114359756,153124027,190635179,226091733,254746593])
def s33 := mk 2166190 (List.replicate 27 0 ++ [25519666,74450783,115298863,153822403,191245948,226204238,254746593])
def s34 := mk 2531555 (List.replicate 28 0 ++ [26967285,75755255,116362604,154798537,191723818,226569603,254746593])
def s35 := mk 2941299 (List.replicate 29 0 ++ [28681501,77228740,117748482,155686151,192498927,226979347,254746593])
def s36 := mk 3240818 (List.replicate 30 0 ++ [30454505,78914137,118935615,156760779,193208190,227278866,254746593])
def s37 := mk 3732271 (List.replicate 31 0 ++ [32631355,80592723,120501696,157961495,193999162,227770319,254746593])
def s38 := mk 4277607 (List.replicate 32 0 ++ [34855277,82704140,122247748,159297803,195035951,228315655,254746593])
def s39 := mk 4472013 (List.replicate 33 0 ++ [37161100,84644598,123778462,160528998,195775693,228510061,254746593])
def s40 := mk 5545264 (List.replicate 34 0 ++ [40174809,87248563,126082908,162341991,197043350,229583312,254746593])
def s41 := mk 5781200 (List.replicate 35 0 ++ [43014710,89788945,128131837,163845584,198352537,229819248,254746593])
def s42 := mk 6275577 (List.replicate 36 0 ++ [46049469,92332251,130129807,165649148,199082850,230313625,254746593])
def s43 := mk 6534330 (List.replicate 37 0 ++ [48851528,94588974,132192124,166638214,199835980,230572378,254746593])
def s44 := mk 8258831 (List.replicate 37 0 ++ [3369035,52832752,98375792,134905691,169115845,201819234,232296879,254746593])
def s45 := mk 10304056 (List.replicate 38 0 ++ [9395484,58664795,103134584,139428547,173144324,205588960,234342104,254746593])
def s46 := mk 11063491 (List.replicate 39 0 ++ [15986962,64183022,108416875,144216461,177673485,208393620,235101539,254746593])
def s47 := mk 11458577 (List.replicate 40 0 ++ [21900275,69860399,113599875,149140708,180873231,209548141,235496625,254746593])
def s48 := mk 12280398 (List.replicate 41 0 ++ [28399473,75865220,119345943,153162275,182849573,210765048,236318446,254746593])
def s49 := mk 13595036 (List.replicate 42 0 ++ [35718932,82925926,124682148,156453255,185381118,212901507,237633084,254746593])
def s50 := mk 14055844 (List.replicate 43 0 ++ [43240446,88722939,128433936,159445608,187978385,214676953,238093892,254746593])
def s51 := mk 16538025 (List.replicate 44 0 ++ [51519640,94956908,133908470,164525056,192236012,217619942,240576073,254746593])
def s52 := mk 18176960 (List.replicate 44 0 ++ [9286903,59392544,102070377,140626853,170421618,196817936,221741058,242215008,254746593])
def s53 := mk 19934794 (List.replicate 45 0 ++ [18917641,68263847,110546594,148281249,176761376,202696886,225137827,243972842,254746593])
def s54 := mk 21817143 (List.replicate 46 0 ++ [29671293,78622413,120083339,156503356,184522675,207976004,228778010,245855191,254746593])
def s55 := mk 22473252 (List.replicate 47 0 ++ [40685968,88815267,128961555,164920764,190457902,212272296,231316468,246511300,254746593])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,52936151,99750812,139436292,172913320,196811523,216868083,234029906,248568629,254746593])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,65319613,111673466,148876765,180714858,202855227,221029438,237535152,250016546,254746593])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,77989802,121861474,157425838,187506097,207764117,225282219,239730604,250764081,254746593])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,92160322,134393059,168199589,196397499,215999410,231460183,244460651,254746593,0])
def s60 := mk 37011975 (List.replicate 50 0 ++ [19198295,67357782,110995337,151470240,183394421,210936222,228480804,242493660,254746593,0,0])
def s61 := mk 38978966 (List.replicate 51 0 ++ [41639236,88159788,130039509,168632063,199900135,225384607,241481272,254746593,0,0,0])
def s62 := mk 39991354 (List.replicate 51 0 ++ [12420956,63453630,108216348,148213720,186150165,215360908,239397463,254746593] ++ List.replicate 4 0)
def s63 := mk 42075163 (List.replicate 52 0 ++ [36319159,85593999,128474368,167815631,203694747,231457573,254746593] ++ List.replicate 5 0)
def s64 := mk 50015053 (List.replicate 52 0 ++ [10746184,66399418,113791909,156016169,193300103,227731302,254746593] ++ List.replicate 6 0)
def s65 := mk 53741324 (List.replicate 53 0 ++ [44552714,98323599,145059981,185226912,221062929,254746593] ++ List.replicate 7 0)
def s66 := mk 60409697 (List.replicate 53 0 ++ [24308750,83145268,136260044,180939097,219658111,254746593] ++ List.replicate 8 0)
def s67 := mk 61814515 (List.replicate 53 0 ++ [153528,64306122,122486531,173543978,216775114,254746593] ++ List.replicate 9 0)
def s68 := mk 64697512 (List.replicate 54 0 ++ [43033897,106530382,162653462,212262992,254746593] ++ List.replicate 10 0)
def s69 := mk 69209634 (List.replicate 54 0 ++ [22586603,89770279,151209435,205884598,254746593] ++ List.replicate 11 0)
def s70 := mk 75588028 (List.replicate 54 0 ++ [2766110,75701379,140827726,200818965,254746593] ++ List.replicate 12 0)
def s71 := mk 80653661 (List.replicate 55 0 ++ [60946519,131824459,195502889,254746593] ++ List.replicate 13 0)
def s72 := mk 85969737 (List.replicate 55 0 ++ [43413769,122385675,191815698,254746593] ++ List.replicate 14 0)
def s73 := mk 89656928 (List.replicate 55 0 ++ [25333357,108540116,186064105,254746593] ++ List.replicate 15 0)
def s74 := mk 95408521 (List.replicate 55 0 ++ [4146324,96211297,177970139,254746593] ++ List.replicate 16 0)
def s75 := mk 103502487 (List.replicate 56 0 ++ [83118230,173735286,254746593] ++ List.replicate 17 0)
def s76 := mk 107737340 (List.replicate 56 0 ++ [62431967,164877072,254746593] ++ List.replicate 17 0)
def s77 := mk 116595554 (List.replicate 56 0 ++ [48134304,153049023,254746593] ++ List.replicate 17 0)
def s78 := mk 128423603 (List.replicate 56 0 ++ [32778119,150579409,254746593] ++ List.replicate 17 0)
def s79 := mk 130893217 (List.replicate 56 0 ++ [17204148,137692838,254746593] ++ List.replicate 17 0)
def s80 := mk 143779788 (List.replicate 56 0 ++ [6228170,135005438,254746593] ++ List.replicate 17 0)
def s81 := mk 146467188 (List.replicate 57 0 ++ [126716860,254746593] ++ List.replicate 17 0)
def s82 := mk 154755766 (List.replicate 57 0 ++ [120999001,254746593] ++ List.replicate 17 0)
def s83 := mk 160473625 (List.replicate 57 0 ++ [112126946,254746593] ++ List.replicate 17 0)
def s84 := mk 169345680 (List.replicate 57 0 ++ [99731356,254746593] ++ List.replicate 17 0)
def s85 := mk 181741270 (List.replicate 57 0 ++ [93284395,254746593] ++ List.replicate 17 0)
def s86 := mk 188188231 (List.replicate 57 0 ++ [89997342,254746593] ++ List.replicate 17 0)
def s87 := mk 191475284 (List.replicate 57 0 ++ [83294243,254746593] ++ List.replicate 17 0)
def s88 := mk 198178383 (List.replicate 57 0 ++ [62126074,254746593] ++ List.replicate 17 0)
def s89 := mk 219346552 (List.replicate 57 0 ++ [47101232,254746593] ++ List.replicate 17 0)
def s90 := mk 234371394 (List.replicate 57 0 ++ [39305757,254746593] ++ List.replicate 17 0)
def s91 := mk 242166869 (List.replicate 57 0 ++ [23133051,254746593] ++ List.replicate 17 0)
def s92 := mk 258339575 (List.replicate 57 0 ++ [14749484,254746593] ++ List.replicate 17 0)
def s93 := mk 266723142 (List.replicate 57 0 ++ [1793607,254746593] ++ List.replicate 17 0)
def s94 := mk 279679019 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s95 := mk 307000902 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s96 := mk 311742141 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s97 := mk 356925699 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s98 := mk 373025107 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s99 := mk 401060175 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s100 := mk 418622279 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s101 := mk 436754938 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s102 := mk 442928057 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s103 := mk 461840496 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s104 := mk 494699149 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s105 := mk 515237580 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s106 := mk 536408990 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s107 := mk 543609010 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s108 := mk 565644440 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s109 := mk 588343089 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s110 := mk 603850478 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s111 := mk 611718133 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s112 := mk 660550758 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s113 := mk 703429984 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s114 := mk 712250315 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s115 := mk 730139562 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s116 := mk 757602647 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s117 := mk 785833279 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s118 := mk 795416501 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s119 := mk 854769496 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s120 := mk 875272801 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s121 := mk 906716613 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s122 := mk 949950439 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s123 := mk 1006145595 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s124 := mk 1052867449 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s125 := mk 1113536148 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s126 := mk 1163928766 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s127 := mk 1202831123 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s128 := mk 1242700611 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s129 := mk 1269825410 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s130 := mk 1325404700 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s131 := mk 1368271485 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def s132 := mk 1397421386 (List.replicate 58 0 ++ [254746593] ++ List.replicate 17 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(254746593,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(254746593,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(254746593,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(254746593,0)] steps=true := both1.2
end Pure58
end
section
namespace Pure58
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 254746593 (answerWord steps 58 254746593)=n} := ⟨125853844,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count74 : PrimeFourthCover.missed 74=445189329 := by
  have result := bounded_count (r:=74) (b:=571043173) (k:=58) (h:=0) (K:=75) base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail58
  rw [show 571043173-base 58=254746593 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count219 : PrimeFourthCover.missed 219=445189331 := by
  have result := bounded_count (r:=219) (b:=571043173) (k:=58) (h:=2) (K:=75) base (by decide) steps
    254746593 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail58
  rw [show 571043173-base 58=254746593 by decide +kernel,population.property] at result
  exact result
end Pure58
end
section
namespace Pure59
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([251723595,288735560])
def s2 := mk 61 ([212744690,251723646,288735560])
def s3 := mk 119 ([172753455,212744799,251723704,288735560])
def s4 := mk 348 ([130678640,172753793,212745086,251723933,288735560])
def s5 := mk 543 ([80664130,130679173,172754275,212745510,251724128,288735560])
def s6 := mk 1166 ([26923972,80665286,130680278,172755322,212746328,251724751,288735560])
def s7 := mk 2947 ([0,26926909,80668172,130683106,172757921,212748732,251726532,288735560])
def s8 := mk 3848 ([0,0,26930696,80671901,130686606,172761226,212751414,251727433,288735560])
def s9 := mk 7809 ([0,0,0,26938386,80679362,130693872,172767869,212756276,251731394,288735560])
def s10 := mk 11774 (List.replicate 4 0 ++ [26949812,80690593,130704480,172776696,212764202,251735359,288735560])
def s11 := mk 14245 (List.replicate 5 0 ++ [26963514,80703672,130715778,172787093,212770638,251737830,288735560])
def s12 := mk 20332 (List.replicate 6 0 ++ [26982680,80721057,130732262,172799616,212779196,251743917,288735560])
def s13 := mk 32877 (List.replicate 7 0 ++ [27012610,80750086,130757330,172820719,212797828,251756462,288735560])
def s14 := mk 50489 (List.replicate 8 0 ++ [27059251,80792766,130796045,172856963,212827985,251774074,288735560])
def s15 := mk 57691 (List.replicate 9 0 ++ [27109133,80838683,130839491,172894322,212852799,251781276,288735560])
def s16 := mk 83963 (List.replicate 10 0 ++ [27181322,80908401,130903122,172945408,212886273,251807548,288735560])
def s17 := mk 105882 (List.replicate 11 0 ++ [27272959,80993951,130976127,173000801,212934464,251829467,288735560])
def s18 := mk 118326 (List.replicate 12 0 ++ [27370953,81079400,131043964,173061436,212968827,251841911,288735560])
def s19 := mk 162292 (List.replicate 13 0 ++ [27500368,81191203,131148565,173139765,213025237,251885877,288735560])
def s20 := mk 197743 (List.replicate 14 0 ++ [27647622,81331255,131262345,173231626,213104654,251921328,288735560])
def s21 := mk 261426 (List.replicate 15 0 ++ [27851357,81508718,131417889,173374726,213203788,251985011,288735560])
def s22 := mk 368872 (List.replicate 16 0 ++ [28136266,81771708,131668435,173581306,213374917,252092457,288735560])
def s23 := mk 433585 (List.replicate 17 0 ++ [28463969,82086967,131939728,173817148,213547076,252157170,288735560])
def s24 := mk 468962 (List.replicate 18 0 ++ [28814605,82393637,132210947,174024684,213647166,252192547,288735560])
def s25 := mk 546165 (List.replicate 19 0 ++ [29198478,82742059,132495686,174201977,213759746,252269750,288735560])
def s26 := mk 588159 (List.replicate 20 0 ++ [29588894,83068792,132714973,174356551,213878943,252311744,288735560])
def s27 := mk 679364 (List.replicate 21 0 ++ [30006832,83379284,132960752,174566953,214012142,252402949,288735560])
def s28 := mk 1083936 (List.replicate 22 0 ++ [30721896,84029635,133575726,175104724,214507919,252807521,288735560])
def s29 := mk 1227083 (List.replicate 23 0 ++ [31515394,84787756,134256644,175743648,215055638,252950668,288735560])
def s30 := mk 1467814 (List.replicate 24 0 ++ [32514246,85709405,135136299,176532098,215439516,253191399,288735560])
def s31 := mk 1555421 (List.replicate 25 0 ++ [33523502,86676667,136012356,177003583,215767854,253279006,288735560])
def s32 := mk 2053685 (List.replicate 26 0 ++ [34989028,88050988,136982105,177830185,216353725,253777270,288735560])
def s33 := mk 2166190 (List.replicate 27 0 ++ [36475854,89133242,137921212,178528561,216964494,253889775,288735560])
def s34 := mk 2531555 (List.replicate 28 0 ++ [37923473,90437714,138984953,179504695,217442364,254255140,288735560])
def s35 := mk 2941299 (List.replicate 29 0 ++ [39637689,91911199,140370831,180392309,218217473,254664884,288735560])
def s36 := mk 3240818 (List.replicate 30 0 ++ [41410693,93596596,141557964,181466937,218926736,254964403,288735560])
def s37 := mk 3732271 (List.replicate 31 0 ++ [43587543,95275182,143124045,182667653,219717708,255455856,288735560])
def s38 := mk 4277607 (List.replicate 32 0 ++ [45811465,97386599,144870097,184003961,220754497,256001192,288735560])
def s39 := mk 4472013 (List.replicate 33 0 ++ [48117288,99327057,146400811,185235156,221494239,256195598,288735560])
def s40 := mk 5545264 (List.replicate 34 0 ++ [51130997,101931022,148705257,187048149,222761896,257268849,288735560])
def s41 := mk 5781200 (List.replicate 35 0 ++ [53970898,104471404,150754186,188551742,224071083,257504785,288735560])
def s42 := mk 6275577 (List.replicate 36 0 ++ [57005657,107014710,152752156,190355306,224801396,257999162,288735560])
def s43 := mk 6534330 (List.replicate 36 0 ++ [3130290,59807716,109271433,154814473,191344372,225554526,258257915,288735560])
def s44 := mk 8258831 (List.replicate 37 0 ++ [7656850,63788940,113058251,157528040,193822003,227537780,259982416,288735560])
def s45 := mk 10304056 (List.replicate 38 0 ++ [13683299,69620983,117817043,162050896,197850482,231307506,262027641,288735560])
def s46 := mk 11063491 (List.replicate 39 0 ++ [20274777,75139210,123099334,166838810,202379643,234112166,262787076,288735560])
def s47 := mk 11458577 (List.replicate 40 0 ++ [26188090,80816587,128282334,171763057,205579389,235266687,263182162,288735560])
def s48 := mk 12280398 (List.replicate 41 0 ++ [32687288,86821408,134028402,175784624,207555731,236483594,264003983,288735560])
def s49 := mk 13595036 (List.replicate 42 0 ++ [40006747,93882114,139364607,179075604,210087276,238620053,265318621,288735560])
def s50 := mk 14055844 (List.replicate 43 0 ++ [47528261,99679127,143116395,182067957,212684543,240395499,265779429,288735560])
def s51 := mk 16538025 (List.replicate 43 0 ++ [2251771,55807455,105913096,148590929,187147405,216942170,243338488,268261610,288735560])
def s52 := mk 18176960 (List.replicate 44 0 ++ [12169900,63680359,113026565,155309312,193043967,221524094,247459604,269900545,288735560])
def s53 := mk 19934794 (List.replicate 45 0 ++ [21800638,72551662,121502782,162963708,199383725,227403044,250856373,271658379,288735560])
def s54 := mk 21817143 (List.replicate 46 0 ++ [32554290,82910228,131039527,171185815,207145024,232682162,254496556,273540728,288735560])
def s55 := mk 22473252 (List.replicate 47 0 ++ [43568965,93103082,139917743,179603223,213080251,236978454,257035014,274196837,288735560])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,55819148,104038627,150392480,187595779,219433872,241574241,259748452,276254166,288735560])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,68202610,115961281,159832953,195397317,225477576,245735596,263253698,277702083,288735560])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,80872799,126149289,168382026,202188556,230386466,249988377,265449150,278449618,288735560])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,95043319,138680874,179155777,211079958,238621759,256166341,270179197,282432130,288735560])
def s60 := mk 37011975 (List.replicate 50 0 ++ [14686173,67357782,113878334,155758055,194350609,225618681,251103153,267199818,280465139,288735560,0])
def s61 := mk 38978966 (List.replicate 51 0 ++ [37127114,88159788,132922506,172919878,210856323,240067066,264103621,279452751,288735560,0,0])
def s62 := mk 39991354 (List.replicate 51 0 ++ [1530440,58941508,108216348,151096717,190437980,226317096,254079922,277368942,288735560,0,0,0])
def s63 := mk 42075163 (List.replicate 52 0 ++ [25428643,81081877,128474368,170698628,207982562,242413761,269429052,288735560] ++ List.replicate 4 0)
def s64 := mk 50015053 (List.replicate 53 0 ++ [55508902,109279787,156016169,196183100,232019117,265702781,288735560] ++ List.replicate 5 0)
def s65 := mk 53741324 (List.replicate 53 0 ++ [28596565,87433083,140547859,185226912,223945926,259034408,288735560] ++ List.replicate 6 0)
def s66 := mk 60409697 (List.replicate 53 0 ++ [3036525,67189119,125369528,176426975,219658111,257629590,288735560] ++ List.replicate 7 0)
def s67 := mk 61814515 (List.replicate 54 0 ++ [43033897,106530382,162653462,212262992,254746593,288735560] ++ List.replicate 8 0)
def s68 := mk 64697512 (List.replicate 54 0 ++ [18074481,85258157,146697313,201372476,250234471,288735560] ++ List.replicate 9 0)
def s69 := mk 69209634 (List.replicate 55 0 ++ [64810863,129937210,189928449,243856077,288735560] ++ List.replicate 10 0)
def s70 := mk 75588028 (List.replicate 55 0 ++ [44990370,115868310,179546740,238790444,288735560] ++ List.replicate 11 0)
def s71 := mk 80653661 (List.replicate 55 0 ++ [22141544,101113450,170543473,233474368,288735560] ++ List.replicate 12 0)
def s72 := mk 85969737 (List.replicate 55 0 ++ [373941,83580700,161104689,229787177,288735560] ++ List.replicate 13 0)
def s73 := mk 89656928 (List.replicate 56 0 ++ [65500288,147259130,224035584,288735560] ++ List.replicate 14 0)
def s74 := mk 95408521 (List.replicate 56 0 ++ [44313255,134930311,215941618,288735560] ++ List.replicate 15 0)
def s75 := mk 103502487 (List.replicate 56 0 ++ [19392139,121837244,211706765,288735560] ++ List.replicate 16 0)
def s76 := mk 107737340 (List.replicate 57 0 ++ [101150981,202848551,288735560] ++ List.replicate 16 0)
def s77 := mk 116595554 (List.replicate 57 0 ++ [86853318,191020502,288735560] ++ List.replicate 16 0)
def s78 := mk 128423603 (List.replicate 57 0 ++ [71497133,188550888,288735560] ++ List.replicate 16 0)
def s79 := mk 130893217 (List.replicate 57 0 ++ [55923162,175664317,288735560] ++ List.replicate 16 0)
def s80 := mk 143779788 (List.replicate 57 0 ++ [44947184,172976917,288735560] ++ List.replicate 16 0)
def s81 := mk 146467188 (List.replicate 57 0 ++ [30940747,164688339,288735560] ++ List.replicate 16 0)
def s82 := mk 154755766 (List.replicate 57 0 ++ [16350833,158970480,288735560] ++ List.replicate 16 0)
def s83 := mk 160473625 (List.replicate 58 0 ++ [150098425,288735560] ++ List.replicate 16 0)
def s84 := mk 169345680 (List.replicate 58 0 ++ [137702835,288735560] ++ List.replicate 16 0)
def s85 := mk 181741270 (List.replicate 58 0 ++ [131255874,288735560] ++ List.replicate 16 0)
def s86 := mk 188188231 (List.replicate 58 0 ++ [127968821,288735560] ++ List.replicate 16 0)
def s87 := mk 191475284 (List.replicate 58 0 ++ [121265722,288735560] ++ List.replicate 16 0)
def s88 := mk 198178383 (List.replicate 58 0 ++ [100097553,288735560] ++ List.replicate 16 0)
def s89 := mk 219346552 (List.replicate 58 0 ++ [85072711,288735560] ++ List.replicate 16 0)
def s90 := mk 234371394 (List.replicate 58 0 ++ [77277236,288735560] ++ List.replicate 16 0)
def s91 := mk 242166869 (List.replicate 58 0 ++ [61104530,288735560] ++ List.replicate 16 0)
def s92 := mk 258339575 (List.replicate 58 0 ++ [52720963,288735560] ++ List.replicate 16 0)
def s93 := mk 266723142 (List.replicate 58 0 ++ [39765086,288735560] ++ List.replicate 16 0)
def s94 := mk 279679019 (List.replicate 58 0 ++ [12443203,288735560] ++ List.replicate 16 0)
def s95 := mk 307000902 (List.replicate 58 0 ++ [7701964,288735560] ++ List.replicate 16 0)
def s96 := mk 311742141 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s97 := mk 356925699 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s98 := mk 373025107 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s99 := mk 401060175 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s100 := mk 418622279 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s101 := mk 436754938 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s102 := mk 442928057 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s103 := mk 461840496 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s104 := mk 494699149 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s105 := mk 515237580 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s106 := mk 536408990 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s107 := mk 543609010 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s108 := mk 565644440 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s109 := mk 588343089 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s110 := mk 603850478 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s111 := mk 611718133 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s112 := mk 660550758 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s113 := mk 703429984 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s114 := mk 712250315 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s115 := mk 730139562 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s116 := mk 757602647 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s117 := mk 785833279 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s118 := mk 795416501 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s119 := mk 854769496 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s120 := mk 875272801 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s121 := mk 906716613 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s122 := mk 949950439 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s123 := mk 1006145595 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s124 := mk 1052867449 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s125 := mk 1113536148 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s126 := mk 1163928766 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s127 := mk 1202831123 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s128 := mk 1242700611 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s129 := mk 1269825410 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s130 := mk 1325404700 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s131 := mk 1368271485 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def s132 := mk 1397421386 (List.replicate 59 0 ++ [288735560] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(288735560,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(288735560,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(288735560,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(288735560,0)] steps=true := both1.2
end Pure59
end
section
namespace Pure59
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 288735560 (answerWord steps 59 288735560)=n} := ⟨147922162,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count75 : PrimeFourthCover.missed 75=487818523 := by
  have result := bounded_count (r:=75) (b:=635740685) (k:=59) (h:=0) (K:=75) base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail59
  rw [show 635740685-base 59=288735560 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count220 : PrimeFourthCover.missed 220=487818525 := by
  have result := bounded_count (r:=220) (b:=635740685) (k:=59) (h:=2) (K:=75) base (by decide) steps
    288735560 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail59
  rw [show 635740685-base 59=288735560 by decide +kernel,population.property] at result
  exact result
end Pure59
end
section
namespace Pure60
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([281954263,320933219])
def s2 := mk 61 ([241962970,281954314,320933219])
def s3 := mk 119 ([199887926,241963079,281954372,320933219])
def s4 := mk 348 ([149873221,199888264,241963366,281954601,320933219])
def s5 := mk 543 ([96132440,149873754,199888746,241963790,281954796,320933219])
def s6 := mk 1166 ([35723909,96133596,149874859,199889793,241964608,281955419,320933219])
def s7 := mk 2947 ([0,35726846,96136482,149877687,199892392,241967012,281957200,320933219])
def s8 := mk 3848 ([0,0,35730633,96140211,149881187,199895697,241969694,281958101,320933219])
def s9 := mk 7809 ([0,0,0,35738323,96147672,149888453,199902340,241974556,281962062,320933219])
def s10 := mk 11774 (List.replicate 4 0 ++ [35749749,96158903,149899061,199911167,241982482,281966027,320933219])
def s11 := mk 14245 (List.replicate 5 0 ++ [35763451,96171982,149910359,199921564,241988918,281968498,320933219])
def s12 := mk 20332 (List.replicate 6 0 ++ [35782617,96189367,149926843,199934087,241997476,281974585,320933219])
def s13 := mk 32877 (List.replicate 7 0 ++ [35812547,96218396,149951911,199955190,242016108,281987130,320933219])
def s14 := mk 50489 (List.replicate 8 0 ++ [35859188,96261076,149990626,199991434,242046265,282004742,320933219])
def s15 := mk 57691 (List.replicate 9 0 ++ [35909070,96306993,150034072,200028793,242071079,282011944,320933219])
def s16 := mk 83963 (List.replicate 10 0 ++ [35981259,96376711,150097703,200079879,242104553,282038216,320933219])
def s17 := mk 105882 (List.replicate 11 0 ++ [36072896,96462261,150170708,200135272,242152744,282060135,320933219])
def s18 := mk 118326 (List.replicate 12 0 ++ [36170890,96547710,150238545,200195907,242187107,282072579,320933219])
def s19 := mk 162292 (List.replicate 13 0 ++ [36300305,96659513,150343146,200274236,242243517,282116545,320933219])
def s20 := mk 197743 (List.replicate 14 0 ++ [36447559,96799565,150456926,200366097,242322934,282151996,320933219])
def s21 := mk 261426 (List.replicate 15 0 ++ [36651294,96977028,150612470,200509197,242422068,282215679,320933219])
def s22 := mk 368872 (List.replicate 16 0 ++ [36936203,97240018,150863016,200715777,242593197,282323125,320933219])
def s23 := mk 433585 (List.replicate 17 0 ++ [37263906,97555277,151134309,200951619,242765356,282387838,320933219])
def s24 := mk 468962 (List.replicate 18 0 ++ [37614542,97861947,151405528,201159155,242865446,282423215,320933219])
def s25 := mk 546165 (List.replicate 19 0 ++ [37998415,98210369,151690267,201336448,242978026,282500418,320933219])
def s26 := mk 588159 (List.replicate 20 0 ++ [38388831,98537102,151909554,201491022,243097223,282542412,320933219])
def s27 := mk 679364 (List.replicate 21 0 ++ [38806769,98847594,152155333,201701424,243230422,282633617,320933219])
def s28 := mk 1083936 (List.replicate 22 0 ++ [39521833,99497945,152770307,202239195,243726199,283038189,320933219])
def s29 := mk 1227083 (List.replicate 23 0 ++ [40315331,100256066,153451225,202878119,244273918,283181336,320933219])
def s30 := mk 1467814 (List.replicate 24 0 ++ [41314183,101177715,154330880,203666569,244657796,283422067,320933219])
def s31 := mk 1555421 (List.replicate 25 0 ++ [42323439,102144977,155206937,204138054,244986134,283509674,320933219])
def s32 := mk 2053685 (List.replicate 26 0 ++ [43788965,103519298,156176686,204964656,245572005,284007938,320933219])
def s33 := mk 2166190 (List.replicate 27 0 ++ [45275791,104601552,157115793,205663032,246182774,284120443,320933219])
def s34 := mk 2531555 (List.replicate 28 0 ++ [46723410,105906024,158179534,206639166,246660644,284485808,320933219])
def s35 := mk 2941299 (List.replicate 29 0 ++ [48437626,107379509,159565412,207526780,247435753,284895552,320933219])
def s36 := mk 3240818 (List.replicate 30 0 ++ [50210630,109064906,160752545,208601408,248145016,285195071,320933219])
def s37 := mk 3732271 (List.replicate 31 0 ++ [52387480,110743492,162318626,209802124,248935988,285686524,320933219])
def s38 := mk 4277607 (List.replicate 32 0 ++ [54611402,112854909,164064678,211138432,249972777,286231860,320933219])
def s39 := mk 4472013 (List.replicate 33 0 ++ [56917225,114795367,165595392,212369627,250712519,286426266,320933219])
def s40 := mk 5545264 (List.replicate 33 0 ++ [647974,59930934,117399332,167899838,214182620,251980176,287499517,320933219])
def s41 := mk 5781200 (List.replicate 34 0 ++ [3897619,62770835,119939714,169948767,215686213,253289363,287735453,320933219])
def s42 := mk 6275577 (List.replicate 35 0 ++ [7231897,65805594,122483020,171946737,217489777,254019676,288229830,320933219])
def s43 := mk 6534330 (List.replicate 36 0 ++ [10525409,68607653,124739743,174009054,218478843,254772806,288488583,320933219])
def s44 := mk 8258831 (List.replicate 37 0 ++ [15051969,72588877,128526561,176722621,220956474,256756060,290213084,320933219])
def s45 := mk 10304056 (List.replicate 38 0 ++ [21078418,78420920,133285353,181245477,224984953,260525786,292258309,320933219])
def s46 := mk 11063491 (List.replicate 39 0 ++ [27669896,83939147,138567644,186033391,229514114,263330446,293017744,320933219])
def s47 := mk 11458577 (List.replicate 40 0 ++ [33583209,89616524,143750644,190957638,232713860,264484967,293412830,320933219])
def s48 := mk 12280398 (List.replicate 41 0 ++ [40082407,95621345,149496712,194979205,234690202,265701874,294234651,320933219])
def s49 := mk 13595036 (List.replicate 42 0 ++ [47401866,102682051,154832917,198270185,237221747,267838333,295549289,320933219])
def s50 := mk 14055844 (List.replicate 43 0 ++ [54923380,108479064,158584705,201262538,239819014,269613779,296010097,320933219])
def s51 := mk 16538025 (List.replicate 43 0 ++ [6763893,63202574,114713033,164059239,206341986,244076641,272556768,298492278,320933219])
def s52 := mk 18176960 (List.replicate 44 0 ++ [16682022,71075478,121826502,170777622,212238548,248658565,276677884,300131213,320933219])
def s53 := mk 19934794 (List.replicate 45 0 ++ [26312760,79946781,130302719,178432018,218578306,254537515,280074653,301889047,320933219])
def s54 := mk 21817143 (List.replicate 46 0 ++ [37066412,90305347,139839464,186654125,226339605,259816633,283714836,303771396,320933219])
def s55 := mk 22473252 (List.replicate 47 0 ++ [48081087,100498201,148717680,195071533,232274832,264112925,286253294,304427505,320933219])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,60331270,111433746,159192417,203064089,238628453,268708712,288966732,306484834,320933219])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,72714732,123356400,168632890,210865627,244672157,272870067,292471978,307932751,320933219])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,85384921,133544408,177181963,217656866,249581047,277122848,294667430,308680286,320933219])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,99555441,146075993,187955714,226548268,257816340,283300812,299397477,312662798,320933219])
def s60 := mk 37011975 (List.replicate 50 0 ++ [8307779,67357782,118390456,163153174,203150546,241086991,270297734,294334289,309683419,318966228,320933219])
def s61 := mk 38978966 (List.replicate 51 0 ++ [30748720,88159788,137434628,180314997,219656260,255535376,283298202,306587222,317953840,320933219,0])
def s62 := mk 39991354 (List.replicate 52 0 ++ [52563114,108216348,155608839,197833099,235117033,269548232,296563523,315870031,320933219,0,0])
def s63 := mk 42075163 (List.replicate 52 0 ++ [13984616,74703483,128474368,175210750,215377681,251213698,284897362,307930141,320933219,0,0,0])
def s64 := mk 50015053 (List.replicate 53 0 ++ [44064875,102901393,156016169,200695222,239414236,274502718,304203870,320933219] ++ List.replicate 4 0)
def s65 := mk 53741324 (List.replicate 53 0 ++ [11836462,75989056,134169465,185226912,228458048,266429527,297535497,320933219] ++ List.replicate 5 0)
def s66 := mk 60409697 (List.replicate 54 0 ++ [50429016,113925501,170048581,219658111,262141712,296130679,320933219] ++ List.replicate 6 0)
def s67 := mk 61814515 (List.replicate 54 0 ++ [22586603,89770279,151209435,205884598,254746593,293247682,320933219] ++ List.replicate 7 0)
def s68 := mk 64697512 (List.replicate 55 0 ++ [64810863,129937210,189928449,243856077,288735560,320933219] ++ List.replicate 8 0)
def s69 := mk 69209634 (List.replicate 55 0 ++ [38611976,109489916,173168346,232412050,282357166,320933219] ++ List.replicate 9 0)
def s70 := mk 75588028 (List.replicate 55 0 ++ [10697517,89669423,159099446,222030341,277291533,320933219] ++ List.replicate 10 0)
def s71 := mk 80653661 (List.replicate 56 0 ++ [66820597,144344586,213027074,271975457,320933219] ++ List.replicate 11 0)
def s72 := mk 85969737 (List.replicate 56 0 ++ [45052994,126811836,203588290,268288266,320933219] ++ List.replicate 12 0)
def s73 := mk 89656928 (List.replicate 56 0 ++ [18114368,108731424,189742731,262536673,320933219] ++ List.replicate 13 0)
def s74 := mk 95408521 (List.replicate 57 0 ++ [87544391,177413912,254442707,320933219] ++ List.replicate 14 0)
def s75 := mk 103502487 (List.replicate 57 0 ++ [62623275,164320845,250207854,320933219] ++ List.replicate 15 0)
def s76 := mk 107737340 (List.replicate 57 0 ++ [39467398,143634582,241349640,320933219] ++ List.replicate 15 0)
def s77 := mk 116595554 (List.replicate 57 0 ++ [12283164,129336919,229521591,320933219] ++ List.replicate 15 0)
def s78 := mk 128423603 (List.replicate 58 0 ++ [113980734,227051977,320933219] ++ List.replicate 15 0)
def s79 := mk 130893217 (List.replicate 58 0 ++ [98406763,214165406,320933219] ++ List.replicate 15 0)
def s80 := mk 143779788 (List.replicate 58 0 ++ [87430785,211478006,320933219] ++ List.replicate 15 0)
def s81 := mk 146467188 (List.replicate 58 0 ++ [73424348,203189428,320933219] ++ List.replicate 15 0)
def s82 := mk 154755766 (List.replicate 58 0 ++ [58834434,197471569,320933219] ++ List.replicate 15 0)
def s83 := mk 160473625 (List.replicate 58 0 ++ [37566789,188599514,320933219] ++ List.replicate 15 0)
def s84 := mk 169345680 (List.replicate 58 0 ++ [18724238,176203924,320933219] ++ List.replicate 15 0)
def s85 := mk 181741270 (List.replicate 58 0 ++ [8990224,169756963,320933219] ++ List.replicate 15 0)
def s86 := mk 188188231 (List.replicate 59 0 ++ [166469910,320933219] ++ List.replicate 15 0)
def s87 := mk 191475284 (List.replicate 59 0 ++ [159766811,320933219] ++ List.replicate 15 0)
def s88 := mk 198178383 (List.replicate 59 0 ++ [138598642,320933219] ++ List.replicate 15 0)
def s89 := mk 219346552 (List.replicate 59 0 ++ [123573800,320933219] ++ List.replicate 15 0)
def s90 := mk 234371394 (List.replicate 59 0 ++ [115778325,320933219] ++ List.replicate 15 0)
def s91 := mk 242166869 (List.replicate 59 0 ++ [99605619,320933219] ++ List.replicate 15 0)
def s92 := mk 258339575 (List.replicate 59 0 ++ [91222052,320933219] ++ List.replicate 15 0)
def s93 := mk 266723142 (List.replicate 59 0 ++ [78266175,320933219] ++ List.replicate 15 0)
def s94 := mk 279679019 (List.replicate 59 0 ++ [50944292,320933219] ++ List.replicate 15 0)
def s95 := mk 307000902 (List.replicate 59 0 ++ [46203053,320933219] ++ List.replicate 15 0)
def s96 := mk 311742141 (List.replicate 59 0 ++ [1019495,320933219] ++ List.replicate 15 0)
def s97 := mk 356925699 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s98 := mk 373025107 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s99 := mk 401060175 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s100 := mk 418622279 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s101 := mk 436754938 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s102 := mk 442928057 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s103 := mk 461840496 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s104 := mk 494699149 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s105 := mk 515237580 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s106 := mk 536408990 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s107 := mk 543609010 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s108 := mk 565644440 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s109 := mk 588343089 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s110 := mk 603850478 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s111 := mk 611718133 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s112 := mk 660550758 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s113 := mk 703429984 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s114 := mk 712250315 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s115 := mk 730139562 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s116 := mk 757602647 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s117 := mk 785833279 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s118 := mk 795416501 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s119 := mk 854769496 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s120 := mk 875272801 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s121 := mk 906716613 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s122 := mk 949950439 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s123 := mk 1006145595 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s124 := mk 1052867449 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s125 := mk 1113536148 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s126 := mk 1163928766 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s127 := mk 1202831123 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s128 := mk 1242700611 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s129 := mk 1269825410 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s130 := mk 1325404700 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s131 := mk 1368271485 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def s132 := mk 1397421386 (List.replicate 60 0 ++ [320933219] ++ List.replicate 15 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(320933219,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(320933219,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(320933219,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(320933219,0)] steps=true := both1.2
end Pure60
end
section
namespace Pure60
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 320933219 (answerWord steps 60 320933219)=n} := ⟨171135159,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count76 : PrimeFourthCover.missed 76=533815160 := by
  have result := bounded_count (r:=76) (b:=704950319) (k:=60) (h:=0) (K:=75) base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail60
  rw [show 704950319-base 60=320933219 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count221 : PrimeFourthCover.missed 221=533815162 := by
  have result := bounded_count (r:=221) (b:=704950319) (k:=60) (h:=2) (K:=75) base (by decide) steps
    320933219 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail60
  rw [show 704950319-base 60=320933219 by decide +kernel,population.property] at result
  exact result
end Pure60
end
section
namespace Pure61
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([317550937,357542281])
def s2 := mk 61 ([275475835,317550988,357542281])
def s3 := mk 119 ([225460901,275475944,317551046,357542281])
def s4 := mk 348 ([171719925,225461239,275476231,317551275,357542281])
def s5 := mk 543 ([111310771,171720458,225461721,275476655,317551470,357542281])
def s6 := mk 1166 ([49497422,111311927,171721563,225462768,275477473,317552093,357542281])
def s7 := mk 2947 ([0,49500359,111314813,171724391,225465367,275479877,317553874,357542281])
def s8 := mk 3848 ([0,0,49504146,111318542,171727891,225468672,275482559,317554775,357542281])
def s9 := mk 7809 ([0,0,0,49511836,111326003,171735157,225475315,275487421,317558736,357542281])
def s10 := mk 11774 (List.replicate 4 0 ++ [49523262,111337234,171745765,225484142,275495347,317562701,357542281])
def s11 := mk 14245 (List.replicate 5 0 ++ [49536964,111350313,171757063,225494539,275501783,317565172,357542281])
def s12 := mk 20332 (List.replicate 6 0 ++ [49556130,111367698,171773547,225507062,275510341,317571259,357542281])
def s13 := mk 32877 (List.replicate 7 0 ++ [49586060,111396727,171798615,225528165,275528973,317583804,357542281])
def s14 := mk 50489 (List.replicate 8 0 ++ [49632701,111439407,171837330,225564409,275559130,317601416,357542281])
def s15 := mk 57691 (List.replicate 9 0 ++ [49682583,111485324,171880776,225601768,275583944,317608618,357542281])
def s16 := mk 83963 (List.replicate 10 0 ++ [49754772,111555042,171944407,225652854,275617418,317634890,357542281])
def s17 := mk 105882 (List.replicate 11 0 ++ [49846409,111640592,172017412,225708247,275665609,317656809,357542281])
def s18 := mk 118326 (List.replicate 12 0 ++ [49944403,111726041,172085249,225768882,275699972,317669253,357542281])
def s19 := mk 162292 (List.replicate 13 0 ++ [50073818,111837844,172189850,225847211,275756382,317713219,357542281])
def s20 := mk 197743 (List.replicate 14 0 ++ [50221072,111977896,172303630,225939072,275835799,317748670,357542281])
def s21 := mk 261426 (List.replicate 15 0 ++ [50424807,112155359,172459174,226082172,275934933,317812353,357542281])
def s22 := mk 368872 (List.replicate 16 0 ++ [50709716,112418349,172709720,226288752,276106062,317919799,357542281])
def s23 := mk 433585 (List.replicate 17 0 ++ [51037419,112733608,172981013,226524594,276278221,317984512,357542281])
def s24 := mk 468962 (List.replicate 18 0 ++ [51388055,113040278,173252232,226732130,276378311,318019889,357542281])
def s25 := mk 546165 (List.replicate 19 0 ++ [51771928,113388700,173536971,226909423,276490891,318097092,357542281])
def s26 := mk 588159 (List.replicate 20 0 ++ [52162344,113715433,173756258,227063997,276610088,318139086,357542281])
def s27 := mk 679364 (List.replicate 21 0 ++ [52580282,114025925,174002037,227274399,276743287,318230291,357542281])
def s28 := mk 1083936 (List.replicate 22 0 ++ [53295346,114676276,174617011,227812170,277239064,318634863,357542281])
def s29 := mk 1227083 (List.replicate 23 0 ++ [54088844,115434397,175297929,228451094,277786783,318778010,357542281])
def s30 := mk 1467814 (List.replicate 24 0 ++ [55087696,116356046,176177584,229239544,278170661,319018741,357542281])
def s31 := mk 1555421 (List.replicate 25 0 ++ [56096952,117323308,177053641,229711029,278498999,319106348,357542281])
def s32 := mk 2053685 (List.replicate 26 0 ++ [57562478,118697629,178023390,230537631,279084870,319604612,357542281])
def s33 := mk 2166190 (List.replicate 27 0 ++ [59049304,119779883,178962497,231236007,279695639,319717117,357542281])
def s34 := mk 2531555 (List.replicate 28 0 ++ [60496923,121084355,180026238,232212141,280173509,320082482,357542281])
def s35 := mk 2941299 (List.replicate 29 0 ++ [62211139,122557840,181412116,233099755,280948618,320492226,357542281])
def s36 := mk 3240818 (List.replicate 29 0 ++ [754445,63984143,124243237,182599249,234174383,281657881,320791745,357542281])
def s37 := mk 3732271 (List.replicate 30 0 ++ [3018902,66160993,125921823,184165330,235375099,282448853,321283198,357542281])
def s38 := mk 4277607 (List.replicate 31 0 ++ [5741088,68384915,128033240,185911382,236711407,283485642,321828534,357542281])
def s39 := mk 4472013 (List.replicate 32 0 ++ [8159416,70690738,129973698,187442096,237942602,284225384,322022940,357542281])
def s40 := mk 5545264 (List.replicate 33 0 ++ [11538490,73704447,132577663,189746542,239755595,285493041,323096191,357542281])
def s41 := mk 5781200 (List.replicate 34 0 ++ [14788135,76544348,135118045,191795471,241259188,286802228,323332127,357542281])
def s42 := mk 6275577 (List.replicate 35 0 ++ [18122413,79579107,137661351,193793441,243062752,287532541,323826504,357542281])
def s43 := mk 6534330 (List.replicate 36 0 ++ [21415925,82381166,139918074,195855758,244051818,288285671,324085257,357542281])
def s44 := mk 8258831 (List.replicate 37 0 ++ [25942485,86362390,143704892,198569325,246529449,290268925,325809758,357542281])
def s45 := mk 10304056 (List.replicate 38 0 ++ [31968934,92194433,148463684,203092181,250557928,294038651,327854983,357542281])
def s46 := mk 11063491 (List.replicate 39 0 ++ [38560412,97712660,153745975,207880095,255087089,296843311,328614418,357542281])
def s47 := mk 11458577 (List.replicate 40 0 ++ [44473725,103390037,158928975,212804342,258286835,297997832,329009504,357542281])
def s48 := mk 12280398 (List.replicate 41 0 ++ [50972923,109394858,164675043,216825909,260263177,299214739,329831325,357542281])
def s49 := mk 13595036 (List.replicate 42 0 ++ [58292382,116455564,170011248,220116889,262794722,301351198,331145963,357542281])
def s50 := mk 14055844 (List.replicate 42 0 ++ [3138592,65813896,122252577,173763036,223109242,265391989,303126644,331606771,357542281])
def s51 := mk 16538025 (List.replicate 43 0 ++ [13142287,74093090,128486546,179237570,228188690,269649616,306069633,334088952,357542281])
def s52 := mk 18176960 (List.replicate 44 0 ++ [23060416,81965994,135600015,185955953,234085252,274231540,310190749,335727887,357542281])
def s53 := mk 19934794 (List.replicate 45 0 ++ [32691154,90837297,144076232,193610349,240425010,280110490,313587518,337485721,357542281])
def s54 := mk 21817143 (List.replicate 46 0 ++ [43444806,101195863,153612977,201832456,248186309,285389608,317227701,339368070,357542281])
def s55 := mk 22473252 (List.replicate 47 0 ++ [54459481,111388717,162491193,210249864,254121536,289685900,319766159,340024179,357542281])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,66709664,122324262,172965930,218242420,260475157,294281687,322479597,342081508,357542281])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,79093126,134246916,182406403,226043958,266518861,298443042,325984843,343529425,357542281])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,91763315,144434924,190955476,232835197,271427751,302695823,328180295,344276960,357542281])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,105933835,156966509,201729227,241726599,279663044,308873787,332910342,348259472,357542281])
def s60 := mk 37011975 (List.replicate 50 0 ++ [3242146,67357782,124768850,174043690,216924059,256265322,292144438,319907264,343196284,354562902,357542281])
def s61 := mk 38978966 (List.replicate 51 0 ++ [25683087,88159788,143813022,191205513,233429773,270713707,305144906,332160197,351466705,356529893,357542281])
def s62 := mk 39991354 (List.replicate 52 0 ++ [47497481,108216348,161987233,208723615,248890546,284726563,318410227,341443006,354446084,357542281,0])
def s63 := mk 42075163 (List.replicate 52 0 ++ [3602907,69637850,128474368,181589144,226268197,264987211,300075693,329776845,346506194,357542281,0,0])
def s64 := mk 50015053 (List.replicate 53 0 ++ [33683166,97835760,156016169,207073616,250304752,288276231,319382201,342779923,357542281,0,0,0])
def s65 := mk 53741324 (List.replicate 54 0 ++ [65607347,129103832,185226912,234836442,277320043,311309010,336111550,357542281] ++ List.replicate 4 0)
def s66 := mk 60409697 (List.replicate 54 0 ++ [36360116,103543792,164982948,219658111,268520106,307021195,334706732,357542281] ++ List.replicate 5 0)
def s67 := mk 61814515 (List.replicate 54 0 ++ [2766110,75701379,140827726,200818965,254746593,299626076,331823735,357542281] ++ List.replicate 6 0)
def s68 := mk 64697512 (List.replicate 55 0 ++ [44990370,115868310,179546740,238790444,288735560,327311613,357542281] ++ List.replicate 7 0)
def s69 := mk 69209634 (List.replicate 55 0 ++ [10697517,89669423,159099446,222030341,277291533,320933219,357542281] ++ List.replicate 8 0)
def s70 := mk 75588028 (List.replicate 56 0 ++ [61754964,139278953,207961441,266909824,315867586,357542281] ++ List.replicate 9 0)
def s71 := mk 80653661 (List.replicate 56 0 ++ [34671285,116430127,193206581,257906557,310551510,357542281] ++ List.replicate 10 0)
def s72 := mk 85969737 (List.replicate 56 0 ++ [4045468,94662524,175673831,248467773,306864319,357542281] ++ List.replicate 11 0)
def s73 := mk 89656928 (List.replicate 57 0 ++ [67723898,157593419,234622214,301112726,357542281] ++ List.replicate 12 0)
def s74 := mk 95408521 (List.replicate 57 0 ++ [34708816,136406386,222293395,293018760,357542281] ++ List.replicate 13 0)
def s75 := mk 103502487 (List.replicate 57 0 ++ [7318086,111485270,209200328,288783907,357542281] ++ List.replicate 14 0)
def s76 := mk 107737340 (List.replicate 58 0 ++ [88329393,188514065,279925693,357542281] ++ List.replicate 14 0)
def s77 := mk 116595554 (List.replicate 58 0 ++ [61145159,174216402,268097644,357542281] ++ List.replicate 14 0)
def s78 := mk 128423603 (List.replicate 58 0 ++ [43101574,158860217,265628030,357542281] ++ List.replicate 14 0)
def s79 := mk 130893217 (List.replicate 58 0 ++ [19239025,143286246,252741459,357542281] ++ List.replicate 14 0)
def s80 := mk 143779788 (List.replicate 58 0 ++ [2545188,132310268,250054059,357542281] ++ List.replicate 14 0)
def s81 := mk 146467188 (List.replicate 59 0 ++ [118303831,241765481,357542281] ++ List.replicate 14 0)
def s82 := mk 154755766 (List.replicate 59 0 ++ [103713917,236047622,357542281] ++ List.replicate 14 0)
def s83 := mk 160473625 (List.replicate 59 0 ++ [82446272,227175567,357542281] ++ List.replicate 14 0)
def s84 := mk 169345680 (List.replicate 59 0 ++ [63603721,214779977,357542281] ++ List.replicate 14 0)
def s85 := mk 181741270 (List.replicate 59 0 ++ [53869707,208333016,357542281] ++ List.replicate 14 0)
def s86 := mk 188188231 (List.replicate 59 0 ++ [43879555,205045963,357542281] ++ List.replicate 14 0)
def s87 := mk 191475284 (List.replicate 59 0 ++ [16008287,198342864,357542281] ++ List.replicate 14 0)
def s88 := mk 198178383 (List.replicate 60 0 ++ [177174695,357542281] ++ List.replicate 14 0)
def s89 := mk 219346552 (List.replicate 60 0 ++ [162149853,357542281] ++ List.replicate 14 0)
def s90 := mk 234371394 (List.replicate 60 0 ++ [154354378,357542281] ++ List.replicate 14 0)
def s91 := mk 242166869 (List.replicate 60 0 ++ [138181672,357542281] ++ List.replicate 14 0)
def s92 := mk 258339575 (List.replicate 60 0 ++ [129798105,357542281] ++ List.replicate 14 0)
def s93 := mk 266723142 (List.replicate 60 0 ++ [116842228,357542281] ++ List.replicate 14 0)
def s94 := mk 279679019 (List.replicate 60 0 ++ [89520345,357542281] ++ List.replicate 14 0)
def s95 := mk 307000902 (List.replicate 60 0 ++ [84779106,357542281] ++ List.replicate 14 0)
def s96 := mk 311742141 (List.replicate 60 0 ++ [39595548,357542281] ++ List.replicate 14 0)
def s97 := mk 356925699 (List.replicate 60 0 ++ [23496140,357542281] ++ List.replicate 14 0)
def s98 := mk 373025107 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s99 := mk 401060175 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s100 := mk 418622279 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s101 := mk 436754938 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s102 := mk 442928057 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s103 := mk 461840496 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s104 := mk 494699149 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s105 := mk 515237580 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s106 := mk 536408990 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s107 := mk 543609010 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s108 := mk 565644440 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s109 := mk 588343089 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s110 := mk 603850478 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s111 := mk 611718133 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s112 := mk 660550758 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s113 := mk 703429984 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s114 := mk 712250315 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s115 := mk 730139562 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s116 := mk 757602647 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s117 := mk 785833279 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s118 := mk 795416501 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s119 := mk 854769496 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s120 := mk 875272801 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s121 := mk 906716613 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s122 := mk 949950439 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s123 := mk 1006145595 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s124 := mk 1052867449 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s125 := mk 1113536148 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s126 := mk 1163928766 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s127 := mk 1202831123 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s128 := mk 1242700611 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s129 := mk 1269825410 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s130 := mk 1325404700 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s131 := mk 1368271485 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def s132 := mk 1397421386 (List.replicate 61 0 ++ [357542281] ++ List.replicate 14 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(357542281,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(357542281,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(357542281,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(357542281,0)] steps=true := both1.2
end Pure61
end
section
namespace Pure61
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 357542281 (answerWord steps 61 357542281)=n} := ⟨197175775,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count77 : PrimeFourthCover.missed 77=583362572 := by
  have result := bounded_count (r:=77) (b:=780538347) (k:=61) (h:=0) (K:=75) base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail61
  rw [show 780538347-base 61=357542281 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count222 : PrimeFourthCover.missed 222=583362574 := by
  have result := bounded_count (r:=222) (b:=780538347) (k:=61) (h:=2) (K:=75) base (by decide) steps
    357542281 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail61
  rw [show 780538347-base 61=357542281 by decide +kernel,population.property] at result
  exact result
end Pure61
end
section
namespace Pure62
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([356129435,398204588])
def s2 := mk 61 ([306114443,356129486,398204588])
def s3 := mk 119 ([252373238,306114552,356129544,398204588])
def s4 := mk 348 ([191963889,252373576,306114839,356129773,398204588])
def s5 := mk 543 ([130149917,191964422,252374058,306115263,356129968,398204588])
def s6 := mk 1166 ([65453571,130151073,191965527,252375105,306116081,356130591,398204588])
def s7 := mk 2947 ([0,65456508,130153959,191968355,252377704,306118485,356132372,398204588])
def s8 := mk 3848 ([0,0,65460295,130157688,191971855,252381009,306121167,356133273,398204588])
def s9 := mk 7809 ([0,0,0,65467985,130165149,191979121,252387652,306126029,356137234,398204588])
def s10 := mk 11774 (List.replicate 4 0 ++ [65479411,130176380,191989729,252396479,306133955,356141199,398204588])
def s11 := mk 14245 (List.replicate 5 0 ++ [65493113,130189459,192001027,252406876,306140391,356143670,398204588])
def s12 := mk 20332 (List.replicate 6 0 ++ [65512279,130206844,192017511,252419399,306148949,356149757,398204588])
def s13 := mk 32877 (List.replicate 7 0 ++ [65542209,130235873,192042579,252440502,306167581,356162302,398204588])
def s14 := mk 50489 (List.replicate 8 0 ++ [65588850,130278553,192081294,252476746,306197738,356179914,398204588])
def s15 := mk 57691 (List.replicate 9 0 ++ [65638732,130324470,192124740,252514105,306222552,356187116,398204588])
def s16 := mk 83963 (List.replicate 10 0 ++ [65710921,130394188,192188371,252565191,306256026,356213388,398204588])
def s17 := mk 105882 (List.replicate 11 0 ++ [65802558,130479738,192261376,252620584,306304217,356235307,398204588])
def s18 := mk 118326 (List.replicate 12 0 ++ [65900552,130565187,192329213,252681219,306338580,356247751,398204588])
def s19 := mk 162292 (List.replicate 13 0 ++ [66029967,130676990,192433814,252759548,306394990,356291717,398204588])
def s20 := mk 197743 (List.replicate 14 0 ++ [66177221,130817042,192547594,252851409,306474407,356327168,398204588])
def s21 := mk 261426 (List.replicate 15 0 ++ [66380956,130994505,192703138,252994509,306573541,356390851,398204588])
def s22 := mk 368872 (List.replicate 16 0 ++ [66665865,131257495,192953684,253201089,306744670,356498297,398204588])
def s23 := mk 433585 (List.replicate 17 0 ++ [66993568,131572754,193224977,253436931,306916829,356563010,398204588])
def s24 := mk 468962 (List.replicate 18 0 ++ [67344204,131879424,193496196,253644467,307016919,356598387,398204588])
def s25 := mk 546165 (List.replicate 19 0 ++ [67728077,132227846,193780935,253821760,307129499,356675590,398204588])
def s26 := mk 588159 (List.replicate 20 0 ++ [68118493,132554579,194000222,253976334,307248696,356717584,398204588])
def s27 := mk 679364 (List.replicate 21 0 ++ [68536431,132865071,194246001,254186736,307381895,356808789,398204588])
def s28 := mk 1083936 (List.replicate 21 0 ++ [410733,69251495,133515422,194860975,254724507,307877672,357213361,398204588])
def s29 := mk 1227083 (List.replicate 22 0 ++ [1268944,70044993,134273543,195541893,255363431,308425391,357356508,398204588])
def s30 := mk 1467814 (List.replicate 23 0 ++ [2303173,71043845,135195192,196421548,256151881,308809269,357597239,398204588])
def s31 := mk 1555421 (List.replicate 24 0 ++ [3389632,72053101,136162454,197297605,256623366,309137607,357684846,398204588])
def s32 := mk 2053685 (List.replicate 25 0 ++ [4897152,73518627,137536775,198267354,257449968,309723478,358183110,398204588])
def s33 := mk 2166190 (List.replicate 26 0 ++ [6475183,75005453,138619029,199206461,258148344,310334247,358295615,398204588])
def s34 := mk 2531555 (List.replicate 27 0 ++ [8327374,76453072,139923501,200270202,259124478,310812117,358660980,398204588])
def s35 := mk 2941299 (List.replicate 28 0 ++ [10184737,78167288,141396986,201656080,260012092,311587226,359070724,398204588])
def s36 := mk 3240818 (List.replicate 29 0 ++ [12198472,79940292,143082383,202843213,261086720,312296489,359370243,398204588])
def s37 := mk 3732271 (List.replicate 30 0 ++ [14462929,82117142,144760969,204409294,262287436,313087461,359861696,398204588])
def s38 := mk 4277607 (List.replicate 31 0 ++ [17185115,84341064,146872386,206155346,263623744,314124250,360407032,398204588])
def s39 := mk 4472013 (List.replicate 32 0 ++ [19603443,86646887,148812844,207686060,264854939,314863992,360601438,398204588])
def s40 := mk 5545264 (List.replicate 33 0 ++ [22982517,89660596,151416809,209990506,266667932,316131649,361674689,398204588])
def s41 := mk 5781200 (List.replicate 34 0 ++ [26232162,92500497,153957191,212039435,268171525,317440836,361910625,398204588])
def s42 := mk 6275577 (List.replicate 35 0 ++ [29566440,95535256,156500497,214037405,269975089,318171149,362405002,398204588])
def s43 := mk 6534330 (List.replicate 36 0 ++ [32859952,98337315,158757220,216099722,270964155,318924279,362663755,398204588])
def s44 := mk 8258831 (List.replicate 37 0 ++ [37386512,102318539,162544038,218813289,273441786,320907533,364388256,398204588])
def s45 := mk 10304056 (List.replicate 38 0 ++ [43412961,108150582,167302830,223336145,277470265,324677259,366433481,398204588])
def s46 := mk 11063491 (List.replicate 39 0 ++ [50004439,113668809,172585121,228124059,281999426,327481919,367192916,398204588])
def s47 := mk 11458577 (List.replicate 40 0 ++ [55917752,119346186,177768121,233048306,285199172,328636440,367588002,398204588])
def s48 := mk 12280398 (List.replicate 41 0 ++ [62416950,125351007,183514189,237069873,287175514,329853347,368409823,398204588])
def s49 := mk 13595036 (List.replicate 41 0 ++ [423958,69736409,132411713,188850394,240360853,289707059,331989806,369724461,398204588])
def s50 := mk 14055844 (List.replicate 42 0 ++ [8204225,77257923,138208726,192602182,243353206,292304326,333765252,370185269,398204588])
def s51 := mk 16538025 (List.replicate 43 0 ++ [18207920,85537117,144442695,198076716,248432654,296561953,336708241,372667450,398204588])
def s52 := mk 18176960 (List.replicate 44 0 ++ [28126049,93410021,151556164,204795099,254329216,301143877,340829357,374306385,398204588])
def s53 := mk 19934794 (List.replicate 45 0 ++ [37756787,102281324,160032381,212449495,260668974,307022827,344226126,376064219,398204588])
def s54 := mk 21817143 (List.replicate 46 0 ++ [48510439,112639890,169569126,220671602,268430273,312301945,347866309,377946568,398204588])
def s55 := mk 22473252 (List.replicate 47 0 ++ [59525114,122832744,178447342,229089010,274365500,316598237,350404767,378602677,398204588])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,71775297,133768289,188922079,237081566,280719121,321194024,353118205,380660006,398204588])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,84158759,145690943,198362552,244883104,286762825,325355379,356623451,382107923,398204588])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,96828948,155878951,206911625,251674343,291671715,329608160,358818903,382855458,398204588])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,110999468,168410536,217685376,260565745,299907008,335786124,363548950,386837970,398204588])
def s60 := mk 37011975 (List.replicate 51 0 ++ [67357782,129834483,185487717,232880208,275104468,312388402,346819601,373834892,393141400,398204588])
def s61 := mk 38978966 (List.replicate 51 0 ++ [20367011,88159788,148878655,202649540,249385922,289552853,325388870,359072534,382105313,395108391,398204588])
def s62 := mk 39991354 (List.replicate 52 0 ++ [42181405,108216348,167052866,220167642,264846695,303565709,338654191,368355343,385084692,396120779,398204588])
def s63 := mk 42075163 (List.replicate 53 0 ++ [64321774,128474368,186654777,237712224,280943360,318914839,350020809,373418531,388180889,398204588,0])
def s64 := mk 50015053 (List.replicate 53 0 ++ [24679899,92519684,156016169,212139249,261748779,304232380,338221347,363023887,384454618,398204588,0,0])
def s65 := mk 53741324 (List.replicate 54 0 ++ [56604080,123787756,185226912,239902075,288764070,327265159,354950696,377786245,398204588,0,0,0])
def s66 := mk 60409697 (List.replicate 54 0 ++ [21605256,94540525,159666872,219658111,273585739,318465222,350662881,376381427,398204588] ++ List.replicate 4 0)
def s67 := mk 61814515 (List.replicate 55 0 ++ [60946519,131824459,195502889,254746593,304691709,343267762,373498430,398204588] ++ List.replicate 5 0)
def s68 := mk 64697512 (List.replicate 55 0 ++ [22141544,101113450,170543473,233474368,288735560,332377246,368986308,398204588] ++ List.replicate 6 0)
def s69 := mk 69209634 (List.replicate 56 0 ++ [66820597,144344586,213027074,271975457,320933219,362607914,398204588] ++ List.replicate 7 0)
def s70 := mk 75588028 (List.replicate 56 0 ++ [34671285,116430127,193206581,257906557,310551510,357542281,398204588] ++ List.replicate 8 0)
def s71 := mk 80653661 (List.replicate 57 0 ++ [89346448,170357755,243151697,301548243,352226205,398204588] ++ List.replicate 9 0)
def s72 := mk 85969737 (List.replicate 57 0 ++ [58720631,148590152,225618947,292109459,348539014,398204588] ++ List.replicate 10 0)
def s73 := mk 89656928 (List.replicate 57 0 ++ [19953956,121651526,207538535,278263900,342787421,398204588] ++ List.replicate 11 0)
def s74 := mk 95408521 (List.replicate 58 0 ++ [88636444,186351502,265935081,334693455,398204588] ++ List.replicate 12 0)
def s75 := mk 103502487 (List.replicate 58 0 ++ [61245714,161430386,252842014,330458602,398204588] ++ List.replicate 13 0)
def s76 := mk 107737340 (List.replicate 58 0 ++ [25203266,138274509,232155751,321600388,398204588] ++ List.replicate 13 0)
def s77 := mk 116595554 (List.replicate 59 0 ++ [111090275,217858088,309772339,398204588] ++ List.replicate 13 0)
def s78 := mk 128423603 (List.replicate 59 0 ++ [93046690,202501903,307302725,398204588] ++ List.replicate 13 0)
def s79 := mk 130893217 (List.replicate 59 0 ++ [69184141,186927932,294416154,398204588] ++ List.replicate 13 0)
def s80 := mk 143779788 (List.replicate 59 0 ++ [52490304,175951954,291728754,398204588] ++ List.replicate 13 0)
def s81 := mk 146467188 (List.replicate 59 0 ++ [29611812,161945517,283440176,398204588] ++ List.replicate 13 0)
def s82 := mk 154755766 (List.replicate 59 0 ++ [2626308,147355603,277722317,398204588] ++ List.replicate 13 0)
def s83 := mk 160473625 (List.replicate 60 0 ++ [126087958,268850262,398204588] ++ List.replicate 13 0)
def s84 := mk 169345680 (List.replicate 60 0 ++ [107245407,256454672,398204588] ++ List.replicate 13 0)
def s85 := mk 181741270 (List.replicate 60 0 ++ [97511393,250007711,398204588] ++ List.replicate 13 0)
def s86 := mk 188188231 (List.replicate 60 0 ++ [87521241,246720658,398204588] ++ List.replicate 13 0)
def s87 := mk 191475284 (List.replicate 60 0 ++ [59649973,240017559,398204588] ++ List.replicate 13 0)
def s88 := mk 198178383 (List.replicate 60 0 ++ [23456962,218849390,398204588] ++ List.replicate 13 0)
def s89 := mk 219346552 (List.replicate 60 0 ++ [636645,203824548,398204588] ++ List.replicate 13 0)
def s90 := mk 234371394 (List.replicate 61 0 ++ [196029073,398204588] ++ List.replicate 13 0)
def s91 := mk 242166869 (List.replicate 61 0 ++ [179856367,398204588] ++ List.replicate 13 0)
def s92 := mk 258339575 (List.replicate 61 0 ++ [171472800,398204588] ++ List.replicate 13 0)
def s93 := mk 266723142 (List.replicate 61 0 ++ [158516923,398204588] ++ List.replicate 13 0)
def s94 := mk 279679019 (List.replicate 61 0 ++ [131195040,398204588] ++ List.replicate 13 0)
def s95 := mk 307000902 (List.replicate 61 0 ++ [126453801,398204588] ++ List.replicate 13 0)
def s96 := mk 311742141 (List.replicate 61 0 ++ [81270243,398204588] ++ List.replicate 13 0)
def s97 := mk 356925699 (List.replicate 61 0 ++ [65170835,398204588] ++ List.replicate 13 0)
def s98 := mk 373025107 (List.replicate 61 0 ++ [37135767,398204588] ++ List.replicate 13 0)
def s99 := mk 401060175 (List.replicate 61 0 ++ [19573663,398204588] ++ List.replicate 13 0)
def s100 := mk 418622279 (List.replicate 61 0 ++ [1441004,398204588] ++ List.replicate 13 0)
def s101 := mk 436754938 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s102 := mk 442928057 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s103 := mk 461840496 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s104 := mk 494699149 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s105 := mk 515237580 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s106 := mk 536408990 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s107 := mk 543609010 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s108 := mk 565644440 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s109 := mk 588343089 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s110 := mk 603850478 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s111 := mk 611718133 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s112 := mk 660550758 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s113 := mk 703429984 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s114 := mk 712250315 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s115 := mk 730139562 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s116 := mk 757602647 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s117 := mk 785833279 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s118 := mk 795416501 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s119 := mk 854769496 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s120 := mk 875272801 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s121 := mk 906716613 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s122 := mk 949950439 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s123 := mk 1006145595 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s124 := mk 1052867449 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s125 := mk 1113536148 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s126 := mk 1163928766 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s127 := mk 1202831123 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s128 := mk 1242700611 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s129 := mk 1269825410 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s130 := mk 1325404700 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s131 := mk 1368271485 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s132 := mk 1397421386 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(398204588,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(398204588,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(398204588,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(398204588,0)] steps=true := both1.2
end Pure62
end
section
namespace Pure62
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 398204588 (answerWord steps 62 398204588)=n} := ⟨224555650,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count78 : PrimeFourthCover.missed 78=636636358 := by
  have result := bounded_count (r:=78) (b:=861192008) (k:=62) (h:=0) (K:=75) base (by decide) steps
    398204588 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail62
  rw [show 861192008-base 62=398204588 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count223 : PrimeFourthCover.missed 223=636636360 := by
  have result := bounded_count (r:=223) (b:=861192008) (k:=62) (h:=2) (K:=75) base (by decide) steps
    398204588 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) tail62
  rw [show 861192008-base 62=398204588 by decide +kernel,population.property] at result
  exact result
end Pure62
end
section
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
end
section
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
end
section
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
end
section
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
end
section
/-! The same fixed-cardinality word supplies both residue-class counts in each pair. The small-prime choice shifts the second count by two. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a121571_R1_H3_R1_H2_R1
open Finset
open scoped Classical
private theorem band (f : ℕ → ℕ) (l n : ℕ) (bound : l+n≤240) :
    (∑ r∈range 240, if l≤r ∧ r<l+n then f r else 0)=∑ i∈range n,f (l+i) := by
  rw [←sum_filter]
  apply sum_bij (fun r _ => r-l)
  · intro r hr
    have h := (mem_filter.mp hr).2
    exact mem_range.mpr (by omega)
  · intro a ha b hb eq
    have u := (mem_filter.mp ha).2
    have v := (mem_filter.mp hb).2
    omega
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro r hr
    exact congrArg f (by have h := (mem_filter.mp hr).2;omega)

private theorem pair_sum (f : ℕ → ℕ) :
    (∑ r∈range 240, if (68≤r ∧ r≤80) ∨ (213≤r ∧ r≤225) then f r else 0)=
    ∑ i∈range 13, (f (68+i)+f (213+i)) := by
  rw [sum_add_distrib,←band f 68 13 (by decide),←band f 213 13 (by decide),←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  split_ifs <;> omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102

def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864

def H4 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872

private theorem glue (f : ℕ → ℕ)
    (a : (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912)
    (b : (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102)
    (c : (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864)
    (d : (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872) :
    (∑ i∈range 13,(f (68+i)+f (213+i)))=12160353750 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd] at *
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H2 := by
  intro a b c d
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  change (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912 at a
  change (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102 at b
  change (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864 at c
  change (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872 at d
  change (∑ r∈range 240, if (68≤r ∧ r≤80) ∨ (213≤r ∧ r≤225) then f r else 0)=12160353750
  exact (pair_sum f).trans (glue f a b c d)
end OMA.R_oeis_a121571_R1_H3_R1_H2_R1
end
section
namespace FourthKernel.Pure1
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
    (n68 : f 68=251099285)
    (n213 : f 213=251099287)
    (n69 : f 69=276969953)
    (n214 : f 214=276969955)
    (n70 : f 70=305203331)
    (n215 : f 215=305203333)
    (n71 : f 71=335963157)
    (n216 : f 216=335963159)
    (n72 : f 72=369427225)
    (n217 : f 217=369427227)
    : (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n68,n213,n69,n214,n70,n215,n71,n216,n72,n217]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H1 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 5, (f (68+i)+f (213+i)))=3077325912
  exact grouped f
    ((eq 68).trans Pure52.count68) ((eq 213).trans Pure52.count213)
    ((eq 69).trans Pure53.count69) ((eq 214).trans Pure53.count214)
    ((eq 70).trans Pure54.count70) ((eq 215).trans Pure54.count215)
    ((eq 71).trans Pure55.count71) ((eq 216).trans Pure55.count216)
    ((eq 72).trans Pure56.count72) ((eq 217).trans Pure56.count217)
end FourthKernel.Pure1
namespace FourthKernel.Pure2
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
    (n73 : f 73=405774535)
    (n218 : f 218=405774537)
    (n74 : f 74=445189329)
    (n219 : f 219=445189331)
    (n75 : f 75=487818523)
    (n220 : f 220=487818525)
    (n76 : f 76=533815160)
    (n221 : f 221=533815162)
    : (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n73,n218,n74,n219,n75,n220,n76,n221]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H2 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 4, (f (73+i)+f (218+i)))=3745195102
  exact grouped f
    ((eq 73).trans Pure57.count73) ((eq 218).trans Pure57.count218)
    ((eq 74).trans Pure58.count74) ((eq 219).trans Pure58.count219)
    ((eq 75).trans Pure59.count75) ((eq 220).trans Pure59.count220)
    ((eq 76).trans Pure60.count76) ((eq 221).trans Pure60.count221)
end FourthKernel.Pure2
namespace FourthKernel.Pure3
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
    (n77 : f 77=583362572)
    (n222 : f 222=583362574)
    (n78 : f 78=636636358)
    (n223 : f 223=636636360)
    : (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,n77,n222,n78,n223]
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H3 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 2, (f (77+i)+f (222+i)))=2439997864
  exact grouped f
    ((eq 77).trans Pure61.count77) ((eq 222).trans Pure61.count222)
    ((eq 78).trans Pure62.count78) ((eq 223).trans Pure62.count223)
end FourthKernel.Pure3
namespace FourthKernel.Pure4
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
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H2_R1.H4 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (∑ i∈range 2, (f (79+i)+f (224+i)))=2897834872
  exact grouped f
    ((eq 79).trans Pure63.count79) ((eq 224).trans Pure63.count224)
    ((eq 80).trans Pure64.count80) ((eq 225).trans Pure64.count225)
end FourthKernel.Pure4
theorem FourthKernel.Pure : OMA.R_oeis_a121571_R1_H3_R1.H2 := OMA.R_oeis_a121571_R1_H3_R1_H2_R1.main FourthKernel.Pure1.piece FourthKernel.Pure2.piece FourthKernel.Pure3.piece FourthKernel.Pure4.piece
end
theorem OMA.solution:OMA.R_oeis_a121571_R1_H3_R1.H2:=FourthKernel.Pure
