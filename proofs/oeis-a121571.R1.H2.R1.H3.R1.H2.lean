import OMAReductions.R_oeis_a121571_R1_H2_R1_H3_R1
import Mathlib

/-! Certify prime-fourth-power sums by retaining intervals of quotient sums at every cardinality. Every retained bit has a subset witness. The few uncovered quotients use explicit lists of primes. Credit: @Oceanswave. -/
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

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

end PrimeFourthRows

namespace PrimeFourthChunks
def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)


end PrimeFourthChunks

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks Finset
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

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]



end PrimeFourthBand

namespace PrimeFourthCover
open Finset PrimeFourthRows
def W (p : ℕ) := p^4/240
def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

namespace Mirror
open PrimeFourthBand
def ps (n : ℕ) := (primeList.take n).reverse
end Mirror

end PrimeFourthCover

namespace PrimeFourthCover
open PrimeFourthBand PrimeFourthRows Finset
theorem window_prime_subset (N : ℕ) : (Mirror.ps N).toFinset ⊆ primes.toFinset := by
  intro v hv
  have take : v∈primeList.take N := by simpa [Mirror.ps] using hv
  have certified : primeList.all (fun z => decide (7≤z ∧ z≤763 ∧ z.Prime))=true := by decide +kernel
  obtain ⟨lo,hi,pr⟩ := of_decide_eq_true (List.all_eq_true.mp certified v (List.mem_of_mem_take take))
  simp [primes,lo,hi,pr]

end PrimeFourthCover

namespace PrimeFourthWindows
def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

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


end PrimeFourthWindows

namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]


end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthWindows
def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]


end PrimeFourthUniversal.Cross.Top

namespace PrimeFourthUniversal.Compact
def sums : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182, 2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161, 3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009, 6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683, 11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089, 17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410, 25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891]
def base (t : ℕ) := sums[t]?.getD 0

end PrimeFourthUniversal.Compact

namespace PrimeFourthCover.Moving
open PrimeFourthUniversal.Cross PrimeFourthUniversal.Cross.Top PrimeFourthChunks PrimeFourthWindows
abbrev Word := ℕ×ℕ
abbrev Row := List Word
abbrev Step := ℕ×List (ℕ×ℕ)
def fetch (xs : Row) (k : ℕ) := xs[k]?.getD (0,0)
def valid (ds : List ℕ) (xs : Row) := ∀ k i, (fetch xs k).2.testBit i=true →
  (whole ds k).testBit ((fetch xs k).1+i)=true

def cell (d : ℕ) (old : Row) (k : ℕ) (span : ℕ×ℕ) : Word :=
  let l:=span.1; let w:=span.2
  let a:=fetch old k; let b:=fetch old (k-1)
  (l, if w=0 then 0 else capWord (unionWord (inject l w a.1 a.2)
    (if k=0 then 0 else inject l w (b.1+d) b.2)) w)

def advance (old : Row) (s : Step) : Row := s.2.mapIdx fun k span => cell s.1 old k span

private theorem emission (d : ℕ) (old : Row) (k l w i : ℕ) (ds : List ℕ) (prior : valid ds old)
    (hit : (cell d old k (l,w)).2.testBit i=true) : (whole (d::ds) k).testBit (l+i)=true := by
  by_cases empty : w=0
  · simp [cell,empty] at hit
  simp only [cell,if_neg empty,cap_bit,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨bits,fit⟩ := hit
  rw [unionWord_eq,Nat.testBit_or,Bool.or_eq_true] at bits
  rcases bits with a|b
  · rw [PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ fit,Bool.and_eq_true,decide_eq_true_eq] at a
    have h := prior k _ a.2
    rw [Nat.add_sub_of_le a.1] at h
    cases k with
    | zero => exact h
    | succ k => simpa only [whole,Nat.testBit_or,h,Bool.true_or] 
  · cases k with
    | zero => simp at b
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
        PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ fit,Bool.and_eq_true,decide_eq_true_eq] at b
      have oldbit := prior k _ b.2
      have offset : (fetch old k).1+(l+i-((fetch old k).1+d))=l+i-d := by omega
      rw [offset] at oldbit
      simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (show d ≤ l+i by omega),Bool.true_and,oldbit,Bool.or_true]

theorem advance_valid {ds : List ℕ} {old : Row} (h : valid ds old) (s : Step) : valid (s.1::ds) (advance old s) := by
  intro k i lit
  by_cases mem : k<s.2.length
  · have at_ : fetch (advance old s) k=cell s.1 old k s.2[k] := by simp [fetch,advance,List.getElem?_eq_getElem,mem]
    rw [at_] at lit ⊢
    exact emission s.1 old k _ _ i ds h lit
  · have off : fetch (advance old s) k=(0,0) := by
      simp [fetch,advance,List.getElem?_eq_none,show s.2.length≤k by omega]
    simp [off] at lit

def start : Row := [(0,1)]
private theorem start_valid : valid [] start := by
  intro k i lit
  cases k with
  | zero => simpa [fetch,start,whole] using lit
  | succ k => simp [fetch,start] at lit

theorem completed (ss : List Step) : valid (ss.map Prod.fst).reverse (ss.foldl advance start) := by
  have go (rs : List Step) (ds : List ℕ) (row : Row) (good : valid ds row) :
      valid ((rs.map Prod.fst).reverse++ds) (rs.foldl advance row) := by
    induction rs generalizing ds row with
    | nil => simpa using good
    | cons s tail ih =>
      simpa [List.reverse_cons,List.append_assoc] using ih (s.1::ds) _ (advance_valid good s)
  simpa using go ss [] start start_valid
end PrimeFourthCover.Moving

namespace PrimeFourthCover.Moving
open PrimeFourthRows PrimeFourthBand PrimeFourthChunks PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows Finset
def hull (N K lo hi i j : ℕ) : ℕ×ℕ :=
  let B:=Compact.base
  let r:=K-j
  if i<j ∨ K<j ∨ N-i<r then (0,0) else
    let L:=max (B j) (lo-(B N-B (N-r)))
    let R:=min (B i-B (i-j)+1) (hi-(B (i+r)-B i))
    (L,R-L)
def plan (N K lo hi : ℕ) : List Step :=
  (primeList.take N).zipIdx.map fun (p,i) =>
    (W p,(List.range (min (i+1) K+1)).map (hull N K lo hi (i+1)))
def finalWord (N K lo hi : ℕ) := fetch ((plan N K lo hi).foldl advance start) K
def marks (lo : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun q rest => (1 <<< (q-lo)) ||| rest) 0

private theorem marks_spec (xs : List ℕ) (lo i : ℕ) (h : (marks lo xs).testBit i=true) :
    ∃ z ∈ xs,z-lo=i := by
  induction xs with
  | nil => simp [marks] at h
  | cons z xs ih =>
    change ((1 <<< (z-lo)) ||| marks lo xs).testBit i=true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|tail
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
      exact ⟨z,by simp,by omega⟩
    · obtain ⟨t,mem,ht⟩ := ih tail;exact ⟨t,by simp [mem],ht⟩

theorem positive {N K lo hi q : ℕ} (pos : (finalWord N K lo hi).1=lo)
    (weights : ((plan N K lo hi).map Prod.fst).reverse=(Mirror.ps N).map W)
    (nd : (Mirror.ps N).Nodup) (sub : (Mirror.ps N).toFinset⊆primes.toFinset)
    (hit : (finalWord N K lo hi).2.testBit (q-lo)=true) (low : lo ≤ q) : Reach K q := by
  have h:=completed (plan N K lo hi) K (q-lo) hit
  change (whole ((plan N K lo hi).map Prod.fst).reverse K).testBit ((finalWord N K lo hi).1+(q-lo))=true at h
  rw [pos,Nat.add_sub_of_le low,weights] at h
  have spec := row_spec q (Mirror.ps N) nd K q le_rfl
  rw [rows_whole _ _ _ _ le_rfl] at spec
  obtain ⟨T,st,card,wt⟩ := spec.mp h
  exact ⟨T,st.trans sub,card,wt⟩

theorem band {N K lo hi : ℕ} {bad : List ℕ} (pos : (finalWord N K lo hi).1=lo)
    (weights : ((plan N K lo hi).map Prod.fst).reverse=(Mirror.ps N).map W)
    (nd : (Mirror.ps N).Nodup) (sub : (Mirror.ps N).toFinset⊆primes.toFinset)
    (above : ∀ z∈bad,lo ≤ z)
    (mask : (finalWord N K lo hi).2 ||| marks lo bad=(1 <<< (hi-lo))-1)
    (q : ℕ) (l : lo ≤ q) (r : q < hi) : Reach K q ∨ q∈bad := by
  have hit := congrArg (fun w : ℕ => w.testBit (q-lo)) mask
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show q-lo < hi-lo by omega),Bool.or_eq_true] at hit
  rcases hit with good|extra
  · exact Or.inl (positive pos weights nd sub good l)
  · obtain ⟨t,ht,v⟩ := marks_spec _ _ _ extra
    have high:=above _ ht
    exact Or.inr ((show t=q by omega) ▸ ht)
end PrimeFourthCover.Moving

namespace PrimeFourthCover.WindowChoice
open Finset PrimeFourthRows
def Result (k q : ℕ) := ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7≤p) ∧
    (s.card=k ∨ s.card=k+65) ∧ (∑ p∈s,p^4)=240*q+s.card

theorem from_high {j k q : ℕ} (ct : j=k ∨ j=k+65) (h : Reach j q) : Result k q := by
  obtain ⟨s,sub,card,weight⟩ := h
  refine ⟨s,?_,card ▸ ct,?_⟩
  · intro p hp;have mem:=sub hp;simp [primes] at mem;exact ⟨mem.2,mem.1.1⟩
  · have e := PrimeFourthRows.base_eq sub
    change ∑ p ∈ s,p^4=240*(∑ p ∈ s,W p)+s.card at e
    rwa [weight] at e

abbrev Record := ℕ×List ℕ
def check (k : ℕ) (z : Record) := let s:=z.2.toFinset
  decide ((s.card=k ∨ s.card=k+65) ∧ (∑ p∈s,p^4)=240*z.1+s.card) && z.2.all (fun p => decide (p.Prime ∧ 7≤p))
theorem listed {k q : ℕ} (rows : List Record) (ok : rows.all (check k)=true) (hit : q∈rows.map Prod.fst) : Result k q := by
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨den,prime⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok z mem)
  exact ⟨z.2.toFinset,fun p hp => of_decide_eq_true (List.all_eq_true.mp prime p (List.mem_toFinset.mp hp)),
    (of_decide_eq_true den).1,(of_decide_eq_true den).2⟩
end PrimeFourthCover.WindowChoice

namespace PrimeFourthCover.Window1
open PrimeFourthRows PrimeFourthBand Moving WindowChoice
def exceptions : List ℕ := [1417716233, 1417730870, 1417876485, 1417952935, 1417973420, 1418000592, 1418166954, 1418269328, 1418350371, 1418621466, 1418799575, 1418851221, 1419141632, 1419672100, 1419857723, 1420047596, 1420156906, 1420220956, 1420518667, 1420681520, 1421126705, 1421529367, 1421693009, 1421719149, 1422349107, 1422743263, 1426401544, 1427887554, 1429393023]
def certificates : List Record := [(1417716233,[17, 193, 389, 439, 521, 673]),(1417730870,[11, 79, 139, 149, 251, 761]),(1417876485,[11, 251, 353, 359, 397, 727]),(1417952935,[29, 163, 331, 359, 607, 647]),(1417973420,[31, 73, 281, 331, 619, 647]),(1418000592,[19, 101, 233, 349, 569, 683]),(1418166954,[47, 127, 443, 499, 577, 599]),(1418269328,[67, 239, 293, 503, 523, 661]),(1418350371,[17, 107, 353, 421, 449, 709]),(1418621466,[17, 79, 271, 281, 593, 673]),(1418799575,[17, 127, 233, 401, 571, 673]),(1418851221,[11, 13, 197, 271, 353, 751]),(1419141632,[41, 79, 251, 439, 577, 659]),(1419672100,[29, 383, 439, 467, 577, 593]),(1419857723,[7, 19, 331, 337, 617, 643]),(1420047596,[17, 79, 197, 389, 571, 677]),(1420156906,[67, 73, 113, 211, 239, 761]),(1420220956,[37, 137, 281, 337, 601, 661]),(1420518667,[31, 89, 257, 269, 503, 719]),(1420681520,[13, 89, 113, 193, 251, 761]),(1421126705,[11, 239, 241, 367, 523, 701]),(1421529367,[23, 59, 73, 107, 389, 751]),(1421693009,[17, 29, 293, 379, 463, 719]),(1421719149,[29, 67, 167, 401, 593, 661]),(1422349107,[11, 17, 43, 317, 503, 719]),(1422743263,[83, 257, 307, 521, 541, 641]),(1426401544,[43, 71, 197, 223, 233, 761]),(1427887554,[29, 233, 317, 349, 467, 719]),(1429393023,[101, 367, 419, 509, 541, 613])]
set_option maxRecDepth 48000 in
set_option maxHeartbeats 35000000 in
private theorem packed : (finalWord 94 71 1417710522 1430500000).2 ||| marks 1417710522 exceptions=(1 <<< (1430500000-1417710522))-1 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7000000 in
theorem cover (q : ℕ) (low : 1417710522≤q) (high : q<1430500000) : Result 6 q := by
  rcases band (N:=94) (K:=71) (lo:=1417710522) (hi:=1430500000) (bad:=exceptions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_prime_subset _) (by decide +kernel) packed q low high with yes|extra
  · exact from_high (Or.inr rfl) yes
  · exact listed certificates (by decide +kernel) (by simpa only [show certificates.map Prod.fst=exceptions by decide +kernel] using extra)
end PrimeFourthCover.Window1

namespace PrimeFourthCover.Window2
open PrimeFourthRows PrimeFourthBand Moving WindowChoice
def exceptions : List ℕ := []
def certificates : List Record := []
set_option maxRecDepth 48000 in
set_option maxHeartbeats 35000000 in
private theorem packed : (finalWord 88 71 1430500000 1450000000).2 ||| marks 1430500000 exceptions=(1 <<< (1450000000-1430500000))-1 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7000000 in
theorem cover (q : ℕ) (low : 1430500000≤q) (high : q<1450000000) : Result 6 q := by
  rcases band (N:=88) (K:=71) (lo:=1430500000) (hi:=1450000000) (bad:=exceptions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_prime_subset _) (by simp [exceptions]) packed q low high with yes|extra
  · exact from_high (Or.inr rfl) yes
  · simp [exceptions] at extra
end PrimeFourthCover.Window2

namespace PrimeFourthCover.Window3
open PrimeFourthRows PrimeFourthBand Moving WindowChoice
def exceptions : List ℕ := []
def certificates : List Record := []
set_option maxRecDepth 48000 in
set_option maxHeartbeats 35000000 in
private theorem packed : (finalWord 82 71 1450000000 1490000000).2 ||| marks 1450000000 exceptions=(1 <<< (1490000000-1450000000))-1 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7000000 in
theorem cover (q : ℕ) (low : 1450000000≤q) (high : q<1490000000) : Result 6 q := by
  rcases band (N:=82) (K:=71) (lo:=1450000000) (hi:=1490000000) (bad:=exceptions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_prime_subset _) (by simp [exceptions]) packed q low high with yes|extra
  · exact from_high (Or.inr rfl) yes
  · simp [exceptions] at extra
end PrimeFourthCover.Window3

namespace PrimeFourthCover.Window4
open PrimeFourthRows PrimeFourthBand Moving WindowChoice
def exceptions : List ℕ := []
def certificates : List Record := []
set_option maxRecDepth 48000 in
set_option maxHeartbeats 35000000 in
private theorem packed : (finalWord 80 71 1490000000 1531500000).2 ||| marks 1490000000 exceptions=(1 <<< (1531500000-1490000000))-1 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7000000 in
theorem cover (q : ℕ) (low : 1490000000≤q) (high : q<1531500000) : Result 6 q := by
  rcases band (N:=80) (K:=71) (lo:=1490000000) (hi:=1531500000) (bad:=exceptions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_prime_subset _) (by simp [exceptions]) packed q low high with yes|extra
  · exact from_high (Or.inr rfl) yes
  · simp [exceptions] at extra
end PrimeFourthCover.Window4

namespace PrimeFourthCover.Window5
open PrimeFourthRows PrimeFourthBand Moving WindowChoice
def exceptions : List ℕ := []
def certificates : List Record := []
set_option maxRecDepth 48000 in
set_option maxHeartbeats 35000000 in
private theorem packed : (finalWord 79 71 1531500000 1659379394).2 ||| marks 1531500000 exceptions=(1 <<< (1659379394-1531500000))-1 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 7000000 in
theorem cover (q : ℕ) (low : 1531500000≤q) (high : q<1659379394) : Result 6 q := by
  rcases band (N:=79) (K:=71) (lo:=1531500000) (hi:=1659379394) (bad:=exceptions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_prime_subset _) (by simp [exceptions]) packed q low high with yes|extra
  · exact from_high (Or.inr rfl) yes
  · simp [exceptions] at extra
end PrimeFourthCover.Window5

namespace PrimeFourthCover.SolvedWindow
theorem cardinality6 : OMA.R_oeis_a121571_R1_H2_R1_H3_R1.H2 := by
  intro q lo hi
  by_cases h1 : q<1430500000
  · exact Window1.cover q (by omega) h1
  by_cases h2 : q<1450000000
  · exact Window2.cover q (by omega) h2
  by_cases h3 : q<1490000000
  · exact Window3.cover q (by omega) h3
  by_cases h4 : q<1531500000
  · exact Window4.cover q (by omega) h4
  exact Window5.cover q (by omega) (by omega)
end PrimeFourthCover.SolvedWindow

theorem OMA.solution : OMA.R_oeis_a121571_R1_H2_R1_H3_R1.H2 := PrimeFourthCover.SolvedWindow.cardinality6
