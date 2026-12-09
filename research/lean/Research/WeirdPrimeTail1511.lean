import Research.WeirdPrimeTail

/-! For tails of 1155 beginning at 1511, a finite upper bound on the remaining three primes
leaves 26 triples. Each exponent is either one or at least two. The resulting cases are
deficient or contain one of 35 pseudoperfect divisors, certified by explicit complements. -/

namespace FourPrimeTail
namespace DivisorCertificate

def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: tail => p^e * value tail

def divisorSum : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: tail => (∑ j ∈ Finset.range (e+1), p^j) * divisorSum tail

private def certifiedPrimes : List ℕ := [3,5,7,11,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583]

private theorem certified_prime {p : ℕ} (hp : p∈certifiedPrimes) : p.Prime := by
  simp only [certifiedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: tail => decide (p∈certifiedPrimes ∧ (p^e).Coprime (value tail)) && valid tail

theorem divisorSum_eq (l : List (ℕ × ℕ)) (h : valid l) :
    (∑ d ∈ (value l).divisors, d) = divisorSum l := by
  induction l with
  | nil => simp [value, divisorSum]
  | cons t l ih =>
    obtain ⟨p,e⟩ := t
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value, h.1.2.sum_divisors_mul, Nat.sum_divisors_prime_pow (certified_prime h.1.1), ih h.2, divisorSum]

def complementCert (l : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  valid l && decide (0 < value l) &&
  w.all (fun d => decide (d ∣ value l ∧ d < value l)) &&
  decide ((∑ d ∈ w.toFinset, d) + 2 * value l = divisorSum l)

theorem pseudoperfect_of_complementCert {l : List (ℕ × ℕ)} {w : List ℕ}
    (hw : complementCert l w) : (value l).Pseudoperfect := by
  simp only [complementCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨hv,pos⟩,div⟩,total⟩ := hw
  have sub : w.toFinset ⊆ (value l).properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (div d (List.mem_toFinset.mp hd))
  have full := divisorSum_eq l hv
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at full
  refine ⟨pos,(value l).properDivisors \ w.toFinset,Finset.sdiff_subset,?_⟩
  have h := Finset.sum_sdiff sub (f := id)
  change (∑ d ∈ (value l).properDivisors \ w.toFinset, d) + (∑ d ∈ w.toFinset, d) = _ at h
  change _ = (∑ d ∈ (value l).properDivisors, d) at h
  omega


end DivisorCertificate

namespace Tail1511
open DivisorCertificate
structure Triple where
  q : ℕ
  r : ℕ
  s : ℕ
deriving DecidableEq

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq

private structure Certificate where
  t : Triple
  flags : Flags
  omitted : List ℕ

private def exponent (f : Bool) : ℕ := if f then 2 else 1

private def factors (t : Triple) (f : Flags) : List (ℕ × ℕ) :=
  [(3,1),(5,1),(7,1),(11,1),(1511,exponent f.a),
   (t.q,exponent f.b),(t.r,exponent f.c),(t.s,exponent f.d)]

private def bound (p : ℕ) (raised : Bool) : ℚ :=
  if raised then (p:ℚ)/(p-1) else ((p:ℚ)+1)/p

private def envelope (t : Triple) (f : Flags) : ℚ :=
  (2304/1155) * bound 1511 f.a * bound t.q f.b * bound t.r f.c * bound t.s f.d

private def raised : Flags := ⟨true,true,true,true⟩

private def num (p : ℕ) (f : Bool) : ℕ := if f then p else p+1
private def den (p : ℕ) (f : Bool) : ℕ := if f then p-1 else p

private def smallIndex (t : Triple) (f : Flags) : Prop :=
  2304 * num 1511 f.a * num t.q f.b * num t.r f.c * num t.s f.d <
  2 * (1155 * den 1511 f.a * den t.q f.b * den t.r f.c * den t.s f.d)

private instance (t : Triple) (f : Flags) : Decidable (smallIndex t f) := by unfold smallIndex; infer_instance

private def testDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

private def possiblePrimes : List ℕ := (List.range' 1512 138).filter
  (fun p => testDivisors.all (fun k => decide (¬ k ∣ p)))

private def possibleTriples : List Triple :=
  possiblePrimes.flatMap fun q => possiblePrimes.flatMap fun r =>
    possiblePrimes.filterMap fun s =>
      if q<r ∧ r<s ∧ ¬smallIndex ⟨q,r,s⟩ raised then some ⟨q,r,s⟩ else none

private def coversExponents (f g : Flags) : Prop :=
  exponent g.a ≤ exponent f.a ∧ exponent g.b ≤ exponent f.b ∧
  exponent g.c ≤ exponent f.c ∧ exponent g.d ≤ exponent f.d

private instance (f g : Flags) : Decidable (coversExponents f g) := by unfold coversExponents; infer_instance
private theorem bound_fraction {p : ℕ} (hp : 1<p) (f : Bool) :
    bound p f = (num p f : ℚ) / den p f := by
  cases f <;> simp [bound,num,den,Nat.cast_sub (show 1≤p by omega)]

private theorem den_pos {p : ℕ} (hp : 1<p) (f : Bool) : 0 < den p f := by
  cases f <;> simp [den] <;> omega

private theorem small_iff {t : Triple} (hq : 1<t.q) (hr : 1<t.r) (hs : 1<t.s) (f : Flags) :
    smallIndex t f ↔ envelope t f < 2 := by
  simp only [envelope, bound_fraction (by decide : 1<1511), bound_fraction hq,
    bound_fraction hr, bound_fraction hs, div_mul_div_comm]
  have pos : (0:ℚ)<1155*(den 1511 f.a : ℚ)*(den t.q f.b:ℚ)*(den t.r f.c:ℚ)*(den t.s f.d:ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<1155) (den_pos (by decide) _)) (den_pos hq _)) (den_pos hr _)) (den_pos hs _)
  rw [div_lt_iff₀ pos]
  unfold smallIndex
  norm_cast
private def certificates : List Certificate := [
  ⟨⟨1523,1531,1543⟩,⟨false,false,false,false⟩,
   [197880823745,25184832113,2728494615,545698923,49608993,16536331,2362333,54005,16973,1543,1531,3,5,11,15,21,33,35,77,105,231,385]⟩,
  ⟨⟨1523,1531,1549⟩,⟨false,false,false,false⟩,
   [193777008865,913034815,908263895,49801899,11857595,596365,589435,255585,23235,7745,1,5,7,11,15,21,33,35,55,77,105,231]⟩,
  ⟨⟨1523,1531,1553⟩,⟨false,false,false,false⟩,
   [126740260115,39832653179,3621150289,3592618573,915392555,392311095,49930503,16643501,2377643,85415,17083,4659,3,5,11,15,21,33,35,55,77,105,165,231]⟩,
  ⟨⟨1523,1531,1559⟩,⟨false,false,false,false⟩,
   [127229919845,10905421701,3635140567,918929165,914127445,551357499,250617045,7160487,2386829,600215,589435,163695,32739,4677,3,5,7,15,21,33,55,77,105,165,385,1155]⟩,
  ⟨⟨1523,1531,1567⟩,⟨false,false,false,false⟩,
   [76729679691,25576559897,923644645,184728929,2399077,2386541,603295,361977,86185,10969,1567,3,7,15,21,33,35,1155]⟩,
  ⟨⟨1523,1531,1571⟩,⟨false,false,false,false⟩,
   [76925543583,3663121123,926002385,921163705,396858165,84182035,2405201,2392633,604835,164955,23565,4713,1571,7,11,15,21,33,35,55,77,105,165,385]⟩,
  ⟨⟨1523,1531,1579⟩,⟨false,false,false,false⟩,
   [40499523097,930717865,398879085,84610715,12087245,607915,53585,3,5,7,11,15,21,33,35,77,105,231]⟩,
  ⟨⟨1523,1531,1583⟩,⟨false,false,false,false⟩,
   [18455508395,2799226815,133296515,36353595,2423573,609455,589435,365673,87065,23745,3,5,11,15,33,35,55,77,105,165,231,385]⟩,
  ⟨⟨1523,1543,1549⟩,⟨false,false,false,false⟩,
   [127404653635,3640132961,920191195,552114717,177196481,596365,357819,162645,32529,1549,1543,1,3,5,7,11,15,21,35,55,77,105,231,385]⟩,
  ⟨⟨1523,1543,1553⟩,⟨false,false,false,false⟩,
   [76640191257,25546730419,3649532917,3620777569,922567415,910609315,553540449,26359069,23295,1,3,5,11,15,21,33,55,77,105,165,231,1155]⟩,
  ⟨⟨1523,1543,1559⟩,⟨false,false,false,false⟩,
   [76936289871,3663632851,26460907,2405537,2374357,600215,594055,257235,54565,3,5,7,11,15,21,33,55,77,165,385]⟩,
  ⟨⟨1523,1543,1567⟩,⟨false,false,false,false⟩,
   [25777029341,11047298289,930884185,918818285,253877505,50775501,2417881,603295,594055,120659,32907,3,5,7,15,21,33,35,77,105,165,385]⟩,
  ⟨⟨1523,1543,1571⟩,⟨false,false,false,false⟩,
   [18076342315,80543855,362901,86405,7855,7,11,15,21,33,55,77,165,231]⟩,
  ⟨⟨1523,1549,1553⟩,⟨false,false,false,false⟩,
   [76938208851,2778464535,396923505,84195895,25950397,32613,5,7,11,15,33,35,55,77,105,165,231,1155]⟩,
  ⟨⟨1523,1549,1559⟩,⟨false,false,false,false⟩,
   [40456668923,3677878993,3648900301,929733035,26563801,600215,360129,54565,17149,1,3,5,7,11,15,21,33,35,77,165,231,1155]⟩,
  ⟨⟨1523,1549,1567⟩,⟨false,false,false,false⟩,
   [3696752009,2803511865,254864715,7281849,603295,361977,54845,10969,4701,1,3,5,7,11,15,21,35,55,77,105,165,385]⟩,
  ⟨⟨1523,1549,1571⟩,⟨true,true,true,false⟩,
   [3366197218054693715,3339674324675405255,1442655950594868735,306017928914063065,93817651876429811,602793031347465,120558606269493,5740886012833,870745022301,207320243405,18530942585,187377883,26768269,2433479,2399401,581735,3,5,7,11,15,21,33,55,77,165]⟩,
  ⟨⟨1523,1549,1571⟩,⟨true,true,false,true⟩,
   [3414006345748175485,3387106755368019145,931092639749502405,310364213249834135,62072842649966827,8867548949995261,8797679884072777,6612020036955795,29112110801035,1372386745345,3822995509,3758826443,178603733,604835,596365,259215,32991,10997,1571,1549,1,3,5,7,15,21,33,55,77,105,165,385]⟩,
  ⟨⟨1523,1549,1571⟩,⟨true,false,true,true⟩,
   [3472288791571847555,3444929982971150135,667934864935081051,602793031347465,294370654193,18384933845,37020615,2468041,362901,120967,1571,3,5,7,11,15,21,35,55,77,105,165,231,385]⟩,
  ⟨⟨1523,1549,1571⟩,⟨false,true,true,true⟩,
   [3472288791571847555,3444929982971150135,315662617415622505,63132523483124501,9018931926160643,8947870085639351,2279900716724785,455980143344957,630794258985,133804842815,3822995509,2850587355,407226765,17276287,2468041,604835,362901,1,3,5,11,15,21,33,35,77,105,165,231,1155]⟩,
  ⟨⟨1523,1553,1559⟩,⟨false,false,false,false⟩,
   [25811634947,932133895,559280337,133161985,36316905,6903759,85745,3,5,7,11,21,33,35,77,105]⟩,
  ⟨⟨1523,1553,1567⟩,⟨true,true,true,false⟩,
   [3374989640501281495,3322014824134954255,8766206858444887,8697136285692859,2216014209127565,2198553821399705,1329608525476539,86338215940035,5755881062669,1455032310655,1349351202815,11337914109,133845305,17034857,2433551,2411809,603295,23505,3,7,11,15,33,35,55,105,165,1155]⟩,
  ⟨⟨1523,1553,1567⟩,⟨true,true,false,true⟩,
   [3405414531014493305,2043248718608695983,928749417549407265,59703908526575383,29038846185455,202240255855,567217959,189072653,17188423,2455489,1793715,10969,1,3]⟩,
  ⟨⟨1523,1553,1567⟩,⟨true,false,true,true⟩,
   [3472494265702894355,2083496559421736613,189408778129248783,27058396875606969,6840106892389155,621827899308105,119921117530893,400404313785,11440123251,3813374417,945363265,131259755,603295,119581,1,3,5,7,15,33,35,55,77,105]⟩,
  ⟨⟨1523,1553,1567⟩,⟨false,true,true,true⟩,
   [3472494265702894355,2009038481995050429,9019465625202323,2280035630796385,2235991156280035,1368021378477831,203271923298185,880889490327,400404313785,41947118587,189072653,27010379,2455489,603295,597905,164535,54845,10969,1567,1,3,5,7,11,15,21,35,55,77,165,385,1155]⟩,
  ⟨⟨1531,1543,1549⟩,⟨false,false,false,false⟩,
   [76844330157,10977761451,920191195,552114717,250961235,50192247,2390107,596365,594055,357819,85195,23235,1549,1,3,5,7,11,21,33,35,55,77,105,165,385]⟩,
  ⟨⟨1531,1543,1553⟩,⟨false,false,false,false⟩,
   [55030547235,11006109447,922567415,915392555,553540449,83869765,35944185,2396279,597905,594055,358743,163065,4659,7,11,15,33,35,55,77,105,165,231,1155]⟩,
  ⟨⟨1531,1543,1559⟩,⟨false,false,false,false⟩,
   [25780140029,11048631441,132304535,16838759,2405537,360129,120043,17149,3,5,7,11,15,21,33,35,55,77,105,165,231,385]⟩,
  ⟨⟨1531,1543,1567⟩,⟨true,false,false,false⟩,
   [813779667393,3701775811,395847705,86185,4701,3,7,11,15,21,33,55,77,165,231,385]⟩,
  ⟨⟨1531,1543,1567⟩,⟨false,true,false,false⟩,
   [602814001515,930884185,253877505,35159415,17237,1567,5,7,11,21,33,35,55,77,105,165,385,1155]⟩,
  ⟨⟨1531,1543,1567⟩,⟨false,false,true,false⟩,
   [391732990215,78346598043,3730790383,2792652555,398950365,84625835,26596691,1809885,120659,10969,3,5,7,11,15,21,35,55,77,105]⟩,
  ⟨⟨1531,1543,1567⟩,⟨false,false,false,true⟩,
   [208385073985,17847425815,51565269,2455489,603295,258555,32907,4701,1567,1,5,7,15,21,33,35,55,77,105,165,231,385]⟩,
  ⟨⟨1531,1549,1553⟩,⟨false,false,false,false⟩,
   [25780783049,10777855719,7216791,2405597,358743,54355,4659,3,5,7,11,15,21,33,35,55,77,1155]⟩,
  ⟨⟨1531,1549,1559⟩,⟨false,false,false,false⟩,
   [3697198121,929733035,84521185,36223365,2414891,32739,4677,3,5,7,11,21,33,55,77,165]⟩,
  ⟨⟨1531,1553,1559⟩,⟨true,true,true,true⟩,
   [20761082181162404984159,5289885267867323573065,2267093686228852959885,288539196429126740349,68699808673601604845,13739961734720320969,3455183061964287115,942322653262987395,188464530652597479,62821510217532493,8974501459647499,8857264340644919,2256814540799665,967206231771285,205164958254515,28782878318305,79265276853,3774536993,935735185,890636285,7291443,2430481,4677,1,3,7,11,15,21,33,35,55,77,105,165,231]⟩]
private theorem prime_list : possiblePrimes = [1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637] := by decide +kernel

private def shortList : List Triple :=
  [⟨1523,1531,1543⟩,
   ⟨1523,1531,1549⟩,
   ⟨1523,1531,1553⟩,
   ⟨1523,1531,1559⟩,
   ⟨1523,1531,1567⟩,
   ⟨1523,1531,1571⟩,
   ⟨1523,1531,1579⟩,
   ⟨1523,1531,1583⟩,
   ⟨1523,1543,1549⟩,
   ⟨1523,1543,1553⟩,
   ⟨1523,1543,1559⟩,
   ⟨1523,1543,1567⟩,
   ⟨1523,1543,1571⟩,
   ⟨1523,1549,1553⟩,
   ⟨1523,1549,1559⟩,
   ⟨1523,1549,1567⟩,
   ⟨1523,1549,1571⟩,
   ⟨1523,1553,1559⟩,
   ⟨1523,1553,1567⟩,
   ⟨1531,1543,1549⟩,
   ⟨1531,1543,1553⟩,
   ⟨1531,1543,1559⟩,
   ⟨1531,1543,1567⟩,
   ⟨1531,1549,1553⟩,
   ⟨1531,1549,1559⟩,
   ⟨1531,1553,1559⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem exact_shortList : possibleTriples = shortList := by
  unfold possibleTriples
  rw [prime_list]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem certificates_pass :
    certificates.all (fun c => complementCert (factors c.t c.flags) c.omitted) := by decide +kernel

private def classified (t : Triple) (f : Flags) : Bool :=
  decide (smallIndex t f) || certificates.any (fun c => decide (c.t = t ∧ coversExponents f c.flags))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem regions_pass :
    ∀ t ∈ possibleTriples, ∀ a b c d : Bool, classified t ⟨a,b,c,d⟩ := by
  rw [exact_shortList]
  decide +kernel

private theorem exponent_le_of_flag {e : ℕ} (h : 0<e) : exponent (decide (2≤e)) ≤ e := by
  by_cases h₂ : 2 ≤ e
  · simp [exponent,h₂]
  · simp [exponent,h₂]
    omega

private theorem factors_value (t : Triple) (f : Flags) :
    value (factors t f) = 1155*1511^exponent f.a*t.q^exponent f.b*t.r^exponent f.c*t.s^exponent f.d := by
  simp [value,factors]
  ring

private theorem in_range {p : ℕ} (hp : p.Prime) (lo : 1511<p) (hi : p<1650) :
    p ∈ possiblePrimes := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'_1.mpr ⟨by omega,by omega⟩, List.all_eq_true.mpr ?_⟩
  intro k hk
  have range : ∀ u ∈ testDivisors, 1<u ∧ u<1511 := by decide +kernel
  have kb := range k hk
  apply decide_eq_true (p := ¬ k∣p)
  intro h
  rcases (Nat.dvd_prime hp).mp h with h|h <;> omega

private theorem triple_mem {q r s : ℕ}
    (hq : q∈possiblePrimes) (hr : r∈possiblePrimes) (hs : s∈possiblePrimes)
    (qr : q<r) (rs : r<s) (env : ¬smallIndex ⟨q,r,s⟩ raised) :
    ⟨q,r,s⟩ ∈ possibleTriples := by
  apply List.mem_flatMap.mpr
  refine ⟨q,hq,List.mem_flatMap.mpr ⟨r,hr,List.mem_filterMap.mpr ⟨s,hs,?_⟩⟩⟩
  simp [qr,rs,env]

private theorem nonnegative_bound {p : ℕ} (hp : p.Prime) (f : Bool) : 0≤bound p f := by
  cases f
  · simp only [bound, Bool.false_eq_true, ↓reduceIte]
    positivity
  · simp only [bound, ↓reduceIte]
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem finite_power_index {p e : ℕ} (hp : p.Prime) (he : 0<e) :
    (p^e).abundancyIndex ≤ bound p (decide (2≤e)) := by
  by_cases h₂ : 2≤e
  · simpa [h₂,bound] using power_index_bound hp hp.one_lt (le_refl p) e
  · have eq : e=1 := by omega
    subst e
    have ds : (∑ d ∈ p.divisors, d)=p+1 := by
      rw [Nat.Prime.divisors hp]
      simp [Ne.symm hp.ne_one, Nat.add_comm]
    simp [bound, Nat.abundancyIndex,ds]

private theorem nonnegative_index (n : ℕ) : 0≤n.abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

private theorem index_le_cut {q r s a b c d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (pq : 1511<q) (qr : q<r) (rs : r<s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    (1155*1511^a*q^b*r^c*s^d).abundancyIndex ≤
      envelope ⟨q,r,s⟩ ⟨decide (2≤a),decide (2≤b),decide (2≤c),decide (2≤d)⟩ := by
  have hp : Nat.Prime 1511 := by norm_num
  rw [index_factorization hp hq hr hs (by decide) pq qr rs a b c d]
  have m := mul_le_mul_of_nonneg_left (finite_power_index hp ha) (by norm_num : (0:ℚ)≤2304/1155)
  have m' := mul_le_mul m (finite_power_index hq hb) (nonnegative_index _)
    (mul_nonneg (by norm_num) (nonnegative_bound hp _))
  have m'' := mul_le_mul m' (finite_power_index hr hc) (nonnegative_index _)
    (mul_nonneg (mul_nonneg (by norm_num) (nonnegative_bound hp _)) (nonnegative_bound hq _))
  exact mul_le_mul m'' (finite_power_index hs hd) (nonnegative_index _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (nonnegative_bound hp _)) (nonnegative_bound hq _)) (nonnegative_bound hr _))

/-- When the least tail prime is 1511, every positive-exponent product is non-weird. -/
theorem not_weird_at_1511 {q r s a b c d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (pq : 1511<q) (qr : q<r) (rs : r<s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    ¬(1155*1511^a*q^b*r^c*s^d).Weird := by
  rintro ⟨abundant,hnot⟩
  have high := Nat.abundant_iff_two_lt_abundancyIndex.mp abundant
  have hp : Nat.Prime 1511 := by norm_num
  have small : s<1650 := by
    by_contra! large
    have cap := index_envelope hp hq hr hs (by decide) pq qr rs
      (by decide : 1<1511) (by decide : 1<1512) (by decide : 1<1512) (by decide : 1<1650)
      (by decide) (by omega) (by omega) large a b c d
    exact (not_le_of_gt high) (le_trans cap (by norm_num))
  let t : Triple := ⟨q,r,s⟩
  have highEnv : 2≤envelope t raised := by
    exact high.le.trans (index_envelope hp hq hr hs (by decide) pq qr rs
      hp.one_lt hq.one_lt hr.one_lt hs.one_lt (le_refl _) (le_refl _) (le_refl _) (le_refl _) a b c d)
  have ht : t∈possibleTriples := triple_mem (in_range hq pq (by omega)) (in_range hr (by omega) (by omega))
    (in_range hs (by omega) small) qr rs (fun small => (not_lt_of_ge highEnv) ((small_iff hq.one_lt hr.one_lt hs.one_lt _).mp small))
  let f : Flags := ⟨decide (2≤a),decide (2≤b),decide (2≤c),decide (2≤d)⟩
  have htf : classified t f := regions_pass t ht _ _ _ _
  simp only [classified, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at htf
  rcases htf with low | ⟨w,hw,hes⟩
  · exact (not_lt_of_ge (high.le.trans (index_le_cut hq hr hs pq qr rs ha hb hc hd))) ((small_iff hq.one_lt hr.one_lt hs.one_lt _).mp low)
  · have hcpass := List.all_eq_true.mp certificates_pass w hw
    have pp := pseudoperfect_of_complementCert hcpass
    obtain ⟨eq,ea,eb,ec,ed⟩ := hes
    rw [factors_value,eq] at pp
    have da := pow_dvd_pow 1511 (ea.trans (exponent_le_of_flag ha))
    have db := pow_dvd_pow q (eb.trans (exponent_le_of_flag hb))
    have dc := pow_dvd_pow r (ec.trans (exponent_le_of_flag hc))
    have dd := pow_dvd_pow s (ed.trans (exponent_le_of_flag hd))
    have qpos := hq.pos
    have rpos := hr.pos
    have spos := hs.pos
    exact hnot (pseudoperfect_of_dvd pp (by positivity)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 1155) da) db) dc) dd))

/-- The four-prime tail of 1155 cannot be weird once its smallest prime reaches 1511. -/
theorem not_weird_from_1511 {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 1511 ≤ p) (pq : p<q) (qr : q<r) (rs : r<s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    ¬(1155*p^a*q^b*r^c*s^d).Weird := by
  by_cases eq : p=1511
  · subst p
    exact not_weird_at_1511 hq hr hs pq qr rs ha hb hc hd
  · have lo : 1523≤p := by
      by_contra! z
      have step : 1512≤p := by omega
      interval_cases p <;> norm_num at hp
    exact not_weird_from_1523 hp hq hr hs lo pq qr rs ha hb hc hd

end Tail1511
end FourPrimeTail
