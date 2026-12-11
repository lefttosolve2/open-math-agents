import OMAReductions.R_oeis_a095849_R1

namespace V2A095849

-- Credit: @minimumnz

/-! ## Deep records lie in lcm blocks
The least divisor belonging to only one of two integers decides their comparison at sufficiently negative powers. A deep record between consecutive distinct lcms must be a multiple of the earlier lcm.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849
open Filter
open scoped Topology

end OMA.R_oeis_a095849_R1

/-! ## An exchange that increases the ordinary divisor count
Replace four prime factors by seven primes of current exponent one. The divisor-count multiplier is at least 2187/2048.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

end OMA.R_oeis_a095849_R1

/-! ## Prime intervals at every sufficiently large index
Bertrand’s postulate supplies eight prime choices above the square root and four near the upper end. The comparison holds uniformly starting at 2^170.
-/

namespace OMA.R_oeis_a095849_R1

end OMA.R_oeis_a095849_R1

/-! ## Excluding the intersection
The extra factor in an lcm block can spoil at most one of the eight prime choices. Thus an exchange is available at every index admitting a window.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

end OMA.R_oeis_a095849_R1

/-! ## Primality certificates
Trial division up to the square root handles small primes. For larger candidates a chain of modular squarings reaches minus one, forcing every prime divisor into a congruence class above the square root.
-/

namespace OMA.R_oeis_a095849_R1

private theorem proth_check {n a k e : ℕ} (hn : 2 < n) (hodd : n%2=1)
    (hg : n < (2^(e+1))^2)
    (hp : (a:ZMod n)^(k*2^e) = -1) : n.Prime := by
  by_contra hnot
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  have hd : q∣n := Nat.minFac_dvd n
  have hq2 : 2 < q := by
    have hh := hq.two_le
    by_contra! h
    have h2 : q=2 := by omega
    rw [h2] at hd
    have he := Nat.mod_eq_zero_of_dvd hd
    omega
  have hne : (-1:ZMod q) ≠ 1 := by
    intro he
    have hz : ((2:ℕ):ZMod q)=0 := by linear_combination -he
    have hh := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega
  let x : ZMod q := (a:ZMod q)^k
  have hx : x^(2^e) = -1 := by
    have he := congrArg (ZMod.castHom hd (ZMod q)) hp
    simpa only [map_pow,map_natCast,map_neg,map_one,x,pow_mul] using he
  have hx' : x^(2^(e+1))=1 := by rw [pow_succ, pow_mul,hx]; norm_num
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx')
  have hi' : i=e+1 := by
    by_contra! h
    have hdiv : orderOf x ∣ 2^e := ho ▸ pow_dvd_pow 2 (show i≤e by omega)
    exact hne (hx ▸ (orderOf_dvd_iff_pow_eq_one.mp hdiv))
  subst i
  have hx0 : x≠0 := by
    intro h
    rw [h,zero_pow (by positivity : 2^e≠0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  have ho' := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at ho'
  have hs := Nat.le_of_dvd (by omega : 0<q-1) ho'
  have hsq := Nat.minFac_sq_le_self (by omega : 0<n) hnot
  change q^2 ≤ n at hsq
  exact (Nat.pow_le_pow_left (by omega : 2^(e+1)≤q) 2).not_gt (hsq.trans_lt hg)

private structure Pcert where
  p : ℕ
  a : ℕ
  e : ℕ

private def sqResidue : ℕ → ℕ → ℕ → ℕ
  | 0,x,p => x%p
  | i+1,x,p => sqResidue i ((x*x)%p) p

private theorem sqResidue_cast (i x p : ℕ) :
    (sqResidue i x p : ZMod p) = (x:ZMod p)^(2^i) := by
  induction i generalizing x with
  | zero => simp [sqResidue]
  | succ i ih =>
    rw [sqResidue,ih,ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul,pow_succ,Nat.mul_comm 2]

private def noDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (k+1 < 2 || p%(k+1) != 0) && noDiv p k

private theorem noDiv_sound (p k : ℕ) (h : noDiv p k=true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ k → ¬ m ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [noDiv,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    intro m hm hmk hd
    rcases eq_or_lt_of_le hmk with rfl|hlt
    · have hne := h.1.resolve_left (by omega)
      exact hne (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 m hm (by omega) hd

private def Pcert.check (c : Pcert) : Bool :=
  if c.a=0 then decide (2≤c.p) && noDiv c.p c.p.sqrt else
  decide (2<c.p ∧ c.p%2=1 ∧ c.p<(2^(c.e+1))^2 ∧ 
    sqResidue c.e c.a c.p = c.p-1)

theorem Pcert.sound (c : Pcert) (hc : c.check=true) : c.p.Prime := by
  unfold check at hc
  split at hc
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact Nat.prime_def_le_sqrt.mpr ⟨hc.1,noDiv_sound _ _ hc.2⟩
  obtain ⟨h1,h2,h3,h5⟩ := of_decide_eq_true hc
  apply proth_check (a:=c.a) (k:=1) h1 h2 h3
  rw [one_mul]
  have he := sqResidue_cast c.e c.a c.p
  rw [h5,Nat.cast_sub (by omega : 1≤c.p),ZMod.natCast_self,Nat.cast_one,zero_sub] at he
  exact he.symm

end OMA.R_oeis_a095849_R1

/-! ## The finite cover down to index 1021
Each row validates an entire interval of indices. It checks all seven-element choices from its eight small primes, and the intervals cover the gap to the Bertrand bound.
-/

namespace OMA.R_oeis_a095849_R1

private structure Patch where
  lo : ℕ
  hi : ℕ
  w : List Pcert
  v : List Pcert

private def ps (l : List Pcert) := (l.map Pcert.p).toFinset

end OMA.R_oeis_a095849_R1

/-! ## The two remaining finite checks
The first check gives an earlier divisor-count or deep-order witness for every excluded small-block candidate. The second compares the listed terms to earlier integers at negative exponents. Reciprocity supplies positive exponents.
-/

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849

private def listed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

def H2 : Prop := ∀ n∈listed, ∀ m : ℕ, 0 < m → m<n →
  ∀ t : ℝ, 0<t → sigmaR (-t) m < sigmaR (-t) n

end OMA.R_oeis_a095849_R1

-- Credit: @minimumnz

namespace OMA.LowellFinite

private def listed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

end OMA.LowellFinite

namespace OMA.LowellFinite

private theorem primePowerCount {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  simp [Nat.divisors_prime_pow hp]

/-- Remove at most the indicated number of copies of p. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,0)
  | fuel+1,n =>
    if n%p=0 then
      let (r,e) := strip p fuel (n/p)
      (r,e+1)
    else (n,0)

theorem strip_sound (p f n : ℕ) :
    n = (strip p f n).1 * p^(strip p f n).2 := by
  induction f generalizing n with
  | zero => simp [strip]
  | succ f ih =>
    simp only [strip]
    split_ifs with h
    · rcases he : strip p f (n/p) with ⟨r,e⟩
      simp only
      have hr := ih (n/p)
      rw [he] at hr
      change n/p = r*p^e at hr
      rw [pow_succ,← Nat.mul_assoc,← hr,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    · simp

/-- Return the divisor count of n*p^k from a certified count of n.
Zero denotes failure of the supplied prime/valuation check. -/
def extend (n c p k : ℕ) : ℕ :=
  let (r,e) := strip p 20 n
  if p.Prime ∧ r%p≠0 then c/(e+1)*(e+k+1) else 0

theorem extend_sound {n c p k : ℕ} (hc : 0<c → n.divisors.card=c)
    (h : 0<extend n c p k) : (n*p^k).divisors.card=extend n c p k := by
  rcases he : strip p 20 n with ⟨r,e⟩
  simp only [extend,he] at h ⊢
  split_ifs at h ⊢ with hcheck
  · obtain ⟨hp,hr⟩ := hcheck
    have hco : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd => hr (Nat.mod_eq_zero_of_dvd hd))).symm
    have hn := strip_sound p 20 n
    rw [he] at hn
    change n=r*p^e at hn
    have hc' := hc (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h)
    rw [hn,(hco.pow_right e).card_divisors_mul,primePowerCount hp] at hc'
    rw [hn,Nat.mul_assoc,← pow_add,(hco.pow_right (e+k)).card_divisors_mul,primePowerCount hp,← hc',
      Nat.mul_div_cancel _ (by omega : 0<e+1)]
  · omega

def deepTest (m n d : ℕ) : Bool :=
  decide (0 < m ∧ m<n ∧ m%d=0 ∧ n%d≠0) &&
  (List.range (d+1)).all (fun c => n % c != 0 || m % c == 0)

theorem deepTest_sound {m n d : ℕ} (h : deepTest m n d=true) :
    0 < m ∧ m<n ∧ d∈m.divisors \ n.divisors ∧ ∀ c∈n.divisors \ m.divisors,d<c := by
  simp only [deepTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨hm,hmn,hd,hd'⟩,hall⟩ := h
  refine ⟨hm,hmn,Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd,hm.ne'⟩,
    fun hc => hd' (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc))⟩,?_⟩
  intro c hc
  obtain ⟨hc,hm'⟩ := Finset.mem_sdiff.mp hc
  by_contra! hn
  exact hm' (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero ((hall c (by omega)).resolve_left
    (not_ne_iff.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc)))),hm.ne'⟩)

end OMA.LowellFinite

namespace OMA.LowellFinite

/-- Compute the divisor count of the small multiple b*s by stripping prime
factors from s. Failure or exhaustion of the recursion budget returns zero. -/
def multipleCount (b c : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s=1 then c else 0
  | fuel+1,s =>
    if s=1 then c else
      let p := s.minFac
      let u := s/p
      extend (b*u) (multipleCount b c fuel u) p 1

theorem multipleCount_sound {b c : ℕ} (hb : b.divisors.card=c) (f s : ℕ)
    (h : 0 < multipleCount b c f s) : (b*s).divisors.card=multipleCount b c f s := by
  induction f generalizing s with
  | zero =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · omega
  | succ f ih =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd s)
      have hr := extend_sound (ih (s/s.minFac)) h
      simpa only [pow_one,Nat.mul_assoc,hd] using hr

end OMA.LowellFinite

namespace OMA.LowellFinite

structure Calculation where
  multiple : ℕ
  threshold : ℕ
  num : ℕ
  den : ℕ

end OMA.LowellFinite

namespace OMA.LowellFinite

def Uniform (J K A B : ℕ) : Prop :=
  ∀ j s : ℕ, J ≤ j → 0 < s → s ≤ j → s ≤ K →
    (Nat.lcmUpto j*s).divisors.card*B ≤ (Nat.lcmUpto j).divisors.card*A

structure Envelope where
  J : ℕ
  K : ℕ
  num : ℕ
  den : ℕ
  den_pos : 0 < den
  sound : Uniform J K num den

end OMA.LowellFinite

namespace OMA.LowellFinite

structure Value where
  n : ℕ
  count : ℕ
  sound : n.divisors.card=count

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def span (test : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (lo+k) && span test lo k

theorem span_sound {test : ℕ → Bool} {lo len : ℕ} (h : span test lo len=true) :
    ∀ s : ℕ, lo ≤ s → s < lo+len → test s=true := by
  induction len with
  | zero => omega
  | succ k ih =>
    obtain ⟨hx,hr⟩ := Bool.and_eq_true_iff.mp h
    intro s hl hu
    rcases eq_or_lt_of_le (show s ≤ lo+k by omega) with rfl|hs
    · exact hx
    · exact ih hr s hl hs

inductive Group where
  | count (width : ℕ) (v : Value)
  | fast (width : ℕ) (v : Value) (env : Envelope)
  | deep (m d : ℕ)
  | known

def Group.width : Group → ℕ
  | .count w _ => w
  | .fast w _ _ => w
  | _ => 1

def width (xs : List Group) := (xs.map Group.width).sum

def good (n : ℕ) : Prop := n∈listed ∨
  ∃ m : ℕ, 0 < m ∧ m < n ∧ (n.divisors.card ≤ m.divisors.card ∨
    ∃ d∈m.divisors \ n.divisors, ∀ c∈n.divisors \ m.divisors,d < c)

def checkGroup (j b c start : ℕ) : Group → Bool
  | .known => listed.contains (b*start)
  | .deep m d => deepTest m (b*start) d
  | .fast w v env =>
    decide (0 < v.n ∧ v.n < b*start ∧ env.J ≤ j ∧
      start+w ≤ env.K+1 ∧ c*env.num ≤ v.count*env.den)
  | .count w v =>
    decide (0 < v.n ∧ v.n < b*start) &&
    span (fun s => let z := multipleCount b c 10 s; decide (0 < z ∧ z ≤ v.count)) start w

theorem group_sound {j b c start s : ℕ} (hb : Nat.lcmUpto j=b) (hsj : s ≤ j)
    (hpos : 0 < s) (hc : b.divisors.card=c) {g : Group}
    (h : checkGroup j b c start g=true) (hs : start ≤ s) (ht : s < start+g.width) : good (b*s) := by
  cases g with
  | known =>
    have he : s=start := by simp only [Group.width] at ht; omega
    exact Or.inl (by simpa [checkGroup,he] using h)
  | deep m d =>
    have he : s=start := by simp only [Group.width] at ht; omega
    subst s
    obtain ⟨hm,hmn,hd,hfirst⟩ := deepTest_sound h
    exact Or.inr ⟨m,hm,hmn,Or.inr ⟨d,hd,hfirst⟩⟩
  | fast w v env =>
    obtain ⟨hm,hlt,hJ,hK,hmul⟩ := of_decide_eq_true h
    change s < start+w at ht
    have he := env.sound j s hJ hpos hsj (by omega)
    rw [hb,hc] at he
    have hz := Nat.le_of_mul_le_mul_right (he.trans hmul) env.den_pos
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl (hz.trans v.sound.ge)⟩
  | count w v =>
    simp only [checkGroup,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hlt⟩,hc'⟩ := h
    have hz := of_decide_eq_true (span_sound hc' s hs ht)
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl
      ((multipleCount_sound hc 10 s hz.1).le.trans (hz.2.trans v.sound.ge))⟩

def checkGroups (j b c : ℕ) : ℕ → List Group → Bool
  | _,[] => true
  | start,g::rest => checkGroup j b c start g && checkGroups j b c (start+g.width) rest

theorem groups_sound {j b c : ℕ} (hb : Nat.lcmUpto j=b) (hc : b.divisors.card=c) (xs : List Group) {start s : ℕ}
    (hsj : s ≤ j) (hpos : 0 < s) (h : checkGroups j b c start xs=true) (hs : start ≤ s) (ht : s < start+width xs) : good (b*s) := by
  induction xs generalizing start with
  | nil => simp [width] at ht; omega
  | cons g xs ih =>
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : s < start+g.width
    · exact group_sound hb hsj hpos hc hg hs he
    · apply ih hr (by omega)
      simp only [width,List.map_cons,List.sum_cons] at ht ⊢
      omega

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def RangeProof (a u b next : ℕ) : Prop := Nat.lcmUpto a=b →
  Nat.lcmUpto u=next ∧ ∀ j : ℕ, a ≤ j → j < u → ∀ s : ℕ, 0 < s → s ≤ j →
    Nat.lcmUpto j*s < Nat.lcmUpto (j+1) → good (Nat.lcmUpto j*s)

theorem combine {a b c x y z : ℕ} (hp : RangeProof a b x y) (hq : RangeProof b c y z) :
    RangeProof a c x z := by
  intro h
  obtain ⟨hy,h₁⟩ := hp h
  obtain ⟨hz,h₂⟩ := hq hy
  refine ⟨hz,fun j hl hu => ?_⟩
  by_cases hj : j < b
  · exact h₁ j hl hj
  · exact h₂ j (by omega) hu

private theorem lcmStep (j : ℕ) : Nat.lcmUpto (j+1)=Nat.lcm (j+1) (Nat.lcmUpto j) := by
  unfold Nat.lcmUpto
  have hi : insert (j+1) (Finset.Icc 1 j) = Finset.Icc 1 (j+1) := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [← hi,Finset.lcm_insert]
  rfl

theorem leaf {a u b next c : ℕ} (xs : List Group)
    (ha : a < u) (hp : span (fun j => b % j == 0) (a+1) (u-(a+1))=true)
    (hv : Nat.lcm u b=next) (hw : next=b*(1+width xs))
    (hc : b.divisors.card=c) (hx : checkGroups (u-1) b c 1 xs=true) :
    RangeProof a u b next := by
  intro hbase
  have flat (j : ℕ) (hl : a ≤ j) (hu : j < u) : Nat.lcmUpto j=b := by
    induction j,hl using Nat.le_induction with
    | base => exact hbase
    | succ j hj ih =>
      have hd : j+1 ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp
        (span_sound hp (j+1) (by omega) (by omega)))
      rw [lcmStep,ih (by omega),Nat.lcm_eq_right hd]
  have hnext : Nat.lcmUpto u=next := by
    have h := lcmStep (u-1)
    rw [show u-1+1=u by omega,flat (u-1) (by omega) (by omega),hv] at h
    exact h
  refine ⟨hnext,fun j hl hu s hs hsj hlt => ?_⟩
  rw [flat _ hl hu] at hlt ⊢
  by_cases h : j+1=u
  · rw [h,hnext,hw] at hlt
    have hj : u-1=j := by omega
    rw [hj] at hx
    exact groups_sound (flat _ hl hu) hc xs hsj hs hx hs (Nat.lt_of_mul_lt_mul_left hlt)
  · rw [flat (j+1) (by omega) (by omega)] at hlt
    exact False.elim ((Nat.le_mul_of_pos_right b hs).not_gt hlt)

end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1 OMA.S_oeis_a095849

end OMA.LowellFinite

-- Credit: @minimumnz

/-! Exact comparisons at all negative exponents. The search verifies rectangular bounds on the ordered prime exponents. The ordinary leaves use sorted log thresholds. The exceptional leaves use exact integer-polynomial positivity certificates. -/

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
open ArithmeticFunction
open scoped zeta

private noncomputable def realPower (k : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else (n:ℝ)^k,by simp⟩

private theorem power_mult (k : ℝ) : (realPower k).IsMultiplicative := by
  refine ⟨by simp [realPower],?_⟩
  intro a b _
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  simp [realPower,ha,hb,Real.mul_rpow]

private noncomputable def sigmaAF (k : ℝ) : ArithmeticFunction ℝ := realPower k * (ζ:ArithmeticFunction ℝ)

private theorem sigma_eq (k : ℝ) (n : ℕ) : sigmaAF k n=sigmaR k n := by
  rw [sigmaAF,coe_mul_zeta_apply,sigmaR]
  exact Finset.sum_congr rfl (fun d hd => by simp [realPower,(Nat.pos_of_mem_divisors hd).ne'])

noncomputable def geom (x : ℝ) (e : ℕ) := ∑ i∈Finset.range (e+1),x^i

theorem sigma_mul (k : ℝ) {a b : ℕ} (h : a.Coprime b) :
    sigmaR k (a*b)=sigmaR k a*sigmaR k b := by
  simp only [← sigma_eq]
  exact ((power_mult k).mul isMultiplicative_zeta.natCast).map_mul_of_coprime h

theorem sigma_prime (k : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaR k (p^e)=geom ((p:ℝ)^k) e := by
  rw [sigmaR,Nat.sum_divisors_prime_pow hp,geom]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ) k,Real.rpow_mul_natCast (by positivity)]

theorem geom_swap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (a k : ℕ) :
    geom x a*geom y (a+k) ≤ geom x (a+k)*geom y a := by
  have hx := hy.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have last (z : ℝ) : geom z (a+(k+1))=geom z (a+k)+z^(a+k+1) := by
      simp only [geom,Nat.add_succ,Finset.sum_range_succ]
    have hterm : geom x a*y^(a+k+1) ≤ x^(a+k+1)*geom y a := by
      unfold geom
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ a+k+1 := by have := Finset.mem_range.mp hi; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
      rw [hr,pow_add,pow_add]
      calc
        _ = (x^i*y^i)*y^r := by ring
        _ ≤ (x^i*y^i)*x^r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy r) (by positivity)
        _ = _ := by ring
    rw [last,last,mul_add,add_mul]
    exact add_le_add ih hterm

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def Canonical (n : ℕ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  n.factorization q ≤ n.factorization p

private theorem twoFactors {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    ∃ r : ℕ, 0 < r ∧ r.Coprime p ∧ r.Coprime q ∧
      n=r*p^(n.factorization p)*q^(n.factorization q) := by
  let b := n.factorization q
  let s := n / q^b
  have hs : s*q^b=n := Nat.div_mul_cancel ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hspos : 0 < s := Nat.pos_of_mul_pos_right (by simpa only [hs] using hn : 0 < s*q^b)
  have hsq : s.Coprime q := (Nat.coprime_ordCompl hq hn.ne').symm
  have he : s.factorization p=n.factorization p := by
    conv_rhs => rw [← hs]
    rw [Nat.factorization_mul hspos.ne' (pow_pos hq.pos _).ne',Finsupp.add_apply,hq.factorization_pow]
    simp [hpq.ne]
  let a := s.factorization p
  let r := s / p^a
  have hr : r*p^a=s := Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hspos.ne').mpr le_rfl)
  have hrp : r.Coprime p := (Nat.coprime_ordCompl hp hspos.ne').symm
  have hrq : r.Coprime q := hsq.coprime_dvd_left (hr ▸ dvd_mul_right r (p^a))
  have hrpos : 0 < r := Nat.pos_of_mul_pos_right (by simpa only [hr] using hspos : 0 < r*p^a)
  refine ⟨r,hrpos,hrp,hrq,?_⟩
  rw [← he]
  exact (by rw [← hs,← hr] : n=r*p^a*q^b)

theorem improve {n p q : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hinv : n.factorization p < n.factorization q) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  obtain ⟨r,hr,hrp,hrq,he⟩ := twoFactors hn hp hq hpq
  let a := n.factorization p
  let b := n.factorization q
  have hrel : a < b := hinv
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hrel.le
  have hkpos : k≠0 := by omega
  have pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨r*p^b*q^a,Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos _)) (pow_pos hq.pos _),?_,?_⟩
  · conv_rhs => rw [he]
    change r*p^b*q^a < r*p^a*q^b
    rw [hk,pow_add,pow_add]
    have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq hkpos)
      (Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos a)) (pow_pos hq.pos a))
    convert h using 1 <;> ring
  · have f (i j : ℕ) : sigmaR (-t) (r*p^i*q^j)=
        sigmaR (-t) r*(geom ((p:ℝ)^(-t)) i*geom ((q:ℝ)^(-t)) j) := by
      rw [sigma_mul _ ((hrq.mul_left (pq.pow_left i)).pow_right j),sigma_mul _ (hrp.pow_right i),
        sigma_prime _ hp,sigma_prime _ hq,mul_assoc]
    conv_lhs => rw [he]
    change sigmaR (-t) (r*p^a*q^b) ≤ sigmaR (-t) (r*p^b*q^a)
    rw [f,f,hk]
    apply mul_le_mul_of_nonneg_left (geom_swap (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le) (by linarith)) a k)
    exact Finset.sum_nonneg fun d _ => Real.rpow_nonneg (by positivity) _

theorem canonical_competitor (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Canonical m ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Canonical n
    · exact ⟨n,hn,le_rfl,h,le_rfl⟩
    simp only [Canonical,not_forall,not_le] at h
    obtain ⟨p,q,hp,hq,hpq,hinv⟩ := h
    obtain ⟨m,hm,hlt,hs⟩ := improve hn ht hp hq hpq hinv
    obtain ⟨w,hw,hwle,hwc,hws⟩ := ih m hlt hm
    exact ⟨w,hw,hwle.trans hlt.le,hwc,hs.trans hws⟩

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

noncomputable def g (t u : ℝ) := log (1-exp (-(t*exp u)))
noncomputable def weight (t u : ℝ) := (t*exp u)/(exp (t*exp u)-1)

theorem weight_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < weight t u := by
  exact div_pos (mul_pos ht (exp_pos _)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (exp_pos _))))

theorem weight_anti {t : ℝ} (ht : 0 < t) : Antitone (weight t) := by
  intro x y h
  let a := t*exp x
  let b := t*exp y
  have ha : 0 < a := mul_pos ht (exp_pos _)
  have hb : 0 < b := mul_pos ht (exp_pos _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) ht.le
  have hs := convexOn_exp.monotoneOn_slope_gt (Set.mem_univ (0:ℝ))
    (show a ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,ha⟩)
    (show b ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,hb⟩) hab
  rw [slope_def_field,slope_def_field,exp_zero,sub_zero,sub_zero] at hs
  change b/(exp b-1) ≤ a/(exp a-1)
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hb)) (sub_pos.mpr (one_lt_exp_iff.mpr ha))]
  simpa [mul_comm] using (div_le_div_iff₀ ha hb).mp hs

theorem g_deriv {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (g t) (weight t u) u := by
  have hw := mul_pos ht (exp_pos u)
  have hpos : 0 < 1-exp (-(t*exp u)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he₁ := ((Real.hasDerivAt_exp u).const_mul t).neg.exp
  have h := (he₁.const_sub 1).log hpos.ne'
  have hd : HasDerivAt (g t) (-(exp (-(t*exp u)) * -(t*exp u))/(1-exp (-(t*exp u)))) u := h
  apply hd.congr_deriv
  symm
  unfold weight
  rw [Real.exp_neg]
  have he := exp_pos (t*exp u)
  have hx := (Real.one_lt_exp_iff.mpr hw).ne'
  field_simp

theorem g_tangent {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    weight t x*(x-y) ≤ g t x-g t y := by
  have cont : Continuous (g t) := continuous_iff_continuousAt.mpr (fun u => (g_deriv ht u).continuousAt)
  have mv (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope (g t) (weight t) h cont.continuousOn (fun u _ => g_deriv ht u)
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨u,hu,he⟩ := mv x y h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.1.le) (sub_nonneg.mpr h.le)
    rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] at hw
    linarith
  · simp
  · obtain ⟨u,hu,he⟩ := mv y x h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.2.le) (sub_nonneg.mpr h.le)
    simpa only [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] using hw

private theorem abel (w d : ℕ → ℝ) (k : ℕ) (hw : ∀ i < k,w (i+1) ≤ w i)
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,d j) :
    w k*(∑ j∈Finset.range k,d j) ≤ ∑ j∈Finset.range k,w j*d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega))
    have h₂ := mul_le_mul_of_nonneg_right (hw k (by omega)) (hp _ (by omega) : 0 ≤ ∑ j∈Finset.range (k+1),d j)
    rw [Finset.sum_range_succ,mul_add,mul_add] at h₂
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
    exact h₂.trans (add_le_add_left h₁ _)

theorem prefix_dominates {t : ℝ} (ht : 0 < t) (x y : ℕ → ℝ) (k : ℕ)
    (hx : ∀ i < k,x i ≤ x (i+1))
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,(x j-y j))
    (hs : 0 < ∑ j∈Finset.range k,(x j-y j)) :
    (∑ j∈Finset.range k,g t (y j)) < ∑ j∈Finset.range k,g t (x j) := by
  have h := abel (fun i => weight t (x i)) (fun i => x i-y i) k
    (fun i hi => weight_anti ht (hx i hi)) hp
  have h' := (mul_pos (weight_pos ht _) hs).trans_le h
  have hg := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => g_tangent ht (x i) (y i))
  simpa only [Finset.sum_sub_distrib,sub_pos] using h'.trans_le hg

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

noncomputable def entry (p e : ℕ) := log (((e:ℝ)+1)*log p)

theorem entry_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
    entry p e=log (log ((p:ℝ)^(e+1))) := by
  rw [entry,Real.log_pow]
  push_cast
  rfl

theorem g_entry {p : ℕ} (hp : 1 < p) (t : ℝ) (e : ℕ) :
    g t (entry p e)=log (1-((p:ℝ)^(-t))^(e+1)) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast zero_lt_one.trans hp
  have hlog := log_pos (by exact_mod_cast hp : 1 < (p:ℝ))
  unfold g entry
  rw [exp_log (mul_pos (by positivity) hlog),← Real.rpow_mul_natCast hpos.le,Real.rpow_def_of_pos hpos]
  push_cast
  congr 3 <;> ring

theorem sufficient_canonical {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ m : ℕ,0 < m → m < n → Canonical m → sigmaR (-t) m < sigmaR (-t) n) :
    ∀ m : ℕ,0 < m → m < n → sigmaR (-t) m < sigmaR (-t) n := by
  intro m hm hmn
  obtain ⟨r,hr,hrm,hrc,hs⟩ := canonical_competitor m hm ht
  exact hs.trans_lt (h r hr (hrm.trans_lt hmn) hrc)

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

noncomputable def horner (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::xs => (a:ℝ)+z*horner z xs

def subtractCoeffs : List ℤ → List ℤ → List ℤ
  | [],ys => ys.map (-·)
  | xs,[] => xs
  | a::xs,b::ys => (a-b)::subtractCoeffs xs ys

private theorem neg_eval (z : ℝ) (xs : List ℤ) : horner z (xs.map (-·)) = -(horner z xs) := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => simp [horner,ih]; ring

theorem subtract_eval (z : ℝ) (xs ys : List ℤ) :
    horner z (subtractCoeffs xs ys)=horner z xs-horner z ys := by
  induction xs generalizing ys with
  | nil => simp [subtractCoeffs,neg_eval,horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subtractCoeffs,horner]
    | cons y ys => simp only [subtractCoeffs,horner,Int.cast_sub,ih]; ring

private theorem shift_eval (z : ℝ) (k : ℕ) (xs : List ℤ) :
    horner z (List.replicate k 0 ++ xs)=z^k*horner z xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,horner,ih,pow_succ]; ring

def powerFactors : List ℕ → List ℤ
  | [] => [1]
  | k::ks =>
    let p := powerFactors ks
    subtractCoeffs p (List.replicate k 0 ++ p)

theorem powerFactors_eval (z : ℝ) (ks : List ℕ) :
    horner z (powerFactors ks)=(ks.map (fun k => 1-z^k)).prod := by
  induction ks with
  | nil => simp [powerFactors,horner]
  | cons x xs ih => simp only [powerFactors,subtract_eval,shift_eval,ih,List.map_cons,List.prod_cons]; ring

def running : ℤ → List ℤ → List ℤ
  | _, [] => []
  | a,x::xs => (a+x)::running (a+x) xs

theorem running_identity (z : ℝ) (a : ℤ) (xs : List ℤ) :
    horner z xs+a = (1-z)*horner z (running a xs)+
      ((a+xs.sum:ℤ):ℝ)*z^xs.length := by
  induction xs generalizing a with
  | nil => simp [horner,running]
  | cons x xs ih =>
    have h := ih (a+x)
    simp only [Int.cast_add] at h
    simp only [horner,running,List.length_cons,List.sum_cons,Int.cast_add,pow_succ]
    linear_combination z*h

private theorem nonnegative_eval (z : ℝ) (hz : 0 ≤ z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true) : 0 ≤ horner z xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

private theorem positive_eval (z : ℝ) (hz : 0 < z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true)
    (hp : xs.any (fun a => decide (0 < a))=true) : 0 < horner z xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hp
    rcases hp with h'|h'
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h') (mul_nonneg hz.le (nonnegative_eval _ hz.le _ h.2))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast h.1) (mul_pos hz (ih h.2 h'))

def polynomialCheck : ℕ → List ℤ → Bool
  | 0,xs => xs.all (fun a => decide (0 ≤ a)) && xs.any (fun a => decide (0 < a))
  | k+1,xs => decide (0 ≤ xs.sum) && polynomialCheck k (running 0 xs)

theorem polynomialCheck_sound {z : ℝ} (hz : 0 < z) (h1 : z < 1) (k : ℕ) (xs : List ℤ)
    (h : polynomialCheck k xs=true) : 0 < horner z xs := by
  induction k generalizing xs with
  | zero => exact positive_eval _ hz xs (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  | succ k ih =>
    simp only [polynomialCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hr := running_identity z 0 xs
    simp only [Int.cast_zero,add_zero,zero_add] at hr
    rw [hr]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) (ih _ h.2))
      (mul_nonneg (by exact_mod_cast h.1) (pow_nonneg hz.le _))

theorem compare_polynomial {z : ℝ} (hz : 0 < z) (h1 : z < 1) (a b : List ℕ) (rounds : ℕ)
    (h : polynomialCheck rounds (subtractCoeffs (powerFactors a) (powerFactors b))=true) :
    (b.map (fun e => 1-z^e)).prod < (a.map (fun e => 1-z^e)).prod := by
  have hh := polynomialCheck_sound hz h1 _ _ h
  simpa only [subtract_eval,powerFactors_eval,sub_pos] using hh

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

theorem transpose_rpow {x : ℝ} (hx : 0 < x) (e : ℕ) (v : ℝ) :
    (x^v)^e=(x^e)^v := by
  rw [← rpow_mul_natCast hx.le,← rpow_natCast_mul hx.le,mul_comm v]

private theorem undo_scale {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (t : ℝ) :
    (x^K)^(-t/(K:ℝ))=x^(-t) := by
  rw [← rpow_natCast_mul hx.le]
  congr 1
  field_simp

noncomputable def grid (t : ℝ) (K : ℕ) := (2:ℝ)^(-t/(K:ℝ))

theorem grid_mem {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) :
    0 < grid t K ∧ grid t K < 1 :=
  ⟨rpow_pos_of_pos (by norm_num) _,rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos ht) (by exact_mod_cast hK))⟩

theorem grid_lower {t : ℝ} (ht : 0 < t) {A K c : ℕ} (ha : 0 < A) (hK : 0 < K)
    (h : 2^c ≤ A^K) : 1-(grid t K)^c ≤ 1-(A:ℝ)^(-t) := by
  have hc : (2:ℝ)^c ≤ (A:ℝ)^K := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (by positivity : 0 < (2:ℝ)^c) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast ha) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

theorem grid_upper {t : ℝ} (ht : 0 < t) {B K d : ℕ} (hb : 0 < B) (hK : 0 < K)
    (h : B^K ≤ 2^d) : 1-(B:ℝ)^(-t) ≤ 1-(grid t K)^d := by
  have hc : (B:ℝ)^K ≤ (2:ℝ)^d := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (pow_pos (by exact_mod_cast hb : 0 < (B:ℝ)) K) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast hb) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

noncomputable def realFactors (t : ℝ) (as : List ℕ) : ℝ := (as.map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod

private theorem realFactors_nonneg {t : ℝ} (ht : 0 < t) (bs : List ℕ)
    (h : ∀ b∈bs,0 < b) : 0 ≤ realFactors t bs := by
  induction bs with
  | nil => simp [realFactors]
  | cons b bs ih =>
    have hb : (1:ℝ) ≤ b := by exact_mod_cast h b (by simp)
    have hr : (b:ℝ)^(-t) ≤ 1 := by simpa using rpow_le_rpow_of_nonpos one_pos hb (neg_nonpos.mpr ht.le)
    exact mul_nonneg (sub_nonneg.mpr hr) (ih (fun k hk => h k (by simp [hk])))

private theorem prod_grid_lower {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {cs as_ : List ℕ}
    (h : List.Forall₂ (fun c a : ℕ => 0 < a ∧ 2^c ≤ a^K) cs as_) :
    (cs.map (fun c => 1-grid t K^c)).prod ≤ realFactors t as_ := by
  induction h with
  | nil => simp [realFactors]
  | @cons c a cs as_ hp h ih =>
    have hz := grid_mem ht hK
    apply mul_le_mul (grid_lower ht hp.1 hK hp.2) ih
    · exact List.prod_nonneg fun _ hm => by
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
        exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)
    · have ha : (1:ℝ) ≤ a := by exact_mod_cast hp.1
      exact sub_nonneg.mpr (by simpa using rpow_le_rpow_of_nonpos one_pos ha (neg_nonpos.mpr ht.le))

private theorem left_positive {K : ℕ} {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    ∀ b∈bs,0 < b := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hp.1
    · exact ih b hb

private theorem prod_grid_upper {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    realFactors t bs ≤ (ds.map (fun d => 1-grid t K^d)).prod := by
  induction h with
  | nil => simp [realFactors]
  | @cons b d bs ds hp h ih =>
    apply mul_le_mul (grid_upper ht hp.1 hK hp.2) ih
    · exact realFactors_nonneg ht bs (left_positive h)
    · have hz := grid_mem ht hK
      exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)

theorem exceptional_comparison {a b c d : List ℕ} {K : ℕ} (hK : 0 < K)
    (hl : List.Forall₂ (fun v p : ℕ => 0 < p ∧ 2^v ≤ p^K) c a)
    (hu : List.Forall₂ (fun p v : ℕ => 0 < p ∧ p^K ≤ 2^v) b d)
    {r : ℕ} (h : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true)
    {t : ℝ} (ht : 0 < t) : realFactors t b < realFactors t a := by
  have hz := grid_mem ht hK
  exact (prod_grid_upper ht hK hu).trans_lt ((compare_polynomial hz.1 hz.2 c d r h).trans_le
    (prod_grid_lower ht hK hl))

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

abbrev Signature := List (ℕ × ℕ × ℕ)

def number (left : Bool) : Signature → ℕ
  | [] => 1
  | (p,a,b)::xs => p^(if left then a else b)*number left xs

def thresholds (left : Bool) : Signature → List ℕ
  | [] => []
  | (p,a,b)::xs =>
    if a=b then thresholds left xs else p^((if left then a else b)+1)::thresholds left xs

def factorChecks : Signature → Bool
  | [] => true
  | (p,_,_)::xs =>
    decide (p.Prime ∧ number true xs % p ≠ 0 ∧ number false xs % p ≠ 0) && factorChecks xs

private theorem primeFactor_ratio {p : ℕ} (hp : p.Prime) (a b : ℕ) {t : ℝ} :
    geom ((p:ℝ)^(-t)) a*(1-((p^(b+1):ℕ):ℝ)^(-t)) =
    geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)) := by
  let z := (p:ℝ)^(-t)
  have hz : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [Nat.cast_pow,← transpose_rpow hz]
  change geom z a*(1-z^(b+1))=geom z b*(1-z^(a+1))
  rw [← geom_sum_mul_neg z (a+1),← geom_sum_mul_neg z (b+1)]
  unfold geom
  ring

theorem signature_identity (xs : Signature) (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number true xs)*realFactors t (thresholds false xs) =
    sigmaR (-t) (number false xs)*realFactors t (thresholds true xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hna,hnb⟩,hr⟩ := h
    have hc (v : ℕ) (hv : v%p≠0) : p.Coprime v :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hv (Nat.mod_eq_zero_of_dvd hd))
    simp only [number,Bool.false_eq_true,if_true,if_false]
    rw [sigma_mul _ ((hc _ hna).pow_left a),sigma_mul _ ((hc _ hnb).pow_left b),sigma_prime _ hp,sigma_prime _ hp]
    by_cases he : a=b
    · subst a
      simp only [thresholds,if_true]
      simpa only [mul_assoc] using congrArg (fun v => geom ((p:ℝ)^(-t)) b*v) (ih hr)
    · simp only [thresholds,if_neg he,if_true,Bool.false_eq_true,if_false]
      have hxy := primeFactor_ratio (t:=t) hp a b
      change _ * ((1-((p^(b+1):ℕ):ℝ)^(-t))*realFactors t (thresholds false xs)) =
        _ * ((1-((p^(a+1):ℕ):ℝ)^(-t))*realFactors t (thresholds true xs))
      linear_combination
        (sigmaR (-t) (number true xs)*realFactors t (thresholds false xs))*hxy +
        (geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)))*(ih hr)

private theorem threshold_pos (xs : Signature) (h : factorChecks xs=true) (side : Bool) :
    ∀ k∈thresholds side xs,1 < k := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : a=b
    · simpa [thresholds,he] using ih h.2
    · simp only [thresholds,if_neg he]
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact Nat.one_lt_pow (by omega) h.1.1.one_lt
      · exact ih h.2 k hk

theorem signature_compare {xs : Signature} (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t)
    (hlt : realFactors t (thresholds false xs) < realFactors t (thresholds true xs)) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  have hb : 0 < realFactors t (thresholds false xs) := by
    unfold realFactors
    apply List.prod_pos
    exact (fun x hx => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      exact sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast threshold_pos xs h false k hk) (neg_neg_of_pos ht)))
  have hn : 0 < number false xs := by
    clear hlt hb
    induction xs with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨p,a,b⟩ := x
      simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.mul_pos (pow_pos h.1.1.pos _) (ih h.2)
  have hsig : 0 < sigmaR (-t) (number false xs) :=
    Finset.sum_pos' (fun d _ => rpow_nonneg (by positivity) _)
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,by simp⟩
  apply lt_of_mul_lt_mul_right (a:=realFactors t (thresholds false xs)) _ hb.le
  rw [signature_identity xs h ht]
  exact mul_lt_mul_of_pos_left hlt hsig

theorem sortedFactors (t : ℝ) (xs : List ℕ) :
    realFactors t (List.insertionSort (· ≤ ·) xs)=realFactors t xs := by
  unfold realFactors
  exact ((List.perm_insertionSort (· ≤ ·) xs).map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod_eq

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def pairChecks (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::as_,b::bs => f a b && pairChecks f as_ bs
  | _,_ => false

theorem pairChecks_sound {f : ℕ → ℕ → Prop} [DecidableRel f] (as_ bs : List ℕ)
    (h : pairChecks (fun a b => decide (f a b)) as_ bs=true) : List.Forall₂ f as_ bs := by
  induction as_ generalizing bs with
  | nil => cases bs <;> simp_all [pairChecks]
  | cons a as_ ih =>
    cases bs with
    | nil => simp [pairChecks] at h
    | cons b bs =>
      simp only [pairChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons h.1 (ih _ h.2)

theorem exceptionalSignature (xs : Signature) (c d : List ℕ) (K r : ℕ) (hK : 0 < K)
    (h : factorChecks xs=true)
    (hl : pairChecks (fun v p => decide (0 < p ∧ 2^v ≤ p^K)) c (List.insertionSort (· ≤ ·) (thresholds true xs))=true)
    (hu : pairChecks (fun p v => decide (0 < p ∧ p^K ≤ 2^v)) (List.insertionSort (· ≤ ·) (thresholds false xs)) d=true)
    (hp : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  apply signature_compare h ht
  rw [← sortedFactors t (thresholds false xs),← sortedFactors t (thresholds true xs)]
  exact exceptional_comparison hK (pairChecks_sound _ _ hl) (pairChecks_sound _ _ hu) hp ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

open OMA.S_oeis_a095849

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair0 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 720 < sigmaR (-t) 840 :=
  exceptionalSignature [(2,3,4),(3,1,2),(5,1,1),(7,1,0)] [19, 24, 33] [17, 29, 30] 6 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair1 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 36756720 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [23, 25, 40] [21, 30, 35] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair2 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,5),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [19, 20, 32] [17, 24, 26] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair3 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 43243200 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,6),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [38, 40, 65] [33, 51, 56] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair4 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 551350800 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 50, 67] [34, 56, 64] 8 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair5 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 367567200 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 40, 67] [34, 48, 56] 8 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair6 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2205403200 < sigmaR (-t) 2327925600 :=
  exceptionalSignature [(2,5,6),(3,2,4),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [38, 48, 67] [34, 56, 64] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair7 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 73329656400 < sigmaR (-t) 80313433200 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair8 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 146659312800 < sigmaR (-t) 160626866400 :=
  exceptionalSignature [(2,5,5),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair9 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 293318625600 < sigmaR (-t) 321253732800 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair10 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 586637251200 < sigmaR (-t) 642507465600 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair11 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 963761198400 < sigmaR (-t) 1124388064800 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair12 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1927522396800 < sigmaR (-t) 2248776129600 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair13 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6746328388800 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair14 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8995104518400 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair15 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 18632716502400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair16 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 27949074753600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair17 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 27949074753600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair18 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair19 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair20 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 55898149507200 < sigmaR (-t) 65214507758400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair21 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 195643523275200 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair22 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 130429015516800 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair23 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 279490747536000 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair24 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260858031033600 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair25 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 489108808188000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,5),(3,3,4),(5,2,3),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [50, 57, 62, 72, 89] [45, 54, 72, 76, 84] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair26 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair27 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 558981495072000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair28 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair29 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair30 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 866421317361600 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair31 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 978217616376000 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [90, 95, 104, 148] [75, 105, 119, 140] 15 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair32 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair33 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair34 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1732842634723200 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair35 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1956435232752000 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair36 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3912870465504000 < sigmaR (-t) 4043299481020800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair37 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 64115177484758400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair38 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 60649492215312000 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 63, 93] [47, 72, 72, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair39 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 72779390658374400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 63, 93] [47, 81, 86] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair40 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 121298984430624000 < sigmaR (-t) 149602080797769600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 72, 93] [47, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair41 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2628722276875094400 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair42 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2244031211966544000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [63, 69, 70, 107] [54, 80, 80, 93] 10 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair43 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2692837454359852800 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair44 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2992041615955392000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair45 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4488062423933088000 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [57, 62, 72, 96] [49, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair46 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 5385674908719705600 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [31, 40, 53] [27, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair47 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6732093635899632000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [34, 35, 39, 53] [27, 40, 47, 48] 5 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair48 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8976124847866176000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair49 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 113035057905629059200 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair50 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 92005279690628304000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [57, 62, 63, 97] [49, 72, 72, 84] 9 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair51 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 74053029994895952000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [31, 34, 34, 35, 53, 54] [27, 28, 40, 47, 48, 52] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair52 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 61336853127085536000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair53 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 110406335628753964800 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair54 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 122673706254171072000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair55 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 98737373326527936000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,4),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [38, 41, 41, 42, 64, 65] [33, 33, 48, 56, 60, 63] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair56 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [38, 41, 48, 65] [33, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair57 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 220812671257507929600 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [25, 32, 43] [22, 39, 40] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair58 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 276015839071884912000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 47, 65] [33, 48, 56, 58] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair59 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair60 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 368021118762513216000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair61 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11868681080091051216000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 35, 39, 55] [28, 40, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair62 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17407398917466875116800 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair63 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 7912454053394034144000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [20, 21, 33] [17, 27, 28] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair64 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15824908106788068288000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair65 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 23737362160182102432000 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 39, 40, 55] [28, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair66 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 34814797834933750233600 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 40, 55] [28, 50, 52] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair67 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 87036994587334375584000 < sigmaR (-t) 92971335127379901192000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair68 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 681789790934119275408000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,3),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 55, 56, 63, 91] [46, 51, 64, 75, 84] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair69 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 557828010764279407152000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 63, 91] [46, 64, 75, 77] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair70 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 818147749120943130489600 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair71 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 371885340509519604768000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [27, 28, 45] [23, 36, 38] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair72 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 743770681019039209536000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 63, 103] [52, 84, 90] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair73 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 522221967524006253504000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0),(53,1,0)] [34, 34, 35, 39, 55, 57] [28, 29, 47, 48, 50, 52] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair74 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1115656021528558814304000 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 40, 57] [29, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair75 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1636295498241886260979200 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 40, 57] [29, 50, 52] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair76 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3068054059203536739336000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,6),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 62, 71, 81, 103] [52, 63, 84, 86, 94] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair77 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2231312043057117628608000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,9),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 45, 57] [29, 47, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair78 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4090738745604715652448000 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair79 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4908886494725658782937600 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [83, 84, 95, 111, 137] [69, 84, 115, 120, 125] 12 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair80 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 162606865137787447184808000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair81 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 281851899572164908453667200 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 81, 102, 129] [65, 77, 88, 115, 123] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair82 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 216809153517049929579744000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [69, 70, 117] [59, 90, 104] 10 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair83 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 159538811078583910445472000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0),(59,1,0)] [34, 35, 37, 39, 57, 58] [29, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair84 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260170984220459915495692800 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 87, 102, 129] [65, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair85 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 118259538282027234316224000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair86 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 289078871356066572772992000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [55, 56, 63, 94] [48, 51, 84, 88] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair87 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 236519076564054468632448000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [49, 55, 82] [42, 67, 77] 7 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair88 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 325213730275574894369616000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair89 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 563703799144329816907334400 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [62, 66, 72, 83, 105] [53, 63, 81, 94, 100] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair90 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 433618307034099859159488000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair91 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9593805043129459383903672000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair92 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 14797224727538657693817528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair93 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16629262074757729598766364800 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 111, 139, 177] [89, 105, 120, 156, 167] 15 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair94 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12683335480747420880415024000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 40, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair95 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12791740057505945845204896000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 177] [89, 135, 156] 15 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair96 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8455556987164947253610016000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair97 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13658976671574145563523872000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,6),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [41, 42, 47, 50, 70, 71] [36, 36, 54, 63, 67, 68] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair98 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16280396436825749257533504000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,3,3),(7,2,3),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [21, 25, 35] [18, 30, 34] 3 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair99 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15350088069007135014245875200 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [76, 77, 87, 102, 130] [66, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair100 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6977312758639606824657216000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair101 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [124, 126, 133, 142, 211, 213] [106, 107, 172, 180, 187, 200] 18 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair102 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9105984447716097042349248000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 31, 33, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair103 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17055653410007927793606528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 49, 55, 83] [42, 45, 73, 77] 7 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair104 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11274075982886596338146688000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 29, 47, 47] [24, 24, 42, 44, 45] 4 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair105 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13954625517279213649314432000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [35, 39, 59] [30, 48, 55] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair106 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 19187610086258918767807344000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair107 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 29594449455077315387635056000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair108 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33258524149515459197532729600 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 51, 56, 65, 83] [42, 49, 63, 73, 78] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair109 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25366670961494841760830048000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 37, 39, 40, 58, 59] [30, 30, 45, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair110 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25583480115011891690409792000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair111 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 29, 31, 32, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair112 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 30700176138014270028491750400 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 55, 56, 65, 83] [42, 49, 67, 73, 77] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exceptionalPair113 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33822227948659789014440064000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [62, 66, 71, 72, 105, 106] [53, 54, 86, 94, 99, 100] 9 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ht
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

structure Atom where
  prime : ℕ
  exponent : ℕ
  low : ℕ
  high : ℕ

noncomputable def scale : ℝ := 4096/log 2

theorem scale_pos : 0 < scale := div_pos (by norm_num) (log_pos (by norm_num))

def Atom.valid (v : Atom) : Bool := decide (1 < v.prime ∧ 2^v.low ≤ v.prime^4096 ∧ v.prime^4096 ≤ 2^v.high)

def Atom.limit (v : Atom) := v.prime^(v.exponent+1)
def Atom.lower (v : Atom) := v.low*(v.exponent+1)
def Atom.upper (v : Atom) := v.high*(v.exponent+1)
noncomputable def Atom.value (v : Atom) : ℝ := scale*((v.exponent:ℝ)+1)*log v.prime

theorem Atom.positive {v : Atom} (h : v.valid=true) : 0 < v.value :=
  mul_pos (mul_pos scale_pos (by positivity)) (log_pos (by exact_mod_cast (of_decide_eq_true h).1))

theorem Atom.bounds {v : Atom} (h : v.valid=true) : (v.lower:ℝ) ≤ v.value ∧ v.value ≤ v.upper := by
  obtain ⟨hp,hl,hu⟩ := of_decide_eq_true h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp' : 0 < (v.prime:ℝ) := by exact_mod_cast zero_lt_one.trans hp
  have h₁ := log_le_log (by positivity : 0 < (2:ℝ)^v.low) (by exact_mod_cast hl : (2:ℝ)^v.low ≤ (v.prime:ℝ)^4096)
  have h₂ := log_le_log (pow_pos hp' 4096) (by exact_mod_cast hu : (v.prime:ℝ)^4096 ≤ (2:ℝ)^v.high)
  rw [log_pow,log_pow] at h₁ h₂
  push_cast at h₁ h₂
  have hl' : (v.low:ℝ) ≤ 4096*log v.prime/log 2 := (le_div_iff₀ h2).mpr h₁
  have hu' : 4096*log v.prime/log 2 ≤ (v.high:ℝ) := (div_le_iff₀ h2).mpr h₂
  have he : 0 ≤ (v.exponent:ℝ)+1 := by positivity
  have hv : v.value=(4096*log v.prime/log 2)*((v.exponent:ℝ)+1) := by unfold Atom.value scale; ring
  rw [hv]
  unfold Atom.lower Atom.upper
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right hl' he,mul_le_mul_of_nonneg_right hu' he⟩

theorem Atom.log_value {v : Atom} (h : v.valid=true) : log v.value=entry v.prime v.exponent+log scale := by
  obtain ⟨hp,_,_⟩ := of_decide_eq_true h
  have hlog := log_pos (by exact_mod_cast hp : 1 < (v.prime:ℝ))
  rw [Atom.value,mul_assoc,log_mul scale_pos.ne' (mul_pos (by positivity) hlog).ne',entry,add_comm]

def coeffProduct (xs : List Atom) := (xs.map (fun a => a.exponent+1)).prod
def primesSorted (xs : List Atom) := List.insertionSort (· ≤ ·) (xs.map Atom.prime)

private theorem prime_product (xs : List Atom) :
    (xs.map Atom.value).prod =
    (coeffProduct xs : ℝ)*((primesSorted xs).map (fun p : ℕ => scale*log p)).prod := by
  have perm := ((List.perm_insertionSort (· ≤ ·) (xs.map Atom.prime)).map
    (fun p : ℕ => scale*log p)).prod_eq
  unfold primesSorted
  rw [perm,List.map_map]
  clear perm
  induction xs with
  | nil => simp [coeffProduct]
  | cons a xs ih =>
    simp only [coeffProduct,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]
    simp [Atom.value,Function.comp_def]
    ring

def prefixOK (strict : Bool) (xs ys : List Atom) : Bool :=
  let cmp := fun a b : ℕ => if strict then decide (b<a) else decide (b≤a)
  cmp (xs.map Atom.lower).prod (ys.map Atom.upper).prod ||
    (primesSorted xs == primesSorted ys && cmp (coeffProduct xs) (coeffProduct ys))

private theorem product_bounds (xs : List Atom) (h : ∀ a∈xs,a.valid=true) :
    ((xs.map Atom.lower).prod:ℝ) ≤ (xs.map Atom.value).prod ∧
    (xs.map Atom.value).prod ≤ ((xs.map Atom.upper).prod:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hh := x.bounds (h x (by simp))
    have hv := x.positive (h x (by simp))
    have htail : 0 ≤ (xs.map Atom.value).prod := ht.1.trans' (by positivity)
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
    exact ⟨mul_le_mul hh.1 ht.1 (by positivity) hv.le,mul_le_mul hh.2 ht.2 htail (by positivity)⟩

theorem prefixOK_sound {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (strict : Bool) (h : prefixOK strict xs ys=true) :
    if strict then (ys.map Atom.value).prod < (xs.map Atom.value).prod
    else (ys.map Atom.value).prod ≤ (xs.map Atom.value).prod := by
  have pos : 0 < ((primesSorted xs).map (fun p : ℕ => scale*log p)).prod := by
    apply List.prod_pos
    intro x hx'
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((List.perm_insertionSort _ _).mem_iff.mp hp)
    exact mul_pos scale_pos (log_pos (by exact_mod_cast (of_decide_eq_true (hx v hv)).1))
  have ha := (product_bounds xs hx).1
  have hb := (product_bounds ys hy).2
  cases strict <;>
    simp only [prefixOK,Bool.false_eq_true,if_false,if_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h ⊢
  · rcases h with h|⟨he,h⟩
    · exact hb.trans ((by exact_mod_cast h : ((_ : ℕ):ℝ) ≤ ((_ : ℕ):ℝ)).trans ha)
    · rw [prime_product xs,prime_product ys,← he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos.le
  · rcases h with h|⟨he,h⟩
    · exact hb.trans_lt ((by exact_mod_cast h : ((_ : ℕ):ℝ) < ((_ : ℕ):ℝ)).trans_le ha)
    · rw [prime_product xs,prime_product ys,← he]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) pos

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

noncomputable def Atom.point (a : Atom) := entry a.prime a.exponent

private theorem sum_logValues (xs : List Atom) (h : ∀ a∈xs,a.valid=true) :
    log (xs.map Atom.value).prod = (xs.map Atom.point).sum + xs.length*log scale := by
  induction xs with
  | nil => simp
  | cons a as_ ih =>
    have ha := h a (by simp)
    have ht : ∀ b∈as_,b.valid=true := fun b hb => h b (by simp [hb])
    have hprod : 0 < (as_.map Atom.value).prod := List.prod_pos fun x hx => by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact b.positive (ht b hb)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      Real.log_mul (a.positive ha).ne' hprod.ne',a.log_value ha,ih ht,Atom.point]
    ring

theorem pointSums {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (he : xs.length=ys.length) (s : Bool) (h : prefixOK s xs ys=true) :
    if s then (ys.map Atom.point).sum < (xs.map Atom.point).sum
    else (ys.map Atom.point).sum ≤ (xs.map Atom.point).sum := by
  have hh := prefixOK_sound hx hy s h
  have hpos : 0 < (ys.map Atom.value).prod := List.prod_pos fun v hv => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact a.positive (hy a ha)
  cases s with
  | false =>
    have hl := log_le_log hpos hh
    rwa [sum_logValues _ hy,sum_logValues _ hx,he,add_le_add_iff_right] at hl
  | true =>
    have hl := log_lt_log hpos hh
    rwa [sum_logValues _ hy,sum_logValues _ hx,he,add_lt_add_iff_right] at hl

def finalAtom : Atom := ⟨2,256,4096,4096⟩

private theorem final_valid : finalAtom.valid=true := by decide +kernel

private theorem get_valid (xs : List Atom) (h : ∀ a∈xs,a.valid=true) (i : ℕ) :
    (xs.getD i finalAtom).valid=true := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact final_valid

private theorem take_sum {α : Type} (xs : List α) (d : α) (f : α → ℝ) (i : ℕ) (hi : i ≤ xs.length) :
    ((xs.take i).map f).sum = ∑ j∈Finset.range i,f (xs.getD j d) := by
  induction xs generalizing i with
  | nil =>
    have hz : i=0 := by simpa using hi
    subst i
    simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h : i ≤ xs.length := by simpa using hi
      rw [Finset.sum_range_succ']
      simp [add_comm]
      simpa using ih i h

def prefixChecks (xs ys : List Atom) : Bool :=
  decide (xs.length=ys.length) &&
  (List.range xs.length).all (fun k => decide ((xs.getD k finalAtom).limit ≤ (xs.getD (k+1) finalAtom).limit)) &&
  (List.range (xs.length+1)).all (fun k => prefixOK false (xs.take k) (ys.take k)) &&
  prefixOK true xs ys

theorem prefixChecks_sound {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (hc : prefixChecks xs ys=true) {t : ℝ} (ht : 0 < t) :
    (ys.map (fun a => g t a.point)).sum < (xs.map (fun a => g t a.point)).sum := by
  simp only [prefixChecks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨he,hord⟩,hweak⟩,hstrict⟩ := hc
  let x (i : ℕ) := (xs.getD i finalAtom).point
  let y (i : ℕ) := (ys.getD i finalAtom).point
  have sorted (i : ℕ) (hi : i < xs.length) : x i ≤ x (i+1) := by
    have h1 := (of_decide_eq_true (get_valid xs hx i)).1
    have h2 := (of_decide_eq_true (get_valid xs hx (i+1))).1
    change entry _ _ ≤ entry _ _
    rw [entry_eq h1,entry_eq h2]
    have ha : (1:ℝ) < ((xs.getD i finalAtom).prime:ℝ)^((xs.getD i finalAtom).exponent+1) :=
      one_lt_pow₀ (by exact_mod_cast h1) (by omega)
    exact log_le_log (log_pos ha) (log_le_log (zero_lt_one.trans ha) (by exact_mod_cast hord i hi))
  have weak (i : ℕ) (hi : i ≤ xs.length) : 0 ≤ ∑ j∈Finset.range i,(x j-y j) := by
    have ht' := pointSums (xs:=(xs.take i)) (ys:=(ys.take i))
      (fun a ha => hx a (List.mem_of_mem_take ha)) (fun a ha => hy a (List.mem_of_mem_take ha))
      (by simp [he]) false (hweak i (by omega))
    change ((ys.take i).map Atom.point).sum ≤ ((xs.take i).map Atom.point).sum at ht'
    rw [take_sum _ finalAtom _ i hi,take_sum _ finalAtom _ i (he ▸ hi)] at ht'
    exact (by simpa only [Finset.sum_sub_distrib,sub_nonneg,x,y] using ht')
  have strict := pointSums hx hy he true hstrict
  change (ys.map Atom.point).sum < (xs.map Atom.point).sum at strict
  have ly (f : Atom → ℝ) : (ys.map f).sum=∑ j∈Finset.range xs.length,f (ys.getD j finalAtom) := by
    simpa [he] using take_sum ys finalAtom f xs.length he.le
  have lx (f : Atom → ℝ) : (xs.map f).sum=∑ j∈Finset.range xs.length,f (xs.getD j finalAtom) := by
    simpa using take_sum xs finalAtom f xs.length le_rfl
  rw [ly,lx] at strict
  rw [ly,lx]
  apply prefix_dominates ht x y _ sorted weak
  simpa only [x,y,Finset.sum_sub_distrib,sub_pos] using strict

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

private theorem log_thresholds (t : ℝ) (ht : 0 < t) (xs : List Atom) (hx : ∀ a∈xs,a.valid=true) :
    0 < realFactors t (xs.map Atom.limit) ∧
    log (realFactors t (xs.map Atom.limit))=(xs.map (fun a => g t a.point)).sum := by
  induction xs with
  | nil => simp [realFactors]
  | cons a xs ih =>
    have hp := (of_decide_eq_true (hx a (by simp))).1
    have ha : 1 < a.limit := Nat.one_lt_pow (by omega) hp
    have hv := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast ha : 1 < (a.limit:ℝ)) (neg_neg_of_pos ht))
    have ha' : 0 < (a.prime:ℝ) := by exact_mod_cast zero_lt_one.trans hp
    obtain ⟨hpos,hs⟩ := ih (fun b hb => hx b (by simp [hb]))
    change 0 < (1-(a.limit:ℝ)^(-t))*realFactors t (xs.map Atom.limit) ∧ _
    refine ⟨mul_pos hv hpos,?_⟩
    change log ((1-(a.limit:ℝ)^(-t))*realFactors t (xs.map Atom.limit)) = g t a.point+_
    rw [log_mul hv.ne' hpos.ne',hs,Atom.point,g_entry hp,Atom.limit,Nat.cast_pow,← transpose_rpow ha']
    rfl

theorem ordinary_factors {xs ys : List Atom} (hx : ∀ a∈xs,a.valid=true) (hy : ∀ a∈ys,a.valid=true)
    (hc : prefixChecks xs ys=true) {t : ℝ} (ht : 0 < t) :
    realFactors t (ys.map Atom.limit) < realFactors t (xs.map Atom.limit) := by
  obtain ⟨h1,h2⟩ := log_thresholds t ht xs hx
  obtain ⟨h3,h4⟩ := log_thresholds t ht ys hy
  apply (Real.log_lt_log_iff h3 h1).mp
  rw [h2,h4]
  exact prefixChecks_sound hx hy hc ht

def atomsOf (logs : ℕ → ℕ × ℕ) (side : Bool) : Signature → List Atom
  | [] => []
  | (p,a,b)::rest =>
    if a=b then atomsOf logs side rest
    else ⟨p,if side then a else b,(logs p).1,(logs p).2⟩ :: atomsOf logs side rest

theorem limits_atomsOf (logs : ℕ → ℕ × ℕ) (side : Bool) (xs : Signature) :
    (atomsOf logs side xs).map Atom.limit=thresholds side xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    by_cases he : a=b <;> simp [atomsOf,thresholds,he,Atom.limit,ih]

def orderAtoms (xs : List Atom) := List.insertionSort (fun a b : Atom => a.limit ≤ b.limit) xs

theorem ordinarySignature (xs : Signature) (logs : ℕ → ℕ × ℕ) (h : factorChecks xs=true)
    (hx : ∀ side a,a∈atomsOf logs side xs → a.valid=true)
    (hc : prefixChecks (orderAtoms (atomsOf logs true xs)) (orderAtoms (atomsOf logs false xs))=true)
    {t : ℝ} (ht : 0 < t) : sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  have perm (side : Bool) : (orderAtoms (atomsOf logs side xs)).Perm (atomsOf logs side xs) :=
    List.perm_insertionSort _ _
  have hv (side : Bool) : ∀ a∈orderAtoms (atomsOf logs side xs),a.valid=true :=
    fun a ha => hx side a ((perm side).mem_iff.mp ha)
  have he (side : Bool) : realFactors t ((orderAtoms (atomsOf logs side xs)).map Atom.limit) =
      realFactors t (thresholds side xs) := by
    rw [← limits_atomsOf logs side xs]
    unfold realFactors
    exact (((perm side).map Atom.limit).map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod_eq
  apply signature_compare h ht
  rw [← he true,← he false]
  exact ordinary_factors (hv _) (hv _) hc ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def basis : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

theorem primes_complete {m : ℕ} (hm : 0 < m) (hmax : m ≤ 35468006523084668025340848000)
    (hc : Canonical m) : m.primeFactors ⊆ basis.toFinset := by
  intro q hq
  by_contra hnot
  have hsmall : (List.range 74).all (fun p => decide (p.Prime → p∈basis))=true := by decide +kernel
  have hqmax : 73 < q := by
    by_contra! h
    apply hnot
    exact List.mem_toFinset.mpr ((of_decide_eq_true (List.all_eq_true.mp hsmall q (List.mem_range.mpr (by omega))))
      (Nat.prime_of_mem_primeFactors hq))
  have hbase : basis.all (fun p => decide (p.Prime ∧ p≤73))=true := by decide +kernel
  have hpr {p : ℕ} (hp : p∈basis.toFinset) : p.Prime ∧ p≤73 :=
    of_decide_eq_true (List.all_eq_true.mp hbase p (List.mem_toFinset.mp hp))
  have heq := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hdvd : (∏ p∈basis.toFinset,p) ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hpr hp).1.prime
    · intro p hp
      apply ((hpr hp).1.dvd_iff_one_le_factorization hm.ne').mpr
      exact heq.trans_le (hc p q (hpr hp).1 (Nat.prime_of_mem_primeFactors hq) ((hpr hp).2.trans_lt hqmax))
  have hnum : (∏ p∈basis.toFinset,p) = 40729680599249024150621323470 := by decide +kernel
  rw [hnum] at hdvd
  have := Nat.le_of_dvd hm hdvd
  omega

def cost (rows : List ℕ) (e : ℕ → ℕ) := (rows.map (fun p => p^(e p))).prod

theorem cost_basis {m : ℕ} (hm : 0 < m) (hmax : m ≤ 35468006523084668025340848000) (hc : Canonical m) :
    cost basis m.factorization=m := by
  have hs := primes_complete hm hmax hc
  have hd : basis.Nodup := by decide +kernel
  rw [cost,← List.prod_toFinset _ hd]
  refine Eq.trans (Finset.prod_subset hs (fun p hp hnot => ?_)).symm (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have he : m.factorization p=0 := by
    apply not_ne_iff.mp
    intro h
    exact hnot (Finsupp.mem_support_iff.mpr h)
  simp [he]

theorem divisor_monotone {a b : ℕ} (hb : 0 < b) (hd : a ∣ b) (k : ℝ) :
    sigmaR k a ≤ sigmaR k b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hx).trans hd,hb.ne'⟩)
  exact fun i _ _ => Real.rpow_nonneg (by positivity) _

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def primeLogs : ℕ → ℕ × ℕ
  | 2 => (4096,4096)
  | 3 => (6492,6493)
  | 5 => (9510,9511)
  | 7 => (11498,11499)
  | 11 => (14169,14170)
  | 13 => (15157,15158)
  | 17 => (16742,16743)
  | 19 => (17399,17400)
  | 23 => (18528,18529)
  | 29 => (19898,19899)
  | 31 => (20292,20293)
  | 37 => (21337,21338)
  | 41 => (21944,21945)
  | 43 => (22225,22226)
  | 47 => (22751,22752)
  | 53 => (23461,23462)
  | 59 => (24095,24096)
  | 61 => (24292,24293)
  | 67 => (24846,24847)
  | 71 => (25189,25190)
  | 73 => (25353,25354)
  | _ => (0,0)

private theorem certifiedLogs :
    basis.all (fun p => decide (1 < p ∧ 2^(primeLogs p).1 ≤ p^4096 ∧ p^4096 ≤ 2^(primeLogs p).2))=true := by decide +kernel

private theorem validLogs (xs : Signature) (h : ∀ r∈xs,r.1∈basis) (side : Bool) :
    ∀ a∈atomsOf primeLogs side xs,a.valid=true := by
  induction xs with
  | nil => simp [atomsOf]
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    have hb := h (p,a,b) (by simp)
    have hr := ih (fun r hm => h r (by simp [hm]))
    by_cases he : a=b
    · simpa [atomsOf,he] using hr
    · intro v hv
      rw [atomsOf,if_neg he] at hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact List.all_eq_true.mp certifiedLogs _ hb
      · exact hr v hv

def difficultPairs : List (ℕ × ℕ) := [(840,720),
(36756720,21621600),
(61261200,21621600),
(61261200,43243200),
(698377680,551350800),
(698377680,367567200),
(2327925600,2205403200),
(80313433200,73329656400),
(160626866400,146659312800),
(321253732800,293318625600),
(642507465600,586637251200),
(1124388064800,963761198400),
(2248776129600,1927522396800),
(9316358251200,6746328388800),
(9316358251200,8995104518400),
(18632716502400,13492656777600),
(27949074753600,26985313555200),
(32607253879200,27949074753600),
(32607253879200,13492656777600),
(32607253879200,26985313555200),
(65214507758400,55898149507200),
(288807105787200,195643523275200),
(288807105787200,130429015516800),
(288807105787200,279490747536000),
(288807105787200,260858031033600),
(577614211574400,489108808188000),
(577614211574400,391287046550400),
(577614211574400,558981495072000),
(866421317361600,391287046550400),
(866421317361600,782574093100800),
(1010824870255200,866421317361600),
(1010824870255200,978217616376000),
(1010824870255200,391287046550400),
(1010824870255200,782574093100800),
(2021649740510400,1732842634723200),
(2021649740510400,1956435232752000),
(4043299481020800,3912870465504000),
(74801040398884800,64115177484758400),
(74801040398884800,60649492215312000),
(74801040398884800,72779390658374400),
(149602080797769600,121298984430624000),
(3066842656354276800,2628722276875094400),
(3066842656354276800,2244031211966544000),
(3066842656354276800,2692837454359852800),
(3066842656354276800,2992041615955392000),
(6133685312708553600,4488062423933088000),
(6133685312708553600,5385674908719705600),
(9200527969062830400,6732093635899632000),
(9200527969062830400,8976124847866176000),
(131874234223233902400,113035057905629059200),
(131874234223233902400,92005279690628304000),
(131874234223233902400,74053029994895952000),
(131874234223233902400,61336853127085536000),
(131874234223233902400,110406335628753964800),
(131874234223233902400,122673706254171072000),
(131874234223233902400,98737373326527936000),
(263748468446467804800,184010559381256608000),
(263748468446467804800,220812671257507929600),
(395622702669701707200,276015839071884912000),
(395622702669701707200,184010559381256608000),
(395622702669701707200,368021118762513216000),
(18594267025475980238400,11868681080091051216000),
(18594267025475980238400,17407398917466875116800),
(18594267025475980238400,7912454053394034144000),
(18594267025475980238400,15824908106788068288000),
(37188534050951960476800,23737362160182102432000),
(37188534050951960476800,34814797834933750233600),
(92971335127379901192000,87036994587334375584000),
(985496152350226952635200,681789790934119275408000),
(985496152350226952635200,557828010764279407152000),
(985496152350226952635200,818147749120943130489600),
(985496152350226952635200,371885340509519604768000),
(985496152350226952635200,743770681019039209536000),
(985496152350226952635200,522221967524006253504000),
(1970992304700453905270400,1115656021528558814304000),
(1970992304700453905270400,1636295498241886260979200),
(3941984609400907810540800,3068054059203536739336000),
(3941984609400907810540800,2231312043057117628608000),
(4927480761751134763176000,4090738745604715652448000),
(4927480761751134763176000,4908886494725658782937600),
(290721364943316951027384000,162606865137787447184808000),
(290721364943316951027384000,281851899572164908453667200),
(290721364943316951027384000,216809153517049929579744000),
(290721364943316951027384000,159538811078583910445472000),
(290721364943316951027384000,260170984220459915495692800),
(290721364943316951027384000,118259538282027234316224000),
(290721364943316951027384000,289078871356066572772992000),
(290721364943316951027384000,236519076564054468632448000),
(581442729886633902054768000,325213730275574894369616000),
(581442729886633902054768000,563703799144329816907334400),
(581442729886633902054768000,433618307034099859159488000),
(17734003261542334012670424000,9593805043129459383903672000),
(17734003261542334012670424000,14797224727538657693817528000),
(17734003261542334012670424000,16629262074757729598766364800),
(17734003261542334012670424000,12683335480747420880415024000),
(17734003261542334012670424000,12791740057505945845204896000),
(17734003261542334012670424000,8455556987164947253610016000),
(17734003261542334012670424000,13658976671574145563523872000),
(17734003261542334012670424000,16280396436825749257533504000),
(17734003261542334012670424000,15350088069007135014245875200),
(17734003261542334012670424000,6977312758639606824657216000),
(17734003261542334012670424000,16911113974329894507220032000),
(17734003261542334012670424000,9105984447716097042349248000),
(17734003261542334012670424000,17055653410007927793606528000),
(17734003261542334012670424000,11274075982886596338146688000),
(17734003261542334012670424000,13954625517279213649314432000),
(35468006523084668025340848000,19187610086258918767807344000),
(35468006523084668025340848000,29594449455077315387635056000),
(35468006523084668025340848000,33258524149515459197532729600),
(35468006523084668025340848000,25366670961494841760830048000),
(35468006523084668025340848000,25583480115011891690409792000),
(35468006523084668025340848000,16911113974329894507220032000),
(35468006523084668025340848000,30700176138014270028491750400),
(35468006523084668025340848000,33822227948659789014440064000)]
private def comparisonList : List (ℕ × ℕ) → Prop
  | [] => True
  | (n,m)::xs => (∀ t : ℝ, 0 < t → sigmaR (-t) m < sigmaR (-t) n) ∧ comparisonList xs

set_option maxRecDepth 100000 in
private theorem verifiedDifficult : comparisonList difficultPairs :=
  ⟨exceptionalPair0,⟨exceptionalPair1,⟨exceptionalPair2,⟨exceptionalPair3,⟨exceptionalPair4,⟨exceptionalPair5,⟨exceptionalPair6,⟨exceptionalPair7,⟨exceptionalPair8,⟨exceptionalPair9,⟨exceptionalPair10,⟨exceptionalPair11,⟨exceptionalPair12,⟨exceptionalPair13,⟨exceptionalPair14,⟨exceptionalPair15,⟨exceptionalPair16,⟨exceptionalPair17,⟨exceptionalPair18,⟨exceptionalPair19,⟨exceptionalPair20,⟨exceptionalPair21,⟨exceptionalPair22,⟨exceptionalPair23,⟨exceptionalPair24,⟨exceptionalPair25,⟨exceptionalPair26,⟨exceptionalPair27,⟨exceptionalPair28,⟨exceptionalPair29,⟨exceptionalPair30,⟨exceptionalPair31,⟨exceptionalPair32,⟨exceptionalPair33,⟨exceptionalPair34,⟨exceptionalPair35,⟨exceptionalPair36,⟨exceptionalPair37,⟨exceptionalPair38,⟨exceptionalPair39,⟨exceptionalPair40,⟨exceptionalPair41,⟨exceptionalPair42,⟨exceptionalPair43,⟨exceptionalPair44,⟨exceptionalPair45,⟨exceptionalPair46,⟨exceptionalPair47,⟨exceptionalPair48,⟨exceptionalPair49,⟨exceptionalPair50,⟨exceptionalPair51,⟨exceptionalPair52,⟨exceptionalPair53,⟨exceptionalPair54,⟨exceptionalPair55,⟨exceptionalPair56,⟨exceptionalPair57,⟨exceptionalPair58,⟨exceptionalPair59,⟨exceptionalPair60,⟨exceptionalPair61,⟨exceptionalPair62,⟨exceptionalPair63,⟨exceptionalPair64,⟨exceptionalPair65,⟨exceptionalPair66,⟨exceptionalPair67,⟨exceptionalPair68,⟨exceptionalPair69,⟨exceptionalPair70,⟨exceptionalPair71,⟨exceptionalPair72,⟨exceptionalPair73,⟨exceptionalPair74,⟨exceptionalPair75,⟨exceptionalPair76,⟨exceptionalPair77,⟨exceptionalPair78,⟨exceptionalPair79,⟨exceptionalPair80,⟨exceptionalPair81,⟨exceptionalPair82,⟨exceptionalPair83,⟨exceptionalPair84,⟨exceptionalPair85,⟨exceptionalPair86,⟨exceptionalPair87,⟨exceptionalPair88,⟨exceptionalPair89,⟨exceptionalPair90,⟨exceptionalPair91,⟨exceptionalPair92,⟨exceptionalPair93,⟨exceptionalPair94,⟨exceptionalPair95,⟨exceptionalPair96,⟨exceptionalPair97,⟨exceptionalPair98,⟨exceptionalPair99,⟨exceptionalPair100,⟨exceptionalPair101,⟨exceptionalPair102,⟨exceptionalPair103,⟨exceptionalPair104,⟨exceptionalPair105,⟨exceptionalPair106,⟨exceptionalPair107,⟨exceptionalPair108,⟨exceptionalPair109,⟨exceptionalPair110,⟨exceptionalPair111,⟨exceptionalPair112,⟨exceptionalPair113,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem difficult_sound (xs : List (ℕ × ℕ)) (h : comparisonList xs) {n m : ℕ} (hm : (n,m)∈xs)
    {t : ℝ} (ht : 0 < t) : sigmaR (-t) m < sigmaR (-t) n := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rcases List.mem_cons.mp hm with he|he
    · cases he
      exact h.1 t ht
    · exact ih h.2 he

def verifyPair (xs : Signature) : Bool :=
  (factorChecks xs && xs.all (fun r => basis.contains r.1) &&
    prefixChecks (orderAtoms (atomsOf primeLogs true xs)) (orderAtoms (atomsOf primeLogs false xs))) ||
    difficultPairs.contains (number true xs,number false xs)

theorem verifyPair_sound (xs : Signature) (h : verifyPair xs=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  simp only [verifyPair,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  rcases h with ⟨⟨hf,hm⟩,hc⟩|he
  · exact ordinarySignature xs primeLogs hf (validLogs xs hm) hc ht
  · exact difficult_sound _ verifiedDifficult he ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

def firstProduct : ℕ → ℕ
  | 2 => 2
  | 3 => 6
  | 5 => 30
  | 7 => 210
  | 11 => 2310
  | 13 => 30030
  | 17 => 510510
  | 19 => 9699690
  | 23 => 223092870
  | 29 => 6469693230
  | 31 => 200560490130
  | 37 => 7420738134810
  | 41 => 304250263527210
  | 43 => 13082761331670030
  | 47 => 614889782588491410
  | 53 => 32589158477190044730
  | 59 => 1922760350154212639070
  | 61 => 117288381359406970983270
  | 67 => 7858321551080267055879090
  | 71 => 557940830126698960967415390
  | 73 => 40729680599249024150621323470
  | p => (basis.filter (fun q => q≤p)).prod

private theorem firstProduct_eq (p : ℕ) : firstProduct p=(basis.filter (fun q => q≤p)).prod := by
  unfold firstProduct
  split <;> rfl

theorem basis_prime {p : ℕ} (h : p∈basis) : p.Prime :=
  of_decide_eq_true (List.all_eq_true.mp (show basis.all (fun q => decide q.Prime)=true by decide +kernel) p h)

theorem firstProduct_ge {p : ℕ} (h : p∈basis) : 1 < firstProduct p :=
  of_decide_eq_true (List.all_eq_true.mp (show basis.all (fun q => decide (1 < firstProduct q))=true by decide +kernel) p h)

theorem cost_pos (f : ℕ → ℕ) : 0 < cost basis f := by
  apply List.prod_pos
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact pow_pos (basis_prime hp).pos _

theorem cost_le (ps : List ℕ) (f g : ℕ → ℕ) (hp : ∀ p∈ps,0 < p)
    (h : ∀ p∈ps,f p ≤ g p) : cost ps f ≤ cost ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (hp _ (by simp)) (h _ (by simp)))
      (ih (fun q hq => hp q (by simp [hq])) (fun q hq => h q (by simp [hq])))

theorem cost_dvd (ps : List ℕ) (f g : ℕ → ℕ) (h : ∀ p∈ps,f p ≤ g p) : cost ps f ∣ cost ps g := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (h _ (by simp))) (ih (fun q hq => h q (by simp [hq])))

theorem cost_eq (ps : List ℕ) (f g : ℕ → ℕ) (h : ∀ p∈ps,f p=g p) : cost ps f=cost ps g := by
  unfold cost
  congr 1
  exact List.map_congr_left (fun x hx => by rw [h x hx])

theorem cost_add (ps : List ℕ) (f g : ℕ → ℕ) :
    cost ps (fun p => f p+g p)=cost ps f*cost ps g := by
  induction ps with
  | nil => simp [cost]
  | cons p ps ih =>
    change p^(f p+g p)*cost ps (fun q => f q+g q)=(p^f p*cost ps f)*(p^g p*cost ps g)
    rw [ih,pow_add]; ring

theorem cost_first (ps : List ℕ) (p e : ℕ) :
    cost ps (fun q => if q≤p then e else 0)=(ps.filter (fun q => q≤p)).prod^e := by
  induction ps with
  | nil => simp [cost]
  | cons z ps ih =>
    change z^(if z≤p then e else 0)*cost ps _=_
    rw [ih]
    by_cases h : z≤p <;> simp [h,mul_pow]

def Desc (f : ℕ → ℕ) : Prop := ∀ p∈basis,∀ q∈basis,p≤q → f q ≤ f p

theorem residual_cap {b : ℕ → ℕ} (hb : Desc b) {p : ℕ} (hp : p∈basis) {slack : ℕ}
    (h : cost basis b ≤ slack) : b p ≤ Nat.log (firstProduct p) slack := by
  apply Nat.le_log_of_pow_le (firstProduct_ge hp)
  rw [firstProduct_eq,← cost_first]
  apply (cost_le basis _ b (fun q hq => (basis_prime hq).pos) _).trans h
  intro q hq
  split_ifs with he
  · exact hb q hq p hp he
  · exact Nat.zero_le _

theorem bump_cost (fix : ℕ → ℕ) (p : ℕ) :
    cost basis (fun q => fix q + if q≤p then 1 else 0)=cost basis fix * firstProduct p := by
  rw [cost_add,cost_first,pow_one,firstProduct_eq]

theorem residual_split (b : ℕ → ℕ) {p : ℕ} (hp : p∈basis) (hpos : 0 < b p) (hb : Desc b)
    (hzero : ∀ q∈basis,p < q → b q=0) :
    cost basis b = firstProduct p*cost basis (fun q => b q-1) := by
  rw [firstProduct_eq,← pow_one (basis.filter (fun q => q≤p)).prod,← cost_first,← cost_add]
  apply cost_eq
  intro q hq
  by_cases h : q≤p
  · have hv := hb q hq p hp h
    simp only [if_pos h]
    omega
  · simp [h,hzero q hq (by omega)]

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

inductive SearchTree where
  | leaf
  | fork (p : ℕ) (lo hi : SearchTree)

def boundExponent (top slack q : ℕ) := if q≤top then Nat.log (firstProduct q) slack else 0

def signatureFor (a f : ℕ → ℕ) : Signature := basis.map (fun p => (p,a p,f p))

private theorem num_map (ps : List ℕ) (a b : ℕ → ℕ) (side : Bool) :
    number side (ps.map fun p => (p,a p,b p)) = cost ps (if side then a else b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases side <;> simp [cost,number,ih]

def splitOK (top slack p : ℕ) : Bool := basis.contains p && decide (p ≤ top) &&
  basis.all (fun q => decide (p < q → q ≤ top → slack < firstProduct q))

def divisorCount (side : Bool) : Signature → ℕ
  | [] => 1
  | (_,a,b)::xs => ((if side then a else b)+1)*divisorCount side xs

private theorem count_eq (xs : Signature) (hc : factorChecks xs=true) (side : Bool) :
    (number side xs).divisors.card=divisorCount side xs := by
  induction xs with
  | nil => simp [number,divisorCount]
  | cons row xs ih =>
    obtain ⟨p,a,b⟩ := row
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,ha,hb⟩,hr⟩ := hc
    have hco (n : ℕ) (h : n%p≠0) : p.Coprime n := hp.coprime_iff_not_dvd.mpr (fun hd => h (Nat.mod_eq_zero_of_dvd hd))
    cases side with
    | false =>
      simp only [number,divisorCount,Bool.false_eq_true,if_false,(hco _ hb).pow_left b |>.card_divisors_mul]
      rw [ih hr]
      simp [Nat.divisors_prime_pow hp]
    | true =>
      simp only [number,divisorCount,if_true,(hco _ ha).pow_left a |>.card_divisors_mul]
      rw [ih hr]
      simp [Nat.divisors_prime_pow hp]

def zeroCheck (xs : Signature) := factorChecks xs && decide (divisorCount false xs < divisorCount true xs)

theorem zeroCheck_sound (xs : Signature) (h : zeroCheck xs=true) :
    sigmaR 0 (number false xs) < sigmaR 0 (number true xs) := by
  simp only [zeroCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa [sigmaR,count_eq _ h.1] using h.2

/-- One certificate proves strict comparison at zero and at every negative exponent. -/
def fullPair (xs : Signature) := zeroCheck xs && verifyPair xs

theorem fullPair_sound (xs : Signature) (h : fullPair xs=true) {t : ℝ} (ht : 0 ≤ t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  obtain ⟨hz,hr⟩ := Bool.and_eq_true_iff.mp h
  rcases ht.eq_or_lt with he|hp
  · subst t
    simpa using zeroCheck_sound xs hz
  · exact verifyPair_sound xs hr hp

private theorem coprime_number {p : ℕ} (ps : List ℕ) (a b : ℕ → ℕ) (side : Bool)
    (hc : ∀ q ∈ ps, p.Coprime q) :
    p.Coprime (number side (ps.map fun q => (q,a q,b q))) := by
  induction ps with
  | nil => simp [number]
  | cons q qs ih =>
    simp only [List.map_cons, number, Nat.coprime_mul_iff_right]
    exact ⟨(hc q (by simp)).pow_right _, ih (fun r hr => hc r (by simp [hr]))⟩

private theorem checks_of_distinct_primes (ps : List ℕ) (a b : ℕ → ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Pairwise Nat.Coprime) :
    factorChecks (ps.map fun q => (q,a q,b q)) = true := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    have pp := hp p (by simp)
    obtain ⟨hcop,hr⟩ := List.pairwise_cons.mp hd
    have hv (side : Bool) : number side (qs.map fun q => (q,a q,b q)) % p ≠ 0 := by
      intro hz
      exact pp.coprime_iff_not_dvd.mp (coprime_number qs a b side hcop) (Nat.dvd_of_mod_eq_zero hz)
    simp only [List.map_cons,factorChecks,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨pp,hv true,hv false⟩,ih (fun q hq => hp q (by simp [hq])) hr⟩

private theorem basisChecks (a b : ℕ → ℕ) : factorChecks (signatureFor a b) = true := by
  apply checks_of_distinct_primes
  · have h : basis.all (fun p => decide p.Prime) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · decide +kernel

/-- At a tree leaf the primes come from the fixed certified basis. -/
def canonicalPair (a b : ℕ → ℕ) :=
  let xs := signatureFor a b
  decide (divisorCount false xs < divisorCount true xs) &&
    (prefixChecks (orderAtoms (atomsOf primeLogs true xs)) (orderAtoms (atomsOf primeLogs false xs)) ||
      difficultPairs.contains (number true xs, number false xs))

theorem canonicalPair_sound {a b : ℕ → ℕ} (hc : canonicalPair a b = true) {t : ℝ} (ht : 0 ≤ t) :
    sigmaR (-t) (number false (signatureFor a b)) < sigmaR (-t) (number true (signatureFor a b)) := by
  have hb : (signatureFor a b).all (fun r => basis.contains r.1) = true := by
    simp [signatureFor,List.all_eq_true]
  apply fullPair_sound _ _ ht
  simpa only [canonicalPair,fullPair,zeroCheck,verifyPair,basisChecks,hb,Bool.true_and] using hc

def checkTree (n previous : ℕ) (a : ℕ → ℕ) : SearchTree → ℕ → ℕ → (ℕ → ℕ) → Bool
  | .leaf,top,m,f =>
    let high := fun q => f q+boundExponent top ((n-1)/m) q
    decide (cost basis high < previous) || canonicalPair a high
  | .fork p l r,top,m,f =>
    splitOK top ((n-1)/m) p && checkTree n previous a l (p-1) m f &&
      checkTree n previous a r p (m*firstProduct p) (fun q => f q+if q≤p then 1 else 0)

theorem checkTree_sound {n previous : ℕ} {a : ℕ → ℕ} (ha : cost basis a=n)
    (tree : SearchTree) {top m : ℕ} {f b : ℕ → ℕ} (hm : m=cost basis f)
    (hc : checkTree n previous a tree top m f=true) (hs : Desc b)
    (outside : ∀ q∈basis,top < q → b q=0) (hlt : m*cost basis b < n)
    {t : ℝ} (ht : 0 ≤ t) (hprev : ∀ v : ℕ,0 < v → v < previous → sigmaR (-t) v < sigmaR (-t) n) :
    sigmaR (-t) (m*cost basis b) < sigmaR (-t) n := by
  have hpos : 0 < m := hm ▸ cost_pos f
  have hsl : cost basis b ≤ (n-1)/m := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; omega)
  induction tree generalizing top m f b with
  | leaf =>
    let e := fun q => boundExponent top ((n-1)/m) q
    have hcap : ∀ q∈basis,b q ≤ e q := by
      intro q hq
      by_cases h : q≤top
      · simpa [e,boundExponent,h] using residual_cap hs hq hsl
      · simp [e,boundExponent,h,outside q hq (by omega)]
    have hd := cost_dvd basis b e hcap
    have hd' : m*cost basis b ∣ cost basis (fun q => f q+e q) := by
      rw [cost_add,← hm]
      exact Nat.mul_dvd_mul_left _ hd
    have hu := cost_pos (fun q => f q+e q)
    rcases Bool.or_eq_true_iff.mp hc with hsmall|hwin
    · exact hprev _ (Nat.mul_pos hpos (cost_pos b)) ((Nat.le_of_dvd hu hd').trans_lt (of_decide_eq_true hsmall))
    · have h := canonicalPair_sound hwin ht
      change sigmaR (-t) (number false (signatureFor a (fun q => f q+e q))) <
        sigmaR (-t) (number true (signatureFor a (fun q => f q+e q))) at h
      simp only [signatureFor,num_map,Bool.false_eq_true,if_false,if_true,ha] at h
      exact (divisor_monotone hu hd' (-t)).trans_lt h
  | fork p l r il ir =>
    simp only [checkTree,Bool.and_eq_true,splitOK,List.contains_iff_mem,decide_eq_true_eq,
      List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hp,hpt⟩,hnxt⟩,hl⟩,hr⟩ := hc
    have hz (q : ℕ) (hq : q∈basis) (h : p < q) : b q=0 := by
      by_cases hh : top < q
      · exact outside q hq hh
      · have hk := hnxt q hq h (by omega)
        have hx := residual_cap hs hq hsl
        have hy := Nat.log_of_lt hk
        omega
    by_cases hbp : b p=0
    · apply il hm hl hs _ hlt hpos hsl
      intro q hq hq'
      rcases eq_or_lt_of_le (show p ≤ q by omega) with rfl|hh
      · exact hbp
      · exact hz q hq hh
    · let b' := fun q => b q-1
      have split := residual_split b hp (Nat.pos_of_ne_zero hbp) hs hz
      have he : m*cost basis b=m*firstProduct p*cost basis b' := by rw [split,Nat.mul_assoc]
      rw [he]
      apply ir (by rw [bump_cost,← hm]) hr (fun j hj k hk h => Nat.sub_le_sub_right (hs j hj k hk h) 1)
        (fun q hq hh => by simp [hz q hq hh]) (he ▸ hlt)
      · exact Nat.mul_pos hpos (zero_lt_one.trans (firstProduct_ge hp))
      · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hpos (zero_lt_one.trans (firstProduct_ge hp)))).mpr
        rw [Nat.mul_comm]
        change m*firstProduct p*cost basis b' ≤ n-1
        omega

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def Nonpositive (n : ℕ) : Prop := ∀ t : ℝ,0 ≤ t → ∀ m : ℕ,0 < m → m < n → sigmaR (-t) m < sigmaR (-t) n

theorem one_nonpositive : Nonpositive 1 := fun _ _ _ _ _ => by omega

theorem tree_record {n previous : ℕ} (a : ℕ → ℕ) (tree : SearchTree)
    (ha : cost basis a=n) (hmax : n ≤ 35468006523084668025340848000)
    (h : checkTree n previous a tree 73 1 (fun _ => 0)=true) (prev : Nonpositive previous)
    (cross : ∀ t : ℝ,0 ≤ t → sigmaR (-t) previous < sigmaR (-t) n) : Nonpositive n := by
  intro t ht
  apply sufficient_canonical ht
  intro m hm hmn hc
  have he := cost_basis hm (hmn.le.trans hmax) hc
  have hs : Desc m.factorization := by
    intro p hp q hq hle
    rcases hle.eq_or_lt with rfl|hlt
    · rfl
    · exact hc p q (basis_prime hp) (basis_prime hq) hlt
  have htop : ∀ q∈basis,73 < q → m.factorization q=0 := by
    intro q hq hgt
    have hh : basis.all (fun p => decide (p≤73))=true := by decide +kernel
    exact False.elim (hgt.not_ge (of_decide_eq_true (List.all_eq_true.mp hh q hq)))
  have hh := checkTree_sound ha tree (m:=1) (f:=fun _ => 0) (by decide +kernel) h hs htop
    (by simpa only [one_mul,he] using hmn) ht (fun v hv hvp => (prev t ht v hv hvp).trans (cross t ht))
  simpa only [one_mul,he] using hh

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
/-- Each 31-bit word stores a splitting prime and two child indices.
The bounded decoder also defines a tree on unused indices. -/
private def nodeChunk : ℕ → ℕ
  | 0 => 0x101e1600603a1c070000280d801050000000a0020322c00c0603801800850010161600602a1c01c00428000098b0030120e00e0041400004058008078700e0010a000002140000305800805870030020a0020121c00c0102800003870010020a00000a1c0040102801000030000020a0020000c000000180000000
  | 1 => 0x3e03c1600007a1c038010281d8188700e0090e0000724400c0e0680301b8b0360310e01c0161c0000d088008198d006032160140621c0c0000280d8000500102e1a00605a2c02808438000158d00302a1600c0521c0a0000280d800850000261a00604a2c02007438000118d0010221600c0421c080000280700105
  | 2 => 0x5e260060ba4417016c68000048705a057160000b22c0381603803802050560540e0aa0621c000038381880005000052260020a24401814068240278b04e0310e09a0981c00000c380e0010500104a2200c0923412011c58000050b0460310e01c08a1c03c0042800821910030421a01406e2c000100880181f8d
  | 3 => 0x607e220fa0f6340001f0580082c0707a079160360e02c1e00c4383b818870000300e0020ea4c0181d088398390d000069160e20dc2c0001c05826837870200040a0da0621c1840c438008359300306a220d20cc340041a0380183385004000060ca0c62c0001905801804870620540e0c20c01c0000a0381400085
  | 4 => 0x770290e11e0601c004270b80304d9307309a2213212634000260680704b8b0960940e00012a1c000010281e80205092090160aa1222c1840a438478188708e0310e11a0601c00000038000459700308a260d21124422021468008438b0030860e00a008142101e458070418b0820810e0000401c080008280083f93
  | 5 => 0xbe0bb2600017a2c00c2f03802833850ba0b722000172340382e0580304a070b60b01a03616a342d02cc5800007870b20b10e0360401c03c00028578560b0ae08f1600015a2c00006c385580d8708e0300e0021525c0182a09853852910000a61601c10c1c29028468000518d00e0a2160100de1c280278582a84f8b
  | 6 => 0x3d0020a1ba1b2342b4370686606d8b0da0310e15a0401c360310586b8630b00008e160021aa74018350b85f069930d20cf220001a234038340582e04a070ce0c91a03619a3433032c58000308b0ca0310e0360381c32031058638630b0000771618a0621c2b40c03861800070c20300e11a0361c004300e80305f97
  | 7 => 0xfe1600c1fa1c02419c287d87b110000fa2201c1f2341343e0584107b8704c0010a1ea1de342b43d068798788b0000f2160360501c3c00c43856814070d80ee161da0001c30806c38000759f0030ea3a0d21d25c3a039098000738d0000e6160061ca1c02c19c287186f110000e2220001c234134380581f06f87
  | 8 => 0xe11e1a23a2382c000070388d88d0700e03d0e212002144603bc683b8830d0001163e00622a741cc450b889887930001121a01c2222c01844038048020510e1082200021a4406c43068268858b03b10a0e212004140a000828838778d0ad1061a1e620a2c31415038000819f0031023a0e62025c4003f0980007f8d
  | 9 => 0x8d0000e00027a7c0184f0e85f09d9713a136260002723400c4e0589b8880700000b0e26a25e440004d088070998d11d132162622601c06c0f438300000512e12c1a18e25a3431c41458958948b12a08f1600018a2c4a00003861000070001263e00624a741cc490b891890930001221a0061fc2c480464880008f91
  | 10 => 0xe15e3e0d22ba74570560b8000ad8d00115a1600e2b21c1a019c28ab8a893000156220362aa34134550581f0a9871520020a0380081454052888000a79105514e1a29a2982c0002c858a582a070551090e29228a3431c52068950a38b1460310e15a0621c51050458950a18b1420300e15a0361c500000389f80007
  | 11 => 0x17e141162fa1562c23430858000bda500317a3e0e62f2745e05ccb8000bb8d0031761600c2ea1c0245d028338000317216c260002e2440385c068268b78b16e16d0e01c0d01c1bc00828b58b31101b16a220c22d2345345a058b382a070ad00f0e2ca2c6342b859068950630b162141162c21562c23423858000afa5
  | 12 => 0x19e1982203633a4418467068cd8cd0b0000ca163320a81c15418038c08cb8d1961411632a1562c65030858000468b0001924a0063227c1cc640e8c78c61700018e1a00631a2c01856438c58c39300018a2201c31234208620581d8a9871861822203630a4447461068798c18b09f0540e3022fe3460059068000638d
  | 13 => 0x1be2209a37a346f06ec580001f0b1ba1b90e01c2a41c42400028db8d8910ad1b62219836a346d06c858000d98b0550200e28c0a81c6c06b068d78d70d0000d71a35a18c2c23431458d58a00b1aa0c3163521842c00000058000d3a50031a63e0e634a7448c690b8d18cf930001a22201c3423417068058b70a987
  | 14 => 0x1de260363ba4418477068ed8ec8b0001da160360121c76075c382a826070290000a3aa3a2441dc75088798e98d1d21471600028c2c74073068e78e70d00012a1a39a18c2c2b431458e58a08b1aa0ed1600039294018720f85f0e39d1c61c02e00038a3400c71058e18e1070000680e3820ce1425419c28df8dc13
  | 15 => 0x1fe1f8260003fa4c06c7f088410fd8d14d1fa163f23ae1c47420438fb8fa110ad1f6223003ea346b46c858f98f70d1f21f11a00035a347c07bc58ca0628b0c50300e3da2822c6544a058070f5a50691ea3e3d23cc740007a068008f38b0081590e3ca3c05c00079088070f18d0081e2160b83c21c25001028ef8eb13
  | 16 => 0xa21e1643a2da1c038704390d9091300021a260364324486085c680008e8b2162141600042a2c06c424390982a0706104c0e42241a442b884088e79078d1cd20e160f00a81c83082c68e78f88d20a1401632a2802c0008214801903a50732063e2f040a748107fcb8001019100e2021a1044022c800784380183407
  | 17 => 0x23e1401632827e2c0008f1480191da507323a3e246472748e08d0b80011b9100e2361a0b846a2c80054c39199169300023226036462448608c0691790a0b00022e1615a0981c8b083488571159122a2281a000452340003c059139070b08d1461600044aa400c89128399119f18f2223a4424385c000880880710f8d
  | 18 => 0x25e2401a4ba4b83400058468f80a18b00025a520104b2942f8960f8e312b9d2562502e0004aa4413495068de1298b2522510e01c1281c25000029279239300024e2615a49a4493092868001258b01b00f0e4924902c06c52c584882a072462412218e48a4473c91069139218b2420310e0ee0601c7cc900691f8a00b
  | 19 => 0x19408e164fa2802c9f050058d489f8b00027a520104f2949e09dcf80085e8b2762723a0004ea440009d068041398b05c1590e4e24d25c0009c0980d9379104d26e1a4da4d82c0005b859359350704d0940e098000149a098c980d933930ad266223364ca34990920580d8b38b26225f2215c4c24473c98068e68a38b
  | 20 => 0x29e2e00053a4c154a70894d94d0d000131165325302c06c760594b82a070f22960e04000214a50a24985694993292290220005222c06c0c039479460d00028e1a00051a2c2b40a439459450b0ad0781611e0a81ca20a0888e7943912862851a00039a34a107bc58571418b0c20310e5024fc34a0082868d493f8d
  | 21 => 0x1cf2257a57834000aec695d8f78b0ae0c51657256834ae0adc68d48ca8d2b61401632856a2c4fc06c395989f8b23e13f16000562ac020ac1485f157a52ae2aa3e00055a3400cab05834955871c11740a55254074000aa098001539104d2a61a54a5482c00017059519508704d2a20e07a0ce14250008294f94a97
  | 22 => 0x1941a5ba11a2c9f04fc580016dab0082da524f05b294b60b50f80016b910002d61a00c5aa2c1a456439699689d0002d22601c4de44b40b20b8001679701b2ce2623a59a44534b3069659650b01b1f9165920a81c3281803963960930ad2c62630058a44a18b1069619610b0ae0781618c0a81cb00ae8895f95f11
  | 23 => 0x2fe0020a05000814bf0bccb80017d970612fa261e65f244be0bd4680017b8d0002f6160c22121cb0cbd0588282a072f22eb263005e24cbc0bbc88000f9112ee2ed1a11a58634a10bb05941818872ea2e2225d25ce44000ba088000f80d2e62e51a35257634b90b8c58570618b2b50000e5c25bc34b808fc696f91f0d
  | 24 => 0x31e23f1a63a47c340006a4698d89f8b31a13f1635211a2c000c61782698bab0be3165255c62a94c50c28f800189930003122201062234c40c3458001878b01b30e0e12a00814c30c2c384b151072a20020a6125fa74000c20b80d983930613062260a608340000ec59819808b01b3021623a0de1cc0075c389897f87
  | 25 => 0x2c933e0e0a800014cf0cc4b80019d970ae33a2667266c44000ce0680019b8b0ad01c0e66a66634000cd0685682b0b3322c21615c18c2ccc0ca498d79979332e32c2200065a4400089c695e9958d0af32a162860601cca0c808993992110003262200064a3465050859919910d1a91f01a6422822c2b83b4598f98e0d
  | 26 => 0x1940ed165c26ba34c6c23458001adaf00835a564f06b2a4d60d4928001ab910003561a00c6aa2c1a4d5039a98338501c0670a6a26947c000d4098071a79108234e1a69a6982c00080059519a58710a0000a69267a74000d20b80d9a39311d3462268a68434000d1068001a18b00e1090e68267e2c06cd00584103787
  | 27 => 0x37e37b1a0006fa34000df058268a90737a378160aa6f22c1841bc39bb99f070f20290e6ea6de5c000dd0b8571b99322a372226e26e034000a2c68579610b36e3662635e6da4ccb8db089b59b48d08d36a1a15c28c2cda0d9c58570558b0c30300e6ca6bc44d90d8888001b19100027f1a6c26c0346a4c9469af8a08b
  | 28 => 0x39e39d1a63c56634e70000598d0468b00039a5e00c732ace60e5548001cb8d001396160065441ce50e3928001c99100e3921a00c7222ce4078438009c7870070670a71a7067c000e3098071c59105c38a1a7127102c00087459c39c28711d3860e01600814e100002804801053823763a0007025c06ce00990c1bf91
  | 29 => 0x1b0600e77a77434000ef0682a9dd8b11d1090e7725e82c2b8ee0585a058873b63ae2e15c76a5c73ced099971d9913b23b11a11a15e34ec0ebc586b8478b0c60310e75a74a4ceb0eac98000d7913aa3a92200057a44ea0e9c68ca1b40d2e43a6161da0361ce90e7c89d19d1110003612274274034b7c654691f0a08b
  | 30 => 0xbe3de567ba7b2a4000f7068039ed8b0693da0e1782e814f60f4528001eb9301b3d62200c7aa342f8f5059e9985870963d20e07a2e814f40f18f8001e79700e3ce2616879a44c14f3069e59e48b01b3ca1607c5441cf2075c38989e3871520040a78a76e74000f10e80d9e1970613c22678277c44000f0068001df8b
  | 31 => 0x3fe3f32e15c7fa5c6bcff099fd9fc110003fa220007f2342b451859fb9fb0d0ad2c31a7ea75e2cfd031858000610b3f23ea265e07e24cfc0fb888001f79108d1f01a7da7d834b7caec69721f58b2b501b0e7d27cc44fa0b8488001f39131d1951a7ca7c834c78b7469f18000b3e208d163520002c000f81a8269efaf
  | 32 => 0x41e1600671e1ca8d07039e38008541a40d3e0008325c06d06098de20b914164141a00082a340009485a09a088b0554121607c1281d040cf838652078740e0010a06000415030ffce8002059d00040a2e1988124d02101488002038d0004061615a2121d01100868002018d0ad199168028002c31c3c458a382a07
  | 33 => 0x43e43d1a15a66434ec10f058558188743a432268728704c0009748a1ba1a9100043622328576350d10cc696f9720d35f2e31686285e450c0b8488001d09139e3e41a00085ad40210b1793c215ab42a42452000852440010a068032138b0694260e84a0ce1408019c2a11a0da50004222601c842440f90806a0fa0e8b
  | 34 => 0x821590e78e00015171140f80022d9701b45a268b28b0440002085a2ba2a0d0004561a0008aa2c1350943a29a290b055340168a267c1c59c4683a27a219d00044e3a15a89a5c2b91309a25a239100044a1a0008922c2b51203818000854464441a00088a342b418859992000b44243b2e15c8825c6bd10099fda1f91
  | 35 => 0x3a3268fa8f6440011f0896f95b0d47a27e1a5be8f2351e0ad4580009f8b476474228ea5c244c74b808a39a388d47239c1a63a63434f880005800237b500646e5e7308daad1b119d48002359100e46a1a00c8d22ce411a038880020546645d4a0008ca4c0391908834a318d462460160008c22c00c7043a2fa2f07
  | 36 => 0xad0600e93a932340012706830a4d8b0ca49a0e03800215261000586624b8b0f00540e92a91874235250e857249971cf4922692291e4400124088001b50d48e48d1a15c19034590ebc5a45a40971cf48a2e5d29124d2212188800243911942e41a90a90635210a1068000570d4820ee167e81862d2011dc9a3fa3f13
  | 37 => 0xe0bc0e2ea008152f12d5480025d9300e4ba220d2972351892e05a5ba0e0703e4b60e0d02e8152d12992800259970554b226378962452c12b868002578d00e2a31695a9542c1552b05841255871090040a95267c1d2a129c382a8048704c0020a94a92c7c001290e856a519714d4a22694293c44001280680da4f8b
  | 38 => 0x3f41a9ba9b84c000ba49a6da6c110004da223289b2342b89085a6ba6b0d4843681a9045c62d3513349a3fa69934304d2229a299e34b7d34068ca0a00b4ce140166342802d3313248a65a651131d31e225c0566353211c46a391f18d0004c67601098ad4e613117a61a5eab0004c22201c982340193005a5fa5f07
  | 39 => 0x4fe1a01c6f82d3f13e4582aa7d8b1314fa0e5fc008153e0cf8386d24d074f64ea3e0009ea742b53d0b879a79934f24f122000492353c13b468002778d4ee06d160000aa2d3b13ac5863a4b8b1b20540e9d29c4742353a0e857273972f04e6269ca9c844000ec88a472718d0d83af169c29aa5d381378b80026f91
  | 40 => 0x51e4711a8e48e234001471d89ba8db551a5185e000a32340046345a8ba882b0005162201ca2a341714505a89a88870035120e00a2e814a8819c2a87a82a900050e2609aa1a441214306a85a838b00050a16010a121d4205d028070338550634b0e07c1fa1d4113dd28002819705550226a02a004400046c5a7fa7e8d
  | 41 => 0xad53e3a35ea7a5ccb94f09a9da9d110002ee22a72a70342b8cc8686c29b8b0c60300ea6aa5e5ceb14d0ba99a99130003f02686ea624535d4c068d58a08b52e52626a5aa564c0014b0980015c1152a529223528f8454a149c696f98d8d4d014016a4aa3e454914888a919701100031d225c0a42354804fc58ca0468b
  | 42 => 0x2fe0670aaba000141800042aadaa72500055a3a036ab25c1855609a80aab915565531a000aaa3406d550588e951075525501623aaa22c4c44283aa799f074491d70ea9aa807c001530f8002a59d0ad54a2ea92a904c0003cc6aa3aa31100040422a8aa84342b551068572a18b3370290ea829d62c35c4145a9fa9b1d
  | 43 => 0x1aa0ab16afaaf24d5f15ec98002181357a5292263a742455e147c8abba91115762e022000aea4400000068072b9bb00a5726a31eae2bd5c15ad58002b79100756e1a0e6ada2ce595b039510020556a55c52000ad25c0015a09826ab3915665641a000aca2c038e3c3ab1ab08b00e562160105441d581578381f2af87
  | 44 => 0x59e0540e2962601d671638f8002cd9f00059a3a0eeb325d66165898002cb8d00016716b2ab244400165088002c98d0ad06d16b22b20342b50046ac797a0b0d714716b1ab0e742b5630e8d7ac59732e58a269cab12456214e068571fa8d58657e2e57eb0a5d4cd6109ac1ac09108d5822215c5c8356007306a422bf8d
  | 45 => 0x485be6a31eb7abd6f16d958002dd910965ba1a0e6b722d6e16dc380187e871590040ab6ab56a40016d0b80dad99304d5b2228c4b62356c16bc58071860b5ae34b0eb5ab581c06c02c39a9802055aa59d4a000b527406d6a0b830ad3931db5a622b4ab4434001690680dad18b0820940eb42b3e2c331680585904087
  | 46 => 0x1a908e161860361d771740ba6eaed975da5d726000bb24c00176088ca0f80d5d65d422352baa45210b906ae9ae88d2df5d21a35456a2c9f45045ae7ae4935ce5cc26000b9a4c000b808ae5ae5112df2e0229a247e3572170c8ae3ae2915235c62263a4f835710e70696fa900d5c24711ab828e234c74f8868072dfbb
  | 47 => 0x610810ebfabf63406d7f06830ad00b5fa4eb16198bf22c6657e03a24000055f65eb3e000bea7c2357d0e863af9973fa5f226be2bde440017c088568578d5ee5ed1a15c1b0357b0ebc58950828b5ea5dd3a15cbd274bc17a0baf3af31300053b26bcabc64400179088570578d5e25e11a9081b0357817785aef8630b
  | 48 => 0x61e6195e000c3a4400d870680330d8b0bd61a0e96c00815861845580030b9300e616220e6c2a3585184c58002dc0b61241c0e0b896c1d84181948003079705560e26536c1a452c18306b05b048b05560a1626eb581d820cf83b03a53870551520ec0abee94001810e856b019714d60226c02bfc44001800680daff8b
  | 49 => 0x4843b01ac7a1dc2d77c30c5b1db171763a6392e0006c84d8e18d4980031b93000636225be3e0358d18c8896fb19912df35f1ac62c5e34b7d8c0691f15a8b4ce14116c5ac4e4d8b18a89800315935752e022a48c5244b818a0698d8a00b62662422c4a8e64548cc788b11a388d5c13e21a000c42f4021881d9cc30fb5
  | 50 => 0x65e6504a000cba7c001970e83bb2d9719b65a26cb2cac44001960880032b8d0ad21316caaca4342b59506a773298b0b411a0eca29d62cce125c5b27b241f00064e3e15ac9a74601930b997325934e564a22c9291a342b963c6b23b1e1d4846463a57ec8a5d91190898003219300036b22c82c80442357908b1fb1f0d
  | 51 => 0x52367e2263aa40340019f1e84133dbb51a67a6acf2cecbc0019e08801b3b8d06951416ceacd8ac0019d0984b339910736721ace2cde2c0019c058032848766e66d0e07c2ea1d3e80002b35b2fa900066a3a000cd25c1559a09982b33916666641a000cca34038e1c5b31b308b061662163b478e1d980cf83a0308d07
  | 52 => 0x69e26000d3a442b4a106b4db4c1119469a22908d3234fd023c5b4bb4a8d4846961abbe1562da50b8c58ca8618b6926862ed22d1e5c001a4098001401168e68c26000d1a4c6a58d88b45b44112df68a225bed12351e03b45b4393f0d2df27d1ad0ad024da11a0c980023a93524682225c063835a018908b3fa3991
  | 53 => 0x6be33e0e2962341daf1abd280035d9f0006ba3a198d725dae1adc98000da0d6b66b52200088c45ad1ac46856b598d0c76b2161b40c01dac13ac586b8d90b6ae6a33e000d5a7c2b9ab0e8d7b559732e6aa26d52d4a44001aa08856b538d0ae6a61611c0a81c595a9068d729b8b6a26933a908d4274bc1a80bb4fb4e13
  | 54 => 0x6de22010dba341cdb7059cb36d870fd0040adb2d94ac001b60b80db6b930066d622daada8340012fc5b69b688b00e6d21600c5441db41b3038ed367876ce0670ad9a0ce1406c0102b65800052fe0010ad92d7aa4001b20e80db63970826c62660ad8a45b11b0468003618d01b6c2161041fa1db01afc590c1e40b
  | 55 => 0x6fe6fa22328dfa45211bf069fa37d8b1420310edf2dee35211be068d50478b6f62e31632a1da2dbd1bacbb48b79976f26f026000de24c6a50d08b77b77112df47a22ddaba234b7dbb0693e15a8b6ea6e626d08dd24dba1a088b73970110002df22dcab8645b911cc8a91a391101b6e27a014dc2ec63db81ab6fb6d2f
  | 56 => 0x71e71c26000e3a3400052c5b8db8b9100071a22000e32342b5c605830822877167141a15ae2a3433150c5b89b890b12a1b21641c0a81dc41c1cf8003879f0ae70e3a39ee1a5cfedc309b85b851100043e222cae1235c20ebc58b08a38b7066f53a908e0a75c11c0cb800143117026ff26000e024c001c0088ca1420d
  | 57 => 0x73e5b70e00e1fa1dcf1ccd580039d9700e73a2609ae7245189ce06ad839b8b7367340e2dce6a1d0945d02a538000573272352000e627406dcc0b88eb979372e72c22000e5a340006e85b95b948d00072a1a09a7942dca1c9458663938b2157260e10200415c90cf838a5aae877227114a000e427c001c80e863b8f97
  | 58 => 0x4841ab1aebaba23537d8c06badba89775a7592e000af85dd61d5898003ab932df4d122eaaea845b9d3448ba9b140d75227d1aaea32835d41d2c9ba7ba71357552426e9ae984548d4a089701ce0d74a74922dc8b8445d20f886ba39f10d5751a91a01ce8af4121d11d8c7ba1b574273d5e000e8244019d006839b9f8b
  | 59 => 0x77e77d1a300bd835df0ebc58f81760b77a7693e15cef27d37dde0e9d53bb9777677226000eea4c001dd088573b98d0c708f16ee2ee0446517888bb7bb68d18076e1a3e018c2ddb03b85992bb58b76a0300e27e0601dda1d70e993bb39d7667642e000eca4c000b988bb1bb0930007622632886845d81d78896fbaf91
  | 60 => 0x45979e16c0ead81de70cf8390988d0779a78952000f327c06de60e8663cb977967952600053235e51e4088003c9910007921a15af222c2c84283bc7bc60d0ad78e1a336f1a2c3684c03bc5bc50b22919a1641c67c1de21ded28003c3a50007863e15cf0a7473de10bbc1bc11300037122f02efe44001e0088570968d
  | 61 => 0x67e39c1af7ae9245ef17088a91ae09100e7ba86090f72f463dee1dbdbbd9350017b62200cf6a341cded05bd9b0d070074b60ef62f50bc001ec0b8073d79311d7ae2217cf5a35eb1eac58073370b7aa7340e2dcf521ca885d02bd3bcdab0007a63a036f4a5c209e909a0b3d1917a27a01a000f42341354185bcfbce8b
  | 62 => 0x7de26000fba44001f7068d48a10b7da7d92e000bb45df61f5498003eb931a97d6225be64235f51f48896fbe9912df1cb1afa2ba235f41bb0680023c0d7ce7c32ef9af985c001738bbe5be4930007ca26dcea5045f21f148b73be3912df7c61a8f02802df10c70696fa670d7c27be26f82f804d5d94909a923df91
  | 63 => 0x7fe1a0aaffa2c3282043bfdbfc0d0557fa1a198ff22d0184c03bfba758b2291b216feafd894001fd12846bf99f0ae7f23a39efe25d4edfc09bf7bf71108d5ee22efcfda35db8ebc5bf5bf09f0ae7ea3e39efd275fa1f9cb8001d5137e67e526000bca4ddc5f908bf1bf10d4845e01ad282822df81f3cebefbed9d
  | 64 => 0x81e81c1601d03a2c70d2d83c0dc0d0703b3540e23400016062021580040b9d01b8162e8b302a4e05204888004098d00e26b1702301c3406e040682ac078b5ad3c70f01b0142c5360305c05a7d070552fe0f01267c1d0181503c03bfb290008063e15b00a743ce010bc01c00930008021a03680c2e001ff088003ff91
  | 65 => 0x83e08d167c427e2e0f20e09c1dc1c9383a5c726000a464db914788c1bc1b117bc6232306a35235d1c6a46800419c700e83286091062f60c20b1d800c178d00382e160d305a1c2f019c2c15c133500082a2601d0524401a0a0685f4138b6706db0f04b032bc002090b8074119305c8222304303e3400208068001cb0b
  | 66 => 0x85e85c229090ba46169a586c2dc2c8d85a6f61a000354348fc5045c2bc241d8568553a000a5a5e152148b8004299700052a270a309e4c6a61409b73b439184e84b22dcf09a461309f4680013e0d84a27e1b09247e355d49f06c23c1e978468452e000e9e5e11210c9a91b74137ca8422308307e36100c6c680018d0d
  | 67 => 0x87e87c163e10fa2ca0c15039760188787a86a4a11b0f2942ba1e0f8e7c3b9d5e78762f0eb0e64c0021d09800247118728702215d0e2452105906c37c370d1af76e1b0db0d62c7c21b05861818873eb0000f0d30b07d37e1a0fa6ec339d8668642e0010ca5c0012209c31c2f93000862263290c24521218069fa0558b
  | 68 => 0x1b89e3a19913a5de5a2709c4dc4c1100089a22037132341853ec5c4bc498d0618961a29b12a2d01a2503a4d0008589278a171223342c00127c5c47c3da900088e4a15b11a7c31e230e947c459788a8882600111244000b0c6c43c411108d8862215d10a3621125c58004418b08d0280f1030fe346be20068d69070b
  | 69 => 0x8be2e01d17a4c0fa2f0885f45d8d8ba8b7160071722c1722e039c78ba058b68b40e2dd16a1cf485d028a9800058b28a15e0011627403a2c0b8de457938ae8ac2200115a34000a8c5c55c540d0008aa1a09b1522c170d503c53c520b4598a61714aa221c1550943c5199f078a211a0e23a2a41e282241580044f9f
  | 70 => 0x8de2e0011ba4cb7e370896fc6d8d4780c2171b31b04cb7e1409c2846b918d68d51b09847e34b745005c69c66178d28d02e0011a25cc754909c22467937ca8ce2308319a34f8c2345c65c64938ca74a27074dc84e3220d88c63c63115765c12318a7c4355d4f88680dc61c700a8c28631f182f5ede301dc5fc59b5
  | 71 => 0x8fe8f14a0011fa942ba3f0f97847d9d7e88fa2f1f31ee4c0023e09846ac4118f68f32215d1ea4537e3d068b08630b86f8f21a4b81dc2e3c2388fa704779f4dd8ee3b1db1d65c0023b0b80021b938ea8e8260011d24cb7e1848c73c72916e78e6229bedec363921646c71b7b0d0001951b1c31a87615a380ec6fc6d17
  | 72 => 0x2cb1b23b23444002470880dc8d8d0617fd1723322c353ba4606c8bbfc8b0000b41722b2262e4506c858468780b2c20540f2231fea40024412846c879f0c790e3ae0921a5e43242098004859300090a2211b212342b83c45c83c829108d9062215cd603641240868d7c818d1d21b2172032002caec8385c3601887
  | 73 => 0x93e2e01d27a4c70e4f08c9dc9d0d0006141b2732702c00e0745c0dc9b879360000b24a002164d249178004999d0559322e8b32624d2c24c08c97c960d01b92e1a09b25a2c5b90983c95c940b29b92a1725278e1c154d4c3c9399f079261300e15b24a1c03c0082c91c892b0009223e15b242743ce480bc8fc8f13
  | 74 => 0x1b94a8e0912930e0c2521eca3ca03b0009462601d28a4401a5106ca1ca10b00051317282db61c0192d83c9fc9ab5
  | _ => 0

def indexedTree : ℕ → ℕ → SearchTree
  | 0,_ => .leaf
  | d+1,i =>
    if i = 0 then .leaf else
      let w := nodeChunk (i/32) >>> (31*(i%32))
      .fork (w%128) (indexedTree d ((w >>> 7)%4096)) (indexedTree d ((w >>> 19)%4096))

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
/-- A node records the residual search region and its accumulated prime exponents. -/
structure ComparisonJob where
  n : ℕ
  previous : ℕ
  exponents : ℕ → ℕ
  tree : SearchTree
  top : ℕ
  multiple : ℕ
  used : ℕ → ℕ

namespace ComparisonJob

abbrev valid (x : ComparisonJob) : Prop :=
  checkTree x.n x.previous x.exponents x.tree x.top x.multiple x.used = true

def splitValid (x : ComparisonJob) : Bool :=
  match x.tree with
  | .leaf => false
  | .fork p _ _ => splitOK x.top ((x.n-1)/x.multiple) p

def child (x : ComparisonJob) (right : Bool) : ComparisonJob :=
  match x.tree with
  | .leaf => x
  | .fork p l r => if right then
      {x with tree := r, top := p, multiple := x.multiple * firstProduct p,
              used := fun q => x.used q + if q ≤ p then 1 else 0}
    else {x with tree := l, top := p-1}

def descend (root : ComparisonJob) : ℕ → ℕ → ComparisonJob
  | 0,_ => root
  | d+1,i => (descend root d (i/2)).child (i%2 == 1)

abbrev Covers (root : ComparisonJob) (d i : ℕ) : Prop := (descend root d i).valid

theorem combine {root : ComparisonJob} {d i : ℕ}
    (hl : Covers root (d+1) (2*i)) (hr : Covers root (d+1) (2*i+1))
    (hs : (descend root d i).splitValid = true := by decide +kernel) : Covers root d i := by
  unfold Covers at *
  have h0 : 2*i/2 = i := by omega
  have h1 : (2*i+1)/2 = i := by omega
  have e0 : 2*i%2 = 0 := by omega
  have e1 : (2*i+1)%2 = 1 := by omega
  simp only [descend,h0,h1,e0,e1] at hl hr
  generalize descend root d i = x at *
  cases x with
  | mk n prev a tree top m f =>
    cases tree with
    | leaf => simp [splitValid] at hs
    | fork p l r =>
      simpa only [valid,checkTree,Bool.and_eq_true] using
        (show (splitOK top ((n-1)/m) p = true ∧ checkTree n prev a l (p-1) m f = true) ∧
          checkTree n prev a r p (m*firstProduct p) (fun q => f q + if q≤p then 1 else 0) = true
          from ⟨⟨hs,hl⟩,hr⟩)

theorem segment {root : ComparisonJob} {d i : ℕ}
    (h : Covers root d i := by as_aux_lemma => decide +kernel) : Covers root d i := h

end ComparisonJob

def ex1 : ℕ → ℕ
  | 2 => 1
  | _ => 0
def treeFor1 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert1 : checkTree 2 1 ex1 treeFor1 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass1 : Nonpositive 1 → Nonpositive 2 := fun h => tree_record ex1 treeFor1 (by decide +kernel) (by decide) cert1 h (fun t ht => fullPair_sound [(2,1,0)] (by decide +kernel) ht)

def ex2 : ℕ → ℕ
  | 2 => 2
  | _ => 0
def treeFor2 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert2 : checkTree 4 2 ex2 treeFor2 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass2 : Nonpositive 2 → Nonpositive 4 := fun h => tree_record ex2 treeFor2 (by decide +kernel) (by decide) cert2 h (fun t ht => fullPair_sound [(2,2,1)] (by decide +kernel) ht)

def ex3 : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | _ => 0
def treeFor3 := SearchTree.leaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert3 : checkTree 6 4 ex3 treeFor3 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass3 : Nonpositive 4 → Nonpositive 6 := fun h => tree_record ex3 treeFor3 (by decide +kernel) (by decide) cert3 h (fun t ht => fullPair_sound [(2,1,2),(3,1,0)] (by decide +kernel) ht)

def ex4 : ℕ → ℕ
  | 2 => 2
  | 3 => 1
  | _ => 0
def treeFor4 := indexedTree 100 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert4 : checkTree 12 6 ex4 treeFor4 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass4 : Nonpositive 6 → Nonpositive 12 := fun h => tree_record ex4 treeFor4 (by decide +kernel) (by decide) cert4 h (fun t ht => fullPair_sound [(2,2,1),(3,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex5 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | _ => 0
def treeFor5 := indexedTree 100 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert5 : checkTree 24 12 ex5 treeFor5 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass5 : Nonpositive 12 → Nonpositive 24 := fun h => tree_record ex5 treeFor5 (by decide +kernel) (by decide) cert5 h (fun t ht => fullPair_sound [(2,3,2),(3,1,1)] (by decide +kernel) ht)

def ex6 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | _ => 0
def treeFor6 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert6 : checkTree 48 24 ex6 treeFor6 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass6 : Nonpositive 24 → Nonpositive 48 := fun h => tree_record ex6 treeFor6 (by decide +kernel) (by decide) cert6 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1)] (by decide +kernel) ht)

def ex7 : ℕ → ℕ
  | 2 => 2
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor7 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert7 : checkTree 60 48 ex7 treeFor7 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass7 : Nonpositive 48 → Nonpositive 60 := fun h => tree_record ex7 treeFor7 (by decide +kernel) (by decide) cert7 h (fun t ht => fullPair_sound [(2,2,4),(3,1,1),(5,1,0)] (by decide +kernel) ht)

def ex8 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor8 := indexedTree 100 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert8 : checkTree 120 60 ex8 treeFor8 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass8 : Nonpositive 60 → Nonpositive 120 := fun h => tree_record ex8 treeFor8 (by decide +kernel) (by decide) cert8 h (fun t ht => fullPair_sound [(2,3,2),(3,1,1),(5,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex9 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | 5 => 1
  | _ => 0
def treeFor9 := indexedTree 100 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert9 : checkTree 240 120 ex9 treeFor9 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass9 : Nonpositive 120 → Nonpositive 240 := fun h => tree_record ex9 treeFor9 (by decide +kernel) (by decide) cert9 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1),(5,1,1)] (by decide +kernel) ht)

def ex10 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | _ => 0
def treeFor10 := indexedTree 100 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert10 : checkTree 360 240 ex10 treeFor10 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass10 : Nonpositive 240 → Nonpositive 360 := fun h => tree_record ex10 treeFor10 (by decide +kernel) (by decide) cert10 h (fun t ht => fullPair_sound [(2,3,4),(3,2,1),(5,1,1)] (by decide +kernel) ht)

def ex11 : ℕ → ℕ
  | 2 => 3
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor11 := indexedTree 100 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert11 : checkTree 840 360 ex11 treeFor11 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass11 : Nonpositive 360 → Nonpositive 840 := fun h => tree_record ex11 treeFor11 (by decide +kernel) (by decide) cert11 h (fun t ht => fullPair_sound [(2,3,3),(3,1,2),(5,1,1),(7,1,0)] (by decide +kernel) ht)

def ex12 : ℕ → ℕ
  | 2 => 4
  | 3 => 1
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor12 := indexedTree 100 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert12 : checkTree 1680 840 ex12 treeFor12 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass12 : Nonpositive 840 → Nonpositive 1680 := fun h => tree_record ex12 treeFor12 (by decide +kernel) (by decide) cert12 h (fun t ht => fullPair_sound [(2,4,3),(3,1,1),(5,1,1),(7,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex13 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor13 := indexedTree 100 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert13 : checkTree 2520 1680 ex13 treeFor13 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass13 : Nonpositive 1680 → Nonpositive 2520 := fun h => tree_record ex13 treeFor13 (by decide +kernel) (by decide) cert13 h (fun t ht => fullPair_sound [(2,3,4),(3,2,1),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex14 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor14 := indexedTree 100 17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert14 : checkTree 5040 2520 ex14 treeFor14 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass14 : Nonpositive 2520 → Nonpositive 5040 := fun h => tree_record ex14 treeFor14 (by decide +kernel) (by decide) cert14 h (fun t ht => fullPair_sound [(2,4,3),(3,2,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex15 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor15 := indexedTree 100 20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert15 : checkTree 10080 5040 ex15 treeFor15 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass15 : Nonpositive 5040 → Nonpositive 10080 := fun h => tree_record ex15 treeFor15 (by decide +kernel) (by decide) cert15 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)

def ex16 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | _ => 0
def treeFor16 := indexedTree 100 23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert16 : checkTree 15120 10080 ex16 treeFor16 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass16 : Nonpositive 10080 → Nonpositive 15120 := fun h => tree_record ex16 treeFor16 (by decide +kernel) (by decide) cert16 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex17 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | _ => 0
def treeFor17 := indexedTree 100 26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert17 : checkTree 25200 15120 ex17 treeFor17 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass17 : Nonpositive 15120 → Nonpositive 25200 := fun h => tree_record ex17 treeFor17 (by decide +kernel) (by decide) cert17 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1)] (by decide +kernel) ht)

def ex18 : ℕ → ℕ
  | 2 => 3
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor18 := indexedTree 100 31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert18 : checkTree 27720 25200 ex18 treeFor18 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass18 : Nonpositive 25200 → Nonpositive 27720 := fun h => tree_record ex18 treeFor18 (by decide +kernel) (by decide) cert18 h (fun t ht => fullPair_sound [(2,3,4),(3,2,2),(5,1,2),(7,1,1),(11,1,0)] (by decide +kernel) ht)

def ex19 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor19 := indexedTree 100 36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert19 : checkTree 55440 27720 ex19 treeFor19 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass19 : Nonpositive 27720 → Nonpositive 55440 := fun h => tree_record ex19 treeFor19 (by decide +kernel) (by decide) cert19 h (fun t ht => fullPair_sound [(2,4,3),(3,2,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex20 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor20 := indexedTree 100 39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert20 : checkTree 110880 55440 ex20 treeFor20 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass20 : Nonpositive 55440 → Nonpositive 110880 := fun h => tree_record ex20 treeFor20 (by decide +kernel) (by decide) cert20 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex21 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor21 := indexedTree 100 44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert21 : checkTree 166320 110880 ex21 treeFor21 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass21 : Nonpositive 110880 → Nonpositive 166320 := fun h => tree_record ex21 treeFor21 (by decide +kernel) (by decide) cert21 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex22 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | _ => 0
def treeFor22 := indexedTree 100 47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert22 : checkTree 277200 166320 ex22 treeFor22 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass22 : Nonpositive 166320 → Nonpositive 277200 := fun h => tree_record ex22 treeFor22 (by decide +kernel) (by decide) cert22 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1)] (by decide +kernel) ht)

def ex23 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor23 := indexedTree 100 53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert23 : checkTree 720720 277200 ex23 treeFor23 73 1 (fun _ => 0)=true := by decide +kernel
theorem pass23 : Nonpositive 277200 → Nonpositive 720720 := fun h => tree_record ex23 treeFor23 (by decide +kernel) (by decide) cert23 h (fun t ht => fullPair_sound [(2,4,4),(3,2,2),(5,1,2),(7,1,1),(11,1,1),(13,1,0)] (by decide +kernel) ht)

def ex24 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor24 := indexedTree 100 58

open ComparisonJob in
private def job24 : ComparisonJob := ⟨1441440,720720,ex24,treeFor24,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert24 : ComparisonJob.Covers job24 0 0 :=
  (combine (combine segment segment) segment)

theorem pass24 : Nonpositive 720720 → Nonpositive 1441440 := fun h => tree_record ex24 treeFor24 (by decide +kernel) (by decide) cert24 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,1,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex25 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor25 := indexedTree 100 65

open ComparisonJob in
private def job25 : ComparisonJob := ⟨2162160,1441440,ex25,treeFor25,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert25 : ComparisonJob.Covers job25 0 0 :=
  (combine (combine segment segment) segment)

theorem pass25 : Nonpositive 1441440 → Nonpositive 2162160 := fun h => tree_record ex25 treeFor25 (by decide +kernel) (by decide) cert25 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,1,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex26 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor26 := indexedTree 100 68

open ComparisonJob in
private def job26 : ComparisonJob := ⟨3603600,2162160,ex26,treeFor26,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert26 : ComparisonJob.Covers job26 0 0 :=
  (combine (combine segment segment) segment)

theorem pass26 : Nonpositive 2162160 → Nonpositive 3603600 := fun h => tree_record ex26 treeFor26 (by decide +kernel) (by decide) cert26 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex27 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor27 := indexedTree 100 75

open ComparisonJob in
private def job27 : ComparisonJob := ⟨7207200,3603600,ex27,treeFor27,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert27 : ComparisonJob.Covers job27 0 0 :=
  (combine (combine (combine segment segment) segment) segment)

theorem pass27 : Nonpositive 3603600 → Nonpositive 7207200 := fun h => tree_record ex27 treeFor27 (by decide +kernel) (by decide) cert27 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)

def ex28 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | _ => 0
def treeFor28 := indexedTree 100 83

open ComparisonJob in
private def job28 : ComparisonJob := ⟨10810800,7207200,ex28,treeFor28,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert28 : ComparisonJob.Covers job28 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass28 : Nonpositive 7207200 → Nonpositive 10810800 := fun h => tree_record ex28 treeFor28 (by decide +kernel) (by decide) cert28 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex29 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor29 := indexedTree 100 95

open ComparisonJob in
private def job29 : ComparisonJob := ⟨36756720,10810800,ex29,treeFor29,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert29 : ComparisonJob.Covers job29 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass29 : Nonpositive 10810800 → Nonpositive 36756720 := fun h => tree_record ex29 treeFor29 (by decide +kernel) (by decide) cert29 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] (by decide +kernel) ht)

def ex30 : ℕ → ℕ
  | 2 => 4
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor30 := indexedTree 100 108

open ComparisonJob in
private def job30 : ComparisonJob := ⟨61261200,36756720,ex30,treeFor30,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert30 : ComparisonJob.Covers job30 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass30 : Nonpositive 36756720 → Nonpositive 61261200 := fun h => tree_record ex30 treeFor30 (by decide +kernel) (by decide) cert30 h (fun t ht => fullPair_sound [(2,4,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)

def ex31 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor31 := indexedTree 100 118

open ComparisonJob in
private def job31 : ComparisonJob := ⟨122522400,61261200,ex31,treeFor31,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert31 : ComparisonJob.Covers job31 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass31 : Nonpositive 61261200 → Nonpositive 122522400 := fun h => tree_record ex31 treeFor31 (by decide +kernel) (by decide) cert31 h (fun t ht => fullPair_sound [(2,5,4),(3,2,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)

def ex32 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | _ => 0
def treeFor32 := indexedTree 100 128

open ComparisonJob in
private def job32 : ComparisonJob := ⟨183783600,122522400,ex32,treeFor32,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert32 : ComparisonJob.Covers job32 0 0 :=
  (combine (combine (combine (combine segment segment) segment) segment) segment)

theorem pass32 : Nonpositive 122522400 → Nonpositive 183783600 := fun h => tree_record ex32 treeFor32 (by decide +kernel) (by decide) cert32 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex33 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 1
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor33 := indexedTree 100 140

open ComparisonJob in
private def job33 : ComparisonJob := ⟨698377680,183783600,ex33,treeFor33,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert33 : ComparisonJob.Covers job33 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass33 : Nonpositive 183783600 → Nonpositive 698377680 := fun h => tree_record ex33 treeFor33 (by decide +kernel) (by decide) cert33 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] (by decide +kernel) ht)

def ex34 : ℕ → ℕ
  | 2 => 5
  | 3 => 2
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor34 := indexedTree 100 157

open ComparisonJob in
private def job34 : ComparisonJob := ⟨2327925600,698377680,ex34,treeFor34,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert34 : ComparisonJob.Covers job34 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass34 : Nonpositive 698377680 → Nonpositive 2327925600 := fun h => tree_record ex34 treeFor34 (by decide +kernel) (by decide) cert34 h (fun t ht => fullPair_sound [(2,5,4),(3,2,3),(5,2,1),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1)] (by decide +kernel) ht)

def ex35 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | _ => 0
def treeFor35 := indexedTree 100 170

open ComparisonJob in
private def job35 : ComparisonJob := ⟨3491888400,2327925600,ex35,treeFor35,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert35 : ComparisonJob.Covers job35 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass35 : Nonpositive 2327925600 → Nonpositive 3491888400 := fun h => tree_record ex35 treeFor35 (by decide +kernel) (by decide) cert35 h (fun t ht => fullPair_sound [(2,4,5),(3,3,2),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1)] (by decide +kernel) ht)

def ex36 : ℕ → ℕ
  | 2 => 4
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor36 := indexedTree 100 193

open ComparisonJob in
private def job36 : ComparisonJob := ⟨80313433200,3491888400,ex36,treeFor36,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert36 : ComparisonJob.Covers job36 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass36 : Nonpositive 3491888400 → Nonpositive 80313433200 := fun h => tree_record ex36 treeFor36 (by decide +kernel) (by decide) cert36 h (fun t ht => fullPair_sound [(2,4,4),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex37 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor37 := indexedTree 100 214

open ComparisonJob in
private def job37 : ComparisonJob := ⟨160626866400,80313433200,ex37,treeFor37,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert37 : ComparisonJob.Covers job37 0 0 :=
  (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)

theorem pass37 : Nonpositive 80313433200 → Nonpositive 160626866400 := fun h => tree_record ex37 treeFor37 (by decide +kernel) (by decide) cert37 h (fun t ht => fullPair_sound [(2,5,4),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex38 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor38 := indexedTree 100 236

open ComparisonJob in
private def job38 : ComparisonJob := ⟨321253732800,160626866400,ex38,treeFor38,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert38 : ComparisonJob.Covers job38 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)

theorem pass38 : Nonpositive 160626866400 → Nonpositive 321253732800 := fun h => tree_record ex38 treeFor38 (by decide +kernel) (by decide) cert38 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex39 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor39 := indexedTree 100 260

open ComparisonJob in
private def job39 : ComparisonJob := ⟨642507465600,321253732800,ex39,treeFor39,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert39 : ComparisonJob.Covers job39 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) segment) segment) segment) segment)

theorem pass39 : Nonpositive 321253732800 → Nonpositive 642507465600 := fun h => tree_record ex39 treeFor39 (by decide +kernel) (by decide) cert39 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex40 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor40 := indexedTree 100 279

open ComparisonJob in
private def job40 : ComparisonJob := ⟨963761198400,642507465600,ex40,treeFor40,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert40 : ComparisonJob.Covers job40 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)

theorem pass40 : Nonpositive 642507465600 → Nonpositive 963761198400 := fun h => tree_record ex40 treeFor40 (by decide +kernel) (by decide) cert40 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex41 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor41 := indexedTree 100 295

open ComparisonJob in
private def job41 : ComparisonJob := ⟨1124388064800,963761198400,ex41,treeFor41,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert41 : ComparisonJob.Covers job41 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass41 : Nonpositive 963761198400 → Nonpositive 1124388064800 := fun h => tree_record ex41 treeFor41 (by decide +kernel) (by decide) cert41 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex42 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | _ => 0
def treeFor42 := indexedTree 100 318

open ComparisonJob in
private def job42 : ComparisonJob := ⟨2248776129600,1124388064800,ex42,treeFor42,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert42 : ComparisonJob.Covers job42 0 0 :=
  (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass42 : Nonpositive 1124388064800 → Nonpositive 2248776129600 := fun h => tree_record ex42 treeFor42 (by decide +kernel) (by decide) cert42 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] (by decide +kernel) ht)

def ex43 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor43 := indexedTree 100 352

open ComparisonJob in
private def job43 : ComparisonJob := ⟨9316358251200,2248776129600,ex43,treeFor43,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert43 : ComparisonJob.Covers job43 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)

theorem pass43 : Nonpositive 2248776129600 → Nonpositive 9316358251200 := fun h => tree_record ex43 treeFor43 (by decide +kernel) (by decide) cert43 h (fun t ht => fullPair_sound [(2,6,6),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] (by decide +kernel) ht)

def ex44 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor44 := indexedTree 100 380

open ComparisonJob in
private def job44 : ComparisonJob := ⟨18632716502400,9316358251200,ex44,treeFor44,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert44 : ComparisonJob.Covers job44 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass44 : Nonpositive 9316358251200 → Nonpositive 18632716502400 := fun h => tree_record ex44 treeFor44 (by decide +kernel) (by decide) cert44 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex45 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor45 := indexedTree 100 403

open ComparisonJob in
private def job45 : ComparisonJob := ⟨27949074753600,18632716502400,ex45,treeFor45,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert45 : ComparisonJob.Covers job45 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass45 : Nonpositive 18632716502400 → Nonpositive 27949074753600 := fun h => tree_record ex45 treeFor45 (by decide +kernel) (by decide) cert45 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex46 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor46 := indexedTree 100 424

open ComparisonJob in
private def job46 : ComparisonJob := ⟨32607253879200,27949074753600,ex46,treeFor46,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert46 : ComparisonJob.Covers job46 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass46 : Nonpositive 27949074753600 → Nonpositive 32607253879200 := fun h => tree_record ex46 treeFor46 (by decide +kernel) (by decide) cert46 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex47 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0
def treeFor47 := indexedTree 100 458

open ComparisonJob in
private def job47 : ComparisonJob := ⟨65214507758400,32607253879200,ex47,treeFor47,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert47 : ComparisonJob.Covers job47 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass47 : Nonpositive 32607253879200 → Nonpositive 65214507758400 := fun h => tree_record ex47 treeFor47 (by decide +kernel) (by decide) cert47 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] (by decide +kernel) ht)

def ex48 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor48 := indexedTree 100 492

open ComparisonJob in
private def job48 : ComparisonJob := ⟨288807105787200,65214507758400,ex48,treeFor48,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert48 : ComparisonJob.Covers job48 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass48 : Nonpositive 65214507758400 → Nonpositive 288807105787200 := fun h => tree_record ex48 treeFor48 (by decide +kernel) (by decide) cert48 h (fun t ht => fullPair_sound [(2,6,6),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex49 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor49 := indexedTree 100 521

open ComparisonJob in
private def job49 : ComparisonJob := ⟨577614211574400,288807105787200,ex49,treeFor49,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert49 : ComparisonJob.Covers job49 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass49 : Nonpositive 288807105787200 → Nonpositive 577614211574400 := fun h => tree_record ex49 treeFor49 (by decide +kernel) (by decide) cert49 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex50 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 1
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor50 := indexedTree 100 550

open ComparisonJob in
private def job50 : ComparisonJob := ⟨866421317361600,577614211574400,ex50,treeFor50,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert50 : ComparisonJob.Covers job50 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment)

theorem pass50 : Nonpositive 577614211574400 → Nonpositive 866421317361600 := fun h => tree_record ex50 treeFor50 (by decide +kernel) (by decide) cert50 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex51 : ℕ → ℕ
  | 2 => 5
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor51 := indexedTree 100 573

open ComparisonJob in
private def job51 : ComparisonJob := ⟨1010824870255200,866421317361600,ex51,treeFor51,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert51 : ComparisonJob.Covers job51 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine segment segment)) segment) segment) segment)

theorem pass51 : Nonpositive 866421317361600 → Nonpositive 1010824870255200 := fun h => tree_record ex51 treeFor51 (by decide +kernel) (by decide) cert51 h (fun t ht => fullPair_sound [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex52 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor52 := indexedTree 100 603

open ComparisonJob in
private def job52 : ComparisonJob := ⟨2021649740510400,1010824870255200,ex52,treeFor52,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert52 : ComparisonJob.Covers job52 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass52 : Nonpositive 1010824870255200 → Nonpositive 2021649740510400 := fun h => tree_record ex52 treeFor52 (by decide +kernel) (by decide) cert52 h (fun t ht => fullPair_sound [(2,6,5),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex53 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | _ => 0
def treeFor53 := indexedTree 100 635

open ComparisonJob in
private def job53 : ComparisonJob := ⟨4043299481020800,2021649740510400,ex53,treeFor53,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert53 : ComparisonJob.Covers job53 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass53 : Nonpositive 2021649740510400 → Nonpositive 4043299481020800 := fun h => tree_record ex53 treeFor53 (by decide +kernel) (by decide) cert53 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] (by decide +kernel) ht)

def ex54 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | _ => 0
def treeFor54 := indexedTree 100 690

open ComparisonJob in
private def job54 : ComparisonJob := ⟨74801040398884800,4043299481020800,ex54,treeFor54,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert54 : ComparisonJob.Covers job54 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass54 : Nonpositive 4043299481020800 → Nonpositive 74801040398884800 := fun h => tree_record ex54 treeFor54 (by decide +kernel) (by decide) cert54 h (fun t ht => fullPair_sound [(2,6,7),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] (by decide +kernel) ht)

def ex55 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | _ => 0
def treeFor55 := indexedTree 100 732

open ComparisonJob in
private def job55 : ComparisonJob := ⟨149602080797769600,74801040398884800,ex55,treeFor55,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert55 : ComparisonJob.Covers job55 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass55 : Nonpositive 74801040398884800 → Nonpositive 149602080797769600 := fun h => tree_record ex55 treeFor55 (by decide +kernel) (by decide) cert55 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1)] (by decide +kernel) ht)

def ex56 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor56 := indexedTree 100 793

open ComparisonJob in
private def job56 : ComparisonJob := ⟨3066842656354276800,149602080797769600,ex56,treeFor56,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert56 : ComparisonJob.Covers job56 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass56 : Nonpositive 149602080797769600 → Nonpositive 3066842656354276800 := fun h => tree_record ex56 treeFor56 (by decide +kernel) (by decide) cert56 h (fun t ht => fullPair_sound [(2,6,7),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex57 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor57 := indexedTree 100 860

open ComparisonJob in
private def job57 : ComparisonJob := ⟨6133685312708553600,3066842656354276800,ex57,treeFor57,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert57 : ComparisonJob.Covers job57 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass57 : Nonpositive 3066842656354276800 → Nonpositive 6133685312708553600 := fun h => tree_record ex57 treeFor57 (by decide +kernel) (by decide) cert57 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] (by decide +kernel) ht)

def ex58 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | _ => 0
def treeFor58 := indexedTree 100 923

open ComparisonJob in
private def job58 : ComparisonJob := ⟨9200527969062830400,6133685312708553600,ex58,treeFor58,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert58 : ComparisonJob.Covers job58 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass58 : Nonpositive 6133685312708553600 → Nonpositive 9200527969062830400 := fun h => tree_record ex58 treeFor58 (by decide +kernel) (by decide) cert58 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] (by decide +kernel) ht)

def ex59 : ℕ → ℕ
  | 2 => 6
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor59 := indexedTree 100 993

open ComparisonJob in
private def job59 : ComparisonJob := ⟨131874234223233902400,9200527969062830400,ex59,treeFor59,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert59 : ComparisonJob.Covers job59 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass59 : Nonpositive 9200527969062830400 → Nonpositive 131874234223233902400 := fun h => tree_record ex59 treeFor59 (by decide +kernel) (by decide) cert59 h (fun t ht => fullPair_sound [(2,6,6),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] (by decide +kernel) ht)

def ex60 : ℕ → ℕ
  | 2 => 7
  | 3 => 3
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor60 := indexedTree 100 1070

open ComparisonJob in
private def job60 : ComparisonJob := ⟨263748468446467804800,131874234223233902400,ex60,treeFor60,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert60 : ComparisonJob.Covers job60 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass60 : Nonpositive 131874234223233902400 → Nonpositive 263748468446467804800 := fun h => tree_record ex60 treeFor60 (by decide +kernel) (by decide) cert60 h (fun t ht => fullPair_sound [(2,7,6),(3,3,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex61 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | _ => 0
def treeFor61 := indexedTree 100 1136

open ComparisonJob in
private def job61 : ComparisonJob := ⟨395622702669701707200,263748468446467804800,ex61,treeFor61,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert61 : ComparisonJob.Covers job61 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass61 : Nonpositive 263748468446467804800 → Nonpositive 395622702669701707200 := fun h => tree_record ex61 treeFor61 (by decide +kernel) (by decide) cert61 h (fun t ht => fullPair_sound [(2,6,7),(3,4,3),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] (by decide +kernel) ht)

def ex62 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor62 := indexedTree 100 1223

open ComparisonJob in
private def job62 : ComparisonJob := ⟨18594267025475980238400,395622702669701707200,ex62,treeFor62,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert62 : ComparisonJob.Covers job62 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass62 : Nonpositive 395622702669701707200 → Nonpositive 18594267025475980238400 := fun h => tree_record ex62 treeFor62 (by decide +kernel) (by decide) cert62 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] (by decide +kernel) ht)

def ex63 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor63 := indexedTree 100 1309

open ComparisonJob in
private def job63 : ComparisonJob := ⟨37188534050951960476800,18594267025475980238400,ex63,treeFor63,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert63 : ComparisonJob.Covers job63 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass63 : Nonpositive 18594267025475980238400 → Nonpositive 37188534050951960476800 := fun h => tree_record ex63 treeFor63 (by decide +kernel) (by decide) cert63 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)

def ex64 : ℕ → ℕ
  | 2 => 8
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor64 := indexedTree 100 1396

open ComparisonJob in
private def job64 : ComparisonJob := ⟨74377068101903920953600,37188534050951960476800,ex64,treeFor64,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert64 : ComparisonJob.Covers job64 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass64 : Nonpositive 37188534050951960476800 → Nonpositive 74377068101903920953600 := fun h => tree_record ex64 treeFor64 (by decide +kernel) (by decide) cert64 h (fun t ht => fullPair_sound [(2,8,7),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex65 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | _ => 0
def treeFor65 := indexedTree 100 1472

open ComparisonJob in
private def job65 : ComparisonJob := ⟨92971335127379901192000,74377068101903920953600,ex65,treeFor65,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert65 : ComparisonJob.Covers job65 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass65 : Nonpositive 74377068101903920953600 → Nonpositive 92971335127379901192000 := fun h => tree_record ex65 treeFor65 (by decide +kernel) (by decide) cert65 h (fun t ht => fullPair_sound [(2,6,8),(3,4,4),(5,3,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1)] (by decide +kernel) ht)

def ex66 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor66 := indexedTree 100 1570

open ComparisonJob in
private def job66 : ComparisonJob := ⟨985496152350226952635200,92971335127379901192000,ex66,treeFor66,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert66 : ComparisonJob.Covers job66 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass66 : Nonpositive 92971335127379901192000 → Nonpositive 985496152350226952635200 := fun h => tree_record ex66 treeFor66 (by decide +kernel) (by decide) cert66 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] (by decide +kernel) ht)

def ex67 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor67 := indexedTree 100 1661

open ComparisonJob in
private def job67 : ComparisonJob := ⟨1970992304700453905270400,985496152350226952635200,ex67,treeFor67,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert67 : ComparisonJob.Covers job67 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) segment) segment) segment)

theorem pass67 : Nonpositive 985496152350226952635200 → Nonpositive 1970992304700453905270400 := fun h => tree_record ex67 treeFor67 (by decide +kernel) (by decide) cert67 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)

def ex68 : ℕ → ℕ
  | 2 => 8
  | 3 => 4
  | 5 => 2
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor68 := indexedTree 100 1763

open ComparisonJob in
private def job68 : ComparisonJob := ⟨3941984609400907810540800,1970992304700453905270400,ex68,treeFor68,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert68 : ComparisonJob.Covers job68 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass68 : Nonpositive 1970992304700453905270400 → Nonpositive 3941984609400907810540800 := fun h => tree_record ex68 treeFor68 (by decide +kernel) (by decide) cert68 h (fun t ht => fullPair_sound [(2,8,7),(3,4,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex69 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | _ => 0
def treeFor69 := indexedTree 100 1862

open ComparisonJob in
private def job69 : ComparisonJob := ⟨4927480761751134763176000,3941984609400907810540800,ex69,treeFor69,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert69 : ComparisonJob.Covers job69 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass69 : Nonpositive 3941984609400907810540800 → Nonpositive 4927480761751134763176000 := fun h => tree_record ex69 treeFor69 (by decide +kernel) (by decide) cert69 h (fun t ht => fullPair_sound [(2,6,8),(3,4,4),(5,3,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1)] (by decide +kernel) ht)

def ex70 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | _ => 0
def treeFor70 := indexedTree 100 1979

open ComparisonJob in
private def job70 : ComparisonJob := ⟨290721364943316951027384000,4927480761751134763176000,ex70,treeFor70,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert70 : ComparisonJob.Covers job70 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass70 : Nonpositive 4927480761751134763176000 → Nonpositive 290721364943316951027384000 := fun h => tree_record ex70 treeFor70 (by decide +kernel) (by decide) cert70 h (fun t ht => fullPair_sound [(2,6,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] (by decide +kernel) ht)

def ex71 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | _ => 0
def treeFor71 := indexedTree 100 2100

open ComparisonJob in
private def job71 : ComparisonJob := ⟨581442729886633902054768000,290721364943316951027384000,ex71,treeFor71,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert71 : ComparisonJob.Covers job71 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment)

theorem pass71 : Nonpositive 290721364943316951027384000 → Nonpositive 581442729886633902054768000 := fun h => tree_record ex71 treeFor71 (by decide +kernel) (by decide) cert71 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1)] (by decide +kernel) ht)

def ex72 : ℕ → ℕ
  | 2 => 6
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | _ => 0
def treeFor72 := indexedTree 100 2244

open ComparisonJob in
private def job72 : ComparisonJob := ⟨17734003261542334012670424000,581442729886633902054768000,ex72,treeFor72,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert72 : ComparisonJob.Covers job72 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine (combine segment segment) segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine segment segment) segment) segment) segment)) (combine (combine segment segment) segment)) segment) segment)

theorem pass72 : Nonpositive 581442729886633902054768000 → Nonpositive 17734003261542334012670424000 := fun h => tree_record ex72 treeFor72 (by decide +kernel) (by decide) cert72 h (fun t ht => fullPair_sound [(2,6,7),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
def ex73 : ℕ → ℕ
  | 2 => 7
  | 3 => 4
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 1
  | 17 => 1
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | 31 => 1
  | 37 => 1
  | 41 => 1
  | 43 => 1
  | 47 => 1
  | 53 => 1
  | 59 => 1
  | 61 => 1
  | _ => 0
def treeFor73 := indexedTree 100 2379

open ComparisonJob in
private def job73 : ComparisonJob := ⟨35468006523084668025340848000,17734003261542334012670424000,ex73,treeFor73,73,1,fun _ => 0⟩

open ComparisonJob in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert73 : ComparisonJob.Covers job73 0 0 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) (combine (combine (combine segment segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine (combine segment segment) (combine segment segment)) segment) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine (combine segment segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine (combine segment (combine segment segment)) (combine (combine segment segment) segment)) segment) segment) segment) segment)) (combine (combine (combine (combine (combine segment segment) segment) segment) segment) segment)) (combine (combine (combine segment segment) segment) segment)) segment) segment)

theorem pass73 : Nonpositive 17734003261542334012670424000 → Nonpositive 35468006523084668025340848000 := fun h => tree_record ex73 treeFor73 (by decide +kernel) (by decide) cert73 h (fun t ht => fullPair_sound [(2,7,6),(3,4,4),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,1)] (by decide +kernel) ht)
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

open OMA.S_oeis_a095849

private def recordList : List ℕ := [1,2,4,6,12,24,48,60,120,240,360,840,1680,2520,5040,10080,15120,25200,27720,55440,110880,166320,277200,720720,1441440,2162160,3603600,7207200,10810800,36756720,61261200,122522400,183783600,698377680,2327925600,3491888400,80313433200,160626866400,321253732800,642507465600,963761198400,1124388064800,2248776129600,9316358251200,18632716502400,27949074753600,32607253879200,65214507758400,288807105787200,577614211574400,866421317361600,1010824870255200,2021649740510400,4043299481020800,74801040398884800,149602080797769600,3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,17734003261542334012670424000,35468006523084668025340848000]

private def eachNonpositive : List ℕ → Prop
  | [] => True
  | n::rest => Nonpositive n ∧ eachNonpositive rest

private theorem listed0 : Nonpositive 1 := one_nonpositive

private theorem listed1 : Nonpositive 2 := pass1 listed0

private theorem listed2 : Nonpositive 4 := pass2 listed1

private theorem listed3 : Nonpositive 6 := pass3 listed2

private theorem listed4 : Nonpositive 12 := pass4 listed3

private theorem listed5 : Nonpositive 24 := pass5 listed4

private theorem listed6 : Nonpositive 48 := pass6 listed5

private theorem listed7 : Nonpositive 60 := pass7 listed6

private theorem listed8 : Nonpositive 120 := pass8 listed7

private theorem listed9 : Nonpositive 240 := pass9 listed8

private theorem listed10 : Nonpositive 360 := pass10 listed9

private theorem listed11 : Nonpositive 840 := pass11 listed10

private theorem listed12 : Nonpositive 1680 := pass12 listed11

private theorem listed13 : Nonpositive 2520 := pass13 listed12

private theorem listed14 : Nonpositive 5040 := pass14 listed13

private theorem listed15 : Nonpositive 10080 := pass15 listed14

private theorem listed16 : Nonpositive 15120 := pass16 listed15

private theorem listed17 : Nonpositive 25200 := pass17 listed16

private theorem listed18 : Nonpositive 27720 := pass18 listed17

private theorem listed19 : Nonpositive 55440 := pass19 listed18

private theorem listed20 : Nonpositive 110880 := pass20 listed19

private theorem listed21 : Nonpositive 166320 := pass21 listed20

private theorem listed22 : Nonpositive 277200 := pass22 listed21

private theorem listed23 : Nonpositive 720720 := pass23 listed22

private theorem listed24 : Nonpositive 1441440 := pass24 listed23

private theorem listed25 : Nonpositive 2162160 := pass25 listed24

private theorem listed26 : Nonpositive 3603600 := pass26 listed25

private theorem listed27 : Nonpositive 7207200 := pass27 listed26

private theorem listed28 : Nonpositive 10810800 := pass28 listed27

private theorem listed29 : Nonpositive 36756720 := pass29 listed28

private theorem listed30 : Nonpositive 61261200 := pass30 listed29

private theorem listed31 : Nonpositive 122522400 := pass31 listed30

private theorem listed32 : Nonpositive 183783600 := pass32 listed31

private theorem listed33 : Nonpositive 698377680 := pass33 listed32

private theorem listed34 : Nonpositive 2327925600 := pass34 listed33

private theorem listed35 : Nonpositive 3491888400 := pass35 listed34

private theorem listed36 : Nonpositive 80313433200 := pass36 listed35

private theorem listed37 : Nonpositive 160626866400 := pass37 listed36

private theorem listed38 : Nonpositive 321253732800 := pass38 listed37

private theorem listed39 : Nonpositive 642507465600 := pass39 listed38

private theorem listed40 : Nonpositive 963761198400 := pass40 listed39

private theorem listed41 : Nonpositive 1124388064800 := pass41 listed40

private theorem listed42 : Nonpositive 2248776129600 := pass42 listed41

private theorem listed43 : Nonpositive 9316358251200 := pass43 listed42

private theorem listed44 : Nonpositive 18632716502400 := pass44 listed43

private theorem listed45 : Nonpositive 27949074753600 := pass45 listed44

private theorem listed46 : Nonpositive 32607253879200 := pass46 listed45

private theorem listed47 : Nonpositive 65214507758400 := pass47 listed46

private theorem listed48 : Nonpositive 288807105787200 := pass48 listed47

private theorem listed49 : Nonpositive 577614211574400 := pass49 listed48

private theorem listed50 : Nonpositive 866421317361600 := pass50 listed49

private theorem listed51 : Nonpositive 1010824870255200 := pass51 listed50

private theorem listed52 : Nonpositive 2021649740510400 := pass52 listed51

private theorem listed53 : Nonpositive 4043299481020800 := pass53 listed52

private theorem listed54 : Nonpositive 74801040398884800 := pass54 listed53

private theorem listed55 : Nonpositive 149602080797769600 := pass55 listed54

private theorem listed56 : Nonpositive 3066842656354276800 := pass56 listed55

private theorem listed57 : Nonpositive 6133685312708553600 := pass57 listed56

private theorem listed58 : Nonpositive 9200527969062830400 := pass58 listed57

private theorem listed59 : Nonpositive 131874234223233902400 := pass59 listed58

private theorem listed60 : Nonpositive 263748468446467804800 := pass60 listed59

private theorem listed61 : Nonpositive 395622702669701707200 := pass61 listed60

private theorem listed62 : Nonpositive 18594267025475980238400 := pass62 listed61

private theorem listed63 : Nonpositive 37188534050951960476800 := pass63 listed62

private theorem listed64 : Nonpositive 74377068101903920953600 := pass64 listed63

private theorem listed65 : Nonpositive 92971335127379901192000 := pass65 listed64

private theorem listed66 : Nonpositive 985496152350226952635200 := pass66 listed65

private theorem listed67 : Nonpositive 1970992304700453905270400 := pass67 listed66

private theorem listed68 : Nonpositive 3941984609400907810540800 := pass68 listed67

private theorem listed69 : Nonpositive 4927480761751134763176000 := pass69 listed68

private theorem listed70 : Nonpositive 290721364943316951027384000 := pass70 listed69

private theorem listed71 : Nonpositive 581442729886633902054768000 := pass71 listed70

private theorem listed72 : Nonpositive 17734003261542334012670424000 := pass72 listed71

private theorem listed73 : Nonpositive 35468006523084668025340848000 := pass73 listed72

private theorem allNonpositive : eachNonpositive recordList :=
  ⟨listed0,⟨listed1,⟨listed2,⟨listed3,⟨listed4,⟨listed5,⟨listed6,⟨listed7,⟨listed8,⟨listed9,⟨listed10,⟨listed11,⟨listed12,⟨listed13,⟨listed14,⟨listed15,⟨listed16,⟨listed17,⟨listed18,⟨listed19,⟨listed20,⟨listed21,⟨listed22,⟨listed23,⟨listed24,⟨listed25,⟨listed26,⟨listed27,⟨listed28,⟨listed29,⟨listed30,⟨listed31,⟨listed32,⟨listed33,⟨listed34,⟨listed35,⟨listed36,⟨listed37,⟨listed38,⟨listed39,⟨listed40,⟨listed41,⟨listed42,⟨listed43,⟨listed44,⟨listed45,⟨listed46,⟨listed47,⟨listed48,⟨listed49,⟨listed50,⟨listed51,⟨listed52,⟨listed53,⟨listed54,⟨listed55,⟨listed56,⟨listed57,⟨listed58,⟨listed59,⟨listed60,⟨listed61,⟨listed62,⟨listed63,⟨listed64,⟨listed65,⟨listed66,⟨listed67,⟨listed68,⟨listed69,⟨listed70,⟨listed71,⟨listed72,⟨listed73,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem nonpositive_records {n : ℕ} (h : n∈recordList) : Nonpositive n := by
  have aux (xs : List ℕ) (hx : eachNonpositive xs) (hm : n∈xs) : Nonpositive n := by
    induction xs with
    | nil => simp at hm
    | cons v vs ih =>
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hx.1
      · exact ih hx.2 hm
  exact aux recordList allNonpositive h

end OMA.LowellAnalytic

theorem OMA.LowellAnalytic.negative_step : OMA.R_oeis_a095849_R1.H2 := by
  intro n hn m hm hmn t ht
  exact OMA.LowellAnalytic.nonpositive_records hn t ht.le m hm hmn

namespace OMA.LowellConclusion
open OMA.S_oeis_a095849 OMA.R_oeis_a095849_R1 OMA.LowellFinite OMA.LowellAnalytic

end OMA.LowellConclusion

end V2A095849

-- Step oeis-a095849.R1.H2: hypothesis H2 of reduction oeis-a095849.R1
-- Credit: @ryoiwata
-- H2 := ∀ n∈listed, ∀ m : ℕ, 0 < m → m<n →   ∀ t : ℝ, 0<t → sigmaR (-t) m < sigmaR (-t) n

theorem OMA.solution : OMA.R_oeis_a095849_R1.H2 := by
  exact V2A095849.OMA.LowellAnalytic.negative_step
