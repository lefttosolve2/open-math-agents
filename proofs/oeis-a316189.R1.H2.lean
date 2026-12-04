import OMAReductions.R_oeis_a316189_R1

/-! A Lean certificate for the finite upper bound in @AndrewG179's reduction of
Michel Lagneau's decimal conjecture (OEIS A316189, statement by @max-otc).
The prior computations of @sarrazola, @i-kacba and @diptobiswas include a
stronger numerical enclosure of the full series (@diptobiswas, note 622392).
The kernel checks every intermediate bit mask against the divisor sieve.
The early blocks use a base-two Fermat filter and rounded upper weights. The
late blocks count the surviving bits and charge their largest possible weight. -/


namespace A316189Sieve

abbrev Entry := Nat × Nat

private def spaced (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => let a := spaced d k; a ||| (a <<< (d * 2^k))

private theorem spaced_dvd {i d k : Nat} (h : (spaced d k).testBit i = true) : d ∣ i := by
  induction k generalizing i with
  | zero =>
    have h₀ := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [h₀]
  | succ k ih =>
    simp only [spaced, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hl, h⟩
    · exact ih h
    · have h' := Nat.dvd_add (ih h) (Nat.dvd_mul_right d (2^k))
      simpa only [Nat.sub_add_cancel hl] using h'

private def base (j : Nat) := 10*j+4

private def firstOffset (start : Nat) (e : Entry) : Nat :=
  let d := e.1
  let t := (e.2 + d - start % d) % d
  if d < (base (start+t))^2+1 then t else t+d

/-- A residue record may be arbitrary. The divisibility and strict size checks
at the first index protect both prime conditions. -/
private def hit (start width : Nat) (e : Entry) : Nat :=
  let d := e.1
  let t := firstOffset start e
  let m := base (start+t)
  if 1 < d ∧ t < width ∧ d < m^2+1 ∧ (d ∣ m^2+1 ∨ d ∣ (m+2)^2+1) then
    (spaced d (if d < width then (width/d).log2+1 else 0)) <<< t
  else 0

def mask (rows : List Entry) (start width : Nat) : Nat :=
  rows.foldr (fun e acc => hit start width e ||| acc) 0

private theorem lift_dvd {m d k : Nat} (h : d ∣ m^2+1) :
    d ∣ (m+10*(d*k))^2+1 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a+20*m*k+100*d*k^2, ?_⟩
  linear_combination ha

private theorem hit_safe (e : Entry) (start width i : Nat)
    (hp : (base (start+i)^2+1).Prime)
    (hq : ((base (start+i)+2)^2+1).Prime) : (hit start width e).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  unfold hit at hi
  dsimp only at hi
  split at hi
  next h =>
    obtain ⟨hd, _, hlt, hdiv⟩ := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hle, hi⟩ := hi
    obtain ⟨a,ha⟩ := spaced_dvd hi
    generalize firstOffset start e = t at *
    have he : i=t+e.1*a := by omega
    have hh : base (start+i)=base (start+t)+10*(e.1*a) := by rw [he]; unfold base; ring
    rw [hh] at hp hq
    rcases hdiv with h | h
    · exact Nat.not_prime_of_dvd_of_lt (lift_dvd h) (by omega) (by nlinarith) hp
    · have eq : base (start+t)+10*(e.1*a)+2 = (base (start+t)+2)+10*(e.1*a) := by ring
      rw [eq] at hq
      exact Nat.not_prime_of_dvd_of_lt (lift_dvd h) (by omega) (by nlinarith) hq
  next => simp at hi

theorem mask_safe (rows : List Entry) (start width i : Nat)
    (hp : ((10*(start+i)+4)^2+1).Prime)
    (hq : ((10*(start+i)+4+2)^2+1).Prime) :
    (mask rows start width).testBit i = false := by
  induction rows with
  | nil => simp [mask]
  | cons e es ih =>
    change (hit start width e ||| mask es start width).testBit i = false
    rw [Nat.testBit_or, hit_safe e start width i hp hq, ih, Bool.false_or]


/-- Left-to-right modular powers of two. Each radix digit contributes one
small-exponent power, a shift and one division with remainder. -/
private def twoPow (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, e =>
    let r := twoPow m k (e/32)
    ((r^32) <<< (e%32)) % m

private theorem twoPow_cast (m k e : Nat) (he : e < 32^k) :
    (twoPow m k e : ZMod m) = (2 : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    simp [twoPow, this]
  | succ k ih =>
    have h : e/32 < 32^k := by rw [pow_succ] at he; omega
    rw [twoPow, ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ih _ h, ← pow_mul, ← pow_add]
    congr 1
    omega

private def fermat (p : Nat) : Bool :=
  if p-1 < 32^12 then twoPow p 12 (p-1) % p == 1 % p else true

private theorem fermat_safe {p : Nat} (hp : p.Prime) (hb : 2 < p) : fermat p = true := by
  unfold fermat
  split
  next h =>
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', twoPow_cast _ _ _ h, Nat.cast_one]
    let _ : Fact p.Prime := ⟨hp⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hb) ((ZMod.natCast_eq_zero_iff ..).mp hh)
  next => rfl

/-- Optional Fermat compositeness filter for survivors of the progression sieve. -/
def fermatPair (m : Nat) := fermat (m^2+1) && fermat ((m+2)^2+1)

theorem fermatPair_safe {m : Nat} (hp : (m^2+1).Prime) (hq : ((m+2)^2+1).Prime)
    (hm : 1 < m) : fermatPair m = true := by
  simp only [fermatPair, Bool.and_eq_true]
  exact ⟨fermat_safe hp (by nlinarith), fermat_safe hq (by nlinarith)⟩

end A316189Sieve


/-! Arithmetic upper bounds for the finite inequality of @AndrewG179. Full
numerical bounds for the series were previously recorded by @diptobiswas. -/

namespace A316189Upper

abbrev Pair (m : Nat) : Prop := (m^2+1).Prime ∧ ((m+2)^2+1).Prime

def candidate (j : Nat) : Nat := 10*j+4

def ceilDiv (D d : Nat) : Nat := (D+d-1)/d

def weight (D m : Nat) : Nat := ceilDiv D (m^2+1) + ceilDiv D ((m+2)^2+1)

def summand (m : Nat) : ℚ := 1/((m:ℚ)^2+1) + 1/(((m:ℚ)+2)^2+1)

def contribution (m : Nat) : ℚ := if Pair m then summand m else 0

def compressed (k : Nat) : ℚ := ∑ j ∈ Finset.range k, contribution (candidate j)

def full (N : Nat) : ℚ := ∑ m ∈ Finset.range N, contribution m

/-- Only indices of the form 10j+4 occur here. The exceptional term at m=2
is added once by the final theorem. -/
def Block (D lo hi s : Nat) : Prop :=
  (D:ℚ) * compressed hi ≤ (D:ℚ) * compressed lo + (s:ℚ)

/-- The test uses offsets relative to start. -/
def scan (D start : Nat) (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => scan D start test k + if test k then weight D (candidate (start+k)) else 0

private theorem ceil_upper (D d : Nat) (hd : 0 < d) :
    (D:ℚ) * (1/(d:ℚ)) ≤ (ceilDiv D d : ℚ) := by
  rw [mul_one_div, div_le_iff₀ (by exact_mod_cast hd)]
  have he := Nat.div_add_mod (D+d-1) d
  have hr := Nat.mod_lt (D+d-1) hd
  have hh : D ≤ d * ((D+d-1)/d) := by omega
  unfold ceilDiv
  rw [mul_comm]
  exact_mod_cast hh

theorem weight_upper (D m : Nat) : (D:ℚ) * summand m ≤ (weight D m : ℚ) := by
  have h₁ := ceil_upper D (m^2+1) (by positivity)
  have h₂ := ceil_upper D ((m+2)^2+1) (by positivity)
  unfold summand weight
  rw [mul_add, Nat.cast_add]
  push_cast at h₁ h₂
  exact add_le_add h₁ h₂

/-- A single weight at the left endpoint bounds every weight farther right. -/
theorem weight_antitone (D : Nat) {a b : Nat} (hab : a ≤ b) : weight D b ≤ weight D a := by
  have anti {x y : Nat} (hx : 0 < x) (hxy : x ≤ y) : ceilDiv D y ≤ ceilDiv D x := by
    change D ⌈/⌉ y ≤ D ⌈/⌉ x
    apply (ceilDiv_le_iff_le_mul (hx.trans_le hxy)).mpr
    exact (show D ≤ x * (D ⌈/⌉ x) from (ceilDiv_le_iff_le_mul hx).mp le_rfl).trans
      (Nat.mul_le_mul_right _ hxy)
  exact add_le_add (anti (by positivity) (by gcongr)) (anti (by positivity) (by gcongr))

private theorem point_upper (D m : Nat) (b : Bool) (hc : Pair m → b = true) :
    (D:ℚ)*contribution m ≤ ((if b then weight D m else 0 : Nat) : ℚ) := by
  unfold contribution
  by_cases hp : Pair m
  · rw [if_pos hp, if_pos (hc hp)]
    exact weight_upper D m
  · rw [if_neg hp, mul_zero]
    exact Nat.cast_nonneg _

theorem join {D a b c s t : Nat} (h₁ : Block D a b s) (h₂ : Block D b c t) :
    Block D a c (s+t) := by
  unfold Block at *
  push_cast
  linarith

private theorem compressed_succ (j : Nat) :
    compressed (j+1) = compressed j + contribution (candidate j) := by
  exact Finset.sum_range_succ _ _

private theorem scan_upper {D start width : Nat} {test : Nat → Bool}
    (hc : ∀ i < width, Pair (candidate (start+i)) → test i = true) :
    Block D start (start+width) (scan D start test width) := by
  induction width with
  | zero => simp [Block, scan]
  | succ k ih =>
    have prev := ih (fun i hi => hc i (by omega))
    have step := point_upper D (candidate (start+k)) (test k) (hc k (by omega))
    unfold Block at prev ⊢
    rw [← Nat.add_assoc, compressed_succ, mul_add, scan, Nat.cast_add]
    linarith

theorem block_of_scan {D start width total : Nat} {test : Nat → Bool}
    (hc : ∀ i < width, Pair (candidate (start+i)) → test i = true)
    (hs : scan D start test width ≤ total) : Block D start (start+width) total := by
  have h := scan_upper (D := D) hc
  unfold Block at *
  have ht : (scan D start test width : ℚ) ≤ (total:ℚ) := by exact_mod_cast hs
  exact h.trans (add_le_add le_rfl ht)

/-- A list of candidate offsets encoded as set bits. -/
def rowMask : List Nat → Nat
  | [] => 0
  | i :: is => (1 <<< i) ||| rowMask is

theorem mem_of_bit {xs : List Nat} {i : Nat} :
    (rowMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [rowMask]
  | cons a xs ih =>
    simp only [rowMask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl

/-- It suffices to cover each bit by an exclusion or by an explicit row. -/
theorem mem_of_cover {width excluded : Nat} {xs : List Nat}
    (hc : ((excluded ||| rowMask xs) &&& (2^width-1)) = 2^width-1)
    {i : Nat} (hi : i < width) (he : excluded.testBit i = false) : i ∈ xs := by
  have hb := congrArg (fun bits : Nat => bits.testBit i) hc
  change ((excluded ||| rowMask xs) &&& (2^width-1)).testBit i =
    (2^width-1).testBit i at hb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, he, Bool.false_or, Bool.and_true] at hb
  exact mem_of_bit.mp hb

private theorem scan_eq {D start : Nat} {test : Nat → Bool} (k : Nat) :
    scan D start test k =
    ∑ i ∈ (Finset.range k).filter (fun i => test i = true), weight D (candidate (start+i)) := by
  rw [Finset.sum_filter]
  induction k with
  | zero => simp [scan]
  | succ k ih => rw [scan, Finset.sum_range_succ, ih]

private theorem sum_toFinset_le (xs : List Nat) (f : Nat → Nat) :
    ∑ i ∈ xs.toFinset, f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      omega

/-- Only the offsets in xs have to be charged. Repetitions and extra rows are
permitted because all charges are nonnegative. One may charge zero to rows
proved composite, or use one constant weight for a run of candidates. -/
theorem block_of_list {D start width total : Nat} {xs : List Nat} {charge : Nat → Nat}
    (covered : ∀ i < width, Pair (candidate (start+i)) → i ∈ xs)
    (charged : ∀ i ∈ xs, Pair (candidate (start+i)) → weight D (candidate (start+i)) ≤ charge i)
    (hs : (xs.map charge).sum ≤ total) : Block D start (start+width) total := by
  let test := fun i => decide (Pair (candidate (start+i)))
  apply block_of_scan (test := test) (fun i _ hp => decide_eq_true hp)
  rw [scan_eq]
  let F := (Finset.range width).filter (fun i => test i = true)
  have pair_mem {i : Nat} (hi : i ∈ F) : i < width ∧ Pair (candidate (start+i)) := by
    obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp hb, of_decide_eq_true hp⟩
  have subset : F ⊆ xs.toFinset := by
    intro i hi
    obtain ⟨hb, hp⟩ := pair_mem hi
    exact List.mem_toFinset.mpr (covered i hb hp)
  calc
    _ ≤ ∑ i ∈ F, charge i := by
      exact Finset.sum_le_sum (fun i hi => charged i (List.mem_toFinset.mp (subset hi)) (pair_mem hi).2)
    _ ≤ ∑ i ∈ xs.toFinset, charge i := Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)
    _ ≤ (xs.map charge).sum := sum_toFinset_le xs charge
    _ ≤ _ := hs

private def unpackOffsets : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, w => if w = 0 then [] else (w % 16 - 1) :: unpackOffsets k (w >>> 4)

private def byteOffsets (b : Nat) : List Nat :=
  unpackOffsets 8 ((0x87654321087654320876543100876543087654210087654200876541000876540876532100876532008765310008765300876521000876520008765100008765087643210087643200876431000876430087642100087642000876410000876400876321000876320008763100008763000876210000876200008761000008760875432100875432008754310008754300875421000875420008754100008754008753210008753200087531000087530008752100008752000087510000087500874321000874320008743100008743000874210000874200008741000008740008732100008732000087310000087300008721000008720000087100000087086543210086543200865431000865430086542100086542000865410000865400865321000865320008653100008653000865210000865200008651000008650086432100086432000864310000864300086421000086420000864100000864000863210000863200008631000008630000862100000862000008610000008600854321000854320008543100008543000854210000854200008541000008540008532100008532000085310000085300008521000008520000085100000085000843210000843200008431000008430000842100000842000008410000008400008321000008320000083100000083000008210000008200000081000000080765432100765432007654310007654300765421000765420007654100007654007653210007653200076531000076530007652100007652000076510000076500764321000764320007643100007643000764210000764200007641000007640007632100007632000076310000076300007621000007620000076100000076007543210007543200075431000075430007542100007542000075410000075400075321000075320000753100000753000075210000075200000751000000750007432100007432000074310000074300007421000007420000074100000074000073210000073200000731000000730000072100000072000000710000000700654321000654320006543100006543000654210000654200006541000006540006532100006532000065310000065300006521000006520000065100000065000643210000643200006431000006430000642100000642000006410000006400006321000006320000063100000063000006210000006200000061000000060005432100005432000054310000054300005421000005420000054100000054000053210000053200000531000000530000052100000052000000510000000500004321000004320000043100000043000004210000004200000041000000040000032100000032000000310000000300000021000000020000000100000000 >>> (32*b)) % (2^32))

private theorem byteOffsets_sound : ∀ b : Fin 256, ∀ i : Fin 8, b.val.testBit i.val = true → i.val ∈ byteOffsets b.val := by decide +kernel

/-- The mask is divided into bytes along a binary tree. Empty subtrees
are discarded and the offset table handles one byte. -/
def byteTree : Nat → Nat → Nat → List Nat → List Nat
  | 0, base, bits, acc =>
    (byteOffsets (bits % 256)).foldr (fun i xs => (base+i) :: xs) acc
  | k+1, base, bits, acc =>
    if bits = 0 then acc else
      let half := 8 * 2^k
      byteTree k base (bits % 2^half)
        (byteTree k (base+half) (bits >>> half) acc)

def bitsList (width bits : Nat) : List Nat :=
  byteTree ((width/8).log2+1) 0 bits []

private theorem mem_fold_offsets {i base : Nat} {xs acc : List Nat} :
    i ∈ xs → base+i ∈ xs.foldr (fun j ys => (base+j)::ys) acc := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hi
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hi)

private theorem byteTree_acc {i : Nat} (k base bits : Nat) {acc : List Nat} (hi : i ∈ acc) :
    i ∈ byteTree k base bits acc := by
  induction k generalizing base bits acc with
  | zero =>
    unfold byteTree
    generalize byteOffsets (bits % 256) = xs
    induction xs with
    | nil => exact hi
    | cons j xs ih => exact List.mem_cons_of_mem _ ih
  | succ k ih =>
    rw [byteTree]
    split
    · exact hi
    · exact ih _ _ (ih _ _ hi)

private theorem mem_byteTree {i bits : Nat} (k base : Nat) (acc : List Nat)
    (hi : i < 8 * 2^k) (hb : bits.testBit i = true) : base+i ∈ byteTree k base bits acc := by
  induction k generalizing base bits i acc with
  | zero =>
    apply mem_fold_offsets
    apply byteOffsets_sound ⟨bits % 256, Nat.mod_lt _ (by decide)⟩ ⟨i, by simpa using hi⟩
    change (bits % 2^8).testBit i = true
    rw [Nat.testBit_mod_two_pow]
    simp only [pow_zero, mul_one] at hi
    simp [hi, hb]
  | succ k ih =>
    have hn : bits ≠ 0 := by rintro rfl; simp at hb
    rw [byteTree, if_neg hn]
    let half := 8 * 2^k
    by_cases h : i < half
    · apply ih base _ h
      rw [Nat.testBit_mod_two_pow]
      have h' : i < 8 * 2^k := h
      simp only [decide_eq_true h', Bool.true_and, hb]
    · have hhi : i-half < half := by
        dsimp [half] at *
        rw [pow_succ] at hi
        omega
      have hh : (bits >>> half).testBit (i-half) = true := by
        rw [Nat.testBit_shiftRight, show half + (i-half) = i by omega]
        exact hb
      have ha := ih (base+half) acc hhi hh
      rw [show (base+half)+(i-half) = base+i by omega] at ha
      exact byteTree_acc _ _ _ ha

theorem mem_bitsList {width bits i : Nat} (hi : i < width) (hb : bits.testBit i = true) :
    i ∈ bitsList width bits := by
  have hw := Nat.lt_log2_self (n := width/8)
  have hi' : i < 8*2^((width/8).log2+1) := by omega
  simpa only [bitsList, Nat.zero_add] using mem_byteTree ((width/8).log2+1) 0 [] hi' hb

theorem block_of_mask {D start width bits total : Nat} {charge : Nat → Nat}
    (covered : ∀ i < width, Pair (candidate (start+i)) → bits.testBit i = true)
    (charged : ∀ i ∈ bitsList width bits, Pair (candidate (start+i)) →
      weight D (candidate (start+i)) ≤ charge i)
    (hs : ((bitsList width bits).map charge).sum ≤ total) : Block D start (start+width) total :=
  block_of_list (fun i hi hp => mem_bitsList hi (covered i hi hp)) charged hs

private theorem full_step {k : Nat} (hk : 0 < k) :
    full (10*(k+1)) = full (10*k) + contribution (candidate k) := by
  unfold full
  rw [Nat.mul_succ, Finset.sum_range_add]
  congr 1
  unfold candidate
  refine Finset.sum_eq_single 4 ?_ (by simp)
  intro j hj hne
  have hj' := Finset.mem_range.mp hj
  unfold contribution
  apply if_neg
  intro hp
  have h := OMA.R_oeis_a316189_R1.A316189Support.necessary
    (n := 10*k+j) (by omega) hp.1 hp.2
  omega

private theorem full_decomposition {k : Nat} (hk : 0 < k) :
    full (10*k) = summand 2 + compressed k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction k with
  | zero =>
    norm_num [full, compressed, contribution, candidate, Finset.sum_range_succ, Pair, summand]
  | succ k ih =>
    rw [full_step (Nat.succ_pos k), ih (Nat.succ_pos k), compressed_succ (k+1), add_assoc]

private theorem full_eq (N : Nat) :
    (∑ m ∈ (Finset.range N).filter (fun m => Pair m), summand m) = full N := by
  rw [Finset.sum_filter]
  rfl

private theorem scaled_upper {v : ℚ} {D s : Nat} (hd : 0 < D)
    (h : (D:ℚ)*v ≤ (s:ℚ)) (hs : s*100000000000 ≤ 35774514733*D) :
    v ≤ 35774514733/100000000000 := by
  have hh : (s:ℚ)*100000000000 ≤ 35774514733*D := by exact_mod_cast hs
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left (a := (D:ℚ)) _ (by exact_mod_cast hd)
  calc
    _ = ((D:ℚ)*v)*100000000000 := by ring
    _ ≤ (s:ℚ)*100000000000 := by gcongr
    _ ≤ (35774514733:ℚ)*D := hh
    _ = _ := mul_comm _ _

theorem finish {D total : Nat} (hd : 0 < D) (h : Block D 0 30000000 total)
    (hs : (weight D 2 + total)*100000000000 ≤ 35774514733*D) :
    OMA.R_oeis_a316189_R1.H2 := by
  change (∑ m ∈ (Finset.range 300000000).filter (fun m => Pair m), summand m) ≤ _
  rw [full_eq]
  change full (10*30000000) ≤ _
  rw [full_decomposition (by decide : 0 < 30000000)]
  apply scaled_upper hd _ hs
  have h₀ : compressed 0 = 0 := by simp [compressed]
  unfold Block at h
  rw [h₀, mul_zero, zero_add] at h
  rw [mul_add, Nat.cast_add]
  exact add_le_add (weight_upper D 2) h


end A316189Upper


namespace A316189Upper

private def exactCount (width bits : Nat) := ∑ i ∈ Finset.range width, (bits.testBit i).toNat

private def popByte (b : Nat) : Nat := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*b)) % 16

set_option maxHeartbeats 0 in
private theorem popByte_correct : ∀ b : Fin 256, popByte b = exactCount 8 b := by decide +kernel

def popTree : Nat → Nat → Nat
  | 0, bits => popByte (bits % 256)
  | k+1, bits => if bits = 0 then 0 else
    let n := 8*2^k
    popTree k (bits % 2^n) + popTree k (bits >>> n)

private theorem exactCount_mod {w bits : Nat} :
    exactCount w (bits % 2^w) = exactCount w bits := by
  unfold exactCount
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]

private theorem exactCount_split (n bits : Nat) :
    exactCount (n+n) bits = exactCount n (bits % 2^n) + exactCount n (bits >>> n) := by
  rw [exactCount_mod]
  unfold exactCount
  rw [Finset.sum_range_add]
  simp only [Nat.testBit_shiftRight]

private theorem popTree_correct (k bits : Nat) : popTree k bits = exactCount (8*2^k) bits := by
  induction k generalizing bits with
  | zero =>
    have he := popByte_correct ⟨bits % 256, Nat.mod_lt _ (by decide)⟩
    simpa only [popTree, pow_zero, Nat.mul_one] using he.trans (exactCount_mod (w := 8) (bits := bits))
  | succ k ih =>
    rw [popTree]
    split
    · rename_i h; simp [h, exactCount]
    · dsimp only
      rw [ih, ih, ← exactCount_split, pow_succ]
      congr 1
      ring

def popBound (width bits : Nat) : Nat :=
  popTree (((width-1)/8).log2+1) (bits % 2^width)

private theorem exactCount_le_popBound (width bits : Nat) : exactCount width bits ≤ popBound width bits := by
  rw [popBound, popTree_correct, ← exactCount_mod (w := width) (bits := bits)]
  unfold exactCount
  have h := Nat.lt_log2_self (n := (width-1)/8)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intros; omega

private theorem scan_le_count (D start width bits : Nat) :
    scan D start bits.testBit width ≤ exactCount width bits * weight D (candidate start) := by
  induction width with
  | zero => simp [scan, exactCount]
  | succ w ih =>
    have hs : exactCount (w+1) bits = exactCount w bits + (bits.testBit w).toNat := by
      exact Finset.sum_range_succ _ _
    rw [scan, hs, Nat.add_mul]
    have hw : weight D (candidate (start+w)) ≤ weight D (candidate start) :=
      weight_antitone D (by dsimp [candidate]; omega)
    cases bits.testBit w <;> simp <;> omega

theorem block_of_popcount {D start width bits : Nat}
    (covered : ∀ i < width, Pair (candidate (start+i)) → bits.testBit i = true) :
    Block D start (start+width) (popBound width bits * weight D (candidate start)) :=
  block_of_scan covered ((scan_le_count D start width bits).trans
    (Nat.mul_le_mul_right _ (exactCount_le_popBound width bits)))

end A316189Upper

namespace A316189Certificate

open A316189Upper A316189Sieve

private def scale : Nat := 1000000000000000000000000

private def live (rows : List Entry) (start width : Nat) : Nat :=
  let low := (1 <<< width)-1
  low ^^^ ((mask rows start width) &&& low)

private def charge (useFermat : Bool) (start i : Nat) : Nat :=
  let m := candidate (start+i)
  if useFermat && !(fermatPair m) then 0 else weight scale m

private theorem kept (rows : List Entry) (start width i : Nat) (hi : i < width)
    (hp : Pair (candidate (start+i))) : (live rows start width).testBit i = true := by
  have h := mask_safe rows start width i hp.1 hp.2
  simp [live, Nat.shiftLeft_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, h]

private theorem checked (rows : List Entry) (useFermat : Bool) (start width total bits : Nat)
    (he : live rows start width = bits)
    (hs : ((bitsList width bits).map (charge useFermat start)).sum ≤ total) :
    Block scale start (start+width) total := by
  apply block_of_mask (bits := bits) (charge := charge useFermat start) _ _ hs
  · rw [← he]; exact kept rows start width
  · intro i _ hp
    have hh := fermatPair_safe hp.1 hp.2 (by dsimp [candidate]; omega)
    simp [charge, hh]

private theorem counted (rows : List Entry) (start width total bits : Nat)
    (he : live rows start width = bits)
    (h : popBound width bits * weight scale (candidate start) = total) :
    Block scale start (start+width) total := by
  rw [← he] at h
  rw [← h]
  exact block_of_popcount (kept rows start width)


private def g0 : List Entry := [(13,3), (13,8), (13,4), (13,9), (17,6), (17,16), (17,0), (17,10), (29,24), (29,18), (29,10), (29,4), (37,36), (37,21), (37,15), (37,0), (41,21), (41,29), (41,11), (41,19), (53,45), (53,13), (53,39), (53,7), (61,19), (61,31), (61,29), (61,41), (73,68), (73,24), (73,48), (73,4), (89,3), (89,74), (89,14), (89,85), (97,60), (97,21), (97,75), (97,36)]
private def g1 : List Entry := [(101,41), (101,61), (101,39), (101,59), (109,101), (109,79), (109,29), (109,7), (113,32), (113,77), (113,35), (113,80), (137,37), (137,119), (137,17), (137,99), (149,25), (149,144), (149,4), (149,123), (157,91), (157,28), (157,128), (157,65), (173,146), (173,42), (173,130), (173,26), (181,52), (181,88), (181,92), (181,128), (193,88), (193,165), (193,27), (193,104), (197,77), (197,195), (197,1), (197,119)]
private def g2 : List Entry := [(229,195), (229,149), (229,79), (229,33), (233,14), (233,107), (233,125), (233,218), (241,186), (241,234), (241,6), (241,54), (257,255), (257,152), (257,104), (257,1), (269,99), (269,45), (269,223), (269,169), (277,61), (277,227), (277,49), (277,215), (281,191), (281,247), (281,33), (281,89), (293,72), (293,189), (293,103), (293,220), (313,91), (313,216), (313,96), (313,221), (317,115), (317,305), (317,11), (317,201)]
private def g3 : List Entry := [(337,284), (337,149), (337,187), (337,52), (349,335), (349,265), (349,83), (349,13), (353,66), (353,207), (353,145), (353,286), (373,10), (373,159), (373,213), (373,362), (389,50), (389,361), (389,27), (389,338), (397,125), (397,363), (397,33), (397,271), (401,162), (401,242), (401,158), (401,238), (409,108), (409,26), (409,382), (409,300), (421,213), (421,297), (421,123), (421,207), (433,234), (433,407), (433,25), (433,198)]
private def g4 : List Entry := [(449,141), (449,51), (449,397), (449,307), (457,400), (457,217), (457,239), (457,56), (461,281), (461,373), (461,87), (461,179), (509,386), (509,284), (509,224), (509,122), (521,492), (521,75), (521,445), (521,28), (541,113), (541,221), (541,319), (541,427), (557,457), (557,234), (557,322), (557,99), (569,560), (569,446), (569,122), (569,8), (577,228), (577,574), (577,2), (577,348), (593,541), (593,185), (593,407), (593,51)]
private def g5 : List Entry := [(601,528), (601,47), (601,553), (601,72), (613,180), (613,425), (613,187), (613,432), (617,19), (617,389), (617,227), (617,597), (641,497), (641,625), (641,15), (641,143), (653,341), (653,602), (653,50), (653,311), (661,650), (661,121), (661,539), (661,10), (673,140), (673,409), (673,263), (673,532), (677,273), (677,2), (677,674), (677,403), (701,617), (701,56), (701,644), (701,83), (709,151), (709,9), (709,699), (709,557)]
private def g6 : List Entry := [(733,624), (733,184), (733,548), (733,108), (757,84), (757,538), (757,218), (757,672), (761,224), (761,376), (761,384), (761,536), (769,301), (769,147), (769,621), (769,467), (773,727), (773,263), (773,509), (773,45), (797,579), (797,260), (797,536), (797,217), (809,615), (809,453), (809,355), (809,193), (821,768), (821,111), (821,709), (821,52), (829,804), (829,638), (829,190), (829,24), (853,630), (853,118), (853,734), (853,222)]
private def g7 : List Entry := [(857,106), (857,620), (857,236), (857,750), (877,804), (877,453), (877,423), (877,72), (881,655), (881,831), (881,49), (881,225), (929,153), (929,896), (929,32), (929,775), (937,917), (937,542), (937,394), (937,19), (941,84), (941,272), (941,668), (941,856), (953,146), (953,527), (953,425), (953,806), (977,611), (977,220), (977,756), (977,365), (997,913), (997,514), (997,482), (997,83)]
private def rows1000 : List Entry := [g0, g1, g2, g3, g4, g5, g6, g7].flatten
private def g8 : List Entry := [(1009,551), (1009,349), (1009,659), (1009,457), (1013,308), (1013,713), (1013,299), (1013,704), (1021,37), (1021,241), (1021,779), (1021,983), (1033,274), (1033,687), (1033,345), (1033,758), (1049,1006), (1049,796), (1049,252), (1049,42), (1061,732), (1061,944), (1061,116), (1061,328), (1069,723), (1069,509), (1069,559), (1069,345), (1093,927), (1093,271), (1093,821), (1093,165), (1097,1021), (1097,582), (1097,514), (1097,75), (1109,35), (1109,922), (1109,186), (1109,1073)]
private def g9 : List Entry := [(1117,21), (1117,691), (1117,425), (1117,1095), (1129,468), (1129,242), (1129,886), (1129,660), (1153,936), (1153,244), (1153,908), (1153,216), (1181,142), (1181,378), (1181,802), (1181,1038), (1193,734), (1193,18), (1193,1174), (1193,458), (1201,355), (1201,595), (1201,605), (1201,845), (1213,413), (1213,898), (1213,314), (1213,799), (1217,981), (1217,494), (1217,722), (1217,235), (1229,1046), (1229,800), (1229,428), (1229,182), (1237,1182), (1237,687), (1237,549), (1237,54)]
private def g10 : List Entry := [(1249,183), (1249,1182), (1249,66), (1249,1065), (1277,394), (1277,1160), (1277,116), (1277,882), (1289,854), (1289,596), (1289,692), (1289,434), (1297,522), (1297,3), (1297,1293), (1297,774), (1301,645), (1301,905), (1301,395), (1301,655), (1321,950), (1321,1214), (1321,106), (1321,370), (1361,1027), (1361,1299), (1361,61), (1361,333), (1373,341), (1373,890), (1373,482), (1373,1031), (1381,1141), (1381,36), (1381,1344), (1381,239), (1409,518), (1409,236), (1409,1172), (1409,890)]
private def g11 : List Entry := [(1429,795), (1429,509), (1429,919), (1429,633), (1433,232), (1433,805), (1433,627), (1433,1200), (1453,1357), (1453,485), (1453,967), (1453,95), (1481,1286), (1481,101), (1481,1379), (1481,194), (1489,126), (1489,1317), (1489,171), (1489,1362), (1493,640), (1493,1237), (1493,255), (1493,852), (1549,628), (1549,318), (1549,1230), (1549,920), (1553,121), (1553,742), (1553,810), (1553,1431), (1597,380), (1597,1338), (1597,258), (1597,1216), (1601,636), (1601,956), (1601,644), (1601,964)]
private def g12 : List Entry := [(1609,430), (1609,108), (1609,1500), (1609,1178), (1613,1116), (1613,148), (1613,1464), (1613,496), (1621,1313), (1621,16), (1621,1604), (1621,307), (1637,686), (1637,31), (1637,1605), (1637,950), (1657,575), (1657,1569), (1657,87), (1657,1081), (1669,979), (1669,645), (1669,1023), (1669,689), (1693,686), (1693,1363), (1693,329), (1693,1006), (1697,41), (1697,1059), (1697,637), (1697,1655), (1709,986), (1709,644), (1709,1064), (1709,722), (1721,219), (1721,563), (1721,1157), (1721,1501)]
private def g13 : List Entry := [(1733,1345), (1733,305), (1733,1427), (1733,387), (1741,876), (1741,1224), (1741,516), (1741,864), (1753,1506), (1753,454), (1753,1298), (1753,246), (1777,1166), (1777,455), (1777,1321), (1777,610), (1789,72), (1789,1503), (1789,285), (1789,1716), (1801,82), (1801,442), (1801,1358), (1801,1718), (1861,564), (1861,936), (1861,924), (1861,1296), (1873,1237), (1873,113), (1873,1759), (1873,635), (1877,201), (1877,1327), (1877,549), (1877,1675), (1889,911), (1889,533), (1889,1355), (1889,977)]
private def g14 : List Entry := [(1901,358), (1901,738), (1901,1162), (1901,1542), (1913,836), (1913,1601), (1913,311), (1913,1076), (1933,446), (1933,1219), (1933,713), (1933,1486), (1949,1033), (1949,643), (1949,1305), (1949,915), (1973,1012), (1973,1801), (1973,171), (1973,960), (1993,83), (1993,880), (1993,1112), (1993,1909), (1997,1556), (1997,757), (1997,1239), (1997,440), (2017,1031), (2017,224), (2017,1792), (2017,985), (2029,1722), (2029,1316), (2029,712), (2029,306), (2053,24), (2053,845), (2053,1207), (2053,2028)]
private def g15 : List Entry := [(2069,16), (2069,1671), (2069,397), (2069,2052), (2081,1238), (2081,1654), (2081,426), (2081,842), (2089,1383), (2089,965), (2089,1123), (2089,705), (2113,627), (2113,1472), (2113,640), (2113,1485), (2129,1740), (2129,1314), (2129,814), (2129,388), (2137,2107), (2137,1252), (2137,884), (2137,29), (2141,1112), (2141,1540), (2141,600), (2141,1028), (2153,884), (2153,1745), (2153,407), (2153,1268), (2161,201), (2161,633), (2161,1527), (2161,1959), (2213,1883), (2213,555), (2213,1657), (2213,329)]
private def g16 : List Entry := [(2221,809), (2221,1253), (2221,967), (2221,1411), (2237,2115), (2237,1220), (2237,1016), (2237,121), (2269,809), (2269,355), (2269,1913), (2269,1459), (2273,1847), (2273,483), (2273,1789), (2273,425), (2281,841), (2281,1297), (2281,983), (2281,1439), (2293,1774), (2293,398), (2293,1894), (2293,518), (2297,1644), (2297,725), (2297,1571), (2297,652), (2309,1778), (2309,1316), (2309,992), (2309,530), (2333,922), (2333,1855), (2333,477), (2333,1410), (2341,1623), (2341,2091), (2341,249), (2341,717)]
private def g17 : List Entry := [(2357,770), (2357,2184), (2357,172), (2357,1586), (2377,837), (2377,2263), (2377,113), (2377,1539), (2381,707), (2381,1183), (2381,1197), (2381,1673), (2389,210), (2389,2121), (2389,267), (2389,2178), (2393,336), (2393,1293), (2393,1099), (2393,2056), (2417,1874), (2417,907), (2417,1509), (2417,542), (2437,1422), (2437,447), (2437,1989), (2437,1014), (2441,1397), (2441,1885), (2441,555), (2441,1043), (2473,1674), (2473,190), (2473,2282), (2473,798), (2477,1825), (2477,834), (2477,1642), (2477,651)]
private def g18 : List Entry := [(2521,763), (2521,1267), (2521,1253), (2521,1757), (2549,800), (2549,290), (2549,2258), (2549,1748), (2557,1217), (2557,194), (2557,2362), (2557,1339), (2593,945), (2593,1982), (2593,610), (2593,1647), (2609,1787), (2609,1265), (2609,1343), (2609,821), (2617,328), (2617,1898), (2617,718), (2617,2288), (2621,571), (2621,1095), (2621,1525), (2621,2049), (2633,122), (2633,1175), (2633,1457), (2633,2510), (2657,249), (2657,1843), (2657,813), (2657,2407), (2677,480), (2677,2086), (2677,590), (2677,2196)]
private def g19 : List Entry := [(2689,961), (2689,423), (2689,2265), (2689,1727), (2693,183), (2693,1260), (2693,1432), (2693,2509), (2713,2530), (2713,902), (2713,1810), (2713,182), (2729,2293), (2729,1747), (2729,981), (2729,435), (2741,2258), (2741,65), (2741,2675), (2741,482), (2749,1713), (2749,1163), (2749,1585), (2749,1035), (2753,1572), (2753,2673), (2753,79), (2753,1180), (2777,574), (2777,2240), (2777,536), (2777,2202), (2789,853), (2789,295), (2789,2493), (2789,1935), (2797,219), (2797,1897), (2797,899), (2797,2577)]
private def g20 : List Entry := [(2801,1806), (2801,2366), (2801,434), (2801,994), (2833,2685), (2833,985), (2833,1847), (2833,147), (2837,1176), (2837,41), (2837,2795), (2837,1660), (2857,2767), (2857,1624), (2857,1232), (2857,89), (2861,692), (2861,1264), (2861,1596), (2861,2168), (2897,467), (2897,2205), (2897,691), (2897,2429), (2909,2239), (2909,1657), (2909,1251), (2909,669), (2917,1161), (2917,2911), (2917,5), (2917,1755), (2953,2830), (2953,1058), (2953,1894), (2953,122), (2957,1896), (2957,713), (2957,2243), (2957,1060)]
private def g21 : List Entry := [(2969,497), (2969,2872), (2969,96), (2969,2471), (3001,435), (3001,1035), (3001,1965), (3001,2565), (3037,2761), (3037,1546), (3037,1490), (3037,275), (3041,77), (3041,685), (3041,2355), (3041,2963), (3049,257), (3049,2696), (3049,352), (3049,2791), (3061,968), (3061,1580), (3061,1480), (3061,2092), (3089,887), (3089,269), (3089,2819), (3089,2201), (3109,2725), (3109,2103), (3109,1005), (3109,383), (3121,1568), (3121,2192), (3121,928), (3121,1552), (3137,1260), (3137,5), (3137,3131), (3137,1876)]
private def g22 : List Entry := [(3169,449), (3169,2984), (3169,184), (3169,2719), (3181,1880), (3181,2516), (3181,664), (3181,1300), (3209,48), (3209,2615), (3209,593), (3209,3160), (3217,3073), (3217,1786), (3217,1430), (3217,143), (3221,2553), (3221,3197), (3221,23), (3221,667), (3229,2176), (3229,1530), (3229,1698), (3229,1052), (3253,810), (3253,2111), (3253,1141), (3253,2442), (3257,2960), (3257,1657), (3257,1599), (3257,296), (3301,781), (3301,1441), (3301,1859), (3301,2519), (3313,2278), (3313,290), (3313,3022), (3313,1034)]
private def g23 : List Entry := [(3329,1837), (3329,1171), (3329,2157), (3329,1491), (3361,1434), (3361,2106), (3361,1254), (3361,1926), (3373,1122), (3373,2471), (3373,901), (3373,2250), (3389,543), (3389,3254), (3389,134), (3389,2845), (3413,1559), (3413,2924), (3413,488), (3413,1853), (3433,1551), (3433,2924), (3433,508), (3433,1881), (3449,2871), (3449,2181), (3449,1267), (3449,577), (3457,2003), (3457,620), (3457,2836), (3457,1453), (3461,2277), (3461,2969), (3461,491), (3461,1183), (3469,940), (3469,246), (3469,3222), (3469,2528)]
private def g24 : List Entry := [(3517,3457), (3517,2050), (3517,1466), (3517,59), (3529,2742), (3529,2036), (3529,1492), (3529,786), (3533,761), (3533,2174), (3533,1358), (3533,2771), (3541,2039), (3541,2747), (3541,793), (3541,1501), (3557,261), (3557,2395), (3557,1161), (3557,3295), (3581,36), (3581,752), (3581,2828), (3581,3544), (3593,2630), (3593,474), (3593,3118), (3593,962), (3613,1075), (3613,2520), (3613,1092), (3613,2537), (3617,123), (3617,2293), (3617,1323), (3617,3493), (3637,466), (3637,2648), (3637,988), (3637,3170)]
private def g25 : List Entry := [(3673,2104), (3673,3573), (3673,99), (3673,1568), (3677,1969), (3677,498), (3677,3178), (3677,1707), (3697,3440), (3697,1961), (3697,1735), (3697,256), (3701,982), (3701,1722), (3701,1978), (3701,2718), (3709,2015), (3709,1273), (3709,2435), (3709,1693), (3733,458), (3733,1951), (3733,1781), (3733,3274), (3761,60), (3761,812), (3761,2948), (3761,3700), (3769,521), (3769,3536), (3769,232), (3769,3247), (3793,2735), (3793,459), (3793,3333), (3793,1057), (3797,2963), (3797,1444), (3797,2352), (3797,833)]
private def g26 : List Entry := [(3821,3094), (3821,37), (3821,3783), (3821,726), (3833,419), (3833,1952), (3833,1880), (3833,3413), (3853,1286), (3853,2827), (3853,1025), (3853,2566), (3877,2376), (3877,825), (3877,3051), (3877,1500), (3881,2736), (3881,3512), (3881,368), (3881,1144), (3889,45), (3889,3156), (3889,732), (3889,3843), (3917,2658), (3917,1091), (3917,2825), (3917,1258), (3929,808), (3929,22), (3929,3906), (3929,3120), (3989,2840), (3989,2042), (3989,1946), (3989,1148)]
private def rows4000 : List Entry := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26].flatten
private def g27 : List Entry := [(4001,1110), (4001,1910), (4001,2090), (4001,2890), (4013,3333), (4013,925), (4013,3087), (4013,679), (4021,2742), (4021,3546), (4021,474), (4021,1278), (4049,88), (4049,3327), (4049,721), (4049,3960), (4057,591), (4057,3025), (4057,1031), (4057,3465), (4073,2091), (4073,3720), (4073,352), (4073,1981), (4093,2152), (4093,3789), (4093,303), (4093,1940), (4129,502), (4129,3805), (4129,323), (4129,3626), (4133,3646), (4133,1166), (4133,2966), (4133,486), (4153,3071), (4153,579), (4153,3573), (4153,1081)]
private def g28 : List Entry := [(4157,3917), (4157,2254), (4157,1902), (4157,239), (4177,1207), (4177,3713), (4177,463), (4177,2969), (4201,115), (4201,955), (4201,3245), (4201,4085), (4217,1917), (4217,230), (4217,3986), (4217,2299), (4229,3591), (4229,2745), (4229,1483), (4229,637), (4241,104), (4241,952), (4241,3288), (4241,4136), (4253,481), (4253,2182), (4253,2070), (4253,3771), (4261,1350), (4261,2202), (4261,2058), (4261,2910), (4273,3538), (4273,974), (4273,3298), (4273,734), (4289,3378), (4289,2520), (4289,1768), (4289,910)]
private def g29 : List Entry := [(4297,2775), (4297,1056), (4297,3240), (4297,1521), (4337,1823), (4337,88), (4337,4248), (4337,2513), (4349,3418), (4349,2548), (4349,1800), (4349,930), (4357,1749), (4357,6), (4357,4350), (4357,2607), (4373,190), (4373,1939), (4373,2433), (4373,4182), (4397,3128), (4397,1369), (4397,3027), (4397,1268), (4409,1730), (4409,848), (4409,3560), (4409,2678), (4421,979), (4421,1863), (4421,2557), (4421,3441), (4441,3767), (4441,214), (4441,4226), (4441,673), (4457,703), (4457,3377), (4457,1079), (4457,3753)]
private def g30 : List Entry := [(4481,3612), (4481,27), (4481,4453), (4481,868), (4493,3822), (4493,1126), (4493,3366), (4493,670), (4513,1363), (4513,3168), (4513,1344), (4513,3149), (4517,147), (4517,2857), (4517,1659), (4517,4369), (4549,2855), (4549,1945), (4549,2603), (4549,1693), (4561,3884), (4561,235), (4561,4325), (4561,676), (4597,2511), (4597,672), (4597,3924), (4597,2085), (4621,2757), (4621,3681), (4621,939), (4621,1863), (4637,1650), (4637,4432), (4637,204), (4637,2986), (4649,1114), (4649,184), (4649,4464), (4649,3534)]
private def g31 : List Entry := [(4657,3534), (4657,1671), (4657,2985), (4657,1122), (4673,4006), (4673,1202), (4673,3470), (4673,666), (4721,3474), (4721,4418), (4721,302), (4721,1246), (4729,609), (4729,4392), (4729,336), (4729,4119), (4733,4349), (4733,1509), (4733,3223), (4733,383), (4789,2246), (4789,1288), (4789,3500), (4789,2542), (4793,3982), (4793,1106), (4793,3686), (4793,810), (4801,3220), (4801,4180), (4801,620), (4801,1580), (4813,1738), (4813,3663), (4813,1149), (4813,3074), (4817,4464), (4817,2537), (4817,2279), (4817,352)]
private def g32 : List Entry := [(4861,3353), (4861,4325), (4861,535), (4861,1507), (4877,4317), (4877,2366), (4877,2510), (4877,559), (4889,3006), (4889,2028), (4889,2860), (4889,1882), (4909,1311), (4909,329), (4909,4579), (4909,3597), (4933,119), (4933,2092), (4933,2840), (4933,4813), (4937,4358), (4937,2383), (4937,2553), (4937,578), (4957,2514), (4957,531), (4957,4425), (4957,2442), (4969,4861), (4969,3867), (4969,1101), (4969,107), (4973,3503), (4973,519), (4973,4453), (4973,1469), (4993,1014), (4993,3011), (4993,1981), (4993,3978)]
private def g33 : List Entry := [(5009,3452), (5009,2450), (5009,2558), (5009,1556), (5021,3378), (5021,4382), (5021,638), (5021,1642), (5077,2960), (5077,929), (5077,4147), (5077,2116), (5081,1257), (5081,2273), (5081,2807), (5081,3823), (5101,2540), (5101,3560), (5101,1540), (5101,2560), (5113,1331), (5113,3376), (5113,1736), (5113,3781), (5153,3584), (5153,492), (5153,4660), (5153,1568), (5189,4944), (5189,3906), (5189,1282), (5189,244), (5197,4480), (5197,2401), (5197,2795), (5197,716), (5209,3957), (5209,2915), (5209,2293), (5209,1251)]
private def g34 : List Entry := [(5233,3888), (5233,748), (5233,4484), (5233,1344), (5237,2655), (5237,560), (5237,4676), (5237,2581), (5261,443), (5261,1495), (5261,3765), (5261,4817), (5273,94), (5273,2203), (5273,3069), (5273,5178), (5281,695), (5281,1751), (5281,3529), (5281,4585), (5297,1820), (5297,4998), (5297,298), (5297,3476), (5309,180), (5309,4427), (5309,881), (5309,5128), (5333,4529), (5333,1329), (5333,4003), (5333,803), (5381,2864), (5381,3940), (5381,1440), (5381,2516), (5393,1684), (5393,3841), (5393,1551), (5393,3708)]
private def g35 : List Entry := [(5413,498), (5413,2663), (5413,2749), (5413,4914), (5417,3213), (5417,1046), (5417,4370), (5417,2203), (5437,1024), (5437,4286), (5437,1150), (5437,4412), (5441,1333), (5441,2421), (5441,3019), (5441,4107), (5449,608), (5449,4967), (5449,481), (5449,4840), (5477,7), (5477,3293), (5477,2183), (5477,5469), (5501,5062), (5501,661), (5501,4839), (5501,438), (5521,5045), (5521,628), (5521,4892), (5521,475), (5557,4693), (5557,2470), (5557,3086), (5557,863), (5569,5109), (5569,3995), (5569,1573), (5569,459)]
private def g36 : List Entry := [(5573,3699), (5573,355), (5573,5217), (5573,1873), (5581,414), (5581,1530), (5581,4050), (5581,5166), (5641,1549), (5641,2677), (5641,2963), (5641,4091), (5653,4553), (5653,1161), (5653,4491), (5653,1099), (5657,1298), (5657,4692), (5657,964), (5657,4358), (5669,1238), (5669,104), (5669,5564), (5669,4430), (5689,925), (5689,5476), (5689,212), (5689,4763), (5693,4104), (5693,688), (5693,5004), (5693,1588), (5701,5092), (5701,531), (5701,5169), (5701,608), (5717,5475), (5717,3188), (5717,2528), (5717,241)]
private def g37 : List Entry := [(5737,2407), (5737,112), (5737,5624), (5737,3329), (5741,910), (5741,2058), (5741,3682), (5741,4830), (5749,5668), (5749,4518), (5749,1230), (5749,80), (5801,5106), (5801,465), (5801,5335), (5801,694), (5813,3567), (5813,79), (5813,5733), (5813,2245), (5821,1288), (5821,2452), (5821,3368), (5821,4532), (5849,3208), (5849,2038), (5849,3810), (5849,2640), (5857,1040), (5857,4554), (5857,1302), (5857,4816), (5861,4613), (5861,5785), (5861,75), (5861,1247), (5869,4799), (5869,3625), (5869,2243), (5869,1069)]
private def g38 : List Entry := [(5881,3638), (5881,4814), (5881,1066), (5881,2242), (5897,1823), (5897,5361), (5897,535), (5897,4073), (5953,4407), (5953,835), (5953,5117), (5953,1545), (5981,4318), (5981,5514), (5981,466), (5981,1662), (6029,4400), (6029,3194), (6029,2834), (6029,1628), (6037,3887), (6037,1472), (6037,4564), (6037,2149), (6053,927), (6053,3348), (6053,2704), (6053,5125), (6073,252), (6073,2681), (6073,3391), (6073,5820), (6089,563), (6089,5434), (6089,654), (6089,5525), (6101,4295), (6101,5515), (6101,585), (6101,1805)]
private def g39 : List Entry := [(6113,502), (6113,2947), (6113,3165), (6113,5610), (6121,4026), (6121,5250), (6121,870), (6121,2094), (6133,1753), (6133,4206), (6133,1926), (6133,4379), (6173,5800), (6173,2096), (6173,4076), (6173,372), (6197,820), (6197,4538), (6197,1658), (6197,5376), (6217,3967), (6217,1480), (6217,4736), (6217,2249), (6221,2998), (6221,4242), (6221,1978), (6221,3222), (6229,2969), (6229,1723), (6229,4505), (6229,3259), (6257,158), (6257,3912), (6257,2344), (6257,6098), (6269,5794), (6269,4540), (6269,1728), (6269,474)]
private def g40 : List Entry := [(6277,1986), (6277,5752), (6277,524), (6277,4290), (6301,218), (6301,1478), (6301,4822), (6301,6082), (6317,2091), (6317,5881), (6317,435), (6317,4225), (6329,3386), (6329,2120), (6329,4208), (6329,2942), (6337,3784), (6337,1249), (6337,5087), (6337,2552), (6353,1131), (6353,3672), (6353,2680), (6353,5221), (6361,2083), (6361,3355), (6361,3005), (6361,4277), (6373,449), (6373,2998), (6373,3374), (6373,5923), (6389,2346), (6389,1068), (6389,5320), (6389,4042), (6397,3968), (6397,1409), (6397,4987), (6397,2428)]
private def g41 : List Entry := [(6421,5861), (6421,724), (6421,5696), (6421,559), (6449,185), (6449,5344), (6449,1104), (6449,6263), (6469,2238), (6469,944), (6469,5524), (6469,4230), (6473,1475), (6473,4064), (6473,2408), (6473,4997), (6481,3313), (6481,4609), (6481,1871), (6481,3167), (6521,236), (6521,1540), (6521,4980), (6521,6284), (6529,3033), (6529,1727), (6529,4801), (6529,3495), (6553,6234), (6553,2302), (6553,4250), (6553,318), (6569,2931), (6569,1617), (6569,4951), (6569,3637), (6577,2468), (6577,6414), (6577,162), (6577,4108)]
private def g42 : List Entry := [(6581,4879), (6581,6195), (6581,385), (6581,1701), (6637,5592), (6637,2937), (6637,3699), (6637,1044), (6653,2736), (6653,5397), (6653,1255), (6653,3916), (6661,4062), (6661,5394), (6661,1266), (6661,2598), (6673,4427), (6673,423), (6673,6249), (6673,2245), (6689,4406), (6689,3068), (6689,3620), (6689,2282), (6701,2182), (6701,3522), (6701,3178), (6701,4518), (6709,3810), (6709,2468), (6709,4240), (6709,2898), (6733,6281), (6733,2241), (6733,4491), (6733,451), (6737,434), (6737,4476), (6737,2260), (6737,6302)]
private def g43 : List Entry := [(6761,5907), (6761,498), (6761,6262), (6761,853), (6781,6003), (6781,578), (6781,6202), (6781,777), (6793,3467), (6793,6184), (6793,608), (6793,3325), (6829,1525), (6829,159), (6829,6669), (6829,5303), (6833,6280), (6833,2180), (6833,4652), (6833,552), (6841,6319), (6841,846), (6841,5994), (6841,521), (6857,3979), (6857,1236), (6857,5620), (6857,2877), (6869,5395), (6869,4021), (6869,2847), (6869,1473), (6917,665), (6917,4815), (6917,2101), (6917,6251), (6949,2686), (6949,1296), (6949,5652), (6949,4262)]
private def g44 : List Entry := [(6961,34), (6961,1426), (6961,5534), (6961,6926), (6977,2299), (6977,6485), (6977,491), (6977,4677), (6997,6817), (6997,4018), (6997,2978), (6997,179), (7001,1280), (7001,2680), (7001,4320), (7001,5720), (7013,5858), (7013,1650), (7013,5362), (7013,1154), (7057,2814), (7057,7048), (7057,8), (7057,4242), (7069,5636), (7069,4222), (7069,2846), (7069,1432), (7109,30), (7109,5717), (7109,1391), (7109,7078), (7121,1346), (7121,2770), (7121,4350), (7121,5774), (7129,2165), (7129,739), (7129,6389), (7129,4963)]
private def g45 : List Entry := [(7177,4827), (7177,1956), (7177,5220), (7177,2349), (7193,4938), (7193,622), (7193,6570), (7193,2254), (7213,521), (7213,3406), (7213,3806), (7213,6691), (7229,6140), (7229,4694), (7229,2534), (7229,1088), (7237,4592), (7237,1697), (7237,5539), (7237,2644), (7253,3405), (7253,6306), (7253,946), (7253,3847), (7297,2544), (7297,6922), (7297,374), (7297,4752), (7309,2464), (7309,1002), (7309,6306), (7309,4844), (7321,2208), (7321,3672), (7321,3648), (7321,5112), (7333,3957), (7333,6890), (7333,442), (7333,3375)]
private def g46 : List Entry := [(7349,5350), (7349,3880), (7349,3468), (7349,1998), (7369,2271), (7369,797), (7369,6571), (7369,5097), (7393,975), (7393,3932), (7393,3460), (7393,6417), (7417,1015), (7417,5465), (7417,1951), (7417,6401), (7433,6591), (7433,2131), (7433,5301), (7433,841), (7457,5347), (7457,2364), (7457,5092), (7457,2109), (7477,4651), (7477,1660), (7477,5816), (7477,2825), (7481,4629), (7481,6125), (7481,1355), (7481,2851), (7489,3585), (7489,2087), (7489,5401), (7489,3903), (7517,6424), (7517,3417), (7517,4099), (7517,1092)]
private def g47 : List Entry := [(7529,997), (7529,7020), (7529,508), (7529,6531), (7537,3873), (7537,858), (7537,6678), (7537,3663), (7541,5565), (7541,7073), (7541,467), (7541,1975), (7549,5577), (7549,4067), (7549,3481), (7549,1971), (7561,1048), (7561,2560), (7561,5000), (7561,6512), (7573,6441), (7573,1897), (7573,5675), (7573,1131), (7577,1361), (7577,5907), (7577,1669), (7577,6215), (7589,4880), (7589,3362), (7589,4226), (7589,2708), (7621,4776), (7621,6300), (7621,1320), (7621,2844), (7649,2058), (7649,528), (7649,7120), (7649,5590)]
private def g48 : List Entry := [(7669,2838), (7669,1304), (7669,6364), (7669,4830), (7673,5343), (7673,739), (7673,6933), (7673,2329), (7681,5038), (7681,6574), (7681,1106), (7681,2642), (7717,476), (7717,5106), (7717,2610), (7717,7240), (7741,2002), (7741,3550), (7741,4190), (7741,5738), (7753,2070), (7753,5171), (7753,2581), (7753,5682), (7757,6124), (7757,3021), (7757,4735), (7757,1632), (7789,5893), (7789,4335), (7789,3453), (7789,1895), (7793,221), (7793,3338), (7793,4454), (7793,7571), (7817,2870), (7817,7560), (7817,256), (7817,4946)]
private def g49 : List Entry := [(7829,6842), (7829,5276), (7829,2552), (7829,986), (7841,4724), (7841,6292), (7841,1548), (7841,3116), (7853,609), (7853,3750), (7853,4102), (7853,7243), (7873,6657), (7873,1933), (7873,5939), (7873,1215), (7877,1543), (7877,6269), (7877,1607), (7877,6333), (7901,7566), (7901,1245), (7901,6655), (7901,334), (7933,6051), (7933,1291), (7933,6641), (7933,1881), (7937,4958), (7937,1783), (7937,6153), (7937,2978), (7949,4042), (7949,2452), (7949,5496), (7949,3906), (7993,6605), (7993,1809), (7993,6183), (7993,1387)]
private def g50 : List Entry := [(8009,2374), (8009,772), (8009,7236), (8009,5634), (8017,620), (8017,5430), (8017,2586), (8017,7396), (8053,6405), (8053,1573), (8053,6479), (8053,1647), (8069,2954), (8069,1340), (8069,6728), (8069,5114), (8081,3626), (8081,5242), (8081,2838), (8081,4454), (8089,2197), (8089,579), (8089,7509), (8089,5891), (8093,6168), (8093,1312), (8093,6780), (8093,1924), (8101,3249), (8101,4869), (8101,3231), (8101,4851), (8117,638), (8117,5508), (8117,2608), (8117,7478), (8161,4876), (8161,6508), (8161,1652), (8161,3284)]
private def g51 : List Entry := [(8209,5552), (8209,3910), (8209,4298), (8209,2656), (8221,7024), (8221,447), (8221,7773), (8221,1196), (8233,8147), (8233,3207), (8233,5025), (8233,85), (8237,2442), (8237,7384), (8237,852), (8237,5794), (8269,7506), (8269,5852), (8269,2416), (8269,762), (8273,3525), (8273,6834), (8273,1438), (8273,4747), (8293,882), (8293,4199), (8293,4093), (8293,7410), (8297,1039), (8297,6017), (8297,2279), (8297,7257), (8317,7622), (8317,4295), (8317,4021), (8317,694), (8329,7640), (8329,5974), (8329,2354), (8329,688)]
private def g52 : List Entry := [(8353,1939), (8353,5280), (8353,3072), (8353,6413), (8369,1740), (8369,66), (8369,8302), (8369,6628), (8377,1708), (8377,6734), (8377,1642), (8377,6668), (8389,5527), (8389,3849), (8389,4539), (8389,2861), (8429,5276), (8429,3590), (8429,4838), (8429,3152), (8461,8282), (8461,1513), (8461,6947), (8461,178), (8501,2998), (8501,4698), (8501,3802), (8501,5502), (8513,7541), (8513,2433), (8513,6079), (8513,971), (8521,7077), (8521,260), (8521,8260), (8521,1443), (8537,5816), (8537,2401), (8537,6135), (8537,2720)]
private def g53 : List Entry := [(8573,2352), (8573,5781), (8573,2791), (8573,6220), (8581,4277), (8581,5993), (8581,2587), (8581,4303), (8597,4926), (8597,1487), (8597,7109), (8597,3670), (8609,5348), (8609,3626), (8609,4982), (8609,3260), (8629,8178), (8629,6452), (8629,2176), (8629,450), (8641,1022), (8641,2750), (8641,5890), (8641,7618), (8669,8281), (8669,6547), (8669,2121), (8669,387), (8677,2999), (8677,8205), (8677,471), (8677,5677), (8681,3949), (8681,5685), (8681,2995), (8681,4731), (8689,6488), (8689,4750), (8689,3938), (8689,2200)]
private def g54 : List Entry := [(8693,3072), (8693,6549), (8693,2143), (8693,5620), (8713,543), (8713,4028), (8713,4684), (8713,8169), (8737,3068), (8737,8310), (8737,426), (8737,5668), (8741,3164), (8741,4912), (8741,3828), (8741,5576), (8753,4633), (8753,8134), (8753,618), (8753,4119), (8761,5303), (8761,7055), (8761,1705), (8761,3457), (8821,6204), (8821,7968), (8821,852), (8821,2616), (8837,3525), (8837,8827), (8837,9), (8837,5311), (8849,299), (8849,7378), (8849,1470), (8849,8549), (8861,4251), (8861,6023), (8861,2837), (8861,4609)]
private def g55 : List Entry := [(8893,1174), (8893,4731), (8893,4161), (8893,7718), (8929,342), (8929,7485), (8929,1443), (8929,8586), (8933,1710), (8933,5283), (8933,3649), (8933,7222), (8941,3268), (8941,5056), (8941,3884), (8941,5672), (8969,5330), (8969,3536), (8969,5432), (8969,3638), (9001,6424), (9001,8224), (9001,776), (9001,2576), (9013,1968), (9013,5573), (9013,3439), (9013,7044), (9029,7679), (9029,5873), (9029,3155), (9029,1349), (9041,7004), (9041,8812), (9041,228), (9041,2036), (9049,7375), (9049,5565), (9049,3483), (9049,1673)]
private def g56 : List Entry := [(9109,8910), (9109,7088), (9109,2020), (9109,198), (9133,1453), (9133,5106), (9133,4026), (9133,7679), (9137,9008), (9137,5353), (9137,3783), (9137,128), (9157,2967), (9157,8461), (9157,695), (9157,6189), (9161,7932), (9161,603), (9161,8557), (9161,1228), (9173,5252), (9173,8921), (9173,251), (9173,3920), (9181,948), (9181,2784), (9181,6396), (9181,8232), (9209,1876), (9209,34), (9209,9174), (9209,7332), (9221,3358), (9221,5202), (9221,4018), (9221,5862), (9241,4803), (9241,6651), (9241,2589), (9241,4437)]
private def g57 : List Entry := [(9257,2667), (9257,8221), (9257,1035), (9257,6589), (9277,5477), (9277,1766), (9277,7510), (9277,3799), (9281,9222), (9281,1797), (9281,7483), (9281,58), (9293,1810), (9293,5527), (9293,3765), (9293,7482), (9337,340), (9337,5942), (9337,3394), (9337,8996), (9341,1604), (9341,3472), (9341,5868), (9341,7736), (9349,6908), (9349,5038), (9349,4310), (9349,2440), (9377,5341), (9377,1590), (9377,7786), (9377,4035), (9397,5823), (9397,2064), (9397,7332), (9397,3573), (9413,2348), (9413,6113), (9413,3299), (9413,7064)]
private def g58 : List Entry := [(9421,3056), (9421,4940), (9421,4480), (9421,6364), (9433,5558), (9433,9331), (9433,101), (9433,3874), (9437,1804), (9437,7466), (9437,1970), (9437,7632), (9461,3935), (9461,5827), (9461,3633), (9461,5525), (9473,3906), (9473,7695), (9473,1777), (9473,5566), (9497,3736), (9497,9434), (9497,62), (9497,5760), (9521,4022), (9521,5926), (9521,3594), (9521,5498), (9533,6475), (9533,755), (9533,8777), (9533,3057), (9601,7640), (9601,9560), (9601,40), (9601,1960), (9613,6405), (9613,637), (9613,8975), (9613,3207)]
private def g59 : List Entry := [(9629,3468), (9629,1542), (9629,8086), (9629,6160), (9649,1049), (9649,8768), (9649,880), (9649,8599), (9661,4844), (9661,6776), (9661,2884), (9661,4816), (9677,5672), (9677,1801), (9677,7875), (9677,4004), (9689,7972), (9689,6034), (9689,3654), (9689,1716), (9697,1125), (9697,6943), (9697,2753), (9697,8571), (9721,8217), (9721,440), (9721,9280), (9721,1503), (9733,702), (9733,4595), (9733,5137), (9733,9030), (9749,9713), (9749,7763), (9749,1985), (9749,35), (9769,1476), (9769,9291), (9769,477), (9769,8292)]
private def g60 : List Entry := [(9781,8922), (9781,1097), (9781,8683), (9781,858), (9817,8587), (9817,4660), (9817,5156), (9817,1229), (9829,130), (9829,7993), (9829,1835), (9829,9698), (9833,53), (9833,3986), (9833,5846), (9833,9779), (9857,7863), (9857,3920), (9857,5936), (9857,1993), (9901,4060), (9901,6040), (9901,3860), (9901,5840), (9929,8153), (9929,6167), (9929,3761), (9929,1775), (9941,2996), (9941,4984), (9941,4956), (9941,6944), (9949,9208), (9949,7218), (9949,2730), (9949,740), (9973,3709), (9973,7698), (9973,2274), (9973,6263)]
private def g61 : List Entry := [(10009,9338), (10009,7336), (10009,2672), (10009,670), (10037,4691), (10037,676), (10037,9360), (10037,5345), (10061,2472), (10061,4484), (10061,5576), (10061,7588), (10069,5578), (10069,3564), (10069,6504), (10069,4490), (10093,3798), (10093,7835), (10093,2257), (10093,6294), (10133,2202), (10133,6255), (10133,3877), (10133,7930), (10141,6967), (10141,8995), (10141,1145), (10141,3173), (10169,5318), (10169,3284), (10169,6884), (10169,4850), (10177,4399), (10177,328), (10177,9848), (10177,5777), (10181,4222), (10181,6258), (10181,3922), (10181,5958)]
private def g62 : List Entry := [(10193,546), (10193,4623), (10193,5569), (10193,9646), (10253,10129), (10253,3977), (10253,6275), (10253,123), (10273,1086), (10273,5195), (10273,5077), (10273,9186), (10289,9805), (10289,7747), (10289,2541), (10289,483), (10301,4222), (10301,6282), (10301,4018), (10301,6078), (10313,1199), (10313,5324), (10313,4988), (10313,9113), (10321,4845), (10321,6909), (10321,3411), (10321,5475), (10333,2372), (10333,6505), (10333,3827), (10333,7960), (10337,1308), (10337,7510), (10337,2826), (10337,9028), (10357,1487), (10357,7701), (10357,2655), (10357,8869)]
private def g63 : List Entry := [(10369,4575), (10369,2501), (10369,7867), (10369,5793), (10429,3752), (10429,1666), (10429,8762), (10429,6676), (10433,7335), (10433,1075), (10433,9357), (10433,3097), (10453,1793), (10453,5974), (10453,4478), (10453,8659), (10457,2940), (10457,9214), (10457,1242), (10457,7516), (10477,5037), (10477,846), (10477,9630), (10477,5439), (10501,8272), (10501,10372), (10501,128), (10501,2228), (10513,3139), (10513,7344), (10513,3168), (10513,7373), (10529,7233), (10529,5127), (10529,5401), (10529,3295), (10589,6079), (10589,3961), (10589,6627), (10589,4509)]
private def g64 : List Entry := [(10597,80), (10597,6438), (10597,4158), (10597,10516), (10601,9488), (10601,1007), (10601,9593), (10601,1112), (10613,2658), (10613,6903), (10613,3709), (10613,7954), (10657,5578), (10657,1315), (10657,9341), (10657,5078), (10709,9960), (10709,7818), (10709,2890), (10709,748), (10729,6040), (10729,3894), (10729,6834), (10729,4688), (10733,2198), (10733,6491), (10733,4241), (10733,8534), (10753,5825), (10753,10126), (10753,626), (10753,4927), (10781,4075), (10781,6231), (10781,4549), (10781,6705), (10789,10198), (10789,8040), (10789,2748), (10789,590)]
private def g65 : List Entry := [(10837,1826), (10837,8328), (10837,2508), (10837,9010), (10853,7854), (10853,1342), (10853,9510), (10853,2998), (10861,820), (10861,2992), (10861,7868), (10861,10040), (10889,9296), (10889,7118), (10889,3770), (10889,1592), (10909,6751), (10909,4569), (10909,6339), (10909,4157), (10937,6362), (10937,1987), (10937,8949), (10937,4574), (10949,2897), (10949,707), (10949,10241), (10949,8051), (10957,8411), (10957,4028), (10957,6928), (10957,2545), (10973,593), (10973,4982), (10973,5990), (10973,10379), (10993,9681), (10993,3085), (10993,7907), (10993,1311)]
private def g66 : List Entry := [(11057,7404), (11057,2981), (11057,8075), (11057,3652), (11069,7266), (11069,5052), (11069,6016), (11069,3802), (11093,2369), (11093,6806), (11093,4286), (11093,8723), (11113,3781), (11113,8226), (11113,2886), (11113,7331), (11117,9294), (11117,4847), (11117,6269), (11117,1822), (11149,5730), (11149,3500), (11149,7648), (11149,5418), (11161,10449), (11161,1520), (11161,9640), (11161,711), (11173,7049), (11173,345), (11173,10827), (11173,4123), (11177,6824), (11177,2353), (11177,8823), (11177,4352), (11197,9351), (11197,4872), (11197,6324), (11197,1845)]
private def g67 : List Entry := [(11213,3514), (11213,7999), (11213,3213), (11213,7698), (11257,5574), (11257,1071), (11257,10185), (11257,5682), (11261,5407), (11261,7659), (11261,3601), (11261,5853), (11273,9741), (11273,2977), (11273,8295), (11273,1531), (11317,6288), (11317,1761), (11317,9555), (11317,5028), (11321,2317), (11321,4581), (11321,6739), (11321,9003), (11329,9039), (11329,6773), (11329,4555), (11329,2289), (11353,9497), (11353,2685), (11353,8667), (11353,1855), (11369,7128), (11369,4854), (11369,6514), (11369,4240), (11393,7853), (11393,1017), (11393,10375), (11393,3539)]
private def g68 : List Entry := [(11437,9867), (11437,5292), (11437,6144), (11437,1569), (11489,1086), (11489,10277), (11489,1211), (11489,10402), (11497,159), (11497,7057), (11497,4439), (11497,11337), (11549,1964), (11549,11203), (11549,345), (11549,9584), (11593,3380), (11593,8017), (11593,3575), (11593,8212), (11597,1586), (11597,8544), (11597,3052), (11597,10010), (11617,9862), (11617,5215), (11617,6401), (11617,1754), (11621,4040), (11621,6364), (11621,5256), (11621,7580), (11633,3162), (11633,7815), (11633,3817), (11633,8470), (11657,2813), (11657,9807), (11657,1849), (11657,8843)]
private def g69 : List Entry := [(11677,5783), (11677,1112), (11677,10564), (11677,5893), (11681,11225), (11681,1880), (11681,9800), (11681,455), (11689,465), (11689,9816), (11689,1872), (11689,11223), (11701,9405), (11701,44), (11701,11656), (11701,2295), (11717,4449), (11717,11479), (11717,237), (11717,7267), (11777,7598), (11777,2887), (11777,8889), (11777,4178), (11789,2812), (11789,454), (11789,11334), (11789,8976), (11801,1799), (11801,4159), (11801,7641), (11801,10001), (11813,301), (11813,5026), (11813,6786), (11813,11511), (11821,3953), (11821,6317), (11821,5503), (11821,7867)]
private def g70 : List Entry := [(11833,6190), (11833,10923), (11833,909), (11833,5642), (11897,3274), (11897,10412), (11897,1484), (11897,8622), (11909,5549), (11909,3167), (11909,8741), (11909,6359), (11933,5152), (11933,9925), (11933,2007), (11933,6780), (11941,4223), (11941,6611), (11941,5329), (11941,7717), (11953,8577), (11953,1405), (11953,10547), (11953,3375), (11969,8065), (11969,5671), (11969,6297), (11969,3903), (11981,3473), (11981,5869), (11981,6111), (11981,8507), (12037,3269), (12037,10491), (12037,1545), (12037,8767), (12041,1169), (12041,3577), (12041,8463), (12041,10871)]
private def g71 : List Entry := [(12049,8170), (12049,5760), (12049,6288), (12049,3878), (12073,1425), (12073,6254), (12073,5818), (12073,10647), (12097,3816), (12097,11074), (12097,1022), (12097,8280), (12101,4829), (12101,7249), (12101,4851), (12101,7271), (12109,11305), (12109,8883), (12109,3225), (12109,803), (12113,7617), (12113,349), (12113,11763), (12113,4495), (12149,5555), (12149,3125), (12149,9023), (12149,6593), (12157,12086), (12157,7223), (12157,4933), (12157,70), (12161,8013), (12161,10445), (12161,1715), (12161,4147), (12197,10229), (12197,5350), (12197,6846), (12197,1967)]
private def g72 : List Entry := [(12241,7255), (12241,9703), (12241,2537), (12241,4985), (12253,5129), (12253,10030), (12253,2222), (12253,7123), (12269,12079), (12269,9625), (12269,2643), (12269,189), (12277,1655), (12277,9021), (12277,3255), (12277,10621), (12281,4236), (12281,6692), (12281,5588), (12281,8044), (12289,6292), (12289,3834), (12289,8454), (12289,5996), (12301,7405), (12301,9865), (12301,2435), (12301,4895), (12329,10279), (12329,7813), (12329,4515), (12329,2049), (12373,8985), (12373,1561), (12373,10811), (12373,3387), (12377,870), (12377,8296), (12377,4080), (12377,11506)]
private def g73 : List Entry := [(12401,11793), (12401,1872), (12401,10528), (12401,607), (12409,3912), (12409,1430), (12409,10978), (12409,8496), (12413,7916), (12413,468), (12413,11944), (12413,4496), (12421,6087), (12421,8571), (12421,3849), (12421,6333), (12433,8446), (12433,986), (12433,11446), (12433,3986), (12437,3398), (12437,10860), (12437,1576), (12437,9038), (12457,4411), (12457,11885), (12457,571), (12457,8045), (12473,12356), (12473,4872), (12473,7600), (12473,116), (12497,8351), (12497,3352), (12497,9144), (12497,4145), (12517,9923), (12517,4916), (12517,7600), (12517,2593)]
private def g74 : List Entry := [(12541,9793), (12541,12301), (12541,239), (12541,2747), (12553,11712), (12553,4180), (12553,8372), (12553,840), (12569,8046), (12569,5532), (12569,7036), (12569,4522), (12577,1178), (12577,8724), (12577,3852), (12577,11398), (12589,1916), (12589,11987), (12589,601), (12589,10672), (12601,11958), (12601,1877), (12601,10723), (12601,642), (12613,4884), (12613,9929), (12613,2683), (12613,7728), (12637,555), (12637,8137), (12637,4499), (12637,12081), (12641,3776), (12641,6304), (12641,6336), (12641,8864), (12653,10878), (12653,3286), (12653,9366), (12653,1774)]
private def g75 : List Entry := [(12689,2303), (12689,12454), (12689,234), (12689,10385), (12697,2711), (12697,10329), (12697,2367), (12697,9985), (12713,1759), (12713,6844), (12713,5868), (12713,10953), (12721,5661), (12721,8205), (12721,4515), (12721,7059), (12757,1504), (12757,9158), (12757,3598), (12757,11252), (12781,5581), (12781,8137), (12781,4643), (12781,7199), (12809,4060), (12809,1498), (12809,11310), (12809,8748), (12821,10458), (12821,201), (12821,12619), (12821,2362), (12829,9598), (12829,7032), (12829,5796), (12829,3230), (12841,2111), (12841,4679), (12841,8161), (12841,10729)]
private def g76 : List Entry := [(12853,6990), (12853,12131), (12853,721), (12853,5862), (12889,3019), (12889,441), (12889,12447), (12889,9869), (12893,3494), (12893,8651), (12893,4241), (12893,9398), (12917,7372), (12917,2205), (12917,10711), (12917,5544), (12941,11423), (12941,1070), (12941,11870), (12941,1517), (12953,2745), (12953,7926), (12953,5026), (12953,10207), (12973,8565), (12973,781), (12973,12191), (12973,4407), (13001,1009), (13001,3609), (13001,9391), (13001,11991), (13009,11426), (13009,8824), (13009,4184), (13009,1582), (13033,422), (13033,5635), (13033,7397), (13033,12610)]
private def g77 : List Entry := [(13037,191), (13037,8013), (13037,5023), (13037,12845), (13049,2707), (13049,97), (13049,12951), (13049,10341), (13093,4727), (13093,9964), (13093,3128), (13093,8365), (13109,865), (13109,11352), (13109,1756), (13109,12243), (13121,635), (13121,3259), (13121,9861), (13121,12485), (13177,1281), (13177,9187), (13177,3989), (13177,11895), (13217,2859), (13217,10789), (13217,2427), (13217,10357), (13229,11250), (13229,8604), (13229,4624), (13229,1978), (13241,6954), (13241,9602), (13241,3638), (13241,6286), (13249,5392), (13249,2742), (13249,10506), (13249,7856)]
private def g78 : List Entry := [(13297,10368), (13297,5049), (13297,8247), (13297,2928), (13309,5511), (13309,2849), (13309,10459), (13309,7797), (13313,2688), (13313,8013), (13313,5299), (13313,10624), (13337,11884), (13337,6549), (13337,6787), (13337,1452), (13381,5859), (13381,8535), (13381,4845), (13381,7521), (13397,90), (13397,8128), (13397,5268), (13397,13306), (13417,11417), (13417,6050), (13417,7366), (13417,1999), (13421,12557), (13421,1820), (13421,11600), (13421,863), (13441,6286), (13441,8974), (13441,4466), (13441,7154), (13457,5394), (13457,11), (13457,13445), (13457,8062)]
private def g79 : List Entry := [(13469,12085), (13469,9391), (13469,4077), (13469,1383), (13477,7333), (13477,1942), (13477,11534), (13477,6143), (13513,13450), (13513,5342), (13513,8170), (13513,62), (13537,3909), (13537,12031), (13537,1505), (13537,9627), (13553,10890), (13553,2758), (13553,10794), (13553,2662), (13577,11107), (13577,5676), (13577,7900), (13577,2469), (13597,12020), (13597,6581), (13597,7015), (13597,1576), (13613,4067), (13613,9512), (13613,4100), (13613,9545), (13633,1156), (13633,6609), (13633,7023), (13633,12476), (13649,1465), (13649,12384), (13649,1264), (13649,12183)]
private def g80 : List Entry := [(13669,4693), (13669,1959), (13669,11709), (13669,8975), (13681,11310), (13681,365), (13681,13315), (13681,2370), (13693,3417), (13693,8894), (13693,4798), (13693,10275), (13697,11696), (13697,6217), (13697,7479), (13697,2000), (13709,12898), (13709,10156), (13709,3552), (13709,810), (13721,11786), (13721,809), (13721,12911), (13721,1934), (13729,11009), (13729,8263), (13729,5465), (13729,2719), (13757,11247), (13757,5744), (13757,8012), (13757,2509), (13781,3495), (13781,6251), (13781,7529), (13781,10285), (13789,1791), (13789,12822), (13789,966), (13789,11997)]
private def g81 : List Entry := [(13829,2723), (13829,13786), (13829,42), (13829,11105), (13841,9462), (13841,12230), (13841,1610), (13841,4378), (13873,8028), (13873,13577), (13873,295), (13873,5844), (13877,4886), (13877,13212), (13877,664), (13877,8990), (13901,10105), (13901,12885), (13901,1015), (13901,3795), (13913,9776), (13913,1428), (13913,12484), (13913,4136), (13921,12842), (13921,1705), (13921,12215), (13921,1078), (13933,3719), (13933,9292), (13933,4640), (13933,10213), (13997,12019), (13997,6420), (13997,7576), (13997,1977), (14009,4653), (14009,1851), (14009,12157), (14009,9355)]
private def g82 : List Entry := [(14029,5502), (14029,2696), (14029,11332), (14029,8526), (14033,13888), (14033,5468), (14033,8564), (14033,144), (14057,5715), (14057,92), (14057,13964), (14057,8341), (14081,6421), (14081,9237), (14081,4843), (14081,7659), (14149,755), (14149,12074), (14149,2074), (14149,13393), (14153,952), (14153,6613), (14153,7539), (14153,13200), (14173,3028), (14173,8697), (14173,5475), (14173,11144), (14177,5313), (14177,13819), (14177,357), (14177,8863), (14197,13958), (14197,8279), (14197,5917), (14197,238), (14221,3006), (14221,5850), (14221,8370), (14221,11214)]
private def g83 : List Entry := [(14249,8326), (14249,5476), (14249,8772), (14249,5922), (14281,7157), (14281,10013), (14281,4267), (14281,7123), (14293,6571), (14293,12288), (14293,2004), (14293,7721), (14321,5567), (14321,8431), (14321,5889), (14321,8753), (14341,653), (14341,3521), (14341,10819), (14341,13687), (14369,610), (14369,12105), (14369,2263), (14369,13758), (14389,6276), (14389,3398), (14389,10990), (14389,8112), (14401,5748), (14401,8628), (14401,5772), (14401,8652), (14437,4864), (14437,13526), (14437,910), (14437,9572), (14449,12799), (14449,9909), (14449,4539), (14449,1649)]
private def g84 : List Entry := [(14461,5707), (14461,8599), (14461,5861), (14461,8753), (14489,2854), (14489,14445), (14489,43), (14489,11634), (14533,6816), (14533,12629), (14533,1903), (14533,7716), (14537,4766), (14537,13488), (14537,1048), (14537,9770), (14549,7681), (14549,4771), (14549,9777), (14549,6867), (14557,12020), (14557,6197), (14557,8359), (14557,2536), (14561,73), (14561,2985), (14561,11575), (14561,14487), (14593,12667), (14593,3911), (14593,10681), (14593,1925), (14621,4403), (14621,7327), (14621,7293), (14621,10217), (14629,13008), (14629,10082), (14629,4546), (14629,1620)]
private def g85 : List Entry := [(14633,7898), (14633,13751), (14633,881), (14633,6734), (14653,9226), (14653,434), (14653,14218), (14653,5426), (14657,5499), (14657,14293), (14657,363), (14657,9157), (14669,13240), (14669,10306), (14669,4362), (14669,1428), (14713,13103), (14713,4275), (14713,10437), (14713,1609), (14717,13120), (14717,7233), (14717,7483), (14717,1596), (14737,13201), (14737,7306), (14737,7430), (14737,1535), (14741,3094), (14741,6042), (14741,8698), (14741,11646), (14753,10735), (14753,1883), (14753,12869), (14753,4017), (14797,11810), (14797,5891), (14797,8905), (14797,2986)]
private def g86 : List Entry := [(14813,6257), (14813,12182), (14813,2630), (14813,8555), (14821,6195), (14821,9159), (14821,5661), (14821,8625), (14869,14557), (14869,11583), (14869,3285), (14869,311), (14897,11080), (14897,5121), (14897,9775), (14897,3816), (14929,5063), (14929,2077), (14929,12851), (14929,9865), (14957,4021), (14957,12995), (14957,1961), (14957,10935), (14969,5494), (14969,2500), (14969,12468), (14969,9474), (15013,1819), (15013,7824), (15013,7188), (15013,13193), (15017,3995), (15017,13005), (15017,2011), (15017,11021), (15053,8106), (15053,14127), (15053,925), (15053,6946)]
private def g87 : List Entry := [(15061,15010), (15061,2961), (15061,12099), (15061,50), (15073,9577), (15073,533), (15073,14539), (15073,5495), (15077,7939), (15077,1908), (15077,13168), (15077,7137), (15101,1704), (15101,4724), (15101,10376), (15101,13396), (15121,13018), (15121,921), (15121,14199), (15121,2102), (15137,8860), (15137,2805), (15137,12331), (15137,6276), (15149,3376), (15149,346), (15149,14802), (15149,11772), (15161,8648), (15161,11680), (15161,3480), (15161,6512), (15173,5534), (15173,11603), (15173,3569), (15173,9638), (15193,6645), (15193,12722), (15193,2470), (15193,8547)]
private def g88 : List Entry := [(15217,13632), (15217,7545), (15217,7671), (15217,1584), (15233,8400), (15233,14493), (15233,739), (15233,6832), (15241,1892), (15241,4940), (15241,10300), (15241,13348), (15269,14566), (15269,11512), (15269,3756), (15269,702), (15277,9104), (15277,2993), (15277,12283), (15277,6172), (15289,3554), (15289,496), (15289,14792), (15289,11734), (15313,4611), (15313,10736), (15313,4576), (15313,10701), (15329,7097), (15329,4031), (15329,11297), (15329,8231), (15349,6516), (15349,3446), (15349,11902), (15349,8832), (15361,9613), (15361,12685), (15361,2675), (15361,5747)]
private def g89 : List Entry := [(15373,1818), (15373,7967), (15373,7405), (15373,13554), (15377,6138), (15377,15364), (15377,12), (15377,9238), (15401,14171), (15401,1850), (15401,13550), (15401,1229), (15413,9917), (15413,669), (15413,14743), (15413,5495), (15461,5090), (15461,8182), (15461,7278), (15461,10370), (15473,14788), (15473,5504), (15473,9968), (15473,684), (15493,5462), (15493,11659), (15493,3833), (15493,10030), (15497,5636), (15497,14934), (15497,562), (15497,9860), (15541,12381), (15541,15489), (15541,51), (15541,3159), (15569,792), (15569,13247), (15569,2321), (15569,14776)]
private def g90 : List Entry := [(15581,2535), (15581,5651), (15581,9929), (15581,13045), (15601,8945), (15601,12065), (15601,3535), (15601,6655), (15629,13278), (15629,10152), (15629,5476), (15629,2350), (15641,8208), (15641,11336), (15641,4304), (15641,7432), (15649,4441), (15649,1311), (15649,14337), (15649,11207), (15661,4961), (15661,8093), (15661,7567), (15661,10699), (15733,1465), (15733,7758), (15733,7974), (15733,14267), (15737,3312), (15737,12754), (15737,2982), (15737,12424), (15749,12234), (15749,9084), (15749,6664), (15749,3514), (15761,1536), (15761,4688), (15761,11072), (15761,14224)]
private def g91 : List Entry := [(15773,12765), (15773,3301), (15773,12471), (15773,3007), (15797,13055), (15797,6736), (15797,9060), (15797,2741), (15809,10137), (15809,6975), (15809,8833), (15809,5671), (15817,7079), (15817,752), (15817,15064), (15817,8737), (15877,15864), (15877,9513), (15877,6363), (15877,12), (15881,14788), (15881,2083), (15881,13797), (15881,1092), (15889,1662), (15889,14373), (15889,1515), (15889,14226), (15901,14626), (15901,1905), (15901,13995), (15901,1274), (15913,15628), (15913,6080), (15913,9832), (15913,284), (15937,1106), (15937,10668), (15937,5268), (15937,14830)]
private def g92 : List Entry := [(15973,484), (15973,6873), (15973,9099), (15973,15488)]
private def rows16000 : List Entry := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47, g48, g49, g50, g51, g52, g53, g54, g55, g56, g57, g58, g59, g60, g61, g62, g63, g64, g65, g66, g67, g68, g69, g70, g71, g72, g73, g74, g75, g76, g77, g78, g79, g80, g81, g82, g83, g84, g85, g86, g87, g88, g89, g90, g91, g92].flatten

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b0 : Block scale 0 32768 98921602021319092150344 :=
  checked rows4000 true 0 32768 98921602021319092150344 (eval% (live rows4000 0 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b1 : Block scale 32768 65536 8523825255860227 :=
  checked rows4000 true 32768 32768 8523825255860227 (eval% (live rows4000 32768 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b2 : Block scale 65536 98304 2612009428202932 :=
  checked rows4000 true 65536 32768 2612009428202932 (eval% (live rows4000 65536 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b3 : Block scale 98304 131072 1223479602458130 :=
  checked rows4000 true 98304 32768 1223479602458130 (eval% (live rows4000 98304 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b4 : Block scale 131072 163840 783057881861555 :=
  checked rows4000 true 131072 32768 783057881861555 (eval% (live rows4000 131072 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b5 : Block scale 163840 196608 455473078413248 :=
  checked rows4000 true 163840 32768 455473078413248 (eval% (live rows4000 163840 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b6 : Block scale 196608 229376 355057484980337 :=
  checked rows4000 true 196608 32768 355057484980337 (eval% (live rows4000 196608 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b7 : Block scale 229376 262144 244232194948272 :=
  checked rows4000 true 229376 32768 244232194948272 (eval% (live rows4000 229376 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b8 : Block scale 262144 294912 183764011757595 :=
  checked rows4000 true 262144 32768 183764011757595 (eval% (live rows4000 262144 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b9 : Block scale 294912 327680 154378603475783 :=
  checked rows4000 true 294912 32768 154378603475783 (eval% (live rows4000 294912 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b10 : Block scale 327680 360448 112531520809539 :=
  checked rows4000 true 327680 32768 112531520809539 (eval% (live rows4000 327680 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b11 : Block scale 360448 393216 102087707631269 :=
  checked rows4000 true 360448 32768 102087707631269 (eval% (live rows4000 360448 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b12 : Block scale 393216 425984 82180522762609 :=
  checked rows4000 true 393216 32768 82180522762609 (eval% (live rows4000 393216 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b13 : Block scale 425984 458752 71758078570611 :=
  checked rows4000 true 425984 32768 71758078570611 (eval% (live rows4000 425984 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b14 : Block scale 458752 491520 61330708614619 :=
  checked rows4000 true 458752 32768 61330708614619 (eval% (live rows4000 458752 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b15 : Block scale 491520 524288 52422560290120 :=
  checked rows4000 true 491520 32768 52422560290120 (eval% (live rows4000 491520 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b16 : Block scale 524288 557056 43420406617986 :=
  checked rows4000 true 524288 32768 43420406617986 (eval% (live rows4000 524288 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17 : Block scale 557056 589824 40104882586342 :=
  checked rows4000 true 557056 32768 40104882586342 (eval% (live rows4000 557056 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b18 : Block scale 589824 622592 34427004178809 :=
  checked rows4000 true 589824 32768 34427004178809 (eval% (live rows4000 589824 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b19 : Block scale 622592 655360 30427343648467 :=
  checked rows4000 true 622592 32768 30427343648467 (eval% (live rows4000 622592 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b20 : Block scale 655360 688128 29270719160720 :=
  checked rows4000 true 655360 32768 29270719160720 (eval% (live rows4000 655360 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b21 : Block scale 688128 720896 27741831971020 :=
  checked rows4000 true 688128 32768 27741831971020 (eval% (live rows4000 688128 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b22 : Block scale 720896 753664 22639944310205 :=
  checked rows4000 true 720896 32768 22639944310205 (eval% (live rows4000 720896 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b23 : Block scale 753664 786432 20170315651360 :=
  checked rows4000 true 753664 32768 20170315651360 (eval% (live rows4000 753664 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b24 : Block scale 786432 819200 20404958556306 :=
  checked rows4000 true 786432 32768 20404958556306 (eval% (live rows4000 786432 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b25 : Block scale 819200 851968 18741531046831 :=
  checked rows4000 true 819200 32768 18741531046831 (eval% (live rows4000 819200 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b26 : Block scale 851968 884736 17674565093517 :=
  checked rows4000 true 851968 32768 17674565093517 (eval% (live rows4000 851968 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b27 : Block scale 884736 917504 15558835776967 :=
  checked rows4000 true 884736 32768 15558835776967 (eval% (live rows4000 884736 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b28 : Block scale 917504 950272 14629090994185 :=
  checked rows4000 true 917504 32768 14629090994185 (eval% (live rows4000 917504 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b29 : Block scale 950272 983040 13763470392568 :=
  checked rows4000 true 950272 32768 13763470392568 (eval% (live rows4000 950272 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b30 : Block scale 983040 1015808 12211061602536 :=
  checked rows4000 true 983040 32768 12211061602536 (eval% (live rows4000 983040 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b31 : Block scale 1015808 1048576 11032818249130 :=
  checked rows4000 true 1015808 32768 11032818249130 (eval% (live rows4000 1015808 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b32 : Block scale 1048576 1081344 10803093141951 :=
  checked rows4000 true 1048576 32768 10803093141951 (eval% (live rows4000 1048576 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b33 : Block scale 1081344 1114112 10276259118243 :=
  checked rows4000 true 1081344 32768 10276259118243 (eval% (live rows4000 1081344 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b34 : Block scale 1114112 1146880 9453252728066 :=
  checked rows4000 true 1114112 32768 9453252728066 (eval% (live rows4000 1114112 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b35 : Block scale 1146880 1179648 8885582044142 :=
  checked rows4000 true 1146880 32768 8885582044142 (eval% (live rows4000 1146880 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b36 : Block scale 1179648 1212416 7793216802710 :=
  checked rows4000 true 1179648 32768 7793216802710 (eval% (live rows4000 1179648 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b37 : Block scale 1212416 1245184 7976555966143 :=
  checked rows4000 true 1212416 32768 7976555966143 (eval% (live rows4000 1212416 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b38 : Block scale 1245184 1277952 7242430992753 :=
  checked rows4000 true 1245184 32768 7242430992753 (eval% (live rows4000 1245184 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b39 : Block scale 1277952 1310720 6780602667156 :=
  checked rows4000 true 1277952 32768 6780602667156 (eval% (live rows4000 1277952 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b40 : Block scale 1310720 1343488 7278399245109 :=
  checked rows4000 true 1310720 32768 7278399245109 (eval% (live rows4000 1310720 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b41 : Block scale 1343488 1376256 6095833498458 :=
  checked rows4000 true 1343488 32768 6095833498458 (eval% (live rows4000 1343488 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b42 : Block scale 1376256 1409024 6187930043879 :=
  checked rows4000 true 1376256 32768 6187930043879 (eval% (live rows4000 1376256 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b43 : Block scale 1409024 1441792 5581622715468 :=
  checked rows4000 true 1409024 32768 5581622715468 (eval% (live rows4000 1409024 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b44 : Block scale 1441792 1474560 5404203995920 :=
  checked rows4000 true 1441792 32768 5404203995920 (eval% (live rows4000 1441792 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b45 : Block scale 1474560 1507328 5719541407263 :=
  checked rows4000 true 1474560 32768 5719541407263 (eval% (live rows4000 1474560 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b46 : Block scale 1507328 1540096 5038902246747 :=
  checked rows4000 true 1507328 32768 5038902246747 (eval% (live rows4000 1507328 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b47 : Block scale 1540096 1572864 4777046061478 :=
  checked rows4000 true 1540096 32768 4777046061478 (eval% (live rows4000 1540096 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b48 : Block scale 1572864 1605632 4849572530655 :=
  checked rows4000 true 1572864 32768 4849572530655 (eval% (live rows4000 1572864 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b49 : Block scale 1605632 1638400 4326691053655 :=
  checked rows4000 true 1605632 32768 4326691053655 (eval% (live rows4000 1605632 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b50 : Block scale 1638400 1671168 4143696741122 :=
  checked rows4000 true 1638400 32768 4143696741122 (eval% (live rows4000 1638400 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b51 : Block scale 1671168 1703936 4208514126408 :=
  checked rows4000 true 1671168 32768 4208514126408 (eval% (live rows4000 1671168 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b52 : Block scale 1703936 1736704 3837814970032 :=
  checked rows4000 true 1703936 32768 3837814970032 (eval% (live rows4000 1703936 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b53 : Block scale 1736704 1769472 3613252554469 :=
  checked rows4000 true 1736704 32768 3613252554469 (eval% (live rows4000 1736704 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b54 : Block scale 1769472 1802240 3632665031965 :=
  checked rows4000 true 1769472 32768 3632665031965 (eval% (live rows4000 1769472 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b55 : Block scale 1802240 1835008 3315794809690 :=
  checked rows4000 true 1802240 32768 3315794809690 (eval% (live rows4000 1802240 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b56 : Block scale 1835008 1867776 3309384235275 :=
  checked rows4000 true 1835008 32768 3309384235275 (eval% (live rows4000 1835008 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b57 : Block scale 1867776 1900544 3346120100864 :=
  checked rows4000 true 1867776 32768 3346120100864 (eval% (live rows4000 1867776 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b58 : Block scale 1900544 1933312 2992216545092 :=
  checked rows4000 true 1900544 32768 2992216545092 (eval% (live rows4000 1900544 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b59 : Block scale 1933312 1966080 2914118033153 :=
  checked rows4000 true 1933312 32768 2914118033153 (eval% (live rows4000 1933312 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b60 : Block scale 1966080 1998848 2772713647623 :=
  checked rows4000 true 1966080 32768 2772713647623 (eval% (live rows4000 1966080 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b61 : Block scale 1998848 2031616 2827270623547 :=
  checked rows4000 true 1998848 32768 2827270623547 (eval% (live rows4000 1998848 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b62 : Block scale 2031616 2064384 2713692985469 :=
  checked rows4000 true 2031616 32768 2713692985469 (eval% (live rows4000 2031616 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b63 : Block scale 2064384 2097152 2720258877485 :=
  checked rows4000 true 2064384 32768 2720258877485 (eval% (live rows4000 2064384 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b64 : Block scale 2097152 2129920 2564723646874 :=
  checked rows4000 true 2097152 32768 2564723646874 (eval% (live rows4000 2097152 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b65 : Block scale 2129920 2162688 2270940120342 :=
  checked rows4000 true 2129920 32768 2270940120342 (eval% (live rows4000 2129920 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b66 : Block scale 2162688 2195456 2396466664011 :=
  checked rows4000 true 2162688 32768 2396466664011 (eval% (live rows4000 2162688 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b67 : Block scale 2195456 2228224 2309822922156 :=
  checked rows4000 true 2195456 32768 2309822922156 (eval% (live rows4000 2195456 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b68 : Block scale 2228224 2260992 2314365611336 :=
  checked rows4000 true 2228224 32768 2314365611336 (eval% (live rows4000 2228224 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b69 : Block scale 2260992 2293760 2283362135006 :=
  checked rows4000 true 2260992 32768 2283362135006 (eval% (live rows4000 2260992 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b70 : Block scale 2293760 2326528 2229669122164 :=
  checked rows4000 true 2293760 32768 2229669122164 (eval% (live rows4000 2293760 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b71 : Block scale 2326528 2359296 2097564450433 :=
  checked rows4000 true 2326528 32768 2097564450433 (eval% (live rows4000 2326528 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b72 : Block scale 2359296 2392064 1934396304447 :=
  checked rows4000 true 2359296 32768 1934396304447 (eval% (live rows4000 2359296 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b73 : Block scale 2392064 2424832 2009998214705 :=
  checked rows4000 true 2392064 32768 2009998214705 (eval% (live rows4000 2392064 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b74 : Block scale 2424832 2457600 1858850242230 :=
  checked rows4000 true 2424832 32768 1858850242230 (eval% (live rows4000 2424832 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b75 : Block scale 2457600 2490368 1908154976507 :=
  checked rows4000 true 2457600 32768 1908154976507 (eval% (live rows4000 2457600 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b76 : Block scale 2490368 2523136 1738551352653 :=
  checked rows4000 true 2490368 32768 1738551352653 (eval% (live rows4000 2490368 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b77 : Block scale 2523136 2555904 1752081158561 :=
  checked rows4000 true 2523136 32768 1752081158561 (eval% (live rows4000 2523136 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b78 : Block scale 2555904 2588672 1681066697584 :=
  checked rows4000 true 2555904 32768 1681066697584 (eval% (live rows4000 2555904 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b79 : Block scale 2588672 2621440 1673796321073 :=
  checked rows4000 true 2588672 32768 1673796321073 (eval% (live rows4000 2588672 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b80 : Block scale 2621440 2654208 1592473473677 :=
  checked rows4000 true 2621440 32768 1592473473677 (eval% (live rows4000 2621440 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b81 : Block scale 2654208 2686976 1436378807462 :=
  checked rows4000 true 2654208 32768 1436378807462 (eval% (live rows4000 2654208 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b82 : Block scale 2686976 2719744 1502041801288 :=
  checked rows4000 true 2686976 32768 1502041801288 (eval% (live rows4000 2686976 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b83 : Block scale 2719744 2752512 1437548587796 :=
  checked rows4000 true 2719744 32768 1437548587796 (eval% (live rows4000 2719744 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b84 : Block scale 2752512 2785280 1361592644468 :=
  checked rows4000 true 2752512 32768 1361592644468 (eval% (live rows4000 2752512 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b85 : Block scale 2785280 2818048 1359006112690 :=
  checked rows4000 true 2785280 32768 1359006112690 (eval% (live rows4000 2785280 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b86 : Block scale 2818048 2850816 1493350360985 :=
  checked rows4000 true 2818048 32768 1493350360985 (eval% (live rows4000 2818048 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b87 : Block scale 2850816 2883584 1197475749744 :=
  checked rows4000 true 2850816 32768 1197475749744 (eval% (live rows4000 2850816 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b88 : Block scale 2883584 2916352 1230113294810 :=
  checked rows4000 true 2883584 32768 1230113294810 (eval% (live rows4000 2883584 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b89 : Block scale 2916352 2949120 1253010790412 :=
  checked rows4000 true 2916352 32768 1253010790412 (eval% (live rows4000 2916352 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b90 : Block scale 2949120 2981888 1244342274701 :=
  checked rows4000 true 2949120 32768 1244342274701 (eval% (live rows4000 2949120 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b91 : Block scale 2981888 3014656 1230217431655 :=
  checked rows4000 true 2981888 32768 1230217431655 (eval% (live rows4000 2981888 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b92 : Block scale 3014656 3047424 1165017596670 :=
  checked rows4000 true 3014656 32768 1165017596670 (eval% (live rows4000 3014656 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b93 : Block scale 3047424 3080192 1197083723344 :=
  checked rows4000 true 3047424 32768 1197083723344 (eval% (live rows4000 3047424 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b94 : Block scale 3080192 3112960 1053660062008 :=
  checked rows4000 true 3080192 32768 1053660062008 (eval% (live rows4000 3080192 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b95 : Block scale 3112960 3145728 1147229140022 :=
  checked rows4000 true 3112960 32768 1147229140022 (eval% (live rows4000 3112960 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b96 : Block scale 3145728 3178496 1082014777575 :=
  checked rows4000 true 3145728 32768 1082014777575 (eval% (live rows4000 3145728 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b97 : Block scale 3178496 3211264 1110991461529 :=
  checked rows4000 true 3178496 32768 1110991461529 (eval% (live rows4000 3178496 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b98 : Block scale 3211264 3244032 988805496601 :=
  checked rows4000 true 3211264 32768 988805496601 (eval% (live rows4000 3211264 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b99 : Block scale 3244032 3276800 1045894998552 :=
  checked rows4000 true 3244032 32768 1045894998552 (eval% (live rows4000 3244032 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b100 : Block scale 3276800 3309568 986832718126 :=
  checked rows4000 true 3276800 32768 986832718126 (eval% (live rows4000 3276800 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b101 : Block scale 3309568 3342336 1047133820768 :=
  checked rows4000 true 3309568 32768 1047133820768 (eval% (live rows4000 3309568 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b102 : Block scale 3342336 3375104 902530415100 :=
  checked rows4000 true 3342336 32768 902530415100 (eval% (live rows4000 3342336 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b103 : Block scale 3375104 3407872 935703847105 :=
  checked rows4000 true 3375104 32768 935703847105 (eval% (live rows4000 3375104 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b104 : Block scale 3407872 3440640 874977041643 :=
  checked rows4000 true 3407872 32768 874977041643 (eval% (live rows4000 3407872 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b105 : Block scale 3440640 3473408 826639446552 :=
  checked rows4000 true 3440640 32768 826639446552 (eval% (live rows4000 3440640 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b106 : Block scale 3473408 3506176 809597568229 :=
  checked rows4000 true 3473408 32768 809597568229 (eval% (live rows4000 3473408 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b107 : Block scale 3506176 3538944 872017829334 :=
  checked rows4000 true 3506176 32768 872017829334 (eval% (live rows4000 3506176 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b108 : Block scale 3538944 3571712 876683881077 :=
  checked rows4000 true 3538944 32768 876683881077 (eval% (live rows4000 3538944 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b109 : Block scale 3571712 3604480 877815173584 :=
  checked rows4000 true 3571712 32768 877815173584 (eval% (live rows4000 3571712 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b110 : Block scale 3604480 3637248 780825500907 :=
  checked rows4000 true 3604480 32768 780825500907 (eval% (live rows4000 3604480 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b111 : Block scale 3637248 3670016 819550026295 :=
  checked rows4000 true 3637248 32768 819550026295 (eval% (live rows4000 3637248 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b112 : Block scale 3670016 3702784 787277830518 :=
  checked rows4000 true 3670016 32768 787277830518 (eval% (live rows4000 3670016 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b113 : Block scale 3702784 3735552 749119045272 :=
  checked rows4000 true 3702784 32768 749119045272 (eval% (live rows4000 3702784 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b114 : Block scale 3735552 3768320 744388353129 :=
  checked rows4000 true 3735552 32768 744388353129 (eval% (live rows4000 3735552 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b115 : Block scale 3768320 3801088 766314680382 :=
  checked rows4000 true 3768320 32768 766314680382 (eval% (live rows4000 3768320 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b116 : Block scale 3801088 3833856 742248244792 :=
  checked rows4000 true 3801088 32768 742248244792 (eval% (live rows4000 3801088 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b117 : Block scale 3833856 3866624 682637546664 :=
  checked rows4000 true 3833856 32768 682637546664 (eval% (live rows4000 3833856 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b118 : Block scale 3866624 3899392 742856606386 :=
  checked rows4000 true 3866624 32768 742856606386 (eval% (live rows4000 3866624 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b119 : Block scale 3899392 3932160 658696674160 :=
  checked rows4000 true 3899392 32768 658696674160 (eval% (live rows4000 3899392 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b120 : Block scale 3932160 3964928 643868288231 :=
  checked rows4000 true 3932160 32768 643868288231 (eval% (live rows4000 3932160 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b121 : Block scale 3964928 3997696 657378205341 :=
  checked rows4000 true 3964928 32768 657378205341 (eval% (live rows4000 3964928 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b122 : Block scale 3997696 4030464 564678286409 :=
  checked rows4000 true 3997696 32768 564678286409 (eval% (live rows4000 3997696 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b123 : Block scale 4030464 4063232 649826765728 :=
  checked rows4000 true 4030464 32768 649826765728 (eval% (live rows4000 4030464 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b124 : Block scale 4063232 4096000 593715404277 :=
  checked rows4000 true 4063232 32768 593715404277 (eval% (live rows4000 4063232 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b125 : Block scale 4096000 4128768 655091697704 :=
  checked rows4000 true 4096000 32768 655091697704 (eval% (live rows4000 4096000 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b126 : Block scale 4128768 4161536 590380447609 :=
  checked rows4000 true 4128768 32768 590380447609 (eval% (live rows4000 4128768 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b127 : Block scale 4161536 4194304 585347370387 :=
  checked rows4000 true 4161536 32768 585347370387 (eval% (live rows4000 4161536 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b128 : Block scale 4194304 4227072 610329079778 :=
  checked rows4000 true 4194304 32768 610329079778 (eval% (live rows4000 4194304 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b129 : Block scale 4227072 4259840 585339705653 :=
  checked rows4000 true 4227072 32768 585339705653 (eval% (live rows4000 4227072 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b130 : Block scale 4259840 4292608 559843889276 :=
  checked rows4000 true 4259840 32768 559843889276 (eval% (live rows4000 4259840 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b131 : Block scale 4292608 4325376 552536891546 :=
  checked rows4000 true 4292608 32768 552536891546 (eval% (live rows4000 4292608 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b132 : Block scale 4325376 4358144 598416337301 :=
  checked rows4000 true 4325376 32768 598416337301 (eval% (live rows4000 4325376 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b133 : Block scale 4358144 4390912 554007005744 :=
  checked rows4000 true 4358144 32768 554007005744 (eval% (live rows4000 4358144 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b134 : Block scale 4390912 4423680 525170057461 :=
  checked rows4000 true 4390912 32768 525170057461 (eval% (live rows4000 4390912 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b135 : Block scale 4423680 4456448 525507619332 :=
  checked rows4000 true 4423680 32768 525507619332 (eval% (live rows4000 4423680 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b136 : Block scale 4456448 4489216 509843300587 :=
  checked rows4000 true 4456448 32768 509843300587 (eval% (live rows4000 4456448 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b137 : Block scale 4489216 4521984 503361360627 :=
  checked rows4000 true 4489216 32768 503361360627 (eval% (live rows4000 4489216 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b138 : Block scale 4521984 4554752 519403741125 :=
  checked rows4000 true 4521984 32768 519403741125 (eval% (live rows4000 4521984 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b139 : Block scale 4554752 4587520 497602412319 :=
  checked rows4000 true 4554752 32768 497602412319 (eval% (live rows4000 4554752 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b140 : Block scale 4587520 4620288 480105127816 :=
  checked rows4000 true 4587520 32768 480105127816 (eval% (live rows4000 4587520 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b141 : Block scale 4620288 4653056 514492304984 :=
  checked rows4000 true 4620288 32768 514492304984 (eval% (live rows4000 4620288 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b142 : Block scale 4653056 4685824 460489628940 :=
  checked rows4000 true 4653056 32768 460489628940 (eval% (live rows4000 4653056 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b143 : Block scale 4685824 4718592 471207137340 :=
  checked rows4000 true 4685824 32768 471207137340 (eval% (live rows4000 4685824 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b144 : Block scale 4718592 4751360 469180037370 :=
  checked rows4000 true 4718592 32768 469180037370 (eval% (live rows4000 4718592 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b145 : Block scale 4751360 4784128 420454257313 :=
  checked rows4000 true 4751360 32768 420454257313 (eval% (live rows4000 4751360 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b146 : Block scale 4784128 4816896 433933344818 :=
  checked rows4000 true 4784128 32768 433933344818 (eval% (live rows4000 4784128 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b147 : Block scale 4816896 4849664 440031221819 :=
  checked rows4000 true 4816896 32768 440031221819 (eval% (live rows4000 4816896 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b148 : Block scale 4849664 4882432 450178732872 :=
  checked rows4000 true 4849664 32768 450178732872 (eval% (live rows4000 4849664 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b149 : Block scale 4882432 4915200 420892534917 :=
  checked rows4000 true 4882432 32768 420892534917 (eval% (live rows4000 4882432 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b150 : Block scale 4915200 4947968 409490164652 :=
  checked rows4000 true 4915200 32768 409490164652 (eval% (live rows4000 4915200 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b151 : Block scale 4947968 4980736 419600991553 :=
  checked rows4000 true 4947968 32768 419600991553 (eval% (live rows4000 4947968 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b152 : Block scale 4980736 5013504 417292455500 :=
  checked rows4000 true 4980736 32768 417292455500 (eval% (live rows4000 4980736 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b153 : Block scale 5013504 5046272 404711942407 :=
  checked rows4000 true 5013504 32768 404711942407 (eval% (live rows4000 5013504 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b154 : Block scale 5046272 5079040 382459333127 :=
  checked rows4000 true 5046272 32768 382459333127 (eval% (live rows4000 5046272 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b155 : Block scale 5079040 5111808 387532198322 :=
  checked rows4000 true 5079040 32768 387532198322 (eval% (live rows4000 5079040 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b156 : Block scale 5111808 5144576 374932374484 :=
  checked rows4000 true 5111808 32768 374932374484 (eval% (live rows4000 5111808 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b157 : Block scale 5144576 5177344 419076021412 :=
  checked rows4000 true 5144576 32768 419076021412 (eval% (live rows4000 5144576 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b158 : Block scale 5177344 5210112 375954053073 :=
  checked rows4000 true 5177344 32768 375954053073 (eval% (live rows4000 5177344 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b159 : Block scale 5210112 5242880 366838766078 :=
  checked rows4000 true 5210112 32768 366838766078 (eval% (live rows4000 5210112 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b160 : Block scale 5242880 5275648 388254976759 :=
  checked rows4000 true 5242880 32768 388254976759 (eval% (live rows4000 5242880 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b161 : Block scale 5275648 5308416 368496311354 :=
  checked rows4000 true 5275648 32768 368496311354 (eval% (live rows4000 5275648 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b162 : Block scale 5308416 5341184 388595231156 :=
  checked rows4000 true 5308416 32768 388595231156 (eval% (live rows4000 5308416 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b163 : Block scale 5341184 5373952 360971372643 :=
  checked rows4000 true 5341184 32768 360971372643 (eval% (live rows4000 5341184 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b164 : Block scale 5373952 5406720 358654698160 :=
  checked rows4000 true 5373952 32768 358654698160 (eval% (live rows4000 5373952 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b165 : Block scale 5406720 5439488 348827950985 :=
  checked rows4000 true 5406720 32768 348827950985 (eval% (live rows4000 5406720 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b166 : Block scale 5439488 5472256 342039855271 :=
  checked rows4000 true 5439488 32768 342039855271 (eval% (live rows4000 5439488 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b167 : Block scale 5472256 5505024 331894858414 :=
  checked rows4000 true 5472256 32768 331894858414 (eval% (live rows4000 5472256 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b168 : Block scale 5505024 5537792 327417761995 :=
  checked rows4000 true 5505024 32768 327417761995 (eval% (live rows4000 5505024 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b169 : Block scale 5537792 5570560 327433481186 :=
  checked rows4000 true 5537792 32768 327433481186 (eval% (live rows4000 5537792 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b170 : Block scale 5570560 5603328 324957344168 :=
  checked rows4000 true 5570560 32768 324957344168 (eval% (live rows4000 5570560 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b171 : Block scale 5603328 5636096 305842975215 :=
  checked rows4000 true 5603328 32768 305842975215 (eval% (live rows4000 5603328 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b172 : Block scale 5636096 5668864 307429901300 :=
  checked rows4000 true 5636096 32768 307429901300 (eval% (live rows4000 5636096 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b173 : Block scale 5668864 5701632 309380446679 :=
  checked rows4000 true 5668864 32768 309380446679 (eval% (live rows4000 5668864 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b174 : Block scale 5701632 5734400 293709220094 :=
  checked rows4000 true 5701632 32768 293709220094 (eval% (live rows4000 5701632 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b175 : Block scale 5734400 5767168 281808356588 :=
  checked rows4000 true 5734400 32768 281808356588 (eval% (live rows4000 5734400 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b176 : Block scale 5767168 5799936 290640675814 :=
  checked rows4000 true 5767168 32768 290640675814 (eval% (live rows4000 5767168 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b177 : Block scale 5799936 5832704 306259382554 :=
  checked rows4000 true 5799936 32768 306259382554 (eval% (live rows4000 5799936 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b178 : Block scale 5832704 5865472 282319875194 :=
  checked rows4000 true 5832704 32768 282319875194 (eval% (live rows4000 5832704 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b179 : Block scale 5865472 5898240 289603264429 :=
  checked rows4000 true 5865472 32768 289603264429 (eval% (live rows4000 5865472 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b180 : Block scale 5898240 5931008 286484763013 :=
  checked rows4000 true 5898240 32768 286484763013 (eval% (live rows4000 5898240 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b181 : Block scale 5931008 5963776 283348226456 :=
  checked rows4000 true 5931008 32768 283348226456 (eval% (live rows4000 5931008 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b182 : Block scale 5963776 5996544 268486785039 :=
  checked rows4000 true 5963776 32768 268486785039 (eval% (live rows4000 5963776 32768)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b183 : Block scale 5996544 6000000 30015422801 :=
  checked rows4000 true 5996544 3456 30015422801 (eval% (live rows4000 5996544 3456)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b184 : Block scale 6000000 6065536 2371110720352 :=
  counted rows16000 6000000 65536 2371110720352 (eval% (live rows16000 6000000 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b185 : Block scale 6065536 6131072 2370162071440 :=
  counted rows16000 6065536 65536 2370162071440 (eval% (live rows16000 6065536 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b186 : Block scale 6131072 6196608 2278262468862 :=
  counted rows16000 6131072 65536 2278262468862 (eval% (live rows16000 6131072 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b187 : Block scale 6196608 6262144 2237619057912 :=
  counted rows16000 6196608 65536 2237619057912 (eval% (live rows16000 6196608 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b188 : Block scale 6262144 6327680 2165528063380 :=
  counted rows16000 6262144 65536 2165528063380 (eval% (live rows16000 6262144 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b189 : Block scale 6327680 6393216 2156867909776 :=
  counted rows16000 6327680 65536 2156867909776 (eval% (live rows16000 6327680 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b190 : Block scale 6393216 6458752 2067857779254 :=
  counted rows16000 6393216 65536 2067857779254 (eval% (live rows16000 6393216 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b191 : Block scale 6458752 6524288 2041448217530 :=
  counted rows16000 6458752 65536 2041448217530 (eval% (live rows16000 6458752 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b192 : Block scale 6524288 6589824 2006749919136 :=
  counted rows16000 6524288 65536 2006749919136 (eval% (live rows16000 6524288 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b193 : Block scale 6589824 6655360 1970257909188 :=
  counted rows16000 6589824 65536 1970257909188 (eval% (live rows16000 6589824 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b194 : Block scale 6655360 6720896 1902748368150 :=
  counted rows16000 6655360 65536 1902748368150 (eval% (live rows16000 6655360 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b195 : Block scale 6720896 6786432 1873791395576 :=
  counted rows16000 6720896 65536 1873791395576 (eval% (live rows16000 6720896 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b196 : Block scale 6786432 6851968 1885978589643 :=
  counted rows16000 6786432 65536 1885978589643 (eval% (live rows16000 6786432 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b197 : Block scale 6851968 6917504 1846240135586 :=
  counted rows16000 6851968 65536 1846240135586 (eval% (live rows16000 6851968 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b198 : Block scale 6917504 6983040 1804318262304 :=
  counted rows16000 6917504 65536 1804318262304 (eval% (live rows16000 6917504 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b199 : Block scale 6983040 7048576 1739028630880 :=
  counted rows16000 6983040 65536 1739028630880 (eval% (live rows16000 6983040 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b200 : Block scale 7048576 7114112 1739045354400 :=
  counted rows16000 7048576 65536 1739045354400 (eval% (live rows16000 7048576 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b201 : Block scale 7114112 7179648 1654989386268 :=
  counted rows16000 7114112 65536 1654989386268 (eval% (live rows16000 7114112 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b202 : Block scale 7179648 7245184 1657505109168 :=
  counted rows16000 7179648 65536 1657505109168 (eval% (live rows16000 7179648 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b203 : Block scale 7245184 7310720 1647848229575 :=
  counted rows16000 7245184 65536 1647848229575 (eval% (live rows16000 7245184 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b204 : Block scale 7310720 7376256 1603842814298 :=
  counted rows16000 7310720 65536 1603842814298 (eval% (live rows16000 7310720 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b205 : Block scale 7376256 7441792 1580616213800 :=
  counted rows16000 7376256 65536 1580616213800 (eval% (live rows16000 7376256 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b206 : Block scale 7441792 7507328 1532314516630 :=
  counted rows16000 7441792 65536 1532314516630 (eval% (live rows16000 7441792 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b207 : Block scale 7507328 7572864 1503194258628 :=
  counted rows16000 7507328 65536 1503194258628 (eval% (live rows16000 7507328 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b208 : Block scale 7572864 7638400 1462642036722 :=
  counted rows16000 7572864 65536 1462642036722 (eval% (live rows16000 7572864 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b209 : Block scale 7638400 7703936 1462332042378 :=
  counted rows16000 7638400 65536 1462332042378 (eval% (live rows16000 7638400 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b210 : Block scale 7703936 7769472 1436547334362 :=
  counted rows16000 7703936 65536 1436547334362 (eval% (live rows16000 7703936 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b211 : Block scale 7769472 7835008 1427986820880 :=
  counted rows16000 7769472 65536 1427986820880 (eval% (live rows16000 7769472 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b212 : Block scale 7835008 7900544 1384975714980 :=
  counted rows16000 7835008 65536 1384975714980 (eval% (live rows16000 7835008 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b213 : Block scale 7900544 7966080 1364657259405 :=
  counted rows16000 7900544 65536 1364657259405 (eval% (live rows16000 7900544 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b214 : Block scale 7966080 8031616 1384528244416 :=
  counted rows16000 7966080 65536 1384528244416 (eval% (live rows16000 7966080 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b215 : Block scale 8031616 8097152 1304667373824 :=
  counted rows16000 8031616 65536 1304667373824 (eval% (live rows16000 8031616 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b216 : Block scale 8097152 8162688 1323899718120 :=
  counted rows16000 8097152 65536 1323899718120 (eval% (live rows16000 8097152 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b217 : Block scale 8162688 8228224 1277812702683 :=
  counted rows16000 8162688 65536 1277812702683 (eval% (live rows16000 8162688 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b218 : Block scale 8228224 8293760 1257538765725 :=
  counted rows16000 8228224 65536 1257538765725 (eval% (live rows16000 8228224 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b219 : Block scale 8293760 8359296 1259840908039 :=
  counted rows16000 8293760 65536 1259840908039 (eval% (live rows16000 8293760 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b220 : Block scale 8359296 8424832 1230719249700 :=
  counted rows16000 8359296 65536 1230719249700 (eval% (live rows16000 8359296 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b221 : Block scale 8424832 8490368 1207137967308 :=
  counted rows16000 8424832 65536 1207137967308 (eval% (live rows16000 8424832 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b222 : Block scale 8490368 8555904 1181638293331 :=
  counted rows16000 8490368 65536 1181638293331 (eval% (live rows16000 8490368 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b223 : Block scale 8555904 8621440 1174260766252 :=
  counted rows16000 8555904 65536 1174260766252 (eval% (live rows16000 8555904 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b224 : Block scale 8621440 8686976 1141139135848 :=
  counted rows16000 8621440 65536 1141139135848 (eval% (live rows16000 8621440 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b225 : Block scale 8686976 8752512 1127431562304 :=
  counted rows16000 8686976 65536 1127431562304 (eval% (live rows16000 8686976 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b226 : Block scale 8752512 8818048 1117921171716 :=
  counted rows16000 8752512 65536 1117921171716 (eval% (live rows16000 8752512 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b227 : Block scale 8818048 8883584 1090563323440 :=
  counted rows16000 8818048 65536 1090563323440 (eval% (live rows16000 8818048 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b228 : Block scale 8883584 8949120 1087456857543 :=
  counted rows16000 8883584 65536 1087456857543 (eval% (live rows16000 8883584 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b229 : Block scale 8949120 9014656 1061848460604 :=
  counted rows16000 8949120 65536 1061848460604 (eval% (live rows16000 8949120 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b230 : Block scale 9014656 9080192 1059755447264 :=
  counted rows16000 9014656 65536 1059755447264 (eval% (live rows16000 9014656 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b231 : Block scale 9080192 9145728 1053003154983 :=
  counted rows16000 9080192 65536 1053003154983 (eval% (live rows16000 9080192 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b232 : Block scale 9145728 9211264 1023858760328 :=
  counted rows16000 9145728 65536 1023858760328 (eval% (live rows16000 9145728 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b233 : Block scale 9211264 9276800 1016648792534 :=
  counted rows16000 9211264 65536 1016648792534 (eval% (live rows16000 9211264 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b234 : Block scale 9276800 9342336 1017905995020 :=
  counted rows16000 9276800 65536 1017905995020 (eval% (live rows16000 9276800 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b235 : Block scale 9342336 9407872 969531691047 :=
  counted rows16000 9342336 65536 969531691047 (eval% (live rows16000 9342336 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b236 : Block scale 9407872 9473408 989062413093 :=
  counted rows16000 9407872 65536 989062413093 (eval% (live rows16000 9407872 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b237 : Block scale 9473408 9538944 947345883978 :=
  counted rows16000 9473408 65536 947345883978 (eval% (live rows16000 9473408 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b238 : Block scale 9538944 9604480 947121832487 :=
  counted rows16000 9538944 65536 947121832487 (eval% (live rows16000 9538944 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b239 : Block scale 9604480 9670016 933156536752 :=
  counted rows16000 9604480 65536 933156536752 (eval% (live rows16000 9604480 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b240 : Block scale 9670016 9735552 929320140320 :=
  counted rows16000 9670016 65536 929320140320 (eval% (live rows16000 9670016 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b241 : Block scale 9735552 9801088 905877933228 :=
  counted rows16000 9735552 65536 905877933228 (eval% (live rows16000 9735552 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b242 : Block scale 9801088 9866624 893387538792 :=
  counted rows16000 9801088 65536 893387538792 (eval% (live rows16000 9801088 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b243 : Block scale 9866624 9932160 889571160380 :=
  counted rows16000 9866624 65536 889571160380 (eval% (live rows16000 9866624 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b244 : Block scale 9932160 9997696 857596316580 :=
  counted rows16000 9932160 65536 857596316580 (eval% (live rows16000 9932160 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b245 : Block scale 9997696 10000000 32214839692 :=
  counted rows16000 9997696 2304 32214839692 (eval% (live rows16000 9997696 2304)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b246 : Block scale 10000000 10065536 1153999896140 :=
  counted rows4000 10000000 65536 1153999896140 (eval% (live rows4000 10000000 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b247 : Block scale 10065536 10131072 1144943710400 :=
  counted rows4000 10065536 65536 1144943710400 (eval% (live rows4000 10065536 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b248 : Block scale 10131072 10196608 1148690315160 :=
  counted rows4000 10131072 65536 1148690315160 (eval% (live rows4000 10131072 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b249 : Block scale 10196608 10262144 1124930964288 :=
  counted rows4000 10196608 65536 1124930964288 (eval% (live rows4000 10196608 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b250 : Block scale 10262144 10327680 1098264484838 :=
  counted rows4000 10262144 65536 1098264484838 (eval% (live rows4000 10262144 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b251 : Block scale 10327680 10393216 1092245691750 :=
  counted rows4000 10327680 65536 1092245691750 (eval% (live rows4000 10327680 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b252 : Block scale 10393216 10458752 1085365127400 :=
  counted rows4000 10393216 65536 1085365127400 (eval% (live rows4000 10393216 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b253 : Block scale 10458752 10524288 1052790330430 :=
  counted rows4000 10458752 65536 1052790330430 (eval% (live rows4000 10458752 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b254 : Block scale 10524288 10589824 1045497677130 :=
  counted rows4000 10524288 65536 1045497677130 (eval% (live rows4000 10524288 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b255 : Block scale 10589824 10655360 1035094199492 :=
  counted rows4000 10589824 65536 1035094199492 (eval% (live rows4000 10589824 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b256 : Block scale 10655360 10720896 1032089121756 :=
  counted rows4000 10655360 65536 1032089121756 (eval% (live rows4000 10655360 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b257 : Block scale 10720896 10786432 1017769452221 :=
  counted rows4000 10720896 65536 1017769452221 (eval% (live rows4000 10720896 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b258 : Block scale 10786432 10851968 988937196423 :=
  counted rows4000 10786432 65536 988937196423 (eval% (live rows4000 10786432 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b259 : Block scale 10851968 10917504 995540112798 :=
  counted rows4000 10851968 65536 995540112798 (eval% (live rows4000 10851968 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b260 : Block scale 10917504 10983040 983791647553 :=
  counted rows4000 10917504 65536 983791647553 (eval% (live rows4000 10917504 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b261 : Block scale 10983040 11048576 964293468840 :=
  counted rows4000 10983040 65536 964293468840 (eval% (live rows4000 10983040 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b262 : Block scale 11048576 11114112 952887746136 :=
  counted rows4000 11048576 65536 952887746136 (eval% (live rows4000 11048576 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b263 : Block scale 11114112 11179648 931320792032 :=
  counted rows4000 11114112 65536 931320792032 (eval% (live rows4000 11114112 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b264 : Block scale 11179648 11245184 947637202302 :=
  counted rows4000 11179648 65536 947637202302 (eval% (live rows4000 11179648 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b265 : Block scale 11245184 11310720 924920048424 :=
  counted rows4000 11245184 65536 924920048424 (eval% (live rows4000 11245184 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b266 : Block scale 11310720 11376256 905947225765 :=
  counted rows4000 11310720 65536 905947225765 (eval% (live rows4000 11310720 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b267 : Block scale 11376256 11441792 902184454794 :=
  counted rows4000 11376256 65536 902184454794 (eval% (live rows4000 11376256 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b268 : Block scale 11441792 11507328 884546006490 :=
  counted rows4000 11441792 65536 884546006490 (eval% (live rows4000 11441792 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b269 : Block scale 11507328 11572864 877520170940 :=
  counted rows4000 11507328 65536 877520170940 (eval% (live rows4000 11507328 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b270 : Block scale 11572864 11638400 870148304897 :=
  counted rows4000 11572864 65536 870148304897 (eval% (live rows4000 11572864 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b271 : Block scale 11638400 11703936 877061095020 :=
  counted rows4000 11638400 65536 877061095020 (eval% (live rows4000 11638400 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b272 : Block scale 11703936 11769472 850329899328 :=
  counted rows4000 11703936 65536 850329899328 (eval% (live rows4000 11703936 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b273 : Block scale 11769472 11835008 840742092540 :=
  counted rows4000 11769472 65536 840742092540 (eval% (live rows4000 11769472 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b274 : Block scale 11835008 11900544 831171130875 :=
  counted rows4000 11835008 65536 831171130875 (eval% (live rows4000 11835008 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b275 : Block scale 11900544 11966080 826278459891 :=
  counted rows4000 11900544 65536 826278459891 (eval% (live rows4000 11900544 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b276 : Block scale 11966080 12031616 808033787925 :=
  counted rows4000 11966080 65536 808033787925 (eval% (live rows4000 11966080 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b277 : Block scale 12031616 12097152 787097001573 :=
  counted rows4000 12031616 65536 787097001573 (eval% (live rows4000 12031616 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b278 : Block scale 12097152 12162688 798681994752 :=
  counted rows4000 12097152 65536 798681994752 (eval% (live rows4000 12097152 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b279 : Block scale 12162688 12228224 784555015328 :=
  counted rows4000 12162688 65536 784555015328 (eval% (live rows4000 12162688 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b280 : Block scale 12228224 12293760 779913136576 :=
  counted rows4000 12228224 65536 779913136576 (eval% (live rows4000 12228224 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b281 : Block scale 12293760 12359296 781015602536 :=
  counted rows4000 12293760 65536 781015602536 (eval% (live rows4000 12293760 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b282 : Block scale 12359296 12424832 773671302636 :=
  counted rows4000 12359296 65536 773671302636 (eval% (live rows4000 12359296 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b283 : Block scale 12424832 12490368 759701313520 :=
  counted rows4000 12424832 65536 759701313520 (eval% (live rows4000 12424832 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b284 : Block scale 12490368 12555904 752903811786 :=
  counted rows4000 12490368 65536 752903811786 (eval% (live rows4000 12490368 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b285 : Block scale 12555904 12621440 752676470296 :=
  counted rows4000 12555904 65536 752676470296 (eval% (live rows4000 12555904 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b286 : Block scale 12621440 12686976 733706485920 :=
  counted rows4000 12621440 65536 733706485920 (eval% (live rows4000 12621440 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b287 : Block scale 12686976 12752512 715708558080 :=
  counted rows4000 12686976 65536 715708558080 (eval% (live rows4000 12686976 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b288 : Block scale 12752512 12818048 723620980688 :=
  counted rows4000 12752512 65536 723620980688 (eval% (live rows4000 12752512 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b289 : Block scale 12818048 12883584 717092531672 :=
  counted rows4000 12818048 65536 717092531672 (eval% (live rows4000 12818048 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b290 : Block scale 12883584 12949120 697164085156 :=
  counted rows4000 12883584 65536 697164085156 (eval% (live rows4000 12883584 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b291 : Block scale 12949120 13014656 690602296320 :=
  counted rows4000 12949120 65536 690602296320 (eval% (live rows4000 12949120 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b292 : Block scale 13014656 13080192 682483909780 :=
  counted rows4000 13014656 65536 682483909780 (eval% (live rows4000 13014656 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b293 : Block scale 13080192 13145728 683143496640 :=
  counted rows4000 13080192 65536 683143496640 (eval% (live rows4000 13080192 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b294 : Block scale 13145728 13211264 672066902475 :=
  counted rows4000 13145728 65536 672066902475 (eval% (live rows4000 13145728 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b295 : Block scale 13211264 13276800 677905861800 :=
  counted rows4000 13211264 65536 677905861800 (eval% (live rows4000 13211264 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b296 : Block scale 13276800 13342336 652849380876 :=
  counted rows4000 13276800 65536 652849380876 (eval% (live rows4000 13276800 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b297 : Block scale 13342336 13407872 653641978868 :=
  counted rows4000 13342336 65536 653641978868 (eval% (live rows4000 13342336 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b298 : Block scale 13407872 13473408 647490260040 :=
  counted rows4000 13407872 65536 647490260040 (eval% (live rows4000 13407872 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b299 : Block scale 13473408 13538944 640876149039 :=
  counted rows4000 13473408 65536 640876149039 (eval% (live rows4000 13473408 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b300 : Block scale 13538944 13604480 637523606536 :=
  counted rows4000 13538944 65536 637523606536 (eval% (live rows4000 13538944 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b301 : Block scale 13604480 13670016 627614083008 :=
  counted rows4000 13604480 65536 627614083008 (eval% (live rows4000 13604480 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b302 : Block scale 13670016 13735552 620326451808 :=
  counted rows4000 13670016 65536 620326451808 (eval% (live rows4000 13670016 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b303 : Block scale 13735552 13801088 617071275738 :=
  counted rows4000 13735552 65536 617071275738 (eval% (live rows4000 13735552 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b304 : Block scale 13801088 13866624 618679967988 :=
  counted rows4000 13801088 65536 618679967988 (eval% (live rows4000 13801088 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b305 : Block scale 13866624 13932160 604628778104 :=
  counted rows4000 13866624 65536 604628778104 (eval% (live rows4000 13866624 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b306 : Block scale 13932160 13997696 604826990420 :=
  counted rows4000 13932160 65536 604826990420 (eval% (live rows4000 13932160 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b307 : Block scale 13997696 14063232 596522816976 :=
  counted rows4000 13997696 65536 596522816976 (eval% (live rows4000 13997696 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b308 : Block scale 14063232 14128768 591178316728 :=
  counted rows4000 14063232 65536 591178316728 (eval% (live rows4000 14063232 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b309 : Block scale 14128768 14194304 580897613582 :=
  counted rows4000 14128768 65536 580897613582 (eval% (live rows4000 14128768 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b310 : Block scale 14194304 14259840 578722435720 :=
  counted rows4000 14194304 65536 578722435720 (eval% (live rows4000 14194304 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b311 : Block scale 14259840 14325376 570366188844 :=
  counted rows4000 14259840 65536 570366188844 (eval% (live rows4000 14259840 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b312 : Block scale 14325376 14390912 574612916328 :=
  counted rows4000 14325376 65536 574612916328 (eval% (live rows4000 14325376 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b313 : Block scale 14390912 14456448 561858624642 :=
  counted rows4000 14390912 65536 561858624642 (eval% (live rows4000 14390912 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b314 : Block scale 14456448 14521984 550268456500 :=
  counted rows4000 14456448 65536 550268456500 (eval% (live rows4000 14456448 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b315 : Block scale 14521984 14587520 552331014144 :=
  counted rows4000 14521984 65536 552331014144 (eval% (live rows4000 14521984 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b316 : Block scale 14587520 14653056 544841705683 :=
  counted rows4000 14587520 65536 544841705683 (eval% (live rows4000 14587520 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b317 : Block scale 14653056 14718592 538022871104 :=
  counted rows4000 14653056 65536 538022871104 (eval% (live rows4000 14653056 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b318 : Block scale 14718592 14784128 535827305596 :=
  counted rows4000 14718592 65536 535827305596 (eval% (live rows4000 14718592 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b319 : Block scale 14784128 14849664 536577561928 :=
  counted rows4000 14784128 65536 536577561928 (eval% (live rows4000 14784128 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b320 : Block scale 14849664 14915200 525865803814 :=
  counted rows4000 14849664 65536 525865803814 (eval% (live rows4000 14849664 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b321 : Block scale 14915200 14980736 526199385177 :=
  counted rows4000 14915200 65536 526199385177 (eval% (live rows4000 14915200 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b322 : Block scale 14980736 15046272 521427305789 :=
  counted rows4000 14980736 65536 521427305789 (eval% (live rows4000 14980736 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b323 : Block scale 15046272 15111808 517159939562 :=
  counted rows4000 15046272 65536 517159939562 (eval% (live rows4000 15046272 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b324 : Block scale 15111808 15177344 506991490747 :=
  counted rows4000 15111808 65536 506991490747 (eval% (live rows4000 15111808 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b325 : Block scale 15177344 15242880 499931008550 :=
  counted rows4000 15177344 65536 499931008550 (eval% (live rows4000 15177344 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b326 : Block scale 15242880 15308416 500547884730 :=
  counted rows4000 15242880 65536 500547884730 (eval% (live rows4000 15242880 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b327 : Block scale 15308416 15373952 501562603485 :=
  counted rows4000 15308416 65536 501562603485 (eval% (live rows4000 15308416 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b328 : Block scale 15373952 15439488 496280200575 :=
  counted rows4000 15373952 65536 496280200575 (eval% (live rows4000 15373952 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b329 : Block scale 15439488 15505024 483350371469 :=
  counted rows4000 15439488 65536 483350371469 (eval% (live rows4000 15439488 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b330 : Block scale 15505024 15570560 486094800025 :=
  counted rows4000 15505024 65536 486094800025 (eval% (live rows4000 15505024 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b331 : Block scale 15570560 15636096 480361612851 :=
  counted rows4000 15570560 65536 480361612851 (eval% (live rows4000 15570560 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b332 : Block scale 15636096 15701632 477815814729 :=
  counted rows4000 15636096 65536 477815814729 (eval% (live rows4000 15636096 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b333 : Block scale 15701632 15767168 476755904025 :=
  counted rows4000 15701632 65536 476755904025 (eval% (live rows4000 15701632 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b334 : Block scale 15767168 15832704 470870098227 :=
  counted rows4000 15767168 65536 470870098227 (eval% (live rows4000 15767168 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b335 : Block scale 15832704 15898240 461554668835 :=
  counted rows4000 15832704 65536 461554668835 (eval% (live rows4000 15832704 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b336 : Block scale 15898240 15963776 464799675318 :=
  counted rows4000 15898240 65536 464799675318 (eval% (live rows4000 15898240 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b337 : Block scale 15963776 16029312 452750837319 :=
  counted rows4000 15963776 65536 452750837319 (eval% (live rows4000 15963776 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b338 : Block scale 16029312 16094848 452325514641 :=
  counted rows4000 16029312 65536 452325514641 (eval% (live rows4000 16029312 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b339 : Block scale 16094848 16160384 456833327889 :=
  counted rows4000 16094848 65536 456833327889 (eval% (live rows4000 16094848 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b340 : Block scale 16160384 16225920 452063457455 :=
  counted rows4000 16160384 65536 452063457455 (eval% (live rows4000 16160384 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b341 : Block scale 16225920 16291456 444544903572 :=
  counted rows4000 16225920 65536 444544903572 (eval% (live rows4000 16225920 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b342 : Block scale 16291456 16356992 438262766536 :=
  counted rows4000 16291456 65536 438262766536 (eval% (live rows4000 16291456 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b343 : Block scale 16356992 16422528 435281169681 :=
  counted rows4000 16356992 65536 435281169681 (eval% (live rows4000 16356992 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b344 : Block scale 16422528 16488064 433074690000 :=
  counted rows4000 16422528 65536 433074690000 (eval% (live rows4000 16422528 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b345 : Block scale 16488064 16553600 425960381730 :=
  counted rows4000 16488064 65536 425960381730 (eval% (live rows4000 16488064 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b346 : Block scale 16553600 16619136 420477674925 :=
  counted rows4000 16553600 65536 420477674925 (eval% (live rows4000 16553600 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b347 : Block scale 16619136 16684672 421874788050 :=
  counted rows4000 16619136 65536 421874788050 (eval% (live rows4000 16619136 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b348 : Block scale 16684672 16750208 420147706184 :=
  counted rows4000 16684672 65536 420147706184 (eval% (live rows4000 16684672 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b349 : Block scale 16750208 16815744 420644470491 :=
  counted rows4000 16750208 65536 420644470491 (eval% (live rows4000 16750208 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b350 : Block scale 16815744 16881280 410157743553 :=
  counted rows4000 16815744 65536 410157743553 (eval% (live rows4000 16815744 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b351 : Block scale 16881280 16946816 408804022100 :=
  counted rows4000 16881280 65536 408804022100 (eval% (live rows4000 16881280 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b352 : Block scale 16946816 17012352 399728985040 :=
  counted rows4000 16946816 65536 399728985040 (eval% (live rows4000 16946816 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b353 : Block scale 17012352 17077888 400179486163 :=
  counted rows4000 17012352 65536 400179486163 (eval% (live rows4000 17012352 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b354 : Block scale 17077888 17143424 396153979511 :=
  counted rows4000 17077888 65536 396153979511 (eval% (live rows4000 17077888 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b355 : Block scale 17143424 17208960 396805684212 :=
  counted rows4000 17143424 65536 396805684212 (eval% (live rows4000 17143424 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b356 : Block scale 17208960 17274496 387508537002 :=
  counted rows4000 17208960 65536 387508537002 (eval% (live rows4000 17208960 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b357 : Block scale 17274496 17340032 386986650494 :=
  counted rows4000 17274496 65536 386986650494 (eval% (live rows4000 17274496 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b358 : Block scale 17340032 17405568 389654377534 :=
  counted rows4000 17340032 65536 389654377534 (eval% (live rows4000 17340032 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b359 : Block scale 17405568 17471104 382698607005 :=
  counted rows4000 17405568 65536 382698607005 (eval% (live rows4000 17405568 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b360 : Block scale 17471104 17536640 381864092616 :=
  counted rows4000 17471104 65536 381864092616 (eval% (live rows4000 17471104 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b361 : Block scale 17536640 17602176 376348928157 :=
  counted rows4000 17536640 65536 376348928157 (eval% (live rows4000 17536640 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b362 : Block scale 17602176 17667712 375165477612 :=
  counted rows4000 17602176 65536 375165477612 (eval% (live rows4000 17602176 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b363 : Block scale 17667712 17733248 368735275045 :=
  counted rows4000 17667712 65536 368735275045 (eval% (live rows4000 17667712 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b364 : Block scale 17733248 17798784 371357223584 :=
  counted rows4000 17733248 65536 371357223584 (eval% (live rows4000 17733248 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b365 : Block scale 17798784 17864320 367428042120 :=
  counted rows4000 17798784 65536 367428042120 (eval% (live rows4000 17798784 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b366 : Block scale 17864320 17929856 365301162519 :=
  counted rows4000 17864320 65536 365301162519 (eval% (live rows4000 17864320 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b367 : Block scale 17929856 17995392 367674793470 :=
  counted rows4000 17929856 65536 367674793470 (eval% (live rows4000 17929856 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b368 : Block scale 17995392 18060928 361913658600 :=
  counted rows4000 17995392 65536 361913658600 (eval% (live rows4000 17995392 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b369 : Block scale 18060928 18126464 360518187960 :=
  counted rows4000 18060928 65536 360518187960 (eval% (live rows4000 18060928 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b370 : Block scale 18126464 18192000 352559439648 :=
  counted rows4000 18126464 65536 352559439648 (eval% (live rows4000 18126464 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b371 : Block scale 18192000 18257536 352501576735 :=
  counted rows4000 18192000 65536 352501576735 (eval% (live rows4000 18192000 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b372 : Block scale 18257536 18323072 349735488354 :=
  counted rows4000 18257536 65536 349735488354 (eval% (live rows4000 18257536 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b373 : Block scale 18323072 18388608 347059457496 :=
  counted rows4000 18323072 65536 347059457496 (eval% (live rows4000 18323072 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b374 : Block scale 18388608 18454144 342519923749 :=
  counted rows4000 18388608 65536 342519923749 (eval% (live rows4000 18388608 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b375 : Block scale 18454144 18519680 339680374776 :=
  counted rows4000 18454144 65536 339680374776 (eval% (live rows4000 18454144 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b376 : Block scale 18519680 18585216 332790481881 :=
  counted rows4000 18519680 65536 332790481881 (eval% (live rows4000 18519680 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b377 : Block scale 18585216 18650752 342549172644 :=
  counted rows4000 18585216 65536 342549172644 (eval% (live rows4000 18585216 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b378 : Block scale 18650752 18716288 331004207178 :=
  counted rows4000 18650752 65536 331004207178 (eval% (live rows4000 18650752 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b379 : Block scale 18716288 18781824 332572602425 :=
  counted rows4000 18716288 65536 332572602425 (eval% (live rows4000 18716288 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b380 : Block scale 18781824 18847360 326627182665 :=
  counted rows4000 18781824 65536 326627182665 (eval% (live rows4000 18781824 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b381 : Block scale 18847360 18912896 330327717954 :=
  counted rows4000 18847360 65536 330327717954 (eval% (live rows4000 18847360 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b382 : Block scale 18912896 18978432 322339275160 :=
  counted rows4000 18912896 65536 322339275160 (eval% (live rows4000 18912896 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b383 : Block scale 18978432 19043968 323948333436 :=
  counted rows4000 18978432 65536 323948333436 (eval% (live rows4000 18978432 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b384 : Block scale 19043968 19109504 318468941175 :=
  counted rows4000 19043968 65536 318468941175 (eval% (live rows4000 19043968 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b385 : Block scale 19109504 19175040 322422383206 :=
  counted rows4000 19109504 65536 322422383206 (eval% (live rows4000 19109504 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b386 : Block scale 19175040 19240576 316468975490 :=
  counted rows4000 19175040 65536 316468975490 (eval% (live rows4000 19175040 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b387 : Block scale 19240576 19306112 309778684856 :=
  counted rows4000 19240576 65536 309778684856 (eval% (live rows4000 19240576 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b388 : Block scale 19306112 19371648 315245003500 :=
  counted rows4000 19306112 65536 315245003500 (eval% (live rows4000 19306112 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b389 : Block scale 19371648 19437184 310077716314 :=
  counted rows4000 19371648 65536 310077716314 (eval% (live rows4000 19371648 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b390 : Block scale 19437184 19502720 304496402216 :=
  counted rows4000 19437184 65536 304496402216 (eval% (live rows4000 19437184 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b391 : Block scale 19502720 19568256 308973618304 :=
  counted rows4000 19502720 65536 308973618304 (eval% (live rows4000 19502720 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b392 : Block scale 19568256 19633792 303825906279 :=
  counted rows4000 19568256 65536 303825906279 (eval% (live rows4000 19568256 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b393 : Block scale 19633792 19699328 304187595855 :=
  counted rows4000 19633792 65536 304187595855 (eval% (live rows4000 19633792 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b394 : Block scale 19699328 19764864 302063936672 :=
  counted rows4000 19699328 65536 302063936672 (eval% (live rows4000 19699328 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b395 : Block scale 19764864 19830400 300012908120 :=
  counted rows4000 19764864 65536 300012908120 (eval% (live rows4000 19764864 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b396 : Block scale 19830400 19895936 300779581912 :=
  counted rows4000 19830400 65536 300779581912 (eval% (live rows4000 19830400 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b397 : Block scale 19895936 19961472 292738419952 :=
  counted rows4000 19895936 65536 292738419952 (eval% (live rows4000 19895936 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b398 : Block scale 19961472 20000000 166541027646 :=
  counted rows4000 19961472 38528 166541027646 (eval% (live rows4000 19961472 38528)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b399 : Block scale 20000000 20065536 419149991617 :=
  counted rows1000 20000000 65536 419149991617 (eval% (live rows1000 20000000 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b400 : Block scale 20065536 20131072 419198227758 :=
  counted rows1000 20065536 65536 419198227758 (eval% (live rows1000 20065536 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b401 : Block scale 20131072 20196608 406109584725 :=
  counted rows1000 20131072 65536 406109584725 (eval% (live rows1000 20131072 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b402 : Block scale 20196608 20262144 413529697444 :=
  counted rows1000 20196608 65536 413529697444 (eval% (live rows1000 20196608 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b403 : Block scale 20262144 20327680 408179675295 :=
  counted rows1000 20262144 65536 408179675295 (eval% (live rows1000 20262144 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b404 : Block scale 20327680 20393216 406810421810 :=
  counted rows1000 20327680 65536 406810421810 (eval% (live rows1000 20327680 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b405 : Block scale 20393216 20458752 398910009015 :=
  counted rows1000 20393216 65536 398910009015 (eval% (live rows1000 20393216 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b406 : Block scale 20458752 20524288 397122950532 :=
  counted rows1000 20458752 65536 397122950532 (eval% (live rows1000 20458752 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b407 : Block scale 20524288 20589824 395350555050 :=
  counted rows1000 20524288 65536 395350555050 (eval% (live rows1000 20524288 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b408 : Block scale 20589824 20655360 394158746805 :=
  counted rows1000 20589824 65536 394158746805 (eval% (live rows1000 20589824 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b409 : Block scale 20655360 20720896 389505147500 :=
  counted rows1000 20655360 65536 389505147500 (eval% (live rows1000 20655360 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b410 : Block scale 20720896 20786432 392774710512 :=
  counted rows1000 20720896 65536 392774710512 (eval% (live rows1000 20720896 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b411 : Block scale 20786432 20851968 388913271556 :=
  counted rows1000 20786432 65536 388913271556 (eval% (live rows1000 20786432 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b412 : Block scale 20851968 20917504 382286685236 :=
  counted rows1000 20851968 65536 382286685236 (eval% (live rows1000 20851968 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b413 : Block scale 20917504 20983040 381083427963 :=
  counted rows1000 20917504 65536 381083427963 (eval% (live rows1000 20917504 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b414 : Block scale 20983040 21048576 381477596370 :=
  counted rows1000 20983040 65536 381477596370 (eval% (live rows1000 20983040 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b415 : Block scale 21048576 21114112 377706377130 :=
  counted rows1000 21048576 65536 377706377130 (eval% (live rows1000 21048576 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b416 : Block scale 21114112 21179648 374423176140 :=
  counted rows1000 21114112 65536 374423176140 (eval% (live rows1000 21114112 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b417 : Block scale 21179648 21245184 371262492568 :=
  counted rows1000 21179648 65536 371262492568 (eval% (live rows1000 21179648 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b418 : Block scale 21245184 21310720 371279682081 :=
  counted rows1000 21245184 65536 371279682081 (eval% (live rows1000 21245184 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b419 : Block scale 21310720 21376256 366137119936 :=
  counted rows1000 21310720 65536 366137119936 (eval% (live rows1000 21310720 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b420 : Block scale 21376256 21441792 365821368864 :=
  counted rows1000 21376256 65536 365821368864 (eval% (live rows1000 21376256 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b421 : Block scale 21441792 21507328 361630962180 :=
  counted rows1000 21441792 65536 361630962180 (eval% (live rows1000 21441792 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b422 : Block scale 21507328 21572864 362413799682 :=
  counted rows1000 21507328 65536 362413799682 (eval% (live rows1000 21507328 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b423 : Block scale 21572864 21638400 352866493350 :=
  counted rows1000 21572864 65536 352866493350 (eval% (live rows1000 21572864 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b424 : Block scale 21638400 21703936 358506407490 :=
  counted rows1000 21638400 65536 358506407490 (eval% (live rows1000 21638400 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b425 : Block scale 21703936 21769472 357406056480 :=
  counted rows1000 21703936 65536 357406056480 (eval% (live rows1000 21703936 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b426 : Block scale 21769472 21835008 352767462567 :=
  counted rows1000 21769472 65536 352767462567 (eval% (live rows1000 21769472 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b427 : Block scale 21835008 21900544 350736935121 :=
  counted rows1000 21835008 65536 350736935121 (eval% (live rows1000 21835008 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b428 : Block scale 21900544 21966080 347264908128 :=
  counted rows1000 21900544 65536 347264908128 (eval% (live rows1000 21900544 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b429 : Block scale 21966080 22031616 346895317808 :=
  counted rows1000 21966080 65536 346895317808 (eval% (live rows1000 21966080 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b430 : Block scale 22031616 22097152 344381368758 :=
  counted rows1000 22031616 65536 344381368758 (eval% (live rows1000 22031616 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b431 : Block scale 22097152 22162688 342997013492 :=
  counted rows1000 22097152 65536 342997013492 (eval% (live rows1000 22097152 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b432 : Block scale 22162688 22228224 339546367964 :=
  counted rows1000 22162688 65536 339546367964 (eval% (live rows1000 22162688 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b433 : Block scale 22228224 22293760 338559096048 :=
  counted rows1000 22228224 65536 338559096048 (eval% (live rows1000 22228224 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b434 : Block scale 22293760 22359296 335806955810 :=
  counted rows1000 22293760 65536 335806955810 (eval% (live rows1000 22293760 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b435 : Block scale 22359296 22424832 332921193900 :=
  counted rows1000 22359296 65536 332921193900 (eval% (live rows1000 22359296 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b436 : Block scale 22424832 22490368 334120077465 :=
  counted rows1000 22424832 65536 334120077465 (eval% (live rows1000 22424832 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b437 : Block scale 22490368 22555904 333361891758 :=
  counted rows1000 22490368 65536 333361891758 (eval% (live rows1000 22490368 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b438 : Block scale 22555904 22621440 328204082514 :=
  counted rows1000 22555904 65536 328204082514 (eval% (live rows1000 22555904 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b439 : Block scale 22621440 22686976 323569349176 :=
  counted rows1000 22621440 65536 323569349176 (eval% (live rows1000 22621440 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b440 : Block scale 22686976 22752512 323762114772 :=
  counted rows1000 22686976 65536 323762114772 (eval% (live rows1000 22686976 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b441 : Block scale 22752512 22818048 320354313756 :=
  counted rows1000 22752512 65536 320354313756 (eval% (live rows1000 22752512 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b442 : Block scale 22818048 22883584 318555177634 :=
  counted rows1000 22818048 65536 318555177634 (eval% (live rows1000 22818048 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b443 : Block scale 22883584 22949120 320017764465 :=
  counted rows1000 22883584 65536 320017764465 (eval% (live rows1000 22883584 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b444 : Block scale 22949120 23014656 315078674564 :=
  counted rows1000 22949120 65536 315078674564 (eval% (live rows1000 22949120 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b445 : Block scale 23014656 23080192 318535312056 :=
  counted rows1000 23014656 65536 318535312056 (eval% (live rows1000 23014656 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b446 : Block scale 23080192 23145728 314814137430 :=
  counted rows1000 23080192 65536 314814137430 (eval% (live rows1000 23080192 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b447 : Block scale 23145728 23211264 312660566875 :=
  counted rows1000 23145728 65536 312660566875 (eval% (live rows1000 23145728 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b448 : Block scale 23211264 23276800 308707292124 :=
  counted rows1000 23211264 65536 308707292124 (eval% (live rows1000 23211264 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b449 : Block scale 23276800 23342336 308374109192 :=
  counted rows1000 23276800 65536 308374109192 (eval% (live rows1000 23276800 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b450 : Block scale 23342336 23407872 309214401912 :=
  counted rows1000 23342336 65536 309214401912 (eval% (live rows1000 23342336 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b451 : Block scale 23407872 23473408 305769831978 :=
  counted rows1000 23407872 65536 305769831978 (eval% (live rows1000 23407872 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b452 : Block scale 23473408 23538944 304464117816 :=
  counted rows1000 23473408 65536 304464117816 (eval% (live rows1000 23473408 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b453 : Block scale 23538944 23604480 300533197848 :=
  counted rows1000 23538944 65536 300533197848 (eval% (live rows1000 23538944 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b454 : Block scale 23604480 23670016 300087149120 :=
  counted rows1000 23604480 65536 300087149120 (eval% (live rows1000 23604480 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b455 : Block scale 23670016 23735552 298284934176 :=
  counted rows1000 23670016 65536 298284934176 (eval% (live rows1000 23670016 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b456 : Block scale 23735552 23801088 295397513682 :=
  counted rows1000 23735552 65536 295397513682 (eval% (live rows1000 23735552 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b457 : Block scale 23801088 23866624 294302580032 :=
  counted rows1000 23801088 65536 294302580032 (eval% (live rows1000 23801088 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b458 : Block scale 23866624 23932160 289563625083 :=
  counted rows1000 23866624 65536 289563625083 (eval% (live rows1000 23866624 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b459 : Block scale 23932160 23997696 291541686546 :=
  counted rows1000 23932160 65536 291541686546 (eval% (live rows1000 23932160 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b460 : Block scale 23997696 24063232 289222195920 :=
  counted rows1000 23997696 65536 289222195920 (eval% (live rows1000 23997696 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b461 : Block scale 24063232 24128768 288685152840 :=
  counted rows1000 24063232 65536 288685152840 (eval% (live rows1000 24063232 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b462 : Block scale 24128768 24194304 284851808952 :=
  counted rows1000 24128768 65536 284851808952 (eval% (live rows1000 24128768 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b463 : Block scale 24194304 24259840 287103233862 :=
  counted rows1000 24194304 65536 287103233862 (eval% (live rows1000 24194304 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b464 : Block scale 24259840 24325376 280252902282 :=
  counted rows1000 24259840 65536 280252902282 (eval% (live rows1000 24259840 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b465 : Block scale 24325376 24390912 283240195480 :=
  counted rows1000 24325376 65536 283240195480 (eval% (live rows1000 24325376 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b466 : Block scale 24390912 24456448 280442674036 :=
  counted rows1000 24390912 65536 280442674036 (eval% (live rows1000 24390912 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b467 : Block scale 24456448 24521984 277804781608 :=
  counted rows1000 24456448 65536 277804781608 (eval% (live rows1000 24456448 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b468 : Block scale 24521984 24587520 278849618240 :=
  counted rows1000 24521984 65536 278849618240 (eval% (live rows1000 24521984 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b469 : Block scale 24587520 24653056 278026750276 :=
  counted rows1000 24587520 65536 278026750276 (eval% (live rows1000 24587520 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b470 : Block scale 24653056 24718592 275892405376 :=
  counted rows1000 24653056 65536 275892405376 (eval% (live rows1000 24653056 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b471 : Block scale 24718592 24784128 270765332816 :=
  counted rows1000 24718592 65536 270765332816 (eval% (live rows1000 24718592 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b472 : Block scale 24784128 24849664 272200538280 :=
  counted rows1000 24784128 65536 272200538280 (eval% (live rows1000 24784128 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b473 : Block scale 24849664 24915200 269795038800 :=
  counted rows1000 24849664 65536 269795038800 (eval% (live rows1000 24849664 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b474 : Block scale 24915200 24980736 270214026626 :=
  counted rows1000 24915200 65536 270214026626 (eval% (live rows1000 24915200 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b475 : Block scale 24980736 25046272 267227663736 :=
  counted rows1000 24980736 65536 267227663736 (eval% (live rows1000 24980736 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b476 : Block scale 25046272 25111808 267329496720 :=
  counted rows1000 25046272 65536 267329496720 (eval% (live rows1000 25046272 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b477 : Block scale 25111808 25177344 265999408160 :=
  counted rows1000 25111808 65536 265999408160 (eval% (live rows1000 25111808 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b478 : Block scale 25177344 25242880 262565624448 :=
  counted rows1000 25177344 65536 262565624448 (eval% (live rows1000 25177344 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b479 : Block scale 25242880 25308416 260576301944 :=
  counted rows1000 25242880 65536 260576301944 (eval% (live rows1000 25242880 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b480 : Block scale 25308416 25373952 262101206232 :=
  counted rows1000 25308416 65536 262101206232 (eval% (live rows1000 25308416 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b481 : Block scale 25373952 25439488 258512460924 :=
  counted rows1000 25373952 65536 258512460924 (eval% (live rows1000 25373952 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b482 : Block scale 25439488 25505024 258758337954 :=
  counted rows1000 25439488 65536 258758337954 (eval% (live rows1000 25439488 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b483 : Block scale 25505024 25570560 256815357252 :=
  counted rows1000 25505024 65536 256815357252 (eval% (live rows1000 25505024 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b484 : Block scale 25570560 25636096 256326518200 :=
  counted rows1000 25570560 65536 256326518200 (eval% (live rows1000 25570560 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b485 : Block scale 25636096 25701632 254682897300 :=
  counted rows1000 25636096 65536 254682897300 (eval% (live rows1000 25636096 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b486 : Block scale 25701632 25767168 253839886336 :=
  counted rows1000 25701632 65536 253839886336 (eval% (live rows1000 25701632 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b487 : Block scale 25767168 25832704 250983902816 :=
  counted rows1000 25767168 65536 250983902816 (eval% (live rows1000 25767168 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b488 : Block scale 25832704 25898240 249292472956 :=
  counted rows1000 25832704 65536 249292472956 (eval% (live rows1000 25832704 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b489 : Block scale 25898240 25963776 249493514718 :=
  counted rows1000 25898240 65536 249493514718 (eval% (live rows1000 25898240 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b490 : Block scale 25963776 26029312 246336816533 :=
  counted rows1000 25963776 65536 246336816533 (eval% (live rows1000 25963776 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b491 : Block scale 26029312 26094848 246455817498 :=
  counted rows1000 26029312 65536 246455817498 (eval% (live rows1000 26029312 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b492 : Block scale 26094848 26160384 245160705252 :=
  counted rows1000 26094848 65536 245160705252 (eval% (live rows1000 26094848 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b493 : Block scale 26160384 26225920 245132103096 :=
  counted rows1000 26160384 65536 245132103096 (eval% (live rows1000 26160384 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b494 : Block scale 26225920 26291456 242716302996 :=
  counted rows1000 26225920 65536 242716302996 (eval% (live rows1000 26225920 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b495 : Block scale 26291456 26356992 242751922370 :=
  counted rows1000 26291456 65536 242751922370 (eval% (live rows1000 26291456 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b496 : Block scale 26356992 26422528 239559742738 :=
  counted rows1000 26356992 65536 239559742738 (eval% (live rows1000 26356992 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b497 : Block scale 26422528 26488064 237570732020 :=
  counted rows1000 26422528 65536 237570732020 (eval% (live rows1000 26422528 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b498 : Block scale 26488064 26553600 237850384296 :=
  counted rows1000 26488064 65536 237850384296 (eval% (live rows1000 26488064 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b499 : Block scale 26553600 26619136 238464773582 :=
  counted rows1000 26553600 65536 238464773582 (eval% (live rows1000 26553600 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b500 : Block scale 26619136 26684672 235288001408 :=
  counted rows1000 26619136 65536 235288001408 (eval% (live rows1000 26619136 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b501 : Block scale 26684672 26750208 234302237836 :=
  counted rows1000 26684672 65536 234302237836 (eval% (live rows1000 26684672 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b502 : Block scale 26750208 26815744 235978506572 :=
  counted rows1000 26750208 65536 235978506572 (eval% (live rows1000 26750208 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b503 : Block scale 26815744 26881280 232406748248 :=
  counted rows1000 26815744 65536 232406748248 (eval% (live rows1000 26815744 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b504 : Block scale 26881280 26946816 232437383386 :=
  counted rows1000 26881280 65536 232437383386 (eval% (live rows1000 26881280 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b505 : Block scale 26946816 27012352 230619582012 :=
  counted rows1000 26946816 65536 230619582012 (eval% (live rows1000 26946816 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b506 : Block scale 27012352 27077888 228487742688 :=
  counted rows1000 27012352 65536 228487742688 (eval% (live rows1000 27012352 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b507 : Block scale 27077888 27143424 228856043600 :=
  counted rows1000 27077888 65536 228856043600 (eval% (live rows1000 27077888 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b508 : Block scale 27143424 27208960 225336289680 :=
  counted rows1000 27143424 65536 225336289680 (eval% (live rows1000 27143424 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b509 : Block scale 27208960 27274496 224954496217 :=
  counted rows1000 27208960 65536 224954496217 (eval% (live rows1000 27208960 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b510 : Block scale 27274496 27340032 227047219890 :=
  counted rows1000 27274496 65536 227047219890 (eval% (live rows1000 27274496 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b511 : Block scale 27340032 27405568 223685711040 :=
  counted rows1000 27340032 65536 223685711040 (eval% (live rows1000 27340032 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b512 : Block scale 27405568 27471104 222776942368 :=
  counted rows1000 27405568 65536 222776942368 (eval% (live rows1000 27405568 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b513 : Block scale 27471104 27536640 222457334724 :=
  counted rows1000 27471104 65536 222457334724 (eval% (live rows1000 27471104 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b514 : Block scale 27536640 27602176 218392866000 :=
  counted rows1000 27536640 65536 218392866000 (eval% (live rows1000 27536640 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b515 : Block scale 27602176 27667712 219955863771 :=
  counted rows1000 27602176 65536 219955863771 (eval% (live rows1000 27602176 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b516 : Block scale 27667712 27733248 217216851704 :=
  counted rows1000 27667712 65536 217216851704 (eval% (live rows1000 27667712 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b517 : Block scale 27733248 27798784 217413624744 :=
  counted rows1000 27733248 65536 217413624744 (eval% (live rows1000 27733248 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b518 : Block scale 27798784 27864320 216441481646 :=
  counted rows1000 27798784 65536 216441481646 (eval% (live rows1000 27798784 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b519 : Block scale 27864320 27929856 215166956779 :=
  counted rows1000 27864320 65536 215166956779 (eval% (live rows1000 27864320 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b520 : Block scale 27929856 27995392 214440414000 :=
  counted rows1000 27929856 65536 214440414000 (eval% (live rows1000 27929856 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b521 : Block scale 27995392 28060928 212748584874 :=
  counted rows1000 27995392 65536 212748584874 (eval% (live rows1000 27995392 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b522 : Block scale 28060928 28126464 213559374360 :=
  counted rows1000 28060928 65536 213559374360 (eval% (live rows1000 28060928 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b523 : Block scale 28126464 28192000 212034414066 :=
  counted rows1000 28126464 65536 212034414066 (eval% (live rows1000 28126464 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b524 : Block scale 28192000 28257536 211804680972 :=
  counted rows1000 28192000 65536 211804680972 (eval% (live rows1000 28192000 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b525 : Block scale 28257536 28323072 207892830700 :=
  counted rows1000 28257536 65536 207892830700 (eval% (live rows1000 28257536 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b526 : Block scale 28323072 28388608 209200636050 :=
  counted rows1000 28323072 65536 209200636050 (eval% (live rows1000 28323072 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b527 : Block scale 28388608 28454144 206051997316 :=
  counted rows1000 28388608 65536 206051997316 (eval% (live rows1000 28388608 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b528 : Block scale 28454144 28519680 206314344576 :=
  counted rows1000 28454144 65536 206314344576 (eval% (live rows1000 28454144 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b529 : Block scale 28519680 28585216 205736079330 :=
  counted rows1000 28519680 65536 205736079330 (eval% (live rows1000 28519680 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b530 : Block scale 28585216 28650752 204549040804 :=
  counted rows1000 28585216 65536 204549040804 (eval% (live rows1000 28585216 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b531 : Block scale 28650752 28716288 203687429000 :=
  counted rows1000 28650752 65536 203687429000 (eval% (live rows1000 28650752 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b532 : Block scale 28716288 28781824 202880050695 :=
  counted rows1000 28716288 65536 202880050695 (eval% (live rows1000 28716288 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b533 : Block scale 28781824 28847360 201546757412 :=
  counted rows1000 28781824 65536 201546757412 (eval% (live rows1000 28781824 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b534 : Block scale 28847360 28912896 201689518032 :=
  counted rows1000 28847360 65536 201689518032 (eval% (live rows1000 28847360 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b535 : Block scale 28912896 28978432 198192355628 :=
  counted rows1000 28912896 65536 198192355628 (eval% (live rows1000 28912896 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b536 : Block scale 28978432 29043968 199059360108 :=
  counted rows1000 28978432 65536 199059360108 (eval% (live rows1000 28978432 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b537 : Block scale 29043968 29109504 199276380730 :=
  counted rows1000 29043968 65536 199276380730 (eval% (live rows1000 29043968 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b538 : Block scale 29109504 29175040 196963947350 :=
  counted rows1000 29109504 65536 196963947350 (eval% (live rows1000 29109504 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b539 : Block scale 29175040 29240576 196526499168 :=
  counted rows1000 29175040 65536 196526499168 (eval% (live rows1000 29175040 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b540 : Block scale 29240576 29306112 196909680672 :=
  counted rows1000 29240576 65536 196909680672 (eval% (live rows1000 29240576 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b541 : Block scale 29306112 29371648 194562901710 :=
  counted rows1000 29306112 65536 194562901710 (eval% (live rows1000 29306112 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b542 : Block scale 29371648 29437184 192745124800 :=
  counted rows1000 29371648 65536 192745124800 (eval% (live rows1000 29371648 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b543 : Block scale 29437184 29502720 193918899376 :=
  counted rows1000 29437184 65536 193918899376 (eval% (live rows1000 29437184 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b544 : Block scale 29502720 29568256 192851533952 :=
  counted rows1000 29502720 65536 192851533952 (eval% (live rows1000 29502720 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b545 : Block scale 29568256 29633792 191906092880 :=
  counted rows1000 29568256 65536 191906092880 (eval% (live rows1000 29568256 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b546 : Block scale 29633792 29699328 188188593813 :=
  counted rows1000 29633792 65536 188188593813 (eval% (live rows1000 29633792 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b547 : Block scale 29699328 29764864 190102588800 :=
  counted rows1000 29699328 65536 190102588800 (eval% (live rows1000 29699328 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b548 : Block scale 29764864 29830400 186647702280 :=
  counted rows1000 29764864 65536 186647702280 (eval% (live rows1000 29764864 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b549 : Block scale 29830400 29895936 186525236772 :=
  counted rows1000 29830400 65536 186525236772 (eval% (live rows1000 29830400 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b550 : Block scale 29895936 29961472 188684533536 :=
  counted rows1000 29895936 65536 188684533536 (eval% (live rows1000 29895936 65536)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b551 : Block scale 29961472 30000000 110060290340 :=
  counted rows1000 29961472 38528 110060290340 (eval% (live rows1000 29961472 38528)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified : OMA.R_oeis_a316189_R1.H2 :=
  finish (by decide) (join (join (join (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 (join b15 b16))))) (join (join (join (join b17 b18) (join b19 b20)) (join (join b21 b22) (join b23 b24))) (join (join (join b25 b26) (join b27 b28)) (join (join b29 b30) (join b31 (join b32 b33)))))) (join (join (join (join (join b34 b35) (join b36 b37)) (join (join b38 b39) (join b40 b41))) (join (join (join b42 b43) (join b44 b45)) (join (join b46 b47) (join b48 (join b49 b50))))) (join (join (join (join b51 b52) (join b53 b54)) (join (join b55 b56) (join b57 (join b58 b59)))) (join (join (join b60 b61) (join b62 b63)) (join (join b64 b65) (join b66 (join b67 b68))))))) (join (join (join (join (join (join b69 b70) (join b71 b72)) (join (join b73 b74) (join b75 b76))) (join (join (join b77 b78) (join b79 b80)) (join (join b81 b82) (join b83 (join b84 b85))))) (join (join (join (join b86 b87) (join b88 b89)) (join (join b90 b91) (join b92 b93))) (join (join (join b94 b95) (join b96 b97)) (join (join b98 b99) (join b100 (join b101 b102)))))) (join (join (join (join (join b103 b104) (join b105 b106)) (join (join b107 b108) (join b109 b110))) (join (join (join b111 b112) (join b113 b114)) (join (join b115 b116) (join b117 (join b118 b119))))) (join (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 (join b127 b128)))) (join (join (join b129 b130) (join b131 b132)) (join (join b133 b134) (join b135 (join b136 b137)))))))) (join (join (join (join (join (join (join b138 b139) (join b140 b141)) (join (join b142 b143) (join b144 b145))) (join (join (join b146 b147) (join b148 b149)) (join (join b150 b151) (join b152 (join b153 b154))))) (join (join (join (join b155 b156) (join b157 b158)) (join (join b159 b160) (join b161 b162))) (join (join (join b163 b164) (join b165 b166)) (join (join b167 b168) (join b169 (join b170 b171)))))) (join (join (join (join (join b172 b173) (join b174 b175)) (join (join b176 b177) (join b178 b179))) (join (join (join b180 b181) (join b182 b183)) (join (join b184 b185) (join b186 (join b187 b188))))) (join (join (join (join b189 b190) (join b191 b192)) (join (join b193 b194) (join b195 (join b196 b197)))) (join (join (join b198 b199) (join b200 b201)) (join (join b202 b203) (join b204 (join b205 b206))))))) (join (join (join (join (join (join b207 b208) (join b209 b210)) (join (join b211 b212) (join b213 b214))) (join (join (join b215 b216) (join b217 b218)) (join (join b219 b220) (join b221 (join b222 b223))))) (join (join (join (join b224 b225) (join b226 b227)) (join (join b228 b229) (join b230 b231))) (join (join (join b232 b233) (join b234 b235)) (join (join b236 b237) (join b238 (join b239 b240)))))) (join (join (join (join (join b241 b242) (join b243 b244)) (join (join b245 b246) (join b247 b248))) (join (join (join b249 b250) (join b251 b252)) (join (join b253 b254) (join b255 (join b256 b257))))) (join (join (join (join b258 b259) (join b260 b261)) (join (join b262 b263) (join b264 (join b265 b266)))) (join (join (join b267 b268) (join b269 b270)) (join (join b271 b272) (join b273 (join b274 b275))))))))) (join (join (join (join (join (join (join (join b276 b277) (join b278 b279)) (join (join b280 b281) (join b282 b283))) (join (join (join b284 b285) (join b286 b287)) (join (join b288 b289) (join b290 (join b291 b292))))) (join (join (join (join b293 b294) (join b295 b296)) (join (join b297 b298) (join b299 b300))) (join (join (join b301 b302) (join b303 b304)) (join (join b305 b306) (join b307 (join b308 b309)))))) (join (join (join (join (join b310 b311) (join b312 b313)) (join (join b314 b315) (join b316 b317))) (join (join (join b318 b319) (join b320 b321)) (join (join b322 b323) (join b324 (join b325 b326))))) (join (join (join (join b327 b328) (join b329 b330)) (join (join b331 b332) (join b333 (join b334 b335)))) (join (join (join b336 b337) (join b338 b339)) (join (join b340 b341) (join b342 (join b343 b344))))))) (join (join (join (join (join (join b345 b346) (join b347 b348)) (join (join b349 b350) (join b351 b352))) (join (join (join b353 b354) (join b355 b356)) (join (join b357 b358) (join b359 (join b360 b361))))) (join (join (join (join b362 b363) (join b364 b365)) (join (join b366 b367) (join b368 b369))) (join (join (join b370 b371) (join b372 b373)) (join (join b374 b375) (join b376 (join b377 b378)))))) (join (join (join (join (join b379 b380) (join b381 b382)) (join (join b383 b384) (join b385 b386))) (join (join (join b387 b388) (join b389 b390)) (join (join b391 b392) (join b393 (join b394 b395))))) (join (join (join (join b396 b397) (join b398 b399)) (join (join b400 b401) (join b402 (join b403 b404)))) (join (join (join b405 b406) (join b407 b408)) (join (join b409 b410) (join b411 (join b412 b413)))))))) (join (join (join (join (join (join (join b414 b415) (join b416 b417)) (join (join b418 b419) (join b420 b421))) (join (join (join b422 b423) (join b424 b425)) (join (join b426 b427) (join b428 (join b429 b430))))) (join (join (join (join b431 b432) (join b433 b434)) (join (join b435 b436) (join b437 b438))) (join (join (join b439 b440) (join b441 b442)) (join (join b443 b444) (join b445 (join b446 b447)))))) (join (join (join (join (join b448 b449) (join b450 b451)) (join (join b452 b453) (join b454 b455))) (join (join (join b456 b457) (join b458 b459)) (join (join b460 b461) (join b462 (join b463 b464))))) (join (join (join (join b465 b466) (join b467 b468)) (join (join b469 b470) (join b471 (join b472 b473)))) (join (join (join b474 b475) (join b476 b477)) (join (join b478 b479) (join b480 (join b481 b482))))))) (join (join (join (join (join (join b483 b484) (join b485 b486)) (join (join b487 b488) (join b489 b490))) (join (join (join b491 b492) (join b493 b494)) (join (join b495 b496) (join b497 (join b498 b499))))) (join (join (join (join b500 b501) (join b502 b503)) (join (join b504 b505) (join b506 b507))) (join (join (join b508 b509) (join b510 b511)) (join (join b512 b513) (join b514 (join b515 b516)))))) (join (join (join (join (join b517 b518) (join b519 b520)) (join (join b521 b522) (join b523 b524))) (join (join (join b525 b526) (join b527 b528)) (join (join b529 b530) (join b531 (join b532 b533))))) (join (join (join (join b534 b535) (join b536 b537)) (join (join b538 b539) (join b540 (join b541 b542)))) (join (join (join b543 b544) (join b545 b546)) (join (join b547 b548) (join b549 (join b550 b551)))))))))) (by decide +kernel)

end A316189Certificate

theorem OMA.solution : OMA.R_oeis_a316189_R1.H2 := A316189Certificate.certified
