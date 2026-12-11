import OMAReductions.R_oeis_a288244_R1_H1_R1

/-!
# The complementary finite range of A288244

For each eligible fourth prime below 100000000, a bitmap tests whether three
previous primes lie within a radius whose cubed distance certifies the product
bound. This criterion leaves 367 endpoints. At each such endpoint, we test an
ordered triple of prime witnesses or identify one of the eleven excluded ranks.

@RAMPKORV enumerated the exceptions in the host reduction. The parent reduction
credits Sudharsan Rajendiran and @i-kacba. The odd progression sieve and
population lemmas come from @VashaTS's Apache-2.0 Firoozbakht proof at
0b4bf722b5; the exact prime counts adapt the companion proof of the eleven ranks.
-/
namespace OMA.PrimeProgression

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, k =>
      if k = 0 then 0 else
        let h := k/2
        let lower := repeatMarks p d h
        let upper := lower <<< (p*h)
        let extra := if k%2 = 1 then 1 <<< (p*(2*h)) else 0
        lower ||| (upper ||| extra)

private theorem or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit]

private theorem shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i-s) := by simp [Bit]

private theorem one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

theorem repeatMarks_bit (p d k i : ℕ) (hk : k < 2^d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p*j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k/2 < 2^d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k/2) i hd]
    have sec : Bit (repeatMarks p d (k/2)) (i-p*(k/2)) ↔
        ∃ j < k/2, i-p*(k/2) = p*j := ih _ _ hd
    rw [sec]
    constructor
    · rintro (⟨j, hj, eq⟩ | (⟨hle, j, hj, hq⟩ | tail))
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k/2+j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k%2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2*(k/2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j,hj,rfl⟩
      by_cases hj' : j < k/2
      · exact Or.inl ⟨j,hj',rfl⟩
      · right
        by_cases hhigh : j < 2*(k/2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j-k/2, by omega, (Nat.mul_sub p j (k/2)).symm⟩
        · right
          have h0 : k%2 = 1 := by omega
          have h1 : j = 2*(k/2) := by omega
          rw [if_pos h0, one_mark, h1]

def firstOffset (p base : ℕ) : ℕ :=
  p*p/2 + p*((base-p*p/2 +(p-1))/p) - base

def primeMarks (p depth base width : ℕ) : ℕ :=
  let offset := firstOffset p base
  if offset < width then
    repeatMarks p depth (1+(width-1-offset)/p) <<< offset
  else 0

def composite (ps : List ℕ) (depth base width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks p depth base width ||| mask)
    (if base=0 then 1 else 0)

private theorem mark_contains {p d base width i j : ℕ} (hp : 0 < p)
    (hw : width < 2^d) (hi : i < width)
    (hj : base+i = p*p/2 + p*j) : Bit (primeMarks p d base width) i := by
  let start := p*p/2
  let need := base-start
  let q := (need+(p-1))/p
  change base+i = start+p*j at hj
  have hbase : base ≤ start+p*q := by
    have hmod := Nat.mod_lt (need+(p-1)) hp
    have hdiv := Nat.div_add_mod (need+(p-1)) p
    change p*q+(need+(p-1))%p=need+(p-1) at hdiv
    dsimp [need] at hdiv hmod
    omega
  have hq : q ≤ j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul, Nat.mul_comm j p]
    dsimp [need]
    omega
  let t := j-q
  let offset := firstOffset p base
  have ht : p*t = p*j-p*q := Nat.mul_sub p j q
  have hoff : offset = start+p*q-base := rfl
  have he : i = offset+p*t := by
    rw [ht,hoff]
    have hmul := Nat.mul_le_mul_left p hq
    omega
  have hinside : offset < width := by omega
  have hcount : t < 1+(width-1-offset)/p := by
    have hm : p*t ≤ width-1-offset := by omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hm : t*p ≤ width-1-offset)
    omega
  have hdepth : 1+(width-1-offset)/p < 2^d := by
    have hd := Nat.div_le_self (width-1-offset) p
    omega
  unfold primeMarks
  rw [if_pos hinside, shift_bit]
  refine ⟨by omega, (repeatMarks_bit _ _ _ _ hdepth).mpr ⟨t,hcount,?_⟩⟩
  omega

private theorem marked_if_mem {ps : List ℕ} {p depth base width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks p depth base width) i) :
    Bit (composite ps depth base width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks q depth base width ||| composite ps depth base width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl|h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private theorem unit_marked (ps : List ℕ) (depth width : ℕ) :
    Bit (composite ps depth 0 width) 0 := by
  induction ps with
  | nil => simp [composite, Bit]
  | cons p ps ih =>
    change Bit (primeMarks p depth 0 width ||| composite ps depth 0 width) 0
    exact or_bit.mpr (Or.inr ih)

private theorem odd_factor {p q x : ℕ} (he : x=p*q) (odd : x%2=1) :
    p%2=1 ∧ q%2=1 := by
  rw [he, Nat.mul_mod] at odd
  have hp := Nat.mod_lt p (by decide : 0<2)
  have hq := Nat.mod_lt q (by decide : 0<2)
  have notp : p%2≠0 := by intro h; simp [h] at odd
  have notq : q%2≠0 := by intro h; simp [h] at odd
  omega

theorem unmarked_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hwidth : width < 2^depth) (hi : i<width)
    (hxbound : 2*(base+i)+1 < (bound+1)^2)
    (hx : (composite ps depth base width).testBit i = false) :
    (2*(base+i)+1).Prime := by
  let x := 2*(base+i)+1
  have hpos : 0<x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hb : base=0 := by dsimp [x] at eq; omega
    have hz : i=0 := by dsimp [x] at eq; omega
    rw [hb,hz] at hx
    have hu := unit_marked ps depth width
    change (composite ps depth 0 width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have prime : p.Prime := Nat.minFac_prime hn
  have sq : p^2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have small : p ≤ bound := by
    by_contra! h
    have hs : (bound+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound+1)^2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p*q at eq
  have odd : x%2=1 := by dsimp [x]; omega
  obtain ⟨op, oq⟩ := odd_factor eq odd
  have hp := prime.pos
  have order : p ≤ q := by
    rw [eq, pow_two] at sq
    exact Nat.le_of_mul_le_mul_left sq hp
  let j := (q-p)/2
  have qp : q=p+2*j := by dsimp [j]; omega
  have mul : p*q = p*p + 2*(p*j) := by rw [qp]; ring
  have oddSquare : (p*p)%2=1 := by rw [Nat.mul_mod,op]
  have hline : base+i = p*p/2+p*j := by dsimp [x] at eq; omega
  have hh := marked_if_mem (complete p small prime op) (mark_contains hp hwidth hi hline)
  change (composite ps depth base width).testBit i = true at hh
  rw [hx] at hh
  contradiction

end OMA.PrimeProgression

namespace OMA.PrimePopulation

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private theorem divide (left right word : ℕ) :
    population (left+right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private theorem crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i member
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp member]

private def octet (word : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256)))%16

private theorem octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private theorem octet_exact (word : ℕ) : octet word = population 8 word := by
  have exact_table := octet_table ⟨word%256, Nat.mod_lt _ (by decide)⟩
  have lookup : octet (word%256) = octet word := by simp [octet]
  rw [lookup] at exact_table
  exact exact_table.trans (crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private theorem pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8+(8+(8+8)) by decide, divide 8 24, divide 8 16, divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def width (n : ℕ) : ℕ := 32*2^n

private theorem double_width (n : ℕ) : width (n+1) = width n + width n := by
  simp [width, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem population_full (n : ℕ) : population n ((1 <<< n)-1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = _ := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word => if word = 0 then 0 else
      if word = (1 <<< width 0)-1 then width 0 else pop32 word
  | step+1, word =>
    if word = 0 then 0 else if word = (1 <<< width (step+1))-1 then width (step+1) else
      let half := width step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

theorem exactCount (depth word : ℕ) : countBlock depth word = population (width depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width 0)-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        exact pop32_exact word
  | succ depth ih =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width (depth+1))-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        dsimp only
        rw [ih, ih, double_width, divide, crop]

theorem card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1:ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def prefixPop (depth width word : ℕ) : ℕ :=
  countBlock depth (word % (1 <<< width))

theorem prefixPop_exact {depth width word : ℕ} (h : width ≤ 32*2^depth) :
    prefixPop depth width word = population width word := by
  unfold prefixPop
  rw [exactCount]
  have hw : PrimePopulation.width depth = width+(PrimePopulation.width depth-width) := by
    change width ≤ PrimePopulation.width depth at h
    omega
  conv_lhs => rw [hw,divide,crop]
  have hz : (word % (1 <<< width)) >>> width = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  simp [hz,population]

def oddCount (width : ℕ) : ℕ :=
  Nat.count (fun i => (2*i+1).Prime) width

def checkedSegment (ps : List ℕ) (markDepth popDepth base width : ℕ) : ℕ :=
  width - prefixPop popDepth width (OMA.PrimeProgression.composite ps markDepth base width)

theorem oddCount_le_primeCounting {n slots : ℕ} (lo : 2 ≤ n) (hi : slots ≤ (n+1)/2) :
    1+oddCount slots ≤ n.primeCounting := by
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j eq; change 2*i+1 = 2*j+1 at eq; omega⟩
  let odd := ((Finset.range slots).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    change 2*i+1 = 2 at eq
    omega
  have incl : insert 2 odd ⊆ Nat.primesLE n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primesLE.mpr ⟨lo,Nat.prime_two⟩
    · obtain ⟨i,hi',eq⟩ := Finset.mem_map.mp hx
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hi'
      have hlt := Finset.mem_range.mp hr
      change 2*i+1 = x at eq
      exact Nat.mem_primesLE.mpr ⟨by omega,eq ▸ hp⟩
  have h := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have hc : odd.card = oddCount slots := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

namespace OMA.PrimePopulation

theorem oddCount_eq_primeCounting {n : ℕ} (hn : 2≤n) :
    n.primeCounting = 1+oddCount ((n+1)/2) := by
  apply le_antisymm ?_ (oddCount_le_primeCounting hn (slots := (n+1)/2) (le_refl _))
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by
    intro i j eq
    change 2*i+1=2*j+1 at eq
    omega⟩
  let odd := ((Finset.range ((n+1)/2)).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro has
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp has
    change 2*i+1=2 at eq
    omega
  have covers : Nat.primesLE n ⊆ insert 2 odd := by
    intro p hp
    obtain ⟨hpn,prime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_insert.mpr
    rcases prime.eq_two_or_odd with e|r
    · exact Or.inl e
    · right
      have value : 2*(p/2)+1=p := by omega
      have hlt : p/2<(n+1)/2 := by omega
      exact Finset.mem_map.mpr ⟨p/2,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt,value.symm ▸ prime⟩,value⟩
  have h := Finset.card_le_card covers
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have eq : odd.card=oddCount ((n+1)/2) := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation
/- The test uses each odd trial divisor up through the relevant square root. -/
namespace OMA.PrimeSieveBase

private def checks (trial q : ℕ) : Bool :=
  decide (3≤q ∧ q%2=1) &&
  (List.range' 3 (trial-2)).all (fun k => decide (q≤k ∨ q%k≠0))

def smallPrimes (bound trial : ℕ) : List ℕ :=
  (List.range (bound+1)).filter (checks trial)

theorem mem_smallPrimes {q bound trial : ℕ} (hq : q≤bound) (prime : q.Prime) (odd : q%2=1) :
    q ∈ smallPrimes bound trial := by
  unfold smallPrimes checks
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨by omega,⟨by have := prime.two_le; omega,odd⟩,?_⟩
  intro k member
  have lower := (List.mem_range'_1.mp member).1
  by_cases order : q≤k
  · exact Or.inl order
  · right
    intro zero
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero zero) (by omega) (by omega) prime

end OMA.PrimeSieveBase

namespace OMA.GapRanks
open OMA.PrimeProgression OMA.PrimePopulation

private theorem mark_excludes_prime {p d base width i : ℕ} (hp : 3 ≤ p)
    (ho : p%2 = 1) (hw : width < 2^d) (mark : Bit (primeMarks p d base width) i) :
    ¬ (2*(base+i)+1).Prime := by
  simp only [primeMarks] at mark
  split at mark
  next inside =>
    obtain ⟨off, bit⟩ := (show firstOffset p base ≤ i ∧
      Bit (repeatMarks p d (1+(width-1-firstOffset p base)/p)) (i-firstOffset p base) by
        simpa [Bit] using mark)
    have small : 1+(width-1-firstOffset p base)/p < 2^d := by
      have := Nat.div_le_self (width-1-firstOffset p base) p
      omega
    obtain ⟨j,_,hj⟩ := (repeatMarks_bit _ _ _ _ small).mp bit
    let start := p*p/2
    let z := (base-start+(p-1))/p
    have up : base ≤ start+p*z := by
      have md := Nat.mod_lt (base-start+(p-1)) (by omega : 0 < p)
      have dd := Nat.div_add_mod (base-start+(p-1)) p
      change p*z + (base-start+(p-1))%p = base-start+(p-1) at dd
      omega
    have offeq : firstOffset p base = start+p*z-base := rfl
    have eq : base+i = start + p*z+p*j := by omega
    have odd : (p*p)%2=1 := by rw [Nat.mul_mod,ho]
    have square : 2*start+1 = p*p := by dsimp [start]; omega
    have fac : 2*(base+i)+1 = p*(p+2*z+2*j) := by
      rw [eq]; linear_combination square
    apply Nat.not_prime_of_dvd_of_lt (show p ∣ 2*(base+i)+1 from ⟨_,fac⟩) (by omega)
    rw [fac]
    nlinarith
  next => simp [Bit] at mark

theorem prime_unmarked {ps : List ℕ} {d base width i : ℕ}
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1) (hw : width < 2^d)
    (prime : (2*(base+i)+1).Prime) :
    (composite ps d base width).testBit i = false := by
  induction ps with
  | nil =>
    by_cases hb : base=0
    · subst base
      have hi : i ≠ 0 := by intro e; subst i; exact Nat.not_prime_one prime
      change (1 : ℕ).testBit i = false
      exact Bool.eq_false_iff.mpr (fun h => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
    · simp [composite,hb]
  | cons p ps ih =>
    have t := sound p (List.mem_cons_self ..)
    have h := ih (fun q hq => sound q (List.mem_cons_of_mem _ hq))
    have hno : ¬Bit (primeMarks p d base width) i :=
      fun mark => mark_excludes_prime t.1 t.2 hw mark prime
    change ((primeMarks p d base width) ||| (composite ps d base width)).testBit i = false
    simp [Nat.testBit_or,h,Bool.eq_false_iff.mpr hno]

theorem segment_exact {ps : List ℕ} {bound d depth base width : ℕ}
    (full : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (hw : width < 2^d) (hp : width ≤ 32*2^depth)
    (limit : 2*(base+width) ≤ (bound+1)^2) :
    checkedSegment ps d depth base width =
      Nat.count (fun i => (2*(base+i)+1).Prime) width := by
  unfold checkedSegment
  rw [prefixPop_exact hp,card_eq,Nat.count_eq_card_filter_range]
  let word := composite ps d base width
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range width)
    (fun i => word.testBit i = true)
  rw [Finset.card_range] at total
  have eq : (Finset.range width).filter (fun i => ¬word.testBit i = true) =
      (Finset.range width).filter (fun i => (2*(base+i)+1).Prime) := by
    apply Finset.filter_congr
    intro i hi
    constructor
    · intro zero
      exact unmarked_prime full hw (Finset.mem_range.mp hi) (by
        have := Finset.mem_range.mp hi; omega) (Bool.eq_false_iff.mpr zero)
    · intro prime
      have h := prime_unmarked sound hw (base:=base) (i:=i) prime
      change ¬(composite ps d base width).testBit i = true
      simp [h]
  rw [eq] at total
  change width - ((Finset.range width).filter (fun i => word.testBit i = true)).card = _
  omega

theorem advance {ps : List ℕ} {bound d depth base width c v : ℕ}
    (full : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (hw : width < 2^d) (hp : width ≤ 32*2^depth)
    (limit : 2*(base+width) ≤ (bound+1)^2) (old : oddCount base = c)
    (seg : checkedSegment ps d depth base width = v) : oddCount (base+width) = c+v := by
  change Nat.count _ (base+width) = c+v
  rw [Nat.count_add, ← segment_exact full sound hw hp limit, seg]
  exact congrArg (·+v) old

theorem rank_of_count {slots k x : ℕ} (hx : x=2*slots+1) (lo : 0<slots)
    (cnt : oddCount slots=k-2) (hk : 2≤k) (prime : x.Prime) :
    OMA.S_oeis_a288244.prime k = x := by
  have hpc := oddCount_eq_primeCounting (n:=x-1) (by omega)
  have hcount : Nat.count Nat.Prime x = k-1 := by
    rw [show x=(x-1)+1 by omega]
    change (x-1).primeCounting = k-1
    rw [hpc,show (x-1+1)/2=slots by omega,cnt]
    omega
  unfold OMA.S_oeis_a288244.prime
  rw [← hcount,Nat.nth_count prime]

end OMA.GapRanks



/-! Bitmaps for windows containing at least one, two, or three marked positions. -/
namespace OMA.GapWindow

structure Marks where
  one : ℕ
  two : ℕ
  three : ℕ

def windowCount (word n i : ℕ) : ℕ :=
  Nat.count (fun j => j ≤ i ∧ word.testBit (i-j) = true) n

def Sound (word n : ℕ) (a : Marks) : Prop :=
  ∀ i, (a.one.testBit i = true → 1 ≤ windowCount word n i) ∧
    (a.two.testBit i = true → 2 ≤ windowCount word n i) ∧
    (a.three.testBit i = true → 3 ≤ windowCount word n i)

def merge (w : ℕ) (a b : Marks) : Marks :=
  let x := b.one <<< w
  let y := b.two <<< w
  ⟨a.one ||| x, a.two ||| (a.one &&& x) ||| y,
    a.three ||| (a.two &&& x) ||| (a.one &&& y) ||| (b.three <<< w)⟩

private theorem split_count (word a b i : ℕ) : windowCount word (a+b) i =
    windowCount word a i + if a ≤ i then windowCount word b (i-a) else 0 := by
  unfold windowCount
  rw [Nat.count_add]
  congr 1
  by_cases h : a ≤ i
  · rw [if_pos h]
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rw [Nat.sub_sub]
    constructor <;> rintro ⟨hj,hb⟩ <;> exact ⟨by omega, hb⟩
  · rw [if_neg h]
    apply Nat.eq_zero_of_le_zero
    rw [Nat.count_eq_card_filter_range]
    have eq : ((Finset.range b).filter fun j => a+j ≤ i ∧ word.testBit (i-(a+j)) = true) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _ hh
      omega
    simp [eq]

private theorem shifted {m w i k word n : ℕ}
    (h : ∀ t, m.testBit t = true → k ≤ windowCount word n t)
    (hb : (m <<< w).testBit i = true) :
    k ≤ if w ≤ i then windowCount word n (i-w) else 0 := by
  have ⟨le,bit⟩ : w ≤ i ∧ m.testBit (i-w) = true := by simpa using hb
  simpa [le] using h (i-w) bit

theorem merge_sound {word n m : ℕ} {a b : Marks}
    (ha : Sound word n a) (hb : Sound word m b) : Sound word (n+m) (merge n a b) := by
  intro i
  obtain ⟨a1,a2,a3⟩ := ha i
  let R := if n ≤ i then windowCount word m (i-n) else 0
  have b1 : (b.one <<< n).testBit i = true → 1 ≤ R := shifted (fun t => (hb t).1)
  have b2 : (b.two <<< n).testBit i = true → 2 ≤ R := shifted (fun t => (hb t).2.1)
  have b3 : (b.three <<< n).testBit i = true → 3 ≤ R := shifted (fun t => (hb t).2.2)
  rw [split_count]
  change (_ → 1 ≤ windowCount word n i+R) ∧ (_ → 2 ≤ windowCount word n i+R) ∧
    (_ → 3 ≤ windowCount word n i+R)
  simp only [merge, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  exact ⟨fun h => h.elim (fun x => by have := a1 x; omega) (fun x => by have := b1 x; omega),
    fun h => by rcases h with (x | ⟨x,y⟩) | y <;> grind,
    fun h => by rcases h with ((x | ⟨x,y⟩) | ⟨x,y⟩) | y <;> grind⟩

def windows (word : ℕ) : ℕ → ℕ → Marks
  | 0, n => if n=0 then ⟨0,0,0⟩ else ⟨word,0,0⟩
  | d+1,n =>
    let a := windows word d (n/2)
    let both := merge (n/2) a a
    if n%2=0 then both else merge (2*(n/2)) both ⟨word,0,0⟩

private theorem empty_sound (word : ℕ) : Sound word 0 ⟨0,0,0⟩ := by
  intro i; simp

private theorem one_sound (word : ℕ) : Sound word 1 ⟨word,0,0⟩ := by
  intro i
  simp [windowCount,Nat.count_succ]
  intro b
  simp [b]

theorem windows_sound (word d n : ℕ) (fit : n ≤ 2^d) :
    Sound word n (windows word d n) := by
  induction d generalizing n with
  | zero =>
    obtain rfl | rfl : n=0 ∨ n=1 := by simp only [pow_zero] at fit; omega
    · exact empty_sound word
    · exact one_sound word
  | succ d ih =>
    have fit' : n/2 ≤ 2^d := by rw [pow_succ] at fit; omega
    have h := ih (n/2) fit'
    have h2 := merge_sound h h
    rw [show n/2+n/2=2*(n/2) by omega] at h2
    unfold windows
    split
    next even => convert h2 using 1; omega
    next odd => convert merge_sound h2 (one_sound word) using 1; omega

end OMA.GapWindow

namespace OMA.GapWindow

open OMA.S_oeis_a288244

private theorem nth_lt {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a < b) :
    Nat.count Nat.Prime a < Nat.count Nat.Prime b :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
    simpa only [Nat.nth_count ha, Nat.nth_count hb] using h)

private theorem below_rank {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (h : Nat.count Nat.Prime p < k) : p ≤ prime k := by
  rw [← Nat.nth_count hp]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

private theorem prior_rank {p k : ℕ} (hp : p.Prime) (h : p < prime (k+3)) :
    Nat.count Nat.Prime p < k+2 :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
    simpa [prime, Nat.nth_count hp] using h)

noncomputable def productAt (k : ℕ) :=
  (prime (k+3)-prime k)*(prime (k+3)-prime (k+1))*(prime (k+3)-prime (k+2))

theorem product_upper {a b c k : ℕ} (hk : 1 ≤ k) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ab : a<b) (bc : b<c) (cq : c<prime (k+3)) :
    productAt k ≤ (prime (k+3)-a)*(prime (k+3)-b)*(prime (k+3)-c) := by
  have rab := nth_lt ha hb ab
  have rbc := nth_lt hb hc bc
  have rcq := prior_rank hc cq
  apply Nat.mul_le_mul (Nat.mul_le_mul _ _) _
  · exact Nat.sub_le_sub_left (below_rank ha hk (by omega)) _
  · exact Nat.sub_le_sub_left (below_rank hb (by omega) (by omega)) _
  · exact Nat.sub_le_sub_left (below_rank hc (by omega) (by omega)) _

private theorem last_two {p k : ℕ} (hp : p.Prime) (lower : prime k < p) (higher : p < prime (k+3)) :
    p=prime (k+1) ∨ p=prime (k+2) := by
  have l : k-1 < Nat.count Nat.Prime p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
      simpa only [prime, Nat.nth_count hp] using lower)
  have h := prior_rank hp higher
  obtain r | r : Nat.count Nat.Prime p = k ∨ Nat.count Nat.Prime p=k+1 := by omega
  · left; rw [← Nat.nth_count hp,r]; rfl
  · right; rw [← Nat.nth_count hp,r]; rfl

theorem dense_bound {base width pos word k rad : ℕ}
    (positive : 0 < pos) (inside : pos < width)
    (atPrime : prime (k+3)=2*(base+pos)+1)
    (valid : ∀ t < width, word.testBit t = true → (2*(base+t)+1).Prime)
    (many : 3 ≤ windowCount word rad (pos-1)) : productAt k ≤ (2*rad)^3 := by
  let s := (Finset.range rad).filter (fun j => j ≤ pos-1 ∧ word.testBit (pos-1-j) = true)
  have num : 3 ≤ s.card := by simpa [s,windowCount,Nat.count_eq_card_filter_range] using many
  have card : 2<s.card := by omega
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := Finset.two_lt_card_iff.mp card
  let p := fun j : ℕ => 2*(base+(pos-1-j))+1
  have mem (j : ℕ) (h : j∈s) :
      (p j).Prime ∧ p j < prime (k+3) ∧ prime (k+3)-2*rad ≤ p j ∧ j<pos := by
    obtain ⟨e,hj,bit⟩ := Finset.mem_filter.mp h
    have r := Finset.mem_range.mp e
    refine ⟨valid _ (by omega) bit, ?_, ?_, by omega⟩ <;> dsimp [p] <;> omega
  have close : prime (k+3)-prime k ≤ 2*rad := by
    by_contra! bad
    have only (j : ℕ) (h : j∈s) : p j = prime (k+1) ∨ p j = prime (k+2) := by
      obtain ⟨pp,hi,lo,_⟩ := mem j h
      exact last_two pp (by omega) hi
    have ui := (mem u hu).2.2.2
    have vi := (mem v hv).2.2.2
    have wi := (mem w hw).2.2.2
    rcases only u hu with u1|u1 <;> rcases only v hv with v1|v1 <;>
      rcases only w hw with w1|w1 <;> dsimp [p] at * <;> omega
  have b := OMA.R_oeis_a288244_R1.prime_mono (show k ≤ k+1 by omega)
  have c := OMA.R_oeis_a288244_R1.prime_mono (show k ≤ k+2 by omega)
  unfold productAt
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul close (by omega)) (by omega)

end OMA.GapWindow

namespace OMA.GapWindow

open OMA.S_oeis_a288244

def lowBits (n : ℕ) := (1 <<< n)-1

private theorem low_bit {n i : ℕ} : (lowBits n).testBit i = true ↔ i < n := by
  simp [lowBits,Nat.shiftLeft_eq]

structure Rare where
  pos : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def skips (rs : List Rare) : ℕ := rs.foldr (fun r w => (1 <<< r.pos) ||| w) 0

private theorem of_skip {rs : List Rare} {i : ℕ} (h : (skips rs).testBit i = true) :
    ∃ r ∈ rs, i=r.pos := by
  induction rs with
  | nil => simp [skips] at h
  | cons r rs ih =>
    change ((1 <<< r.pos) ||| skips rs).testBit i = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · refine ⟨r,List.mem_cons_self ..,?_⟩
      have ⟨le,z⟩ : r.pos ≤ i ∧ (1:ℕ).testBit (i-r.pos) = true := by simpa using h
      have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp z
      omega
    · obtain ⟨x,hx,e⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

def rareGood (ex : List ℕ) (base word : ℕ) (r : Rare) : Bool :=
  ex.contains (2*(base+r.pos)+1) ||
    (decide (r.a<r.b ∧ r.b<r.c ∧ r.c<r.pos) &&
    word.testBit r.a && word.testBit r.b && word.testBit r.c &&
    decide (16*(r.pos-r.a)*(r.pos-r.b)*(r.pos-r.c) ≤ 2*(base+r.pos)+1))

def cover (word start rad : ℕ) (rs : List Rare) : ℕ :=
  lowBits start ||| ((windows word 8 rad).three <<< 1) ||| skips rs

def gate (ex : List ℕ) (word base width start rad : ℕ) (rs : List Rare) : Bool :=
  let target := word &&& lowBits width
  (rs.all (rareGood ex base word)) && decide (target &&& cover word start rad rs = target)

theorem gate_sound {word base width start rad k pos : ℕ} {rows : List Rare} {ex : List ℕ}
    (hk : 1 ≤ k) (hpos : 0 < pos) (hr : start ≤ pos) (hi : pos < width)
    (qeq : prime (k+3)=2*(base+pos)+1) (eligible : prime (k+3) ∉ ex)
    (valid : ∀ t < width, word.testBit t = true ↔ (2*(base+t)+1).Prime)
    (hsize : 16*rad^3 ≤ 2*(base+start)+1) (hdepth : rad ≤ 2^8)
    (good : gate ex word base width start rad rows = true) : 2*productAt k ≤ prime (k+3) := by
  have primeBit := (valid pos hi).mpr (qeq ▸ OMA.R_oeis_a288244_R1.prime_is_prime (k+3))
  simp only [gate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  obtain ⟨ok,coverEq⟩ := good
  have bits := congrArg (fun w : ℕ => w.testBit pos) coverEq
  have used : (cover word start rad rows).testBit pos = true := by
    simpa only [Nat.testBit_and, primeBit,low_bit.mpr hi,Bool.true_and] using bits
  simp only [cover,Nat.testBit_or,Bool.or_eq_true] at used
  rcases used with (outside|dense)|rare
  · have := low_bit.mp outside
    omega
  · have hb : 1 ≤ pos ∧ (windows word 8 rad).three.testBit (pos-1) = true := by simpa using dense
    have cnt := (windows_sound word 8 rad hdepth (pos-1)).2.2 hb.2
    have prod := dense_bound hpos hi qeq (fun t ht => (valid t ht).mp) cnt
    have identity : 2*(2*rad)^3 = 16*rad^3 := by ring
    omega
  · obtain ⟨r,mem,e⟩ := of_skip rare
    have verify := ok r mem
    simp only [rareGood,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at verify
    rcases verify with excl | ⟨⟨⟨⟨⟨ab,bc,cp⟩,a⟩,b⟩,c⟩,bound⟩
    · apply False.elim (eligible ?_)
      simpa only [qeq,e] using excl
    · have pa := (valid r.a (by omega)).mp a
      have pb := (valid r.b (by omega)).mp b
      have pc := (valid r.c (by omega)).mp c
      have le := product_upper hk pa pb pc (by omega) (by omega) (by omega)
      rw [qeq] at le
      have dist (j : ℕ) : 2*(base+pos)+1 - (2*(base+j)+1) = 2*(r.pos-j) := by omega
      simp only [dist] at le
      calc
        2*productAt k ≤ 2*(2*(r.pos-r.a)*(2*(r.pos-r.b))*(2*(r.pos-r.c))) := by omega
        _ = 16*(r.pos-r.a)*(r.pos-r.b)*(r.pos-r.c) := by ring
        _ ≤ prime (k+3) := by simpa [qeq,e] using bound

end OMA.GapWindow

namespace OMA.GapWindow

open OMA.S_oeis_a288244 OMA.PrimeProgression

def primeWord (ps : List ℕ) (base width : ℕ) :=
  lowBits width ^^^ composite ps 20 base width

theorem primeWord_correct {ps : List ℕ} {base width : ℕ}
    (full : ∀ p ≤ 10000, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (fit : width < 2^20) (cap : 2*(base+width) ≤ 10001^2) (i : ℕ) (hi : i < width) :
    (primeWord ps base width).testBit i = true ↔ (2*(base+i)+1).Prime := by
  have one := low_bit.mpr hi
  simp only [primeWord,Nat.testBit_xor,one,Bool.true_xor,Bool.not_eq_true']
  exact ⟨unmarked_prime full fit hi (by omega),
    fun hp => OMA.GapRanks.prime_unmarked sound fit hp⟩

def RangeGood (ex : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → lo ≤ prime (k+3) → prime (k+3) < hi →
    prime (k+3) ∉ ex → 2*productAt k ≤ prime (k+3)

theorem joinRange {ex : List ℕ} {lo mid hi : ℕ}
    (a : RangeGood ex lo mid) (b : RangeGood ex mid hi) : RangeGood ex lo hi := by
  intro k hk lower upper nonmem
  rcases lt_or_ge (prime (k+3)) mid with h|h
  · exact a k hk lower h nonmem
  · exact b k hk h upper nonmem

theorem checkedRange {ex : List ℕ} {ps : List ℕ} {base width start rad : ℕ} {rs : List Rare}
    (full : ∀ p ≤ 10000, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (fit : width < 2^20) (cap : 2*(base+width) ≤ 10001^2)
    (covered : 0 < start) (radOK : 16*rad^3 ≤ 2*(base+start)+1) (depth : rad ≤ 2^8)
    (check : gate ex (primeWord ps base width) base width start rad rs = true) :
    RangeGood ex (2*(base+start)+1) (2*(base+width)+1) := by
  intro k hk lower upper nonmem
  obtain ⟨t,eq⟩ := OMA.R_oeis_a288244_R1.prime_odd (k:=k+3) (by omega)
  let pos := t-base
  have ht : prime (k+3)=2*(base+pos)+1 := by dsimp [pos]; omega
  exact gate_sound hk (by dsimp [pos]; omega) (by dsimp [pos]; omega)
    (by dsimp [pos]; omega) ht nonmem (primeWord_correct full sound fit cap) radOK depth check

end OMA.GapWindow

namespace OMA.GapWindow
open OMA.PrimeProgression OMA.PrimePopulation OMA.PrimeSieveBase OMA.GapRanks OMA.S_oeis_a288244

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem enumPrimes : smallPrimes 10000 100 = primes := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem full : ∀ p ≤ 10000, p.Prime → p%2=1 → p∈primes := by
  intro p hp pp ho
  rw [← enumPrimes]
  exact mem_smallPrimes hp pp ho
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem sound : ∀ p ∈ primes, 3 ≤ p ∧ p%2=1 := by
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp (by decide +kernel :
    primes.all (fun q => decide (3≤q ∧ q%2=1)) = true)) p hp)
private def exceptions : List ℕ := [4738777, 6371537, 6034393, 8917663, 5518817, 20831533, 6958801, 7230479, 8421403, 7950109, 7621399]
private theorem state0 : oddCount 0=0 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg1 : checkedSegment primes 20 14 0 524288=82024 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state1 : oddCount 524288=82024 := @advance primes 10000 20 14 0 524288 0 82024 full sound (by decide) (by decide) (by decide) state0 seg1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg2 : checkedSegment primes 20 14 524288 524288=73586 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state2 : oddCount 1048576=155610 := @advance primes 10000 20 14 524288 524288 82024 73586 full sound (by decide) (by decide) (by decide) state1 seg2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg3 : checkedSegment primes 20 14 1048576 524288=70938 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state3 : oddCount 1572864=226548 := @advance primes 10000 20 14 1048576 524288 155610 70938 full sound (by decide) (by decide) (by decide) state2 seg3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg4 : checkedSegment primes 20 14 1572864 524288=69398 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state4 : oddCount 2097152=295946 := @advance primes 10000 20 14 1572864 524288 226548 69398 full sound (by decide) (by decide) (by decide) state3 seg4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg5 : checkedSegment primes 18 13 2097152 229104=29906 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state5 : oddCount 2326256=325852 := @advance primes 10000 18 13 2097152 229104 295946 29906 full sound (by decide) (by decide) (by decide) state4 seg5
private theorem endpoint325854 : prime 325854=4652513 := rank_of_count (slots:=2326256) rfl (by decide) state5 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg6 : checkedSegment primes 16 11 2326256 43132=5652 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state6 : oddCount 2369388=331504 := @advance primes 10000 16 11 2326256 43132 325852 5652 full sound (by decide) (by decide) (by decide) state5 seg6
private theorem endpoint331506 : prime 331506=4738777 := rank_of_count (slots:=2369388) rfl (by decide) state6 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg7 : checkedSegment primes 19 14 2369388 390020=50490 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state7 : oddCount 2759408=381994 := @advance primes 10000 19 14 2369388 390020 331504 50490 full sound (by decide) (by decide) (by decide) state6 seg7
private theorem endpoint381996 : prime 381996=5518817 := rank_of_count (slots:=2759408) rfl (by decide) state7 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg8 : checkedSegment primes 18 13 2759408 257788=33074 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state8 : oddCount 3017196=415068 := @advance primes 10000 18 13 2759408 257788 381994 33074 full sound (by decide) (by decide) (by decide) state7 seg8
private theorem endpoint415070 : prime 415070=6034393 := rank_of_count (slots:=3017196) rfl (by decide) state8 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg9 : checkedSegment primes 18 13 3017196 168572=21543 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state9 : oddCount 3185768=436611 := @advance primes 10000 18 13 3017196 168572 415068 21543 full sound (by decide) (by decide) (by decide) state8 seg9
private theorem endpoint436613 : prime 436613=6371537 := rank_of_count (slots:=3185768) rfl (by decide) state9 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg10 : checkedSegment primes 19 14 3185768 293632=37417 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state10 : oddCount 3479400=474028 := @advance primes 10000 19 14 3185768 293632 436611 37417 full sound (by decide) (by decide) (by decide) state9 seg10
private theorem endpoint474030 : prime 474030=6958801 := rank_of_count (slots:=3479400) rfl (by decide) state10 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg11 : checkedSegment primes 18 13 3479400 135839=17208 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state11 : oddCount 3615239=491236 := @advance primes 10000 18 13 3479400 135839 474028 17208 full sound (by decide) (by decide) (by decide) state10 seg11
private theorem endpoint491238 : prime 491238=7230479 := rank_of_count (slots:=3615239) rfl (by decide) state11 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg12 : checkedSegment primes 18 13 3615239 195460=24673 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state12 : oddCount 3810699=515909 := @advance primes 10000 18 13 3615239 195460 491236 24673 full sound (by decide) (by decide) (by decide) state11 seg12
private theorem endpoint515911 : prime 515911=7621399 := rank_of_count (slots:=3810699) rfl (by decide) state12 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg13 : checkedSegment primes 18 13 3810699 164355=20743 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state13 : oddCount 3975054=536652 := @advance primes 10000 18 13 3810699 164355 515909 20743 full sound (by decide) (by decide) (by decide) state12 seg13
private theorem endpoint536654 : prime 536654=7950109 := rank_of_count (slots:=3975054) rfl (by decide) state13 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg14 : checkedSegment primes 18 13 3975054 235647=29561 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state14 : oddCount 4210701=566213 := @advance primes 10000 18 13 3975054 235647 536652 29561 full sound (by decide) (by decide) (by decide) state13 seg14
private theorem endpoint566215 : prime 566215=8421403 := rank_of_count (slots:=4210701) rfl (by decide) state14 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg15 : checkedSegment primes 18 13 4210701 248130=31097 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state15 : oddCount 4458831=597310 := @advance primes 10000 18 13 4210701 248130 566213 31097 full sound (by decide) (by decide) (by decide) state14 seg15
private theorem endpoint597312 : prime 597312=8917663 := rank_of_count (slots:=4458831) rfl (by decide) state15 (by decide) (by norm_num1)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg16 : checkedSegment primes 20 14 4458831 524288=65210 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state16 : oddCount 4983119=662520 := @advance primes 10000 20 14 4458831 524288 597310 65210 full sound (by decide) (by decide) (by decide) state15 seg16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg17 : checkedSegment primes 20 14 4983119 524288=64894 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state17 : oddCount 5507407=727414 := @advance primes 10000 20 14 4983119 524288 662520 64894 full sound (by decide) (by decide) (by decide) state16 seg17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg18 : checkedSegment primes 20 14 5507407 524288=64543 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state18 : oddCount 6031695=791957 := @advance primes 10000 20 14 5507407 524288 727414 64543 full sound (by decide) (by decide) (by decide) state17 seg18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg19 : checkedSegment primes 20 14 6031695 524288=64066 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state19 : oddCount 6555983=856023 := @advance primes 10000 20 14 6031695 524288 791957 64066 full sound (by decide) (by decide) (by decide) state18 seg19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg20 : checkedSegment primes 20 14 6555983 524288=63818 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state20 : oddCount 7080271=919841 := @advance primes 10000 20 14 6555983 524288 856023 63818 full sound (by decide) (by decide) (by decide) state19 seg20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg21 : checkedSegment primes 20 14 7080271 524288=63483 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state21 : oddCount 7604559=983324 := @advance primes 10000 20 14 7080271 524288 919841 63483 full sound (by decide) (by decide) (by decide) state20 seg21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg22 : checkedSegment primes 20 14 7604559 524288=63292 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state22 : oddCount 8128847=1046616 := @advance primes 10000 20 14 7604559 524288 983324 63292 full sound (by decide) (by decide) (by decide) state21 seg22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg23 : checkedSegment primes 20 14 8128847 524288=63058 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state23 : oddCount 8653135=1109674 := @advance primes 10000 20 14 8128847 524288 1046616 63058 full sound (by decide) (by decide) (by decide) state22 seg23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg24 : checkedSegment primes 20 14 8653135 524288=62880 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state24 : oddCount 9177423=1172554 := @advance primes 10000 20 14 8653135 524288 1109674 62880 full sound (by decide) (by decide) (by decide) state23 seg24
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg25 : checkedSegment primes 20 14 9177423 524288=62523 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state25 : oddCount 9701711=1235077 := @advance primes 10000 20 14 9177423 524288 1172554 62523 full sound (by decide) (by decide) (by decide) state24 seg25
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg26 : checkedSegment primes 20 14 9701711 524288=62316 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state26 : oddCount 10225999=1297393 := @advance primes 10000 20 14 9701711 524288 1235077 62316 full sound (by decide) (by decide) (by decide) state25 seg26
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seg27 : checkedSegment primes 18 13 10225999 189767=22551 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem state27 : oddCount 10415766=1319944 := @advance primes 10000 18 13 10225999 189767 1297393 22551 full sound (by decide) (by decide) (by decide) state26 seg27
private theorem endpoint1319946 : prime 1319946=20831533 := rank_of_count (slots:=10415766) rfl (by decide) state27 (by decide) (by norm_num1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare0 : List Rare := [⟨192, 94, 112, 189⟩, ⟨196, 112, 189, 192⟩, ⟨5346, 5272, 5280, 5322⟩, ⟨5367, 5280, 5322, 5346⟩, ⟨6795, 6712, 6762, 6772⟩, ⟨13174, 13107, 13126, 13134⟩, ⟨19066, 18996, 18997, 19045⟩, ⟨19087, 18997, 19045, 19066⟩, ⟨23394, 23325, 23364, 23382⟩, ⟨30402, 30334, 30346, 30367⟩, ⟨31867, 31800, 31821, 31836⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate0 : gate exceptions (primeWord primes 2326064 33232) 2326064 33232 192 66 rare0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : RangeGood exceptions 4652513 4718593 := @checkedRange exceptions primes 2326064 33232 192 66 rare0 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare1 : List Rare := [⟨6219, 6137, 6162, 6197⟩, ⟨10284, 10199, 10200, 10221⟩, ⟨10286, 10200, 10221, 10284⟩, ⟨10292, 10221, 10284, 10286⟩, ⟨19062, 18987, 19022, 19049⟩, ⟨22256, 22185, 22202, 22227⟩, ⟨29612, 29534, 29571, 29577⟩, ⟨37602, 37514, 37554, 37577⟩, ⟨55869, 55800, 55817, 55851⟩, ⟨68631, 68559, 68577, 68591⟩, ⟨69867, 69795, 69810, 69842⟩, ⟨79199, 79122, 79151, 79152⟩, ⟨81252, 81182, 81192, 81215⟩, ⟨91359, 91292, 91295, 91334⟩, ⟨91362, 91295, 91334, 91359⟩, ⟨98909, 98841, 98876, 98889⟩, ⟨99575, 99504, 99534, 99560⟩, ⟨104930, 104861, 104862, 104910⟩, ⟨104931, 104862, 104910, 104930⟩, ⟨106616, 106545, 106559, 106590⟩, ⟨106626, 106559, 106590, 106616⟩, ⟨119990, 119904, 119906, 119961⟩, ⟨120000, 119906, 119961, 119990⟩, ⟨127665, 127592, 127601, 127637⟩, ⟨127674, 127601, 127637, 127665⟩, ⟨138827, 138755, 138785, 138809⟩, ⟨139335, 139257, 139274, 139316⟩, ⟨141849, 141779, 141785, 141800⟩, ⟨163521, 163452, 163464, 163491⟩, ⟨173495, 173427, 173447, 173465⟩, ⟨176954, 176882, 176924, 176927⟩, ⟨179084, 179016, 179037, 179070⟩, ⟨182835, 182762, 182772, 182807⟩, ⟨182840, 182772, 182807, 182835⟩, ⟨189596, 189525, 189540, 189572⟩, ⟨192410, 192326, 192327, 192372⟩, ⟨192411, 192327, 192372, 192410⟩, ⟨197031, 196964, 196986, 196992⟩, ⟨204636, 204569, 204609, 204612⟩, ⟨205002, 204914, 204927, 204972⟩, ⟨205005, 204927, 204972, 205002⟩, ⟨209721, 209652, 209660, 209669⟩, ⟨209727, 209660, 209669, 209721⟩, ⟨225206, 225135, 225165, 225182⟩, ⟨230064, 229992, 230046, 230051⟩, ⟨230811, 230720, 230750, 230765⟩, ⟨234440, 234372, 234377, 234401⟩, ⟨234450, 234377, 234401, 234440⟩, ⟨236187, 236117, 236129, 236151⟩, ⟨236721, 236652, 236694, 236697⟩, ⟨245535, 245454, 245460, 245484⟩, ⟨245537, 245460, 245484, 245535⟩, ⟨250526, 250454, 250467, 250505⟩, ⟨260231, 260157, 260184, 260186⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate1 : gate exceptions (primeWord primes 2359104 262336) 2359104 262336 192 66 rare1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : RangeGood exceptions 4718593 5242881 := @checkedRange exceptions primes 2359104 262336 192 66 rare1 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare2 : List Rare := [⟨4636, 4565, 4583, 4607⟩, ⟨13228, 13157, 13201, 13220⟩, ⟨26951, 26873, 26906, 26912⟩, ⟨34621, 34552, 34577, 34603⟩, ⟨36227, 36157, 36161, 36188⟩, ⟨36232, 36161, 36188, 36227⟩, ⟨46387, 46318, 46327, 46346⟩, ⟨49537, 49468, 49483, 49531⟩, ⟨67547, 67471, 67516, 67526⟩, ⟨67940, 67870, 67885, 67901⟩, ⟨68182, 68111, 68117, 68161⟩, ⟨68186, 68117, 68161, 68182⟩, ⟨84860, 84776, 84797, 84818⟩, ⟨88436, 88358, 88397, 88405⟩, ⟨98236, 98161, 98167, 98203⟩, ⟨98245, 98167, 98203, 98236⟩, ⟨108425, 108350, 108392, 108400⟩, ⟨135190, 135121, 135133, 135142⟩, ⟨135206, 135133, 135142, 135190⟩, ⟨135211, 135142, 135190, 135206⟩, ⟨136960, 136885, 136892, 136948⟩, ⟨136978, 136892, 136948, 136960⟩, ⟨138160, 138068, 138088, 138095⟩, ⟨138161, 138088, 138095, 138160⟩, ⟨138167, 138095, 138160, 138161⟩, ⟨139733, 139661, 139697, 139715⟩, ⟨140132, 140060, 140090, 140105⟩, ⟨144767, 144698, 144715, 144761⟩, ⟨149395, 149326, 149345, 149377⟩, ⟨152335, 152261, 152296, 152318⟩, ⟨167740, 167671, 167677, 167731⟩, ⟨167747, 167677, 167731, 167740⟩, ⟨173315, 173236, 173255, 173261⟩, ⟨192463, 192386, 192415, 192448⟩, ⟨198335, 198265, 198286, 198293⟩, ⟨199865, 199793, 199801, 199847⟩, ⟨201692, 201616, 201641, 201677⟩, ⟨201886, 201817, 201866, 201871⟩, ⟨210631, 210557, 210580, 210596⟩, ⟨215545, 215473, 215476, 215530⟩, ⟨215552, 215476, 215530, 215545⟩, ⟨220393, 220316, 220346, 220358⟩, ⟨221768, 221695, 221732, 221737⟩, ⟨245971, 245893, 245923, 245930⟩, ⟨247727, 247657, 247660, 247696⟩, ⟨247732, 247660, 247696, 247727⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate2 : gate exceptions (primeWord primes 2621248 262336) 2621248 262336 192 68 rare2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : RangeGood exceptions 5242881 5767169 := @checkedRange exceptions primes 2621248 262336 192 68 rare2 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare3 : List Rare := [⟨6681, 6607, 6651, 6663⟩, ⟨22084, 22009, 22039, 22042⟩, ⟨33106, 33031, 33078, 33096⟩, ⟨35358, 35266, 35301, 35307⟩, ⟨39262, 39187, 39193, 39204⟩, ⟨39267, 39193, 39204, 39262⟩, ⟨41664, 41592, 41604, 41632⟩, ⟨61044, 60967, 60976, 60978⟩, ⟨61048, 60976, 60978, 61044⟩, ⟨61051, 60978, 61044, 61048⟩, ⟨120943, 120868, 120874, 120912⟩, ⟨120946, 120874, 120912, 120943⟩, ⟨121234, 121159, 121171, 121191⟩, ⟨121243, 121171, 121191, 121234⟩, ⟨123114, 123037, 123054, 123057⟩, ⟨123148, 123057, 123114, 123121⟩, ⟨128793, 128712, 128737, 128749⟩, ⟨133662, 133587, 133626, 133648⟩, ⟨133804, 133714, 133728, 133731⟩, ⟨133806, 133728, 133731, 133804⟩, ⟨133809, 133731, 133804, 133806⟩, ⟨140356, 140283, 140292, 140319⟩, ⟨140364, 140292, 140319, 140356⟩, ⟨158046, 157963, 157983, 158017⟩, ⟨159159, 159079, 159088, 159096⟩, ⟨159162, 159088, 159096, 159159⟩, ⟨159388, 159306, 159324, 159328⟩, ⟨162159, 162082, 162121, 162123⟩, ⟨162211, 162123, 162159, 162162⟩, ⟨176071, 175992, 176019, 176053⟩, ⟨176091, 176019, 176053, 176071⟩, ⟨197517, 197439, 197454, 197488⟩, ⟨197544, 197454, 197488, 197517⟩, ⟨198012, 197937, 197979, 197982⟩, ⟨201766, 201694, 201718, 201733⟩, ⟨218209, 218137, 218152, 218179⟩, ⟨221112, 221038, 221064, 221082⟩, ⟨224967, 224892, 224907, 224956⟩, ⟨225424, 225348, 225354, 225379⟩, ⟨225426, 225354, 225379, 225424⟩, ⟨232629, 232554, 232564, 232582⟩, ⟨237814, 237739, 237789, 237801⟩, ⟨242803, 242731, 242778, 242781⟩, ⟨242962, 242886, 242887, 242913⟩, ⟨242974, 242887, 242913, 242962⟩, ⟨244186, 244114, 244138, 244143⟩, ⟨246984, 246909, 246922, 246966⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate3 : gate exceptions (primeWord primes 2883392 262336) 2883392 262336 192 71 rare3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : RangeGood exceptions 5767169 6291457 := @checkedRange exceptions primes 2883392 262336 192 71 rare3 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare4 : List Rare := [⟨11735, 11660, 11687, 11714⟩, ⟨15593, 15515, 15525, 15545⟩, ⟨15599, 15525, 15545, 15593⟩, ⟨28052, 27968, 27975, 27993⟩, ⟨28055, 27975, 27993, 28052⟩, ⟨40232, 40137, 40149, 40164⟩, ⟨40233, 40149, 40164, 40232⟩, ⟨40242, 40164, 40232, 40233⟩, ⟨42615, 42530, 42552, 42560⟩, ⟨42630, 42552, 42560, 42615⟩, ⟨49305, 49229, 49275, 49278⟩, ⟨58334, 58259, 58299, 58314⟩, ⟨64805, 64725, 64757, 64763⟩, ⟨79293, 79209, 79232, 79272⟩, ⟨92192, 92117, 92124, 92157⟩, ⟨111708, 111627, 111654, 111677⟩, ⟨131330, 131252, 131274, 131295⟩, ⟨131348, 131274, 131295, 131330⟩, ⟨147483, 147404, 147434, 147455⟩, ⟨152393, 152315, 152345, 152354⟩, ⟨161340, 161265, 161273, 161279⟩, ⟨161354, 161273, 161279, 161340⟩, ⟨161367, 161279, 161340, 161354⟩, ⟨166317, 166238, 166254, 166269⟩, ⟨168980, 168903, 168935, 168954⟩, ⟨172220, 172143, 172167, 172197⟩, ⟨217937, 217860, 217863, 217874⟩, ⟨217938, 217863, 217874, 217937⟩, ⟨229667, 229593, 229628, 229662⟩, ⟨230837, 230733, 230772, 230775⟩, ⟨230858, 230775, 230837, 230838⟩, ⟨233835, 233760, 233793, 233825⟩, ⟨240399, 240323, 240363, 240365⟩, ⟨249428, 249350, 249360, 249414⟩, ⟨249668, 249594, 249638, 249645⟩, ⟨253767, 253692, 253727, 253739⟩, ⟨258662, 258587, 258597, 258600⟩, ⟨258674, 258600, 258662, 258668⟩, ⟨259032, 258953, 258978, 258995⟩, ⟨260544, 260468, 260474, 260502⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate4 : gate exceptions (primeWord primes 3145536 262336) 3145536 262336 192 73 rare4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : RangeGood exceptions 6291457 6815745 := @checkedRange exceptions primes 3145536 262336 192 73 rare4 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare5 : List Rare := [⟨5455, 5371, 5386, 5399⟩, ⟨5464, 5386, 5399, 5455⟩, ⟨10804, 10711, 10748, 10753⟩, ⟨18329, 18251, 18301, 18313⟩, ⟨30929, 30841, 30845, 30874⟩, ⟨30931, 30845, 30874, 30929⟩, ⟨39239, 39160, 39173, 39196⟩, ⟨39253, 39173, 39196, 39239⟩, ⟨44270, 44189, 44206, 44225⟩, ⟨71720, 71630, 71644, 71653⟩, ⟨71726, 71644, 71653, 71720⟩, ⟨78436, 78355, 78359, 78383⟩, ⟨78446, 78359, 78383, 78436⟩, ⟨96209, 96121, 96136, 96184⟩, ⟨118918, 118835, 118844, 118883⟩, ⟨118928, 118844, 118883, 118918⟩, ⟨123463, 123376, 123394, 123419⟩, ⟨123476, 123394, 123419, 123463⟩, ⟨123868, 123791, 123826, 123839⟩, ⟨157321, 157243, 157250, 157258⟩, ⟨157334, 157258, 157321, 157324⟩, ⟨172493, 172408, 172414, 172433⟩, ⟨172504, 172414, 172433, 172493⟩, ⟨172510, 172433, 172493, 172504⟩, ⟨174565, 174485, 174526, 174536⟩, ⟨180661, 180583, 180595, 180634⟩, ⟨207559, 207479, 207481, 207485⟩, ⟨207560, 207481, 207485, 207559⟩, ⟨207575, 207485, 207559, 207560⟩, ⟨220046, 219970, 219998, 220021⟩, ⟨228058, 227980, 228013, 228026⟩, ⟨247103, 247021, 247033, 247084⟩, ⟨247109, 247033, 247084, 247103⟩, ⟨260453, 260369, 260383, 260404⟩, ⟨260459, 260383, 260404, 260453⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate5 : gate exceptions (primeWord primes 3407680 262336) 3407680 262336 192 75 rare5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : RangeGood exceptions 6815745 7340033 := @checkedRange exceptions primes 3407680 262336 192 75 rare5 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare6 : List Rare := [⟨16594, 16509, 16536, 16552⟩, ⟨52755, 52677, 52687, 52699⟩, ⟨97876, 97797, 97819, 97837⟩, ⟨112849, 112770, 112771, 112827⟩, ⟨112869, 112771, 112827, 112849⟩, ⟨129690, 129612, 129622, 129655⟩, ⟨140875, 140784, 140800, 140805⟩, ⟨140880, 140800, 140805, 140875⟩, ⟨140884, 140805, 140875, 140880⟩, ⟨144919, 144840, 144855, 144861⟩, ⟨146695, 146617, 146661, 146680⟩, ⟨181539, 181461, 181462, 181519⟩, ⟨181540, 181462, 181519, 181539⟩, ⟨190009, 189931, 189954, 189991⟩, ⟨191011, 190926, 190936, 190981⟩, ⟨191031, 190936, 190981, 191011⟩, ⟨201870, 201787, 201792, 201861⟩, ⟨201877, 201792, 201861, 201870⟩, ⟨207100, 207015, 207069, 207075⟩, ⟨214785, 214705, 214719, 214746⟩, ⟨214797, 214719, 214746, 214785⟩, ⟨218205, 218127, 218160, 218166⟩, ⟨222286, 222195, 222255, 222264⟩, ⟨231981, 231901, 231906, 231921⟩, ⟨243685, 243597, 243619, 243625⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate6 : gate exceptions (primeWord primes 3669824 262336) 3669824 262336 192 77 rare6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : RangeGood exceptions 7340033 7864321 := @checkedRange exceptions primes 3669824 262336 192 77 rare6 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare7 : List Rare := [⟨43086, 42981, 42998, 43032⟩, ⟨43091, 42998, 43032, 43086⟩, ⟨68777, 68685, 68705, 68711⟩, ⟨68790, 68705, 68711, 68777⟩, ⟨68798, 68711, 68777, 68790⟩, ⟨128673, 128591, 128631, 128636⟩, ⟨165095, 165012, 165035, 165063⟩, ⟨172332, 172253, 172256, 172308⟩, ⟨172341, 172256, 172308, 172332⟩, ⟨229125, 229046, 229092, 229103⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate7 : gate exceptions (primeWord primes 3931968 262336) 3931968 262336 192 78 rare7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : RangeGood exceptions 7864321 8388609 := @checkedRange exceptions primes 3931968 262336 192 78 rare7 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare8 : List Rare := [⟨16589, 16502, 16508, 16513⟩, ⟨16591, 16508, 16513, 16589⟩, ⟨16597, 16513, 16589, 16591⟩, ⟨18436, 18347, 18374, 18416⟩, ⟨30436, 30353, 30367, 30394⟩, ⟨63449, 63362, 63419, 63428⟩, ⟨70688, 70607, 70624, 70667⟩, ⟨97777, 97694, 97702, 97744⟩, ⟨193856, 193774, 193786, 193819⟩, ⟨227522, 227438, 227458, 227479⟩, ⟨258568, 258487, 258548, 258551⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate8 : gate exceptions (primeWord primes 4194112 262336) 4194112 262336 192 80 rare8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : RangeGood exceptions 8388609 8912897 := @checkedRange exceptions primes 4194112 262336 192 80 rare8 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare9 : List Rare := [⟨2575, 2470, 2475, 2505⟩, ⟨2583, 2475, 2505, 2575⟩, ⟨23599, 23512, 23545, 23577⟩, ⟨129358, 129274, 129303, 129309⟩, ⟨208912, 208819, 208863, 208888⟩, ⟨238707, 238614, 238650, 238657⟩, ⟨250597, 250510, 250560, 250563⟩, ⟨251764, 251665, 251704, 251728⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate9 : gate exceptions (primeWord primes 4456256 262336) 4456256 262336 192 82 rare9 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : RangeGood exceptions 8912897 9437185 := @checkedRange exceptions primes 4456256 262336 192 82 rare9 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare10 : List Rare := [⟨7955, 7871, 7908, 7941⟩, ⟨8139, 8048, 8058, 8079⟩, ⟨8153, 8058, 8079, 8139⟩, ⟨9440, 9356, 9390, 9411⟩, ⟨95919, 95834, 95859, 95903⟩, ⟨95949, 95859, 95903, 95919⟩, ⟨126545, 126458, 126465, 126483⟩, ⟨126564, 126465, 126483, 126545⟩, ⟨126578, 126483, 126545, 126564⟩, ⟨127100, 127014, 127020, 127053⟩, ⟨127130, 127020, 127053, 127100⟩, ⟨127145, 127053, 127100, 127130⟩, ⟨151449, 151359, 151379, 151421⟩, ⟨220164, 220080, 220100, 220116⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate10 : gate exceptions (primeWord primes 4718400 262336) 4718400 262336 192 83 rare10 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : RangeGood exceptions 9437185 9961473 := @checkedRange exceptions primes 4718400 262336 192 83 rare10 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare11 : List Rare := [⟨5954, 5861, 5912, 5942⟩, ⟨45580, 45491, 45551, 45560⟩, ⟨94405, 94316, 94367, 94390⟩, ⟨138242, 138151, 138182, 138211⟩, ⟨169556, 169462, 169502, 169531⟩, ⟨191429, 191336, 191407, 191410⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate11 : gate exceptions (primeWord primes 4980544 262336) 4980544 262336 192 85 rare11 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : RangeGood exceptions 9961473 10485761 := @checkedRange exceptions primes 4980544 262336 192 85 rare11 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare12 : List Rare := [⟨53163, 53071, 53082, 53110⟩, ⟨53173, 53082, 53110, 53163⟩, ⟨109233, 109135, 109176, 109182⟩, ⟨151905, 151818, 151831, 151852⟩, ⟨194322, 194235, 194251, 194263⟩, ⟨202270, 202183, 202201, 202257⟩, ⟨226371, 226270, 226272, 226323⟩, ⟨226375, 226272, 226323, 226371⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate12 : gate exceptions (primeWord primes 5242688 262336) 5242688 262336 192 86 rare12 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : RangeGood exceptions 10485761 11010049 := @checkedRange exceptions primes 5242688 262336 192 86 rare12 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate12
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare13 : List Rare := [⟨28913, 28824, 28826, 28892⟩, ⟨28919, 28826, 28892, 28913⟩, ⟨53828, 53718, 53729, 53774⟩, ⟨53832, 53729, 53774, 53828⟩, ⟨89612, 89517, 89546, 89547⟩, ⟨136397, 136298, 136313, 136367⟩, ⟨144866, 144776, 144791, 144849⟩, ⟨188037, 187946, 187974, 187979⟩, ⟨235238, 235146, 235202, 235217⟩, ⟨255302, 255209, 255263, 255281⟩, ⟨255792, 255693, 255761, 255767⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate13 : gate exceptions (primeWord primes 5504832 262336) 5504832 262336 192 88 rare13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : RangeGood exceptions 11010049 11534337 := @checkedRange exceptions primes 5504832 262336 192 88 rare13 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate13
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare14 : List Rare := [⟨80639, 80542, 80557, 80609⟩, ⟨80654, 80557, 80609, 80639⟩, ⟨135878, 135788, 135790, 135844⟩, ⟨135880, 135790, 135844, 135878⟩, ⟨174080, 173989, 174002, 174059⟩, ⟨214495, 214399, 214417, 214435⟩, ⟨223835, 223745, 223817, 223825⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate14 : gate exceptions (primeWord primes 5766976 262336) 5766976 262336 192 89 rare14 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : RangeGood exceptions 11534337 12058625 := @checkedRange exceptions primes 5766976 262336 192 89 rare14 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate14
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare15 : List Rare := [⟨89523, 89425, 89446, 89493⟩, ⟨133183, 133089, 133098, 133128⟩, ⟨133194, 133098, 133128, 133183⟩, ⟨213513, 213411, 213450, 213496⟩, ⟨257364, 257263, 257298, 257334⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate15 : gate exceptions (primeWord primes 6029120 262336) 6029120 262336 192 91 rare15 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : RangeGood exceptions 12058625 12582913 := @checkedRange exceptions primes 6029120 262336 192 91 rare15 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate15
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare16 : List Rare := [⟨20379, 20274, 20280, 20330⟩, ⟨20391, 20280, 20330, 20379⟩, ⟨60486, 60389, 60414, 60419⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate16 : gate exceptions (primeWord primes 6291264 262336) 6291264 262336 192 92 rare16 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block16 : RangeGood exceptions 12582913 13107201 := @checkedRange exceptions primes 6291264 262336 192 92 rare16 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare17 : List Rare := [⟨27488, 27392, 27443, 27476⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate17 : gate exceptions (primeWord primes 6553408 262336) 6553408 262336 192 93 rare17 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block17 : RangeGood exceptions 13107201 13631489 := @checkedRange exceptions primes 6553408 262336 192 93 rare17 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate17
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare18 : List Rare := [⟨53872, 53769, 53781, 53806⟩, ⟨64428, 64333, 64374, 64399⟩, ⟨228132, 228037, 228106, 228111⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate18 : gate exceptions (primeWord primes 6815552 262336) 6815552 262336 192 94 rare18 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : RangeGood exceptions 13631489 14155777 := @checkedRange exceptions primes 6815552 262336 192 94 rare18 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare19 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate19 : gate exceptions (primeWord primes 7077696 262336) 7077696 262336 192 96 rare19 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block19 : RangeGood exceptions 14155777 14680065 := @checkedRange exceptions primes 7077696 262336 192 96 rare19 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate19
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare20 : List Rare := [⟨21943, 21835, 21854, 21913⟩, ⟨262244, 262141, 262148, 262225⟩, ⟨262253, 262148, 262225, 262244⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate20 : gate exceptions (primeWord primes 7339840 262336) 7339840 262336 192 97 rare20 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block20 : RangeGood exceptions 14680065 15204353 := @checkedRange exceptions primes 7339840 262336 192 97 rare20 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare21 : List Rare := [⟨32040, 31941, 31989, 32007⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate21 : gate exceptions (primeWord primes 7601984 262336) 7601984 262336 192 98 rare21 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block21 : RangeGood exceptions 15204353 15728641 := @checkedRange exceptions primes 7601984 262336 192 98 rare21 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare22 : List Rare := [⟨2663, 2558, 2597, 2627⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate22 : gate exceptions (primeWord primes 7864128 262336) 7864128 262336 192 99 rare22 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block22 : RangeGood exceptions 15728641 16252929 := @checkedRange exceptions primes 7864128 262336 192 99 rare22 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate22
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare23 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate23 : gate exceptions (primeWord primes 8126272 262336) 8126272 262336 192 100 rare23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block23 : RangeGood exceptions 16252929 16777217 := @checkedRange exceptions primes 8126272 262336 192 100 rare23 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate23
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare24 : List Rare := [⟨137527, 137422, 137427, 137437⟩, ⟨137533, 137427, 137437, 137527⟩, ⟨137542, 137437, 137527, 137533⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate24 : gate exceptions (primeWord primes 8388416 262336) 8388416 262336 192 101 rare24 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block24 : RangeGood exceptions 16777217 17301505 := @checkedRange exceptions primes 8388416 262336 192 101 rare24 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate24
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare25 : List Rare := [⟨175539, 175433, 175446, 175521⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate25 : gate exceptions (primeWord primes 8650560 262336) 8650560 262336 192 102 rare25 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block25 : RangeGood exceptions 17301505 17825793 := @checkedRange exceptions primes 8650560 262336 192 102 rare25 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate25
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare26 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate26 : gate exceptions (primeWord primes 8912704 262336) 8912704 262336 192 103 rare26 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block26 : RangeGood exceptions 17825793 18350081 := @checkedRange exceptions primes 8912704 262336 192 103 rare26 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate26
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare27 : List Rare := [⟨48763, 48652, 48682, 48706⟩, ⟨169050, 168945, 169017, 169020⟩, ⟨185250, 185143, 185193, 185238⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate27 : gate exceptions (primeWord primes 9174848 262336) 9174848 262336 192 104 rare27 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block27 : RangeGood exceptions 18350081 18874369 := @checkedRange exceptions primes 9174848 262336 192 104 rare27 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate27
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare28 : List Rare := [⟨24569, 24462, 24473, 24527⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate28 : gate exceptions (primeWord primes 9436992 262336) 9436992 262336 192 105 rare28 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block28 : RangeGood exceptions 18874369 19398657 := @checkedRange exceptions primes 9436992 262336 192 105 rare28 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate28
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare29 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate29 : gate exceptions (primeWord primes 9699136 262336) 9699136 262336 192 106 rare29 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block29 : RangeGood exceptions 19398657 19922945 := @checkedRange exceptions primes 9699136 262336 192 106 rare29 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate29
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare30 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate30 : gate exceptions (primeWord primes 9961280 262336) 9961280 262336 192 107 rare30 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block30 : RangeGood exceptions 19922945 20447233 := @checkedRange exceptions primes 9961280 262336 192 107 rare30 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate30
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare31 : List Rare := [⟨192342, 192216, 192225, 192237⟩, ⟨192354, 192225, 192237, 192342⟩, ⟨192372, 192237, 192342, 192354⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate31 : gate exceptions (primeWord primes 10223424 262336) 10223424 262336 192 108 rare31 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block31 : RangeGood exceptions 20447233 20971521 := @checkedRange exceptions primes 10223424 262336 192 108 rare31 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate31
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare32 : List Rare := [⟨139211, 139097, 139153, 139193⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate32 : gate exceptions (primeWord primes 10485568 262336) 10485568 262336 192 109 rare32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block32 : RangeGood exceptions 20971521 21495809 := @checkedRange exceptions primes 10485568 262336 192 109 rare32 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate32
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare33 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate33 : gate exceptions (primeWord primes 10747712 262336) 10747712 262336 192 110 rare33 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block33 : RangeGood exceptions 21495809 22020097 := @checkedRange exceptions primes 10747712 262336 192 110 rare33 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate33
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare34 : List Rare := [⟨158789, 158672, 158712, 158718⟩, ⟨210627, 210495, 210525, 210564⟩, ⟨210639, 210525, 210564, 210627⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate34 : gate exceptions (primeWord primes 11009856 262336) 11009856 262336 192 111 rare34 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block34 : RangeGood exceptions 22020097 22544385 := @checkedRange exceptions primes 11009856 262336 192 111 rare34 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate34
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare35 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate35 : gate exceptions (primeWord primes 11272000 262336) 11272000 262336 192 112 rare35 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block35 : RangeGood exceptions 22544385 23068673 := @checkedRange exceptions primes 11272000 262336 192 112 rare35 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate35
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare36 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate36 : gate exceptions (primeWord primes 11534144 262336) 11534144 262336 192 112 rare36 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block36 : RangeGood exceptions 23068673 23592961 := @checkedRange exceptions primes 11534144 262336 192 112 rare36 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate36
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare37 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate37 : gate exceptions (primeWord primes 11796288 262336) 11796288 262336 192 113 rare37 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block37 : RangeGood exceptions 23592961 24117249 := @checkedRange exceptions primes 11796288 262336 192 113 rare37 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate37
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare38 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate38 : gate exceptions (primeWord primes 12058432 262336) 12058432 262336 192 114 rare38 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block38 : RangeGood exceptions 24117249 24641537 := @checkedRange exceptions primes 12058432 262336 192 114 rare38 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate38
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare39 : List Rare := [⟨10708, 10587, 10608, 10657⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate39 : gate exceptions (primeWord primes 12320576 262336) 12320576 262336 192 115 rare39 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block39 : RangeGood exceptions 24641537 25165825 := @checkedRange exceptions primes 12320576 262336 192 115 rare39 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate39
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare40 : List Rare := [⟨7515, 7365, 7424, 7440⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate40 : gate exceptions (primeWord primes 12582720 262336) 12582720 262336 192 116 rare40 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block40 : RangeGood exceptions 25165825 25690113 := @checkedRange exceptions primes 12582720 262336 192 116 rare40 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate40
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare41 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate41 : gate exceptions (primeWord primes 12844864 262336) 12844864 262336 192 117 rare41 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block41 : RangeGood exceptions 25690113 26214401 := @checkedRange exceptions primes 12844864 262336 192 117 rare41 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare42 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate42 : gate exceptions (primeWord primes 13107008 262336) 13107008 262336 192 117 rare42 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block42 : RangeGood exceptions 26214401 26738689 := @checkedRange exceptions primes 13107008 262336 192 117 rare42 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate42
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare43 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate43 : gate exceptions (primeWord primes 13369152 262336) 13369152 262336 192 118 rare43 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block43 : RangeGood exceptions 26738689 27262977 := @checkedRange exceptions primes 13369152 262336 192 118 rare43 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate43
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare44 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate44 : gate exceptions (primeWord primes 13631296 262336) 13631296 262336 192 119 rare44 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block44 : RangeGood exceptions 27262977 27787265 := @checkedRange exceptions primes 13631296 262336 192 119 rare44 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate44
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare45 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate45 : gate exceptions (primeWord primes 13893440 262336) 13893440 262336 192 120 rare45 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block45 : RangeGood exceptions 27787265 28311553 := @checkedRange exceptions primes 13893440 262336 192 120 rare45 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate45
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare46 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate46 : gate exceptions (primeWord primes 14155584 262336) 14155584 262336 192 120 rare46 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block46 : RangeGood exceptions 28311553 28835841 := @checkedRange exceptions primes 14155584 262336 192 120 rare46 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate46
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare47 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate47 : gate exceptions (primeWord primes 14417728 262336) 14417728 262336 192 121 rare47 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block47 : RangeGood exceptions 28835841 29360129 := @checkedRange exceptions primes 14417728 262336 192 121 rare47 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate47
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare48 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate48 : gate exceptions (primeWord primes 14679872 262336) 14679872 262336 192 122 rare48 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block48 : RangeGood exceptions 29360129 29884417 := @checkedRange exceptions primes 14679872 262336 192 122 rare48 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate48
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare49 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate49 : gate exceptions (primeWord primes 14942016 262336) 14942016 262336 192 123 rare49 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block49 : RangeGood exceptions 29884417 30408705 := @checkedRange exceptions primes 14942016 262336 192 123 rare49 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate49
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare50 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate50 : gate exceptions (primeWord primes 15204160 262336) 15204160 262336 192 123 rare50 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block50 : RangeGood exceptions 30408705 30932993 := @checkedRange exceptions primes 15204160 262336 192 123 rare50 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate50
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare51 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate51 : gate exceptions (primeWord primes 15466304 262336) 15466304 262336 192 124 rare51 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block51 : RangeGood exceptions 30932993 31457281 := @checkedRange exceptions primes 15466304 262336 192 124 rare51 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate51
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare52 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate52 : gate exceptions (primeWord primes 15728448 262336) 15728448 262336 192 125 rare52 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block52 : RangeGood exceptions 31457281 31981569 := @checkedRange exceptions primes 15728448 262336 192 125 rare52 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate52
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare53 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate53 : gate exceptions (primeWord primes 15990592 262336) 15990592 262336 192 125 rare53 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block53 : RangeGood exceptions 31981569 32505857 := @checkedRange exceptions primes 15990592 262336 192 125 rare53 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate53
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare54 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate54 : gate exceptions (primeWord primes 16252736 262336) 16252736 262336 192 126 rare54 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block54 : RangeGood exceptions 32505857 33030145 := @checkedRange exceptions primes 16252736 262336 192 126 rare54 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate54
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare55 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate55 : gate exceptions (primeWord primes 16514880 262336) 16514880 262336 192 127 rare55 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block55 : RangeGood exceptions 33030145 33554433 := @checkedRange exceptions primes 16514880 262336 192 127 rare55 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate55
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare56 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate56 : gate exceptions (primeWord primes 16777024 262336) 16777024 262336 192 128 rare56 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block56 : RangeGood exceptions 33554433 34078721 := @checkedRange exceptions primes 16777024 262336 192 128 rare56 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate56
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare57 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate57 : gate exceptions (primeWord primes 17039168 262336) 17039168 262336 192 128 rare57 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block57 : RangeGood exceptions 34078721 34603009 := @checkedRange exceptions primes 17039168 262336 192 128 rare57 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate57
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare58 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate58 : gate exceptions (primeWord primes 17301312 262336) 17301312 262336 192 129 rare58 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block58 : RangeGood exceptions 34603009 35127297 := @checkedRange exceptions primes 17301312 262336 192 129 rare58 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate58
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare59 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate59 : gate exceptions (primeWord primes 17563456 262336) 17563456 262336 192 129 rare59 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block59 : RangeGood exceptions 35127297 35651585 := @checkedRange exceptions primes 17563456 262336 192 129 rare59 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate59
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare60 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate60 : gate exceptions (primeWord primes 17825600 262336) 17825600 262336 192 130 rare60 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block60 : RangeGood exceptions 35651585 36175873 := @checkedRange exceptions primes 17825600 262336 192 130 rare60 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare61 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate61 : gate exceptions (primeWord primes 18087744 262336) 18087744 262336 192 131 rare61 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block61 : RangeGood exceptions 36175873 36700161 := @checkedRange exceptions primes 18087744 262336 192 131 rare61 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate61
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare62 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate62 : gate exceptions (primeWord primes 18349888 262336) 18349888 262336 192 131 rare62 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block62 : RangeGood exceptions 36700161 37224449 := @checkedRange exceptions primes 18349888 262336 192 131 rare62 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate62
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare63 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate63 : gate exceptions (primeWord primes 18612032 262336) 18612032 262336 192 132 rare63 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block63 : RangeGood exceptions 37224449 37748737 := @checkedRange exceptions primes 18612032 262336 192 132 rare63 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate63
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare64 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate64 : gate exceptions (primeWord primes 18874176 262336) 18874176 262336 192 133 rare64 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block64 : RangeGood exceptions 37748737 38273025 := @checkedRange exceptions primes 18874176 262336 192 133 rare64 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare65 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate65 : gate exceptions (primeWord primes 19136320 262336) 19136320 262336 192 133 rare65 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block65 : RangeGood exceptions 38273025 38797313 := @checkedRange exceptions primes 19136320 262336 192 133 rare65 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate65
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare66 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate66 : gate exceptions (primeWord primes 19398464 262336) 19398464 262336 192 134 rare66 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block66 : RangeGood exceptions 38797313 39321601 := @checkedRange exceptions primes 19398464 262336 192 134 rare66 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate66
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare67 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate67 : gate exceptions (primeWord primes 19660608 262336) 19660608 262336 192 134 rare67 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block67 : RangeGood exceptions 39321601 39845889 := @checkedRange exceptions primes 19660608 262336 192 134 rare67 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate67
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare68 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate68 : gate exceptions (primeWord primes 19922752 262336) 19922752 262336 192 135 rare68 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block68 : RangeGood exceptions 39845889 40370177 := @checkedRange exceptions primes 19922752 262336 192 135 rare68 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate68
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare69 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate69 : gate exceptions (primeWord primes 20184896 262336) 20184896 262336 192 136 rare69 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block69 : RangeGood exceptions 40370177 40894465 := @checkedRange exceptions primes 20184896 262336 192 136 rare69 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate69
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare70 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate70 : gate exceptions (primeWord primes 20447040 262336) 20447040 262336 192 136 rare70 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block70 : RangeGood exceptions 40894465 41418753 := @checkedRange exceptions primes 20447040 262336 192 136 rare70 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate70
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare71 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate71 : gate exceptions (primeWord primes 20709184 262336) 20709184 262336 192 137 rare71 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block71 : RangeGood exceptions 41418753 41943041 := @checkedRange exceptions primes 20709184 262336 192 137 rare71 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate71
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare72 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate72 : gate exceptions (primeWord primes 20971328 262336) 20971328 262336 192 137 rare72 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block72 : RangeGood exceptions 41943041 42467329 := @checkedRange exceptions primes 20971328 262336 192 137 rare72 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate72
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare73 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate73 : gate exceptions (primeWord primes 21233472 262336) 21233472 262336 192 138 rare73 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block73 : RangeGood exceptions 42467329 42991617 := @checkedRange exceptions primes 21233472 262336 192 138 rare73 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate73
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare74 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate74 : gate exceptions (primeWord primes 21495616 262336) 21495616 262336 192 139 rare74 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block74 : RangeGood exceptions 42991617 43515905 := @checkedRange exceptions primes 21495616 262336 192 139 rare74 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate74
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare75 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate75 : gate exceptions (primeWord primes 21757760 262336) 21757760 262336 192 139 rare75 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block75 : RangeGood exceptions 43515905 44040193 := @checkedRange exceptions primes 21757760 262336 192 139 rare75 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate75
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare76 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate76 : gate exceptions (primeWord primes 22019904 262336) 22019904 262336 192 140 rare76 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block76 : RangeGood exceptions 44040193 44564481 := @checkedRange exceptions primes 22019904 262336 192 140 rare76 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate76
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare77 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate77 : gate exceptions (primeWord primes 22282048 262336) 22282048 262336 192 140 rare77 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block77 : RangeGood exceptions 44564481 45088769 := @checkedRange exceptions primes 22282048 262336 192 140 rare77 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate77
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare78 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate78 : gate exceptions (primeWord primes 22544192 262336) 22544192 262336 192 141 rare78 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block78 : RangeGood exceptions 45088769 45613057 := @checkedRange exceptions primes 22544192 262336 192 141 rare78 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate78
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare79 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate79 : gate exceptions (primeWord primes 22806336 262336) 22806336 262336 192 141 rare79 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block79 : RangeGood exceptions 45613057 46137345 := @checkedRange exceptions primes 22806336 262336 192 141 rare79 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate79
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare80 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate80 : gate exceptions (primeWord primes 23068480 262336) 23068480 262336 192 142 rare80 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block80 : RangeGood exceptions 46137345 46661633 := @checkedRange exceptions primes 23068480 262336 192 142 rare80 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate80
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare81 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate81 : gate exceptions (primeWord primes 23330624 262336) 23330624 262336 192 142 rare81 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block81 : RangeGood exceptions 46661633 47185921 := @checkedRange exceptions primes 23330624 262336 192 142 rare81 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare82 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate82 : gate exceptions (primeWord primes 23592768 262336) 23592768 262336 192 143 rare82 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block82 : RangeGood exceptions 47185921 47710209 := @checkedRange exceptions primes 23592768 262336 192 143 rare82 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate82
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare83 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate83 : gate exceptions (primeWord primes 23854912 262336) 23854912 262336 192 143 rare83 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block83 : RangeGood exceptions 47710209 48234497 := @checkedRange exceptions primes 23854912 262336 192 143 rare83 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate83
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare84 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate84 : gate exceptions (primeWord primes 24117056 262336) 24117056 262336 192 144 rare84 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block84 : RangeGood exceptions 48234497 48758785 := @checkedRange exceptions primes 24117056 262336 192 144 rare84 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate84
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare85 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate85 : gate exceptions (primeWord primes 24379200 262336) 24379200 262336 192 144 rare85 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block85 : RangeGood exceptions 48758785 49283073 := @checkedRange exceptions primes 24379200 262336 192 144 rare85 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate85
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare86 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate86 : gate exceptions (primeWord primes 24641344 262336) 24641344 262336 192 145 rare86 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block86 : RangeGood exceptions 49283073 49807361 := @checkedRange exceptions primes 24641344 262336 192 145 rare86 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate86
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare87 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate87 : gate exceptions (primeWord primes 24903488 262336) 24903488 262336 192 146 rare87 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block87 : RangeGood exceptions 49807361 50331649 := @checkedRange exceptions primes 24903488 262336 192 146 rare87 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate87
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare88 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate88 : gate exceptions (primeWord primes 25165632 262336) 25165632 262336 192 146 rare88 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block88 : RangeGood exceptions 50331649 50855937 := @checkedRange exceptions primes 25165632 262336 192 146 rare88 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate88
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare89 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate89 : gate exceptions (primeWord primes 25427776 262336) 25427776 262336 192 147 rare89 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block89 : RangeGood exceptions 50855937 51380225 := @checkedRange exceptions primes 25427776 262336 192 147 rare89 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate89
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare90 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate90 : gate exceptions (primeWord primes 25689920 262336) 25689920 262336 192 147 rare90 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block90 : RangeGood exceptions 51380225 51904513 := @checkedRange exceptions primes 25689920 262336 192 147 rare90 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate90
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare91 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate91 : gate exceptions (primeWord primes 25952064 262336) 25952064 262336 192 148 rare91 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block91 : RangeGood exceptions 51904513 52428801 := @checkedRange exceptions primes 25952064 262336 192 148 rare91 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate91
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare92 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate92 : gate exceptions (primeWord primes 26214208 262336) 26214208 262336 192 148 rare92 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block92 : RangeGood exceptions 52428801 52953089 := @checkedRange exceptions primes 26214208 262336 192 148 rare92 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate92
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare93 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate93 : gate exceptions (primeWord primes 26476352 262336) 26476352 262336 192 149 rare93 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block93 : RangeGood exceptions 52953089 53477377 := @checkedRange exceptions primes 26476352 262336 192 149 rare93 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate93
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare94 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate94 : gate exceptions (primeWord primes 26738496 262336) 26738496 262336 192 149 rare94 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block94 : RangeGood exceptions 53477377 54001665 := @checkedRange exceptions primes 26738496 262336 192 149 rare94 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate94
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare95 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate95 : gate exceptions (primeWord primes 27000640 262336) 27000640 262336 192 150 rare95 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block95 : RangeGood exceptions 54001665 54525953 := @checkedRange exceptions primes 27000640 262336 192 150 rare95 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate95
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare96 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate96 : gate exceptions (primeWord primes 27262784 262336) 27262784 262336 192 150 rare96 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block96 : RangeGood exceptions 54525953 55050241 := @checkedRange exceptions primes 27262784 262336 192 150 rare96 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate96
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare97 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate97 : gate exceptions (primeWord primes 27524928 262336) 27524928 262336 192 150 rare97 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block97 : RangeGood exceptions 55050241 55574529 := @checkedRange exceptions primes 27524928 262336 192 150 rare97 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate97
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare98 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate98 : gate exceptions (primeWord primes 27787072 262336) 27787072 262336 192 151 rare98 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block98 : RangeGood exceptions 55574529 56098817 := @checkedRange exceptions primes 27787072 262336 192 151 rare98 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate98
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare99 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate99 : gate exceptions (primeWord primes 28049216 262336) 28049216 262336 192 151 rare99 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block99 : RangeGood exceptions 56098817 56623105 := @checkedRange exceptions primes 28049216 262336 192 151 rare99 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate99
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare100 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate100 : gate exceptions (primeWord primes 28311360 262336) 28311360 262336 192 152 rare100 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block100 : RangeGood exceptions 56623105 57147393 := @checkedRange exceptions primes 28311360 262336 192 152 rare100 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate100
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare101 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate101 : gate exceptions (primeWord primes 28573504 262336) 28573504 262336 192 152 rare101 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block101 : RangeGood exceptions 57147393 57671681 := @checkedRange exceptions primes 28573504 262336 192 152 rare101 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate101
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare102 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate102 : gate exceptions (primeWord primes 28835648 262336) 28835648 262336 192 153 rare102 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block102 : RangeGood exceptions 57671681 58195969 := @checkedRange exceptions primes 28835648 262336 192 153 rare102 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate102
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare103 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate103 : gate exceptions (primeWord primes 29097792 262336) 29097792 262336 192 153 rare103 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block103 : RangeGood exceptions 58195969 58720257 := @checkedRange exceptions primes 29097792 262336 192 153 rare103 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate103
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare104 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate104 : gate exceptions (primeWord primes 29359936 262336) 29359936 262336 192 154 rare104 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block104 : RangeGood exceptions 58720257 59244545 := @checkedRange exceptions primes 29359936 262336 192 154 rare104 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate104
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare105 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate105 : gate exceptions (primeWord primes 29622080 262336) 29622080 262336 192 154 rare105 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block105 : RangeGood exceptions 59244545 59768833 := @checkedRange exceptions primes 29622080 262336 192 154 rare105 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate105
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare106 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate106 : gate exceptions (primeWord primes 29884224 262336) 29884224 262336 192 155 rare106 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block106 : RangeGood exceptions 59768833 60293121 := @checkedRange exceptions primes 29884224 262336 192 155 rare106 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate106
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare107 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate107 : gate exceptions (primeWord primes 30146368 262336) 30146368 262336 192 155 rare107 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block107 : RangeGood exceptions 60293121 60817409 := @checkedRange exceptions primes 30146368 262336 192 155 rare107 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate107
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare108 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate108 : gate exceptions (primeWord primes 30408512 262336) 30408512 262336 192 156 rare108 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block108 : RangeGood exceptions 60817409 61341697 := @checkedRange exceptions primes 30408512 262336 192 156 rare108 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate108
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare109 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate109 : gate exceptions (primeWord primes 30670656 262336) 30670656 262336 192 156 rare109 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block109 : RangeGood exceptions 61341697 61865985 := @checkedRange exceptions primes 30670656 262336 192 156 rare109 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate109
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare110 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate110 : gate exceptions (primeWord primes 30932800 262336) 30932800 262336 192 156 rare110 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block110 : RangeGood exceptions 61865985 62390273 := @checkedRange exceptions primes 30932800 262336 192 156 rare110 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate110
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare111 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate111 : gate exceptions (primeWord primes 31194944 262336) 31194944 262336 192 157 rare111 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block111 : RangeGood exceptions 62390273 62914561 := @checkedRange exceptions primes 31194944 262336 192 157 rare111 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate111
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare112 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate112 : gate exceptions (primeWord primes 31457088 262336) 31457088 262336 192 157 rare112 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block112 : RangeGood exceptions 62914561 63438849 := @checkedRange exceptions primes 31457088 262336 192 157 rare112 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate112
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare113 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate113 : gate exceptions (primeWord primes 31719232 262336) 31719232 262336 192 158 rare113 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block113 : RangeGood exceptions 63438849 63963137 := @checkedRange exceptions primes 31719232 262336 192 158 rare113 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate113
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare114 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate114 : gate exceptions (primeWord primes 31981376 262336) 31981376 262336 192 158 rare114 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block114 : RangeGood exceptions 63963137 64487425 := @checkedRange exceptions primes 31981376 262336 192 158 rare114 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate114
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare115 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate115 : gate exceptions (primeWord primes 32243520 262336) 32243520 262336 192 159 rare115 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block115 : RangeGood exceptions 64487425 65011713 := @checkedRange exceptions primes 32243520 262336 192 159 rare115 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate115
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare116 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate116 : gate exceptions (primeWord primes 32505664 262336) 32505664 262336 192 159 rare116 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block116 : RangeGood exceptions 65011713 65536001 := @checkedRange exceptions primes 32505664 262336 192 159 rare116 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate116
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare117 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate117 : gate exceptions (primeWord primes 32767808 262336) 32767808 262336 192 160 rare117 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block117 : RangeGood exceptions 65536001 66060289 := @checkedRange exceptions primes 32767808 262336 192 160 rare117 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate117
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare118 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate118 : gate exceptions (primeWord primes 33029952 262336) 33029952 262336 192 160 rare118 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block118 : RangeGood exceptions 66060289 66584577 := @checkedRange exceptions primes 33029952 262336 192 160 rare118 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate118
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare119 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate119 : gate exceptions (primeWord primes 33292096 262336) 33292096 262336 192 160 rare119 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block119 : RangeGood exceptions 66584577 67108865 := @checkedRange exceptions primes 33292096 262336 192 160 rare119 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate119
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare120 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate120 : gate exceptions (primeWord primes 33554240 262336) 33554240 262336 192 161 rare120 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block120 : RangeGood exceptions 67108865 67633153 := @checkedRange exceptions primes 33554240 262336 192 161 rare120 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate120
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare121 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate121 : gate exceptions (primeWord primes 33816384 262336) 33816384 262336 192 161 rare121 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block121 : RangeGood exceptions 67633153 68157441 := @checkedRange exceptions primes 33816384 262336 192 161 rare121 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate121
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare122 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate122 : gate exceptions (primeWord primes 34078528 262336) 34078528 262336 192 162 rare122 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block122 : RangeGood exceptions 68157441 68681729 := @checkedRange exceptions primes 34078528 262336 192 162 rare122 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate122
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare123 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate123 : gate exceptions (primeWord primes 34340672 262336) 34340672 262336 192 162 rare123 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block123 : RangeGood exceptions 68681729 69206017 := @checkedRange exceptions primes 34340672 262336 192 162 rare123 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate123
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare124 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate124 : gate exceptions (primeWord primes 34602816 262336) 34602816 262336 192 162 rare124 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block124 : RangeGood exceptions 69206017 69730305 := @checkedRange exceptions primes 34602816 262336 192 162 rare124 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate124
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare125 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate125 : gate exceptions (primeWord primes 34864960 262336) 34864960 262336 192 163 rare125 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block125 : RangeGood exceptions 69730305 70254593 := @checkedRange exceptions primes 34864960 262336 192 163 rare125 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate125
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare126 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate126 : gate exceptions (primeWord primes 35127104 262336) 35127104 262336 192 163 rare126 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block126 : RangeGood exceptions 70254593 70778881 := @checkedRange exceptions primes 35127104 262336 192 163 rare126 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate126
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare127 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate127 : gate exceptions (primeWord primes 35389248 262336) 35389248 262336 192 164 rare127 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block127 : RangeGood exceptions 70778881 71303169 := @checkedRange exceptions primes 35389248 262336 192 164 rare127 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate127
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare128 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate128 : gate exceptions (primeWord primes 35651392 262336) 35651392 262336 192 164 rare128 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block128 : RangeGood exceptions 71303169 71827457 := @checkedRange exceptions primes 35651392 262336 192 164 rare128 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate128
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare129 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate129 : gate exceptions (primeWord primes 35913536 262336) 35913536 262336 192 164 rare129 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block129 : RangeGood exceptions 71827457 72351745 := @checkedRange exceptions primes 35913536 262336 192 164 rare129 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate129
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare130 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate130 : gate exceptions (primeWord primes 36175680 262336) 36175680 262336 192 165 rare130 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block130 : RangeGood exceptions 72351745 72876033 := @checkedRange exceptions primes 36175680 262336 192 165 rare130 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate130
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare131 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate131 : gate exceptions (primeWord primes 36437824 262336) 36437824 262336 192 165 rare131 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block131 : RangeGood exceptions 72876033 73400321 := @checkedRange exceptions primes 36437824 262336 192 165 rare131 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate131
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare132 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate132 : gate exceptions (primeWord primes 36699968 262336) 36699968 262336 192 166 rare132 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block132 : RangeGood exceptions 73400321 73924609 := @checkedRange exceptions primes 36699968 262336 192 166 rare132 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate132
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare133 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate133 : gate exceptions (primeWord primes 36962112 262336) 36962112 262336 192 166 rare133 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block133 : RangeGood exceptions 73924609 74448897 := @checkedRange exceptions primes 36962112 262336 192 166 rare133 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate133
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare134 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate134 : gate exceptions (primeWord primes 37224256 262336) 37224256 262336 192 166 rare134 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block134 : RangeGood exceptions 74448897 74973185 := @checkedRange exceptions primes 37224256 262336 192 166 rare134 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate134
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare135 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate135 : gate exceptions (primeWord primes 37486400 262336) 37486400 262336 192 167 rare135 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block135 : RangeGood exceptions 74973185 75497473 := @checkedRange exceptions primes 37486400 262336 192 167 rare135 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate135
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare136 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate136 : gate exceptions (primeWord primes 37748544 262336) 37748544 262336 192 167 rare136 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block136 : RangeGood exceptions 75497473 76021761 := @checkedRange exceptions primes 37748544 262336 192 167 rare136 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate136
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare137 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate137 : gate exceptions (primeWord primes 38010688 262336) 38010688 262336 192 168 rare137 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block137 : RangeGood exceptions 76021761 76546049 := @checkedRange exceptions primes 38010688 262336 192 168 rare137 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate137
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare138 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate138 : gate exceptions (primeWord primes 38272832 262336) 38272832 262336 192 168 rare138 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block138 : RangeGood exceptions 76546049 77070337 := @checkedRange exceptions primes 38272832 262336 192 168 rare138 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate138
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare139 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate139 : gate exceptions (primeWord primes 38534976 262336) 38534976 262336 192 168 rare139 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block139 : RangeGood exceptions 77070337 77594625 := @checkedRange exceptions primes 38534976 262336 192 168 rare139 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate139
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare140 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate140 : gate exceptions (primeWord primes 38797120 262336) 38797120 262336 192 169 rare140 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block140 : RangeGood exceptions 77594625 78118913 := @checkedRange exceptions primes 38797120 262336 192 169 rare140 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate140
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare141 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate141 : gate exceptions (primeWord primes 39059264 262336) 39059264 262336 192 169 rare141 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block141 : RangeGood exceptions 78118913 78643201 := @checkedRange exceptions primes 39059264 262336 192 169 rare141 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate141
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare142 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate142 : gate exceptions (primeWord primes 39321408 262336) 39321408 262336 192 170 rare142 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block142 : RangeGood exceptions 78643201 79167489 := @checkedRange exceptions primes 39321408 262336 192 170 rare142 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate142
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare143 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate143 : gate exceptions (primeWord primes 39583552 262336) 39583552 262336 192 170 rare143 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block143 : RangeGood exceptions 79167489 79691777 := @checkedRange exceptions primes 39583552 262336 192 170 rare143 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate143
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare144 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate144 : gate exceptions (primeWord primes 39845696 262336) 39845696 262336 192 170 rare144 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block144 : RangeGood exceptions 79691777 80216065 := @checkedRange exceptions primes 39845696 262336 192 170 rare144 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate144
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare145 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate145 : gate exceptions (primeWord primes 40107840 262336) 40107840 262336 192 171 rare145 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block145 : RangeGood exceptions 80216065 80740353 := @checkedRange exceptions primes 40107840 262336 192 171 rare145 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate145
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare146 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate146 : gate exceptions (primeWord primes 40369984 262336) 40369984 262336 192 171 rare146 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block146 : RangeGood exceptions 80740353 81264641 := @checkedRange exceptions primes 40369984 262336 192 171 rare146 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate146
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare147 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate147 : gate exceptions (primeWord primes 40632128 262336) 40632128 262336 192 171 rare147 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block147 : RangeGood exceptions 81264641 81788929 := @checkedRange exceptions primes 40632128 262336 192 171 rare147 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate147
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare148 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate148 : gate exceptions (primeWord primes 40894272 262336) 40894272 262336 192 172 rare148 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block148 : RangeGood exceptions 81788929 82313217 := @checkedRange exceptions primes 40894272 262336 192 172 rare148 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate148
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare149 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate149 : gate exceptions (primeWord primes 41156416 262336) 41156416 262336 192 172 rare149 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block149 : RangeGood exceptions 82313217 82837505 := @checkedRange exceptions primes 41156416 262336 192 172 rare149 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate149
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare150 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate150 : gate exceptions (primeWord primes 41418560 262336) 41418560 262336 192 172 rare150 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block150 : RangeGood exceptions 82837505 83361793 := @checkedRange exceptions primes 41418560 262336 192 172 rare150 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate150
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare151 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate151 : gate exceptions (primeWord primes 41680704 262336) 41680704 262336 192 173 rare151 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block151 : RangeGood exceptions 83361793 83886081 := @checkedRange exceptions primes 41680704 262336 192 173 rare151 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate151
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare152 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate152 : gate exceptions (primeWord primes 41942848 262336) 41942848 262336 192 173 rare152 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block152 : RangeGood exceptions 83886081 84410369 := @checkedRange exceptions primes 41942848 262336 192 173 rare152 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate152
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare153 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate153 : gate exceptions (primeWord primes 42204992 262336) 42204992 262336 192 174 rare153 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block153 : RangeGood exceptions 84410369 84934657 := @checkedRange exceptions primes 42204992 262336 192 174 rare153 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate153
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare154 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate154 : gate exceptions (primeWord primes 42467136 262336) 42467136 262336 192 174 rare154 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block154 : RangeGood exceptions 84934657 85458945 := @checkedRange exceptions primes 42467136 262336 192 174 rare154 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate154
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare155 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate155 : gate exceptions (primeWord primes 42729280 262336) 42729280 262336 192 174 rare155 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block155 : RangeGood exceptions 85458945 85983233 := @checkedRange exceptions primes 42729280 262336 192 174 rare155 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate155
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare156 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate156 : gate exceptions (primeWord primes 42991424 262336) 42991424 262336 192 175 rare156 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block156 : RangeGood exceptions 85983233 86507521 := @checkedRange exceptions primes 42991424 262336 192 175 rare156 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate156
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare157 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate157 : gate exceptions (primeWord primes 43253568 262336) 43253568 262336 192 175 rare157 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block157 : RangeGood exceptions 86507521 87031809 := @checkedRange exceptions primes 43253568 262336 192 175 rare157 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate157
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare158 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate158 : gate exceptions (primeWord primes 43515712 262336) 43515712 262336 192 175 rare158 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block158 : RangeGood exceptions 87031809 87556097 := @checkedRange exceptions primes 43515712 262336 192 175 rare158 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate158
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare159 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate159 : gate exceptions (primeWord primes 43777856 262336) 43777856 262336 192 176 rare159 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block159 : RangeGood exceptions 87556097 88080385 := @checkedRange exceptions primes 43777856 262336 192 176 rare159 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate159
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare160 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate160 : gate exceptions (primeWord primes 44040000 262336) 44040000 262336 192 176 rare160 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block160 : RangeGood exceptions 88080385 88604673 := @checkedRange exceptions primes 44040000 262336 192 176 rare160 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate160
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare161 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate161 : gate exceptions (primeWord primes 44302144 262336) 44302144 262336 192 176 rare161 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block161 : RangeGood exceptions 88604673 89128961 := @checkedRange exceptions primes 44302144 262336 192 176 rare161 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate161
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare162 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate162 : gate exceptions (primeWord primes 44564288 262336) 44564288 262336 192 177 rare162 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block162 : RangeGood exceptions 89128961 89653249 := @checkedRange exceptions primes 44564288 262336 192 177 rare162 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate162
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare163 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate163 : gate exceptions (primeWord primes 44826432 262336) 44826432 262336 192 177 rare163 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block163 : RangeGood exceptions 89653249 90177537 := @checkedRange exceptions primes 44826432 262336 192 177 rare163 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate163
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare164 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate164 : gate exceptions (primeWord primes 45088576 262336) 45088576 262336 192 177 rare164 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block164 : RangeGood exceptions 90177537 90701825 := @checkedRange exceptions primes 45088576 262336 192 177 rare164 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate164
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare165 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate165 : gate exceptions (primeWord primes 45350720 262336) 45350720 262336 192 178 rare165 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block165 : RangeGood exceptions 90701825 91226113 := @checkedRange exceptions primes 45350720 262336 192 178 rare165 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate165
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare166 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate166 : gate exceptions (primeWord primes 45612864 262336) 45612864 262336 192 178 rare166 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block166 : RangeGood exceptions 91226113 91750401 := @checkedRange exceptions primes 45612864 262336 192 178 rare166 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate166
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare167 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate167 : gate exceptions (primeWord primes 45875008 262336) 45875008 262336 192 178 rare167 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block167 : RangeGood exceptions 91750401 92274689 := @checkedRange exceptions primes 45875008 262336 192 178 rare167 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate167
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare168 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate168 : gate exceptions (primeWord primes 46137152 262336) 46137152 262336 192 179 rare168 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block168 : RangeGood exceptions 92274689 92798977 := @checkedRange exceptions primes 46137152 262336 192 179 rare168 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate168
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare169 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate169 : gate exceptions (primeWord primes 46399296 262336) 46399296 262336 192 179 rare169 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block169 : RangeGood exceptions 92798977 93323265 := @checkedRange exceptions primes 46399296 262336 192 179 rare169 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate169
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare170 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate170 : gate exceptions (primeWord primes 46661440 262336) 46661440 262336 192 180 rare170 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block170 : RangeGood exceptions 93323265 93847553 := @checkedRange exceptions primes 46661440 262336 192 180 rare170 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate170
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare171 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate171 : gate exceptions (primeWord primes 46923584 262336) 46923584 262336 192 180 rare171 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block171 : RangeGood exceptions 93847553 94371841 := @checkedRange exceptions primes 46923584 262336 192 180 rare171 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate171
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare172 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate172 : gate exceptions (primeWord primes 47185728 262336) 47185728 262336 192 180 rare172 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block172 : RangeGood exceptions 94371841 94896129 := @checkedRange exceptions primes 47185728 262336 192 180 rare172 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate172
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare173 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate173 : gate exceptions (primeWord primes 47447872 262336) 47447872 262336 192 181 rare173 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block173 : RangeGood exceptions 94896129 95420417 := @checkedRange exceptions primes 47447872 262336 192 181 rare173 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate173
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare174 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate174 : gate exceptions (primeWord primes 47710016 262336) 47710016 262336 192 181 rare174 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block174 : RangeGood exceptions 95420417 95944705 := @checkedRange exceptions primes 47710016 262336 192 181 rare174 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate174
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare175 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate175 : gate exceptions (primeWord primes 47972160 262336) 47972160 262336 192 181 rare175 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block175 : RangeGood exceptions 95944705 96468993 := @checkedRange exceptions primes 47972160 262336 192 181 rare175 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate175
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare176 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate176 : gate exceptions (primeWord primes 48234304 262336) 48234304 262336 192 182 rare176 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block176 : RangeGood exceptions 96468993 96993281 := @checkedRange exceptions primes 48234304 262336 192 182 rare176 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate176
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare177 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate177 : gate exceptions (primeWord primes 48496448 262336) 48496448 262336 192 182 rare177 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block177 : RangeGood exceptions 96993281 97517569 := @checkedRange exceptions primes 48496448 262336 192 182 rare177 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate177
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare178 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate178 : gate exceptions (primeWord primes 48758592 262336) 48758592 262336 192 182 rare178 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block178 : RangeGood exceptions 97517569 98041857 := @checkedRange exceptions primes 48758592 262336 192 182 rare178 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate178
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare179 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate179 : gate exceptions (primeWord primes 49020736 262336) 49020736 262336 192 182 rare179 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block179 : RangeGood exceptions 98041857 98566145 := @checkedRange exceptions primes 49020736 262336 192 182 rare179 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate179
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare180 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate180 : gate exceptions (primeWord primes 49282880 262336) 49282880 262336 192 183 rare180 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block180 : RangeGood exceptions 98566145 99090433 := @checkedRange exceptions primes 49282880 262336 192 183 rare180 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate180
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare181 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate181 : gate exceptions (primeWord primes 49545024 262336) 49545024 262336 192 183 rare181 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block181 : RangeGood exceptions 99090433 99614721 := @checkedRange exceptions primes 49545024 262336 192 183 rare181 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate181
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def rare182 : List Rare := []
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem gate182 : gate exceptions (primeWord primes 49807168 192832) 49807168 192832 192 183 rare182 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem block182 : RangeGood exceptions 99614721 100000001 := @checkedRange exceptions primes 49807168 192832 192 183 rare182 full sound (by decide) (by decide) (by decide) (by decide) (by decide) gate182
private theorem covered : RangeGood exceptions 4652513 100000001 := (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange block0 block1) (joinRange block2 (joinRange block3 block4))) (joinRange (joinRange block5 (joinRange block6 block7)) (joinRange block8 (joinRange block9 block10)))) (joinRange (joinRange (joinRange block11 block12) (joinRange block13 (joinRange block14 block15))) (joinRange (joinRange block16 (joinRange block17 block18)) (joinRange block19 (joinRange block20 block21))))) (joinRange (joinRange (joinRange (joinRange block22 block23) (joinRange block24 (joinRange block25 block26))) (joinRange (joinRange block27 (joinRange block28 block29)) (joinRange block30 (joinRange block31 block32)))) (joinRange (joinRange (joinRange block33 (joinRange block34 block35)) (joinRange block36 (joinRange block37 block38))) (joinRange (joinRange block39 (joinRange block40 block41)) (joinRange block42 (joinRange block43 block44)))))) (joinRange (joinRange (joinRange (joinRange (joinRange block45 block46) (joinRange block47 (joinRange block48 block49))) (joinRange (joinRange block50 (joinRange block51 block52)) (joinRange block53 (joinRange block54 block55)))) (joinRange (joinRange (joinRange block56 (joinRange block57 block58)) (joinRange block59 (joinRange block60 block61))) (joinRange (joinRange block62 (joinRange block63 block64)) (joinRange block65 (joinRange block66 block67))))) (joinRange (joinRange (joinRange (joinRange block68 block69) (joinRange block70 (joinRange block71 block72))) (joinRange (joinRange block73 (joinRange block74 block75)) (joinRange block76 (joinRange block77 block78)))) (joinRange (joinRange (joinRange block79 (joinRange block80 block81)) (joinRange block82 (joinRange block83 block84))) (joinRange (joinRange block85 (joinRange block86 block87)) (joinRange block88 (joinRange block89 block90))))))) (joinRange (joinRange (joinRange (joinRange (joinRange (joinRange block91 block92) (joinRange block93 (joinRange block94 block95))) (joinRange (joinRange block96 (joinRange block97 block98)) (joinRange block99 (joinRange block100 block101)))) (joinRange (joinRange (joinRange block102 (joinRange block103 block104)) (joinRange block105 (joinRange block106 block107))) (joinRange (joinRange block108 (joinRange block109 block110)) (joinRange block111 (joinRange block112 block113))))) (joinRange (joinRange (joinRange (joinRange block114 block115) (joinRange block116 (joinRange block117 block118))) (joinRange (joinRange block119 (joinRange block120 block121)) (joinRange block122 (joinRange block123 block124)))) (joinRange (joinRange (joinRange block125 (joinRange block126 block127)) (joinRange block128 (joinRange block129 block130))) (joinRange (joinRange block131 (joinRange block132 block133)) (joinRange block134 (joinRange block135 block136)))))) (joinRange (joinRange (joinRange (joinRange (joinRange block137 block138) (joinRange block139 (joinRange block140 block141))) (joinRange (joinRange block142 (joinRange block143 block144)) (joinRange block145 (joinRange block146 block147)))) (joinRange (joinRange (joinRange block148 (joinRange block149 block150)) (joinRange block151 (joinRange block152 block153))) (joinRange (joinRange block154 (joinRange block155 block156)) (joinRange block157 (joinRange block158 block159))))) (joinRange (joinRange (joinRange (joinRange block160 block161) (joinRange block162 (joinRange block163 block164))) (joinRange (joinRange block165 (joinRange block166 block167)) (joinRange block168 (joinRange block169 block170)))) (joinRange (joinRange (joinRange block171 (joinRange block172 block173)) (joinRange block174 (joinRange block175 block176))) (joinRange (joinRange block177 (joinRange block178 block179)) (joinRange block180 (joinRange block181 block182))))))))

private theorem distinct_endpoint {k i : ℕ} (eq : prime (k+3)=prime (i+3)) : k=i := by
  have e := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
  omega

private theorem exclude {k : ℕ} (hk : k ∉ ({331503, 436610, 415067, 597309, 381993, 1319943, 474027, 491235, 566212, 536651, 515908} : Finset ℕ)) : prime (k+3) ∉ exceptions := by
  intro mem
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at mem
  apply hk
  rcases mem with h|h|h|h|h|h|h|h|h|h|h
  · have e := distinct_endpoint (i:=331503) (h.trans endpoint331506.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=436610) (h.trans endpoint436613.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=415067) (h.trans endpoint415070.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=597309) (h.trans endpoint597312.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=381993) (h.trans endpoint381996.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=1319943) (h.trans endpoint1319946.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=474027) (h.trans endpoint474030.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=491235) (h.trans endpoint491238.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=566212) (h.trans endpoint566215.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=536651) (h.trans endpoint536654.symm)
    subst k
    decide
  · have e := distinct_endpoint (i:=515908) (h.trans endpoint515911.symm)
    subst k
    decide

end OMA.GapWindow

open OMA.GapWindow OMA.S_oeis_a288244 in
theorem OMA.solution : OMA.R_oeis_a288244_R1_H1_R1.H2 := by
  intro k hk bound nonmem
  have lower : 4652513 ≤ prime (k+3) := endpoint325854 ▸
    OMA.R_oeis_a288244_R1.prime_mono (show 325854 ≤ k+3 by omega)
  exact covered k (by omega) lower (by omega) (exclude nonmem)
