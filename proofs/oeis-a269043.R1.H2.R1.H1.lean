import OMAReductions.R_oeis_a269043_R1_H2_R1

/-!
# Repeated symmetric prime sums at indices 5001 through 999999

Every center in the interval admits two distinct offsets between one and 51
whose symmetric prime sums are equal. The proof divides the prime ranks into
496 overlapping sieve windows. Each 32-bit field stores one exact prime. It
compares sums at all centers of a block in parallel and verifies their ranks.

The problem is OEIS A269043. @para1lel formulated this finite step, proved
the earlier range, and supplied the finite prime-table indexing lemma used
here. The odd-progression sieve adapts @VashaTS's Firoozbakht proof and the
prime-count and segmented-mask proofs in OMA submissions #252323 and #252377.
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

end OMA.GapRanks

namespace OMA.SymmetricSums
open OMA.PrimeProgression OMA.PrimePopulation OMA.GapRanks
def lowBits (n : ℕ) := (1 <<< n)-1

private theorem low_bit {n i : ℕ} : (lowBits n).testBit i = true ↔ i < n := by
  simp [lowBits,Nat.shiftLeft_eq]

def primeWord (ps : List ℕ) (base width : ℕ) :=
  lowBits width ^^^ composite ps 20 base width

theorem primeWord_correct {ps : List ℕ} {base width : ℕ}
    (full : ∀ p ≤ 4000, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p ∈ ps, 3 ≤ p ∧ p%2=1)
    (fit : width < 2^20) (cap : 2*(base+width) ≤ 4001^2) (i : ℕ) (hi : i < width) :
    (primeWord ps base width).testBit i = true ↔ (2*(base+i)+1).Prime := by
  have one := low_bit.mpr hi
  simp only [primeWord,Nat.testBit_xor,one,Bool.true_xor,Bool.not_eq_true']
  exact ⟨unmarked_prime full fit hi (by omega),
    fun hp => OMA.GapRanks.prime_unmarked sound fit hp⟩

theorem count_before (b : ℕ) (hb : 0<b) :
    Nat.count Nat.Prime (2*b+1) = 1 + oddCount b := by
  change (2*b).primeCounting = _
  rw [oddCount_eq_primeCounting (by omega), show (2*b+1)/2=b by omega]

end OMA.SymmetricSums

namespace OMA.SymmetricSums
open OMA.S_oeis_a269043 OMA.PrimePopulation

def table : ℕ → ℕ → ℕ → List ℕ
  | 0, b, m => if m.testBit 0 then [2*b+1] else []
  | d+1, b, m =>
    if m = 0 then [] else
      table d b (m % 2^(2^d)) ++ table d (b+2^d) (m >>> 2^d)

theorem table_zero (d b : ℕ) : table d b 0 = [] := by
  cases d <;> simp [table]

theorem table_succ (d b m : ℕ) : table (d+1) b m =
    table d b (m % 2^(2^d)) ++ table d (b+2^d) (m >>> 2^d) := by
  by_cases h : m=0
  · subst m; simp [table_zero]
  · simp [table,h]

def interval (s w : ℕ) := (List.range' s w).filter (fun p => decide p.Prime)

theorem table_eq (d b m : ℕ) (hb : 0<b)
    (hm : ∀ i < 2^d, m.testBit i = true ↔ (2*(b+i)+1).Prime) :
    table d b m = interval (2*b+1) (2*2^d) := by
  induction d generalizing b m with
  | zero =>
    have e := hm 0 (by decide)
    simp only [Nat.add_zero] at e
    have bad : ¬ (2*b+1+1).Prime := fun h => by
      have := h.eq_two_or_odd
      omega
    simp only [table, pow_zero, Nat.mul_one, interval]
    change (if m.testBit 0 then [2*b+1] else []) =
      [2*b+1,2*b+1+1].filter (fun p => decide p.Prime)
    by_cases v : m.testBit 0 = true
    · simp [v,e.mp v,bad]
    · have vn : m.testBit 0 = false := Bool.eq_false_iff.mpr v
      have no := mt e.mpr v
      simp [vn,no,bad]
  | succ d ih =>
    rw [table_succ, ih b _ hb, ih (b+2^d) _ (Nat.add_pos_left hb _)]
    · unfold interval
      rw [show 2*(b+2^d)+1=2*b+1+2*2^d by omega, ← List.filter_append,
        List.range'_append_1, pow_succ]
      congr 2; omega
    · intro i hi
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using hm (2^d+i) (by rw [pow_succ]; omega)
    · intro i hi
      rw [Nat.testBit_mod_two_pow]
      simpa [hi] using hm i (by rw [pow_succ]; omega)

theorem nth_range (n i : ℕ)
    (hi : i < ((List.range n).filter (fun p => decide p.Prime)).length) :
    ((List.range n).filter (fun p => decide p.Prime))[i] = Nat.nth Nat.Prime i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hp : n.Prime
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) ++ [n] := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      by_cases hj : i < ((List.range n).filter (fun p => decide p.Prime)).length
      · rw [List.getElem_append_left hj, ih hj]
      · have hi' : i = ((List.range n).filter (fun p => decide p.Prime)).length := by
          rw [he, List.length_append] at hi
          simp only [List.length_singleton] at hi
          omega
        subst i
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa only [Nat.sub_self, List.getElem_cons_zero, ← List.countP_eq_length_filter, Nat.count]
          using (Nat.nth_count hp).symm
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      exact ih _


theorem interval_nth (s w i : ℕ) (hi : i < (interval s w).length) :
    (interval s w)[i]! = Nat.nth Nat.Prime (Nat.count Nat.Prime s+i) := by
  let pre := (List.range s).filter (fun p => decide p.Prime)
  have prelen : pre.length = Nat.count Nat.Prime s := by
    change ((List.range s).filter _).length = (List.range s).countP _
    rw [List.countP_eq_length_filter]
  have all' : (List.range (s+w)).filter (fun p => decide p.Prime) = pre ++ interval s w := by
    rw [List.range_eq_range', ← List.range'_append_1 (s:=0) (m:=s) (n:=w)]
    simp [pre, interval, List.range_eq_range']
  have hbound : pre.length+i < ((List.range (s+w)).filter (fun p => decide p.Prime)).length := by
    rw [all',List.length_append]; omega
  have h := nth_range (s+w) (pre.length+i) hbound
  rw [List.getElem_of_eq all', List.getElem_append_right (by omega)] at h
  rw [getElem!_pos (interval s w) i hi]
  simpa [prelen] using h

structure Packed where
  size : ℕ
  bits : ℕ

def packBits : ℕ → ℕ → ℕ → Packed
  | 0, b, m => if m.testBit 0 then ⟨1,2*b+1⟩ else ⟨0,0⟩
  | d+1, b, m =>
    if m=0 then ⟨0,0⟩ else
      let l := packBits d b (m % 2^(2^d))
      let r := packBits d (b+2^d) (m >>> 2^d)
      ⟨l.size+r.size, l.bits+(r.bits <<< (32*l.size))⟩

def smear : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m => let t := smear d m; t ||| (t >>> 2^d)

def missAgainst (x : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | y::rest, m => if m=0 then 0 else missAgainst x rest (m &&& smear 5 (x ^^^ y))

def missPairs : List ℕ → List ℕ → ℕ → ℕ
  | [], _, m => m
  | x::rest, seen, m => if m=0 then 0 else missPairs rest (x::seen) (missAgainst x seen m)

def sumWord (w start k : ℕ) := (w >>> (32*(start+k))) + (w >>> (32*(start-k)))

def onesWord : ℕ → ℕ
  | 0 => 0
  | n+1 => (onesWord n <<< 32) ||| 1

def checkPacked (w start n : ℕ) := missPairs ((List.range 51).map (fun j => sumWord w start (j+1))) [] (onesWord n) == 0

def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => x+(encode xs <<< 32)

theorem encode_append (xs ys : List ℕ) :
    encode (xs++ys) = encode xs + (encode ys <<< (32*xs.length)) := by
  induction xs with
  | nil =>
    change encode ys = 0 + (encode ys <<< 0)
    rw [Nat.shiftLeft_zero, Nat.zero_add]
  | cons x xs ih =>
    change x + (encode (xs++ys) <<< 32) = x + (encode xs <<< 32) + (encode ys <<< (32*(xs.length+1)))
    rw [ih]
    simp only [Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_one,pow_add]
    ring

theorem packBits_eq (d b m : ℕ) :
    packBits d b m = ⟨(table d b m).length, encode (table d b m)⟩ := by
  induction d generalizing b m with
  | zero => simp only [packBits, table]; split <;> rfl
  | succ d ih =>
    by_cases h : m=0
    · subst m
      rw [table_zero]
      change (if (0:ℕ)=0 then Packed.mk 0 0 else _) = Packed.mk 0 0
      rw [if_pos rfl]
    · simp [packBits,table,h,ih,encode_append]

def lane (a i : ℕ) := (a >>> (32*i)) % 2^32

theorem lane_zero (a : ℕ) : lane a 0 = a%4294967296 := by simp [lane]

theorem lane_succ (a i : ℕ) : lane a (i+1) = lane (a/4294967296) i := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.mul_add, Nat.mul_one, pow_add]
  norm_num
  rw [Nat.mul_comm (2^(32*i))]

theorem lane_encode (xs : List ℕ) (bound : ∀ x∈xs, x<4294967296) (i : ℕ) :
    lane (encode xs) i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil =>
    change ((0 : ℕ) >>> (32*i)) % 2^32 = _
    rw [Nat.zero_shiftRight,Nat.zero_mod,List.getElem?_nil]
    rfl
  | cons x xs ih =>
    have hx := bound x (by simp)
    have hrest : ∀ v∈xs, v<4294967296 := fun v hv => bound v (List.mem_cons_of_mem x hv)
    cases i with
    | zero =>
      change (x + (encode xs <<< 32)) % 4294967296 = x
      rw [Nat.shiftLeft_eq]
      omega
    | succ i =>
      rw [lane_succ]
      have e : encode (x::xs)/4294967296 = encode xs := by
        change (x + (encode xs <<< 32))/4294967296 = encode xs
        rw [Nat.shiftLeft_eq]
        omega
      rw [e,ih hrest]
      simp

theorem lane_add {a b : ℕ} (bound : ∀ i, lane a i + lane b i < 4294967296) (i : ℕ) :
    lane (a+b) i = lane a i + lane b i := by
  induction i generalizing a b with
  | zero => have h := bound 0; simp only [lane_zero] at *; omega
  | succ i ih =>
    have h := bound 0
    simp only [lane_zero] at h
    rw [lane_succ, lane_succ a, lane_succ b, show (a+b)/4294967296=a/4294967296+b/4294967296 by omega]
    apply ih
    intro j
    simpa only [← lane_succ] using bound (j+1)

theorem lane_shift (w t j : ℕ) : lane (w >>> (32*t)) j = lane w (t+j) := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_add, pow_add]

theorem smeared (d w s i : ℕ) (hi : i<2^d) (h : w.testBit (s+i)=true) :
    (smear d w).testBit s = true := by
  induction d generalizing s i with
  | zero =>
    have : i=0 := by simpa using hi
    simpa [smear,this] using h
  | succ d ih =>
    simp only [smear,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    rcases lt_or_ge i (2^d) with hl|hr
    · exact Or.inl (ih _ _ hl h)
    · apply Or.inr
      apply ih (2^d+s) (i-2^d) (by rw [pow_succ] at hi;omega)
      convert h using 2; omega

theorem unequal_smears {a b : ℕ} (j : ℕ) (h : lane a j ≠ lane b j) :
    (smear 5 (a ^^^ b)).testBit (32*j)=true := by
  by_contra hf
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hi : i<32
  · simp only [hi, decide_true, Bool.true_and]
    by_contra ne
    apply hf
    apply smeared 5 _ (32*j) i hi
    rw [Nat.testBit_xor]
    cases ha : a.testBit (32*j+i) <;> cases hb : b.testBit (32*j+i) <;> simp_all
  · simp [hi]

theorem ones_bit (n j : ℕ) (hj : j<n) : (onesWord n).testBit (32*j) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [onesWord,Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero => exact Or.inr (by decide)
    | succ j =>
      left
      simp only [Nat.testBit_shiftLeft]
      have h : 32 ≤ 32*(j+1) := by omega
      simp [h,show 32*(j+1)-32=32*j by omega,ih j (by omega)]

theorem against_keeps (x j : ℕ) (ys : List ℕ) (m : ℕ)
    (hm : m.testBit (32*j)=true) (h : ∀ y∈ys, lane x j ≠ lane y j) :
    (missAgainst x ys m).testBit (32*j)=true := by
  induction ys generalizing m with
  | nil => exact hm
  | cons y ys ih =>
    have nz : m≠0 := by intro eq; simp [eq] at hm
    simp only [missAgainst,if_neg nz]
    apply ih _ _ (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp [Nat.testBit_and,hm,unequal_smears j (h y (by simp))]

theorem pairs_keep (xs ys : List ℕ) (m j : ℕ) (hm : m.testBit (32*j)=true)
    (hx : xs.Pairwise (fun a b => lane a j ≠ lane b j))
    (hxy : ∀ x∈xs, ∀ y∈ys, lane x j ≠ lane y j) :
    (missPairs xs ys m).testBit (32*j)=true := by
  induction xs generalizing ys m with
  | nil => exact hm
  | cons x xs ih =>
    have nz : m≠0 := by intro eq; simp [eq] at hm
    obtain ⟨hx',hxs⟩ := List.pairwise_cons.mp hx
    simp only [missPairs,if_neg nz]
    apply ih _ _ (against_keeps x j ys m hm (hxy x (by simp))) hxs
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (hx' a ha).symm
    · exact hxy a (List.mem_cons_of_mem x ha) b hb

theorem packed_hit (w start n : ℕ) (ok : checkPacked w start n=true) (j : ℕ) (hj : j<n) :
    ∃ k l : ℕ, 1≤k ∧ k<l ∧ l≤51 ∧ lane (sumWord w start k) j = lane (sumWord w start l) j := by
  let xs := (List.range 51).map (fun a => sumWord w start (a+1))
  have hn : ¬ xs.Pairwise (fun a b => lane a j ≠ lane b j) := by
    intro h
    have bit := pairs_keep xs [] (onesWord n) j (ones_bit n j hj) h (by simp)
    have hz : missPairs xs [] (onesWord n)=0 := of_decide_eq_true (by simpa [checkPacked,xs] using ok)
    simp [hz] at bit
  rw [List.pairwise_iff_getElem] at hn
  push Not at hn
  obtain ⟨a,b,ha,hb,hab,eq⟩ := hn
  have hb' : b<51 := by simpa [xs] using hb
  refine ⟨a+1,b+1,by omega,by omega,by omega,?_⟩
  simpa only [xs,List.getElem_map,List.getElem_range] using eq

theorem small_get (xs : List ℕ) (bs : ∀ x∈xs, x<1073741824) (i : ℕ) :
    xs[i]?.getD 0 < 1073741824 := by
  cases he : xs[i]? with
  | none => decide
  | some x => exact bs x (List.mem_of_getElem? he)

theorem sum_lane (xs : List ℕ) (bs : ∀ x∈xs, x<1073741824) (start k j : ℕ) :
    lane (sumWord (encode xs) start k) j =
    xs[start+k+j]?.getD 0 + xs[start-k+j]?.getD 0 := by
  have wide : ∀ x∈xs, x<4294967296 := fun x hx => (bs x hx).trans (by decide)
  unfold sumWord
  rw [lane_add, lane_shift, lane_shift, lane_encode _ wide, lane_encode _ wide]
  intro i
  rw [lane_shift,lane_shift,lane_encode _ wide,lane_encode _ wide]
  have a := small_get xs bs (start+k+i)
  have b := small_get xs bs (start-k+i)
  omega

def blockCheck (ps : List ℕ) (b n : ℕ) : Bool :=
  let t := packBits 14 b (primeWord ps b 16384)
  decide (n+102 ≤ t.size) && checkPacked t.bits 51 n

def Good (lo hi : ℕ) : Prop := ∀ N : ℕ, lo ≤ N → N < hi →
  ∃ k l : ℕ, 1≤k ∧ k<l ∧ l≤51 ∧
    prime (N+k) + prime (N-k) = prime (N+l) + prime (N-l)

theorem join {a b c : ℕ} (x : Good a b) (y : Good b c) : Good a c := by
  intro N aN Nc
  rcases lt_or_ge N b with h|h
  · exact x N aN h
  · exact y N h Nc

theorem checked {ps : List ℕ} {b L n : ℕ}
    (full : ∀ p ≤ 4000, p.Prime → p%2=1 → p∈ps)
    (sound : ∀ p∈ps, 3≤p ∧ p%2=1)
    (hb : 0<b) (hL : 53≤L) (cap : 2*(b+16384)≤4001^2)
    (count : oddCount b=L-53) (ok : blockCheck ps b n=true) : Good L (L+n) := by
  intro N hN hN'
  let s := 2*b+1
  let xs := interval s 32768
  let j := N-L
  have hj : j<n := by dsimp [j]; omega
  have e := table_eq 14 b (primeWord ps b 16384) hb (primeWord_correct full sound (by decide) cap)
  change table 14 b (primeWord ps b 16384) = xs at e
  have pack := packBits_eq 14 b (primeWord ps b 16384)
  rw [e] at pack
  change (decide (n+102 ≤ (packBits 14 b _).size) && checkPacked (packBits 14 b _).bits 51 n)=true at ok
  rw [pack] at ok
  obtain ⟨hsize,hcheck⟩ := Bool.and_eq_true_iff.mp ok
  have size : n+102 ≤ xs.length := of_decide_eq_true hsize
  have small : ∀ x∈xs, x<1073741824 := by
    intro x hx
    have h := (List.mem_range'_1.mp (List.mem_of_mem_filter hx)).2
    change x < 2*b+1+32768 at h
    omega
  obtain ⟨k,l,hk,hkl,hl,h⟩ := packed_hit _ _ _ hcheck j hj
  rw [sum_lane xs small, sum_lane xs small] at h
  have origin : Nat.count Nat.Prime s = L-52 := by
    rw [show s=2*b+1 by rfl,count_before b hb,count]; omega
  have atIndex (i : ℕ) (hi : i<xs.length) :
      xs[i]?.getD 0 = Nat.nth Nat.Prime (L-52+i) := by
    have h := interval_nth s 32768 i hi
    rw [origin, getElem!_pos (interval s 32768) i hi] at h
    rw [List.getElem?_eq_getElem hi]
    exact h
  have pos (t : ℕ) (ht : t≤51) : xs[51+t+j]?.getD 0 = prime (N+t) := by
    rw [atIndex _ (by omega)]
    unfold prime
    congr 1
    dsimp [j]; omega
  have neg (t : ℕ) (ht : t≤51) : xs[51-t+j]?.getD 0 = prime (N-t) := by
    rw [atIndex _ (by omega)]
    unfold prime
    congr 1
    dsimp [j]; omega
  rw [pos k (by omega),neg k (by omega),pos l hl,neg l hl] at h
  exact ⟨k,l,hk,hkl,hl,h⟩

end OMA.SymmetricSums
namespace OMA.SymmetricSums
open OMA.PrimeProgression OMA.PrimePopulation OMA.PrimeSieveBase OMA.GapRanks

set_option maxRecDepth 12000 in
private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem listed : smallPrimes 4000 64=primes := by decide +kernel

private theorem complete : ∀ p≤4000, p.Prime → p%2=1 → p∈primes := by
  intro p hp pp ho
  rw [← listed]
  exact mem_smallPrimes hp pp ho

set_option maxRecDepth 12000 in
private theorem sound : ∀ p∈primes, 3≤p ∧ p%2=1 := by
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp (by decide +kernel :
    primes.all (fun q => decide (3≤q ∧ q%2=1))=true)) p hp)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state0 : oddCount 24024 = 4948 := @advance primes 4000 16 10 0 24024 0 4948 complete sound (by decide) (by decide) (by decide) rfl (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Good 5001 7860 := @checked primes 24024 5001 2859 complete sound (by decide) (by decide) (by decide) state0 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state1 : oddCount 39848 = 7807 := @advance primes 4000 16 10 24024 15824 4948 2859 complete sound (by decide) (by decide) (by decide) state0 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Good 7860 10611 := @checked primes 39848 7860 2751 complete sound (by decide) (by decide) (by decide) state1 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state2 : oddCount 55650 = 10558 := @advance primes 4000 16 10 39848 15802 7807 2751 complete sound (by decide) (by decide) (by decide) state1 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Good 10611 13297 := @checked primes 55650 10611 2686 complete sound (by decide) (by decide) (by decide) state2 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state3 : oddCount 71385 = 13244 := @advance primes 4000 16 10 55650 15735 10558 2686 complete sound (by decide) (by decide) (by decide) state2 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Good 13297 15902 := @checked primes 71385 13297 2605 complete sound (by decide) (by decide) (by decide) state3 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state4 : oddCount 87084 = 15849 := @advance primes 4000 16 10 71385 15699 13244 2605 complete sound (by decide) (by decide) (by decide) state3 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Good 15902 18493 := @checked primes 87084 15902 2591 complete sound (by decide) (by decide) (by decide) state4 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state5 : oddCount 102830 = 18440 := @advance primes 4000 16 10 87084 15746 15849 2591 complete sound (by decide) (by decide) (by decide) state4 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Good 18493 21046 := @checked primes 102830 18493 2553 complete sound (by decide) (by decide) (by decide) state5 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state6 : oddCount 118578 = 20993 := @advance primes 4000 16 10 102830 15748 18440 2553 complete sound (by decide) (by decide) (by decide) state5 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Good 21046 23587 := @checked primes 118578 21046 2541 complete sound (by decide) (by decide) (by decide) state6 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state7 : oddCount 134373 = 23534 := @advance primes 4000 16 10 118578 15795 20993 2541 complete sound (by decide) (by decide) (by decide) state6 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Good 23587 26074 := @checked primes 134373 23587 2487 complete sound (by decide) (by decide) (by decide) state7 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state8 : oddCount 150161 = 26021 := @advance primes 4000 16 10 134373 15788 23534 2487 complete sound (by decide) (by decide) (by decide) state7 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Good 26074 28595 := @checked primes 150161 26074 2521 complete sound (by decide) (by decide) (by decide) state8 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state9 : oddCount 165869 = 28542 := @advance primes 4000 16 10 150161 15708 26021 2521 complete sound (by decide) (by decide) (by decide) state8 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Good 28595 31052 := @checked primes 165869 28595 2457 complete sound (by decide) (by decide) (by decide) state9 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state10 : oddCount 181635 = 30999 := @advance primes 4000 16 10 165869 15766 28542 2457 complete sound (by decide) (by decide) (by decide) state9 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Good 31052 33500 := @checked primes 181635 31052 2448 complete sound (by decide) (by decide) (by decide) state10 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state11 : oddCount 197349 = 33447 := @advance primes 4000 16 10 181635 15714 30999 2448 complete sound (by decide) (by decide) (by decide) state10 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Good 33500 35914 := @checked primes 197349 33500 2414 complete sound (by decide) (by decide) (by decide) state11 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state12 : oddCount 213080 = 35861 := @advance primes 4000 16 10 197349 15731 33447 2414 complete sound (by decide) (by decide) (by decide) state11 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : Good 35914 38330 := @checked primes 213080 35914 2416 complete sound (by decide) (by decide) (by decide) state12 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state13 : oddCount 228729 = 38277 := @advance primes 4000 16 10 213080 15649 35861 2416 complete sound (by decide) (by decide) (by decide) state12 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : Good 38330 40734 := @checked primes 228729 38330 2404 complete sound (by decide) (by decide) (by decide) state13 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state14 : oddCount 244454 = 40681 := @advance primes 4000 16 10 228729 15725 38277 2404 complete sound (by decide) (by decide) (by decide) state13 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : Good 40734 43141 := @checked primes 244454 40734 2407 complete sound (by decide) (by decide) (by decide) state14 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state15 : oddCount 260190 = 43088 := @advance primes 4000 16 10 244454 15736 40681 2407 complete sound (by decide) (by decide) (by decide) state14 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : Good 43141 45511 := @checked primes 260190 43141 2370 complete sound (by decide) (by decide) (by decide) state15 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state16 : oddCount 275883 = 45458 := @advance primes 4000 16 10 260190 15693 43088 2370 complete sound (by decide) (by decide) (by decide) state15 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block16 : Good 45511 47874 := @checked primes 275883 45511 2363 complete sound (by decide) (by decide) (by decide) state16 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state17 : oddCount 291573 = 47821 := @advance primes 4000 16 10 275883 15690 45458 2363 complete sound (by decide) (by decide) (by decide) state16 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block17 : Good 47874 50251 := @checked primes 291573 47874 2377 complete sound (by decide) (by decide) (by decide) state17 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state18 : oddCount 307308 = 50198 := @advance primes 4000 16 10 291573 15735 47821 2377 complete sound (by decide) (by decide) (by decide) state17 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : Good 50251 52575 := @checked primes 307308 50251 2324 complete sound (by decide) (by decide) (by decide) state18 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state19 : oddCount 323013 = 52522 := @advance primes 4000 16 10 307308 15705 50198 2324 complete sound (by decide) (by decide) (by decide) state18 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block19 : Good 52575 54915 := @checked primes 323013 52575 2340 complete sound (by decide) (by decide) (by decide) state19 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state20 : oddCount 338720 = 54862 := @advance primes 4000 16 10 323013 15707 52522 2340 complete sound (by decide) (by decide) (by decide) state19 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block20 : Good 54915 57266 := @checked primes 338720 54915 2351 complete sound (by decide) (by decide) (by decide) state20 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state21 : oddCount 354419 = 57213 := @advance primes 4000 16 10 338720 15699 54862 2351 complete sound (by decide) (by decide) (by decide) state20 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block21 : Good 57266 59595 := @checked primes 354419 57266 2329 complete sound (by decide) (by decide) (by decide) state21 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state22 : oddCount 370080 = 59542 := @advance primes 4000 16 10 354419 15661 57213 2329 complete sound (by decide) (by decide) (by decide) state21 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block22 : Good 59595 61901 := @checked primes 370080 59595 2306 complete sound (by decide) (by decide) (by decide) state22 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state23 : oddCount 385754 = 61848 := @advance primes 4000 16 10 370080 15674 59542 2306 complete sound (by decide) (by decide) (by decide) state22 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block23 : Good 61901 64212 := @checked primes 385754 61901 2311 complete sound (by decide) (by decide) (by decide) state23 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state24 : oddCount 401399 = 64159 := @advance primes 4000 16 10 385754 15645 61848 2311 complete sound (by decide) (by decide) (by decide) state23 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block24 : Good 64212 66520 := @checked primes 401399 64212 2308 complete sound (by decide) (by decide) (by decide) state24 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state25 : oddCount 417011 = 66467 := @advance primes 4000 16 10 401399 15612 64159 2308 complete sound (by decide) (by decide) (by decide) state24 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block25 : Good 66520 68800 := @checked primes 417011 66520 2280 complete sound (by decide) (by decide) (by decide) state25 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state26 : oddCount 432681 = 68747 := @advance primes 4000 16 10 417011 15670 66467 2280 complete sound (by decide) (by decide) (by decide) state25 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block26 : Good 68800 71097 := @checked primes 432681 68800 2297 complete sound (by decide) (by decide) (by decide) state26 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state27 : oddCount 448340 = 71044 := @advance primes 4000 16 10 432681 15659 68747 2297 complete sound (by decide) (by decide) (by decide) state26 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block27 : Good 71097 73382 := @checked primes 448340 71097 2285 complete sound (by decide) (by decide) (by decide) state27 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state28 : oddCount 464049 = 73329 := @advance primes 4000 16 10 448340 15709 71044 2285 complete sound (by decide) (by decide) (by decide) state27 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block28 : Good 73382 75627 := @checked primes 464049 73382 2245 complete sound (by decide) (by decide) (by decide) state28 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state29 : oddCount 479691 = 75574 := @advance primes 4000 16 10 464049 15642 73329 2245 complete sound (by decide) (by decide) (by decide) state28 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block29 : Good 75627 77886 := @checked primes 479691 75627 2259 complete sound (by decide) (by decide) (by decide) state29 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state30 : oddCount 495404 = 77833 := @advance primes 4000 16 10 479691 15713 75574 2259 complete sound (by decide) (by decide) (by decide) state29 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block30 : Good 77886 80191 := @checked primes 495404 77886 2305 complete sound (by decide) (by decide) (by decide) state30 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state31 : oddCount 511100 = 80138 := @advance primes 4000 16 10 495404 15696 77833 2305 complete sound (by decide) (by decide) (by decide) state30 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block31 : Good 80191 82425 := @checked primes 511100 80191 2234 complete sound (by decide) (by decide) (by decide) state31 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state32 : oddCount 526769 = 82372 := @advance primes 4000 16 10 511100 15669 80138 2234 complete sound (by decide) (by decide) (by decide) state31 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block32 : Good 82425 84676 := @checked primes 526769 82425 2251 complete sound (by decide) (by decide) (by decide) state32 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state33 : oddCount 542414 = 84623 := @advance primes 4000 16 10 526769 15645 82372 2251 complete sound (by decide) (by decide) (by decide) state32 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block33 : Good 84676 86951 := @checked primes 542414 84676 2275 complete sound (by decide) (by decide) (by decide) state33 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state34 : oddCount 558053 = 86898 := @advance primes 4000 16 10 542414 15639 84623 2275 complete sound (by decide) (by decide) (by decide) state33 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block34 : Good 86951 89169 := @checked primes 558053 86951 2218 complete sound (by decide) (by decide) (by decide) state34 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state35 : oddCount 573650 = 89116 := @advance primes 4000 16 10 558053 15597 86898 2218 complete sound (by decide) (by decide) (by decide) state34 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block35 : Good 89169 91447 := @checked primes 573650 89169 2278 complete sound (by decide) (by decide) (by decide) state35 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state36 : oddCount 589359 = 91394 := @advance primes 4000 16 10 573650 15709 89116 2278 complete sound (by decide) (by decide) (by decide) state35 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block36 : Good 91447 93670 := @checked primes 589359 91447 2223 complete sound (by decide) (by decide) (by decide) state36 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state37 : oddCount 605019 = 93617 := @advance primes 4000 16 10 589359 15660 91394 2223 complete sound (by decide) (by decide) (by decide) state36 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block37 : Good 93670 95886 := @checked primes 605019 93670 2216 complete sound (by decide) (by decide) (by decide) state37 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state38 : oddCount 620670 = 95833 := @advance primes 4000 16 10 605019 15651 93617 2216 complete sound (by decide) (by decide) (by decide) state37 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block38 : Good 95886 98154 := @checked primes 620670 95886 2268 complete sound (by decide) (by decide) (by decide) state38 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state39 : oddCount 636339 = 98101 := @advance primes 4000 16 10 620670 15669 95833 2268 complete sound (by decide) (by decide) (by decide) state38 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block39 : Good 98154 100357 := @checked primes 636339 98154 2203 complete sound (by decide) (by decide) (by decide) state39 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state40 : oddCount 651939 = 100304 := @advance primes 4000 16 10 636339 15600 98101 2203 complete sound (by decide) (by decide) (by decide) state39 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block40 : Good 100357 102565 := @checked primes 651939 100357 2208 complete sound (by decide) (by decide) (by decide) state40 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state41 : oddCount 667665 = 102512 := @advance primes 4000 16 10 651939 15726 100304 2208 complete sound (by decide) (by decide) (by decide) state40 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block41 : Good 102565 104780 := @checked primes 667665 102565 2215 complete sound (by decide) (by decide) (by decide) state41 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state42 : oddCount 683330 = 104727 := @advance primes 4000 16 10 667665 15665 102512 2215 complete sound (by decide) (by decide) (by decide) state41 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block42 : Good 104780 107028 := @checked primes 683330 104780 2248 complete sound (by decide) (by decide) (by decide) state42 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state43 : oddCount 699060 = 106975 := @advance primes 4000 16 10 683330 15730 104727 2248 complete sound (by decide) (by decide) (by decide) state42 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block43 : Good 107028 109212 := @checked primes 699060 107028 2184 complete sound (by decide) (by decide) (by decide) state43 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state44 : oddCount 714734 = 109159 := @advance primes 4000 16 10 699060 15674 106975 2184 complete sound (by decide) (by decide) (by decide) state43 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block44 : Good 109212 111453 := @checked primes 714734 109212 2241 complete sound (by decide) (by decide) (by decide) state44 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state45 : oddCount 730485 = 111400 := @advance primes 4000 16 10 714734 15751 109159 2241 complete sound (by decide) (by decide) (by decide) state44 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block45 : Good 111453 113684 := @checked primes 730485 111453 2231 complete sound (by decide) (by decide) (by decide) state45 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state46 : oddCount 746178 = 113631 := @advance primes 4000 16 10 730485 15693 111400 2231 complete sound (by decide) (by decide) (by decide) state45 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block46 : Good 113684 115897 := @checked primes 746178 113684 2213 complete sound (by decide) (by decide) (by decide) state46 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state47 : oddCount 761894 = 115844 := @advance primes 4000 16 10 746178 15716 113631 2213 complete sound (by decide) (by decide) (by decide) state46 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block47 : Good 115897 118075 := @checked primes 761894 115897 2178 complete sound (by decide) (by decide) (by decide) state47 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state48 : oddCount 777596 = 118022 := @advance primes 4000 16 10 761894 15702 115844 2178 complete sound (by decide) (by decide) (by decide) state47 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block48 : Good 118075 120246 := @checked primes 777596 118075 2171 complete sound (by decide) (by decide) (by decide) state48 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state49 : oddCount 793196 = 120193 := @advance primes 4000 16 10 777596 15600 118022 2171 complete sound (by decide) (by decide) (by decide) state48 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block49 : Good 120246 122430 := @checked primes 793196 120246 2184 complete sound (by decide) (by decide) (by decide) state49 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state50 : oddCount 808884 = 122377 := @advance primes 4000 16 10 793196 15688 120193 2184 complete sound (by decide) (by decide) (by decide) state49 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block50 : Good 122430 124624 := @checked primes 808884 122430 2194 complete sound (by decide) (by decide) (by decide) state50 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state51 : oddCount 824621 = 124571 := @advance primes 4000 16 10 808884 15737 122377 2194 complete sound (by decide) (by decide) (by decide) state50 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block51 : Good 124624 126843 := @checked primes 824621 124624 2219 complete sound (by decide) (by decide) (by decide) state51 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state52 : oddCount 840275 = 126790 := @advance primes 4000 16 10 824621 15654 124571 2219 complete sound (by decide) (by decide) (by decide) state51 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block52 : Good 126843 129008 := @checked primes 840275 126843 2165 complete sound (by decide) (by decide) (by decide) state52 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state53 : oddCount 855881 = 128955 := @advance primes 4000 16 10 840275 15606 126790 2165 complete sound (by decide) (by decide) (by decide) state52 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block53 : Good 129008 131158 := @checked primes 855881 129008 2150 complete sound (by decide) (by decide) (by decide) state53 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state54 : oddCount 871511 = 131105 := @advance primes 4000 16 10 855881 15630 128955 2150 complete sound (by decide) (by decide) (by decide) state53 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block54 : Good 131158 133328 := @checked primes 871511 131158 2170 complete sound (by decide) (by decide) (by decide) state54 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state55 : oddCount 887168 = 133275 := @advance primes 4000 16 10 871511 15657 131105 2170 complete sound (by decide) (by decide) (by decide) state54 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block55 : Good 133328 135516 := @checked primes 887168 133328 2188 complete sound (by decide) (by decide) (by decide) state55 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state56 : oddCount 902880 = 135463 := @advance primes 4000 16 10 887168 15712 133275 2188 complete sound (by decide) (by decide) (by decide) state55 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block56 : Good 135516 137693 := @checked primes 902880 135516 2177 complete sound (by decide) (by decide) (by decide) state56 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state57 : oddCount 918485 = 137640 := @advance primes 4000 16 10 902880 15605 135463 2177 complete sound (by decide) (by decide) (by decide) state56 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block57 : Good 137693 139889 := @checked primes 918485 137693 2196 complete sound (by decide) (by decide) (by decide) state57 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state58 : oddCount 934115 = 139836 := @advance primes 4000 16 10 918485 15630 137640 2196 complete sound (by decide) (by decide) (by decide) state57 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block58 : Good 139889 142048 := @checked primes 934115 139889 2159 complete sound (by decide) (by decide) (by decide) state58 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state59 : oddCount 949710 = 141995 := @advance primes 4000 16 10 934115 15595 139836 2159 complete sound (by decide) (by decide) (by decide) state58 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block59 : Good 142048 144226 := @checked primes 949710 142048 2178 complete sound (by decide) (by decide) (by decide) state59 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state60 : oddCount 965364 = 144173 := @advance primes 4000 16 10 949710 15654 141995 2178 complete sound (by decide) (by decide) (by decide) state59 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block60 : Good 144226 146387 := @checked primes 965364 144226 2161 complete sound (by decide) (by decide) (by decide) state60 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state61 : oddCount 981024 = 146334 := @advance primes 4000 16 10 965364 15660 144173 2161 complete sound (by decide) (by decide) (by decide) state60 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block61 : Good 146387 148510 := @checked primes 981024 146387 2123 complete sound (by decide) (by decide) (by decide) state61 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state62 : oddCount 996669 = 148457 := @advance primes 4000 16 10 981024 15645 146334 2123 complete sound (by decide) (by decide) (by decide) state61 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block62 : Good 148510 150694 := @checked primes 996669 148510 2184 complete sound (by decide) (by decide) (by decide) state62 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state63 : oddCount 1012250 = 150641 := @advance primes 4000 16 10 996669 15581 148457 2184 complete sound (by decide) (by decide) (by decide) state62 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block63 : Good 150694 152828 := @checked primes 1012250 150694 2134 complete sound (by decide) (by decide) (by decide) state63 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state64 : oddCount 1027863 = 152775 := @advance primes 4000 16 10 1012250 15613 150641 2134 complete sound (by decide) (by decide) (by decide) state63 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block64 : Good 152828 154978 := @checked primes 1027863 152828 2150 complete sound (by decide) (by decide) (by decide) state64 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state65 : oddCount 1043540 = 154925 := @advance primes 4000 16 10 1027863 15677 152775 2150 complete sound (by decide) (by decide) (by decide) state64 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block65 : Good 154978 157127 := @checked primes 1043540 154978 2149 complete sound (by decide) (by decide) (by decide) state65 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state66 : oddCount 1059104 = 157074 := @advance primes 4000 16 10 1043540 15564 154925 2149 complete sound (by decide) (by decide) (by decide) state65 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block66 : Good 157127 159263 := @checked primes 1059104 157127 2136 complete sound (by decide) (by decide) (by decide) state66 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state67 : oddCount 1074665 = 159210 := @advance primes 4000 16 10 1059104 15561 157074 2136 complete sound (by decide) (by decide) (by decide) state66 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block67 : Good 159263 161411 := @checked primes 1074665 159263 2148 complete sound (by decide) (by decide) (by decide) state67 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state68 : oddCount 1090278 = 161358 := @advance primes 4000 16 10 1074665 15613 159210 2148 complete sound (by decide) (by decide) (by decide) state67 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block68 : Good 161411 163539 := @checked primes 1090278 161411 2128 complete sound (by decide) (by decide) (by decide) state68 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state69 : oddCount 1105910 = 163486 := @advance primes 4000 16 10 1090278 15632 161358 2128 complete sound (by decide) (by decide) (by decide) state68 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block69 : Good 163539 165653 := @checked primes 1105910 163539 2114 complete sound (by decide) (by decide) (by decide) state69 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state70 : oddCount 1121526 = 165600 := @advance primes 4000 16 10 1105910 15616 163486 2114 complete sound (by decide) (by decide) (by decide) state69 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block70 : Good 165653 167843 := @checked primes 1121526 165653 2190 complete sound (by decide) (by decide) (by decide) state70 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state71 : oddCount 1137210 = 167790 := @advance primes 4000 16 10 1121526 15684 165600 2190 complete sound (by decide) (by decide) (by decide) state70 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block71 : Good 167843 169947 := @checked primes 1137210 167843 2104 complete sound (by decide) (by decide) (by decide) state71 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state72 : oddCount 1152821 = 169894 := @advance primes 4000 16 10 1137210 15611 167790 2104 complete sound (by decide) (by decide) (by decide) state71 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block72 : Good 169947 172052 := @checked primes 1152821 169947 2105 complete sound (by decide) (by decide) (by decide) state72 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state73 : oddCount 1168431 = 171999 := @advance primes 4000 16 10 1152821 15610 169894 2105 complete sound (by decide) (by decide) (by decide) state72 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block73 : Good 172052 174180 := @checked primes 1168431 172052 2128 complete sound (by decide) (by decide) (by decide) state73 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state74 : oddCount 1184105 = 174127 := @advance primes 4000 16 10 1168431 15674 171999 2128 complete sound (by decide) (by decide) (by decide) state73 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block74 : Good 174180 176315 := @checked primes 1184105 174180 2135 complete sound (by decide) (by decide) (by decide) state74 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state75 : oddCount 1199739 = 176262 := @advance primes 4000 16 10 1184105 15634 174127 2135 complete sound (by decide) (by decide) (by decide) state74 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block75 : Good 176315 178424 := @checked primes 1199739 176315 2109 complete sound (by decide) (by decide) (by decide) state75 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state76 : oddCount 1215365 = 178371 := @advance primes 4000 16 10 1199739 15626 176262 2109 complete sound (by decide) (by decide) (by decide) state75 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block76 : Good 178424 180553 := @checked primes 1215365 178424 2129 complete sound (by decide) (by decide) (by decide) state76 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state77 : oddCount 1230935 = 180500 := @advance primes 4000 16 10 1215365 15570 178371 2129 complete sound (by decide) (by decide) (by decide) state76 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block77 : Good 180553 182656 := @checked primes 1230935 180553 2103 complete sound (by decide) (by decide) (by decide) state77 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state78 : oddCount 1246616 = 182603 := @advance primes 4000 16 10 1230935 15681 180500 2103 complete sound (by decide) (by decide) (by decide) state77 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block78 : Good 182656 184798 := @checked primes 1246616 182656 2142 complete sound (by decide) (by decide) (by decide) state78 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state79 : oddCount 1262283 = 184745 := @advance primes 4000 16 10 1246616 15667 182603 2142 complete sound (by decide) (by decide) (by decide) state78 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block79 : Good 184798 186902 := @checked primes 1262283 184798 2104 complete sound (by decide) (by decide) (by decide) state79 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state80 : oddCount 1277834 = 186849 := @advance primes 4000 16 10 1262283 15551 184745 2104 complete sound (by decide) (by decide) (by decide) state79 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block80 : Good 186902 189047 := @checked primes 1277834 186902 2145 complete sound (by decide) (by decide) (by decide) state80 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state81 : oddCount 1293483 = 188994 := @advance primes 4000 16 10 1277834 15649 186849 2145 complete sound (by decide) (by decide) (by decide) state80 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block81 : Good 189047 191147 := @checked primes 1293483 189047 2100 complete sound (by decide) (by decide) (by decide) state81 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state82 : oddCount 1309023 = 191094 := @advance primes 4000 16 10 1293483 15540 188994 2100 complete sound (by decide) (by decide) (by decide) state81 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block82 : Good 191147 193264 := @checked primes 1309023 191147 2117 complete sound (by decide) (by decide) (by decide) state82 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state83 : oddCount 1324685 = 193211 := @advance primes 4000 16 10 1309023 15662 191094 2117 complete sound (by decide) (by decide) (by decide) state82 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block83 : Good 193264 195372 := @checked primes 1324685 193264 2108 complete sound (by decide) (by decide) (by decide) state83 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state84 : oddCount 1340330 = 195319 := @advance primes 4000 16 10 1324685 15645 193211 2108 complete sound (by decide) (by decide) (by decide) state83 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block84 : Good 195372 197508 := @checked primes 1340330 195372 2136 complete sound (by decide) (by decide) (by decide) state84 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state85 : oddCount 1356009 = 197455 := @advance primes 4000 16 10 1340330 15679 195319 2136 complete sound (by decide) (by decide) (by decide) state84 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block85 : Good 197508 199610 := @checked primes 1356009 197508 2102 complete sound (by decide) (by decide) (by decide) state85 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state86 : oddCount 1371644 = 199557 := @advance primes 4000 16 10 1356009 15635 197455 2102 complete sound (by decide) (by decide) (by decide) state85 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block86 : Good 199610 201709 := @checked primes 1371644 199610 2099 complete sound (by decide) (by decide) (by decide) state86 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state87 : oddCount 1387283 = 201656 := @advance primes 4000 16 10 1371644 15639 199557 2099 complete sound (by decide) (by decide) (by decide) state86 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block87 : Good 201709 203811 := @checked primes 1387283 201709 2102 complete sound (by decide) (by decide) (by decide) state87 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state88 : oddCount 1402856 = 203758 := @advance primes 4000 16 10 1387283 15573 201656 2102 complete sound (by decide) (by decide) (by decide) state87 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block88 : Good 203811 205969 := @checked primes 1402856 203811 2158 complete sound (by decide) (by decide) (by decide) state88 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state89 : oddCount 1418534 = 205916 := @advance primes 4000 16 10 1402856 15678 203758 2158 complete sound (by decide) (by decide) (by decide) state88 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block89 : Good 205969 208055 := @checked primes 1418534 205969 2086 complete sound (by decide) (by decide) (by decide) state89 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state90 : oddCount 1434056 = 208002 := @advance primes 4000 16 10 1418534 15522 205916 2086 complete sound (by decide) (by decide) (by decide) state89 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block90 : Good 208055 210123 := @checked primes 1434056 208055 2068 complete sound (by decide) (by decide) (by decide) state90 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state91 : oddCount 1449774 = 210070 := @advance primes 4000 16 10 1434056 15718 208002 2068 complete sound (by decide) (by decide) (by decide) state90 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block91 : Good 210123 212223 := @checked primes 1449774 210123 2100 complete sound (by decide) (by decide) (by decide) state91 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state92 : oddCount 1465349 = 212170 := @advance primes 4000 16 10 1449774 15575 210070 2100 complete sound (by decide) (by decide) (by decide) state91 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block92 : Good 212223 214302 := @checked primes 1465349 212223 2079 complete sound (by decide) (by decide) (by decide) state92 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state93 : oddCount 1481016 = 214249 := @advance primes 4000 16 10 1465349 15667 212170 2079 complete sound (by decide) (by decide) (by decide) state92 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block93 : Good 214302 216406 := @checked primes 1481016 214302 2104 complete sound (by decide) (by decide) (by decide) state93 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state94 : oddCount 1496648 = 216353 := @advance primes 4000 16 10 1481016 15632 214249 2104 complete sound (by decide) (by decide) (by decide) state93 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block94 : Good 216406 218496 := @checked primes 1496648 216406 2090 complete sound (by decide) (by decide) (by decide) state94 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state95 : oddCount 1512299 = 218443 := @advance primes 4000 16 10 1496648 15651 216353 2090 complete sound (by decide) (by decide) (by decide) state94 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block95 : Good 218496 220569 := @checked primes 1512299 218496 2073 complete sound (by decide) (by decide) (by decide) state95 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state96 : oddCount 1527888 = 220516 := @advance primes 4000 16 10 1512299 15589 218443 2073 complete sound (by decide) (by decide) (by decide) state95 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block96 : Good 220569 222684 := @checked primes 1527888 220569 2115 complete sound (by decide) (by decide) (by decide) state96 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state97 : oddCount 1543599 = 222631 := @advance primes 4000 16 10 1527888 15711 220516 2115 complete sound (by decide) (by decide) (by decide) state96 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block97 : Good 222684 224793 := @checked primes 1543599 222684 2109 complete sound (by decide) (by decide) (by decide) state97 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state98 : oddCount 1559259 = 224740 := @advance primes 4000 16 10 1543599 15660 222631 2109 complete sound (by decide) (by decide) (by decide) state97 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block98 : Good 224793 226868 := @checked primes 1559259 224793 2075 complete sound (by decide) (by decide) (by decide) state98 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state99 : oddCount 1574901 = 226815 := @advance primes 4000 16 10 1559259 15642 224740 2075 complete sound (by decide) (by decide) (by decide) state98 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block99 : Good 226868 228970 := @checked primes 1574901 226868 2102 complete sound (by decide) (by decide) (by decide) state99 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state100 : oddCount 1590554 = 228917 := @advance primes 4000 16 10 1574901 15653 226815 2102 complete sound (by decide) (by decide) (by decide) state99 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block100 : Good 228970 231100 := @checked primes 1590554 228970 2130 complete sound (by decide) (by decide) (by decide) state100 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state101 : oddCount 1606046 = 231047 := @advance primes 4000 16 10 1590554 15492 228917 2130 complete sound (by decide) (by decide) (by decide) state100 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block101 : Good 231100 233184 := @checked primes 1606046 231100 2084 complete sound (by decide) (by decide) (by decide) state101 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state102 : oddCount 1621635 = 233131 := @advance primes 4000 16 10 1606046 15589 231047 2084 complete sound (by decide) (by decide) (by decide) state101 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block102 : Good 233184 235267 := @checked primes 1621635 233184 2083 complete sound (by decide) (by decide) (by decide) state102 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state103 : oddCount 1637316 = 235214 := @advance primes 4000 16 10 1621635 15681 233131 2083 complete sound (by decide) (by decide) (by decide) state102 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block103 : Good 235267 237342 := @checked primes 1637316 235267 2075 complete sound (by decide) (by decide) (by decide) state103 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state104 : oddCount 1652970 = 237289 := @advance primes 4000 16 10 1637316 15654 235214 2075 complete sound (by decide) (by decide) (by decide) state103 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block104 : Good 237342 239416 := @checked primes 1652970 237342 2074 complete sound (by decide) (by decide) (by decide) state104 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state105 : oddCount 1668599 = 239363 := @advance primes 4000 16 10 1652970 15629 237289 2074 complete sound (by decide) (by decide) (by decide) state104 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block105 : Good 239416 241490 := @checked primes 1668599 239416 2074 complete sound (by decide) (by decide) (by decide) state105 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state106 : oddCount 1684271 = 241437 := @advance primes 4000 16 10 1668599 15672 239363 2074 complete sound (by decide) (by decide) (by decide) state105 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block106 : Good 241490 243574 := @checked primes 1684271 241490 2084 complete sound (by decide) (by decide) (by decide) state106 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state107 : oddCount 1699905 = 243521 := @advance primes 4000 16 10 1684271 15634 241437 2084 complete sound (by decide) (by decide) (by decide) state106 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block107 : Good 243574 245678 := @checked primes 1699905 243574 2104 complete sound (by decide) (by decide) (by decide) state107 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state108 : oddCount 1715589 = 245625 := @advance primes 4000 16 10 1699905 15684 243521 2104 complete sound (by decide) (by decide) (by decide) state107 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block108 : Good 245678 247759 := @checked primes 1715589 245678 2081 complete sound (by decide) (by decide) (by decide) state108 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state109 : oddCount 1731168 = 247706 := @advance primes 4000 16 10 1715589 15579 245625 2081 complete sound (by decide) (by decide) (by decide) state108 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block109 : Good 247759 249785 := @checked primes 1731168 247759 2026 complete sound (by decide) (by decide) (by decide) state109 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state110 : oddCount 1746798 = 249732 := @advance primes 4000 16 10 1731168 15630 247706 2026 complete sound (by decide) (by decide) (by decide) state109 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block110 : Good 249785 251819 := @checked primes 1746798 249785 2034 complete sound (by decide) (by decide) (by decide) state110 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state111 : oddCount 1762388 = 251766 := @advance primes 4000 16 10 1746798 15590 249732 2034 complete sound (by decide) (by decide) (by decide) state110 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block111 : Good 251819 253861 := @checked primes 1762388 251819 2042 complete sound (by decide) (by decide) (by decide) state111 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state112 : oddCount 1778036 = 253808 := @advance primes 4000 16 10 1762388 15648 251766 2042 complete sound (by decide) (by decide) (by decide) state111 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block112 : Good 253861 255939 := @checked primes 1778036 253861 2078 complete sound (by decide) (by decide) (by decide) state112 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state113 : oddCount 1793660 = 255886 := @advance primes 4000 16 10 1778036 15624 253808 2078 complete sound (by decide) (by decide) (by decide) state112 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block113 : Good 255939 258044 := @checked primes 1793660 255939 2105 complete sound (by decide) (by decide) (by decide) state113 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state114 : oddCount 1809201 = 257991 := @advance primes 4000 16 10 1793660 15541 255886 2105 complete sound (by decide) (by decide) (by decide) state113 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block114 : Good 258044 260090 := @checked primes 1809201 258044 2046 complete sound (by decide) (by decide) (by decide) state114 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state115 : oddCount 1824779 = 260037 := @advance primes 4000 16 10 1809201 15578 257991 2046 complete sound (by decide) (by decide) (by decide) state114 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block115 : Good 260090 262165 := @checked primes 1824779 260090 2075 complete sound (by decide) (by decide) (by decide) state115 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state116 : oddCount 1840313 = 262112 := @advance primes 4000 16 10 1824779 15534 260037 2075 complete sound (by decide) (by decide) (by decide) state115 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block116 : Good 262165 264226 := @checked primes 1840313 262165 2061 complete sound (by decide) (by decide) (by decide) state116 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state117 : oddCount 1855971 = 264173 := @advance primes 4000 16 10 1840313 15658 262112 2061 complete sound (by decide) (by decide) (by decide) state116 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block117 : Good 264226 266315 := @checked primes 1855971 264226 2089 complete sound (by decide) (by decide) (by decide) state117 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state118 : oddCount 1871559 = 266262 := @advance primes 4000 16 10 1855971 15588 264173 2089 complete sound (by decide) (by decide) (by decide) state117 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block118 : Good 266315 268347 := @checked primes 1871559 266315 2032 complete sound (by decide) (by decide) (by decide) state118 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state119 : oddCount 1887213 = 268294 := @advance primes 4000 16 10 1871559 15654 266262 2032 complete sound (by decide) (by decide) (by decide) state118 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block119 : Good 268347 270412 := @checked primes 1887213 268347 2065 complete sound (by decide) (by decide) (by decide) state119 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state120 : oddCount 1902765 = 270359 := @advance primes 4000 16 10 1887213 15552 268294 2065 complete sound (by decide) (by decide) (by decide) state119 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block120 : Good 270412 272487 := @checked primes 1902765 270412 2075 complete sound (by decide) (by decide) (by decide) state120 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state121 : oddCount 1918433 = 272434 := @advance primes 4000 16 10 1902765 15668 270359 2075 complete sound (by decide) (by decide) (by decide) state120 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block121 : Good 272487 274546 := @checked primes 1918433 272487 2059 complete sound (by decide) (by decide) (by decide) state121 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state122 : oddCount 1934010 = 274493 := @advance primes 4000 16 10 1918433 15577 272434 2059 complete sound (by decide) (by decide) (by decide) state121 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block122 : Good 274546 276604 := @checked primes 1934010 274546 2058 complete sound (by decide) (by decide) (by decide) state122 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state123 : oddCount 1949588 = 276551 := @advance primes 4000 16 10 1934010 15578 274493 2058 complete sound (by decide) (by decide) (by decide) state122 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block123 : Good 276604 278673 := @checked primes 1949588 276604 2069 complete sound (by decide) (by decide) (by decide) state123 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state124 : oddCount 1965230 = 278620 := @advance primes 4000 16 10 1949588 15642 276551 2069 complete sound (by decide) (by decide) (by decide) state123 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block124 : Good 278673 280711 := @checked primes 1965230 278673 2038 complete sound (by decide) (by decide) (by decide) state124 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state125 : oddCount 1980768 = 280658 := @advance primes 4000 16 10 1965230 15538 278620 2038 complete sound (by decide) (by decide) (by decide) state124 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block125 : Good 280711 282737 := @checked primes 1980768 280711 2026 complete sound (by decide) (by decide) (by decide) state125 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state126 : oddCount 1996359 = 282684 := @advance primes 4000 16 10 1980768 15591 280658 2026 complete sound (by decide) (by decide) (by decide) state125 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block126 : Good 282737 284782 := @checked primes 1996359 282737 2045 complete sound (by decide) (by decide) (by decide) state126 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state127 : oddCount 2011944 = 284729 := @advance primes 4000 16 10 1996359 15585 282684 2045 complete sound (by decide) (by decide) (by decide) state126 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block127 : Good 284782 286857 := @checked primes 2011944 284782 2075 complete sound (by decide) (by decide) (by decide) state127 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state128 : oddCount 2027493 = 286804 := @advance primes 4000 16 10 2011944 15549 284729 2075 complete sound (by decide) (by decide) (by decide) state127 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block128 : Good 286857 288915 := @checked primes 2027493 286857 2058 complete sound (by decide) (by decide) (by decide) state128 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state129 : oddCount 2043144 = 288862 := @advance primes 4000 16 10 2027493 15651 286804 2058 complete sound (by decide) (by decide) (by decide) state128 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block129 : Good 288915 290950 := @checked primes 2043144 288915 2035 complete sound (by decide) (by decide) (by decide) state129 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state130 : oddCount 2058596 = 290897 := @advance primes 4000 16 10 2043144 15452 288862 2035 complete sound (by decide) (by decide) (by decide) state129 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block130 : Good 290950 292956 := @checked primes 2058596 290950 2006 complete sound (by decide) (by decide) (by decide) state130 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state131 : oddCount 2074283 = 292903 := @advance primes 4000 16 10 2058596 15687 290897 2006 complete sound (by decide) (by decide) (by decide) state130 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block131 : Good 292956 295025 := @checked primes 2074283 292956 2069 complete sound (by decide) (by decide) (by decide) state131 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state132 : oddCount 2089836 = 294972 := @advance primes 4000 16 10 2074283 15553 292903 2069 complete sound (by decide) (by decide) (by decide) state131 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block132 : Good 295025 297099 := @checked primes 2089836 295025 2074 complete sound (by decide) (by decide) (by decide) state132 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state133 : oddCount 2105481 = 297046 := @advance primes 4000 16 10 2089836 15645 294972 2074 complete sound (by decide) (by decide) (by decide) state132 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block133 : Good 297099 299129 := @checked primes 2105481 297099 2030 complete sound (by decide) (by decide) (by decide) state133 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state134 : oddCount 2121126 = 299076 := @advance primes 4000 16 10 2105481 15645 297046 2030 complete sound (by decide) (by decide) (by decide) state133 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block134 : Good 299129 301180 := @checked primes 2121126 299129 2051 complete sound (by decide) (by decide) (by decide) state134 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state135 : oddCount 2136800 = 301127 := @advance primes 4000 16 10 2121126 15674 299076 2051 complete sound (by decide) (by decide) (by decide) state134 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block135 : Good 301180 303190 := @checked primes 2136800 301180 2010 complete sound (by decide) (by decide) (by decide) state135 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state136 : oddCount 2152269 = 303137 := @advance primes 4000 16 10 2136800 15469 301127 2010 complete sound (by decide) (by decide) (by decide) state135 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block136 : Good 303190 305220 := @checked primes 2152269 303190 2030 complete sound (by decide) (by decide) (by decide) state136 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state137 : oddCount 2167989 = 305167 := @advance primes 4000 16 10 2152269 15720 303137 2030 complete sound (by decide) (by decide) (by decide) state136 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block137 : Good 305220 307250 := @checked primes 2167989 305220 2030 complete sound (by decide) (by decide) (by decide) state137 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state138 : oddCount 2183609 = 307197 := @advance primes 4000 16 10 2167989 15620 305167 2030 complete sound (by decide) (by decide) (by decide) state137 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block138 : Good 307250 309284 := @checked primes 2183609 307250 2034 complete sound (by decide) (by decide) (by decide) state138 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state139 : oddCount 2199176 = 309231 := @advance primes 4000 16 10 2183609 15567 307197 2034 complete sound (by decide) (by decide) (by decide) state138 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block139 : Good 309284 311356 := @checked primes 2199176 309284 2072 complete sound (by decide) (by decide) (by decide) state139 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state140 : oddCount 2214776 = 311303 := @advance primes 4000 16 10 2199176 15600 309231 2072 complete sound (by decide) (by decide) (by decide) state139 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block140 : Good 311356 313427 := @checked primes 2214776 311356 2071 complete sound (by decide) (by decide) (by decide) state140 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state141 : oddCount 2230386 = 313374 := @advance primes 4000 16 10 2214776 15610 311303 2071 complete sound (by decide) (by decide) (by decide) state140 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block141 : Good 313427 315482 := @checked primes 2230386 313427 2055 complete sound (by decide) (by decide) (by decide) state141 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state142 : oddCount 2245968 = 315429 := @advance primes 4000 16 10 2230386 15582 313374 2055 complete sound (by decide) (by decide) (by decide) state141 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block142 : Good 315482 317484 := @checked primes 2245968 315482 2002 complete sound (by decide) (by decide) (by decide) state142 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state143 : oddCount 2261529 = 317431 := @advance primes 4000 16 10 2245968 15561 315429 2002 complete sound (by decide) (by decide) (by decide) state142 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block143 : Good 317484 319516 := @checked primes 2261529 317484 2032 complete sound (by decide) (by decide) (by decide) state143 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state144 : oddCount 2277204 = 319463 := @advance primes 4000 16 10 2261529 15675 317431 2032 complete sound (by decide) (by decide) (by decide) state143 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block144 : Good 319516 321560 := @checked primes 2277204 319516 2044 complete sound (by decide) (by decide) (by decide) state144 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state145 : oddCount 2292786 = 321507 := @advance primes 4000 16 10 2277204 15582 319463 2044 complete sound (by decide) (by decide) (by decide) state144 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block145 : Good 321560 323592 := @checked primes 2292786 321560 2032 complete sound (by decide) (by decide) (by decide) state145 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state146 : oddCount 2308424 = 323539 := @advance primes 4000 16 10 2292786 15638 321507 2032 complete sound (by decide) (by decide) (by decide) state145 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block146 : Good 323592 325632 := @checked primes 2308424 323592 2040 complete sound (by decide) (by decide) (by decide) state146 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state147 : oddCount 2324049 = 325579 := @advance primes 4000 16 10 2308424 15625 323539 2040 complete sound (by decide) (by decide) (by decide) state146 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block147 : Good 325632 327657 := @checked primes 2324049 325632 2025 complete sound (by decide) (by decide) (by decide) state147 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state148 : oddCount 2339700 = 327604 := @advance primes 4000 16 10 2324049 15651 325579 2025 complete sound (by decide) (by decide) (by decide) state147 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block148 : Good 327657 329700 := @checked primes 2339700 327657 2043 complete sound (by decide) (by decide) (by decide) state148 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state149 : oddCount 2355246 = 329647 := @advance primes 4000 16 10 2339700 15546 327604 2043 complete sound (by decide) (by decide) (by decide) state148 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block149 : Good 329700 331747 := @checked primes 2355246 329700 2047 complete sound (by decide) (by decide) (by decide) state149 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state150 : oddCount 2370929 = 331694 := @advance primes 4000 16 10 2355246 15683 329647 2047 complete sound (by decide) (by decide) (by decide) state149 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block150 : Good 331747 333746 := @checked primes 2370929 331747 1999 complete sound (by decide) (by decide) (by decide) state150 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state151 : oddCount 2386526 = 333693 := @advance primes 4000 16 10 2370929 15597 331694 1999 complete sound (by decide) (by decide) (by decide) state150 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block151 : Good 333746 335784 := @checked primes 2386526 333746 2038 complete sound (by decide) (by decide) (by decide) state151 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state152 : oddCount 2402135 = 335731 := @advance primes 4000 16 10 2386526 15609 333693 2038 complete sound (by decide) (by decide) (by decide) state151 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block152 : Good 335784 337810 := @checked primes 2402135 335784 2026 complete sound (by decide) (by decide) (by decide) state152 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state153 : oddCount 2417855 = 337757 := @advance primes 4000 16 10 2402135 15720 335731 2026 complete sound (by decide) (by decide) (by decide) state152 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block153 : Good 337810 339859 := @checked primes 2417855 337810 2049 complete sound (by decide) (by decide) (by decide) state153 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state154 : oddCount 2433488 = 339806 := @advance primes 4000 16 10 2417855 15633 337757 2049 complete sound (by decide) (by decide) (by decide) state153 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block154 : Good 339859 341926 := @checked primes 2433488 339859 2067 complete sound (by decide) (by decide) (by decide) state154 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state155 : oddCount 2449124 = 341873 := @advance primes 4000 16 10 2433488 15636 339806 2067 complete sound (by decide) (by decide) (by decide) state154 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block155 : Good 341926 343953 := @checked primes 2449124 341926 2027 complete sound (by decide) (by decide) (by decide) state155 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state156 : oddCount 2464734 = 343900 := @advance primes 4000 16 10 2449124 15610 341873 2027 complete sound (by decide) (by decide) (by decide) state155 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block156 : Good 343953 345985 := @checked primes 2464734 343953 2032 complete sound (by decide) (by decide) (by decide) state156 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state157 : oddCount 2480414 = 345932 := @advance primes 4000 16 10 2464734 15680 343900 2032 complete sound (by decide) (by decide) (by decide) state156 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block157 : Good 345985 348059 := @checked primes 2480414 345985 2074 complete sound (by decide) (by decide) (by decide) state157 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state158 : oddCount 2495975 = 348006 := @advance primes 4000 16 10 2480414 15561 345932 2074 complete sound (by decide) (by decide) (by decide) state157 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block158 : Good 348059 350045 := @checked primes 2495975 348059 1986 complete sound (by decide) (by decide) (by decide) state158 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state159 : oddCount 2511626 = 349992 := @advance primes 4000 16 10 2495975 15651 348006 1986 complete sound (by decide) (by decide) (by decide) state158 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block159 : Good 350045 352068 := @checked primes 2511626 350045 2023 complete sound (by decide) (by decide) (by decide) state159 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state160 : oddCount 2527221 = 352015 := @advance primes 4000 16 10 2511626 15595 349992 2023 complete sound (by decide) (by decide) (by decide) state159 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block160 : Good 352068 354097 := @checked primes 2527221 352068 2029 complete sound (by decide) (by decide) (by decide) state160 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state161 : oddCount 2542838 = 354044 := @advance primes 4000 16 10 2527221 15617 352015 2029 complete sound (by decide) (by decide) (by decide) state160 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block161 : Good 354097 356099 := @checked primes 2542838 354097 2002 complete sound (by decide) (by decide) (by decide) state161 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state162 : oddCount 2558463 = 356046 := @advance primes 4000 16 10 2542838 15625 354044 2002 complete sound (by decide) (by decide) (by decide) state161 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block162 : Good 356099 358126 := @checked primes 2558463 356099 2027 complete sound (by decide) (by decide) (by decide) state162 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state163 : oddCount 2574023 = 358073 := @advance primes 4000 16 10 2558463 15560 356046 2027 complete sound (by decide) (by decide) (by decide) state162 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block163 : Good 358126 360122 := @checked primes 2574023 358126 1996 complete sound (by decide) (by decide) (by decide) state163 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state164 : oddCount 2589563 = 360069 := @advance primes 4000 16 10 2574023 15540 358073 1996 complete sound (by decide) (by decide) (by decide) state163 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block164 : Good 360122 362136 := @checked primes 2589563 360122 2014 complete sound (by decide) (by decide) (by decide) state164 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state165 : oddCount 2605134 = 362083 := @advance primes 4000 16 10 2589563 15571 360069 2014 complete sound (by decide) (by decide) (by decide) state164 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block165 : Good 362136 364159 := @checked primes 2605134 362136 2023 complete sound (by decide) (by decide) (by decide) state165 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state166 : oddCount 2620710 = 364106 := @advance primes 4000 16 10 2605134 15576 362083 2023 complete sound (by decide) (by decide) (by decide) state165 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block166 : Good 364159 366200 := @checked primes 2620710 364159 2041 complete sound (by decide) (by decide) (by decide) state166 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state167 : oddCount 2636318 = 366147 := @advance primes 4000 16 10 2620710 15608 364106 2041 complete sound (by decide) (by decide) (by decide) state166 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block167 : Good 366200 368210 := @checked primes 2636318 366200 2010 complete sound (by decide) (by decide) (by decide) state167 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state168 : oddCount 2651933 = 368157 := @advance primes 4000 16 10 2636318 15615 366147 2010 complete sound (by decide) (by decide) (by decide) state167 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block168 : Good 368210 370220 := @checked primes 2651933 368210 2010 complete sound (by decide) (by decide) (by decide) state168 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state169 : oddCount 2667513 = 370167 := @advance primes 4000 16 10 2651933 15580 368157 2010 complete sound (by decide) (by decide) (by decide) state168 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block169 : Good 370220 372219 := @checked primes 2667513 370220 1999 complete sound (by decide) (by decide) (by decide) state169 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state170 : oddCount 2683088 = 372166 := @advance primes 4000 16 10 2667513 15575 370167 1999 complete sound (by decide) (by decide) (by decide) state169 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block170 : Good 372219 374241 := @checked primes 2683088 372219 2022 complete sound (by decide) (by decide) (by decide) state170 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state171 : oddCount 2698698 = 374188 := @advance primes 4000 16 10 2683088 15610 372166 2022 complete sound (by decide) (by decide) (by decide) state170 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block171 : Good 374241 376253 := @checked primes 2698698 374241 2012 complete sound (by decide) (by decide) (by decide) state171 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state172 : oddCount 2714325 = 376200 := @advance primes 4000 16 10 2698698 15627 374188 2012 complete sound (by decide) (by decide) (by decide) state171 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block172 : Good 376253 378279 := @checked primes 2714325 376253 2026 complete sound (by decide) (by decide) (by decide) state172 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state173 : oddCount 2729969 = 378226 := @advance primes 4000 16 10 2714325 15644 376200 2026 complete sound (by decide) (by decide) (by decide) state172 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block173 : Good 378279 380264 := @checked primes 2729969 378279 1985 complete sound (by decide) (by decide) (by decide) state173 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state174 : oddCount 2745570 = 380211 := @advance primes 4000 16 10 2729969 15601 378226 1985 complete sound (by decide) (by decide) (by decide) state173 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block174 : Good 380264 382263 := @checked primes 2745570 380264 1999 complete sound (by decide) (by decide) (by decide) state174 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state175 : oddCount 2761145 = 382210 := @advance primes 4000 16 10 2745570 15575 380211 1999 complete sound (by decide) (by decide) (by decide) state174 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block175 : Good 382263 384250 := @checked primes 2761145 382263 1987 complete sound (by decide) (by decide) (by decide) state175 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state176 : oddCount 2776698 = 384197 := @advance primes 4000 16 10 2761145 15553 382210 1987 complete sound (by decide) (by decide) (by decide) state175 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block176 : Good 384250 386263 := @checked primes 2776698 384250 2013 complete sound (by decide) (by decide) (by decide) state176 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state177 : oddCount 2792316 = 386210 := @advance primes 4000 16 10 2776698 15618 384197 2013 complete sound (by decide) (by decide) (by decide) state176 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block177 : Good 386263 388257 := @checked primes 2792316 386263 1994 complete sound (by decide) (by decide) (by decide) state177 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state178 : oddCount 2807873 = 388204 := @advance primes 4000 16 10 2792316 15557 386210 1994 complete sound (by decide) (by decide) (by decide) state177 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block178 : Good 388257 390239 := @checked primes 2807873 388257 1982 complete sound (by decide) (by decide) (by decide) state178 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state179 : oddCount 2823510 = 390186 := @advance primes 4000 16 10 2807873 15637 388204 1982 complete sound (by decide) (by decide) (by decide) state178 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block179 : Good 390239 392231 := @checked primes 2823510 390239 1992 complete sound (by decide) (by decide) (by decide) state179 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state180 : oddCount 2839074 = 392178 := @advance primes 4000 16 10 2823510 15564 390186 1992 complete sound (by decide) (by decide) (by decide) state179 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block180 : Good 392231 394246 := @checked primes 2839074 392231 2015 complete sound (by decide) (by decide) (by decide) state180 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state181 : oddCount 2854640 = 394193 := @advance primes 4000 16 10 2839074 15566 392178 2015 complete sound (by decide) (by decide) (by decide) state180 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block181 : Good 394246 396255 := @checked primes 2854640 394246 2009 complete sound (by decide) (by decide) (by decide) state181 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state182 : oddCount 2870216 = 396202 := @advance primes 4000 16 10 2854640 15576 394193 2009 complete sound (by decide) (by decide) (by decide) state181 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block182 : Good 396255 398250 := @checked primes 2870216 396255 1995 complete sound (by decide) (by decide) (by decide) state182 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state183 : oddCount 2885883 = 398197 := @advance primes 4000 16 10 2870216 15667 396202 1995 complete sound (by decide) (by decide) (by decide) state182 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block183 : Good 398250 400236 := @checked primes 2885883 398250 1986 complete sound (by decide) (by decide) (by decide) state183 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state184 : oddCount 2901560 = 400183 := @advance primes 4000 16 10 2885883 15677 398197 1986 complete sound (by decide) (by decide) (by decide) state183 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block184 : Good 400236 402242 := @checked primes 2901560 400236 2006 complete sound (by decide) (by decide) (by decide) state184 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state185 : oddCount 2917164 = 402189 := @advance primes 4000 16 10 2901560 15604 400183 2006 complete sound (by decide) (by decide) (by decide) state184 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block185 : Good 402242 404232 := @checked primes 2917164 402242 1990 complete sound (by decide) (by decide) (by decide) state185 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state186 : oddCount 2932766 = 404179 := @advance primes 4000 16 10 2917164 15602 402189 1990 complete sound (by decide) (by decide) (by decide) state185 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block186 : Good 404232 406271 := @checked primes 2932766 404232 2039 complete sound (by decide) (by decide) (by decide) state186 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state187 : oddCount 2948349 = 406218 := @advance primes 4000 16 10 2932766 15583 404179 2039 complete sound (by decide) (by decide) (by decide) state186 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block187 : Good 406271 408308 := @checked primes 2948349 406271 2037 complete sound (by decide) (by decide) (by decide) state187 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state188 : oddCount 2963874 = 408255 := @advance primes 4000 16 10 2948349 15525 406218 2037 complete sound (by decide) (by decide) (by decide) state187 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block188 : Good 408308 410290 := @checked primes 2963874 408308 1982 complete sound (by decide) (by decide) (by decide) state188 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state189 : oddCount 2979444 = 410237 := @advance primes 4000 16 10 2963874 15570 408255 1982 complete sound (by decide) (by decide) (by decide) state188 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block189 : Good 410290 412280 := @checked primes 2979444 410290 1990 complete sound (by decide) (by decide) (by decide) state189 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state190 : oddCount 2995088 = 412227 := @advance primes 4000 16 10 2979444 15644 410237 1990 complete sound (by decide) (by decide) (by decide) state189 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block190 : Good 412280 414291 := @checked primes 2995088 412280 2011 complete sound (by decide) (by decide) (by decide) state190 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state191 : oddCount 3010758 = 414238 := @advance primes 4000 16 10 2995088 15670 412227 2011 complete sound (by decide) (by decide) (by decide) state190 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block191 : Good 414291 416281 := @checked primes 3010758 414291 1990 complete sound (by decide) (by decide) (by decide) state191 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state192 : oddCount 3026343 = 416228 := @advance primes 4000 16 10 3010758 15585 414238 1990 complete sound (by decide) (by decide) (by decide) state191 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block192 : Good 416281 418250 := @checked primes 3026343 416281 1969 complete sound (by decide) (by decide) (by decide) state192 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state193 : oddCount 3041823 = 418197 := @advance primes 4000 16 10 3026343 15480 416228 1969 complete sound (by decide) (by decide) (by decide) state192 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block193 : Good 418250 420260 := @checked primes 3041823 418250 2010 complete sound (by decide) (by decide) (by decide) state193 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state194 : oddCount 3057453 = 420207 := @advance primes 4000 16 10 3041823 15630 418197 2010 complete sound (by decide) (by decide) (by decide) state193 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block194 : Good 420260 422239 := @checked primes 3057453 420260 1979 complete sound (by decide) (by decide) (by decide) state194 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state195 : oddCount 3072990 = 422186 := @advance primes 4000 16 10 3057453 15537 420207 1979 complete sound (by decide) (by decide) (by decide) state194 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block195 : Good 422239 424253 := @checked primes 3072990 422239 2014 complete sound (by decide) (by decide) (by decide) state195 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state196 : oddCount 3088604 = 424200 := @advance primes 4000 16 10 3072990 15614 422186 2014 complete sound (by decide) (by decide) (by decide) state195 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block196 : Good 424253 426241 := @checked primes 3088604 424253 1988 complete sound (by decide) (by decide) (by decide) state196 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state197 : oddCount 3104270 = 426188 := @advance primes 4000 16 10 3088604 15666 424200 1988 complete sound (by decide) (by decide) (by decide) state196 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block197 : Good 426241 428220 := @checked primes 3104270 426241 1979 complete sound (by decide) (by decide) (by decide) state197 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state198 : oddCount 3119906 = 428167 := @advance primes 4000 16 10 3104270 15636 426188 1979 complete sound (by decide) (by decide) (by decide) state197 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block198 : Good 428220 430234 := @checked primes 3119906 428220 2014 complete sound (by decide) (by decide) (by decide) state198 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state199 : oddCount 3135524 = 430181 := @advance primes 4000 16 10 3119906 15618 428167 2014 complete sound (by decide) (by decide) (by decide) state198 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block199 : Good 430234 432281 := @checked primes 3135524 430234 2047 complete sound (by decide) (by decide) (by decide) state199 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state200 : oddCount 3151169 = 432228 := @advance primes 4000 16 10 3135524 15645 430181 2047 complete sound (by decide) (by decide) (by decide) state199 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block200 : Good 432281 434278 := @checked primes 3151169 432281 1997 complete sound (by decide) (by decide) (by decide) state200 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state201 : oddCount 3166694 = 434225 := @advance primes 4000 16 10 3151169 15525 432228 1997 complete sound (by decide) (by decide) (by decide) state200 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block201 : Good 434278 436238 := @checked primes 3166694 434278 1960 complete sound (by decide) (by decide) (by decide) state201 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state202 : oddCount 3182331 = 436185 := @advance primes 4000 16 10 3166694 15637 434225 1960 complete sound (by decide) (by decide) (by decide) state201 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block202 : Good 436238 438186 := @checked primes 3182331 436238 1948 complete sound (by decide) (by decide) (by decide) state202 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state203 : oddCount 3197909 = 438133 := @advance primes 4000 16 10 3182331 15578 436185 1948 complete sound (by decide) (by decide) (by decide) state202 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block203 : Good 438186 440176 := @checked primes 3197909 438186 1990 complete sound (by decide) (by decide) (by decide) state203 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state204 : oddCount 3213434 = 440123 := @advance primes 4000 16 10 3197909 15525 438133 1990 complete sound (by decide) (by decide) (by decide) state203 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block204 : Good 440176 442146 := @checked primes 3213434 440176 1970 complete sound (by decide) (by decide) (by decide) state204 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state205 : oddCount 3229034 = 442093 := @advance primes 4000 16 10 3213434 15600 440123 1970 complete sound (by decide) (by decide) (by decide) state204 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block205 : Good 442146 444126 := @checked primes 3229034 442146 1980 complete sound (by decide) (by decide) (by decide) state205 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state206 : oddCount 3244694 = 444073 := @advance primes 4000 16 10 3229034 15660 442093 1980 complete sound (by decide) (by decide) (by decide) state205 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block206 : Good 444126 446127 := @checked primes 3244694 444126 2001 complete sound (by decide) (by decide) (by decide) state206 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state207 : oddCount 3260255 = 446074 := @advance primes 4000 16 10 3244694 15561 444073 2001 complete sound (by decide) (by decide) (by decide) state206 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block207 : Good 446127 448111 := @checked primes 3260255 446127 1984 complete sound (by decide) (by decide) (by decide) state207 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state208 : oddCount 3275921 = 448058 := @advance primes 4000 16 10 3260255 15666 446074 1984 complete sound (by decide) (by decide) (by decide) state207 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block208 : Good 448111 450136 := @checked primes 3275921 448111 2025 complete sound (by decide) (by decide) (by decide) state208 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state209 : oddCount 3291561 = 450083 := @advance primes 4000 16 10 3275921 15640 448058 2025 complete sound (by decide) (by decide) (by decide) state208 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block209 : Good 450136 452142 := @checked primes 3291561 450136 2006 complete sound (by decide) (by decide) (by decide) state209 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state210 : oddCount 3307170 = 452089 := @advance primes 4000 16 10 3291561 15609 450083 2006 complete sound (by decide) (by decide) (by decide) state209 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block210 : Good 452142 454113 := @checked primes 3307170 452142 1971 complete sound (by decide) (by decide) (by decide) state210 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state211 : oddCount 3322788 = 454060 := @advance primes 4000 16 10 3307170 15618 452089 1971 complete sound (by decide) (by decide) (by decide) state210 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block211 : Good 454113 456073 := @checked primes 3322788 454113 1960 complete sound (by decide) (by decide) (by decide) state211 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state212 : oddCount 3338364 = 456020 := @advance primes 4000 16 10 3322788 15576 454060 1960 complete sound (by decide) (by decide) (by decide) state211 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block212 : Good 456073 458064 := @checked primes 3338364 456073 1991 complete sound (by decide) (by decide) (by decide) state212 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state213 : oddCount 3353958 = 458011 := @advance primes 4000 16 10 3338364 15594 456020 1991 complete sound (by decide) (by decide) (by decide) state212 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block213 : Good 458064 460056 := @checked primes 3353958 458064 1992 complete sound (by decide) (by decide) (by decide) state213 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state214 : oddCount 3369479 = 460003 := @advance primes 4000 16 10 3353958 15521 458011 1992 complete sound (by decide) (by decide) (by decide) state213 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block214 : Good 460056 462051 := @checked primes 3369479 460056 1995 complete sound (by decide) (by decide) (by decide) state214 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state215 : oddCount 3385080 = 461998 := @advance primes 4000 16 10 3369479 15601 460003 1995 complete sound (by decide) (by decide) (by decide) state214 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block215 : Good 462051 464014 := @checked primes 3385080 462051 1963 complete sound (by decide) (by decide) (by decide) state215 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state216 : oddCount 3400761 = 463961 := @advance primes 4000 16 10 3385080 15681 461998 1963 complete sound (by decide) (by decide) (by decide) state215 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block216 : Good 464014 466018 := @checked primes 3400761 464014 2004 complete sound (by decide) (by decide) (by decide) state216 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state217 : oddCount 3416369 = 465965 := @advance primes 4000 16 10 3400761 15608 463961 2004 complete sound (by decide) (by decide) (by decide) state216 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block217 : Good 466018 468031 := @checked primes 3416369 466018 2013 complete sound (by decide) (by decide) (by decide) state217 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state218 : oddCount 3431945 = 467978 := @advance primes 4000 16 10 3416369 15576 465965 2013 complete sound (by decide) (by decide) (by decide) state217 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block218 : Good 468031 470036 := @checked primes 3431945 468031 2005 complete sound (by decide) (by decide) (by decide) state218 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state219 : oddCount 3447600 = 469983 := @advance primes 4000 16 10 3431945 15655 467978 2005 complete sound (by decide) (by decide) (by decide) state218 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block219 : Good 470036 471993 := @checked primes 3447600 470036 1957 complete sound (by decide) (by decide) (by decide) state219 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state220 : oddCount 3463088 = 471940 := @advance primes 4000 16 10 3447600 15488 469983 1957 complete sound (by decide) (by decide) (by decide) state219 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block220 : Good 471993 473990 := @checked primes 3463088 471993 1997 complete sound (by decide) (by decide) (by decide) state220 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state221 : oddCount 3478566 = 473937 := @advance primes 4000 16 10 3463088 15478 471940 1997 complete sound (by decide) (by decide) (by decide) state220 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block221 : Good 473990 475954 := @checked primes 3478566 473990 1964 complete sound (by decide) (by decide) (by decide) state221 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state222 : oddCount 3494178 = 475901 := @advance primes 4000 16 10 3478566 15612 473937 1964 complete sound (by decide) (by decide) (by decide) state221 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block222 : Good 475954 477935 := @checked primes 3494178 475954 1981 complete sound (by decide) (by decide) (by decide) state222 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state223 : oddCount 3509793 = 477882 := @advance primes 4000 16 10 3494178 15615 475901 1981 complete sound (by decide) (by decide) (by decide) state222 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block223 : Good 477935 479963 := @checked primes 3509793 477935 2028 complete sound (by decide) (by decide) (by decide) state223 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state224 : oddCount 3525408 = 479910 := @advance primes 4000 16 10 3509793 15615 477882 2028 complete sound (by decide) (by decide) (by decide) state223 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block224 : Good 479963 481921 := @checked primes 3525408 479963 1958 complete sound (by decide) (by decide) (by decide) state224 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state225 : oddCount 3541005 = 481868 := @advance primes 4000 16 10 3525408 15597 479910 1958 complete sound (by decide) (by decide) (by decide) state224 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block225 : Good 481921 483929 := @checked primes 3541005 481921 2008 complete sound (by decide) (by decide) (by decide) state225 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state226 : oddCount 3556659 = 483876 := @advance primes 4000 16 10 3541005 15654 481868 2008 complete sound (by decide) (by decide) (by decide) state225 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block226 : Good 483929 485867 := @checked primes 3556659 483929 1938 complete sound (by decide) (by decide) (by decide) state226 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state227 : oddCount 3572216 = 485814 := @advance primes 4000 16 10 3556659 15557 483876 1938 complete sound (by decide) (by decide) (by decide) state226 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block227 : Good 485867 487819 := @checked primes 3572216 485867 1952 complete sound (by decide) (by decide) (by decide) state227 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state228 : oddCount 3587598 = 487766 := @advance primes 4000 16 10 3572216 15382 485814 1952 complete sound (by decide) (by decide) (by decide) state227 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block228 : Good 487819 489777 := @checked primes 3587598 487819 1958 complete sound (by decide) (by decide) (by decide) state228 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state229 : oddCount 3603221 = 489724 := @advance primes 4000 16 10 3587598 15623 487766 1958 complete sound (by decide) (by decide) (by decide) state228 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block229 : Good 489777 491745 := @checked primes 3603221 489777 1968 complete sound (by decide) (by decide) (by decide) state229 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state230 : oddCount 3618776 = 491692 := @advance primes 4000 16 10 3603221 15555 489724 1968 complete sound (by decide) (by decide) (by decide) state229 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block230 : Good 491745 493722 := @checked primes 3618776 491745 1977 complete sound (by decide) (by decide) (by decide) state230 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state231 : oddCount 3634281 = 493669 := @advance primes 4000 16 10 3618776 15505 491692 1977 complete sound (by decide) (by decide) (by decide) state230 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block231 : Good 493722 495693 := @checked primes 3634281 493722 1971 complete sound (by decide) (by decide) (by decide) state231 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state232 : oddCount 3649764 = 495640 := @advance primes 4000 16 10 3634281 15483 493669 1971 complete sound (by decide) (by decide) (by decide) state231 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block232 : Good 495693 497648 := @checked primes 3649764 495693 1955 complete sound (by decide) (by decide) (by decide) state232 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state233 : oddCount 3665313 = 497595 := @advance primes 4000 16 10 3649764 15549 495640 1955 complete sound (by decide) (by decide) (by decide) state232 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block233 : Good 497648 499606 := @checked primes 3665313 497648 1958 complete sound (by decide) (by decide) (by decide) state233 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state234 : oddCount 3680849 = 499553 := @advance primes 4000 16 10 3665313 15536 497595 1958 complete sound (by decide) (by decide) (by decide) state233 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block234 : Good 499606 501561 := @checked primes 3680849 499606 1955 complete sound (by decide) (by decide) (by decide) state234 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state235 : oddCount 3696380 = 501508 := @advance primes 4000 16 10 3680849 15531 499553 1955 complete sound (by decide) (by decide) (by decide) state234 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block235 : Good 501561 503520 := @checked primes 3696380 501561 1959 complete sound (by decide) (by decide) (by decide) state235 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state236 : oddCount 3711936 = 503467 := @advance primes 4000 16 10 3696380 15556 501508 1959 complete sound (by decide) (by decide) (by decide) state235 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block236 : Good 503520 505509 := @checked primes 3711936 503520 1989 complete sound (by decide) (by decide) (by decide) state236 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state237 : oddCount 3727536 = 505456 := @advance primes 4000 16 10 3711936 15600 503467 1989 complete sound (by decide) (by decide) (by decide) state236 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block237 : Good 505509 507470 := @checked primes 3727536 505509 1961 complete sound (by decide) (by decide) (by decide) state237 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state238 : oddCount 3743186 = 507417 := @advance primes 4000 16 10 3727536 15650 505456 1961 complete sound (by decide) (by decide) (by decide) state237 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block238 : Good 507470 509412 := @checked primes 3743186 507470 1942 complete sound (by decide) (by decide) (by decide) state238 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state239 : oddCount 3758715 = 509359 := @advance primes 4000 16 10 3743186 15529 507417 1942 complete sound (by decide) (by decide) (by decide) state238 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block239 : Good 509412 511380 := @checked primes 3758715 509412 1968 complete sound (by decide) (by decide) (by decide) state239 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state240 : oddCount 3774294 = 511327 := @advance primes 4000 16 10 3758715 15579 509359 1968 complete sound (by decide) (by decide) (by decide) state239 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block240 : Good 511380 513327 := @checked primes 3774294 511380 1947 complete sound (by decide) (by decide) (by decide) state240 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state241 : oddCount 3789885 = 513274 := @advance primes 4000 16 10 3774294 15591 511327 1947 complete sound (by decide) (by decide) (by decide) state240 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block241 : Good 513327 515336 := @checked primes 3789885 513327 2009 complete sound (by decide) (by decide) (by decide) state241 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state242 : oddCount 3805473 = 515283 := @advance primes 4000 16 10 3789885 15588 513274 2009 complete sound (by decide) (by decide) (by decide) state241 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block242 : Good 515336 517283 := @checked primes 3805473 515336 1947 complete sound (by decide) (by decide) (by decide) state242 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state243 : oddCount 3821055 = 517230 := @advance primes 4000 16 10 3805473 15582 515283 1947 complete sound (by decide) (by decide) (by decide) state242 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block243 : Good 517283 519266 := @checked primes 3821055 517283 1983 complete sound (by decide) (by decide) (by decide) state243 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state244 : oddCount 3836639 = 519213 := @advance primes 4000 16 10 3821055 15584 517230 1983 complete sound (by decide) (by decide) (by decide) state243 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block244 : Good 519266 521228 := @checked primes 3836639 519266 1962 complete sound (by decide) (by decide) (by decide) state244 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state245 : oddCount 3852165 = 521175 := @advance primes 4000 16 10 3836639 15526 519213 1962 complete sound (by decide) (by decide) (by decide) state244 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block245 : Good 521228 523180 := @checked primes 3852165 521228 1952 complete sound (by decide) (by decide) (by decide) state245 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state246 : oddCount 3867690 = 523127 := @advance primes 4000 16 10 3852165 15525 521175 1952 complete sound (by decide) (by decide) (by decide) state245 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block246 : Good 523180 525115 := @checked primes 3867690 523180 1935 complete sound (by decide) (by decide) (by decide) state246 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state247 : oddCount 3883251 = 525062 := @advance primes 4000 16 10 3867690 15561 523127 1935 complete sound (by decide) (by decide) (by decide) state246 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block247 : Good 525115 527060 := @checked primes 3883251 525115 1945 complete sound (by decide) (by decide) (by decide) state247 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state248 : oddCount 3898841 = 527007 := @advance primes 4000 16 10 3883251 15590 525062 1945 complete sound (by decide) (by decide) (by decide) state247 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block248 : Good 527060 529023 := @checked primes 3898841 527060 1963 complete sound (by decide) (by decide) (by decide) state248 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state249 : oddCount 3914420 = 528970 := @advance primes 4000 16 10 3898841 15579 527007 1963 complete sound (by decide) (by decide) (by decide) state248 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block249 : Good 529023 531021 := @checked primes 3914420 529023 1998 complete sound (by decide) (by decide) (by decide) state249 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state250 : oddCount 3930053 = 530968 := @advance primes 4000 16 10 3914420 15633 528970 1998 complete sound (by decide) (by decide) (by decide) state249 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block250 : Good 531021 533016 := @checked primes 3930053 531021 1995 complete sound (by decide) (by decide) (by decide) state250 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state251 : oddCount 3945680 = 532963 := @advance primes 4000 16 10 3930053 15627 530968 1995 complete sound (by decide) (by decide) (by decide) state250 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block251 : Good 533016 534967 := @checked primes 3945680 533016 1951 complete sound (by decide) (by decide) (by decide) state251 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state252 : oddCount 3961284 = 534914 := @advance primes 4000 16 10 3945680 15604 532963 1951 complete sound (by decide) (by decide) (by decide) state251 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block252 : Good 534967 536924 := @checked primes 3961284 534967 1957 complete sound (by decide) (by decide) (by decide) state252 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state253 : oddCount 3976764 = 536871 := @advance primes 4000 16 10 3961284 15480 534914 1957 complete sound (by decide) (by decide) (by decide) state252 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block253 : Good 536924 538884 := @checked primes 3976764 536924 1960 complete sound (by decide) (by decide) (by decide) state253 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state254 : oddCount 3992361 = 538831 := @advance primes 4000 16 10 3976764 15597 536871 1960 complete sound (by decide) (by decide) (by decide) state253 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block254 : Good 538884 540819 := @checked primes 3992361 538884 1935 complete sound (by decide) (by decide) (by decide) state254 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state255 : oddCount 4007904 = 540766 := @advance primes 4000 16 10 3992361 15543 538831 1935 complete sound (by decide) (by decide) (by decide) state254 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block255 : Good 540819 542761 := @checked primes 4007904 540819 1942 complete sound (by decide) (by decide) (by decide) state255 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state256 : oddCount 4023384 = 542708 := @advance primes 4000 16 10 4007904 15480 540766 1942 complete sound (by decide) (by decide) (by decide) state255 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block256 : Good 542761 544722 := @checked primes 4023384 542761 1961 complete sound (by decide) (by decide) (by decide) state256 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state257 : oddCount 4039001 = 544669 := @advance primes 4000 16 10 4023384 15617 542708 1961 complete sound (by decide) (by decide) (by decide) state256 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block257 : Good 544722 546640 := @checked primes 4039001 544722 1918 complete sound (by decide) (by decide) (by decide) state257 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state258 : oddCount 4054581 = 546587 := @advance primes 4000 16 10 4039001 15580 544669 1918 complete sound (by decide) (by decide) (by decide) state257 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block258 : Good 546640 548603 := @checked primes 4054581 546640 1963 complete sound (by decide) (by decide) (by decide) state258 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state259 : oddCount 4070175 = 548550 := @advance primes 4000 16 10 4054581 15594 546587 1963 complete sound (by decide) (by decide) (by decide) state258 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block259 : Good 548603 550576 := @checked primes 4070175 548603 1973 complete sound (by decide) (by decide) (by decide) state259 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state260 : oddCount 4085781 = 550523 := @advance primes 4000 16 10 4070175 15606 548550 1973 complete sound (by decide) (by decide) (by decide) state259 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block260 : Good 550576 552536 := @checked primes 4085781 550576 1960 complete sound (by decide) (by decide) (by decide) state260 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state261 : oddCount 4101354 = 552483 := @advance primes 4000 16 10 4085781 15573 550523 1960 complete sound (by decide) (by decide) (by decide) state260 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block261 : Good 552536 554515 := @checked primes 4101354 552536 1979 complete sound (by decide) (by decide) (by decide) state261 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state262 : oddCount 4116923 = 554462 := @advance primes 4000 16 10 4101354 15569 552483 1979 complete sound (by decide) (by decide) (by decide) state261 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block262 : Good 554515 556449 := @checked primes 4116923 554515 1934 complete sound (by decide) (by decide) (by decide) state262 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state263 : oddCount 4132499 = 556396 := @advance primes 4000 16 10 4116923 15576 554462 1934 complete sound (by decide) (by decide) (by decide) state262 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block263 : Good 556449 558416 := @checked primes 4132499 556449 1967 complete sound (by decide) (by decide) (by decide) state263 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state264 : oddCount 4148090 = 558363 := @advance primes 4000 16 10 4132499 15591 556396 1967 complete sound (by decide) (by decide) (by decide) state263 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block264 : Good 558416 560375 := @checked primes 4148090 558416 1959 complete sound (by decide) (by decide) (by decide) state264 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state265 : oddCount 4163700 = 560322 := @advance primes 4000 16 10 4148090 15610 558363 1959 complete sound (by decide) (by decide) (by decide) state264 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block265 : Good 560375 562348 := @checked primes 4163700 560375 1973 complete sound (by decide) (by decide) (by decide) state265 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state266 : oddCount 4179284 = 562295 := @advance primes 4000 16 10 4163700 15584 560322 1973 complete sound (by decide) (by decide) (by decide) state265 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block266 : Good 562348 564290 := @checked primes 4179284 562348 1942 complete sound (by decide) (by decide) (by decide) state266 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state267 : oddCount 4194890 = 564237 := @advance primes 4000 16 10 4179284 15606 562295 1942 complete sound (by decide) (by decide) (by decide) state266 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block267 : Good 564290 566246 := @checked primes 4194890 564290 1956 complete sound (by decide) (by decide) (by decide) state267 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state268 : oddCount 4210476 = 566193 := @advance primes 4000 16 10 4194890 15586 564237 1956 complete sound (by decide) (by decide) (by decide) state267 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block268 : Good 566246 568153 := @checked primes 4210476 566246 1907 complete sound (by decide) (by decide) (by decide) state268 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state269 : oddCount 4226070 = 568100 := @advance primes 4000 16 10 4210476 15594 566193 1907 complete sound (by decide) (by decide) (by decide) state268 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block269 : Good 568153 570123 := @checked primes 4226070 568153 1970 complete sound (by decide) (by decide) (by decide) state269 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state270 : oddCount 4241718 = 570070 := @advance primes 4000 16 10 4226070 15648 568100 1970 complete sound (by decide) (by decide) (by decide) state269 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block270 : Good 570123 572095 := @checked primes 4241718 570123 1972 complete sound (by decide) (by decide) (by decide) state270 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state271 : oddCount 4257231 = 572042 := @advance primes 4000 16 10 4241718 15513 570070 1972 complete sound (by decide) (by decide) (by decide) state270 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block271 : Good 572095 574066 := @checked primes 4257231 572095 1971 complete sound (by decide) (by decide) (by decide) state271 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state272 : oddCount 4272818 = 574013 := @advance primes 4000 16 10 4257231 15587 572042 1971 complete sound (by decide) (by decide) (by decide) state271 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block272 : Good 574066 576046 := @checked primes 4272818 574066 1980 complete sound (by decide) (by decide) (by decide) state272 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state273 : oddCount 4288403 = 575993 := @advance primes 4000 16 10 4272818 15585 574013 1980 complete sound (by decide) (by decide) (by decide) state272 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block273 : Good 576046 577998 := @checked primes 4288403 576046 1952 complete sound (by decide) (by decide) (by decide) state273 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state274 : oddCount 4304004 = 577945 := @advance primes 4000 16 10 4288403 15601 575993 1952 complete sound (by decide) (by decide) (by decide) state273 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block274 : Good 577998 579962 := @checked primes 4304004 577998 1964 complete sound (by decide) (by decide) (by decide) state274 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state275 : oddCount 4319609 = 579909 := @advance primes 4000 16 10 4304004 15605 577945 1964 complete sound (by decide) (by decide) (by decide) state274 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block275 : Good 579962 581918 := @checked primes 4319609 579962 1956 complete sound (by decide) (by decide) (by decide) state275 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state276 : oddCount 4335198 = 581865 := @advance primes 4000 16 10 4319609 15589 579909 1956 complete sound (by decide) (by decide) (by decide) state275 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block276 : Good 581918 583865 := @checked primes 4335198 581918 1947 complete sound (by decide) (by decide) (by decide) state276 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state277 : oddCount 4350764 = 583812 := @advance primes 4000 16 10 4335198 15566 581865 1947 complete sound (by decide) (by decide) (by decide) state276 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block277 : Good 583865 585842 := @checked primes 4350764 583865 1977 complete sound (by decide) (by decide) (by decide) state277 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state278 : oddCount 4366326 = 585789 := @advance primes 4000 16 10 4350764 15562 583812 1977 complete sound (by decide) (by decide) (by decide) state277 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block278 : Good 585842 587792 := @checked primes 4366326 585842 1950 complete sound (by decide) (by decide) (by decide) state278 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state279 : oddCount 4381920 = 587739 := @advance primes 4000 16 10 4366326 15594 585789 1950 complete sound (by decide) (by decide) (by decide) state278 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block279 : Good 587792 589746 := @checked primes 4381920 587792 1954 complete sound (by decide) (by decide) (by decide) state279 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state280 : oddCount 4397499 = 589693 := @advance primes 4000 16 10 4381920 15579 587739 1954 complete sound (by decide) (by decide) (by decide) state279 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block280 : Good 589746 591693 := @checked primes 4397499 589746 1947 complete sound (by decide) (by decide) (by decide) state280 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state281 : oddCount 4413131 = 591640 := @advance primes 4000 16 10 4397499 15632 589693 1947 complete sound (by decide) (by decide) (by decide) state280 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block281 : Good 591693 593607 := @checked primes 4413131 591693 1914 complete sound (by decide) (by decide) (by decide) state281 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state282 : oddCount 4428608 = 593554 := @advance primes 4000 16 10 4413131 15477 591640 1914 complete sound (by decide) (by decide) (by decide) state281 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block282 : Good 593607 595538 := @checked primes 4428608 593607 1931 complete sound (by decide) (by decide) (by decide) state282 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state283 : oddCount 4444098 = 595485 := @advance primes 4000 16 10 4428608 15490 593554 1931 complete sound (by decide) (by decide) (by decide) state282 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block283 : Good 595538 597479 := @checked primes 4444098 595538 1941 complete sound (by decide) (by decide) (by decide) state283 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state284 : oddCount 4459659 = 597426 := @advance primes 4000 16 10 4444098 15561 595485 1941 complete sound (by decide) (by decide) (by decide) state283 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block284 : Good 597479 599443 := @checked primes 4459659 597479 1964 complete sound (by decide) (by decide) (by decide) state284 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state285 : oddCount 4475303 = 599390 := @advance primes 4000 16 10 4459659 15644 597426 1964 complete sound (by decide) (by decide) (by decide) state284 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block285 : Good 599443 601375 := @checked primes 4475303 599443 1932 complete sound (by decide) (by decide) (by decide) state285 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state286 : oddCount 4490939 = 601322 := @advance primes 4000 16 10 4475303 15636 599390 1932 complete sound (by decide) (by decide) (by decide) state285 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block286 : Good 601375 603303 := @checked primes 4490939 601375 1928 complete sound (by decide) (by decide) (by decide) state286 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state287 : oddCount 4506471 = 603250 := @advance primes 4000 16 10 4490939 15532 601322 1928 complete sound (by decide) (by decide) (by decide) state286 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block287 : Good 603303 605237 := @checked primes 4506471 603303 1934 complete sound (by decide) (by decide) (by decide) state287 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state288 : oddCount 4522088 = 605184 := @advance primes 4000 16 10 4506471 15617 603250 1934 complete sound (by decide) (by decide) (by decide) state287 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block288 : Good 605237 607162 := @checked primes 4522088 605237 1925 complete sound (by decide) (by decide) (by decide) state288 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state289 : oddCount 4537598 = 607109 := @advance primes 4000 16 10 4522088 15510 605184 1925 complete sound (by decide) (by decide) (by decide) state288 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block289 : Good 607162 609133 := @checked primes 4537598 607162 1971 complete sound (by decide) (by decide) (by decide) state289 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state290 : oddCount 4553168 = 609080 := @advance primes 4000 16 10 4537598 15570 607109 1971 complete sound (by decide) (by decide) (by decide) state289 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block290 : Good 609133 611048 := @checked primes 4553168 609133 1915 complete sound (by decide) (by decide) (by decide) state290 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state291 : oddCount 4568769 = 610995 := @advance primes 4000 16 10 4553168 15601 609080 1915 complete sound (by decide) (by decide) (by decide) state290 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block291 : Good 611048 613001 := @checked primes 4568769 611048 1953 complete sound (by decide) (by decide) (by decide) state291 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state292 : oddCount 4584411 = 612948 := @advance primes 4000 16 10 4568769 15642 610995 1953 complete sound (by decide) (by decide) (by decide) state291 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block292 : Good 613001 614966 := @checked primes 4584411 613001 1965 complete sound (by decide) (by decide) (by decide) state292 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state293 : oddCount 4599993 = 614913 := @advance primes 4000 16 10 4584411 15582 612948 1965 complete sound (by decide) (by decide) (by decide) state292 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block293 : Good 614966 616929 := @checked primes 4599993 614966 1963 complete sound (by decide) (by decide) (by decide) state293 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state294 : oddCount 4615514 = 616876 := @advance primes 4000 16 10 4599993 15521 614913 1963 complete sound (by decide) (by decide) (by decide) state293 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block294 : Good 616929 618861 := @checked primes 4615514 616929 1932 complete sound (by decide) (by decide) (by decide) state294 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state295 : oddCount 4631036 = 618808 := @advance primes 4000 16 10 4615514 15522 616876 1932 complete sound (by decide) (by decide) (by decide) state294 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block295 : Good 618861 620793 := @checked primes 4631036 618861 1932 complete sound (by decide) (by decide) (by decide) state295 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state296 : oddCount 4646676 = 620740 := @advance primes 4000 16 10 4631036 15640 618808 1932 complete sound (by decide) (by decide) (by decide) state295 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block296 : Good 620793 622749 := @checked primes 4646676 620793 1956 complete sound (by decide) (by decide) (by decide) state296 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state297 : oddCount 4662285 = 622696 := @advance primes 4000 16 10 4646676 15609 620740 1956 complete sound (by decide) (by decide) (by decide) state296 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block297 : Good 622749 624702 := @checked primes 4662285 622749 1953 complete sound (by decide) (by decide) (by decide) state297 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state298 : oddCount 4677846 = 624649 := @advance primes 4000 16 10 4662285 15561 622696 1953 complete sound (by decide) (by decide) (by decide) state297 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block298 : Good 624702 626639 := @checked primes 4677846 624702 1937 complete sound (by decide) (by decide) (by decide) state298 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state299 : oddCount 4693439 = 626586 := @advance primes 4000 16 10 4677846 15593 624649 1937 complete sound (by decide) (by decide) (by decide) state298 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block299 : Good 626639 628570 := @checked primes 4693439 626639 1931 complete sound (by decide) (by decide) (by decide) state299 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state300 : oddCount 4709018 = 628517 := @advance primes 4000 16 10 4693439 15579 626586 1931 complete sound (by decide) (by decide) (by decide) state299 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block300 : Good 628570 630492 := @checked primes 4709018 628570 1922 complete sound (by decide) (by decide) (by decide) state300 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state301 : oddCount 4724600 = 630439 := @advance primes 4000 16 10 4709018 15582 628517 1922 complete sound (by decide) (by decide) (by decide) state300 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block301 : Good 630492 632413 := @checked primes 4724600 630492 1921 complete sound (by decide) (by decide) (by decide) state301 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state302 : oddCount 4740146 = 632360 := @advance primes 4000 16 10 4724600 15546 630439 1921 complete sound (by decide) (by decide) (by decide) state301 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block302 : Good 632413 634360 := @checked primes 4740146 632413 1947 complete sound (by decide) (by decide) (by decide) state302 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state303 : oddCount 4755689 = 634307 := @advance primes 4000 16 10 4740146 15543 632360 1947 complete sound (by decide) (by decide) (by decide) state302 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block303 : Good 634360 636280 := @checked primes 4755689 634360 1920 complete sound (by decide) (by decide) (by decide) state303 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state304 : oddCount 4771176 = 636227 := @advance primes 4000 16 10 4755689 15487 634307 1920 complete sound (by decide) (by decide) (by decide) state303 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block304 : Good 636280 638208 := @checked primes 4771176 636280 1928 complete sound (by decide) (by decide) (by decide) state304 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state305 : oddCount 4786704 = 638155 := @advance primes 4000 16 10 4771176 15528 636227 1928 complete sound (by decide) (by decide) (by decide) state304 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block305 : Good 638208 640173 := @checked primes 4786704 638208 1965 complete sound (by decide) (by decide) (by decide) state305 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state306 : oddCount 4802235 = 640120 := @advance primes 4000 16 10 4786704 15531 638155 1965 complete sound (by decide) (by decide) (by decide) state305 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block306 : Good 640173 642103 := @checked primes 4802235 640173 1930 complete sound (by decide) (by decide) (by decide) state306 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state307 : oddCount 4817853 = 642050 := @advance primes 4000 16 10 4802235 15618 640120 1930 complete sound (by decide) (by decide) (by decide) state306 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block307 : Good 642103 644066 := @checked primes 4817853 642103 1963 complete sound (by decide) (by decide) (by decide) state307 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state308 : oddCount 4833494 = 644013 := @advance primes 4000 16 10 4817853 15641 642050 1963 complete sound (by decide) (by decide) (by decide) state307 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block308 : Good 644066 645984 := @checked primes 4833494 644066 1918 complete sound (by decide) (by decide) (by decide) state308 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state309 : oddCount 4849010 = 645931 := @advance primes 4000 16 10 4833494 15516 644013 1918 complete sound (by decide) (by decide) (by decide) state308 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block309 : Good 645984 647926 := @checked primes 4849010 645984 1942 complete sound (by decide) (by decide) (by decide) state309 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state310 : oddCount 4864613 = 647873 := @advance primes 4000 16 10 4849010 15603 645931 1942 complete sound (by decide) (by decide) (by decide) state309 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block310 : Good 647926 649874 := @checked primes 4864613 647926 1948 complete sound (by decide) (by decide) (by decide) state310 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state311 : oddCount 4880211 = 649821 := @advance primes 4000 16 10 4864613 15598 647873 1948 complete sound (by decide) (by decide) (by decide) state310 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block311 : Good 649874 651779 := @checked primes 4880211 649874 1905 complete sound (by decide) (by decide) (by decide) state311 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state312 : oddCount 4895799 = 651726 := @advance primes 4000 16 10 4880211 15588 649821 1905 complete sound (by decide) (by decide) (by decide) state311 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block312 : Good 651779 653735 := @checked primes 4895799 651779 1956 complete sound (by decide) (by decide) (by decide) state312 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state313 : oddCount 4911260 = 653682 := @advance primes 4000 16 10 4895799 15461 651726 1956 complete sound (by decide) (by decide) (by decide) state312 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block313 : Good 653735 655622 := @checked primes 4911260 653735 1887 complete sound (by decide) (by decide) (by decide) state313 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state314 : oddCount 4926831 = 655569 := @advance primes 4000 16 10 4911260 15571 653682 1887 complete sound (by decide) (by decide) (by decide) state313 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block314 : Good 655622 657544 := @checked primes 4926831 655622 1922 complete sound (by decide) (by decide) (by decide) state314 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state315 : oddCount 4942344 = 657491 := @advance primes 4000 16 10 4926831 15513 655569 1922 complete sound (by decide) (by decide) (by decide) state314 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block315 : Good 657544 659468 := @checked primes 4942344 657544 1924 complete sound (by decide) (by decide) (by decide) state315 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state316 : oddCount 4957955 = 659415 := @advance primes 4000 16 10 4942344 15611 657491 1924 complete sound (by decide) (by decide) (by decide) state315 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block316 : Good 659468 661391 := @checked primes 4957955 659468 1923 complete sound (by decide) (by decide) (by decide) state316 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state317 : oddCount 4973471 = 661338 := @advance primes 4000 16 10 4957955 15516 659415 1923 complete sound (by decide) (by decide) (by decide) state316 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block317 : Good 661391 663299 := @checked primes 4973471 661391 1908 complete sound (by decide) (by decide) (by decide) state317 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state318 : oddCount 4988960 = 663246 := @advance primes 4000 16 10 4973471 15489 661338 1908 complete sound (by decide) (by decide) (by decide) state317 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block318 : Good 663299 665190 := @checked primes 4988960 663299 1891 complete sound (by decide) (by decide) (by decide) state318 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state319 : oddCount 5004575 = 665137 := @advance primes 4000 16 10 4988960 15615 663246 1891 complete sound (by decide) (by decide) (by decide) state318 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block319 : Good 665190 667147 := @checked primes 5004575 665190 1957 complete sound (by decide) (by decide) (by decide) state319 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state320 : oddCount 5020143 = 667094 := @advance primes 4000 16 10 5004575 15568 665137 1957 complete sound (by decide) (by decide) (by decide) state319 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block320 : Good 667147 669085 := @checked primes 5020143 667147 1938 complete sound (by decide) (by decide) (by decide) state320 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state321 : oddCount 5035689 = 669032 := @advance primes 4000 16 10 5020143 15546 667094 1938 complete sound (by decide) (by decide) (by decide) state320 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block321 : Good 669085 671019 := @checked primes 5035689 669085 1934 complete sound (by decide) (by decide) (by decide) state321 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state322 : oddCount 5051214 = 670966 := @advance primes 4000 16 10 5035689 15525 669032 1934 complete sound (by decide) (by decide) (by decide) state321 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block322 : Good 671019 672931 := @checked primes 5051214 671019 1912 complete sound (by decide) (by decide) (by decide) state322 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state323 : oddCount 5066706 = 672878 := @advance primes 4000 16 10 5051214 15492 670966 1912 complete sound (by decide) (by decide) (by decide) state322 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block323 : Good 672931 674866 := @checked primes 5066706 672931 1935 complete sound (by decide) (by decide) (by decide) state323 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state324 : oddCount 5082228 = 674813 := @advance primes 4000 16 10 5066706 15522 672878 1935 complete sound (by decide) (by decide) (by decide) state323 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block324 : Good 674866 676759 := @checked primes 5082228 674866 1893 complete sound (by decide) (by decide) (by decide) state324 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state325 : oddCount 5097803 = 676706 := @advance primes 4000 16 10 5082228 15575 674813 1893 complete sound (by decide) (by decide) (by decide) state324 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block325 : Good 676759 678682 := @checked primes 5097803 676759 1923 complete sound (by decide) (by decide) (by decide) state325 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state326 : oddCount 5113386 = 678629 := @advance primes 4000 16 10 5097803 15583 676706 1923 complete sound (by decide) (by decide) (by decide) state325 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block326 : Good 678682 680615 := @checked primes 5113386 678682 1933 complete sound (by decide) (by decide) (by decide) state326 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state327 : oddCount 5128979 = 680562 := @advance primes 4000 16 10 5113386 15593 678629 1933 complete sound (by decide) (by decide) (by decide) state326 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block327 : Good 680615 682563 := @checked primes 5128979 680615 1948 complete sound (by decide) (by decide) (by decide) state327 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state328 : oddCount 5144564 = 682510 := @advance primes 4000 16 10 5128979 15585 680562 1948 complete sound (by decide) (by decide) (by decide) state327 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block328 : Good 682563 684466 := @checked primes 5144564 682563 1903 complete sound (by decide) (by decide) (by decide) state328 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state329 : oddCount 5160045 = 684413 := @advance primes 4000 16 10 5144564 15481 682510 1903 complete sound (by decide) (by decide) (by decide) state328 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block329 : Good 684466 686391 := @checked primes 5160045 684466 1925 complete sound (by decide) (by decide) (by decide) state329 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state330 : oddCount 5175633 = 686338 := @advance primes 4000 16 10 5160045 15588 684413 1925 complete sound (by decide) (by decide) (by decide) state329 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block330 : Good 686391 688316 := @checked primes 5175633 686391 1925 complete sound (by decide) (by decide) (by decide) state330 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state331 : oddCount 5191146 = 688263 := @advance primes 4000 16 10 5175633 15513 686338 1925 complete sound (by decide) (by decide) (by decide) state330 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block331 : Good 688316 690272 := @checked primes 5191146 688316 1956 complete sound (by decide) (by decide) (by decide) state331 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state332 : oddCount 5206758 = 690219 := @advance primes 4000 16 10 5191146 15612 688263 1956 complete sound (by decide) (by decide) (by decide) state331 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block332 : Good 690272 692214 := @checked primes 5206758 690272 1942 complete sound (by decide) (by decide) (by decide) state332 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state333 : oddCount 5222424 = 692161 := @advance primes 4000 16 10 5206758 15666 690219 1942 complete sound (by decide) (by decide) (by decide) state332 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block333 : Good 692214 694170 := @checked primes 5222424 692214 1956 complete sound (by decide) (by decide) (by decide) state333 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state334 : oddCount 5238053 = 694117 := @advance primes 4000 16 10 5222424 15629 692161 1956 complete sound (by decide) (by decide) (by decide) state333 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block334 : Good 694170 696123 := @checked primes 5238053 694170 1953 complete sound (by decide) (by decide) (by decide) state334 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state335 : oddCount 5253686 = 696070 := @advance primes 4000 16 10 5238053 15633 694117 1953 complete sound (by decide) (by decide) (by decide) state334 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block335 : Good 696123 698025 := @checked primes 5253686 696123 1902 complete sound (by decide) (by decide) (by decide) state335 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state336 : oddCount 5269266 = 697972 := @advance primes 4000 16 10 5253686 15580 696070 1902 complete sound (by decide) (by decide) (by decide) state335 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block336 : Good 698025 699979 := @checked primes 5269266 698025 1954 complete sound (by decide) (by decide) (by decide) state336 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state337 : oddCount 5284809 = 699926 := @advance primes 4000 16 10 5269266 15543 697972 1954 complete sound (by decide) (by decide) (by decide) state336 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block337 : Good 699979 701879 := @checked primes 5284809 699979 1900 complete sound (by decide) (by decide) (by decide) state337 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state338 : oddCount 5300334 = 701826 := @advance primes 4000 16 10 5284809 15525 699926 1900 complete sound (by decide) (by decide) (by decide) state337 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block338 : Good 701879 703801 := @checked primes 5300334 701879 1922 complete sound (by decide) (by decide) (by decide) state338 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state339 : oddCount 5315904 = 703748 := @advance primes 4000 16 10 5300334 15570 701826 1922 complete sound (by decide) (by decide) (by decide) state338 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block339 : Good 703801 705728 := @checked primes 5315904 703801 1927 complete sound (by decide) (by decide) (by decide) state339 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state340 : oddCount 5331431 = 705675 := @advance primes 4000 16 10 5315904 15527 703748 1927 complete sound (by decide) (by decide) (by decide) state339 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block340 : Good 705728 707694 := @checked primes 5331431 705728 1966 complete sound (by decide) (by decide) (by decide) state340 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state341 : oddCount 5346980 = 707641 := @advance primes 4000 16 10 5331431 15549 705675 1966 complete sound (by decide) (by decide) (by decide) state340 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block341 : Good 707694 709634 := @checked primes 5346980 707694 1940 complete sound (by decide) (by decide) (by decide) state341 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state342 : oddCount 5362529 = 709581 := @advance primes 4000 16 10 5346980 15549 707641 1940 complete sound (by decide) (by decide) (by decide) state341 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block342 : Good 709634 711531 := @checked primes 5362529 709634 1897 complete sound (by decide) (by decide) (by decide) state342 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state343 : oddCount 5378025 = 711478 := @advance primes 4000 16 10 5362529 15496 709581 1897 complete sound (by decide) (by decide) (by decide) state342 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block343 : Good 711531 713410 := @checked primes 5378025 711531 1879 complete sound (by decide) (by decide) (by decide) state343 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state344 : oddCount 5393490 = 713357 := @advance primes 4000 16 10 5378025 15465 711478 1879 complete sound (by decide) (by decide) (by decide) state343 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block344 : Good 713410 715327 := @checked primes 5393490 713410 1917 complete sound (by decide) (by decide) (by decide) state344 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state345 : oddCount 5409023 = 715274 := @advance primes 4000 16 10 5393490 15533 713357 1917 complete sound (by decide) (by decide) (by decide) state344 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block345 : Good 715327 717260 := @checked primes 5409023 715327 1933 complete sound (by decide) (by decide) (by decide) state345 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state346 : oddCount 5424615 = 717207 := @advance primes 4000 16 10 5409023 15592 715274 1933 complete sound (by decide) (by decide) (by decide) state345 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block346 : Good 717260 719166 := @checked primes 5424615 717260 1906 complete sound (by decide) (by decide) (by decide) state346 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state347 : oddCount 5440149 = 719113 := @advance primes 4000 16 10 5424615 15534 717207 1906 complete sound (by decide) (by decide) (by decide) state346 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block347 : Good 719166 721089 := @checked primes 5440149 719166 1923 complete sound (by decide) (by decide) (by decide) state347 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state348 : oddCount 5455571 = 721036 := @advance primes 4000 16 10 5440149 15422 719113 1923 complete sound (by decide) (by decide) (by decide) state347 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block348 : Good 721089 723013 := @checked primes 5455571 721089 1924 complete sound (by decide) (by decide) (by decide) state348 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state349 : oddCount 5471114 = 722960 := @advance primes 4000 16 10 5455571 15543 721036 1924 complete sound (by decide) (by decide) (by decide) state348 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block349 : Good 723013 724920 := @checked primes 5471114 723013 1907 complete sound (by decide) (by decide) (by decide) state349 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state350 : oddCount 5486676 = 724867 := @advance primes 4000 16 10 5471114 15562 722960 1907 complete sound (by decide) (by decide) (by decide) state349 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block350 : Good 724920 726851 := @checked primes 5486676 724920 1931 complete sound (by decide) (by decide) (by decide) state350 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state351 : oddCount 5502188 = 726798 := @advance primes 4000 16 10 5486676 15512 724867 1931 complete sound (by decide) (by decide) (by decide) state350 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block351 : Good 726851 728728 := @checked primes 5502188 726851 1877 complete sound (by decide) (by decide) (by decide) state351 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state352 : oddCount 5517719 = 728675 := @advance primes 4000 16 10 5502188 15531 726798 1877 complete sound (by decide) (by decide) (by decide) state351 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block352 : Good 728728 730672 := @checked primes 5517719 728728 1944 complete sound (by decide) (by decide) (by decide) state352 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state353 : oddCount 5533245 = 730619 := @advance primes 4000 16 10 5517719 15526 728675 1944 complete sound (by decide) (by decide) (by decide) state352 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block353 : Good 730672 732607 := @checked primes 5533245 730672 1935 complete sound (by decide) (by decide) (by decide) state353 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state354 : oddCount 5548748 = 732554 := @advance primes 4000 16 10 5533245 15503 730619 1935 complete sound (by decide) (by decide) (by decide) state353 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block354 : Good 732607 734490 := @checked primes 5548748 732607 1883 complete sound (by decide) (by decide) (by decide) state354 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state355 : oddCount 5564283 = 734437 := @advance primes 4000 16 10 5548748 15535 732554 1883 complete sound (by decide) (by decide) (by decide) state354 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block355 : Good 734490 736416 := @checked primes 5564283 734490 1926 complete sound (by decide) (by decide) (by decide) state355 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state356 : oddCount 5579894 = 736363 := @advance primes 4000 16 10 5564283 15611 734437 1926 complete sound (by decide) (by decide) (by decide) state355 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block356 : Good 736416 738371 := @checked primes 5579894 736416 1955 complete sound (by decide) (by decide) (by decide) state356 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state357 : oddCount 5595443 = 738318 := @advance primes 4000 16 10 5579894 15549 736363 1955 complete sound (by decide) (by decide) (by decide) state356 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block357 : Good 738371 740266 := @checked primes 5595443 738371 1895 complete sound (by decide) (by decide) (by decide) state357 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state358 : oddCount 5610921 = 740213 := @advance primes 4000 16 10 5595443 15478 738318 1895 complete sound (by decide) (by decide) (by decide) state357 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block358 : Good 740266 742184 := @checked primes 5610921 740266 1918 complete sound (by decide) (by decide) (by decide) state358 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state359 : oddCount 5626424 = 742131 := @advance primes 4000 16 10 5610921 15503 740213 1918 complete sound (by decide) (by decide) (by decide) state358 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block359 : Good 742184 744058 := @checked primes 5626424 742184 1874 complete sound (by decide) (by decide) (by decide) state359 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state360 : oddCount 5642001 = 744005 := @advance primes 4000 16 10 5626424 15577 742131 1874 complete sound (by decide) (by decide) (by decide) state359 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block360 : Good 744058 745978 := @checked primes 5642001 744058 1920 complete sound (by decide) (by decide) (by decide) state360 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state361 : oddCount 5657538 = 745925 := @advance primes 4000 16 10 5642001 15537 744005 1920 complete sound (by decide) (by decide) (by decide) state360 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block361 : Good 745978 747876 := @checked primes 5657538 745978 1898 complete sound (by decide) (by decide) (by decide) state361 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state362 : oddCount 5673096 = 747823 := @advance primes 4000 16 10 5657538 15558 745925 1898 complete sound (by decide) (by decide) (by decide) state361 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block362 : Good 747876 749785 := @checked primes 5673096 747876 1909 complete sound (by decide) (by decide) (by decide) state362 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state363 : oddCount 5688614 = 749732 := @advance primes 4000 16 10 5673096 15518 747823 1909 complete sound (by decide) (by decide) (by decide) state362 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block363 : Good 749785 751694 := @checked primes 5688614 749785 1909 complete sound (by decide) (by decide) (by decide) state363 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state364 : oddCount 5704190 = 751641 := @advance primes 4000 16 10 5688614 15576 749732 1909 complete sound (by decide) (by decide) (by decide) state363 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block364 : Good 751694 753594 := @checked primes 5704190 751694 1900 complete sound (by decide) (by decide) (by decide) state364 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state365 : oddCount 5719728 = 753541 := @advance primes 4000 16 10 5704190 15538 751641 1900 complete sound (by decide) (by decide) (by decide) state364 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block365 : Good 753594 755544 := @checked primes 5719728 753594 1950 complete sound (by decide) (by decide) (by decide) state365 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state366 : oddCount 5735345 = 755491 := @advance primes 4000 16 10 5719728 15617 753541 1950 complete sound (by decide) (by decide) (by decide) state365 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block366 : Good 755544 757453 := @checked primes 5735345 755544 1909 complete sound (by decide) (by decide) (by decide) state366 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state367 : oddCount 5750861 = 757400 := @advance primes 4000 16 10 5735345 15516 755491 1909 complete sound (by decide) (by decide) (by decide) state366 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block367 : Good 757453 759358 := @checked primes 5750861 757453 1905 complete sound (by decide) (by decide) (by decide) state367 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state368 : oddCount 5766366 = 759305 := @advance primes 4000 16 10 5750861 15505 757400 1905 complete sound (by decide) (by decide) (by decide) state367 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block368 : Good 759358 761297 := @checked primes 5766366 759358 1939 complete sound (by decide) (by decide) (by decide) state368 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state369 : oddCount 5781966 = 761244 := @advance primes 4000 16 10 5766366 15600 759305 1939 complete sound (by decide) (by decide) (by decide) state368 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block369 : Good 761297 763211 := @checked primes 5781966 761297 1914 complete sound (by decide) (by decide) (by decide) state369 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state370 : oddCount 5797526 = 763158 := @advance primes 4000 16 10 5781966 15560 761244 1914 complete sound (by decide) (by decide) (by decide) state369 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block370 : Good 763211 765185 := @checked primes 5797526 763211 1974 complete sound (by decide) (by decide) (by decide) state370 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state371 : oddCount 5813091 = 765132 := @advance primes 4000 16 10 5797526 15565 763158 1974 complete sound (by decide) (by decide) (by decide) state370 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block371 : Good 765185 767074 := @checked primes 5813091 765185 1889 complete sound (by decide) (by decide) (by decide) state371 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state372 : oddCount 5828649 = 767021 := @advance primes 4000 16 10 5813091 15558 765132 1889 complete sound (by decide) (by decide) (by decide) state371 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block372 : Good 767074 768968 := @checked primes 5828649 767074 1894 complete sound (by decide) (by decide) (by decide) state372 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state373 : oddCount 5844216 = 768915 := @advance primes 4000 16 10 5828649 15567 767021 1894 complete sound (by decide) (by decide) (by decide) state372 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block373 : Good 768968 770876 := @checked primes 5844216 768968 1908 complete sound (by decide) (by decide) (by decide) state373 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state374 : oddCount 5859764 = 770823 := @advance primes 4000 16 10 5844216 15548 768915 1908 complete sound (by decide) (by decide) (by decide) state373 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block374 : Good 770876 772794 := @checked primes 5859764 770876 1918 complete sound (by decide) (by decide) (by decide) state374 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state375 : oddCount 5875323 = 772741 := @advance primes 4000 16 10 5859764 15559 770823 1918 complete sound (by decide) (by decide) (by decide) state374 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block375 : Good 772794 774699 := @checked primes 5875323 772794 1905 complete sound (by decide) (by decide) (by decide) state375 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state376 : oddCount 5891013 = 774646 := @advance primes 4000 16 10 5875323 15690 772741 1905 complete sound (by decide) (by decide) (by decide) state375 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block376 : Good 774699 776637 := @checked primes 5891013 774699 1938 complete sound (by decide) (by decide) (by decide) state376 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state377 : oddCount 5906606 = 776584 := @advance primes 4000 16 10 5891013 15593 774646 1938 complete sound (by decide) (by decide) (by decide) state376 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block377 : Good 776637 778509 := @checked primes 5906606 776637 1872 complete sound (by decide) (by decide) (by decide) state377 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state378 : oddCount 5922134 = 778456 := @advance primes 4000 16 10 5906606 15528 776584 1872 complete sound (by decide) (by decide) (by decide) state377 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block378 : Good 778509 780438 := @checked primes 5922134 778509 1929 complete sound (by decide) (by decide) (by decide) state378 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state379 : oddCount 5937726 = 780385 := @advance primes 4000 16 10 5922134 15592 778456 1929 complete sound (by decide) (by decide) (by decide) state378 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block379 : Good 780438 782363 := @checked primes 5937726 780438 1925 complete sound (by decide) (by decide) (by decide) state379 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state380 : oddCount 5953253 = 782310 := @advance primes 4000 16 10 5937726 15527 780385 1925 complete sound (by decide) (by decide) (by decide) state379 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block380 : Good 782363 784279 := @checked primes 5953253 782363 1916 complete sound (by decide) (by decide) (by decide) state380 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state381 : oddCount 5968893 = 784226 := @advance primes 4000 16 10 5953253 15640 782310 1916 complete sound (by decide) (by decide) (by decide) state380 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block381 : Good 784279 786213 := @checked primes 5968893 784279 1934 complete sound (by decide) (by decide) (by decide) state381 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state382 : oddCount 5984414 = 786160 := @advance primes 4000 16 10 5968893 15521 784226 1934 complete sound (by decide) (by decide) (by decide) state381 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block382 : Good 786213 788111 := @checked primes 5984414 786213 1898 complete sound (by decide) (by decide) (by decide) state382 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state383 : oddCount 5999994 = 788058 := @advance primes 4000 16 10 5984414 15580 786160 1898 complete sound (by decide) (by decide) (by decide) state382 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block383 : Good 788111 789996 := @checked primes 5999994 788111 1885 complete sound (by decide) (by decide) (by decide) state383 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state384 : oddCount 6015435 = 789943 := @advance primes 4000 16 10 5999994 15441 788058 1885 complete sound (by decide) (by decide) (by decide) state383 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block384 : Good 789996 791922 := @checked primes 6015435 789996 1926 complete sound (by decide) (by decide) (by decide) state384 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state385 : oddCount 6030995 = 791869 := @advance primes 4000 16 10 6015435 15560 789943 1926 complete sound (by decide) (by decide) (by decide) state384 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block385 : Good 791922 793789 := @checked primes 6030995 791922 1867 complete sound (by decide) (by decide) (by decide) state385 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state386 : oddCount 6046506 = 793736 := @advance primes 4000 16 10 6030995 15511 791869 1867 complete sound (by decide) (by decide) (by decide) state385 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block386 : Good 793789 795699 := @checked primes 6046506 793789 1910 complete sound (by decide) (by decide) (by decide) state386 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state387 : oddCount 6062048 = 795646 := @advance primes 4000 16 10 6046506 15542 793736 1910 complete sound (by decide) (by decide) (by decide) state386 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block387 : Good 795699 797621 := @checked primes 6062048 795699 1922 complete sound (by decide) (by decide) (by decide) state387 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state388 : oddCount 6077645 = 797568 := @advance primes 4000 16 10 6062048 15597 795646 1922 complete sound (by decide) (by decide) (by decide) state387 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block388 : Good 797621 799517 := @checked primes 6077645 797621 1896 complete sound (by decide) (by decide) (by decide) state388 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state389 : oddCount 6093234 = 799464 := @advance primes 4000 16 10 6077645 15589 797568 1896 complete sound (by decide) (by decide) (by decide) state388 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block389 : Good 799517 801420 := @checked primes 6093234 799517 1903 complete sound (by decide) (by decide) (by decide) state389 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state390 : oddCount 6108713 = 801367 := @advance primes 4000 16 10 6093234 15479 799464 1903 complete sound (by decide) (by decide) (by decide) state389 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block390 : Good 801420 803317 := @checked primes 6108713 801420 1897 complete sound (by decide) (by decide) (by decide) state390 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state391 : oddCount 6124316 = 803264 := @advance primes 4000 16 10 6108713 15603 801367 1897 complete sound (by decide) (by decide) (by decide) state390 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block391 : Good 803317 805235 := @checked primes 6124316 803317 1918 complete sound (by decide) (by decide) (by decide) state391 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state392 : oddCount 6139925 = 805182 := @advance primes 4000 16 10 6124316 15609 803264 1918 complete sound (by decide) (by decide) (by decide) state391 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block392 : Good 805235 807190 := @checked primes 6139925 805235 1955 complete sound (by decide) (by decide) (by decide) state392 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state393 : oddCount 6155576 = 807137 := @advance primes 4000 16 10 6139925 15651 805182 1955 complete sound (by decide) (by decide) (by decide) state392 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block393 : Good 807190 809056 := @checked primes 6155576 807190 1866 complete sound (by decide) (by decide) (by decide) state393 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state394 : oddCount 6171128 = 809003 := @advance primes 4000 16 10 6155576 15552 807137 1866 complete sound (by decide) (by decide) (by decide) state393 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block394 : Good 809056 811023 := @checked primes 6171128 809056 1967 complete sound (by decide) (by decide) (by decide) state394 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state395 : oddCount 6186698 = 810970 := @advance primes 4000 16 10 6171128 15570 809003 1967 complete sound (by decide) (by decide) (by decide) state394 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block395 : Good 811023 812922 := @checked primes 6186698 811023 1899 complete sound (by decide) (by decide) (by decide) state395 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state396 : oddCount 6202209 = 812869 := @advance primes 4000 16 10 6186698 15511 810970 1899 complete sound (by decide) (by decide) (by decide) state395 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block396 : Good 812922 814837 := @checked primes 6202209 812922 1915 complete sound (by decide) (by decide) (by decide) state396 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state397 : oddCount 6217715 = 814784 := @advance primes 4000 16 10 6202209 15506 812869 1915 complete sound (by decide) (by decide) (by decide) state396 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block397 : Good 814837 816727 := @checked primes 6217715 814837 1890 complete sound (by decide) (by decide) (by decide) state397 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state398 : oddCount 6233234 = 816674 := @advance primes 4000 16 10 6217715 15519 814784 1890 complete sound (by decide) (by decide) (by decide) state397 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block398 : Good 816727 818612 := @checked primes 6233234 816727 1885 complete sound (by decide) (by decide) (by decide) state398 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state399 : oddCount 6248793 = 818559 := @advance primes 4000 16 10 6233234 15559 816674 1885 complete sound (by decide) (by decide) (by decide) state398 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block399 : Good 818612 820529 := @checked primes 6248793 818612 1917 complete sound (by decide) (by decide) (by decide) state399 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state400 : oddCount 6264311 = 820476 := @advance primes 4000 16 10 6248793 15518 818559 1917 complete sound (by decide) (by decide) (by decide) state399 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block400 : Good 820529 822401 := @checked primes 6264311 820529 1872 complete sound (by decide) (by decide) (by decide) state400 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state401 : oddCount 6279909 = 822348 := @advance primes 4000 16 10 6264311 15598 820476 1872 complete sound (by decide) (by decide) (by decide) state400 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block401 : Good 822401 824297 := @checked primes 6279909 822401 1896 complete sound (by decide) (by decide) (by decide) state401 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state402 : oddCount 6295389 = 824244 := @advance primes 4000 16 10 6279909 15480 822348 1896 complete sound (by decide) (by decide) (by decide) state401 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block402 : Good 824297 826203 := @checked primes 6295389 824297 1906 complete sound (by decide) (by decide) (by decide) state402 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state403 : oddCount 6310943 = 826150 := @advance primes 4000 16 10 6295389 15554 824244 1906 complete sound (by decide) (by decide) (by decide) state402 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block403 : Good 826203 828100 := @checked primes 6310943 826203 1897 complete sound (by decide) (by decide) (by decide) state403 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state404 : oddCount 6326418 = 828047 := @advance primes 4000 16 10 6310943 15475 826150 1897 complete sound (by decide) (by decide) (by decide) state403 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block404 : Good 828100 830005 := @checked primes 6326418 828100 1905 complete sound (by decide) (by decide) (by decide) state404 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state405 : oddCount 6342009 = 829952 := @advance primes 4000 16 10 6326418 15591 828047 1905 complete sound (by decide) (by decide) (by decide) state404 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block405 : Good 830005 831918 := @checked primes 6342009 830005 1913 complete sound (by decide) (by decide) (by decide) state405 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state406 : oddCount 6357573 = 831865 := @advance primes 4000 16 10 6342009 15564 829952 1913 complete sound (by decide) (by decide) (by decide) state405 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block406 : Good 831918 833855 := @checked primes 6357573 831918 1937 complete sound (by decide) (by decide) (by decide) state406 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state407 : oddCount 6373134 = 833802 := @advance primes 4000 16 10 6357573 15561 831865 1937 complete sound (by decide) (by decide) (by decide) state406 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block407 : Good 833855 835772 := @checked primes 6373134 833855 1917 complete sound (by decide) (by decide) (by decide) state407 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state408 : oddCount 6388758 = 835719 := @advance primes 4000 16 10 6373134 15624 833802 1917 complete sound (by decide) (by decide) (by decide) state407 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block408 : Good 835772 837659 := @checked primes 6388758 835772 1887 complete sound (by decide) (by decide) (by decide) state408 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state409 : oddCount 6404178 = 837606 := @advance primes 4000 16 10 6388758 15420 835719 1887 complete sound (by decide) (by decide) (by decide) state408 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block409 : Good 837659 839566 := @checked primes 6404178 837659 1907 complete sound (by decide) (by decide) (by decide) state409 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state410 : oddCount 6419733 = 839513 := @advance primes 4000 16 10 6404178 15555 837606 1907 complete sound (by decide) (by decide) (by decide) state409 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block410 : Good 839566 841490 := @checked primes 6419733 839566 1924 complete sound (by decide) (by decide) (by decide) state410 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state411 : oddCount 6435314 = 841437 := @advance primes 4000 16 10 6419733 15581 839513 1924 complete sound (by decide) (by decide) (by decide) state410 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block411 : Good 841490 843340 := @checked primes 6435314 841490 1850 complete sound (by decide) (by decide) (by decide) state411 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state412 : oddCount 6450789 = 843287 := @advance primes 4000 16 10 6435314 15475 841437 1850 complete sound (by decide) (by decide) (by decide) state411 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block412 : Good 843340 845206 := @checked primes 6450789 843340 1866 complete sound (by decide) (by decide) (by decide) state412 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state413 : oddCount 6466313 = 845153 := @advance primes 4000 16 10 6450789 15524 843287 1866 complete sound (by decide) (by decide) (by decide) state412 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block413 : Good 845206 847092 := @checked primes 6466313 845206 1886 complete sound (by decide) (by decide) (by decide) state413 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state414 : oddCount 6481928 = 847039 := @advance primes 4000 16 10 6466313 15615 845153 1886 complete sound (by decide) (by decide) (by decide) state413 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block414 : Good 847092 848980 := @checked primes 6481928 847092 1888 complete sound (by decide) (by decide) (by decide) state414 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state415 : oddCount 6497520 = 848927 := @advance primes 4000 16 10 6481928 15592 847039 1888 complete sound (by decide) (by decide) (by decide) state414 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block415 : Good 848980 850900 := @checked primes 6497520 848980 1920 complete sound (by decide) (by decide) (by decide) state415 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state416 : oddCount 6513024 = 850847 := @advance primes 4000 16 10 6497520 15504 848927 1920 complete sound (by decide) (by decide) (by decide) state415 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block416 : Good 850900 852765 := @checked primes 6513024 850900 1865 complete sound (by decide) (by decide) (by decide) state416 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state417 : oddCount 6528468 = 852712 := @advance primes 4000 16 10 6513024 15444 850847 1865 complete sound (by decide) (by decide) (by decide) state416 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block417 : Good 852765 854621 := @checked primes 6528468 852765 1856 complete sound (by decide) (by decide) (by decide) state417 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state418 : oddCount 6543983 = 854568 := @advance primes 4000 16 10 6528468 15515 852712 1856 complete sound (by decide) (by decide) (by decide) state417 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block418 : Good 854621 856490 := @checked primes 6543983 854621 1869 complete sound (by decide) (by decide) (by decide) state418 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state419 : oddCount 6559595 = 856437 := @advance primes 4000 16 10 6543983 15612 854568 1869 complete sound (by decide) (by decide) (by decide) state418 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block419 : Good 856490 858412 := @checked primes 6559595 856490 1922 complete sound (by decide) (by decide) (by decide) state419 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state420 : oddCount 6575241 = 858359 := @advance primes 4000 16 10 6559595 15646 856437 1922 complete sound (by decide) (by decide) (by decide) state419 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block420 : Good 858412 860311 := @checked primes 6575241 858412 1899 complete sound (by decide) (by decide) (by decide) state420 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state421 : oddCount 6590763 = 860258 := @advance primes 4000 16 10 6575241 15522 858359 1899 complete sound (by decide) (by decide) (by decide) state420 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block421 : Good 860311 862217 := @checked primes 6590763 860311 1906 complete sound (by decide) (by decide) (by decide) state421 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state422 : oddCount 6606338 = 862164 := @advance primes 4000 16 10 6590763 15575 860258 1906 complete sound (by decide) (by decide) (by decide) state421 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block422 : Good 862217 864109 := @checked primes 6606338 862217 1892 complete sound (by decide) (by decide) (by decide) state422 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state423 : oddCount 6621876 = 864056 := @advance primes 4000 16 10 6606338 15538 862164 1892 complete sound (by decide) (by decide) (by decide) state422 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block423 : Good 864109 866008 := @checked primes 6621876 864109 1899 complete sound (by decide) (by decide) (by decide) state423 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state424 : oddCount 6637496 = 865955 := @advance primes 4000 16 10 6621876 15620 864056 1899 complete sound (by decide) (by decide) (by decide) state423 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block424 : Good 866008 867905 := @checked primes 6637496 866008 1897 complete sound (by decide) (by decide) (by decide) state424 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state425 : oddCount 6653075 = 867852 := @advance primes 4000 16 10 6637496 15579 865955 1897 complete sound (by decide) (by decide) (by decide) state424 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block425 : Good 867905 869817 := @checked primes 6653075 867905 1912 complete sound (by decide) (by decide) (by decide) state425 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state426 : oddCount 6668628 = 869764 := @advance primes 4000 16 10 6653075 15553 867852 1912 complete sound (by decide) (by decide) (by decide) state425 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block426 : Good 869817 871721 := @checked primes 6668628 869817 1904 complete sound (by decide) (by decide) (by decide) state426 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state427 : oddCount 6684186 = 871668 := @advance primes 4000 16 10 6668628 15558 869764 1904 complete sound (by decide) (by decide) (by decide) state426 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block427 : Good 871721 873623 := @checked primes 6684186 871721 1902 complete sound (by decide) (by decide) (by decide) state427 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state428 : oddCount 6699716 = 873570 := @advance primes 4000 16 10 6684186 15530 871668 1902 complete sound (by decide) (by decide) (by decide) state427 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block428 : Good 873623 875483 := @checked primes 6699716 873623 1860 complete sound (by decide) (by decide) (by decide) state428 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state429 : oddCount 6715238 = 875430 := @advance primes 4000 16 10 6699716 15522 873570 1860 complete sound (by decide) (by decide) (by decide) state428 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block429 : Good 875483 877352 := @checked primes 6715238 875483 1869 complete sound (by decide) (by decide) (by decide) state429 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state430 : oddCount 6730676 = 877299 := @advance primes 4000 16 10 6715238 15438 875430 1869 complete sound (by decide) (by decide) (by decide) state429 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block430 : Good 877352 879233 := @checked primes 6730676 877352 1881 complete sound (by decide) (by decide) (by decide) state430 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state431 : oddCount 6746238 = 879180 := @advance primes 4000 16 10 6730676 15562 877299 1881 complete sound (by decide) (by decide) (by decide) state430 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block431 : Good 879233 881104 := @checked primes 6746238 879233 1871 complete sound (by decide) (by decide) (by decide) state431 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state432 : oddCount 6761769 = 881051 := @advance primes 4000 16 10 6746238 15531 879180 1871 complete sound (by decide) (by decide) (by decide) state431 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block432 : Good 881104 882992 := @checked primes 6761769 881104 1888 complete sound (by decide) (by decide) (by decide) state432 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state433 : oddCount 6777299 = 882939 := @advance primes 4000 16 10 6761769 15530 881051 1888 complete sound (by decide) (by decide) (by decide) state432 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block433 : Good 882992 884887 := @checked primes 6777299 882992 1895 complete sound (by decide) (by decide) (by decide) state433 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state434 : oddCount 6792918 = 884834 := @advance primes 4000 16 10 6777299 15619 882939 1895 complete sound (by decide) (by decide) (by decide) state433 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block434 : Good 884887 886819 := @checked primes 6792918 884887 1932 complete sound (by decide) (by decide) (by decide) state434 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state435 : oddCount 6808473 = 886766 := @advance primes 4000 16 10 6792918 15555 884834 1932 complete sound (by decide) (by decide) (by decide) state434 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block435 : Good 886819 888693 := @checked primes 6808473 886819 1874 complete sound (by decide) (by decide) (by decide) state435 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state436 : oddCount 6823959 = 888640 := @advance primes 4000 16 10 6808473 15486 886766 1874 complete sound (by decide) (by decide) (by decide) state435 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block436 : Good 888693 890627 := @checked primes 6823959 888693 1934 complete sound (by decide) (by decide) (by decide) state436 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state437 : oddCount 6839513 = 890574 := @advance primes 4000 16 10 6823959 15554 888640 1934 complete sound (by decide) (by decide) (by decide) state436 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block437 : Good 890627 892503 := @checked primes 6839513 890627 1876 complete sound (by decide) (by decide) (by decide) state437 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state438 : oddCount 6855030 = 892450 := @advance primes 4000 16 10 6839513 15517 890574 1876 complete sound (by decide) (by decide) (by decide) state437 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block438 : Good 892503 894378 := @checked primes 6855030 892503 1875 complete sound (by decide) (by decide) (by decide) state438 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state439 : oddCount 6870500 = 894325 := @advance primes 4000 16 10 6855030 15470 892450 1875 complete sound (by decide) (by decide) (by decide) state438 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block439 : Good 894378 896254 := @checked primes 6870500 894378 1876 complete sound (by decide) (by decide) (by decide) state439 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state440 : oddCount 6885923 = 896201 := @advance primes 4000 16 10 6870500 15423 894325 1876 complete sound (by decide) (by decide) (by decide) state439 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block440 : Good 896254 898158 := @checked primes 6885923 896254 1904 complete sound (by decide) (by decide) (by decide) state440 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state441 : oddCount 6901494 = 898105 := @advance primes 4000 16 10 6885923 15571 896201 1904 complete sound (by decide) (by decide) (by decide) state440 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block441 : Good 898158 900051 := @checked primes 6901494 898158 1893 complete sound (by decide) (by decide) (by decide) state441 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state442 : oddCount 6917051 = 899998 := @advance primes 4000 16 10 6901494 15557 898105 1893 complete sound (by decide) (by decide) (by decide) state441 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block442 : Good 900051 901951 := @checked primes 6917051 900051 1900 complete sound (by decide) (by decide) (by decide) state442 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state443 : oddCount 6932499 = 901898 := @advance primes 4000 16 10 6917051 15448 899998 1900 complete sound (by decide) (by decide) (by decide) state442 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block443 : Good 901951 903865 := @checked primes 6932499 901951 1914 complete sound (by decide) (by decide) (by decide) state443 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state444 : oddCount 6948120 = 903812 := @advance primes 4000 16 10 6932499 15621 901898 1914 complete sound (by decide) (by decide) (by decide) state443 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block444 : Good 903865 905782 := @checked primes 6948120 903865 1917 complete sound (by decide) (by decide) (by decide) state444 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state445 : oddCount 6963620 = 905729 := @advance primes 4000 16 10 6948120 15500 903812 1917 complete sound (by decide) (by decide) (by decide) state444 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block445 : Good 905782 907644 := @checked primes 6963620 905782 1862 complete sound (by decide) (by decide) (by decide) state445 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state446 : oddCount 6979253 = 907591 := @advance primes 4000 16 10 6963620 15633 905729 1862 complete sound (by decide) (by decide) (by decide) state445 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block446 : Good 907644 909488 := @checked primes 6979253 907644 1844 complete sound (by decide) (by decide) (by decide) state446 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state447 : oddCount 6994691 = 909435 := @advance primes 4000 16 10 6979253 15438 907591 1844 complete sound (by decide) (by decide) (by decide) state446 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block447 : Good 909488 911366 := @checked primes 6994691 909488 1878 complete sound (by decide) (by decide) (by decide) state447 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state448 : oddCount 7010301 = 911313 := @advance primes 4000 16 10 6994691 15610 909435 1878 complete sound (by decide) (by decide) (by decide) state447 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block448 : Good 911366 913255 := @checked primes 7010301 911366 1889 complete sound (by decide) (by decide) (by decide) state448 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state449 : oddCount 7025850 = 913202 := @advance primes 4000 16 10 7010301 15549 911313 1889 complete sound (by decide) (by decide) (by decide) state448 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block449 : Good 913255 915160 := @checked primes 7025850 913255 1905 complete sound (by decide) (by decide) (by decide) state449 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state450 : oddCount 7041423 = 915107 := @advance primes 4000 16 10 7025850 15573 913202 1905 complete sound (by decide) (by decide) (by decide) state449 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block450 : Good 915160 917066 := @checked primes 7041423 915160 1906 complete sound (by decide) (by decide) (by decide) state450 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state451 : oddCount 7056930 = 917013 := @advance primes 4000 16 10 7041423 15507 915107 1906 complete sound (by decide) (by decide) (by decide) state450 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block451 : Good 917066 918951 := @checked primes 7056930 917066 1885 complete sound (by decide) (by decide) (by decide) state451 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state452 : oddCount 7072451 = 918898 := @advance primes 4000 16 10 7056930 15521 917013 1885 complete sound (by decide) (by decide) (by decide) state451 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block452 : Good 918951 920822 := @checked primes 7072451 918951 1871 complete sound (by decide) (by decide) (by decide) state452 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state453 : oddCount 7087985 = 920769 := @advance primes 4000 16 10 7072451 15534 918898 1871 complete sound (by decide) (by decide) (by decide) state452 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block453 : Good 920822 922674 := @checked primes 7087985 920822 1852 complete sound (by decide) (by decide) (by decide) state453 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state454 : oddCount 7103555 = 922621 := @advance primes 4000 16 10 7087985 15570 920769 1852 complete sound (by decide) (by decide) (by decide) state453 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block454 : Good 922674 924575 := @checked primes 7103555 922674 1901 complete sound (by decide) (by decide) (by decide) state454 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state455 : oddCount 7119110 = 924522 := @advance primes 4000 16 10 7103555 15555 922621 1901 complete sound (by decide) (by decide) (by decide) state454 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block455 : Good 924575 926464 := @checked primes 7119110 924575 1889 complete sound (by decide) (by decide) (by decide) state455 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state456 : oddCount 7134596 = 926411 := @advance primes 4000 16 10 7119110 15486 924522 1889 complete sound (by decide) (by decide) (by decide) state455 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block456 : Good 926464 928367 := @checked primes 7134596 926464 1903 complete sound (by decide) (by decide) (by decide) state456 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state457 : oddCount 7150166 = 928314 := @advance primes 4000 16 10 7134596 15570 926411 1903 complete sound (by decide) (by decide) (by decide) state456 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block457 : Good 928367 930251 := @checked primes 7150166 928367 1884 complete sound (by decide) (by decide) (by decide) state457 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state458 : oddCount 7165685 = 930198 := @advance primes 4000 16 10 7150166 15519 928314 1884 complete sound (by decide) (by decide) (by decide) state457 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block458 : Good 930251 932183 := @checked primes 7165685 930251 1932 complete sound (by decide) (by decide) (by decide) state458 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state459 : oddCount 7181204 = 932130 := @advance primes 4000 16 10 7165685 15519 930198 1932 complete sound (by decide) (by decide) (by decide) state458 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block459 : Good 932183 934084 := @checked primes 7181204 932183 1901 complete sound (by decide) (by decide) (by decide) state459 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state460 : oddCount 7196714 = 934031 := @advance primes 4000 16 10 7181204 15510 932130 1901 complete sound (by decide) (by decide) (by decide) state459 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block460 : Good 934084 935963 := @checked primes 7196714 934084 1879 complete sound (by decide) (by decide) (by decide) state460 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state461 : oddCount 7212318 = 935910 := @advance primes 4000 16 10 7196714 15604 934031 1879 complete sound (by decide) (by decide) (by decide) state460 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block461 : Good 935963 937838 := @checked primes 7212318 935963 1875 complete sound (by decide) (by decide) (by decide) state461 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state462 : oddCount 7227774 = 937785 := @advance primes 4000 16 10 7212318 15456 935910 1875 complete sound (by decide) (by decide) (by decide) state461 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block462 : Good 937838 939718 := @checked primes 7227774 937838 1880 complete sound (by decide) (by decide) (by decide) state462 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state463 : oddCount 7243293 = 939665 := @advance primes 4000 16 10 7227774 15519 937785 1880 complete sound (by decide) (by decide) (by decide) state462 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block463 : Good 939718 941569 := @checked primes 7243293 939718 1851 complete sound (by decide) (by decide) (by decide) state463 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state464 : oddCount 7258841 = 941516 := @advance primes 4000 16 10 7243293 15548 939665 1851 complete sound (by decide) (by decide) (by decide) state463 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block464 : Good 941569 943460 := @checked primes 7258841 941569 1891 complete sound (by decide) (by decide) (by decide) state464 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state465 : oddCount 7274433 = 943407 := @advance primes 4000 16 10 7258841 15592 941516 1891 complete sound (by decide) (by decide) (by decide) state464 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block465 : Good 943460 945379 := @checked primes 7274433 943460 1919 complete sound (by decide) (by decide) (by decide) state465 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state466 : oddCount 7290015 = 945326 := @advance primes 4000 16 10 7274433 15582 943407 1919 complete sound (by decide) (by decide) (by decide) state465 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block466 : Good 945379 947260 := @checked primes 7290015 945379 1881 complete sound (by decide) (by decide) (by decide) state466 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state467 : oddCount 7305596 = 947207 := @advance primes 4000 16 10 7290015 15581 945326 1881 complete sound (by decide) (by decide) (by decide) state466 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block467 : Good 947260 949116 := @checked primes 7305596 947260 1856 complete sound (by decide) (by decide) (by decide) state467 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state468 : oddCount 7321113 = 949063 := @advance primes 4000 16 10 7305596 15517 947207 1856 complete sound (by decide) (by decide) (by decide) state467 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block468 : Good 949116 950992 := @checked primes 7321113 949116 1876 complete sound (by decide) (by decide) (by decide) state468 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state469 : oddCount 7336691 = 950939 := @advance primes 4000 16 10 7321113 15578 949063 1876 complete sound (by decide) (by decide) (by decide) state468 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block469 : Good 950992 952888 := @checked primes 7336691 950992 1896 complete sound (by decide) (by decide) (by decide) state469 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state470 : oddCount 7352318 = 952835 := @advance primes 4000 16 10 7336691 15627 950939 1896 complete sound (by decide) (by decide) (by decide) state469 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block470 : Good 952888 954794 := @checked primes 7352318 952888 1906 complete sound (by decide) (by decide) (by decide) state470 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state471 : oddCount 7367891 = 954741 := @advance primes 4000 16 10 7352318 15573 952835 1906 complete sound (by decide) (by decide) (by decide) state470 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block471 : Good 954794 956686 := @checked primes 7367891 954794 1892 complete sound (by decide) (by decide) (by decide) state471 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state472 : oddCount 7383521 = 956633 := @advance primes 4000 16 10 7367891 15630 954741 1892 complete sound (by decide) (by decide) (by decide) state471 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block472 : Good 956686 958587 := @checked primes 7383521 956686 1901 complete sound (by decide) (by decide) (by decide) state472 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state473 : oddCount 7399013 = 958534 := @advance primes 4000 16 10 7383521 15492 956633 1901 complete sound (by decide) (by decide) (by decide) state472 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block473 : Good 958587 960471 := @checked primes 7399013 958587 1884 complete sound (by decide) (by decide) (by decide) state473 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state474 : oddCount 7414598 = 960418 := @advance primes 4000 16 10 7399013 15585 958534 1884 complete sound (by decide) (by decide) (by decide) state473 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block474 : Good 960471 962364 := @checked primes 7414598 960471 1893 complete sound (by decide) (by decide) (by decide) state474 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state475 : oddCount 7430193 = 962311 := @advance primes 4000 16 10 7414598 15595 960418 1893 complete sound (by decide) (by decide) (by decide) state474 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block475 : Good 962364 964232 := @checked primes 7430193 962364 1868 complete sound (by decide) (by decide) (by decide) state475 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state476 : oddCount 7445745 = 964179 := @advance primes 4000 16 10 7430193 15552 962311 1868 complete sound (by decide) (by decide) (by decide) state475 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block476 : Good 964232 966089 := @checked primes 7445745 964232 1857 complete sound (by decide) (by decide) (by decide) state476 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state477 : oddCount 7461246 = 966036 := @advance primes 4000 16 10 7445745 15501 964179 1857 complete sound (by decide) (by decide) (by decide) state476 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block477 : Good 966089 967994 := @checked primes 7461246 966089 1905 complete sound (by decide) (by decide) (by decide) state477 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state478 : oddCount 7476753 = 967941 := @advance primes 4000 16 10 7461246 15507 966036 1905 complete sound (by decide) (by decide) (by decide) state477 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block478 : Good 967994 969815 := @checked primes 7476753 967994 1821 complete sound (by decide) (by decide) (by decide) state478 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state479 : oddCount 7492263 = 969762 := @advance primes 4000 16 10 7476753 15510 967941 1821 complete sound (by decide) (by decide) (by decide) state478 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block479 : Good 969815 971690 := @checked primes 7492263 969815 1875 complete sound (by decide) (by decide) (by decide) state479 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state480 : oddCount 7507841 = 971637 := @advance primes 4000 16 10 7492263 15578 969762 1875 complete sound (by decide) (by decide) (by decide) state479 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block480 : Good 971690 973589 := @checked primes 7507841 971690 1899 complete sound (by decide) (by decide) (by decide) state480 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state481 : oddCount 7523321 = 973536 := @advance primes 4000 16 10 7507841 15480 971637 1899 complete sound (by decide) (by decide) (by decide) state480 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block481 : Good 973589 975456 := @checked primes 7523321 973589 1867 complete sound (by decide) (by decide) (by decide) state481 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state482 : oddCount 7538766 = 975403 := @advance primes 4000 16 10 7523321 15445 973536 1867 complete sound (by decide) (by decide) (by decide) state481 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block482 : Good 975456 977316 := @checked primes 7538766 975456 1860 complete sound (by decide) (by decide) (by decide) state482 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state483 : oddCount 7554258 = 977263 := @advance primes 4000 16 10 7538766 15492 975403 1860 complete sound (by decide) (by decide) (by decide) state482 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block483 : Good 977316 979190 := @checked primes 7554258 977316 1874 complete sound (by decide) (by decide) (by decide) state483 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state484 : oddCount 7569746 = 979137 := @advance primes 4000 16 10 7554258 15488 977263 1874 complete sound (by decide) (by decide) (by decide) state483 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block484 : Good 979190 981094 := @checked primes 7569746 979190 1904 complete sound (by decide) (by decide) (by decide) state484 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state485 : oddCount 7585326 = 981041 := @advance primes 4000 16 10 7569746 15580 979137 1904 complete sound (by decide) (by decide) (by decide) state484 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block485 : Good 981094 982927 := @checked primes 7585326 981094 1833 complete sound (by decide) (by decide) (by decide) state485 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state486 : oddCount 7600875 = 982874 := @advance primes 4000 16 10 7585326 15549 981041 1833 complete sound (by decide) (by decide) (by decide) state485 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block486 : Good 982927 984809 := @checked primes 7600875 982927 1882 complete sound (by decide) (by decide) (by decide) state486 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state487 : oddCount 7616363 = 984756 := @advance primes 4000 16 10 7600875 15488 982874 1882 complete sound (by decide) (by decide) (by decide) state486 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block487 : Good 984809 986712 := @checked primes 7616363 984809 1903 complete sound (by decide) (by decide) (by decide) state487 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state488 : oddCount 7631945 = 986659 := @advance primes 4000 16 10 7616363 15582 984756 1903 complete sound (by decide) (by decide) (by decide) state487 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block488 : Good 986712 988607 := @checked primes 7631945 986712 1895 complete sound (by decide) (by decide) (by decide) state488 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state489 : oddCount 7647518 = 988554 := @advance primes 4000 16 10 7631945 15573 986659 1895 complete sound (by decide) (by decide) (by decide) state488 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block489 : Good 988607 990491 := @checked primes 7647518 988607 1884 complete sound (by decide) (by decide) (by decide) state489 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state490 : oddCount 7663076 = 990438 := @advance primes 4000 16 10 7647518 15558 988554 1884 complete sound (by decide) (by decide) (by decide) state489 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block490 : Good 990491 992372 := @checked primes 7663076 990491 1881 complete sound (by decide) (by decide) (by decide) state490 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state491 : oddCount 7678725 = 992319 := @advance primes 4000 16 10 7663076 15649 990438 1881 complete sound (by decide) (by decide) (by decide) state490 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block491 : Good 992372 994220 := @checked primes 7678725 992372 1848 complete sound (by decide) (by decide) (by decide) state491 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state492 : oddCount 7694216 = 994167 := @advance primes 4000 16 10 7678725 15491 992319 1848 complete sound (by decide) (by decide) (by decide) state491 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block492 : Good 994220 996074 := @checked primes 7694216 994220 1854 complete sound (by decide) (by decide) (by decide) state492 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state493 : oddCount 7709801 = 996021 := @advance primes 4000 16 10 7694216 15585 994167 1854 complete sound (by decide) (by decide) (by decide) state492 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block493 : Good 996074 997916 := @checked primes 7709801 996074 1842 complete sound (by decide) (by decide) (by decide) state493 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state494 : oddCount 7725300 = 997863 := @advance primes 4000 16 10 7709801 15499 996021 1842 complete sound (by decide) (by decide) (by decide) state493 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block494 : Good 997916 999798 := @checked primes 7725300 997916 1882 complete sound (by decide) (by decide) (by decide) state494 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem state495 : oddCount 7740774 = 999745 := @advance primes 4000 16 10 7725300 15474 997863 1882 complete sound (by decide) (by decide) (by decide) state494 (by decide +kernel)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem block495 : Good 999798 1000000 := @checked primes 7740774 999798 202 complete sound (by decide) (by decide) (by decide) state495 (by decide +kernel)
private theorem covered : Good 5001 1000000 := (join (join (join (join (join (join (join (join block0 (join block1 block2)) (join (join block3 block4) (join block5 block6))) (join (join (join block7 block8) (join block9 block10)) (join (join block11 block12) (join block13 block14)))) (join (join (join (join block15 block16) (join block17 block18)) (join (join block19 block20) (join block21 block22))) (join (join (join block23 block24) (join block25 block26)) (join (join block27 block28) (join block29 block30))))) (join (join (join (join block31 (join block32 block33)) (join (join block34 block35) (join block36 block37))) (join (join (join block38 block39) (join block40 block41)) (join (join block42 block43) (join block44 block45)))) (join (join (join (join block46 block47) (join block48 block49)) (join (join block50 block51) (join block52 block53))) (join (join (join block54 block55) (join block56 block57)) (join (join block58 block59) (join block60 block61)))))) (join (join (join (join (join block62 (join block63 block64)) (join (join block65 block66) (join block67 block68))) (join (join (join block69 block70) (join block71 block72)) (join (join block73 block74) (join block75 block76)))) (join (join (join (join block77 block78) (join block79 block80)) (join (join block81 block82) (join block83 block84))) (join (join (join block85 block86) (join block87 block88)) (join (join block89 block90) (join block91 block92))))) (join (join (join (join block93 (join block94 block95)) (join (join block96 block97) (join block98 block99))) (join (join (join block100 block101) (join block102 block103)) (join (join block104 block105) (join block106 block107)))) (join (join (join (join block108 block109) (join block110 block111)) (join (join block112 block113) (join block114 block115))) (join (join (join block116 block117) (join block118 block119)) (join (join block120 block121) (join block122 block123))))))) (join (join (join (join (join (join block124 (join block125 block126)) (join (join block127 block128) (join block129 block130))) (join (join (join block131 block132) (join block133 block134)) (join (join block135 block136) (join block137 block138)))) (join (join (join (join block139 block140) (join block141 block142)) (join (join block143 block144) (join block145 block146))) (join (join (join block147 block148) (join block149 block150)) (join (join block151 block152) (join block153 block154))))) (join (join (join (join block155 (join block156 block157)) (join (join block158 block159) (join block160 block161))) (join (join (join block162 block163) (join block164 block165)) (join (join block166 block167) (join block168 block169)))) (join (join (join (join block170 block171) (join block172 block173)) (join (join block174 block175) (join block176 block177))) (join (join (join block178 block179) (join block180 block181)) (join (join block182 block183) (join block184 block185)))))) (join (join (join (join (join block186 (join block187 block188)) (join (join block189 block190) (join block191 block192))) (join (join (join block193 block194) (join block195 block196)) (join (join block197 block198) (join block199 block200)))) (join (join (join (join block201 block202) (join block203 block204)) (join (join block205 block206) (join block207 block208))) (join (join (join block209 block210) (join block211 block212)) (join (join block213 block214) (join block215 block216))))) (join (join (join (join block217 (join block218 block219)) (join (join block220 block221) (join block222 block223))) (join (join (join block224 block225) (join block226 block227)) (join (join block228 block229) (join block230 block231)))) (join (join (join (join block232 block233) (join block234 block235)) (join (join block236 block237) (join block238 block239))) (join (join (join block240 block241) (join block242 block243)) (join (join block244 block245) (join block246 block247)))))))) (join (join (join (join (join (join (join block248 (join block249 block250)) (join (join block251 block252) (join block253 block254))) (join (join (join block255 block256) (join block257 block258)) (join (join block259 block260) (join block261 block262)))) (join (join (join (join block263 block264) (join block265 block266)) (join (join block267 block268) (join block269 block270))) (join (join (join block271 block272) (join block273 block274)) (join (join block275 block276) (join block277 block278))))) (join (join (join (join block279 (join block280 block281)) (join (join block282 block283) (join block284 block285))) (join (join (join block286 block287) (join block288 block289)) (join (join block290 block291) (join block292 block293)))) (join (join (join (join block294 block295) (join block296 block297)) (join (join block298 block299) (join block300 block301))) (join (join (join block302 block303) (join block304 block305)) (join (join block306 block307) (join block308 block309)))))) (join (join (join (join (join block310 (join block311 block312)) (join (join block313 block314) (join block315 block316))) (join (join (join block317 block318) (join block319 block320)) (join (join block321 block322) (join block323 block324)))) (join (join (join (join block325 block326) (join block327 block328)) (join (join block329 block330) (join block331 block332))) (join (join (join block333 block334) (join block335 block336)) (join (join block337 block338) (join block339 block340))))) (join (join (join (join block341 (join block342 block343)) (join (join block344 block345) (join block346 block347))) (join (join (join block348 block349) (join block350 block351)) (join (join block352 block353) (join block354 block355)))) (join (join (join (join block356 block357) (join block358 block359)) (join (join block360 block361) (join block362 block363))) (join (join (join block364 block365) (join block366 block367)) (join (join block368 block369) (join block370 block371))))))) (join (join (join (join (join (join block372 (join block373 block374)) (join (join block375 block376) (join block377 block378))) (join (join (join block379 block380) (join block381 block382)) (join (join block383 block384) (join block385 block386)))) (join (join (join (join block387 block388) (join block389 block390)) (join (join block391 block392) (join block393 block394))) (join (join (join block395 block396) (join block397 block398)) (join (join block399 block400) (join block401 block402))))) (join (join (join (join block403 (join block404 block405)) (join (join block406 block407) (join block408 block409))) (join (join (join block410 block411) (join block412 block413)) (join (join block414 block415) (join block416 block417)))) (join (join (join (join block418 block419) (join block420 block421)) (join (join block422 block423) (join block424 block425))) (join (join (join block426 block427) (join block428 block429)) (join (join block430 block431) (join block432 block433)))))) (join (join (join (join (join block434 (join block435 block436)) (join (join block437 block438) (join block439 block440))) (join (join (join block441 block442) (join block443 block444)) (join (join block445 block446) (join block447 block448)))) (join (join (join (join block449 block450) (join block451 block452)) (join (join block453 block454) (join block455 block456))) (join (join (join block457 block458) (join block459 block460)) (join (join block461 block462) (join block463 block464))))) (join (join (join (join block465 (join block466 block467)) (join (join block468 block469) (join block470 block471))) (join (join (join block472 block473) (join block474 block475)) (join (join block476 block477) (join block478 block479)))) (join (join (join (join block480 block481) (join block482 block483)) (join (join block484 block485) (join block486 block487))) (join (join (join block488 block489) (join block490 block491)) (join (join block492 block493) (join block494 block495)))))))))
end OMA.SymmetricSums

open OMA.SymmetricSums in
theorem OMA.solution : OMA.R_oeis_a269043_R1_H2_R1.H1 := by
  intro N hlo hhi
  exact covered N (by omega) hhi
