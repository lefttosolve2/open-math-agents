import Mathlib

/-! Finite packing of primitive Fibonacci divisors from the two cofactors of a
reciprocal-square pair. The existence of the large primitive recipients in the
asymptotic application is a separate number-theoretic estimate. -/

namespace FibonacciRecipientPacking

def SmallDivisors (m Y : ℕ) : Finset ℕ := m.divisors.filter (· ≤ Y)

def PrimitiveAt (q j : ℕ) : Prop :=
  0 < j ∧ q ∣ j.fib ∧ ∀ k, 0 < k → k < j → ¬ q ∣ k.fib

theorem PrimitiveAt.unique {q j k : ℕ} (h : PrimitiveAt q j) (g : PrimitiveAt q k) : j=k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact ((g.2.2 j h.1 lt) h.2.1).elim
  · exact eq
  · exact ((h.2.2 k g.1 gt) g.2.1).elim

/-- The Fibonacci cofactors at the two odd multiples of three six apart have only 2 in common. -/
theorem fibonacci_cofactors_gcd (k : ℕ) :
    Nat.gcd (6*k+3).fib (6*k+9).fib = 2 := by
  rw [← Nat.fib_gcd]
  have eq : Nat.gcd (6*k+3) (6*k+9) = 3 := by
    rw [show 6*k+9 = 6+(6*k+3) by omega, Nat.gcd_add_self_right, Nat.gcd_comm,
      Nat.gcd_rec, show (6*k+3)%6 = 3 by omega]
    decide
  rw [eq]
  decide

private theorem divides_full_index {q k m : ℕ} (hk : k ∣ m)
    (h : PrimitiveAt q (m/k)) : q ∣ m.fib :=
  h.2.1.trans (Nat.fib_dvd _ _ (Nat.div_dvd_of_dvd hk))

private theorem cancel_complement {m : ℕ} (hm : 0 < m) {x y : ℕ} (hx : x ∣ m) (hy : y ∣ m)
    (h : m/x=m/y) : x=y := by
  have e₁ := Nat.div_mul_cancel hx
  have e₂ := Nat.div_mul_cancel hy
  have pos : 0 < m/x := Nat.div_pos (Nat.le_of_dvd hm hx) (Nat.pos_of_dvd_of_pos hx hm)
  apply Nat.eq_of_mul_eq_mul_left pos
  calc m/x*x=m := e₁
       _=m/y*y := e₂.symm
       _=m/x*y := by rw [h]

/-- Different complementary divisors require different recipients. A prime shared by the two
cofactors would divide their gcd, which equals 2. -/
theorem two_cofactor_budget (k Y : ℕ) (S : Finset ℕ) (large : ∀ q ∈ S, 2 < q)
    (left : ∀ x ∈ SmallDivisors (6*k+3) Y, ∃ q ∈ S, PrimitiveAt q ((6*k+3)/x))
    (right : ∀ x ∈ SmallDivisors (6*k+9) Y, ∃ q ∈ S, PrimitiveAt q ((6*k+9)/x)) :
    (SmallDivisors (6*k+3) Y).card + (SmallDivisors (6*k+9) Y).card ≤ S.card := by
  classical
  let A := {x // x ∈ SmallDivisors (6*k+3) Y}
  let B := {x // x ∈ SmallDivisors (6*k+9) Y}
  let : Fintype A := inferInstanceAs (Fintype ↥(SmallDivisors (6*k+3) Y))
  let : Fintype B := inferInstanceAs (Fintype ↥(SmallDivisors (6*k+9) Y))
  let f (x : A) := (left x.val x.property).choose
  let g (x : B) := (right x.val x.property).choose
  have hf (x : A) := (left x.val x.property).choose_spec
  have hg (x : B) := (right x.val x.property).choose_spec
  have da (x : A) : x.val ∣ 6*k+3 := (Nat.mem_divisors.mp (Finset.mem_filter.mp x.property).1).1
  have db (x : B) : x.val ∣ 6*k+9 := (Nat.mem_divisors.mp (Finset.mem_filter.mp x.property).1).1
  let join : A ⊕ B → {q // q ∈ S} := Sum.elim
    (fun x => ⟨f x,(hf x).1⟩) (fun y => ⟨g y,(hg y).1⟩)
  have distinct (x : A) (y : B) : f x ≠ g y := by
    intro e
    have ha : f x ∣ (6*k+3).fib := divides_full_index (da x) (hf x).2
    have hb : g y ∣ (6*k+9).fib := divides_full_index (db y) (hg y).2
    rw [←e] at hb
    have h := Nat.dvd_gcd ha hb
    rw [fibonacci_cofactors_gcd] at h
    exact (large (f x) (hf x).1).not_ge (Nat.le_of_dvd (by decide) h)
  have inj : Function.Injective join := by
    rintro (x|x) (y|y) h
    · have eq : f x = f y := congrArg Subtype.val h
      have a : PrimitiveAt (f x) ((6*k+3)/x.val) := (hf x).2
      rw [eq] at a
      exact congrArg Sum.inl (Subtype.ext (cancel_complement (by omega) (da x) (da y) (a.unique (hf y).2)))
    · exact ((distinct x y) (congrArg Subtype.val h)).elim
    · exact ((distinct y x) (congrArg Subtype.val h.symm)).elim
    · have eq : g x=g y := congrArg Subtype.val h
      have a : PrimitiveAt (g x) ((6*k+9)/x.val) := (hg x).2
      rw [eq] at a
      exact congrArg Sum.inr (Subtype.ext (cancel_complement (by omega) (db x) (db y) (a.unique (hg y).2)))
  simpa [A,B] using Fintype.card_le_of_injective join inj

/-- Every odd prime recipient of either original square row is 1 modulo 4. -/
theorem square_row_mod_four {q x : ℕ} (prime : q.Prime) (large : 2 < q)
    (h : q ∣ x^2 + 1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨prime⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^2+1) q).mpr h
  push_cast at hz
  have square : IsSquare (-1 : ZMod q) := by
    refine ⟨(x : ZMod q),?_⟩
    rw [←sq]
    linear_combination -hz
  have residue := ZMod.exists_sq_eq_neg_one_iff.mp square
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨a,ha⟩ := odd
  omega

def smallDivisorCount (m Y : ℕ) : ℕ := (SmallDivisors m Y).card

private theorem prod_pos_of_two_le (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : 0 < l.prod := by
  induction l with
  | nil => decide
  | cons p l ih =>
    exact Nat.mul_pos (by have := hl p (by simp); omega) (ih (fun q hq => hl q (by simp [hq])))

private theorem length_lt_divisors (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) :
    l.length < l.prod.divisors.card := by
  induction l with
  | nil => decide
  | cons p l ih =>
    have low := hl p (by simp)
    have rest (q) (hq : q ∈ l) : 2 ≤ q := hl q (by simp [hq])
    have pos := prod_pos_of_two_le l rest
    have big : l.prod < p*l.prod := by nlinarith
    have nonzero : p*l.prod ≠ 0 := by omega
    have dvd : l.prod ∣ p*l.prod := dvd_mul_left _ _
    have sub : insert (p*l.prod) l.prod.divisors ⊆ (p*l.prod).divisors := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl,nonzero⟩
      · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hz).1.trans dvd,nonzero⟩
    have absent : p*l.prod ∉ l.prod.divisors :=
      fun hz => big.not_ge (Nat.le_of_dvd pos (Nat.mem_divisors.mp hz).1)
    have cap := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem absent] at cap
    simp only [List.length_cons,List.prod_cons]
    have := ih rest
    omega

private theorem block_large {m Y : ℕ} (hm : 0 < m) (l : List ℕ)
    (hl : ∀ p ∈ l, 2 ≤ p) (dvd : l.prod ∣ m) (room : smallDivisorCount m Y ≤ l.length) :
    Y < l.prod := by
  by_contra! low
  have sub : l.prod.divisors ⊆ m.divisors.filter (· ≤ Y) := by
    intro z hz
    have h := Nat.mem_divisors.mp hz
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1.trans dvd,hm.ne'⟩,
      (Nat.le_of_dvd (prod_pos_of_two_le l hl) h.1).trans low⟩
  exact (length_lt_divisors l hl).not_ge ((Finset.card_le_card sub).trans room)

private theorem block_product {m Y : ℕ} (hm : 0 < m) (b : ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, 2 ≤ p) (dvd : l.prod ∣ m)
    (room : b * smallDivisorCount m Y ≤ l.length) : (Y+1)^b ≤ l.prod := by
  induction b generalizing l with
  | zero => rw [pow_zero]; exact prod_pos_of_two_le l hl
  | succ b ih =>
    let k := smallDivisorCount m Y
    let first := l.take k
    let rest := l.drop k
    have parts : first.prod * rest.prod = l.prod := by
      rw [←List.prod_append]; simp [first,rest]
    have hfirst (p) (hp : p ∈ first) : 2 ≤ p := hl p (List.mem_of_mem_take hp)
    have hrest (p) (hp : p ∈ rest) : 2 ≤ p := hl p (List.mem_of_mem_drop hp)
    have firstD : first.prod ∣ m := (show first.prod ∣ l.prod from ⟨rest.prod,parts.symm⟩).trans dvd
    have restD : rest.prod ∣ m := (show rest.prod ∣ l.prod from ⟨first.prod,by rw [mul_comm]; exact parts.symm⟩).trans dvd
    change (b+1)*k ≤ l.length at room
    rw [Nat.succ_mul] at room
    have hk : k ≤ l.length := by omega
    have len : first.length=k := by simp [first,Nat.min_eq_left hk]
    have big := block_large hm first hfirst firstD len.ge
    have rem : b*k ≤ rest.length := by simp only [rest,List.length_drop]; omega
    have remain := ih rest hrest restD rem
    rw [pow_succ',←parts]
    exact Nat.mul_le_mul big remain

/-- If m ≤ Y^b, its number of prime factors counted with multiplicity is
strictly below b times its number of divisors up to Y. -/
theorem primeFactorMultiplicity_lt {m Y b : ℕ} (hm : 0 < m) (hb : 0 < b) (hsize : m ≤ Y^b) :
    m.primeFactorsList.length < b * smallDivisorCount m Y := by
  by_contra! long
  have prod := Nat.prod_primeFactorsList hm.ne'
  have h := block_product hm b m.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    (by rw [prod]) long
  rw [prod] at h
  exact (Nat.pow_lt_pow_left (show Y<Y+1 by omega) hb.ne').not_ge (h.trans hsize)

theorem two_multiplicities_le_1588 {m n Y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmY : m ≤ Y^30) (hnY : n ≤ Y^30) (budget : smallDivisorCount m Y + smallDivisorCount n Y ≤ 53) :
    m.primeFactorsList.length+n.primeFactorsList.length ≤ 1588 := by
  have a := primeFactorMultiplicity_lt hm (by decide : 0 < 30) hmY
  have b := primeFactorMultiplicity_lt hn (by decide : 0 < 30) hnY
  omega


/-- Allocate at most 57 repeated odd primes, reserving at least four, to the
primitive divisors of the two neighboring Fibonacci indices. -/
theorem reciprocal_square_divisor_budget (k Y : ℕ) (S reserved : Finset ℕ)
    (cap : S.card ≤ 57) (included : reserved ⊆ S) (four : 4 ≤ reserved.card)
    (large : ∀ q ∈ S \ reserved, 2 < q)
    (left : ∀ d ∈ SmallDivisors (6*k+3) Y,
      ∃ q ∈ S \ reserved, PrimitiveAt q ((6*k+3)/d))
    (right : ∀ d ∈ SmallDivisors (6*k+9) Y,
      ∃ q ∈ S \ reserved, PrimitiveAt q ((6*k+9)/d)) :
    smallDivisorCount (6*k+3) Y + smallDivisorCount (6*k+9) Y ≤ 53 := by
  have h := two_cofactor_budget k Y (S \ reserved) large left right
  rw [Finset.card_sdiff_of_subset included] at h
  change (SmallDivisors _ _).card + (SmallDivisors _ _).card ≤ _
  omega

/-- Each truncated divisor of the 3-free part gives a different divisor for
every power of 3 from one through the full 3-part. -/
theorem three_part_divisor_count {h v Y Z : ℕ} (hh : 0 < h) (free : ¬3 ∣ h)
    (size : 3^v * Z ≤ Y) :
    (v+1) * smallDivisorCount h Z ≤ smallDivisorCount (3^v*h) Y := by
  classical
  let A := ↥(SmallDivisors h Z)
  let B := ↥(SmallDivisors (3^v*h) Y)
  let : Fintype A := inferInstanceAs (Fintype ↥(SmallDivisors h Z))
  let : Fintype B := inferInstanceAs (Fintype ↥(SmallDivisors (3^v*h) Y))
  have dvd (d : A) : d.val ∣ h := (Nat.mem_divisors.mp (Finset.mem_filter.mp d.property).1).1
  have le (d : A) : d.val ≤ Z := (Finset.mem_filter.mp d.property).2
  let f (z : Fin (v+1) × A) : B := ⟨3^z.1.val*z.2.val,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul (pow_dvd_pow _ (by have := z.1.isLt; omega)) (dvd z.2),by positivity⟩,
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by have := z.1.isLt; omega)) (le z.2)).trans size⟩⟩
  have val (z : Fin (v+1) × A) : ((f z).val).factorization 3 = z.1.val := by
    have h3 : ¬ 3 ∣ z.2.val := fun d => free (d.trans (dvd z.2))
    change (3^z.1.val*z.2.val).factorization 3 = z.1.val
    rw [Nat.factorization_mul (by positivity) (Nat.pos_of_dvd_of_pos (dvd z.2) hh).ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h3,add_zero]
    simp [Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have e : i.val = j.val := (val (i,x)).symm.trans ((congrArg (fun z : B => z.val.factorization 3) eq).trans (val (j,y)))
    have ij := Fin.ext e
    subst j
    have vxy : 3^i.val*x.val = 3^i.val*y.val := congrArg Subtype.val eq
    have xy : x=y := Subtype.ext (Nat.eq_of_mul_eq_mul_left (by positivity) vxy)
    rw [xy]
  simpa [A,B,smallDivisorCount] using Fintype.card_le_of_injective f inj

private theorem three_mul_length {v h : ℕ} (hh : 0 < h) :
    (3^v*h).primeFactorsList.length = v+h.primeFactorsList.length := by
  have perm := Nat.perm_primeFactorsList_mul (a:=3^v) (b:=h) (by positivity) hh.ne'
  simpa [Nat.Prime.primeFactorsList_pow (by decide : Nat.Prime 3)] using perm.length_eq

private theorem smallDivisorCount_pos {h Z : ℕ} (hh : 0 < h) (hZ : 0 < Z) : 0 < smallDivisorCount h Z :=
  Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hh.ne'⟩,hZ⟩⟩

/-- The two positive 3-adic valuations improve the multiplicity cap to 781.
The two cutoff hypotheses preserve all copies of the smaller divisors. -/
theorem two_multiplicities_le_781 {v w h k Y Z : ℕ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (hsize : h ≤ Z^30) (ksize : k ≤ Z^30)
    (budget : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ 53) :
    (3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length ≤ 781 := by
  let d := smallDivisorCount h Z
  let e := smallDivisorCount k Z
  have hd : 1 ≤ d := smallDivisorCount_pos hh hZ
  have he : 1 ≤ e := smallDivisorCount_pos hk hZ
  have alloc : (v+1)*d + (w+1)*e ≤ 53 :=
    (Nat.add_le_add (three_part_divisor_count hh fh vZ) (three_part_divisor_count hk fk wZ)).trans budget
  have sum : 2*(d+e) ≤ 53 := by
    calc 2*(d+e) = 2*d+2*e := by ring
         _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_right d (by omega : 2 ≤ v+1))
           (Nat.mul_le_mul_right e (by omega : 2 ≤ w+1))).trans alloc
  have add_bound (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) : x+y-1 ≤ x*y := by
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y => simp only [Nat.succ_mul,Nat.mul_succ]; omega
  have a := add_bound v d hv hd
  have b := add_bound w e hw he
  have ah : h.primeFactorsList.length < 30*d := primeFactorMultiplicity_lt hh (by decide) hsize
  have ak : k.primeFactorsList.length < 30*e := primeFactorMultiplicity_lt hk (by decide) ksize
  rw [three_mul_length hh,three_mul_length hk]
  simp only [Nat.add_mul,one_mul] at alloc
  omega


private theorem prod_le_common_power (l : List ℕ) (q : ℕ) (le : ∀ p∈l, p ≤ q) :
    l.prod ≤ q^l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (le p (by simp)) (ih (fun z hz => le z (by simp [hz])))

private theorem sorted_cross_power (l r : List ℕ) (le : ∀ p∈l, ∀ q∈r, p ≤ q) :
    l.prod^r.length ≤ r.prod^l.length := by
  induction r with
  | nil => simp
  | cons q r ih =>
    simp only [List.length_cons,pow_succ',List.prod_cons,mul_pow]
    exact Nat.mul_le_mul (prod_le_common_power l q (fun p hp => le p hp q (by simp)))
      (ih (fun p hp z hz => le p hp z (by simp [hz])))

private theorem prefix_geometric_mean (f : List ℕ) (sorted : f.Pairwise (· ≤ ·)) (k : ℕ) :
    (f.take k).prod^f.length ≤ f.prod^(f.take k).length := by
  let l := f.take k
  let r := f.drop k
  have parts : l ++ r = f := List.take_append_drop _ _
  have pair : (l ++ r).Pairwise (· ≤ ·) := parts ▸ sorted
  have cross := sorted_cross_power l r (List.pairwise_append.mp pair).2.2
  change l.prod^f.length ≤ f.prod^l.length
  rw [←parts,List.length_append,List.prod_append,pow_add,mul_pow]
  exact Nat.mul_le_mul_left _ cross

/-- Fractional cutoff exponents via the geometric mean of the smallest prime factors. -/
theorem primeFactorMultiplicity_fraction {m Y b d : ℕ} (hm : 0 < m) (hY : 0 < Y)
    (hd : 0 < d) (db : d ≤ b) (size : m^d ≤ Y^b) :
    d * m.primeFactorsList.length < b * smallDivisorCount m Y := by
  let f := m.primeFactorsList
  let k := smallDivisorCount m Y
  have hk : 0 < k := smallDivisorCount_pos hm hY
  by_cases short : f.length < k
  · exact (Nat.mul_lt_mul_of_pos_left short hd).trans_le (Nat.mul_le_mul_right k db)
  have fits : k ≤ f.length := by omega
  let l := f.take k
  let r := f.drop k
  have len : l.length = k := by simp [l,Nat.min_eq_left fits]
  have ident : l++r=f := by simp [l,r]
  have fg : f.prod=m := Nat.prod_primeFactorsList hm.ne'
  have lr : l.prod*r.prod = m := by rw [←List.prod_append,ident,fg]
  have low : Y < l.prod := block_large hm l
    (fun p hp => (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hp)).two_le)
    ⟨r.prod,lr.symm⟩ len.ge
  have pow_bound : (Y+1)^f.length ≤ m^k := by
    calc (Y+1)^f.length ≤ l.prod^f.length := Nat.pow_le_pow_left low _
         _ ≤ _ := by
           rw [←fg,←len]
           exact prefix_geometric_mean f (Nat.primeFactorsList_sorted m).pairwise k
  have bound : ((Y+1)^f.length)^d ≤ (Y^b)^k := (Nat.pow_le_pow_left pow_bound d).trans (by
    rw [←pow_mul,Nat.mul_comm k d,pow_mul]
    exact Nat.pow_le_pow_left size k)
  change d*f.length < b*k
  by_contra! many
  have pos : 0 < d*f.length := Nat.mul_pos hd (hk.trans_le fits)
  have lower := Nat.pow_le_pow_right hY many
  have strict := Nat.pow_lt_pow_left (show Y < Y+1 by omega) pos.ne'
  rw [←pow_mul,Nat.mul_comm f.length d,←pow_mul] at bound
  omega

private theorem smallDivisorCount_mono {g h Z : ℕ} (hh : 0 < h) (dvd : g ∣ h) :
    smallDivisorCount g Z ≤ smallDivisorCount h Z := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hd,le⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans dvd,hh.ne'⟩,le⟩

set_option exponentiation.threshold 800 in
/-- At the extremal allocation, the cofactor with 737 prime factors is a prime power. -/
theorem extremal_cofactor_is_prime_power {h Z : ℕ} (hh : 0 < h) (hZ : 0 < Z)
    (size : h^2 ≤ Z^59) (len : h.primeFactorsList.length = 737)
    (card : smallDivisorCount h Z ≤ 25) : ∃ p : ℕ, p.Prime ∧ h = p^737 := by
  let f := h.primeFactorsList
  have fg : f.prod = h := Nat.prod_primeFactorsList hh.ne'
  have allPrime (q) (hq : q ∈ f) : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have allSmall (q) (hq : q ∈ f) : q ≤ Z := by
    by_contra! big
    have prime := allPrime q hq
    have dvd := Nat.dvd_of_mem_primeFactorsList hq
    obtain ⟨g,eq⟩ := dvd
    have hg : 0 < g := by by_contra! z; simp [show g=0 by omega] at eq; omega
    have gd : g ∣ h := eq ▸ dvd_mul_left _ _
    have gsize : g^2 ≤ Z^57 := by
      by_contra! large
      have a : Z^2*Z^57 < q^2*g^2 :=
        (Nat.mul_lt_mul_of_pos_left large (by positivity : 0<Z^2)).trans_le
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big.le _))
      rw [←mul_pow,←eq,←pow_add] at a
      exact (not_lt_of_ge size) a
    have bound := primeFactorMultiplicity_fraction hg hZ (by decide : 0<2) (by decide : 2≤57) gsize
    have caps := (smallDivisorCount_mono hh gd (Z:=Z)).trans card
    have perm := Nat.perm_primeFactorsList_mul (a:=q) (b:=g) prime.ne_zero hg.ne'
    have lengths := perm.length_eq
    rw [←eq, len, List.length_append,Nat.primeFactorsList_prime prime] at lengths
    simp only [List.length_singleton] at lengths
    omega
  have len24 : (f.take 24).length=24 := by simp [f,len]
  have cut := prefix_geometric_mean f (Nat.primeFactorsList_sorted h).pairwise 24
  rw [fg,len24,show f.length=737 from len] at cut
  have small : (f.take 24).prod ≤ Z := by
    by_contra! big
    have aa : Z^737 < (f.take 24).prod^737 := Nat.pow_lt_pow_left big (Nat.succ_ne_zero 736)
    have a : Z^737 < h^24 := aa.trans_le cut
    have b := Nat.pow_le_pow_left size 12
    rw [←pow_mul,←pow_mul] at b
    have c : Z^708 ≤ Z^737 := Nat.pow_le_pow_right hZ (by decide)
    exact (a.trans_le (b.trans c)).false
  obtain ⟨p,r,eqr⟩ := List.exists_cons_of_length_pos (by omega : 0 < (f.take 24).length)
  have hp : p ∈ f := List.mem_of_mem_take (by rw [eqr]; simp)
  have pp := allPrime p hp
  have rp (q) (hq : q ∈ r) : 2 ≤ q := (allPrime q (List.mem_of_mem_take (by rw [eqr]; simp [hq]))).two_le
  have rr : 0 < r.prod := prod_pos_of_two_le r rp
  have product : p*r.prod ∣ h := by
    rw [←fg,←List.take_append_drop 24 f,List.prod_append,eqr,List.prod_cons]
    exact dvd_mul_right _ _
  rw [eqr,List.prod_cons] at small
  have allEq (q) (hq : q∈f) : q=p := by
    by_contra neq
    let V := (r.prod.divisors).image (p*·)
    have rangeV {v} (hv : v∈V) : v∈SmallDivisors h Z ∧ p∣v := by
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
      have dv := (Nat.mem_divisors.mp hd).1
      exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left p dv).trans product,hh.ne'⟩,
        (Nat.mul_le_mul_left p (Nat.le_of_dvd rr dv)).trans small⟩,dvd_mul_right _ _⟩
    have qp := allPrime q hq
    have noQ : q ∉ V := fun hqv => neq ((Nat.prime_dvd_prime_iff_eq pp qp).mp (rangeV hqv).2).symm
    have noOne : 1 ∉ insert q V := by
      intro h1
      rcases Finset.mem_insert.mp h1 with eq | h1
      · exact qp.ne_one eq.symm
      · exact pp.not_dvd_one (rangeV h1).2
    have sub : insert 1 (insert q V) ⊆ SmallDivisors h Z := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hh.ne'⟩,hZ⟩
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactorsList hq,hh.ne'⟩,allSmall _ hq⟩
      exact (rangeV hw).1
    have bound := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem noOne,Finset.card_insert_of_notMem noQ] at bound
    have vcard : V.card = r.prod.divisors.card := Finset.card_image_of_injective _
      (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)
    rw [vcard] at bound
    have rc := length_lt_divisors r rp
    rw [eqr,List.length_cons] at len24
    change (SmallDivisors h Z).card ≤ 25 at card
    omega
  refine ⟨p,pp,?_⟩
  have rep : f = List.replicate 737 p := (List.eq_replicate_of_mem allEq).trans (by rw [show f.length=737 from len])
  rw [←fg,rep,List.prod_replicate]

/-- At the endpoint cutoff, the two cofactors have at most 769 prime factors.
Equality forces the cofactor with single 3-part to be three times a 737th power of a prime. -/
theorem two_multiplicities_le_769_and_equality {v w h k Y Z : ℕ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (hsize : h^2 ≤ Z^59) (ksize : k^2 ≤ Z^59)
    (budget : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ 53) :
    (3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length ≤ 769 ∧
    ((3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length = 769 →
      ∃ p : ℕ, p.Prime ∧
        (v=1 ∧ w=2 ∧ h=p^737 ∧ k.primeFactorsList.length=29 ∧ smallDivisorCount k Z=1 ∨
         w=1 ∧ v=2 ∧ k=p^737 ∧ h.primeFactorsList.length=29 ∧ smallDivisorCount h Z=1)) := by
  let d := smallDivisorCount h Z
  let e := smallDivisorCount k Z
  have hd : 1 ≤ d := smallDivisorCount_pos hh hZ
  have he : 1 ≤ e := smallDivisorCount_pos hk hZ
  have alloc : (v+1)*d + (w+1)*e ≤ 53 :=
    (Nat.add_le_add (three_part_divisor_count hh fh vZ) (three_part_divisor_count hk fk wZ)).trans budget
  have sum : 2*(d+e) ≤ 53 := by
    calc 2*(d+e) = 2*d+2*e := by ring
         _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_right d (by omega : 2 ≤ v+1))
           (Nat.mul_le_mul_right e (by omega : 2 ≤ w+1))).trans alloc
  have add_bound (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) : x+y-1 ≤ x*y := by
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y => simp only [Nat.succ_mul,Nat.mul_succ]; omega
  have a := add_bound v d hv hd
  have b := add_bound w e hw he
  have ah : 2*h.primeFactorsList.length < 59*d :=
    primeFactorMultiplicity_fraction hh hZ (by decide) (by decide) hsize
  have ak : 2*k.primeFactorsList.length < 59*e :=
    primeFactorMultiplicity_fraction hk hZ (by decide) (by decide) ksize
  rw [three_mul_length hh,three_mul_length hk]
  have reserve := alloc
  simp only [Nat.add_mul,one_mul] at reserve
  refine ⟨by omega,fun equality => ?_⟩
  have valuations : (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1) := by omega
  rcases valuations with ⟨v1,w2⟩ | ⟨v2,w1⟩
  · rw [v1,w2] at alloc
    have ds : d=25 ∧ e=1 := by omega
    have long : h.primeFactorsList.length=737 := by omega
    obtain ⟨p,pp,power⟩ := extremal_cofactor_is_prime_power hh hZ hsize long ds.1.le
    exact ⟨p,pp,Or.inl ⟨v1,w2,power,by omega,ds.2⟩⟩
  · rw [v2,w1] at alloc
    have ds : d=1 ∧ e=25 := by omega
    have long : k.primeFactorsList.length=737 := by omega
    obtain ⟨p,pp,power⟩ := extremal_cofactor_is_prime_power hk hZ ksize long ds.2.le
    exact ⟨p,pp,Or.inr ⟨w1,v2,power,by omega,ds.1⟩⟩


/-- A square divisor of a minus residue would pass to its odd unitary row, and then to N. -/
theorem even_unitary_row_of_congruence {p b e N k : ℕ} (cp : p.Coprime 2) (room : 2 ≤ k)
    (minus : p^k ∣ b+1) (row : b^e+1 ∣ 2*N) (simple : ¬p^2 ∣ N) : Even e := by
  by_contra ne
  have odd : Odd e := Nat.not_even_iff_odd.mp ne
  have step : b+1 ∣ b^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow b 1
  exact simple (((cp.pow_left 2).dvd_mul_left).mp
    (((pow_dvd_pow p room).trans minus).trans (step.trans row)))

private theorem allocation_bounds {v w d e t : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hd : 0 < d) (he : 0 < e)
    (cap : (v+1)*d + (w+1)*e ≤ t) :
    2*(d+e) ≤ t ∧ v+w+2*(d+e) ≤ t+2 := by
  have extra (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : x+y ≤ x*y+1 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega
  have a := extra v d hv hd
  have b := extra w e hw he
  simp only [Nat.add_mul,one_mul] at cap
  omega

/-- Three choices of cutoff, according to the number of large repeated primes available.
The cutoff conditions are finite integer inequalities. -/
theorem adaptive_packing_le_53 {v w h k Y Z t : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (cap : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ t) (ht : t ≤ 53)
    (small : t ≤ 17 → (3^v*h)^t ≤ Y^53 ∧ (3^w*k)^t ≤ Y^53)
    (middle : 18 ≤ t → t ≤ 27 → h ≤ Z^3 ∧ k ≤ Z^3)
    (large : 28 ≤ t → h ≤ Z^2 ∧ k ≤ Z^2) :
    (3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length ≤ 53 := by
  let d := smallDivisorCount h Z
  let e := smallDivisorCount k Z
  have hd : 0 < d := smallDivisorCount_pos hh hZ
  have he : 0 < e := smallDivisorCount_pos hk hZ
  have pack : (v+1)*d+(w+1)*e ≤ t :=
    (Nat.add_le_add (three_part_divisor_count hh fh vZ) (three_part_divisor_count hk fk wZ)).trans cap
  obtain ⟨alloc,extra⟩ := allocation_bounds hv hw hd he pack
  by_cases low : t ≤ 17
  · have tpos : 0 < t := by omega
    have y : 0 < Y := (Nat.mul_pos (by positivity : 0 < 3^v) hZ).trans_le vZ
    obtain ⟨a,b⟩ := small low
    have left := primeFactorMultiplicity_fraction (by positivity : 0 < 3^v*h) y tpos ht a
    have right := primeFactorMultiplicity_fraction (by positivity : 0 < 3^w*k) y tpos ht b
    have sum := Nat.add_lt_add left right
    rw [←Nat.mul_add,←Nat.mul_add] at sum
    have strict := sum.trans_le (Nat.mul_le_mul_left 53 cap)
    rw [Nat.mul_comm 53 t] at strict
    exact (Nat.lt_of_mul_lt_mul_left strict).le
  rw [three_mul_length (v:=v) hh,three_mul_length (v:=w) hk]
  by_cases mid : t ≤ 27
  · obtain ⟨a,b⟩ := middle (by omega) mid
    have left : h.primeFactorsList.length < 3*d := primeFactorMultiplicity_lt hh (by decide) a
    have right : k.primeFactorsList.length < 3*e := primeFactorMultiplicity_lt hk (by decide) b
    omega
  · obtain ⟨a,b⟩ := large (by omega)
    have left : h.primeFactorsList.length < 2*d := primeFactorMultiplicity_lt hh (by decide) a
    have right : k.primeFactorsList.length < 2*e := primeFactorMultiplicity_lt hk (by decide) b
    omega

/-- At the cutoff tailored to the 3-free parts, they have at most 28 prime factors together. -/
theorem three_free_packing_le_28 {v w h k Y Z t : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (cap : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ t) (ht : t ≤ 53)
    (bounds : h^(t/2) ≤ Z^29 ∧ k^(t/2) ≤ Z^29) :
    h.primeFactorsList.length+k.primeFactorsList.length ≤ 28 := by
  let d := smallDivisorCount h Z
  let e := smallDivisorCount k Z
  have hd : 0 < d := smallDivisorCount_pos hh hZ
  have he : 0 < e := smallDivisorCount_pos hk hZ
  have pack : (v+1)*d+(w+1)*e ≤ t :=
    (Nat.add_le_add (three_part_divisor_count hh fh vZ) (three_part_divisor_count hk fk wZ)).trans cap
  have ⟨alloc,_⟩ := allocation_bounds hv hw hd he pack
  have tpos : 0 < t/2 := by omega
  have lim : t/2 ≤ 29 := by omega
  have left : (t/2)*h.primeFactorsList.length < 29*d := primeFactorMultiplicity_fraction hh hZ tpos lim bounds.1
  have right : (t/2)*k.primeFactorsList.length < 29*e := primeFactorMultiplicity_fraction hk hZ tpos lim bounds.2
  have sum := Nat.add_lt_add left right
  rw [←Nat.mul_add,←Nat.mul_add] at sum
  have strict := sum.trans_le (Nat.mul_le_mul_left 29 (by omega : d+e ≤ t/2))
  rw [Nat.mul_comm 29 (t/2)] at strict
  have less := Nat.lt_of_mul_lt_mul_left strict
  omega


/-- The integer cutoff power that leaves the simple-prime contribution below every tested rank. -/
def rankCutoffPower (t : ℕ) : ℕ := 59 / (t+2) + 1

/-- The numerical cutoffs for at most 53 large repeated primes. -/
theorem four_prime_cutoff_table : ∀ t : Fin 54,
    let B := rankCutoffPower t
    let D := min 53 (t.val+3)
    2 ≤ B ∧ 59 < (t.val+2)*B ∧ D+(B-2)*(D/2) ≤ 53 ∧
      59*(min 53 (t.val+1)/2) < 29*(t.val+2) := by
  decide +kernel

private theorem three_part_count_cap {v w h k Y Z S B : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (cap : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ S)
    (base : 2 ≤ B) (hs : h ≤ Z^B) (ks : k ≤ Z^B) :
    (3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length ≤ S+(B-2)*(S/2) := by
  let d := smallDivisorCount h Z
  let e := smallDivisorCount k Z
  have pack : (v+1)*d+(w+1)*e ≤ S :=
    (Nat.add_le_add (three_part_divisor_count hh fh vZ) (three_part_divisor_count hk fk wZ)).trans cap
  obtain ⟨alloc,extra⟩ := allocation_bounds hv hw (smallDivisorCount_pos hh hZ)
    (smallDivisorCount_pos hk hZ) pack
  have left : h.primeFactorsList.length < B*d := primeFactorMultiplicity_lt hh (by omega) hs
  have right : k.primeFactorsList.length < B*e := primeFactorMultiplicity_lt hk (by omega) ks
  have de : B*(d+e) = (B-2)*(d+e)+2*(d+e) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel base]
  rw [three_mul_length (v:=v) hh,three_mul_length (v:=w) hk]
  have more := Nat.mul_le_mul_left (B-2) (by omega : d+e ≤ S/2)
  rw [Nat.mul_add] at de
  omega

/-- At least four ranks lack a large primitive recipient when the multiplicity reaches 54,
provided all tested ranks fit within the 53 available repeated recipients. -/
theorem four_missing_of_multiplicity {v w h k Y Z t : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y) (ht : t ≤ 53)
    (cap : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ 53)
    (hs : h ≤ Z^(rankCutoffPower t)) (ks : k ≤ Z^(rankCutoffPower t))
    (many : 54 ≤ (3^v*h).primeFactorsList.length+(3^w*k).primeFactorsList.length) :
    t+4 ≤ smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y := by
  by_contra! few
  have c := four_prime_cutoff_table (⟨t,by omega⟩ : Fin 54)
  have budget := three_part_count_cap hv hw hh hk hZ fh fk vZ wZ
    (le_min cap (by omega : _ ≤ t+3)) c.1 hs ks
  exact (by omega : ¬(54:ℕ) ≤ 53) (many.trans (budget.trans c.2.2.1))

/-- At least two ranks lack a large primitive recipient when the 3-free parts contain 29 factors. -/
theorem two_missing_of_three_free_multiplicity {v w h k Y Z t : ℕ}
    (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z)
    (fh : ¬3 ∣ h) (fk : ¬3 ∣ k) (vZ : 3^v*Z ≤ Y) (wZ : 3^w*Z ≤ Y)
    (cap : smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y ≤ 53)
    (sizing : h^(min 53 (t+1)/2) ≤ Z^29 ∧ k^(min 53 (t+1)/2) ≤ Z^29)
    (many : 29 ≤ h.primeFactorsList.length+k.primeFactorsList.length) :
    t+2 ≤ smallDivisorCount (3^v*h) Y + smallDivisorCount (3^w*k) Y := by
  by_contra! few
  have budget := three_free_packing_le_28 hv hw hh hk hZ fh fk vZ wZ
    (le_min cap (by omega : _ ≤ t+1)) (min_le_left 53 (t+1)) sizing
  omega

end FibonacciRecipientPacking
#print axioms FibonacciRecipientPacking.fibonacci_cofactors_gcd
#print axioms FibonacciRecipientPacking.square_row_mod_four
#print axioms FibonacciRecipientPacking.reciprocal_square_divisor_budget
#print axioms FibonacciRecipientPacking.primeFactorMultiplicity_lt
#print axioms FibonacciRecipientPacking.two_multiplicities_le_1588
#print axioms FibonacciRecipientPacking.two_multiplicities_le_781
#print axioms FibonacciRecipientPacking.primeFactorMultiplicity_fraction
#print axioms FibonacciRecipientPacking.extremal_cofactor_is_prime_power
#print axioms FibonacciRecipientPacking.two_multiplicities_le_769_and_equality
#print axioms FibonacciRecipientPacking.even_unitary_row_of_congruence
#print axioms FibonacciRecipientPacking.adaptive_packing_le_53
#print axioms FibonacciRecipientPacking.three_free_packing_le_28
#print axioms FibonacciRecipientPacking.four_prime_cutoff_table
#print axioms FibonacciRecipientPacking.four_missing_of_multiplicity
#print axioms FibonacciRecipientPacking.two_missing_of_three_free_multiplicity
