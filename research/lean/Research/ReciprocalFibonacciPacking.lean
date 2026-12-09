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

end FibonacciRecipientPacking
#print axioms FibonacciRecipientPacking.fibonacci_cofactors_gcd
#print axioms FibonacciRecipientPacking.square_row_mod_four
#print axioms FibonacciRecipientPacking.reciprocal_square_divisor_budget
#print axioms FibonacciRecipientPacking.primeFactorMultiplicity_lt
#print axioms FibonacciRecipientPacking.two_multiplicities_le_1588
#print axioms FibonacciRecipientPacking.two_multiplicities_le_781
