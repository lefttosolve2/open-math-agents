import Research.FibonacciResidueRecipients

/-! Inert primitive Fibonacci divisors and payments in the next unitary row. -/

namespace FibonacciInertPayments

open FibonacciRecipientPacking

private theorem fib_twenty (n : ℕ) : (n+20).fib % 5 = n.fib % 5 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [show (n+2)+20 = (n+20)+2 by omega, Nat.fib_add_two (n:=n+20), Nat.fib_add_two (n:=n),
      Nat.add_mod, a, show n+20+1=n+1+20 by omega,b,← Nat.add_mod]

private theorem fib_twenty_mul (k r : ℕ) : (20*k+r).fib % 5 = r.fib % 5 := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 20*(k+1)+r=(20*k+r)+20 by omega, fib_twenty, ih]

theorem fibonacci_mod_five (n : ℕ) : n.fib % 5 = (n%20).fib % 5 := by
  conv_lhs => rw [show n=20*(n/20)+n%20 by omega]
  exact fib_twenty_mul ..

/-- The Legendre character of the quotient modulo five is negative. -/
theorem inert_layer_mod_five {d l : ℕ} (od : d%2=1) (ol : l%2=1)
    (d5 : d%5≠0) (inert : l%5=2 ∨ l%5=3) :
    ((d*l).fib / d.fib) % 5 = 2 ∨ ((d*l).fib / d.fib) % 5 = 3 := by
  let c := (d*l).fib / d.fib
  have eqn : c*d.fib = (d*l).fib := Nat.div_mul_cancel (Nat.fib_dvd d _ (dvd_mul_right ..))
  have cmp := congrArg (·%5) eqn
  rw [Nat.mul_mod,fibonacci_mod_five d,fibonacci_mod_five (d*l),Nat.mul_mod d l 20] at cmp
  have table : ∀ a b : Fin 20, ∀ z : Fin 5,
      (a.val%2=1 ∧ b.val%2=1 ∧ a.val%5≠0 ∧ (b.val%5=2 ∨ b.val%5=3) ∧
       (z.val*(a.val.fib%5))%5=((a.val*b.val)%20).fib%5) → z.val=2 ∨ z.val=3 := by
    decide +kernel
  apply table ⟨d%20,Nat.mod_lt _ (by decide)⟩ ⟨l%20,Nat.mod_lt _ (by decide)⟩
    ⟨c%5,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd d (by decide : 2 ∣ 20),Nat.mod_mod_of_dvd l (by decide : 2 ∣ 20),
    Nat.mod_mod_of_dvd d (by decide : 5 ∣ 20),Nat.mod_mod_of_dvd l (by decide : 5 ∣ 20)]
    using And.intro od (And.intro ol (And.intro d5 (And.intro inert cmp)))

private theorem inert_prime_factor {c : ℕ} (neg : c%5=2 ∨ c%5=3) :
    ∃ b, b.Prime ∧ b ∣ c ∧ (b%5=2 ∨ b%5=3) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases prime : c.Prime
    · exact ⟨c,prime,dvd_refl c,neg⟩
    obtain ⟨x,y,xl,yl,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ c)).mp prime
    by_cases hx : x%5=2 ∨ x%5=3
    · obtain ⟨b,bp,bd,bn⟩ := ih x xl hx
      exact ⟨b,bp,bd.trans (dvd_mul_right ..),bn⟩
    · have xm := Nat.mod_lt x (by decide : 0 < 5)
      have ym := Nat.mod_lt y (by decide : 0 < 5)
      rw [Nat.mul_mod] at neg
      have hy : y%5=2 ∨ y%5=3 := by
        interval_cases h : x%5 <;> interval_cases h' : y%5 <;> omega
      obtain ⟨b,bp,bd,bn⟩ := ih y yl hy
      exact ⟨b,bp,bd.trans (dvd_mul_left ..),bn⟩

theorem rank_dvd_index {b j n : ℕ} (pr : PrimitiveAt b j) (bn : b ∣ n.fib)
    (np : 0<n) : j ∣ n := by
  let g := n.gcd j
  have gp := Nat.gcd_pos_of_pos_left j np
  have gj := Nat.le_of_dvd pr.1 (Nat.gcd_dvd_right n j)
  have bg : b ∣ g.fib := by dsimp [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd bn pr.2.1
  have eq : g=j := by
    by_contra hn
    exact pr.2.2 g gp (by dsimp [g] at *; omega) bg
  rw [←eq]
  exact Nat.gcd_dvd_left n j

/-- Every inert index prime power has a distinct inert recipient whose successor
is divisible by the entire index prime power. -/
theorem inert_primitive {l : ℕ} (lp : l.Prime) (big : 5 < l) (inert : l%5=2 ∨ l%5=3)
    (k : ℕ) : ∃ b, b.Prime ∧ 2<b ∧ (b%5=2 ∨ b%5=3) ∧
      PrimitiveAt b (l^(k+1)) ∧ l^(k+1) ∣ b+1 := by
  have odd := lp.odd_of_ne_two (by omega)
  have nz : l^k%5 ≠ 0 := by
    intro h
    have dp : 5 ∣ l := Nat.Prime.dvd_of_dvd_pow (by decide) (Nat.dvd_of_mod_eq_zero h)
    omega
  have modc := inert_layer_mod_five (Nat.odd_iff.mp (odd.pow (n:=k))) (Nat.odd_iff.mp odd) nz inert
  obtain ⟨b,bp,bd,bn⟩ := inert_prime_factor modc
  rw [←pow_succ] at bd
  have pr : PrimitiveAt b (l^(k+1)) := FibonacciPrimePowerLayers.prime_power_layer_primitive lp odd (by omega) k bp bd
  have pos := pow_pos lp.pos k
  have size : 3 < l^(k+1) := by rw [pow_succ]; nlinarith
  have nb : b ≠ 2 := by rintro rfl; exact pr.2.2 3 (by decide) size (by decide)
  have pb := bp.two_le
  have hb : 2<b := by omega
  exact ⟨b,bp,hb,bn,pr,rank_dvd_index pr (FibonacciPrimePowerLayers.inert_dvd_fib_successor bp hb bn) (by omega)⟩

private theorem triangular_sum (P : Finset ℕ) :
    P.card*(P.card+1) ≤ 2*∑ j ∈ P, (j+1) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hi ih =>
    have fresh : a ∉ s := fun h => (lt_irrefl a) (hi _ h)
    have sub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hi x hx)
    have card : s.card ≤ a := by simpa using Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem fresh, Finset.sum_insert fresh]
    nlinarith

/-- Distinct odd-exponent recipient rows transfer the sum of their level numbers
to the exponent of the original index prime in the unitary product identity. -/
theorem paid_valuation {n l : ℕ} (hn : 0<n) (lp : l.Prime) (big : 2<l)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (P : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f P)
    (mem : ∀ j ∈ P, f j ∈ n.primeFactors)
    (odd : ∀ j ∈ P, Odd (n.factorization (f j)))
    (next : ∀ j ∈ P, l^(j+1) ∣ f j+1) :
    (∑ j ∈ P, (j+1)) ≤ n.factorization l := by
  classical
  let row (b : ℕ) := b^(n.factorization b)+1
  have one (j : ℕ) (hj : j ∈ P) : l^(j+1) ∣ row (f j) := by
    apply (next j hj).trans
    simpa only [row,one_pow] using (odd j hj).nat_add_dvd_pow_add_pow (f j) 1
  have prod := Finset.prod_dvd_prod_of_dvd _ _ one
  rw [Finset.prod_pow_eq_pow_sum, ←Finset.prod_image inj] at prod
  have sub : P.image f ⊆ n.primeFactors := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact mem j hj
  have div := prod.trans (Finset.prod_dvd_prod_of_subset _ _ row sub)
  change l^(∑ j ∈ P, (j+1)) ∣ ∏ b ∈ n.primeFactors, (b^(n.factorization b)+1) at div
  rw [balance] at div
  have noTwo : ¬ l ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  exact (lp.pow_dvd_iff_le_factorization (by omega)).mp
    ((lp.coprime_pow_of_not_dvd (m:=∑j ∈ P, (j+1)) noTwo).symm.dvd_mul_left.mp div)

def inertIndexPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun l => 5<l ∧ (l%5=2 ∨ l%5=3))

private theorem prime_power_side {l h k : ℕ} (lp : l.Prime) (cop : h.Coprime k)
    {j : ℕ} (dvd : l^j ∣ h*k) : l^j ∣ h ∨ l^j ∣ k := by
  by_cases dl : l ∣ h
  · have dk : ¬ l ∣ k := fun e => lp.ne_one (Nat.eq_one_of_dvd_coprimes cop dl e)
    exact Or.inl ((lp.coprime_pow_of_not_dvd (m:=j) dk).symm.dvd_mul_right.mp dvd)
  · exact Or.inr ((lp.coprime_pow_of_not_dvd (m:=j) dl).symm.dvd_mul_left.mp dvd)

/-- Exact-rank witnesses across a finite set of index primes share a single
exceptional budget, provided every odd-exponent row transfers its level. -/
theorem joint_index_budget {n M : ℕ} (hn : 0<n) (hm : 0 < M) (signal : ℕ → Prop)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (signal b) → b ∈ n.primeFactors)
    (L S : Finset ℕ) (kind : ℕ → Prop)
    (data : ∀ l ∈ L, l.Prime ∧ 2<l)
    (transfer : ∀ l ∈ L, ∀ j b : ℕ, l^(j+1) ∣ M → PrimitiveAt b (l^(j+1)) → signal b)
    (witness : ∀ l ∈ L, ∀ j : ℕ, ∃ b : ℕ, b.Prime ∧ 2<b ∧ kind b ∧
      PrimitiveAt b (l^(j+1)) ∧ ((signal b) → Odd (n.factorization b) → l^(j+1) ∣ b+1))
    (exceptional : ∀ b : ℕ, b.Prime → 2<b → kind b → (signal b) →
      Even (n.factorization b) → b ∈ S) :
    ∃ deficit : ℕ → ℕ, (∑ l ∈ L, deficit l) ≤ S.card ∧
      ∀ l ∈ L, deficit l ≤ M.factorization l ∧
        (M.factorization l - deficit l)*(M.factorization l - deficit l+1)
            ≤ 2*n.factorization l := by
  classical
  let T (l : ℕ) := M.factorization l
  let f (l j : ℕ) := if hl : l∈L then (witness l hl j).choose else 0
  have facts {l : ℕ} (hl : l∈L) (j : ℕ) : (f l j).Prime ∧ 2<f l j ∧ kind (f l j) ∧
      PrimitiveAt (f l j) (l^(j+1)) ∧ ((signal (f l j)) →
        Odd (n.factorization (f l j)) → l^(j+1) ∣ f l j+1) := by
    simpa only [f,dif_pos hl] using (witness l hl j).choose_spec
  have infib {l j : ℕ} (hl : l∈L) (hj : j<T l) : signal (f l j) :=
    transfer l hl j _ (((data l hl).1.pow_dvd_iff_le_factorization hm.ne').mpr hj) (facts hl j).2.2.2.1
  have unique {l m j v : ℕ} (hl : l∈L) (hm : m∈L) (eq : f l j=f m v) : l=m ∧ j=v := by
    have one := (facts hl j).2.2.2.1
    rw [eq] at one
    have both := (data l hl).1.pow_inj (data m hm).1 (one.unique (facts hm v).2.2.2.1)
    exact ⟨both.1,by omega⟩
  let P (l : ℕ) := (Finset.range (T l)).filter (fun j => Odd (n.factorization (f l j)))
  let U (l : ℕ) := (Finset.range (T l)).filter (fun j => ¬Odd (n.factorization (f l j)))
  let A := L.sigma U
  have budget (a : A) : f a.val.1 a.val.2 ∈ S := by
    obtain ⟨hl,hj⟩ := Finset.mem_sigma.mp a.property
    obtain ⟨lt,no⟩ := Finset.mem_filter.mp hj
    obtain ⟨bp,odd,res,_⟩ := facts hl a.val.2
    exact exceptional _ bp odd res (infib hl (Finset.mem_range.mp lt)) (Nat.not_odd_iff_even.mp no)
  let embed (a : A) : S := ⟨f a.val.1 a.val.2, budget a⟩
  have injective : Function.Injective embed := by
    intro a b eq
    have same := congrArg Subtype.val eq
    have ids := unique (Finset.mem_sigma.mp a.property).1 (Finset.mem_sigma.mp b.property).1 same
    exact Subtype.ext (Sigma.ext ids.1 (heq_of_eq ids.2))
  refine ⟨fun l => (U l).card,?_,?_⟩
  · simpa [A,Finset.card_sigma] using Fintype.card_le_of_injective embed injective
  · intro l hl
    have count : (P l).card + (U l).card = T l := by
      simpa [P,U] using (Finset.range (T l)).card_filter_add_card_filter_not
        (fun j => Odd (n.factorization (f l j)))
    have pay := paid_valuation hn (data l hl).1 (data l hl).2 balance
      (P l) (f l) (fun _ _ _ _ eq => (unique hl hl eq).2)
      (fun j hj => rows _ (facts hl j).1 (infib hl (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
      (fun _ hj => (Finset.mem_filter.mp hj).2) (fun j hj => (facts hl j).2.2.2.2 (infib hl (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
        (Finset.mem_filter.mp hj).2)
    have tri := triangular_sum (P l)
    change (U l).card ≤ T l ∧ (T l-(U l).card)*(T l-(U l).card+1) ≤ 2*n.factorization l
    rw [show T l-(U l).card=(P l).card by omega]
    omega

/-- Exact-rank witnesses across a finite set of index primes share a single
exceptional budget, provided every odd-exponent row transfers its level. -/
theorem joint_layer_budget {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k)
    (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (L S : Finset ℕ) (kind : ℕ → Prop)
    (data : ∀ l ∈ L, l.Prime ∧ 2<l)
    (witness : ∀ l ∈ L, ∀ j : ℕ, ∃ b : ℕ, b.Prime ∧ 2<b ∧ kind b ∧
      PrimitiveAt b (l^(j+1)) ∧ ((b ∣ h.fib ∨ b ∣ k.fib) → Odd (n.factorization b) → l^(j+1) ∣ b+1))
    (exceptional : ∀ b : ℕ, b.Prime → 2<b → kind b → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S) :
    ∃ deficit : ℕ → ℕ, (∑ l ∈ L, deficit l) ≤ S.card ∧
      ∀ l ∈ L, deficit l ≤ (h*k).factorization l ∧
        ((h*k).factorization l - deficit l)*((h*k).factorization l - deficit l+1)
            ≤ 2*n.factorization l := by
  apply joint_index_budget (M:=h*k) hn (by positivity) (fun b => b ∣ h.fib ∨ b ∣ k.fib)
    balance rows L S kind data _ witness exceptional
  intro l hl j b power pr
  rcases prime_power_side (data l hl).1 cop power with left|right
  · exact Or.inl (pr.2.1.trans (Nat.fib_dvd _ _ left))
  · exact Or.inr (pr.2.1.trans (Nat.fib_dvd _ _ right))

/-- Every eligible index prime has a triangular cost for its odd-exponent
recipients. Across all such primes, missing levels consume distinct members of
the single set of available even-exponent recipients. -/
theorem joint_inert_budget {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k)
    (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (S : Finset ℕ) (exceptional : ∀ b : ℕ, b.Prime → 2<b → (b%5=2 ∨ b%5=3) →
      (b ∣ h.fib ∨ b ∣ k.fib) → Even (n.factorization b) → b ∈ S) :
    ∃ deficit : ℕ → ℕ, (∑ l ∈ inertIndexPrimes (h*k), deficit l) ≤ S.card ∧
      ∀ l ∈ inertIndexPrimes (h*k), deficit l ≤ (h*k).factorization l ∧
        ((h*k).factorization l - deficit l)*((h*k).factorization l - deficit l+1)
            ≤ 2*n.factorization l := by
  have data {l : ℕ} (hl : l ∈ inertIndexPrimes (h*k)) :
      l.Prime ∧ 5<l ∧ (l%5=2 ∨ l%5=3) := by
    obtain ⟨mem,big,res⟩ := Finset.mem_filter.mp hl
    exact ⟨Nat.prime_of_mem_primeFactors mem,big,res⟩
  apply joint_layer_budget hn hp kp cop balance rows _ S (fun b => b%5=2 ∨ b%5=3)
    (fun l hl => ⟨(data hl).1,by have := (data hl).2.1; omega⟩) _ exceptional
  intro l hl j
  obtain ⟨b,bp,big,res,pr,next⟩ := inert_primitive (data hl).1 (data hl).2.1 (data hl).2.2 j
  exact ⟨b,bp,big,res,pr,fun _ _ => next⟩

/-- Absent index primes contribute their full multiplicity to the recipient
budget, while present bases use the separate set of allowable index bases. -/
theorem class_budget {n m C : ℕ} (hm : 0 < m) (L B R : Finset ℕ)
    (inClass : B ⊆ L) (divides : B ⊆ m.primeFactors)
    (present : ∀ l ∈ B, l ∣ n → l ∈ R)
    (deficit : ℕ → ℕ) (budget : (∑ l ∈ L, deficit l) ≤ C)
    (tri : ∀ l ∈ L, (m.factorization l-deficit l)*(m.factorization l-deficit l+1) ≤
      2*n.factorization l) :
    B.card ≤ (B.filter (fun l => l ∣ n)).card +
        ∑ l ∈ B.filter (fun l => ¬l ∣ n), m.factorization l ∧
      (B.filter (fun l => l ∣ n)).card +
        (∑ l ∈ B.filter (fun l => ¬l ∣ n), m.factorization l) ≤ R.card+C := by
  classical
  let absent := B.filter (fun l => ¬l ∣ n)
  let inside := B.filter (fun l => l ∣ n)
  have sub : absent ⊆ L := (Finset.filter_subset _ _).trans inClass
  have small : inside ⊆ R := fun l hl =>
    present l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2
  have amount : ∀ l ∈ absent, 1 ≤ m.factorization l ∧ m.factorization l ≤ deficit l := by
    intro l hl
    obtain ⟨hb,no⟩ := Finset.mem_filter.mp hl
    have pos := (Nat.prime_of_mem_primeFactors (divides hb)).factorization_pos_of_dvd
      (by omega : m ≠ 0) (Nat.dvd_of_mem_primeFactors (divides hb))
    have upper := tri l (sub hl)
    rw [Nat.factorization_eq_zero_of_not_dvd no,mul_zero] at upper
    have eq := Nat.eq_zero_of_le_zero upper
    rcases Nat.mul_eq_zero.mp eq with eq|eq <;> exact ⟨pos,by omega⟩
  have low : absent.card ≤ ∑ l ∈ absent, m.factorization l := by
    simpa using (Finset.sum_le_sum (s:=absent) (fun l hl => (amount l hl).1))
  have high := (Finset.sum_le_sum (s:=absent) (fun l hl => (amount l hl).2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (f:=deficit) sub (by intros; omega))
  have classes : inside.card + absent.card = B.card :=
    B.card_filter_add_card_filter_not (fun l => l ∣ n)
  have c := Finset.card_le_card small
  change B.card ≤ inside.card + (∑ l ∈ absent, m.factorization l) ∧
    inside.card + (∑ l ∈ absent, m.factorization l) ≤ R.card+C
  omega

/-- In a residue class whose present index bases occupy reserved slots, every
absent index contributes its full multiplicity to the remaining recipient
budget. Thus even the number of distinct bases in this class is bounded. -/
theorem reserved_class_budget {n m : ℕ} (hm : 0 < m) (L B S R : Finset ℕ)
    (inClass : B ⊆ L) (divides : B ⊆ m.primeFactors)
    (present : ∀ l ∈ B, l ∣ n → l ∈ R) (reserve : R ⊆ S)
    (deficit : ℕ → ℕ) (budget : (∑ l ∈ L, deficit l) ≤ (S \ R).card)
    (tri : ∀ l ∈ L, (m.factorization l-deficit l)*(m.factorization l-deficit l+1) ≤
      2*n.factorization l) :
    B.card ≤ (B.filter (fun l => l ∣ n)).card +
        ∑ l ∈ B.filter (fun l => ¬l ∣ n), m.factorization l ∧
      (B.filter (fun l => l ∣ n)).card +
        (∑ l ∈ B.filter (fun l => ¬l ∣ n), m.factorization l) ≤ S.card := by
  have bound := class_budget hm L B R inClass divides present deficit budget tri
  have rest := Finset.card_sdiff_add_card_eq_card reserve
  exact ⟨bound.1,by omega⟩

/-- These are the inert prime factors congruent to two modulo three and three
modulo four. The two simultaneous residue classes are 23 and 47 modulo 60. -/
def reservedIndexPrimes (m : ℕ) : Finset ℕ :=
  (inertIndexPrimes m).filter (fun l => l%60=23 ∨ l%60=47)

/-- The 23 and 47 modulo 60 classes jointly have at most 55 distinct bases.
Absent index primes count with their full multiplicity. The row assumptions
name the two ways to enter the set of repeated bases outside the square pair. -/
theorem mod_sixty_cap {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (S : Finset ℕ) (cap : S.card ≤ 55)
    (indexBase : ∀ l ∈ reservedIndexPrimes (h*k), l ∣ n → l ∈ S)
    (rowBase : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S ∧ b%4=1) :
    (reservedIndexPrimes (h*k)).card ≤ 55 ∧
    ((reservedIndexPrimes (h*k)).filter (fun l => l ∣ n)).card +
      (∑ l ∈ (reservedIndexPrimes (h*k)).filter (fun l => ¬l ∣ n), (h*k).factorization l) ≤ 55 := by
  classical
  let B := reservedIndexPrimes (h*k)
  let R := B.filter (fun l => l ∣ n)
  have sub : R ⊆ S := fun l hl => indexBase l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2
  obtain ⟨d,budget,cost⟩ := joint_inert_budget hn hp kp cop balance rows (S \ R) (by
    intro b prime big _ div even
    obtain ⟨mem,res⟩ := rowBase b prime big div even
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro inR
    have inB := (Finset.mem_filter.mp inR).1
    have bad : b%60=23 ∨ b%60=47 := (Finset.mem_filter.mp inB).2
    have eq := Nat.mod_mod_of_dvd b (by decide : 4 ∣ 60)
    omega)
  have inClass : B ⊆ inertIndexPrimes (h*k) := Finset.filter_subset _ _
  have divides : B ⊆ (h*k).primeFactors := inClass.trans (Finset.filter_subset _ _)
  have count := reserved_class_budget (n:=n) (m:=h*k) (by positivity) _ B S R inClass divides
    (fun l hl hd => Finset.mem_filter.mpr ⟨hl,hd⟩) sub d budget (fun l hl => (cost l hl).2)
  exact ⟨count.1.trans (count.2.trans cap),count.2.trans cap⟩

/-- In both inert residue classes that are two modulo three, present bases
can use fifty-three places and absent bases can use fifty-five recipients. -/
theorem mod_fifteen_cap {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (S R : Finset ℕ) (capS : S.card ≤ 55) (capR : R.card ≤ 53)
    (indexBase : ∀ l ∈ inertIndexPrimes (h*k), l%3=2 → l ∣ n → l ∈ R)
    (rowBase : ∀ b : ℕ, b.Prime → 2<b → (b%5=2 ∨ b%5=3) → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S) :
    let B := (inertIndexPrimes (h*k)).filter (fun l => l%3=2)
    B.card ≤ 108 ∧ (B.filter (fun l => l ∣ n)).card +
      (∑ l ∈ B.filter (fun l => ¬l ∣ n), (h*k).factorization l) ≤ 108 := by
  classical
  let B := (inertIndexPrimes (h*k)).filter (fun l => l%3=2)
  have sub : B ⊆ inertIndexPrimes (h*k) := Finset.filter_subset _ _
  obtain ⟨d,budget,cost⟩ := joint_inert_budget hn hp kp cop balance rows S rowBase
  have count := class_budget (n:=n) (m:=h*k) (by positivity) _ B R sub
    (sub.trans (Finset.filter_subset _ _))
    (fun l hl hd => indexBase l (sub hl) (Finset.mem_filter.mp hl).2 hd) d budget
    (fun l hl => (cost l hl).2)
  have ceiling : R.card+S.card ≤ 108 := by omega
  exact ⟨count.1.trans (count.2.trans ceiling),count.2.trans ceiling⟩

end FibonacciInertPayments

#print axioms FibonacciInertPayments.inert_primitive

#print axioms FibonacciInertPayments.paid_valuation
#print axioms FibonacciInertPayments.joint_inert_budget

#print axioms FibonacciInertPayments.reserved_class_budget

#print axioms FibonacciInertPayments.mod_sixty_cap
#print axioms FibonacciInertPayments.mod_fifteen_cap
