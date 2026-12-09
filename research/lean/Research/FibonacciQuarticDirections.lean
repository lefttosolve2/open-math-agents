import Research.FibonacciInertPayments

/-! The full Fibonacci residue modulo five detects two split-index classes in
addition to the inert classes. Its two exceptional index classes modulo forty
are shared with the trivial sign of the earlier character modulo eight. -/

namespace FibonacciQuarticDirections

open FibonacciRecipientPacking FibonacciInertPayments

/-- On odd indices the Fibonacci residue is the product of the residue of the
index modulo five and its sign modulo four. -/
theorem fibonacci_quartic {n : ℕ} (odd : n%2=1) :
    n.fib%5 = (if n%4=1 then n%5 else (5-n%5)%5) := by
  rw [fibonacci_mod_five]
  have table : ∀ a : Fin 20, a.val%2=1 →
      a.val.fib%5 = (if a.val%4=1 then a.val%5 else (5-a.val%5)%5) := by decide +kernel
  have eq := table ⟨n%20,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (by decide : 2∣20),Nat.mod_mod_of_dvd n (by decide : 4∣20),
    Nat.mod_mod_of_dvd n (by decide : 5∣20)] at eq
  exact eq odd

/-- At a split index congruent to 9 or 11 modulo twenty the full residue of
every consecutive layer is four modulo five. -/
theorem quartic_layer {d l : ℕ} (odd : d%2=1) (nz : d%5≠0) (res : l%20=9 ∨ l%20=11) :
    ((d*l).fib / d.fib)%5=4 := by
  let c := (d*l).fib / d.fib
  have eqn : c*d.fib = (d*l).fib := Nat.div_mul_cancel (Nat.fib_dvd d _ (dvd_mul_right ..))
  have cmp := congrArg (·%5) eqn
  rw [Nat.mul_mod,fibonacci_mod_five d,fibonacci_mod_five (d*l),Nat.mul_mod d l 20] at cmp
  have table : ∀ a b : Fin 20, ∀ z : Fin 5, (a.val%2=1 ∧ a.val%5≠0 ∧
      (b.val=9 ∨ b.val=11) ∧ (z.val*(a.val.fib%5))%5=((a.val*b.val)%20).fib%5) →
      z.val=4 := by decide +kernel
  apply table ⟨d%20,Nat.mod_lt _ (by decide)⟩ ⟨l%20,Nat.mod_lt _ (by decide)⟩
    ⟨c%5,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd d (by decide : 2∣20),Nat.mod_mod_of_dvd d (by decide : 5∣20)]
    using And.intro odd (And.intro nz (And.intro res cmp))

private theorem not_one_prime_factor {c : ℕ} (pos : 0<c) (nontrivial : c%5≠1) :
    ∃ q, q.Prime ∧ q∣c ∧ q%5≠1 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases prime : c.Prime
    · exact ⟨c,prime,dvd_refl c,nontrivial⟩
    obtain ⟨x,y,xl,yl,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ c)).mp prime
    have xp : 0<x := by by_contra! eq; simp [show x=0 by omega] at pos
    have yp : 0<y := by by_contra! eq; simp [show y=0 by omega] at pos
    by_cases hx : x%5≠1
    · obtain ⟨q,qp,div,res⟩ := ih x xl xp hx
      exact ⟨q,qp,div.trans (dvd_mul_right ..),res⟩
    · have hy : y%5≠1 := by
        intro he
        rw [Nat.mul_mod,not_ne_iff.mp hx,he] at nontrivial
        contradiction
      obtain ⟨q,qp,div,res⟩ := ih y yl yp hy
      exact ⟨q,qp,div.trans (dvd_mul_left ..),res⟩

/-- Each newly detected split-index direction contains a primitive recipient
whose successor pays its level or whose residue is minus one modulo five. -/
theorem quartic_primitive {l : ℕ} (lp : l.Prime) (big : 5<l) (res : l%20=9 ∨ l%20=11)
    (j : ℕ) : ∃ q, q.Prime ∧ 2<q ∧ PrimitiveAt q (l^(j+1)) ∧
      (l^(j+1) ∣ q+1 ∨ q%5=4) := by
  have odd := lp.odd_of_ne_two (by omega)
  have nz : l^j%5≠0 := by
    intro eq
    have div : 5∣l := Nat.Prime.dvd_of_dvd_pow (by decide) (Nat.dvd_of_mod_eq_zero eq)
    exact (lp.eq_one_or_self_of_dvd _ div).elim (by omega) (by omega)
  have modc := quartic_layer (Nat.odd_iff.mp (odd.pow (n:=j))) nz res
  rw [←pow_succ] at modc
  let c := (l^(j+1)).fib / (l^j).fib
  change c%5=4 at modc
  have posC : 0<c := lt_of_lt_of_le (show 0<c%5 by rw [modc]; decide) (Nat.mod_le c 5)
  obtain ⟨q,qp,div,qr⟩ := not_one_prime_factor posC (by omega)
  have pr : PrimitiveAt q (l^(j+1)) :=
    FibonacciPrimePowerLayers.prime_power_layer_primitive lp odd (by omega) j qp div
  have pos := pow_pos lp.pos j
  have size : 5 < l^(j+1) := by rw [pow_succ]; nlinarith
  have no2 : q≠2 := by rintro rfl; exact pr.2.2 3 (by decide) (by omega) (by decide)
  have no5 : q≠5 := by rintro rfl; exact pr.2.2 5 (by decide) size (by decide)
  have bigq : 2<q := by have := qp.two_le; omega
  refine ⟨q,qp,bigq,pr,?_⟩
  by_cases four : q%5=4
  · exact Or.inr four
  · have noZero : q%5≠0 := by
      intro zero
      exact no5 ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp (Nat.dvd_of_mod_eq_zero zero)).symm
    have inert : q%5=2 ∨ q%5=3 := by omega
    exact Or.inl (rank_dvd_index pr (FibonacciPrimePowerLayers.inert_dvd_fib_successor qp bigq inert)
      (by omega))

def activeIndexPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun l => 5<l ∧ l%40≠1 ∧ l%40≠39)

private theorem classes {l : ℕ} (lp : l.Prime) (big : 5<l) (lo : l%40≠1) (hi : l%40≠39) :
    (l%8=3 ∨ l%8=5) ∨ (l%5=2 ∨ l%5=3) ∨ (l%20=9 ∨ l%20=11) := by
  have odd := Nat.odd_iff.mp (lp.odd_of_ne_two (by omega))
  have nz : l%5≠0 := by
    intro eq
    exact (lp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero eq)).elim (by omega) (by omega)
  have table : ∀ r : Fin 40, (r.val%2=1 ∧ r.val%5≠0 ∧ r.val≠1 ∧ r.val≠39) →
      (r.val%8=3 ∨ r.val%8=5) ∨ (r.val%5=2 ∨ r.val%5=3) ∨
      (r.val%20=9 ∨ r.val%20=11) := by decide +kernel
  have eq := table ⟨l%40,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd l (by decide : 2∣40),Nat.mod_mod_of_dvd l (by decide : 5∣40),
    Nat.mod_mod_of_dvd l (by decide : 8∣40),Nat.mod_mod_of_dvd l (by decide : 20∣40)] at eq
  exact eq ⟨odd,nz,lo,hi⟩


/-- A simple odd prime in the unitary product cannot divide the rows of two
different prime bases. -/
theorem simple_row_unique {n r u v : ℕ} (hn : 0<n) (rp : r.Prime) (odd : 2<r)
    (simple : n.factorization r=1)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (um : u∈n.primeFactors) (vm : v∈n.primeFactors)
    (du : r∣u^(n.factorization u)+1) (dv : r∣v^(n.factorization v)+1) : u=v := by
  classical
  by_contra ne
  let row (b : ℕ) := b^(n.factorization b)+1
  have sub : ({u,v} : Finset ℕ) ⊆ n.primeFactors := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact um
    · simpa [Finset.mem_singleton.mp hw] using vm
  have two : r^2 ∣ ∏ b ∈ ({u,v} : Finset ℕ), row b := by
    simpa [pow_two,ne,row] using Nat.mul_dvd_mul du dv
  have product := two.trans (Finset.prod_dvd_prod_of_subset _ _ row sub)
  change r^2 ∣ ∏ b ∈ n.primeFactors, (b^(n.factorization b)+1) at product
  rw [balance] at product
  have no : ¬ r ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega
  have power := (rp.coprime_pow_of_not_dvd (m:=2) no).symm.dvd_mul_left.mp product
  have bounds := (rp.pow_dvd_iff_le_factorization hn.ne').mp power
  omega

/-- The candidate's simple exponents at 3, 5 and 19 force even exponents for
the two excluded recipient residues. The index assumptions rule out 5 and 19
in the Fibonacci rows themselves. -/
theorem saturated_rows {n h k : ℕ} (hn : 0<n) (ho : h%2=1) (ko : k%2=1)
    (h5 : h%5≠0) (k5 : k%5≠0)
    (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (small19 : n.factorization 19=1)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    {b : ℕ} (bp : b.Prime) (div : b∣h.fib ∨ b∣k.fib) (res : b%3=2 ∨ b%5=4) :
    Even (n.factorization b) := by
  have mem (l : ℕ) (lp : l.Prime) (once : n.factorization l=1) : l∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨lp,Nat.dvd_of_factorization_pos (by omega),hn.ne'⟩
  have no5 (u : ℕ) (odd : u%2=1) (nz : u%5≠0) : ¬5∣u.fib := by
    rw [Nat.dvd_iff_mod_eq_zero,fibonacci_quartic odd]
    split_ifs <;> omega
  have pr19 : PrimitiveAt 19 18 := by
    refine ⟨by decide,by decide,?_⟩
    intro d pos small
    interval_cases d <;> decide
  have no19 (u : ℕ) (odd : u%2=1) (d : 19∣u.fib) : False := by
    have rank := rank_dvd_index pr19 d (by omega)
    omega
  by_contra even
  have row : b+1∣b^(n.factorization b)+1 := by
    simpa only [one_pow] using (Nat.not_even_iff_odd.mp even).nat_add_dvd_pow_add_pow b 1
  rcases res with three|five
  · have eq : b=5 := simple_row_unique hn (r:=3) (by decide) (by decide) small3 balance
      (rows b bp div) (mem 5 (by decide) small5) ((show 3∣b+1 by omega).trans row)
      (by rw [small5]; decide)
    subst b
    exact div.elim (no5 h ho h5) (no5 k ko k5)
  · have eq : b=19 := simple_row_unique hn (r:=5) (by decide) (by decide) small5 balance
      (rows b bp div) (mem 19 (by decide) small19) ((show 5∣b+1 by omega).trans row)
      (by rw [small19]; decide)
    subst b
    exact div.elim (no19 h ho) (no19 k ko)

/-- Each active level either sends its prime power to an odd-exponent row,
or one of the two small-prime saturations forces its recipient to be even. -/
theorem active_witness {l n : ℕ} (lp : l.Prime) (big : 5<l) (lo : l%40≠1) (hi : l%40≠39)
    (signal : ℕ → Prop) (saturated : ∀ b : ℕ, b.Prime → 2<b → signal b →
      (b%3=2 ∨ b%5=4) → Even (n.factorization b)) (j : ℕ) :
    ∃ b : ℕ, b.Prime ∧ 2<b ∧ True ∧ PrimitiveAt b (l^(j+1)) ∧
      (signal b → Odd (n.factorization b) → l^(j+1) ∣ b+1) := by
  rcases classes lp big lo hi with neg|inert|split
  · obtain ⟨b,bp,bigq,res,pr⟩ := FibonacciResidueRecipients.negative_primitive lp big neg j
    exact ⟨b,bp,bigq,trivial,pr,fun div odd =>
      ((Nat.not_odd_iff_even.mpr (saturated b bp bigq div (Or.inl res))) odd).elim⟩
  · obtain ⟨b,bp,bigq,_,pr,next⟩ := inert_primitive lp big inert j
    exact ⟨b,bp,bigq,trivial,pr,fun _ _ => next⟩
  · obtain ⟨b,bp,bigq,pr,next⟩ := quartic_primitive lp big split j
    refine ⟨b,bp,bigq,trivial,pr,fun div odd => next.resolve_right ?_⟩
    exact fun res => (Nat.not_odd_iff_even.mpr (saturated b bp bigq div (Or.inr res))) odd


/-- A single deficit budget applies to every prime index direction outside
plus or minus one modulo forty. The branch supplies the two saturated rows. -/
theorem joint_quartic_budget {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (saturated : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      (b%3=2 ∨ b%5=4) → Even (n.factorization b))
    (S : Finset ℕ) (repeated : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S) :
    ∃ deficit : ℕ → ℕ, (∑ l ∈ activeIndexPrimes (h*k), deficit l) ≤ S.card ∧
      ∀ l ∈ activeIndexPrimes (h*k), deficit l ≤ (h*k).factorization l ∧
        ((h*k).factorization l - deficit l)*((h*k).factorization l - deficit l+1)
            ≤ 2*n.factorization l := by
  have data {l : ℕ} (hl : l∈activeIndexPrimes (h*k)) :
      l.Prime ∧ 5<l ∧ l%40≠1 ∧ l%40≠39 := by
    obtain ⟨mem,rest⟩ := Finset.mem_filter.mp hl
    exact ⟨Nat.prime_of_mem_primeFactors mem,rest⟩
  apply joint_layer_budget hn hp kp cop balance rows _ S (fun _ => True)
    (fun l hl => ⟨(data hl).1,by have := (data hl).2.1; omega⟩) _
    (fun b bp big _ div even => repeated b bp big div even)
  intro l hl j
  obtain ⟨lp,big,lo,hi⟩ := data hl
  exact active_witness lp big lo hi _ saturated j

/-- After cancelling the candidate against the product of the two indices,
at most 55 active prime factors remain, counted with multiplicity. An active
prime occurring twice in the indices must either survive this cancellation or
occur at least twice in the candidate. -/
theorem active_quotient_and_squares {m n : ℕ} (hm : 0 < m) (hn : 0<n)
    (deficit : ℕ → ℕ) (budget : (∑ l ∈ activeIndexPrimes m, deficit l) ≤ 55)
    (cost : ∀ l ∈ activeIndexPrimes m,
      (m.factorization l-deficit l)*(m.factorization l-deficit l+1) ≤ 2*n.factorization l)
    (R : Finset ℕ) (cap : R.card ≤ 55)
    (repeated : ∀ l ∈ activeIndexPrimes m, 2 ≤ n.factorization l → l ∈ R) :
    (∑ l ∈ activeIndexPrimes m, (m / m.gcd n).factorization l) ≤ 55 ∧
    ((activeIndexPrimes m).filter (fun l => 2 ≤ m.factorization l)).card ≤ 110 := by
  classical
  let L := activeIndexPrimes m
  let T (l : ℕ) := m.factorization l
  let E (l : ℕ) := n.factorization l
  let Q (l : ℕ) := (m / m.gcd n).factorization l
  have exp (l : ℕ) : Q l = T l-E l := by
    dsimp [Q,T,E]
    rw [Nat.factorization_div (Nat.gcd_dvd_left m n), Nat.factorization_gcd hm.ne' hn.ne']
    change m.factorization l - min (m.factorization l) (n.factorization l) = _
    omega
  have one {l : ℕ} (hl : l∈L) : Q l ≤ deficit l := by
    have c := cost l hl
    let r := T l-deficit l
    change r*(r+1) ≤ 2*E l at c
    have low : 2*r ≤ r*(r+1) := by
      by_cases h : r=0
      · simp [h]
      · nlinarith [Nat.mul_le_mul_right r (by omega : 1 ≤ r)]
    have le : r ≤ E l := by omega
    rw [exp]
    dsimp [r] at le
    omega
  have total : (∑ l ∈ L, Q l) ≤ 55 :=
    (Finset.sum_le_sum (fun _ hl => one hl)).trans budget
  let unpaid := L.filter (fun l => 0<Q l)
  have u : unpaid.card ≤ ∑ l ∈ unpaid, Q l := by
    simpa using (Finset.sum_le_sum (s:=unpaid) (fun l hl =>
      show 1 ≤ Q l from (Finset.mem_filter.mp hl).2))
  have small := u.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (f:=Q) (Finset.filter_subset _ _) (by intros; omega)).trans total)
  have inclusion : (L.filter (fun l => 2 ≤ T l)) ⊆ R ∪ unpaid := by
    intro l hl
    obtain ⟨mem,high⟩ := Finset.mem_filter.mp hl
    by_cases rep : 2≤E l
    · exact Finset.mem_union_left _ (repeated l mem rep)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,by rw [exp]; omega⟩)
  have upper := (Finset.card_le_card inclusion).trans (Finset.card_union_le ..)
  exact ⟨total,by change (L.filter (fun l => 2 ≤ T l)).card ≤ 110; omega⟩


/-- The newly covered 11 modulo 60 progression can join the two earlier
progressions in their common 55 slots. The entire 9 modulo 20 progression has
at most 110 distinct index bases. -/
theorem new_class_caps {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (saturated : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      (b%3=2 ∨ b%5=4) → Even (n.factorization b))
    (S : Finset ℕ) (cap : S.card ≤ 55)
    (rowBase : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S ∧ b%4=1)
    (indexBase : ∀ l ∈ (h*k).primeFactors, (l%3=2 ∨ l%20=9) → l∣n → 5<l → l∈S) :
    (((h*k).primeFactors.filter (fun l => l%60=11 ∨ l%60=23 ∨ l%60=47)).card ≤ 55) ∧
    (((h*k).primeFactors.filter (fun l => l%20=9)).card ≤ 110) := by
  classical
  let B := (h*k).primeFactors.filter (fun l => l%60=11 ∨ l%60=23 ∨ l%60=47)
  let A := (h*k).primeFactors.filter (fun l => l%20=9)
  let R := B.filter (fun l => l∣n)
  have first {l : ℕ} (hl : l∈B) : l∈activeIndexPrimes (h*k) ∧ 5<l ∧ l%3=2 ∧ l%4=3 := by
    obtain ⟨div,res⟩ := Finset.mem_filter.mp hl
    have h3 := Nat.mod_mod_of_dvd l (by decide : 3∣60)
    have h4 := Nat.mod_mod_of_dvd l (by decide : 4∣60)
    have h20 := Nat.mod_mod_of_dvd l (by decide : 20∣60)
    have h40 := Nat.mod_mod_of_dvd l (by decide : 20∣40)
    have low := Nat.mod_le l 60
    refine ⟨Finset.mem_filter.mpr ⟨div,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩
  have second {l : ℕ} (hl : l∈A) : l∈activeIndexPrimes (h*k) ∧ 5<l := by
    obtain ⟨div,res⟩ := Finset.mem_filter.mp hl
    have rel := Nat.mod_mod_of_dvd l (by decide : 20∣40)
    have low := Nat.mod_le l 20
    exact ⟨Finset.mem_filter.mpr ⟨div,by omega,by omega,by omega⟩,by omega⟩
  have reserve : R ⊆ S := by
    intro l hl
    obtain ⟨mem,div⟩ := Finset.mem_filter.mp hl
    obtain ⟨_,big,res,_⟩ := first mem
    exact indexBase l (Finset.mem_filter.mp mem).1 (Or.inl res) div big
  obtain ⟨d,budget,cost⟩ := joint_quartic_budget hn hp kp cop balance rows saturated (S \ R) (by
    intro b bp big div even
    obtain ⟨mem,res⟩ := rowBase b bp big div even
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    exact fun inR => by have := (first (Finset.mem_filter.mp inR).1).2.2.2; omega)
  have narrow := reserved_class_budget (n:=n) (m:=h*k) (by positivity) _ B S R
    (fun _ hl => (first hl).1) (Finset.filter_subset _ _) (fun _ hl hd => Finset.mem_filter.mpr ⟨hl,hd⟩)
    reserve d budget (fun l hl => (cost l hl).2)
  have wide := class_budget (n:=n) (m:=h*k) (by positivity) _ A S (fun _ hl => (second hl).1)
    (Finset.filter_subset _ _) (fun l hl hd => indexBase l (Finset.mem_filter.mp hl).1
      (Or.inr (Finset.mem_filter.mp hl).2) hd (second hl).2)
    d budget (fun l hl => (cost l hl).2)
  have rest := Finset.card_sdiff_add_card_eq_card reserve
  exact ⟨narrow.1.trans (narrow.2.trans cap),wide.1.trans (wide.2.trans (by omega))⟩

/-- With the simple exponents at 3, 5 and 19 and the cap on available
repeats, the active part of the cancelled quotient has at most 55 prime
factors with multiplicity. At most 110 active prime squares divide the index
product. -/
theorem pair_quotient_bound {n h k : ℕ} (hn : 0<n) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (ho : h%2=1) (ko : k%2=1) (h5 : h%5≠0) (k5 : k%5≠0)
    (small3 : n.factorization 3=1) (small5 : n.factorization 5=1)
    (small19 : n.factorization 19=1)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (rows : ∀ b : ℕ, b.Prime → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ n.primeFactors)
    (S : Finset ℕ) (cap : S.card ≤ 55)
    (rowBase : ∀ b : ℕ, b.Prime → 2<b → (b ∣ h.fib ∨ b ∣ k.fib) →
      Even (n.factorization b) → b ∈ S)
    (indexBase : ∀ l ∈ activeIndexPrimes (h*k), 2 ≤ n.factorization l → l ∈ S) :
    (∑ l ∈ activeIndexPrimes (h*k), ((h*k) / (h*k).gcd n).factorization l) ≤ 55 ∧
    ((activeIndexPrimes (h*k)).filter (fun l => 2 ≤ (h*k).factorization l)).card ≤ 110 := by
  obtain ⟨d,budget,cost⟩ := joint_quartic_budget hn hp kp cop balance rows
    (fun _ bp _ div res => saturated_rows hn ho ko h5 k5 small3 small5 small19 balance rows bp div res)
    S rowBase
  exact active_quotient_and_squares (by positivity) hn d (budget.trans cap) (fun l hl => (cost l hl).2)
    S cap indexBase

end FibonacciQuarticDirections
#print axioms FibonacciQuarticDirections.fibonacci_quartic
#print axioms FibonacciQuarticDirections.quartic_layer
#print axioms FibonacciQuarticDirections.quartic_primitive
#print axioms FibonacciQuarticDirections.joint_quartic_budget
#print axioms FibonacciQuarticDirections.active_quotient_and_squares
#print axioms FibonacciQuarticDirections.new_class_caps
#print axioms FibonacciQuarticDirections.simple_row_unique
#print axioms FibonacciQuarticDirections.saturated_rows
#print axioms FibonacciQuarticDirections.pair_quotient_bound
