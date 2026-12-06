import OMAStatements.S_oeis_a215199

/-!
# A215199 and the size of the first consecutive pair

Credit: @rongou. The size-versus-minimality issue was also noted by @perturbedmuffin
in desk note 565764. The finite exclusions below use congruences alone. The
asymptotic S-part input is Theorem 2.1(i) of Bugeaud, Evertse and Győry,
Acta Arithmetica 184 (2018), applied to X(X+1) with ε=1/50 for the
exclusion and with ε=1/(4D) for the exponential lower bounds.

https://arxiv.org/abs/1708.08290
-/

namespace OMA.R_oeis_a215199_R1

open OMA.S_oeis_a215199 Finset

/-- Adjacent integers occupy one residue class modulo the product of the prescribed powers. -/
theorem pair_congr {q s L x y : ℕ} (hco : q.Coprime s)
    (hx : q^L ∣ x) (hx' : s^L ∣ x+1) (hy : q^L ∣ y) (hy' : s^L ∣ y+1) :
    x ≡ y [MOD (q*s)^L] := by
  rw [mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (hco.pow L L)]
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm,
    Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr hx').trans (Nat.modEq_zero_iff_dvd.mpr hy').symm)⟩

theorem bases_ne {q s n x : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (h1 : q^n ∣ x) (h2 : s^n ∣ x+1) : q ≠ s := by
  rintro rfl
  have hd := dvd_pow_self q (by omega : n ≠ 0)
  have h := (Nat.dvd_add_right (hd.trans h1)).mp (hd.trans h2)
  exact hq.not_dvd_one h

theorem early_bases {p q r s n x : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (_hr : r.Prime) (hs : s.Prime) (h1 : x=p*q^n) (h2 : x+1=r*s^n)
    (hu : x+1 ≤ 9^n) :
    q ∈ ([2,3,5,7] : List ℕ) ∧ s ∈ ([2,3,5,7] : List ℕ) ∧ q ≠ s := by
  have hq0 : q^n ∣ x := h1 ▸ dvd_mul_left _ _
  have hs0 : s^n ∣ x+1 := h2 ▸ dvd_mul_left _ _
  have hqp := Nat.le_of_dvd (by rw [h1]; exact Nat.mul_pos hp.pos (pow_pos hq.pos _)) hq0
  have hsp := Nat.le_of_dvd (by omega : 0 < x+1) hs0
  have hqb : q ≤ 9 := (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp (by omega)
  have hsb : s ≤ 9 := (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp (by omega)
  have classify (b : ℕ) (hb : b.Prime) (hb' : b ≤ 9) : b ∈ ([2,3,5,7] : List ℕ) := by
    interval_cases b <;> norm_num at *
  exact ⟨classify _ hq hqb,classify _ hs hsb,bases_ne hn hq hq0 hs0⟩

/-- A prime cofactor different from the base determines the exponent uniquely. -/
theorem different_exponents {n m p q v : ℕ} (h : n < m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : p*q^n ≠ v*q^m := by
  intro he
  have hh : q^m = q^(m-n)*q^n := by rw [← pow_add,Nat.sub_add_cancel h.le]
  rw [hh,← Nat.mul_assoc] at he
  have hp' := Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos n) he
  have hd : q ∣ p := hp' ▸ (dvd_pow_self q (by omega : m-n ≠ 0)).trans (dvd_mul_left _ _)
  exact hpq ((Nat.dvd_prime hp).mp hd |>.resolve_left hq.ne_one).symm

/-- At two different exponents, candidates for the same ordered bases cannot both
    be smaller than the product of the lower powers. -/
theorem gap {n m p v q s x y : ℕ} (hnm : n < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hco : q.Coprime s)
    (hx : x=p*q^n) (hy : y=v*q^m) (hx' : s^n ∣ x+1) (hy' : s^m ∣ y+1) :
    (q*s)^n ≤ max x y := by
  by_contra! h
  have hmax := max_lt_iff.mp h
  have h1 : q^n ∣ x := hx ▸ dvd_mul_left _ _
  have h2 : q^m ∣ y := hy ▸ dvd_mul_left _ _
  have he := (pair_congr hco h1 hx' ((pow_dvd_pow q hnm.le).trans h2)
    ((pow_dvd_pow s hnm.le).trans hy')).eq_of_lt_of_lt hmax.1 hmax.2
  rw [hx,hy] at he
  exact different_exponents hnm hp hq hpq he

/-- The squarefree quadratic S-part estimate of Bugeaud, Evertse and Győry,
specialized to X(X+1) at exponent 13/25, rules out all sufficiently late
nonstandard candidates whose upper endpoint is at most 9^n. -/
theorem eventually_no_exotic_of_spart
    (hS : ∃ C : ℕ, ∀ x d : ℕ, 1 ≤ x → d ∣ x*(x+1) →
      (∀ b : ℕ, b.Prime → b ∣ d → b ∈ ([2,3,5,7] : List ℕ)) →
      d^25 ≤ C*(x*(x+1))^13) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q ∈ ([2,3,5,7] : List ℕ), ∀ s ∈ ([2,3,5,7] : List ℕ),
      10 ≤ q*s → ∀ x : ℕ, 1 ≤ x → x+1 ≤ 9^n → q^n ∣ x → ¬ s^n ∣ x+1 := by
  obtain ⟨C,hC⟩ := hS
  refine ⟨C^2+1,?_⟩
  intro n hn q hq s hs hprod x hx hbound hdiv hdiv'
  have primes (b : ℕ) (hb : b ∈ ([2,3,5,7] : List ℕ)) : b.Prime := by
    simp at hb; rcases hb with rfl|rfl|rfl|rfl <;> decide
  have supp (b : ℕ) (hb : b.Prime) (hd : b ∣ (q*s)^n) : b ∈ ([2,3,5,7] : List ℕ) := by
    rcases hb.dvd_mul.mp (hb.dvd_of_dvd_pow hd) with h | h
    · have := ((Nat.dvd_prime (primes _ hq)).mp h).resolve_left hb.ne_one; simpa [this] using hq
    · have := ((Nat.dvd_prime (primes _ hs)).mp h).resolve_left hb.ne_one; simpa [this] using hs
  have bound := hC x ((q*s)^n) hx (by rw [mul_pow]; exact Nat.mul_dvd_mul hdiv hdiv') supp
  have hxbound : x ≤ 9^n := by omega
  have hleft := Nat.pow_le_pow_left (Nat.pow_le_pow_left hprod n) 25
  have hright := Nat.pow_le_pow_left (Nat.mul_le_mul hxbound hbound) 13
  have hnum : (10^25)^n ≤ C*(9^26)^n := by
    calc
      _ = (10^n)^25 := by rw [← pow_mul,← pow_mul]; congr 1; omega
      _ ≤ _ := hleft.trans bound
      _ ≤ C*(9^n*9^n)^13 := Nat.mul_le_mul_left C hright
      _ = _ := by rw [← pow_two, ← pow_mul,← pow_mul,← pow_mul]; congr 2; omega
  have hb : 2*(9^26)^2 ≤ (10^25)^2 := by decide
  have hlow := Nat.pow_le_pow_left hb n
  have sw (z : ℕ) : (z^2)^n=(z^n)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  rw [mul_pow, sw, sw] at hlow
  have hhi := Nat.pow_le_pow_left hnum 2
  rw [mul_pow] at hhi
  have hf := Nat.le_of_mul_le_mul_right (hlow.trans hhi) (by positivity)
  have ht : n < 2^n := Nat.lt_pow_self (by decide)
  omega


/-- Below 9^n one ordered pair of exotic bases cannot recur at exponents
whose ratio is at most 22/21. -/
theorem separated {n m p v q s x y : ℕ} (hnm : n < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hco : q.Coprime s) (hqs : 10 ≤ q*s)
    (hx : x=p*q^n) (hy : y=v*q^m) (hx' : s^n ∣ x+1) (hy' : s^m ∣ y+1)
    (hbx : x+1 ≤ 9^n) (hby : y+1 ≤ 9^m) : 22*n < 21*m := by
  by_contra! h
  have bound : 9^m ≤ 10^n := (Nat.pow_le_pow_iff_left (by decide : 21 ≠ 0)).mp (by
    calc
      (9^m)^21 = 9^(21*m) := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ 9^(22*n) := Nat.pow_le_pow_right (by decide) h
      _ = (9^22)^n := pow_mul _ _ _
      _ ≤ (10^21)^n := Nat.pow_le_pow_left (by decide : 9^22 ≤ 10^21) _
      _ = (10^n)^21 := by rw [← pow_mul,← pow_mul,Nat.mul_comm])
  have hg := gap hnm hp hq hpq hco hx hy hx' hy'
  have hmax := max_lt_iff.mpr (show x < 9^m ∧ y < 9^m from
    ⟨lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0<9) hnm.le),by omega⟩)
  exact (not_lt_of_ge hg) (hmax.trans_le (bound.trans (Nat.pow_le_pow_left hqs n)))

/-- Per ordered pair there are at most 21 exponents in each binary size interval.
In particular the exceptional exponent count up to N is logarithmic. -/
theorem count_per_pair {q s N : ℕ} (hq : q.Prime) (hco : q.Coprime s) (hqs : 10 ≤ q*s)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ N ∧
      ∃ p x : ℕ, p.Prime ∧ p ≠ q ∧ x=p*q^n ∧ s^n ∣ x+1 ∧ x+1 ≤ 9^n) :
    T.card ≤ (N.log2+1)*21 := by
  let label (n : ℕ) := (n.log2, 21*n/2^n.log2)
  let U := (range (N.log2+1)) ×ˢ (Ico 21 42)
  have ht (n : ℕ) (h : 1 ≤ n) : 2^n.log2 ≤ n ∧ n < 2^n.log2*2 := by
    exact ⟨Nat.log2_self_le (by omega),by simpa [pow_succ] using (Nat.lt_log2_self (n := n))⟩
  have hm : Set.MapsTo label (T : Set ℕ) (U : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hl,hu,_⟩ := hT n hn
    obtain ⟨hd,hd'⟩ := ht n hl
    apply mem_product.mpr
    refine ⟨mem_range.mpr (by dsimp [label]; exact Nat.lt_succ_of_le ((Nat.le_log2 (by omega : N ≠ 0)).mpr ((Nat.log2_self_le (by omega : n ≠ 0)).trans hu))),mem_Ico.mpr ⟨?_,?_⟩⟩
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact Nat.mul_le_mul_left 21 hd
    · apply Nat.div_lt_of_lt_mul
      omega
  have ordered_ne {n m : ℕ} (hn : n ∈ T) (hmb : m ∈ T) (hnm : n < m) : label n ≠ label m := by
    intro he
    obtain ⟨hn',_,p,x,hp,hpq,hx,hsx,hbx⟩ := hT n hn
    obtain ⟨_,_,v,y,_,_,hy,hsy,hby⟩ := hT m hmb
    have far := separated hnm hp hq hpq hco hqs hx hy hsx hsy hbx hby
    have he1 : n.log2=m.log2 := congrArg Prod.fst he
    have he2 : 21*n/2^n.log2=21*m/2^m.log2 := congrArg Prod.snd he
    rw [← he1] at he2
    let D := 2^n.log2
    have dn := Nat.div_add_mod (21*n) D
    have dm := Nat.div_add_mod (21*m) D
    have hrem := Nat.mod_lt (21*m) (by dsimp [D]; positivity : 0<D)
    change 21*n/D=21*m/D at he2
    rw [← he2] at dm
    have hDn : D ≤ n := (ht n hn').1
    omega
  have hi : (T : Set ℕ).InjOn label := by
    intro n hn m hmem he
    rcases lt_trichotomy n m with h|h|h
    · exact (ordered_ne hn hmem h he).elim
    · exact h
    · exact (ordered_ne hmem hn h he.symm).elim
  have hc := card_le_card_of_injOn label hm hi
  simpa [U] using hc

/-- The published S-part estimates at all positive epsilons imply that every
admissible pair has lower exponential growth rate at least 6, and every pair
with a nonstandard choice of bases has rate at least 10. The integral power
inequalities avoid a choice of logarithm or a convention at missing terms. -/
theorem exponential_lower_rates
    (hS : ∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, ∀ x d : ℕ, 1 ≤ x → d ∣ x*(x+1) →
      (∀ b : ℕ, b.Prime → b ∣ d → b ∈ ([2,3,5,7] : List ℕ)) →
      d^(4*t) ≤ C*(x*(x+1))^(2*t+1))
    (D : ℕ) (hD : 1 ≤ D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q s x : ℕ, q.Prime → s.Prime → 1 ≤ x →
      q^n ∣ x → s^n ∣ x+1 →
      6^(n*D) ≤ (x+1)^(D+1) ∧ (10 ≤ q*s → 10^(n*D) ≤ (x+1)^(D+1)) := by
  obtain ⟨C,hC⟩ := hS D hD
  refine ⟨C+1,?_⟩
  intro n hn q s x hq hs hx hdiv hdiv'
  have hne := bases_ne (by omega) hq hdiv hdiv'
  have qtwo := hq.two_le
  have stwo := hs.two_le
  have prod6 : 6 ≤ q*s := by
    rcases eq_or_lt_of_le qtwo with eq|h
    · subst q; omega
    · nlinarith [Nat.mul_le_mul (show 3 ≤ q by omega) stwo]
  have qsmall := Nat.le_of_dvd hx hdiv
  have ssmall := Nat.le_of_dvd (by omega : 0 < x+1) hdiv'
  have pos : 0 < x+1 := by omega
  by_cases low : q ≤ 9 ∧ s ≤ 9
  · have smooth (b : ℕ) (hb : b.Prime) (hd : b ∣ (q*s)^n) : b ∈ ([2,3,5,7] : List ℕ) := by
      have small (a : ℕ) (ha : a.Prime) (ha' : a ≤ 9) : a ∈ ([2,3,5,7] : List ℕ) := by
        interval_cases a <;> norm_num at *
      rcases hb.dvd_mul.mp (hb.dvd_of_dvd_pow hd) with h|h
      · have e := ((Nat.dvd_prime hq).mp h).resolve_left hb.ne_one; exact e ▸ small q hq low.1
      · have e := ((Nat.dvd_prime hs).mp h).resolve_left hb.ne_one; exact e ▸ small s hs low.2
    have h := hC x ((q*s)^n) hx (by rw [mul_pow]; exact Nat.mul_dvd_mul hdiv hdiv') smooth
    have nx : n < q^n := Nat.lt_pow_self hq.one_lt
    have csmall : C ≤ x+1 := by omega
    have mulsmall : x*(x+1) ≤ (x+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have T : (q*s)^(n*D) ≤ (x+1)^(D+1) := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (by
      calc
        ((q*s)^(n*D))^4 = ((q*s)^n)^(4*D) := by rw [←pow_mul,←pow_mul]; congr 1; ring
        _ ≤ _ := h
        _ ≤ (x+1)*((x+1)^2)^(2*D+1) := Nat.mul_le_mul csmall (Nat.pow_le_pow_left mulsmall _)
        _ = (x+1)^(4*D+3) := by rw [←pow_mul,←pow_succ']; congr 1; omega
        _ ≤ (x+1)^(4*D+4) := Nat.pow_le_pow_right pos (by omega)
        _ = ((x+1)^(D+1))^4 := by rw [←pow_mul]; congr 1; omega)
    exact ⟨(Nat.pow_le_pow_left prod6 _).trans T,fun h => (Nat.pow_le_pow_left h _).trans T⟩
  · have B : 10^n ≤ x+1 := by
      rcases (by omega : 10 ≤ q ∨ 10 ≤ s) with h|h
      · have := (Nat.pow_le_pow_left h n).trans qsmall; omega
      · exact (Nat.pow_le_pow_left h n).trans ssmall
    have B' : 10^(n*D) ≤ (x+1)^(D+1) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left B D).trans (Nat.pow_le_pow_right pos (by omega))
    exact ⟨(Nat.pow_le_pow_left (by decide : 6 ≤ 10) _).trans B',fun _ => B'⟩

theorem ordinary_bases {q s : ℕ} (hq : q ∈ ([2,3,5,7] : List ℕ))
    (hs : s ∈ ([2,3,5,7] : List ℕ)) (hne : q ≠ s) (h : q*s < 10) :
    (q=2 ∨ q=3) ∧ (s=2 ∨ s=3) := by
  simp at hq hs
  rcases hq with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl <;> norm_num at *

/-- A witness for the first hundred exponents. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ q ∧ r ≠ s ∧
      a n = p*q^n ∧ a n+1 = r*s^n ∧ (q=2 ∨ q=3) ∧ (s=2 ∨ s=3)

/-- Explicit arithmetic exclusion, independent of either cofactor's primality. -/
def H2 : Prop := ∀ n : ℕ, 55 ≤ n → n ≤ 1000000 → ∀ q ∈ ([2,3,5,7] : List ℕ), ∀ s ∈ ([2,3,5,7] : List ℕ),
    q ≠ s → 10 ≤ q*s → ∀ x : ℕ, x+1 ≤ 9^n → q^n ∣ x → ¬ s^n ∣ x+1

/-- A small admissible pair, whenever any admissible pair exists. -/
def H3 : Prop := ∀ n : ℕ, 100 < n → (∃ k, Form n k ∧ Form n (k+1)) →
    ∃ k, Form n k ∧ Form n (k+1) ∧ k+1 ≤ 9^n

/-- The same exclusion above the computational range. The S-part bound implies
that this assertion can have only finitely many exceptions. -/
def H4 : Prop := ∀ n : ℕ, 1000000 < n → ∀ q ∈ ([2,3,5,7] : List ℕ), ∀ s ∈ ([2,3,5,7] : List ℕ),
    q ≠ s → 10 ≤ q*s → ∀ x : ℕ, x+1 ≤ 9^n → q^n ∣ x → ¬ s^n ∣ x+1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a215199.main := by
  intro initial finiteRange smallPair lateRange n hn existsPair
  by_cases hi : n ≤ 100
  · exact initial n hn hi
  obtain ⟨k,hk,hk',hsize⟩ := smallPair n (by omega) existsPair
  have spec := Nat.sInf_mem (s := {t : ℕ | Form n t ∧ Form n (t+1)}) existsPair
  change Form n (a n) ∧ Form n (a n+1) at spec
  obtain ⟨⟨p,q,hp,hq,hpq,hx⟩,⟨r,s,hr,hs,hrs,hy⟩⟩ := spec
  have hleast : a n ≤ k := Nat.sInf_le (s := {t : ℕ | Form n t ∧ Form n (t+1)}) ⟨hk,hk'⟩
  have hbound : a n+1 ≤ 9^n := by omega
  obtain ⟨qmem,smem,ne⟩ := early_bases hn hp hq hr hs hx hy hbound
  refine ⟨p,q,r,s,hp,hq,hr,hs,hpq,hrs,hx,hy,ordinary_bases qmem smem ne ?_⟩
  by_contra! hex
  have dq : q^n ∣ a n := hx ▸ dvd_mul_left _ _
  have ds : s^n ∣ a n+1 := hy ▸ dvd_mul_left _ _
  by_cases mid : n ≤ 1000000
  · exact finiteRange n (by omega) mid q qmem s smem ne hex (a n) hbound dq ds
  · exact lateRange n (by omega) q qmem s smem ne hex (a n) hbound dq ds

end OMA.R_oeis_a215199_R1
