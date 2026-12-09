import Research.WeirdPrimeTail1511

/-! Divisor subset sums in the four-prime tail above 1155. -/

namespace WeirdSubsetExtensions
open Finset

def SumFrom (D : Finset ℕ) (x : ℕ) : Prop := ∃ S ⊆ D, (∑ d ∈ S, d) = x

private def coreDigits : List ℕ :=
  [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := subsetMask ds; m ||| (m <<< d)

private theorem mask_sound (D : List ℕ) (nd : D.Nodup) (k : ℕ)
    (hit : (subsetMask D).testBit k = true) : SumFrom D.toFinset k := by
  induction D generalizing k with
  | nil =>
    have zero : k = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    rw [subsetMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at hit
    rcases hit with a | b
    · obtain ⟨S,sub,sum⟩ := ih nd' k a
      exact ⟨S,sub.trans (by simp),sum⟩
    · obtain ⟨le,bit⟩ := Bool.and_eq_true_iff.mp b
      have dk : d ≤ k := of_decide_eq_true le
      obtain ⟨S,sub,sum⟩ := ih nd' (k-d) bit
      have out : d ∉ S := fun vin => fresh (List.mem_toFinset.mp (sub vin))
      refine ⟨insert d S,by simpa using insert_subset_insert d sub,?_⟩
      rw [sum_insert out,sum]; omega

/-- A certified range of subset sums of the sixteen divisors, with nine exceptions. -/
def admissible (k : ℕ) : Prop := k ≤ 2304 ∧ k ∉ ([2,1147,1150,1151,1152,1153,1154,1157,2302] : List ℕ)
instance (k : ℕ) : Decidable (admissible k) := by unfold admissible; infer_instance

theorem core_sum {k : ℕ} (h : admissible k) : SumFrom (1155:ℕ).divisors k := by
  have table : ∀ u : Fin 2305, admissible u.val → (subsetMask coreDigits).testBit u.val = true := by
    decide +kernel
  have inside : k < 2305 := by have := h.1; omega
  have d : coreDigits.toFinset = (1155:ℕ).divisors := by decide +kernel
  rw [←d]
  exact mask_sound coreDigits (by decide) k (table ⟨k,inside⟩ h)

private theorem lift_digits {m p x y : ℕ} (_mp : 0 < m) (big : 1 < p) (nd : ¬p ∣ m)
    (A B D : Finset ℕ) (hA : A ⊆ m.divisors) (Ax : (∑ a ∈ A,a)=x)
    (By : (∑ b ∈ B,b)=y) (low : A ⊆ D) (high : ∀ b ∈ B,b*p ∈ D) :
    SumFrom D (x+y*p) := by
  let f := fun n : ℕ => n*p
  have inj : Function.Injective f := fun _ _ eq => Nat.eq_of_mul_eq_mul_right (by omega) eq
  have dis : Disjoint A (B.image f) := by
    refine disjoint_left.mpr ?_
    rintro a ha h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact nd ((dvd_mul_left p b).trans (Nat.dvd_of_mem_divisors (hA ha)))
  refine ⟨A ∪ B.image f,union_subset low (by
    intro t ht; obtain ⟨b,hb,rfl⟩ := mem_image.mp ht; exact high b hb),?_⟩
  rw [sum_union dis, sum_image (fun _ _ _ _ eq => inj eq), Ax]
  simp only [f, ← Finset.sum_mul, By]

private theorem lift_full {m p x y : ℕ} (mp : 0 < m) (big : 1 < p) (nd : ¬p ∣ m)
    (lo : SumFrom m.divisors x) (hi : SumFrom m.divisors y) :
    SumFrom (m*p).divisors (x+y*p) := by
  obtain ⟨A,a,ax⟩ := lo; obtain ⟨B,b,by'⟩ := hi
  have pos : m*p ≠ 0 := by positivity
  exact lift_digits mp big nd A B _ a ax by'
    (fun t ht => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (a ht)).trans (dvd_mul_right _ _),pos⟩)
    (fun t ht => Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors (b ht)) _,pos⟩)

private theorem lift_proper {m p x y : ℕ} (mp : 0 < m) (big : 1 < p) (nd : ¬p ∣ m)
    (lo : SumFrom m.divisors x) (hi : SumFrom m.properDivisors y) :
    SumFrom (m*p).properDivisors (x+y*p) := by
  obtain ⟨A,a,ax⟩ := lo; obtain ⟨B,b,by'⟩ := hi
  apply lift_digits mp big nd A B _ a ax by'
  · intro t ht
    have td := Nat.dvd_of_mem_divisors (a ht)
    exact Nat.mem_properDivisors.mpr ⟨td.trans (dvd_mul_right _ _),
      (Nat.le_of_dvd mp td).trans_lt (by nlinarith)⟩
  · intro t ht
    obtain ⟨td,lt⟩ := Nat.mem_properDivisors.mp (b ht)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right td _, Nat.mul_lt_mul_of_pos_right lt (by omega)⟩

private theorem two_digits {m p q v a b c : ℕ} (mp : 0 < m) (p1 : 1<p) (q1 : 1<q)
    (np : ¬p ∣ m) (nq : ¬q ∣ m*p) (high : SumFrom m.properDivisors v)
    (da : SumFrom m.divisors a) (db : SumFrom m.divisors b) (dc : SumFrom m.divisors c) :
    SumFrom (m*p*q).properDivisors (v*p*q + a*p+b*q+c) := by
  convert lift_proper (m := m*p) (p := q) (by positivity) q1 nq
    (lift_full mp p1 np dc da) (lift_proper mp p1 np db high) using 1; ring

private theorem scaled {m k x : ℕ} (pos : 0<k) (lo : SumFrom m.divisors x) :
    SumFrom (m*k).divisors (x*k) := by
  obtain ⟨A,sub,s⟩ := lo
  let f := fun a : ℕ => a*k
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_right pos h
  refine ⟨A.image f,?_,?_⟩
  · intro t ht; obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨d,nz⟩ := Nat.mem_divisors.mp (sub ha)
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right d _,mul_ne_zero nz pos.ne'⟩
  · rw [sum_image (fun _ _ _ _ h => inj h)]; simp [f,← Finset.sum_mul,s]

/-- Three core divisor sums contribute k full units to the proper-divisor
sum above two new primes. -/
def PairUnits (k p q : ℕ) : Prop :=
  ∃ a b c : ℕ, admissible a ∧ admissible b ∧ admissible c ∧ a*p+b*q+c = k*p*q

private theorem tail_nd (t : ℕ) (ht : t.Prime) (large : 11<t) : ¬t∣1155 := by
  intro h
  have ins : t ∈ (1155:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨ht,h,by decide⟩
  have fixed : (1155:ℕ).primeFactors = {3,5,7,11} := by decide +kernel
  rw [fixed] at ins; simp at ins; omega

private theorem prime_nd (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ne : a≠b) : ¬b∣a :=
  fun h => ne ((Nat.prime_dvd_prime_iff_eq hb ha).mp h).symm

private theorem pair_criterion_aux {p q r s i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (np : ¬p∣1155) (nq : ¬q∣1155*p) (nr : ¬r∣1155*p*q) (ns : ¬s∣1155*p*q*r)
    (six : i+j=6) (first : PairUnits i p q) (last : PairUnits j r s) :
    (1155*p*q*r*s).Pseudoperfect := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := first
  obtain ⟨d,e,f,hd,he,hf,eq'⟩ := last
  have init : SumFrom (1155:ℕ).properDivisors 1149 := ⟨_,Subset.rfl,by decide +kernel⟩
  have firstSum := two_digits (by decide : 0<1155) hp.one_lt hq.one_lt np nq init
    (core_sum ha) (core_sum hb) (core_sum hc)
  have pk := hp.pos; have qk := hq.pos; have rk := hr.pos; have sk := hs.pos
  have lift (z : ℕ) (hz : admissible z) : SumFrom (1155*p*q).divisors (z*(p*q)) := by
    simpa only [Nat.mul_assoc] using scaled (k := p*q) (by positivity) (core_sum hz)
  have full := two_digits (m := 1155*p*q) (by positivity) hr.one_lt hs.one_lt nr ns
    firstSum (lift d hd) (lift e he) (lift f hf)
  obtain ⟨S,sub,sum⟩ := full
  refine ⟨by positivity,S,sub,?_⟩
  rw [sum]
  linear_combination (norm := ring_nf) (r*s)*eq + (p*q)*eq' + (p*q*r*s)*six

/-- Pairing the four primes and supplying six units fills the deficit of
1155. The representation lifts to every positive multiple. -/
theorem four_prime_pair_criterion {p q r s i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 11 < p) (pq : p<q) (qr : q<r) (rs : r<s) (six : i+j=6)
    (first : PairUnits i p q) (last : PairUnits j r s) :
    (1155*p*q*r*s).Pseudoperfect := by
  have np := tail_nd p hp lo
  have nq : ¬q∣1155*p := fun h => (hq.dvd_mul.mp h).elim (tail_nd q hq (by omega)) (prime_nd _ _ hp hq pq.ne)
  have nr : ¬r∣1155*p*q := by
    simpa only [hr.dvd_mul,not_or] using
      And.intro (And.intro (tail_nd r hr (by omega)) (prime_nd _ _ hp hr (by omega))) (prime_nd _ _ hq hr qr.ne)
  have ns : ¬s∣1155*p*q*r := by
    simpa only [hs.dvd_mul,not_or] using And.intro (And.intro (And.intro (tail_nd s hs (by omega))
      (prime_nd _ _ hp hs (by omega))) (prime_nd _ _ hq hs (by omega))) (prime_nd _ _ hr hs rs.ne)
  exact pair_criterion_aux hp hq hr hs np nq nr ns six first last

private theorem upper_sum {k : ℕ} (lo : 1158 ≤ k) (hi : k ≤ 2301) : admissible k := by
  simp only [admissible,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega

/-- A small prime contributes three units on its own, with any companion. -/
theorem three_units_small {p q : ℕ} (lo : 389 ≤ p) (hi : p ≤ 767) : PairUnits 3 p q :=
  ⟨0,3*p,0,by decide,upper_sum (by omega) (by omega),by decide,by ring⟩

/-- Every pair of distinct primes between 389 and 1531 supplies three units.
For most pairs, the low digit is half the difference of the two primes. -/
theorem three_units_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389 ≤ p) (pq : p < q) (hi : q ≤ 1531) : PairUnits 3 p q := by
  by_cases small : p ≤ 767
  · exact three_units_small lo small
  by_cases edge : p < 773
  · have e : p = 769 := by
      have low : 768 ≤ p := by omega
      interval_cases p <;> first | rfl | norm_num at hp
    subst p
    by_cases aq : admissible q
    · exact ⟨q,1538,0,aq,by decide,by decide,by ring⟩
    have suspect : q = 1151 ∨ q = 1153 := by
      simp only [admissible,List.mem_cons,List.not_mem_nil,or_false] at aq
      have narrow : 1147 ≤ q ∧ q ≤ 1157 := by omega
      obtain ⟨a,b⟩ := narrow
      interval_cases q <;> first | decide | norm_num at hq
    rcases suspect with rfl | rfl
    · exact ⟨1155,1534,1528,by decide,by decide,by decide,by decide⟩
    · exact ⟨1155,1536,768,by decide,by decide,by decide,by decide⟩
  obtain ⟨u,pu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,qv⟩ := hq.odd_of_ne_two (by omega)
  have uBound : 386 ≤ u ∧ u<v ∧ v ≤ 765 := by omega
  have bu : admissible (3*u+1) := upper_sum (by omega) (by omega)
  have bv : admissible (3*v+2) := upper_sum (by omega) (by omega)
  by_cases gap : v-u=2
  · have midpoint : admissible (u+v+1) := by
      by_contra no
      simp only [admissible,List.mem_cons,List.not_mem_nil,or_false] at no
      have few : p=1145 ∨ p=1148 ∨ p=1149 ∨ p=1150 ∨ p=1151 ∨ p=1152 ∨ p=1155 := by omega
      rcases few with h|h|h|h|h|h|h
      · exact (by norm_num : ¬Nat.Prime 1145) (h ▸ hp)
      · exact (by norm_num : ¬Nat.Prime 1148) (h ▸ hp)
      · exact (by norm_num : ¬Nat.Prime 1149) (h ▸ hp)
      · exact (by norm_num : ¬Nat.Prime 1150) (h ▸ hp)
      · have hq' : q=1155 := by omega
        exact (by norm_num : ¬Nat.Prime 1155) (hq' ▸ hq)
      · exact (by norm_num : ¬Nat.Prime 1152) (h ▸ hp)
      · exact (by norm_num : ¬Nat.Prime 1155) (h ▸ hp)
    refine ⟨3*v+1,3*u+1,u+v+1,upper_sum (by omega) (by omega),bu,midpoint,?_⟩
    rw [pu,qv]; ring
  · have smallGap : admissible (v-u) := by
      simp only [admissible,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega
    refine ⟨3*v+2,3*u+1,v-u,bv,bu,smallGap,?_⟩
    rw [pu,qv]
    have z : v-u+u=v := by omega
    nlinarith only [z]

/-- Three units also fit an asymmetric pair. When p and q lie in the extra
range, use coefficients q and 2p. -/
theorem three_units_wide {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389 ≤ p) (pq : p < q)
    (range : p≤767 ∨ q≤1531 ∨ (p≤1150 ∧ q≤2301)) : PairUnits 3 p q := by
  by_cases a : p≤767
  · exact three_units_small lo a
  by_cases b : q≤1531
  · exact three_units_pair hp hq lo pq b
  obtain ⟨hp',hq'⟩ := (range.resolve_left a).resolve_left b
  exact ⟨q,2*p,0,upper_sum (by omega) hq',upper_sum (by omega) (by omega),by decide,by ring⟩

/-- All four primes in this interval give a pseudoperfect squarefree core. -/
theorem four_prime_uniform {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 389 ≤ p) (pq : p<q) (qr : q<r) (rs : r<s) (hi : s≤1531) :
    (1155*p*q*r*s).Pseudoperfect :=
  four_prime_pair_criterion hp hq hr hs (by omega) pq qr rs (by decide : 3+3=6)
    (three_units_pair hp hq lo pq (by omega)) (three_units_pair hr hs (by omega) rs hi)

/-- If one pair supplies the full deficit of six, the two-prime extension
is already pseudoperfect. -/
theorem two_prime_pair_criterion {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 11<p) (pq : p<q) (pair : PairUnits 6 p q) : (1155*p*q).Pseudoperfect := by
  have np := tail_nd p hp lo
  have nq : ¬q∣1155*p := fun h => (hq.dvd_mul.mp h).elim (tail_nd q hq (by omega))
    (prime_nd _ _ hp hq pq.ne)
  have init : SumFrom (1155:ℕ).properDivisors 1149 := ⟨_,Subset.rfl,by decide +kernel⟩
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := pair
  obtain ⟨S,sub,sum⟩ := two_digits (by decide : 0<1155) hp.one_lt hq.one_lt np nq init
    (core_sum ha) (core_sum hb) (core_sum hc)
  refine ⟨by have := hp.pos; have := hq.pos; positivity,S,sub,?_⟩
  rw [sum]; linear_combination (norm := ring_nf) eq

/-- Two small tail primes already give a pseudoperfect divisor. -/
theorem small_pair_pseudoperfect {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389 ≤ p) (pq : p<q) (hi : q≤767) : (1155*p*q).Pseudoperfect := by
  apply two_prime_pair_criterion hp hq (by omega) pq
  exact ⟨3*q,3*p,0,upper_sum (by omega) (by omega),upper_sum (by omega) (by omega),by decide,by ring⟩

/-- Allocating six units as 3+3, 4+2, or 5+1 gives three rectangles of
two-prime cores. Only 1151 and 1153 need adjusted small digits. -/
theorem wide_pair_pseudoperfect {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (pq : p<q) (range : q≤767 ∨ (p≤575 ∧ q≤1150) ∨ (p≤459 ∧ q≤2301)) :
    (1155*p*q).Pseudoperfect := by
  by_cases small : q≤767
  · exact small_pair_pseudoperfect hp hq lo pq small
  apply two_prime_pair_criterion hp hq (by omega) pq
  rcases range.resolve_left small with ⟨p1,q1⟩ | ⟨p1,q1⟩
  · exact ⟨2*q,4*p,0,upper_sum (by omega) (by omega),upper_sum (by omega) (by omega),by decide,by ring⟩
  · have digit : admissible (5*p) := upper_sum (by omega) (by omega)
    by_cases good : admissible q
    · exact ⟨q,5*p,0,good,digit,by decide,by ring⟩
    have suspect : q=1151 ∨ q=1153 := by
      simp only [admissible,List.mem_cons,List.not_mem_nil,or_false] at good
      have narrow : 1147 ≤ q ∧ q ≤ 1157 := by omega
      obtain ⟨a,b⟩ := narrow
      interval_cases q <;> first | decide | norm_num at hq
    rcases suspect with rfl | rfl
    · exact ⟨1148,5*p,3*p,by decide,digit,upper_sum (by omega) (by omega),by ring⟩
    · exact ⟨1149,5*p,4*p,by decide,digit,upper_sum (by omega) (by omega),by ring⟩

/-- Positive multiples preserve a proper-divisor sum after scaling its witnesses. -/
theorem pseudoperfect_multiple {m n : ℕ} (hm : m.Pseudoperfect) (hn : 0<n) (dvd : m∣n) :
    n.Pseudoperfect := FourPrimeTail.pseudoperfect_of_dvd hm hn dvd

theorem small_pair_all_multiples {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (pq : p<q) (hi : q≤767) (pos : 0<n) (dvd : 1155*p*q∣n) :
    n.Pseudoperfect := pseudoperfect_multiple (small_pair_pseudoperfect hp hq lo pq hi) pos dvd

/-- Pairing the middle two primes and the outer two allows asymmetric size bounds. -/
theorem four_prime_cross_pair_criterion {p q r s i j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 11<p) (pq : p<q) (qr : q<r) (rs : r<s) (six : i+j=6)
    (mid : PairUnits i q r) (outer : PairUnits j p s) :
    (1155*p*q*r*s).Pseudoperfect := by
  have nr : ¬r∣1155*q := fun h => (hr.dvd_mul.mp h).elim (tail_nd r hr (by omega))
    (prime_nd _ _ hq hr qr.ne)
  have np : ¬p∣1155*q*r := by
    simpa only [hp.dvd_mul,not_or] using And.intro (And.intro (tail_nd p hp (by omega))
      (prime_nd _ _ hq hp (by omega))) (prime_nd _ _ hr hp (by omega))
  have ns : ¬s∣1155*q*r*p := by
    simpa only [hs.dvd_mul,not_or] using And.intro (And.intro (And.intro (tail_nd s hs (by omega))
      (prime_nd _ _ hq hs (by omega))) (prime_nd _ _ hr hs rs.ne)) (prime_nd _ _ hp hs (by omega))
  have h := pair_criterion_aux hq hr hp hs (tail_nd q hq (by omega)) nr np ns six mid outer
  convert h using 1; ring

/-- One small prime can absorb an arbitrarily large last prime. The middle
pair covers the symmetric and asymmetric ranges. -/
theorem four_prime_unbounded_last {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 389 ≤ p) (pq : p<q) (qr : q<r) (rs : r<s) (small : p≤767)
    (mid : q≤767 ∨ r≤1531 ∨ (q≤1150 ∧ r≤2301)) :
    (1155*p*q*r*s).Pseudoperfect :=
  four_prime_cross_pair_criterion hp hq hr hs (by omega) pq qr rs (by decide : 3+3=6)
    (three_units_wide hq hr (by omega) qr mid) (three_units_small lo small)

/-- Every positive choice of the four exponents inherits the squarefree witness. -/
theorem four_prime_powers {p q r s a b c d : ℕ}
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (core : (1155*p*q*r*s).Pseudoperfect) :
    (1155*p^a*q^b*r^c*s^d).Pseudoperfect := by
  apply pseudoperfect_multiple core (by positivity)
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 1155) (dvd_pow_self p ha.ne')) (dvd_pow_self q hb.ne'))
    (dvd_pow_self r hc.ne')) (dvd_pow_self s hd.ne')

/-- Restrictions on the four ordered primes in any remaining weird number,
uniformly over all positive exponents and without a bound on the integer. -/
theorem weird_tail_constraints {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 389≤p) (pq : p<q) (qr : q<r) (rs : r<s)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (weird : (1155*p^a*q^b*r^c*s^d).Weird) :
    1531<s ∧ 767<q ∧ (p≤575 → 1150<q) ∧ (p≤459 → 2301<q) ∧
    ((p≤767 ∨ (p≤1150 ∧ s≤2301)) → 1531<r ∧ (q≤1150 → 2301<r)) := by
  have no : ¬(1155*p*q*r*s).Pseudoperfect := fun h =>
    weird.2 (four_prime_powers hp.pos hq.pos hr.pos hs.pos ha hb hc hd h)
  have pos : 0<1155*p*q*r*s := by
    have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; positivity
  have noPair (range : q≤767 ∨ (p≤575 ∧ q≤1150) ∨ (p≤459 ∧ q≤2301)) : False :=
    no (pseudoperfect_multiple (wide_pair_pseudoperfect hp hq lo pq range) pos
      ((dvd_mul_right (1155*p*q) r).trans (dvd_mul_right _ s)))
  refine ⟨lt_of_not_ge (fun h => no (four_prime_uniform hp hq hr hs lo pq qr rs h)),
    lt_of_not_ge (fun h => noPair (Or.inl h)),
    fun h => lt_of_not_ge (fun hq' => noPair (Or.inr (Or.inl ⟨h,hq'⟩))),
    fun h => lt_of_not_ge (fun hq' => noPair (Or.inr (Or.inr ⟨h,hq'⟩))), ?_⟩
  intro outer
  have out := three_units_wide hp hs lo (by omega : p<s)
    (outer.imp_right (fun hi => Or.inr hi))
  have noMid (h : q≤767 ∨ r≤1531 ∨ (q≤1150 ∧ r≤2301)) : False :=
    no (four_prime_cross_pair_criterion hp hq hr hs (by omega) pq qr rs (by decide : 3+3=6)
      (three_units_wide hq hr (by omega) qr h) out)
  exact ⟨lt_of_not_ge (fun h => noMid (Or.inr (Or.inl h))),
    fun h => lt_of_not_ge (fun hr' => noMid (Or.inr (Or.inr ⟨h,hr'⟩)))⟩

/-- Before 389 the exponent-one factor 1155p already sums its proper
divisors to itself on a subset. The missing six units cost only 6p. -/
theorem first_prime_pseudoperfect {p : ℕ} (hp : p.Prime) (lo : 11 < p) (hi : p < 389) :
    (1155*p).Pseudoperfect := by
  have bound : p ≤ 383 := by
    by_contra! small
    interval_cases p <;> norm_num at hp
  have odd := hp.odd_of_ne_two (by omega)
  have poss : admissible (6*p) := by
    simp only [admissible,List.mem_cons,List.not_mem_nil,or_false]
    obtain ⟨v,hv⟩ := odd
    omega
  have init : SumFrom (1155:ℕ).properDivisors 1149 := ⟨_,Subset.rfl,by decide +kernel⟩
  obtain ⟨S,sub,total⟩ := lift_proper (by decide : 0 < 1155) hp.one_lt
    (tail_nd p hp lo) (core_sum poss) init
  refine ⟨Nat.mul_pos (by decide) hp.pos,S,sub,?_⟩
  rw [total]; ring

/-- A hypothetical weird number with exactly the specified four initial
prime factors must have a first tail prime from 389 through 1499, and
its last prime must be at least 1543. Both bounds are independent of size. -/
theorem remaining_prime_window {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 11 < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (weird : (1155*p^a*q^b*r^c*s^d).Weird) :
    389 ≤ p ∧ p ≤ 1499 ∧ 1543 ≤ s := by
  have lo : 389 ≤ p := by
    by_contra! small
    apply weird.2
    apply FourPrimeTail.pseudoperfect_of_dvd (first_prime_pseudoperfect hp start small) weird.pos
    exact (Nat.mul_dvd_mul (dvd_refl 1155) (dvd_pow_self p ha.ne')).trans
      (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have ub : p < 1511 := by
    by_contra! h
    exact FourPrimeTail.Tail1511.not_weird_from_1511 hp hq hr hs h pq qr rs ha hb hc hd weird
  have upper : p ≤ 1499 := by
    by_contra! small
    interval_cases p <;> norm_num at hp
  have large := (weird_tail_constraints hp hq hr hs lo pq qr rs ha hb hc hd weird).1
  refine ⟨lo,upper,?_⟩
  by_contra! small
  interval_cases s <;> norm_num at hs

end WeirdSubsetExtensions
#print axioms WeirdSubsetExtensions.four_prime_pair_criterion

#print axioms WeirdSubsetExtensions.four_prime_uniform

#print axioms WeirdSubsetExtensions.small_pair_all_multiples
#print axioms WeirdSubsetExtensions.four_prime_unbounded_last
#print axioms WeirdSubsetExtensions.four_prime_powers

#print axioms WeirdSubsetExtensions.wide_pair_pseudoperfect
#print axioms WeirdSubsetExtensions.weird_tail_constraints
#print axioms WeirdSubsetExtensions.first_prime_pseudoperfect
#print axioms WeirdSubsetExtensions.remaining_prime_window
