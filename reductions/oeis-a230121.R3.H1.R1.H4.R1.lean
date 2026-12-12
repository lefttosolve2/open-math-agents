import OMAReductions.R_oeis_a230121_R3_H1_R1

-- Reduction oeis-a230121.R3.H1.R1.H4.R1 of step oeis-a230121.R3.H1.R1.H4
-- Credit: @inflation

namespace OMA.R_oeis_a230121_R3_H1_R1_H4_R1

open Finset

/-!
The finite part uses the polynomial certificate theorem in the parent reduction.
The large part uses the norms a²+ab+b² of the successive gaps of the three parts.

For each prime p = 2 mod 3 we forbid a congruence modulo 2p in the variable t.
The product V multiplies the exact fractions of allowed residue classes, including
the factor for p = 2. No independence of these tests on the finite interval is
assumed in the proof. H1 and H2 are the remaining sieve estimates.
-/

/-- Lower bound for the count left after removing the primes with p³ ≤ n². -/
def H1 : Prop :=
  ∀ n k : ℕ, k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (803985 ≤ k ∧ k%105 ∈ ([19,40,64,85] : List ℕ) ∧ k%13 ∈ ([1,6,11] : List ℕ) ∧
      k%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) ∧
      k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ)) →
    let I := Icc ((3*n+4)/5) (7*n/10)
    let E := fun t : ℕ => (3*t*(t+1)-n*(n+3))/2
    let P := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ p^3 ≤ n^2
    let S := I.filter fun t => ∀ p ∈ P, ¬p ∣ E t
    let V := ∏ p ∈ P, (#{u ∈ range (2*p) | 3*u*(u+1)%(2*p) ≠ n*(n+3)%(2*p)} : ℚ) / (2*p)
    (#I : ℚ) * V / 2 ≤ (#S : ℚ)

/-- Upper bound for the total loss from the remaining primes through n/2. -/
def H2 : Prop :=
  ∀ n k : ℕ, k*(k+1) = 2*(n+3) → (4*n+13).Prime →
    (803985 ≤ k ∧ k%105 ∈ ([19,40,64,85] : List ℕ) ∧ k%13 ∈ ([1,6,11] : List ℕ) ∧
      k%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) ∧
      k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ)) →
    let I := Icc ((3*n+4)/5) (7*n/10)
    let E := fun t : ℕ => (3*t*(t+1)-n*(n+3))/2
    let P := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ p^3 ≤ n^2
    let S := I.filter fun t => ∀ p ∈ P, ¬p ∣ E t
    let V := ∏ p ∈ P, (#{u ∈ range (2*p) | 3*u*(u+1)%(2*p) ≠ n*(n+3)%(2*p)} : ℚ) / (2*p)
    let Q := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ n^2 < p^3 ∧ 2*p ≤ n
    ((∑ p ∈ Q, #{t ∈ S | p ∣ E t} : ℕ) : ℚ) < (#I : ℚ) * V / 2

/-- Convert the two integral coordinates to a nonnegative sector of the hexagonal lattice. -/
lemma sector (x y : ℤ) :
    ∃ a b : ℕ, x^2 + x*y + y^2 = (a:ℤ)^2 + a*b + (b:ℤ)^2 := by
  have pos (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (he : x^2 + x*y + y^2 = u^2 + u*v + v^2) :
      ∃ a b : ℕ, x^2 + x*y + y^2 = (a:ℤ)^2 + a*b + (b:ℤ)^2 := by
    exact ⟨u.toNat, v.toNat, by rwa [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv]⟩
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · exact pos x y hx hy rfl
    by_cases h : 0 ≤ x + y
    · exact pos (x+y) (-y) h (by omega) (by ring)
    · exact pos (-(x+y)) x (by omega) hx (by ring)
  · by_cases hy : 0 ≤ y
    · by_cases h : 0 ≤ x + y
      · exact pos (x+y) (-x) h (by omega) (by ring)
      · exact pos (-(x+y)) y (by omega) hy (by ring)
    · exact pos (-x) (-y) (by omega) (by omega) (by ring)

lemma norm_mul (m n : ℕ)
    (hm : ∃ x y : ℤ, (m:ℤ) = x^2 + x*y + y^2)
    (hn : ∃ x y : ℤ, (n:ℤ) = x^2 + x*y + y^2) :
    ∃ x y : ℤ, (↑(m*n:ℕ) : ℤ) = x^2 + x*y + y^2 := by
  obtain ⟨a,b,hab⟩ := hm
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨a*c-b*d, a*d+b*c+b*d, ?_⟩
  rw [Nat.cast_mul, hab, hcd]
  ring

/-- If a prime divides the norm of a nonzero short vector, that norm equals the prime. -/
lemma norm_short (p : ℕ) (ho : Odd p) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (ha : a^2 < (p:ℤ)) (hb : b^2 < (p:ℤ)) (hd : (p:ℤ) ∣ a^2 + a*b + b^2) :
    (p:ℤ) = a^2 + a*b + b^2 := by
  have hpos : 0 < a^2 + a*b + b^2 := by
    rcases hab with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a+2*b)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (b+2*a)]
  have hlt : a^2 + a*b + b^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨c,hc⟩ := hd
  have hc0 : 1 ≤ c := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) (show c ≤ 0 by omega)
    omega
  have hc3 : c < 3 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg p)]
  have he : c = 1 ∨ c = 2 := by omega
  rcases he with rfl | rfl
  · simpa using hc.symm
  · obtain ⟨q,hq⟩ := ho
    have ha2 : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
    have hb2 : b = 2*(b/2) ∨ b = 2*(b/2)+1 := by omega
    have hp2 : (p:ℤ) = 2*(q:ℤ)+1 := by exact_mod_cast hq
    rcases ha2 with ha' | ha' <;> rcases hb2 with hb' | hb' <;>
      rw [ha', hb', hp2] at hc <;> ring_nf at hc <;> omega

lemma cube_root {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ w : ZMod p, w^2 + w + 1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hw : (u : ZMod p) ≠ 1 := by
    intro h
    have h1 : u = 1 := Units.ext h
    have := orderOf_eq_one_iff.mpr h1
    omega
  have hw3 : (u : ZMod p)^3 = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hu] at h
    simpa using congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h
  refine ⟨u, (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hw)⟩
  linear_combination hw3

lemma short_difference {p : ℕ} (hp : p.Prime) (i j : Fin (p.sqrt+1)) :
    ((i.val:ℤ)-j.val)^2 < (p:ℤ) := by
  have hl : p.sqrt ^ 2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro he
    have hd := hp.dvd_of_dvd_pow (show p ∣ p.sqrt ^ 2 by rw [he])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sqrt_pos.mpr hp.pos) (Nat.sqrt_lt_self hp.one_lt)) hd
  have hh : (p.sqrt:ℤ)^2 < (p:ℤ) := by exact_mod_cast hl
  have h1 : 0 ≤ (p.sqrt:ℤ) - (i.val-j.val : ℤ) := by omega
  have h2 : 0 ≤ (p.sqrt:ℤ) + (i.val-j.val : ℤ) := by omega
  nlinarith [mul_nonneg h1 h2]

/-- A collision in a square of side floor(sqrt p)+1 gives a representation of p. -/
lemma norm_prime (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ a b : ℤ, (p:ℤ) = a^2 + a*b + b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := cube_root hp hmod
  let f := fun z : Fin (p.sqrt+1) × Fin (p.sqrt+1) =>
    (z.1.val : ZMod p) - w*z.2.val
  have hs : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  obtain ⟨⟨i,j⟩,⟨u,v⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hs
  let a : ℤ := i.val - (u.val:ℤ)
  let b : ℤ := j.val - (v.val:ℤ)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hne
    dsimp [a,b] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have ha : (a : ZMod p) = w * b := by
    dsimp [f] at he
    dsimp [a,b]
    push_cast
    linear_combination he
  have hd : (p:ℤ) ∣ a^2 + a*b + b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ha]
    linear_combination (b : ZMod p)^2 * hw
  exact ⟨a, b, norm_short p (hp.eq_two_or_odd'.resolve_left (by omega)) a b hab
    (short_difference hp i u) (short_difference hp j v) hd⟩

/-- Since N is 1 modulo 3, the last prime factor is forced. Sieve only up to its square root. -/
lemma norm_sieved (N : ℕ) (hmod : N % 3 = 1)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 2 → p^2 ≤ N → ¬p ∣ N) :
    ∃ x y : ℤ, (N:ℤ) = x^2 + x*y + y^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h1 : N = 1
    · exact ⟨1,0, by simp [h1]⟩
    by_cases hp : N.Prime
    · exact norm_prime N hp hmod
    let p := N.minFac
    have hN : 0 < N := by omega
    have hpr : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ N := Nat.minFac_dvd N
    have hps : p^2 ≤ N := Nat.minFac_sq_le_self hN hp
    have hp2 : p % 3 ≠ 2 := fun h => hs p hpr h hps hd
    obtain ⟨m,he⟩ := hd
    have hm : m < N := by
      have hm0 : 0 < m := Nat.pos_of_mul_pos_left (he ▸ hN : 0 < p * m)
      have hh := Nat.mul_lt_mul_of_pos_right hpr.one_lt hm0
      omega
    have hm' : p % 3 = 1 ∧ m % 3 = 1 := by
      rw [he, Nat.mul_mod] at hmod
      have hr : p%3 = 0 ∨ p%3 = 1 := by omega
      rcases hr with h | h <;> rw [h] at hmod <;> simp at hmod
      omega
    have hc := ih m hm hm'.2 (by
      intro q hq hq2 hs' hd'
      exact hs q hq hq2 (hs'.trans hm.le) (he ▸ hd'.mul_left p))
    rw [he]
    exact norm_mul p m (norm_prime p hpr hm'.1) hc

/-- Consecutive gaps a,b reconstruct the ordered triple once 2a+b has the right residue. -/
lemma gaps (n N t a b : ℕ) (hn : 3 ≤ n) (he : 2*N+n*(n+3) = 3*t*(t+1))
    (hl : 4*N ≤ (n-3)^2) (hab : N = a^2+a*b+b^2) (hr : (2*a+b)%3 = n%3) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have hg : 2*a+b ≤ n-3 := by nlinarith
  let x := (n-(2*a+b))/3
  have hx : 0 < x := by dsimp [x]; omega
  have hsum : x+(x+a)+(x+a+b) = n := by dsimp [x]; omega
  have hid : 3*(x*(x+1)+(x+a)*(x+a+1)+(x+a+b)*(x+a+b+1)) =
      2*N+n*(n+3) := by rw [hab, ← hsum]; ring
  refine ⟨x,x+a,x+a+b,t,hx,by omega,by omega,hsum,?_⟩
  have h (u : ℕ) : u*(u+1)/2*2 = u*(u+1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self u).two_dvd
  linarith only [he, hid, h x, h (x+a), h (x+a+b), h t]

lemma orient (n N t : ℕ) (hn : 3 ≤ n) (hnr : n % 3 = 1)
    (he : 2*N+n*(n+3) = 3*t*(t+1)) (hl : 4*N ≤ (n-3)^2)
    (hrep : ∃ u v : ℤ, (N:ℤ) = u^2+u*v+v^2) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  obtain ⟨u,v,huv⟩ := hrep
  obtain ⟨a,b,h⟩ := sector u v
  have hab : N = a^2+a*b+b^2 := by exact_mod_cast huv.trans h
  have hN : N%3 = 1 := by
    rw [mul_assoc 3 t] at he
    have hmul : n*(n+3)%3 = 1 := by rw [Nat.mul_mod, hnr]; omega
    omega
  have hz : (2*a+b)%3 ≠ 0 := by
    intro hz
    have h0 : (2*a+b)^2 % 3 = 0 := by rw [Nat.pow_mod, hz]
    have hi : (2*a+b)^2 + 3*b^2 = 4*N := by rw [hab]; ring
    omega
  by_cases hr : (2*a+b)%3 = n%3
  · exact gaps n N t a b hn he hl hab hr
  · exact gaps n N t b a hn he hl (by rw [hab]; ring) (by omega)

/-- A short central interval leaves enough room for every representation in the positive sector. -/
lemma central (n t : ℕ) (hn : 100 ≤ n) (hnr : n%3 = 1)
    (ht : t ∈ Icc ((3*n+4)/5) (7*n/10)) :
    let N := (3*t*(t+1) - n*(n+3))/2
    2*N+n*(n+3) = 3*t*(t+1) ∧ N%3 = 1 ∧ 4*N ≤ (n-3)^2 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  have ha : 3*n ≤ 5*t := by omega
  have hb : 10*t ≤ 7*n := by omega
  have hlo : n*(n+3) ≤ 3*t*(t+1) := by
    nlinarith only [ha, Nat.mul_le_mul ha ha, Nat.mul_le_mul_right n hn, hn]
  have hhi : 2*t*(t+1) ≤ n^2 := by
    nlinarith only [hb, Nat.mul_le_mul hb hb, Nat.mul_le_mul_right n hn, hn]
  have hn2 : 2 ∣ n*(n+3) := by
    rw [show n*(n+3) = n*(n+1)+2*n by ring]
    exact dvd_add (Nat.even_mul_succ_self n).two_dvd (dvd_mul_right 2 n)
  have ht2 : 2 ∣ 3*t*(t+1) := by
    rw [mul_assoc]
    exact ((Nat.even_mul_succ_self t).two_dvd).mul_left 3
  let N := (3*t*(t+1)-n*(n+3))/2
  have he : 2*N+n*(n+3) = 3*t*(t+1) := by unfold N; omega
  refine ⟨he, ?_, ?_⟩
  · change N%3 = 1
    rw [mul_assoc 3 t] at he
    have hmul : n*(n+3)%3 = 1 := by rw [Nat.mul_mod, hnr]; omega
    omega
  · change 4*N ≤ (n-3)^2
    nlinarith only [he,hhi, show n-3+3 = n by omega]

lemma triangular_of_sieved (n t : ℕ) (hn : 100 ≤ n) (hnr : n%3 = 1)
    (ht : t ∈ Icc ((3*n+4)/5) (7*n/10))
    (hs : ∀ p : ℕ, p.Prime → p%3 = 2 → 2*p ≤ n → ¬p ∣ (3*t*(t+1)-n*(n+3))/2) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  obtain ⟨he, hm, hl⟩ := central n t hn hnr ht
  apply orient n _ t (by omega) hnr he hl
  apply norm_sieved _ hm
  intro p hp hp2 hpN
  apply hs p hp hp2
  have : 2*p ≤ n-3 := by nlinarith
  omega

lemma avoid_large (S Q : Finset ℕ) (E : ℕ → ℕ)
    (h : (∑ p ∈ Q, #{t ∈ S | p ∣ E t}) < #S) :
    ∃ t ∈ S, ∀ p ∈ Q, ¬p ∣ E t := by
  by_contra! hc
  have hsub : S ⊆ Q.biUnion (fun p => S.filter fun t => p ∣ E t) := by
    intro t ht
    obtain ⟨p,hp,hd⟩ := hc t ht
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ht,hd⟩⟩
  exact h.not_ge ((card_le_card hsub).trans card_biUnion_le)

lemma sieve_witness (n : ℕ) (hn : 100 ≤ n) (hnr : n%3 = 1)
    (h :
      let I := Icc ((3*n+4)/5) (7*n/10)
      let E := fun t : ℕ => (3*t*(t+1)-n*(n+3))/2
      let P := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ p^3 ≤ n^2
      let Q := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ n^2 < p^3 ∧ 2*p ≤ n
      let S := I.filter fun t => ∀ p ∈ P, ¬p ∣ E t
      (∑ p ∈ Q, #{t ∈ S | p ∣ E t}) < #S) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  let I := Icc ((3*n+4)/5) (7*n/10)
  let E := fun t : ℕ => (3*t*(t+1)-n*(n+3))/2
  let P := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ p^3 ≤ n^2
  let Q := (range (n+1)).filter fun p => p.Prime ∧ p%3 = 2 ∧ n^2 < p^3 ∧ 2*p ≤ n
  let S := I.filter fun t => ∀ p ∈ P, ¬p ∣ E t
  obtain ⟨t,ht,htQ⟩ := avoid_large S Q E h
  obtain ⟨hti,htP⟩ := mem_filter.mp ht
  refine triangular_of_sieved n t hn hnr hti ?_
  intro p hp hp3 hp2
  have hmem := mem_range.mpr (show p < n+1 by omega)
  by_cases hle : p^3 ≤ n^2
  · exact htP p (mem_filter.mpr ⟨hmem,hp,hp3,hle⟩)
  · exact htQ p (mem_filter.mpr ⟨hmem,hp,hp3,lt_of_not_ge hle,hp2⟩)

-- uses note #2428321
-- The seven polynomial certificates below are due to @manolosake.
lemma early_families (n k : ℕ) (hlo : 70 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (hr : k%91 = 14 ∨ k%91 = 63 ∨ k%91 = 84 ∨ k%95 = 0 ∨
      k%95 = 19 ∨ k%95 = 75 ∨ k%95 = 94) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  rcases hr with h | h | h | h | h | h | h
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/91 - 1) 91 105
      420 988 566 1680 3630 1948 6181 14583 8610 6419 15057 8846
      (by rw [show 91 * (k/91 - 1) + 105 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/91) 91 63
      2142 2724 854 2170 3170 1146 3969 5663 2026 5005 7031 2480
      (by rw [show 91 * (k/91) + 63 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/91) 91 84
      700 1530 806 861 1737 872 6720 12112 5456 6811 12327 5584
      (by rw [show 91 * (k/91) + 84 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/95 - 1) 95 95
      418 796 376 1121 2285 1162 7486 15064 7576 7581 15257 7674
      (by rw [show 95 * (k/95 - 1) + 95 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/95) 95 19
      1672 730 78 1881 769 76 5472 2206 220 6023 2447 246
      (by rw [show 95 * (k/95) + 19 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/95) 95 75
      1672 2614 1020 1881 2993 1188 5472 8738 3486 6023 9599 3822
      (by rw [show 95 * (k/95) + 75 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k/95) 95 94
      418 876 456 1121 2199 1076 7486 14880 7392 7581 15067 7484
      (by rw [show 95 * (k/95) + 94 = k by omega]; exact hk) (by decide)

set_option maxHeartbeats 1500000 in
lemma surviving_cases (k : ℕ) (h15 : k%15 = 4 ∨ k%15 = 10)
    (h13 : k%13 = 1 ∨ k%13 = 6 ∨ k%13 = 11)
    (h19 : k%19 = 0 ∨ k%19 = 4 ∨ k%19 = 5 ∨ k%19 = 8 ∨ k%19 = 9 ∨ k%19 = 10 ∨
      k%19 = 13 ∨ k%19 = 14 ∨ k%19 = 18)
    (h31 : k%31 = 4 ∨ k%31 = 5 ∨ k%31 = 10 ∨ k%31 = 11 ∨ k%31 = 14 ∨ k%31 = 16 ∨
      k%31 = 19 ∨ k%31 = 20 ∨ k%31 = 25 ∨ k%31 = 26)
    (h35 : k%35 = 0 ∨ k%35 = 5 ∨ k%35 = 15 ∨ k%35 = 19 ∨ k%35 = 29)
    (h : ¬ (k%91 = 14 ∨ k%91 = 63 ∨ k%91 = 84 ∨ k%95 = 0 ∨
      k%95 = 19 ∨ k%95 = 75 ∨ k%95 = 94)) :
    k%105 ∈ ([19,40,64,85] : List ℕ) ∧ k%13 ∈ ([1,6,11] : List ℕ) ∧
    k%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) ∧
    k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ) := by
  have h7 : k%7 ≠ 0 := by
    clear h19 h31 h35 h15
    intro he
    have ht : k%91%7 = 0 := by omega
    have hu : k%91%13 = k%13 := by omega
    omega
  have h5 : k%5 = 0 ∨ k%5 = 4 := by
    clear h19 h31 h35 h13 h
    omega
  have h19' : k%19 ≠ 0 ∧ k%19 ≠ 18 := by
    clear h15 h13 h19 h31 h35 h7
    have ht : k%95%5 = k%5 := by omega
    have hu : k%95%19 = k%19 := by omega
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, h13, ?_, h31⟩
  · clear h19 h31 h13 h h19' h5
    have ht : k%105%15 = k%15 := by omega
    have hu : k%105%35 = k%35 := by omega
    omega
  · clear h15 h13 h31 h35 h h5 h7
    omega

/- Enumerate the mixed-radix digits in order. Each test skips the entire block of
extensions of a rejected prefix, so only 840 rows reach the conclusion. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma cover_table :
    ∀ r : Fin 105, r.val ∈ ([19,40,64,85] : List ℕ) →
    ∀ a : Fin 13, let u := r.val + 105*a.val
    u%13 ∈ ([1,6,11] : List ℕ) →
    ∀ b : Fin 19, let v := u + 1365*b.val
    v%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) →
    ∀ c : Fin 31, let k := v + 25935*c.val
    k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ) →
    k%11 ∈ ([1,4,6,9] : List ℕ) ∨
    k%17 ∈ ([5,6,7,9,10,11] : List ℕ) ∨
    k%23 ∈ ([5,8,9,13,14,15,16,17] : List ℕ) ∨
    k%29 ∈ ([1,4,6,12,16,19,20,22,24,27] : List ℕ) ∨
    k%37 ∈ ([15,22] : List ℕ) ∨
    k%41 ∈ ([1,4,8,10,16,18,22,24,30,36] : List ℕ) ∨
    k%43 ∈ ([2,7,10,11,15,18,19,26,27,29,32,35,40,42] : List ℕ) ∨
    k%47 ∈ ([14,18,30,31,36] : List ℕ) ∨
    k%53 ∈ ([9,41,45] : List ℕ) ∨
    k%59 ∈ ([17,43,46,47,54] : List ℕ) ∨
    k%61 = 21 ∨
    k%67 = 49 ∨
    k%71 = 62 ∨
    k%73 ∈ ([11,45] : List ℕ) ∨
    k%79 ∈ ([54,78] : List ℕ) ∨
    k%89 = 44 := by
  decide +kernel

-- uses note #2429101
/- These 75 additional rows were generated by the D = 4 coordinate search described
by @manolosake. The mixed-radix proof above only uses the selected residue classes.
Each invocation below checks all the polynomial identities with the parent lemma. -/
lemma cover_11 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%11 ∈ ([1,4,6,9] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 11 - 2) 11 23
      22 104 120 33 123 110 66 290 316 77 331 356
      (by rw [show 11 * (k / 11 - 2) + 23 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 11 - 2) 11 26
      22 116 150 33 141 146 66 326 400 77 373 452
      (by rw [show 11 * (k / 11 - 2) + 26 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 11 - 2) 11 28
      22 104 120 33 189 266 66 334 420 77 397 512
      (by rw [show 11 * (k / 11 - 2) + 28 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 11 - 2) 11 31
      22 116 150 33 207 320 66 370 516 77 439 626
      (by rw [show 11 * (k / 11 - 2) + 31 = k by omega]; exact hk) (by decide)

lemma cover_17 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%17 ∈ ([5,6,7,9,10,11] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 39
      34 132 120 102 498 604 153 713 830 187 879 1034
      (by rw [show 17 * (k / 17 - 2) + 39 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 40
      0 16 36 0 30 68 289 1331 1530 289 1331 1532
      (by rw [show 17 * (k / 17 - 2) + 40 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 41
      12 62 76 73 329 366 204 1020 1274 217 1073 1328
      (by rw [show 17 * (k / 17 - 2) + 41 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 43
      0 34 84 85 425 528 204 1020 1274 221 1105 1382
      (by rw [show 17 * (k / 17 - 2) + 43 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 44
      0 16 38 0 30 76 289 1467 1860 289 1467 1862
      (by rw [show 17 * (k / 17 - 2) + 44 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 17 - 2) 17 45
      34 208 310 102 522 664 153 817 1090 187 991 1314
      (by rw [show 17 * (k / 17 - 2) + 45 = k by omega]; exact hk) (by decide)

lemma cover_23 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%23 ∈ ([5,8,9,13,14,15,16,17] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 51
      46 166 138 230 1060 1218 253 1143 1290 345 1567 1780
      (by rw [show 23 * (k / 23 - 2) + 51 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 54
      46 258 350 230 1060 1218 253 1189 1396 345 1613 1886
      (by rw [show 23 * (k / 23 - 2) + 54 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 55
      0 46 108 184 872 1030 345 1635 1936 391 1853 2196
      (by rw [show 23 * (k / 23 - 2) + 55 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 59
      46 224 268 230 1166 1476 253 1347 1790 345 1795 2336
      (by rw [show 23 * (k / 23 - 2) + 59 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 60
      46 202 210 230 1240 1668 253 1341 1776 345 1837 2446
      (by rw [show 23 * (k / 23 - 2) + 60 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 61
      0 46 120 184 968 1270 345 1815 2386 391 2057 2706
      (by rw [show 23 * (k / 23 - 2) + 61 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 62
      46 236 298 230 1226 1632 253 1413 1970 345 1885 2576
      (by rw [show 23 * (k / 23 - 2) + 62 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 23 - 2) 23 63
      46 294 458 230 1240 1668 253 1387 1900 345 1883 2570
      (by rw [show 23 * (k / 23 - 2) + 63 = k by omega]; exact hk) (by decide)

lemma cover_29 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%29 ∈ ([1,4,6,12,16,19,20,22,24,27] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 59
      232 992 1056 261 1029 1010 348 1430 1468 493 2021 2072
      (by rw [show 29 * (k / 29 - 2) + 59 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 62
      232 974 1020 261 1103 1162 348 1548 1718 493 2135 2312
      (by rw [show 29 * (k / 29 - 2) + 62 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 64
      116 498 532 145 695 826 580 2548 2796 609 2687 2964
      (by rw [show 29 * (k / 29 - 2) + 64 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 70
      116 546 640 145 755 976 580 2788 3348 609 2939 3546
      (by rw [show 29 * (k / 29 - 2) + 70 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 74
      116 614 810 145 695 826 580 3012 3908 609 3151 4076
      (by rw [show 29 * (k / 29 - 2) + 74 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 77
      232 1280 1762 261 1353 1750 348 1862 2488 493 2633 3516
      (by rw [show 29 * (k / 29 - 2) + 77 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 78
      0 40 106 0 42 110 841 4471 5940 841 4471 5942
      (by rw [show 29 * (k / 29 - 2) + 78 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 80
      116 662 942 145 755 976 580 3252 4556 609 3403 4754
      (by rw [show 29 * (k / 29 - 2) + 80 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 82
      232 1280 1762 261 1527 2230 348 1978 2808 493 2807 3996
      (by rw [show 29 * (k / 29 - 2) + 82 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 29 - 2) 29 85
      232 1328 1896 261 1581 2390 348 2050 3018 493 2909 4292
      (by rw [show 29 * (k / 29 - 2) + 85 = k by omega]; exact hk) (by decide)

lemma cover_37 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%37 ∈ ([15,22] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 37 - 2) 37 89
      0 24 56 0 70 166 1369 6529 7782 1369 6529 7784
      (by rw [show 37 * (k / 37 - 2) + 89 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 37 - 2) 37 96
      74 410 564 370 1976 2634 925 4755 6108 999 5165 6676
      (by rw [show 37 * (k / 37 - 2) + 96 = k by omega]; exact hk) (by decide)

lemma cover_41 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%41 ∈ ([1,4,8,10,16,18,22,24,30,36] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 83
      369 1565 1654 492 1950 1928 820 3332 3384 1025 4165 4232
      (by rw [show 41 * (k / 41 - 2) + 83 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 86
      0 18 34 0 80 166 1681 6995 7276 1681 6995 7278
      (by rw [show 41 * (k / 41 - 2) + 86 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 90
      0 82 178 820 3580 3906 861 3759 4100 1189 5191 5666
      (by rw [show 41 * (k / 41 - 2) + 90 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 92
      41 107 30 328 1512 1740 1312 5966 6780 1353 6155 7000
      (by rw [show 41 * (k / 41 - 2) + 92 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 98
      41 215 276 328 1638 2040 1312 6224 7380 1353 6439 7662
      (by rw [show 41 * (k / 41 - 2) + 98 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 100
      41 123 52 328 1640 2046 1312 6478 7996 1353 6683 8254
      (by rw [show 41 * (k / 41 - 2) + 100 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 104
      41 287 462 328 1640 2046 1312 6642 8406 1353 6847 8664
      (by rw [show 41 * (k / 41 - 2) + 104 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 106
      41 195 226 328 1642 2050 1312 6896 9060 1353 7091 9292
      (by rw [show 41 * (k / 41 - 2) + 106 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 112
      41 303 520 328 1768 2380 1312 7154 9750 1353 7375 10050
      (by rw [show 41 * (k / 41 - 2) + 112 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 41 - 2) 41 118
      0 18 50 0 80 228 1681 9619 13758 1681 9619 13760
      (by rw [show 41 * (k / 41 - 2) + 118 = k by omega]; exact hk) (by decide)

lemma cover_43 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%43 ∈ ([2,7,10,11,15,18,19,26,27,29,32,35,40,42] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 88
      129 597 680 688 2840 2928 1032 4174 4218 1247 5083 5180
      (by rw [show 43 * (k / 43 - 2) + 88 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 93
      301 1299 1398 602 2684 2988 946 4058 4350 1161 5035 5460
      (by rw [show 43 * (k / 43 - 2) + 93 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 96
      172 818 966 301 1281 1356 1376 6200 6984 1419 6383 7180
      (by rw [show 43 * (k / 43 - 2) + 96 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 97
      172 734 778 301 1435 1704 1376 6216 7018 1419 6421 7264
      (by rw [show 43 * (k / 43 - 2) + 97 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 101
      172 748 804 301 1395 1614 1376 6586 7878 1419 6773 8082
      (by rw [show 43 * (k / 43 - 2) + 101 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 104
      129 693 920 688 3352 4080 1032 4942 5914 1247 6011 7244
      (by rw [show 43 * (k / 43 - 2) + 104 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 105
      430 2094 2546 430 2180 2758 989 4799 5820 1161 5671 6926
      (by rw [show 43 * (k / 43 - 2) + 105 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 112
      430 2180 2758 430 2266 2982 989 5229 6910 1161 6101 8016
      (by rw [show 43 * (k / 43 - 2) + 112 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 113
      172 972 1364 301 1615 2164 1376 7174 9348 1419 7417 9692
      (by rw [show 43 * (k / 43 - 2) + 113 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 115
      301 1691 2368 602 3210 4276 946 5032 6690 1161 6203 8286
      (by rw [show 43 * (k / 43 - 2) + 115 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 118
      172 902 1176 301 1729 2476 1376 7560 10384 1419 7807 10740
      (by rw [show 43 * (k / 43 - 2) + 118 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 121
      301 1711 2428 602 3336 4618 946 5402 7710 1161 6575 9310
      (by rw [show 43 * (k / 43 - 2) + 121 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 126
      129 693 920 688 4040 5928 1032 6146 9148 1247 7387 10940
      (by rw [show 43 * (k / 43 - 2) + 126 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 43 - 2) 43 128
      172 1074 1670 301 1729 2476 1376 8248 12360 1419 8495 12716
      (by rw [show 43 * (k / 43 - 2) + 128 = k by omega]; exact hk) (by decide)

lemma cover_47 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%47 ∈ ([14,18,30,31,36] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 47 - 2) 47 108
      141 705 874 376 1786 2116 1692 7708 8776 1739 7943 9070
      (by rw [show 47 * (k / 47 - 2) + 108 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 47 - 2) 47 112
      141 745 972 376 1736 1998 1692 8094 9680 1739 8311 9932
      (by rw [show 47 * (k / 47 - 2) + 112 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 47 - 2) 47 124
      282 1430 1806 658 3556 4800 1269 6717 8888 1457 7733 10262
      (by rw [show 47 * (k / 47 - 2) + 124 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 47 - 2) 47 125
      141 823 1190 376 1944 2508 1692 9030 12046 1739 9273 12362
      (by rw [show 47 * (k / 47 - 2) + 125 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 47 - 2) 47 130
      0 94 258 564 3108 4280 1645 9065 12486 1739 9583 13202
      (by rw [show 47 * (k / 47 - 2) + 130 = k by omega]; exact hk) (by decide)

lemma cover_53 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%53 ∈ ([9,41,45] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 53 - 2) 53 115
      742 3148 3334 954 4214 4650 1113 4881 5350 1643 7175 7834
      (by rw [show 53 * (k / 53 - 2) + 115 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 53 - 2) 53 147
      0 56 152 0 90 248 2809 15489 21350 2809 15489 21352
      (by rw [show 53 * (k / 53 - 2) + 147 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 53 - 2) 53 151
      106 566 748 477 2653 3684 2226 12840 18514 2279 13123 18892
      (by rw [show 53 * (k / 53 - 2) + 151 = k by omega]; exact hk) (by decide)

lemma cover_59 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%59 ∈ ([17,43,46,47,54] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 59 - 2) 59 135
      118 520 568 1062 4798 5416 2301 10671 12370 2537 11711 13516
      (by rw [show 59 * (k / 59 - 2) + 135 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 59 - 2) 59 161
      118 758 1188 1062 5760 7808 2301 12539 17080 2537 13819 18818
      (by rw [show 59 * (k / 59 - 2) + 161 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 59 - 2) 59 164
      118 636 854 1062 5842 8030 2301 12933 18170 2537 14205 19884
      (by rw [show 59 * (k / 59 - 2) + 164 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 59 - 2) 59 165
      590 3262 4506 826 4732 6772 2065 11535 16106 2301 12887 18044
      (by rw [show 59 * (k / 59 - 2) + 165 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 59 - 2) 59 172
      472 2750 4002 1416 8368 12360 1593 9237 13388 2183 12763 18656
      (by rw [show 59 * (k / 59 - 2) + 172 = k by omega]; exact hk) (by decide)

lemma cover_61 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%61 = 21) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 61 - 2) 61 143
    244 1258 1606 1464 6816 7930 2013 9433 11050 2501 11705 13696
    (by rw [show 61 * (k / 61 - 2) + 143 = k by omega]; exact hk) (by decide)

lemma cover_67 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%67 = 49) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 67 - 2) 67 183
    402 2306 3298 1206 6516 8798 2881 15767 21570 3149 17215 23528
    (by rw [show 67 * (k / 67 - 2) + 183 = k by omega]; exact hk) (by decide)

lemma cover_71 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%71 = 62) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 71 - 2) 71 204
    781 4461 6368 1278 7274 10346 2982 17304 25100 3337 19293 27886
    (by rw [show 71 * (k / 71 - 2) + 204 = k by omega]; exact hk) (by decide)

lemma cover_73 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%73 ∈ ([11,45] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 73 - 2) 73 157
      110 444 442 2449 10481 11212 2770 12070 13146 3699 15991 17284
      (by rw [show 73 * (k / 73 - 2) + 157 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 73 - 2) 73 191
      73 513 840 2482 12916 16800 2774 14530 19026 3723 19447 25396
      (by rw [show 73 * (k / 73 - 2) + 191 = k by omega]; exact hk) (by decide)

lemma cover_79 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%79 ∈ ([54,78] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 79 - 2) 79 212
      790 4140 5418 1422 7610 10178 4029 21825 29554 4345 23481 31724
      (by rw [show 79 * (k / 79 - 2) + 212 = k by omega]; exact hk) (by decide)
  · exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 79 - 2) 79 236
      237 1445 2198 2370 14292 21544 3634 21630 32184 4345 25965 38792
      (by rw [show 79 * (k / 79 - 2) + 236 = k by omega]; exact hk) (by decide)

lemma cover_89 (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hmin : 274 ≤ k)
    (hr : k%89 = 44) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  exact OMA.R_oeis_a230121_R3_H1_R1.family n (k / 89 - 2) 89 222
    0 178 442 2937 14619 18190 4984 24808 30868 5785 28795 35832
    (by rw [show 89 * (k / 89 - 2) + 222 = k by omega]; exact hk) (by decide)

set_option maxHeartbeats 2000000 in
lemma finite_range (k n : ℕ) (hk : k*(k+1) = 2*(n+3)) (hlo : 70 ≤ k) (hhi : k < 803985)
    (h105 : k%105 ∈ ([19,40,64,85] : List ℕ))
    (h13 : k%13 ∈ ([1,6,11] : List ℕ))
    (h19 : k%19 ∈ ([4,5,8,9,10,13,14] : List ℕ))
    (h31 : k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  have hmin : 274 ≤ k := by
    by_contra! h
    have hb : ∀ j : Fin 274, 70 ≤ j.val →
        j.val%105 ∈ ([19,40,64,85] : List ℕ) →
        j.val%13 ∈ ([1,6,11] : List ℕ) →
        j.val%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) →
        j.val%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ) → False := by decide +kernel
    exact hb ⟨k,h⟩ hlo h105 h13 h19 h31
  let r : Fin 105 := ⟨k%105, Nat.mod_lt _ (by decide)⟩
  let a : Fin 13 := ⟨k/105%13, Nat.mod_lt _ (by decide)⟩
  let b : Fin 19 := ⟨k/1365%19, Nat.mod_lt _ (by decide)⟩
  let c : Fin 31 := ⟨k/25935, by omega⟩
  have hu : r.val + 105*a.val = k%1365 := by dsimp [r,a]; omega
  have hv : k%1365 + 1365*b.val = k%25935 := by dsimp [b]; omega
  have hw : k%25935 + 25935*c.val = k := by dsimp [c]; omega
  have h := cover_table r h105 a
  simp only [hu, show k%1365%13 = k%13 by omega] at h
  specialize h h13 b
  simp only [hv, show k%25935%19 = k%19 by omega] at h
  specialize h h19 c
  simp only [hw] at h
  specialize h h31
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact cover_11 k n hk hmin h
  · exact cover_17 k n hk hmin h
  · exact cover_23 k n hk hmin h
  · exact cover_29 k n hk hmin h
  · exact cover_37 k n hk hmin h
  · exact cover_41 k n hk hmin h
  · exact cover_43 k n hk hmin h
  · exact cover_47 k n hk hmin h
  · exact cover_53 k n hk hmin h
  · exact cover_59 k n hk hmin h
  · exact cover_61 k n hk hmin h
  · exact cover_67 k n hk hmin h
  · exact cover_71 k n hk hmin h
  · exact cover_73 k n hk hmin h
  · exact cover_79 k n hk hmin h
  · exact cover_89 k n hk hmin h

/-- The residue classes and the entire finite interval are treated without primality. -/
lemma polynomial_cases (k n : ℕ) (hlo : 70 ≤ k) (hk : k*(k+1) = 2*(n+3))
    (h15 : k%15 = 4 ∨ k%15 = 10)
    (h13 : k%13 = 1 ∨ k%13 = 6 ∨ k%13 = 11)
    (h19 : k%19 = 0 ∨ k%19 = 4 ∨ k%19 = 5 ∨ k%19 = 8 ∨ k%19 = 9 ∨ k%19 = 10 ∨
      k%19 = 13 ∨ k%19 = 14 ∨ k%19 = 18)
    (h31 : k%31 = 4 ∨ k%31 = 5 ∨ k%31 = 10 ∨ k%31 = 11 ∨ k%31 = 14 ∨ k%31 = 16 ∨
      k%31 = 19 ∨ k%31 = 20 ∨ k%31 = 25 ∨ k%31 = 26)
    (h35 : k%35 = 0 ∨ k%35 = 5 ∨ k%35 = 15 ∨ k%35 = 19 ∨ k%35 = 29) :
    (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2) ∨
    (803985 ≤ k ∧ k%105 ∈ ([19,40,64,85] : List ℕ) ∧ k%13 ∈ ([1,6,11] : List ℕ) ∧
      k%19 ∈ ([4,5,8,9,10,13,14] : List ℕ) ∧
      k%31 ∈ ([4,5,10,11,14,16,19,20,25,26] : List ℕ)) := by
  by_cases h : k%91 = 14 ∨ k%91 = 63 ∨ k%91 = 84 ∨ k%95 = 0 ∨
      k%95 = 19 ∨ k%95 = 75 ∨ k%95 = 94
  · exact .inl (early_families n k hlo hk h)
  obtain ⟨ha,hb,hc,hd⟩ := surviving_cases k h15 h13 h19 h31 h35 h
  rcases lt_or_ge k 803985 with hsmall | hlarge
  · exact .inl (finite_range k n hk hlo hsmall ha hb hc hd)
  · exact .inr ⟨hlarge,ha,hb,hc,hd⟩

lemma admissible_n (n k : ℕ) (hlo : 70 ≤ k) (h15 : k%15 = 4 ∨ k%15 = 10)
    (hk : k*(k+1) = 2*(n+3)) : 100 ≤ n ∧ n%3 = 1 := by
  have hk3 : k%3 = 1 := by omega
  have hmod := congrArg (· % 3) hk
  rw [Nat.mul_mod k, hk3] at hmod
  constructor
  · nlinarith
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a230121_R3_H1_R1.H4 := by
  intro hsmall hlarge n k hlo h15 hk hp h13 h19 h31 h35
  rcases polynomial_cases k n hlo hk h15 h13 h19 h31 h35 with h | h
  · exact h
  obtain ⟨hn,hnr⟩ := admissible_n n k hlo h15 hk
  apply sieve_witness n hn hnr
  have hlt := lt_of_lt_of_le (hlarge n k hk hp h) (hsmall n k hk hp h)
  exact Nat.cast_lt.mp hlt

end OMA.R_oeis_a230121_R3_H1_R1_H4_R1
