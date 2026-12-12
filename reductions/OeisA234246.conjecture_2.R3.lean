import FormalConjectures.OEIS.«234246»

/-
Use d=n−k instead of k. Writing d=sp for a prime p, put b=0 if p divides s,
and b=1 otherwise. Then φ(d)=(p−b)φ(s). Completing the square gives an
ellipse with horizontal coordinate n+bs−2sp and a prime constraint.
Reflection can produce a second complement even with the same s.
All distinctness conditions are on sp, since different prime divisors
of the same d must not be counted separately.

For n=C(p−1)+D, integral roots linear in p−1 arise when
Cφ(s)=sφ(s)+c² and Dφ(s)=sφ(s)+2c. Three collisions of these lines give
the unconditional estimates two, three and four below. The remaining
questions are existence when a boundary complement 1 or 2 is already
present, and a second product for points without an admissible reflection.
-/
-- Reduction OeisA234246.conjecture_2.R3 of Number of integers $0 < k < n$ such that $k \phi(n - k) + 1$ is a square — conjecture 2
-- Credit: @vovakirdan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA234246_conjecture_2_R3

open OeisA234246 Finset

-- Square test and finite endpoint check adapted from @perturbedmuffin, R2.
lemma count_eq (n : ℕ) :
    a n = ((Ico 1 n).filter fun k =>
      let m := k * (n-k).totient + 1
      m.sqrt * m.sqrt = m).card := by
  have sq (m : ℕ) : (∃ r ≤ m, r * r = m) ↔ m.sqrt * m.sqrt = m :=
    ⟨fun ⟨r, _, h⟩ => (Nat.exists_mul_self m).mp ⟨r, h⟩, fun h => ⟨_, Nat.sqrt_le_self _, h⟩⟩
  unfold a
  simp_rw [sq]
  rw [← sum_filter]
  simp

/-- Count a family of distinct complements, all certified by integral roots. -/
lemma family (n : ℕ) (D : Finset ℕ) (h : ∀ d ∈ D, 0 < d ∧ d < n ∧
    ∃ r : ℤ, r ^ 2 = ((n : ℤ) - d) * d.totient + 1) : D.card ≤ a n := by
  rw [count_eq]
  refine card_le_card_of_injOn (fun d => n - d) ?_ ?_
  · intro d hd
    obtain ⟨hd0, hdn, r, hr⟩ := h d hd
    apply mem_filter.mpr
    dsimp only
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show n - (n - d) = d by omega]
    apply (Nat.exists_mul_self _).mp
    refine ⟨r.natAbs, ?_⟩
    rw [← sq]
    apply Int.ofNat_inj.mp
    push_cast [Int.ofNat_sub hdn.le]
    rw [sq_abs, hr]
  · intro d hd e he eq
    have := (h d hd).2.1
    have := (h e he).2.1
    dsimp at eq
    omega

/-- For n = C(p−1)+D, a coefficient s can give a whole line of roots
c(p−1)+1, without testing individual p. -/
lemma line {n p s C D : ℕ} (c : ℤ) (hp : p.Prime) (hs : 0 < s) (hsp : s < p)
    (hn : n = C * (p - 1) + D) (lt : s * p < n)
    (hc : (C : ℤ) * s.totient = s * (s.totient : ℤ) + c ^ 2)
    (hd : (D : ℤ) * s.totient = s * (s.totient : ℤ) + 2 * c) :
    0 < s * p ∧ s * p < n ∧
    ∃ r : ℤ, r ^ 2 = ((n : ℤ) - ↑(s * p)) * (s * p).totient + 1 := by
  refine ⟨Nat.mul_pos hs hp.pos, lt, c * (p - 1 : ℤ) + 1, ?_⟩
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs hsp)).symm
  rw [Nat.totient_mul cop, Nat.totient_prime hp, hn]
  push_cast [Int.ofNat_sub hp.one_le]
  linear_combination - ((p : ℤ) - 1) ^ 2 * hc - ((p : ℤ) - 1) * hd

lemma four (p : ℕ) (hp : p.Prime) (big : 11 < p) :
    4 ≤ a (21 * (p - 1) + 9) := by
  let D : Finset ℕ := {3, 5, 11, 12}
  have ok : ∀ s ∈ D, 0 < s ∧ s < p := by
    have : p ≠ 12 := by rintro rfl; exact (by decide : ¬ Nat.Prime 12) hp
    intro s hs
    simp [D] at hs
    omega
  have e : (D.image (fun s => s * p)).card = 4 := by
    rw [card_image_of_injective _ (fun x y h => Nat.mul_right_cancel hp.pos h)]
    decide
  rw [← e]
  apply family
  intro d hd
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
  obtain ⟨ha, hb⟩ := ok s hs
  simp [D] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact line 6 hp ha hb rfl (by omega) (by decide) (by decide)
  · exact line 8 hp ha hb rfl (by omega) (by decide) (by decide)
  · exact line (-10) hp ha hb rfl (by omega) (by decide) (by decide)
  · exact line (-6) hp ha hb rfl (by omega) (by decide) (by decide)

lemma two (p : ℕ) (hp : p.Prime) (big : 3 < p) : 2 ≤ a (5 * p) := by
  have e : ({p, 3 * p} : Finset ℕ).card = 2 := card_pair (by omega)
  rw [← e]
  apply family
  intro d hd
  simp at hd
  have hn : 5 * p = 5 * (p - 1) + 5 := by omega
  rcases hd with rfl | rfl
  · simpa only [one_mul] using line (s := 1) 2 hp (by decide) (by omega) hn
      (by omega) (by decide) (by decide)
  · exact line 2 hp (by decide) big hn (by omega) (by decide) (by decide)

lemma three (p : ℕ) (hp : p.Prime) (big : 5 < p) : 3 ≤ a (6 * p) := by
  have e : ({2 * p, 4 * p, 5 * p} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem, card_pair (by omega)]
    simp
    omega
  rw [← e]
  apply family
  intro d hd
  simp at hd
  have hn : 6 * p = 6 * (p - 1) + 6 := by omega
  rcases hd with rfl | rfl | rfl
  · exact line 2 hp (by decide) (by omega) hn (by omega) (by decide) (by decide)
  · exact line 2 hp (by decide) (by omega) hn (by omega) (by decide) (by decide)
  · exact line 2 hp (by decide) big hn (by omega) (by decide) (by decide)

/-- Write the complement d as sp. The horizontal coordinate is p-b,
where b is zero for repeated prime factors and one otherwise. -/
lemma norm_iff (n s p : ℕ) (hs : 0 < s) (hp : p.Prime) :
    (∃ r : ℤ, r ^ 2 = ((n : ℤ) - ↑(s * p)) * (s * p).totient + 1) ↔
    (let b : ℤ := if p ∣ s then 0 else 1
     ∃ r : ℤ, (s.totient : ℤ) * (n + b*s - 2*s*p) ^ 2 + 4*s*r^2 =
       (s.totient : ℤ) * (n - b*s) ^ 2 + 4*s) := by
  let b : ℤ := if p ∣ s then 0 else 1
  have tot : ((s * p).totient : ℤ) = ((p : ℤ) - b) * s.totient := by
    rw [Nat.mul_comm s p]
    by_cases h : p ∣ s
    · simp [Nat.totient_mul_of_prime_of_dvd hp h, b, h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      push_cast [Int.ofNat_sub hp.one_le]
      simp [b, h]
  rw [tot, Nat.cast_mul]
  apply exists_congr
  intro r
  constructor
  · intro e
    unfold b at e
    linear_combination 4 * (s : ℤ) * e
  · intro e
    apply mul_left_cancel₀ (show (4:ℤ)*s ≠ 0 by positivity)
    unfold b
    linear_combination e

lemma reflect {n p q s : ℕ} (hs : 0 < s) (hp : p.Prime) (hq : q.Prime)
    (status : (p ∣ s) ↔ (q ∣ s))
    (axis : s * (p + q) = n + (if p ∣ s then 0 else s))
    (root : ∃ r : ℤ, r ^ 2 = ((n : ℤ) - ↑(s * p)) * (s * p).totient + 1) :
    ∃ r : ℤ, r ^ 2 = ((n : ℤ) - ↑(s * q)) * (s * q).totient + 1 := by
  obtain ⟨r, hr⟩ := (norm_iff n s p hs hp).mp root
  apply (norm_iff n s q hs hq).mpr
  refine ⟨r, ?_⟩
  let b : ℤ := if p ∣ s then 0 else 1
  have he : (s : ℤ) * (p + q) = n + b * s := by
    by_cases h : p ∣ s
    · simp [b, h] at axis ⊢
      exact_mod_cast axis
    · simp [b, h] at axis ⊢
      exact_mod_cast axis
  have op : (n : ℤ) + b*s - 2*s*q = -(n + b*s - 2*s*p) := by
    linear_combination -2 * he
  have hb : (if q ∣ s then (0 : ℤ) else 1) = b := by simp [b, status]
  rw [hb, op, neg_sq]
  exact hr

lemma twice (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (dn : d < n)
    (en : e < n) (ne : d ≠ e)
    (rd : ∃ r : ℤ, r ^ 2 = ((n : ℤ) - d) * d.totient + 1)
    (re : ∃ r : ℤ, r ^ 2 = ((n : ℤ) - e) * e.totient + 1) : 2 ≤ a n := by
  rw [← card_pair ne]
  apply family
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact ⟨hd, dn, rd⟩
  · exact ⟨he, en, re⟩

lemma extract {n : ℕ} (h : a n = 1) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ ∃ r : ℤ, r ^ 2 = ((n : ℤ) - d) * d.totient + 1 := by
  rw [count_eq] at h
  obtain ⟨k, hk⟩ := card_eq_one.mp h
  have E := mem_filter.mp (hk.symm ▸ (mem_singleton_self k))
  obtain ⟨lo, hi⟩ := mem_Ico.mp E.1
  let m := k * (n-k).totient + 1
  have eq : m.sqrt * m.sqrt = m := E.2
  refine ⟨n-k, by omega, by omega, m.sqrt, ?_⟩
  rw [Int.ofNat_sub hi.le, sub_sub_cancel, sq]
  exact_mod_cast eq

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
lemma finite (n : ℕ) (hn : n ≤ 49) :
    a n = 1 ↔ n ∈ ({4, 5, 8, 9, 12, 13, 24, 33, 49} : Finset ℕ) := by
  rw [count_eq]
  interval_cases n <;> decide +kernel

/-- The boundary complement 1 or 2 works. Find one interior point. -/
def H1 : Prop :=
  ∀ n : ℕ, 49 < n →
    (∀ p : ℕ, p.Prime → n ≠ 5*p ∧ n ≠ 6*p ∧ (11 < p → n ≠ 21*(p-1)+9)) →
    (∃ d : ℕ, 0 < d ∧ d ≤ 2 ∧ ∃ r : ℤ, r^2 = (n : ℤ) - d + 1) →
    ∃ s p : ℕ, 0 < s ∧ p.Prime ∧ 3 ≤ s*p ∧ s*p < n ∧
      (let b : ℤ := if p ∣ s then 0 else 1
       ∃ r : ℤ, (s.totient : ℤ) * (n + b*s - 2*s*p)^2 + 4*s*r^2 =
         (s.totient : ℤ) * (n - b*s)^2 + 4*s)

/-- Neither boundary works. An interior representation with no admissible
reflection needs a second representation, possibly with a different s. -/
def H2 : Prop :=
  ∀ n : ℕ, 49 < n →
    (∀ p : ℕ, p.Prime → n ≠ 5*p ∧ n ≠ 6*p ∧ (11 < p → n ≠ 21*(p-1)+9)) →
    (¬ ∃ d : ℕ, 0 < d ∧ d ≤ 2 ∧ ∃ r : ℤ, r^2 = (n : ℤ) - d + 1) →
    let point := fun s p : ℕ =>
      0 < s ∧ p.Prime ∧ 3 ≤ s*p ∧ s*p < n ∧
        (let b : ℤ := if p ∣ s then 0 else 1
         ∃ r : ℤ, (s.totient : ℤ) * (n + b*s - 2*s*p)^2 + 4*s*r^2 =
           (s.totient : ℤ) * (n - b*s)^2 + 4*s)
    ∀ s p : ℕ, point s p →
      (¬ ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ s*q < n ∧ ((p ∣ s) ↔ (q ∣ s)) ∧
        s * (p + q) = n + (if p ∣ s then 0 else s)) →
      ∃ t q : ℕ, point t q ∧ t*q ≠ s*p

theorem main : H1 → H2 → type_of% @OeisA234246.conjecture_2 := by
  intro boundary interior n
  by_cases small : n ≤ 49
  · exact finite n small
  have large : 49 < n := by omega
  refine ⟨fun one => ?_, fun h => ?_⟩
  · exfalso
    have away (p : ℕ) (hp : p.Prime) :
        n ≠ 5*p ∧ n ≠ 6*p ∧ (11 < p → n ≠ 21*(p-1)+9) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        have := two p hp (by omega)
        rw [← e] at this
        omega
      · intro e
        have := three p hp (by omega)
        rw [← e] at this
        omega
      · intro big e
        have := four p hp big
        rw [← e] at this
        omega
    have tiny (d : ℕ) (hd : 0 < d) (le : d ≤ 2) : d.totient = 1 := by
      interval_cases d <;> decide
    suffices 2 ≤ a n by omega
    by_cases edge : ∃ d : ℕ, 0 < d ∧ d ≤ 2 ∧ ∃ r : ℤ, r^2 = (n : ℤ) - d + 1
    · obtain ⟨s, p, hs, hp, lo, hi, pt⟩ := boundary n large away edge
      obtain ⟨d, hd, de, r, hr⟩ := edge
      exact twice n d (s*p) hd (by omega) (by omega) hi (by omega)
        ⟨r, by simpa [tiny d hd de] using hr⟩ ((norm_iff n s p hs hp).mpr pt)
    obtain ⟨d, hd, dn, rt⟩ := extract one
    have high : 3 ≤ d := by
      by_contra! h
      obtain ⟨r, hr⟩ := rt
      exact edge ⟨d, hd, by omega, r, by simpa [tiny d hd (by omega)] using hr⟩
    obtain ⟨p, hp, s, eq⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    rw [Nat.mul_comm] at eq
    subst d
    have hs : 0 < s := Nat.pos_of_ne_zero (fun e => by simp [e] at hd)
    by_cases refl : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ s*q < n ∧ ((p ∣ s) ↔ (q ∣ s)) ∧
        s * (p + q) = n + (if p ∣ s then 0 else s)
    · obtain ⟨q, hq, ne, lt, status, axis⟩ := refl
      exact twice n (s*p) (s*q) hd (Nat.mul_pos hs hq.pos) dn lt
        (fun h => ne (Nat.mul_left_cancel hs h.symm)) rt (reflect hs hp hq status axis rt)
    obtain ⟨t, q, ⟨ht, hq, lo, hi, pt⟩, ne⟩ := interior n large away edge s p
      ⟨hs, hp, high, dn, (norm_iff n s p hs hp).mp rt⟩ refl
    exact twice n (s*p) (t*q) hd (by omega) dn hi ne.symm rt ((norm_iff n t q ht hq).mpr pt)
  · simp at h
    omega

end OMA.R_OeisA234246_conjecture_2_R3
