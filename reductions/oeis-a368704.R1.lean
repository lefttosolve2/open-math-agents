import OMAStatements.S_oeis_a368704

-- Credit: @para1lel

namespace OMA.R_oeis_a368704_R1

open OMA.S_oeis_a368704

private theorem derivative_sum (n : ℕ) :
    arithDer n = n.factorization.sum (fun p e => n / p * e) := by
  unfold arithDer Finsupp.sum
  rw [Nat.support_factorization]
  split
  · rename_i hn
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp
  · rfl

private theorem derivative_prime {p : ℕ} (hp : p.Prime) : arithDer p = 1 := by
  rw [derivative_sum, hp.factorization, Finsupp.sum_single_index]
  · simp [Nat.div_self hp.pos]
  · simp

private theorem derivative_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithDer (a * b) = a * arithDer b + b * arithDer a := by
  simp only [derivative_sum, Nat.factorization_mul ha hb]
  rw [Finsupp.sum_add_index (fun _ _ => mul_zero _) (fun _ _ _ _ => mul_add _ _ _), add_comm]
  congr 1
  · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hd : p ∣ b := Nat.dvd_of_mem_primeFactors (Nat.support_factorization b ▸ hp)
    rw [Nat.mul_div_assoc _ hd, mul_assoc]
  · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hd : p ∣ a := Nat.dvd_of_mem_primeFactors (Nat.support_factorization a ▸ hp)
    rw [mul_comm a b, Nat.mul_div_assoc _ hd, mul_assoc]

private theorem derivative_pos {n : ℕ} (hn : 1 < n) : 0 < arithDer n := by
  obtain ⟨p, hp, m, h⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
    omega
  rw [h, derivative_mul hp.ne_zero hm, derivative_prime hp, mul_one]
  omega

private theorem derivative_fiber_bdd {D : ℕ} (hD : 1 < D) : BddAbove {k : ℕ | arithDer k = D} := by
  refine ⟨D ^ 2, ?_⟩
  intro k hk
  change arithDer k = D at hk
  have hk1 : 1 < k := by
    by_contra! h
    simp [arithDer, h] at hk
    omega
  obtain ⟨p, hp, m, he⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hm : 1 < m := by
    by_contra! h
    have he' : m = 0 ∨ m = 1 := by omega
    rcases he' with rfl | rfl
    · simp at he
      omega
    · rw [he, mul_one, derivative_prime hp] at hk
      omega
  have hdm := derivative_pos hm
  rw [he, derivative_mul hp.ne_zero (by omega : m ≠ 0), derivative_prime hp, mul_one] at hk
  have hmul := Nat.mul_le_mul_left p (show 1 ≤ arithDer m by omega)
  simp only [mul_one] at hmul
  rw [he, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem prime_or_pair_or_triple {n : ℕ} (hn : 1 < n) : n.Prime ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∨
    ∃ u v w : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ w ∧ n = u * v * w := by
  by_cases hp : n.Prime
  · exact Or.inl hp
  obtain ⟨p, hp', m, he⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hm : 1 < m := by
    by_contra! hm
    have h : m = 0 ∨ m = 1 := by omega
    rcases h with rfl | rfl
    · simp at he
      omega
    · exact hp (by simpa [he] using hp')
  by_cases hmp : m.Prime
  · exact Or.inr (Or.inl ⟨p, m, hp', hmp, he⟩)
  obtain ⟨q, hq, w, he'⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hw : 1 < w := by
    by_contra! hw
    have h : w = 0 ∨ w = 1 := by omega
    rcases h with rfl | rfl
    · simp at he'
      omega
    · exact hmp (by simpa [he'] using hq)
  exact Or.inr (Or.inr ⟨p, q, w, hp'.two_le, hq.two_le, hw, by rw [he, he', mul_assoc]⟩)

private theorem ordered_cube_bound {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hyz
  have he : (x + (x + a) + (x + a + b)) ^ 3 =
      27 * (x * (x + a) * (x + a + b)) + 9 * x * (a ^ 2 + a * b + b ^ 2) + (2 * a + b) ^ 3 := by ring
  omega

private theorem cube_bound (x y z : ℕ) : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ordered_cube_bound hxy hyz
    · rcases le_total x z with hxz | hzx
      · simpa [mul_right_comm, add_right_comm] using ordered_cube_bound hxz hzy
      · simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using ordered_cube_bound hzx hxy
  · rcases le_total x z with hxz | hzx
    · simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using ordered_cube_bound hyx hxz
    · rcases le_total y z with hyz | hzy
      · simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using ordered_cube_bound hyz hzx
      · simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using ordered_cube_bound hzy hyx

/-- A product of three nonunits is bounded in terms of its derivative. -/
theorem triple_derivative_bound {u v w : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) :
    27 * (u * v * w) ^ 2 ≤ arithDer (u * v * w) ^ 3 := by
  have hdu := derivative_pos hu
  have hdv := derivative_pos hv
  have hdw := derivative_pos hw
  have hu0 : u ≠ 0 := by omega
  have hv0 : v ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have he : arithDer (u * v * w) = u * v * arithDer w +
      (u * w * arithDer v + v * w * arithDer u) := by
    rw [derivative_mul (mul_ne_zero hu0 hv0) hw0, derivative_mul hu0 hv0]
    ring
  have hsum : u * v + u * w + v * w ≤ arithDer (u * v * w) := by
    have h₁ := Nat.mul_le_mul_left (u * v) (show 1 ≤ arithDer w by omega)
    have h₂ := Nat.mul_le_mul_left (u * w) (show 1 ≤ arithDer v by omega)
    have h₃ := Nat.mul_le_mul_left (v * w) (show 1 ≤ arithDer u by omega)
    simp only [mul_one] at h₁ h₂ h₃
    omega
  have hprod : (u * v) * (u * w) * (v * w) = (u * v * w) ^ 2 := by ring
  have hb := cube_bound (u * v) (u * w) (v * w)
  rw [hprod] at hb
  exact hb.trans (Nat.pow_le_pow_left hsum 3)

private theorem square_gap {p q : ℕ} (h : p ≤ q) : 4 * (p * q) + (q - p) ^ 2 = (p + q) ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

private theorem product_le_of_gap {p q r s : ℕ} (hpq : p ≤ q) (hrs : r ≤ s)
    (hsum : p + q = r + s) (hgap : q - p ≤ s - r) : r * s ≤ p * q := by
  have h₁ := square_gap hpq
  have h₂ := square_gap hrs
  have h₃ := Nat.pow_le_pow_left hgap 2
  rw [hsum] at h₁
  omega

private theorem nearest_pair {D : ℕ} (hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = D) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = D ∧
      (∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = D → q - p ≤ s - r) := by
  classical
  let P (g : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = D ∧ q - p = g
  have hP : ∃ g, P g := by
    obtain ⟨p, q, hp, hq, hle, he⟩ := hex
    exact ⟨q - p, p, q, hp, hq, hle, he, rfl⟩
  obtain ⟨p, q, hp, hq, hle, he, hg⟩ := Nat.find_spec hP
  refine ⟨p, q, hp, hq, hle, he, fun r s hr hs hle' he' => ?_⟩
  rw [hg]
  exact Nat.find_min' hP ⟨r, s, hr, hs, hle', he', rfl⟩

private theorem primorial_pos (n : ℕ) : 0 < primorial' n := by
  unfold primorial'
  exact Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

private theorem primorial_two_dvd {n : ℕ} (hn : 1 < n) : 2 ∣ primorial' n := by
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.2 (by omega)
  unfold primorial'
  rw [← Nat.nth_prime_zero_eq_two]
  exact Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i) h0

private theorem small_balanced_pairs {n : ℕ} (hn : 1 < n) (hn' : n < 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = primorial' n ∧
      (primorial' n) ^ 3 < 27 * (p * q) ^ 2 := by
  have h2 : primorial' 2 = 6 := by
    norm_num [primorial', Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have h3 : primorial' 3 = 30 := by
    rw [primorial', Finset.prod_range_succ]
    change primorial' 2 * Nat.nth Nat.Prime 2 = 30
    rw [h2, Nat.nth_prime_two_eq_five]
  have h4 : primorial' 4 = 210 := by
    rw [primorial', Finset.prod_range_succ]
    change primorial' 3 * Nat.nth Nat.Prime 3 = 210
    have h7 : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
    have h7' := Nat.nth_count (by decide : Nat.Prime 7)
    rw [h7] at h7'
    rw [h3, h7']
  interval_cases n
  · exact ⟨3, 3, by decide, by decide, le_rfl, by rw [h2], by rw [h2]; decide⟩
  · exact ⟨13, 17, by decide, by decide, by decide, by rw [h3], by rw [h3]; decide⟩
  · exact ⟨103, 107, by decide, by decide, by decide, by rw [h4], by rw [h4]; decide⟩

/-- The remaining primorials have Goldbach representations. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ p q : ℕ,
  p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = primorial' n

/-- Only close pairs whose product lies below the triple-factor bound require a further comparison. -/
def H2 : Prop := ∀ n p q : ℕ, 5 ≤ n → p.Prime → q.Prime → p ≤ q → p + q = primorial' n →
  (∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = primorial' n → q - p ≤ s - r) →
  27 * (p * q) ^ 2 ≤ (primorial' n) ^ 3 → ∀ u v w : ℕ, 2 ≤ u → 2 ≤ v → 2 ≤ w →
  arithDer (u * v * w) = primorial' n → u * v * w ≤ p * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368704.main := by
  intro h1 h2 n hn
  have hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = primorial' n := by
    by_cases h : 5 ≤ n
    · exact h1 n h
    · obtain ⟨p, q, hp, hq, hle, he, _⟩ := small_balanced_pairs hn (by omega)
      exact ⟨p, q, hp, hq, hle, he⟩
  obtain ⟨p, q, hp, hq, hle, he, hgap⟩ := nearest_pair hex
  have hMem : arithDer (p * q) = primorial' n := by
    rw [derivative_mul hp.ne_zero hq.ne_zero, derivative_prime hp, derivative_prime hq, mul_one, mul_one, he]
  have hle_all (k : ℕ) (hk : arithDer k = primorial' n) : k ≤ p * q := by
    have hk1 : 1 < k := by
      by_contra! h
      rw [arithDer, if_pos h] at hk
      have := primorial_pos n
      omega
    rcases prime_or_pair_or_triple hk1 with hkp | ⟨r, s, hr, hs, hkr⟩ | ⟨u, v, w, hu, hv, hw, hkw⟩
    · rw [derivative_prime hkp] at hk
      exact False.elim (by simpa [← hk] using primorial_two_dvd hn)
    · subst k
      rw [derivative_mul hr.ne_zero hs.ne_zero, derivative_prime hr, derivative_prime hs, mul_one, mul_one] at hk
      rcases le_total r s with hrs | hsr
      · exact product_le_of_gap hle hrs (he.trans hk.symm) (hgap r s hr hs hrs hk)
      · rw [add_comm r s] at hk
        rw [mul_comm r s]
        exact product_le_of_gap hle hsr (he.trans hk.symm) (hgap s r hs hr hsr hk)
    · subst k
      have hb := triple_derivative_bound hu hv hw
      rw [hk] at hb
      by_contra! hlt
      have hb' := (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hlt.le 2)).trans hb
      by_cases h5 : 5 ≤ n
      · exact (not_le_of_gt hlt) (h2 n p q h5 hp hq hle he hgap hb' u v w hu hv hw hk)
      · obtain ⟨r, s, hr, hs, hrs, he', hstrict⟩ := small_balanced_pairs hn (by omega)
        have hprod := product_le_of_gap hle hrs (he.trans he'.symm) (hgap r s hr hs hrs he')
        have hcontra := (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hprod 2)).trans hb'
        omega
  have hbound : BddAbove {k : ℕ | arithDer k = primorial' n} := ⟨p * q, fun k hk => hle_all k hk⟩
  exact ⟨p, q, hp, hq, hle, he, hgap,
    (csSup_le ⟨p * q, hMem⟩ hle_all).antisymm (le_csSup hbound hMem)⟩

/-- Both remaining assertions are necessary for the original maximum formula. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a368704.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro n hn
      obtain ⟨p, q, hp, hq, hle, he, _, _⟩ := h n (by omega)
      exact ⟨p, q, hp, hq, hle, he⟩
    · intro n p q hn hp hq hle he hgap _ u v w _ _ _ hv
      obtain ⟨r, s, hr, hs, hrs, he', _, ha⟩ := h n (by omega)
      have hprod := product_le_of_gap hle hrs (he.trans he'.symm) (hgap r s hr hs hrs he')
      have hpos := primorial_pos n
      have htwo := primorial_two_dvd (by omega : 1 < n)
      have hD : 1 < primorial' n := by
        have := Nat.le_of_dvd hpos htwo
        omega
      have hle' : u * v * w ≤ a n := le_csSup (derivative_fiber_bdd hD) hv
      exact hle'.trans (ha ▸ hprod)
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a368704_R1
