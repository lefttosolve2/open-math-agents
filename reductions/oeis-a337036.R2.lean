import OMAStatements.S_oeis_a337036

/-!
# Reduction of oeis-a337036 to divisibility by 8 and by 9

Credit: @renatocastro33

Writing x = m/a, y = m/b, z = m/c, w = m/d turns x^3 + y^3 + z^3 = w^3 into
1/a^3 + 1/b^3 + 1/c^3 = 1/d^3 with a, b, c, d dividing m. For d at most 18 the only sorted
solutions (a, b, c, d) are (72, 12, 9, 8), (20, 15, 12, 10) and (144, 24, 18, 16).

If 72 divides a term m, then m/8 occurs, so every divisor of m below m/8 occurs. Since m/18
occurs, 16 divides m, hence 144 divides m. Since m/14 cannot occur, 7 does not divide m.
Since m/1, ..., m/7 never occur, the missing divisors are m/k for k = 1, 2, 3, 4, 6, and also
k = 5 when 5 divides m. So both parts of the conjecture follow from 72 dividing every term,
which is split here into the factors 8 and 9.
-/

namespace OMA.R_oeis_a337036_R2

open OMA.S_oeis_a337036

/-- Every term is divisible by 8. -/
def H1 : Prop := ∀ m : ℕ, IsTerm m → 8 ∣ m

/-- Every term is divisible by 9. -/
def H2 : Prop := ∀ m : ℕ, IsTerm m → 9 ∣ m

/-- Sorted case: 1/a^3 + 1/b^3 + 1/c^3 = 1/d^3 (denominators cleared) forces d ≥ 8. -/
theorem sorted_core (a b c d : ℕ) (hd : 0 < d) (hcb : c ≤ b) (hba : b ≤ a) (hc : 0 < c)
    (h : d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) = a^3*b^3*c^3) : 8 ≤ d := by
  by_contra hlt
  have hA : 0 < a^3 := by have : 0 < a := by omega
                          positivity
  have hB : 0 < b^3 := by have : 0 < b := by omega
                          positivity
  have hCB : c^3 ≤ b^3 := Nat.pow_le_pow_left hcb 3
  have hBA : b^3 ≤ a^3 := Nat.pow_le_pow_left hba 3
  -- c is bounded
  have h1 : c^3 ≤ 3 * d^3 := by
    have e1 : b^3*c^3 ≤ a^3*b^3 := by nlinarith
    have e2 : a^3*c^3 ≤ a^3*b^3 := by nlinarith
    have : (a^3*b^3) * c^3 ≤ (a^3*b^3) * (3*d^3) := by
      calc (a^3*b^3) * c^3 = d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) := h.symm
        _ ≤ d^3 * (a^3*b^3 + a^3*b^3 + a^3*b^3) := by gcongr
        _ = (a^3*b^3) * (3*d^3) := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  -- b is bounded
  have h2 : b^3 * c^3 ≤ 2 * d^3 * c^3 + d^3 * b^3 := by
    have e1 : b^3*c^3 ≤ a^3*c^3 := by gcongr
    have : a^3 * (b^3 * c^3) ≤ a^3 * (2 * d^3 * c^3 + d^3 * b^3) := by
      calc a^3 * (b^3*c^3) = d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) := by rw [h]; ring
        _ ≤ d^3 * (a^3*c^3 + a^3*c^3 + a^3*b^3) := by gcongr
        _ = a^3 * (2 * d^3 * c^3 + d^3 * b^3) := by ring
    exact Nat.le_of_mul_le_mul_left this hA
  have hc10 : c ≤ 10 := by
    by_contra hh
    have : 11^3 ≤ c^3 := Nat.pow_le_pow_left (by omega) 3
    have : d^3 ≤ 7^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  -- c > d
  have hcd : d < c := by
    by_contra hh
    have : c^3 ≤ d^3 := Nat.pow_le_pow_left (by omega) 3
    have : 0 < d^3 * (b^3*c^3) := by positivity
    have : 0 < d^3 * (a^3*c^3) := by positivity
    nlinarith [Nat.mul_le_mul_left (a^3*b^3) ‹c^3 ≤ d^3›]
  have hb12 : b ≤ 12 := by
    by_contra hh
    have hb : 13^3 ≤ b^3 := Nat.pow_le_pow_left (by omega) 3
    have hd7 : d ≤ 7 := by omega
    interval_cases d <;> interval_cases c <;> omega
  -- only finitely many (d, c, b) are left, and in none of them is a^3 an integer
  have hd7 : d ≤ 7 := by omega
  interval_cases d <;> interval_cases c <;> first | omega | (interval_cases b <;> omega)

/-- Any order of a, b, c. -/
theorem core (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) = a^3*b^3*c^3) : 8 ≤ d := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact sorted_core c b a d hd h1 h2 ha (by linarith)
  · exact sorted_core c b a d hd h1 h2 ha (by linarith)
  · exact sorted_core b c a d hd h3 h2 ha (by linarith)
  · exact sorted_core b a c d hd h3 h1 hc (by linarith)
  · exact sorted_core c a b d hd h1 h3 hb (by linarith)
  · exact sorted_core a c b d hd h2 h3 hb (by linarith)
  · exact sorted_core a b c d hd h2 h1 hc (by linarith)
  · exact sorted_core a b c d hd h2 h1 hc (by linarith)

/-- In divisor form: if x, y, z, w divide m and x^3 + y^3 + z^3 = w^3 then 8 w ≤ m. -/
theorem eight_w_le (m x y z w : ℕ) (hm : 0 < m) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (h : x^3 + y^3 + z^3 = w^3) : 8 * w ≤ m := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  obtain ⟨d, hd⟩ := hw
  have pos : ∀ u v : ℕ, m = u * v → 0 < v := by
    intro u v e
    rcases Nat.eq_zero_or_pos v with r | r
    · subst r; omega
    · exact r
  have key : 8 ≤ d := by
    refine core a b c d (pos _ _ ha) (pos _ _ hb) (pos _ _ hc) (pos _ _ hd) ?_
    have hM : 0 < m^3 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hM
    have ex : m^3 = x^3 * a^3 := by rw [ha]; ring
    have ey : m^3 = y^3 * b^3 := by rw [hb]; ring
    have ez : m^3 = z^3 * c^3 := by rw [hc]; ring
    have ew : m^3 = w^3 * d^3 := by rw [hd]; ring
    calc m^3 * (d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3))
        = d^3 * (m^3*(b^3*c^3) + m^3*(a^3*c^3) + m^3*(a^3*b^3)) := by ring
      _ = d^3 * ((x^3*a^3)*(b^3*c^3) + (y^3*b^3)*(a^3*c^3) + (z^3*c^3)*(a^3*b^3)) := by
          rw [← ex, ← ey, ← ez]
      _ = (a^3*b^3*c^3) * ((x^3+y^3+z^3) * d^3) := by ring
      _ = (a^3*b^3*c^3) * m^3 := by rw [h, ← ew]
      _ = m^3 * (a^3*b^3*c^3) := by ring
  calc 8 * w ≤ d * w := Nat.mul_le_mul_right w key
    _ = m := by rw [hd]; ring

/-- The lemma, for the site's own set `U m`: every divisor that occurs is at most m/8. -/
theorem U_le (m e : ℕ) (he : e ∈ U m) : 8 * e ≤ m := by
  unfold U at he
  rw [Finset.mem_filter] at he
  obtain ⟨hem, x, hx, y, hy, z, hz, w, hw, h, hor⟩ := he
  rw [Nat.mem_divisors] at hem hx hy hz hw
  have hm : 0 < m := Nat.pos_of_ne_zero hem.2
  have H := eight_w_le m x y z w hm hx.1 hy.1 hz.1 hw.1 h
  have lx : x ≤ w := by
    by_contra q
    have : w^3 < x^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have ly : y ≤ w := by
    by_contra q
    have : w^3 < y^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have lz : z ≤ w := by
    by_contra q
    have : w^3 < z^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  omega

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- The finite check: for d ≤ 18 only five triples make a^3 an integer. -/
theorem fin_check : ∀ d < 19, ∀ c < 26, ∀ b < 43, (0 < d ∧ d < c ∧ c ≤ b ∧ b^3*c^3 ≤ 2*d^3*c^3 + d^3*b^3 ∧
    c^3*d^3 + b^3*d^3 < b^3*c^3 ∧
    (b^3*c^3*d^3) % (b^3*c^3 - c^3*d^3 - b^3*d^3) = 0) →
    (d = 8 ∧ c = 9 ∧ b = 12) ∨ (d = 10 ∧ c = 12 ∧ b = 15) ∨ (d = 12 ∧ c = 14 ∧ b = 21) ∨
    (d = 15 ∧ c = 20 ∧ b = 20) ∨ (d = 16 ∧ c = 18 ∧ b = 24) := by decide +kernel

/-- All sorted solutions with d ≤ 18. -/
theorem classify (a b c d : ℕ) (hd : 0 < d) (hd18 : d ≤ 18) (hcb : c ≤ b) (hba : b ≤ a)
    (hc : 0 < c) (h : d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) = a^3*b^3*c^3) :
    (a = 72 ∧ b = 12 ∧ c = 9 ∧ d = 8) ∨ (a = 20 ∧ b = 15 ∧ c = 12 ∧ d = 10) ∨
    (a = 144 ∧ b = 24 ∧ c = 18 ∧ d = 16) := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  have hA : 0 < a^3 := by positivity
  have hB : 0 < b^3 := by positivity
  have hCB : c^3 ≤ b^3 := Nat.pow_le_pow_left hcb 3
  have hBA : b^3 ≤ a^3 := Nat.pow_le_pow_left hba 3
  have h1 : c^3 ≤ 3 * d^3 := by
    have e1 : b^3*c^3 ≤ a^3*b^3 := by nlinarith
    have e2 : a^3*c^3 ≤ a^3*b^3 := by nlinarith
    have : (a^3*b^3) * c^3 ≤ (a^3*b^3) * (3*d^3) := by
      calc (a^3*b^3) * c^3 = d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) := h.symm
        _ ≤ d^3 * (a^3*b^3 + a^3*b^3 + a^3*b^3) := by gcongr
        _ = (a^3*b^3) * (3*d^3) := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have h2 : b^3 * c^3 ≤ 2 * d^3 * c^3 + d^3 * b^3 := by
    have e1 : b^3*c^3 ≤ a^3*c^3 := by gcongr
    have : a^3 * (b^3 * c^3) ≤ a^3 * (2 * d^3 * c^3 + d^3 * b^3) := by
      calc a^3 * (b^3*c^3) = d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) := by rw [h]; ring
        _ ≤ d^3 * (a^3*c^3 + a^3*c^3 + a^3*b^3) := by gcongr
        _ = a^3 * (2 * d^3 * c^3 + d^3 * b^3) := by ring
    exact Nat.le_of_mul_le_mul_left this hA
  have hc25 : c ≤ 25 := by
    by_contra hh
    have : 26^3 ≤ c^3 := Nat.pow_le_pow_left (by omega) 3
    have : d^3 ≤ 18^3 := Nat.pow_le_pow_left hd18 3
    omega
  have hcd : d < c := by
    by_contra hh
    have : c^3 ≤ d^3 := Nat.pow_le_pow_left (by omega) 3
    have : 0 < d^3 * (b^3*c^3) := by positivity
    have : 0 < d^3 * (a^3*c^3) := by positivity
    nlinarith [Nat.mul_le_mul_left (a^3*b^3) ‹c^3 ≤ d^3›]
  have hb42 : b ≤ 42 := by
    by_contra hh
    have hb : 43^3 ≤ b^3 := Nat.pow_le_pow_left (by omega) 3
    clear h hBA hA hba
    interval_cases d <;> interval_cases c <;> omega
  have eq : a^3 * (b^3*c^3) = a^3 * (c^3*d^3 + b^3*d^3) + b^3*c^3*d^3 := by linarith
  have lt : c^3*d^3 + b^3*d^3 < b^3*c^3 := by
    have : 0 < b^3*c^3*d^3 := by positivity
    by_contra q
    have := Nat.mul_le_mul_left (a^3) (not_lt.mp q)
    omega
  have dv : (b^3*c^3*d^3) % (b^3*c^3 - c^3*d^3 - b^3*d^3) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨a^3, ?_⟩
    rw [Nat.sub_sub, Nat.mul_comm (b^3*c^3 - (c^3*d^3 + b^3*d^3)), Nat.mul_sub, eq]
    omega
  have cube : ∀ t : ℕ, a^3 ≤ t^3 ∨ (t+1)^3 ≤ a^3 := by
    intro t
    rcases Nat.lt_or_ge a (t+1) with q | q
    · exact Or.inl (Nat.pow_le_pow_left (by omega) 3)
    · exact Or.inr (Nat.pow_le_pow_left q 3)
  have exact_root : ∀ t : ℕ, a^3 = t^3 → a = t := fun t q =>
    Nat.pow_left_injective (n := 3) (by norm_num) q
  clear h h1 hCB hBA
  rcases fin_check d (by omega) c (by omega) b (by omega) ⟨hd, hcd, hcb, h2, lt, dv⟩ with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨exact_root 72 (by omega), rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨exact_root 20 (by omega), rfl, rfl, rfl⟩)
  · exfalso; rcases cube 21 with q | q <;> omega
  · exfalso; rcases cube 27 with q | q <;> omega
  · exact Or.inr (Or.inr ⟨exact_root 144 (by omega), rfl, rfl, rfl⟩)

theorem factor_pos (m u k : ℕ) (hm : 0 < m) (q : m = u * k) : 0 < u ∧ 0 < k := by
  constructor
  · rcases Nat.eq_zero_or_pos u with r | r
    · subst r; omega
    · exact r
  · rcases Nat.eq_zero_or_pos k with r | r
    · subst r; omega
    · exact r

/-- A divisor of m that occurs, seen through cofactors, in sorted form. -/
theorem occurs (m v e : ℕ) (hm : 0 < m) (he : m = v * e) (hv : v ∈ U m) :
    ∃ a b c d : ℕ, 0 < d ∧ 0 < c ∧ c ≤ b ∧ b ≤ a ∧ a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ d ∣ m ∧ d ≤ e ∧
      d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) = a^3*b^3*c^3 ∧ (e = a ∨ e = b ∨ e = c ∨ e = d) := by
  unfold U at hv
  rw [Finset.mem_filter] at hv
  obtain ⟨-, x, hx, y, hy, z, hz, w, hw, h, hor⟩ := hv
  rw [Nat.mem_divisors] at hx hy hz hw
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.1
  obtain ⟨c, hc⟩ := hz.1
  obtain ⟨d, hd⟩ := hw.1
  have lew : ∀ u : ℕ, u^3 ≤ w^3 → u ≤ w := fun u q => by
    by_contra s
    have : w^3 < u^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have eqn : d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3) = a^3*b^3*c^3 := by
    have hM : 0 < m^3 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hM
    have ex : m^3 = x^3 * a^3 := by rw [ha]; ring
    have ey : m^3 = y^3 * b^3 := by rw [hb]; ring
    have ez : m^3 = z^3 * c^3 := by rw [hc]; ring
    have ew : m^3 = w^3 * d^3 := by rw [hd]; ring
    calc m^3 * (d^3 * (b^3*c^3 + a^3*c^3 + a^3*b^3))
        = d^3 * (m^3*(b^3*c^3) + m^3*(a^3*c^3) + m^3*(a^3*b^3)) := by ring
      _ = d^3 * ((x^3*a^3)*(b^3*c^3) + (y^3*b^3)*(a^3*c^3) + (z^3*c^3)*(a^3*b^3)) := by
          rw [← ex, ← ey, ← ez]
      _ = (a^3*b^3*c^3) * ((x^3+y^3+z^3) * d^3) := by ring
      _ = (a^3*b^3*c^3) * m^3 := by rw [h, ← ew]
      _ = m^3 * (a^3*b^3*c^3) := by ring
  have vpos := (factor_pos m v e hm he).1
  have same : ∀ u k : ℕ, m = u * k → v = u → e = k := by
    intro u k q r
    subst r
    exact Nat.eq_of_mul_eq_mul_left vpos (he.symm.trans q)
  have hor' : e = a ∨ e = b ∨ e = c ∨ e = d := by
    rcases hor with r | r | r | r
    · exact Or.inl (same x a ha r)
    · exact Or.inr (Or.inl (same y b hb r))
    · exact Or.inr (Or.inr (Or.inl (same z c hc r)))
    · exact Or.inr (Or.inr (Or.inr (same w d hd r)))
  have vw : v ≤ w := by
    rcases hor with r | r | r | r
    · rw [r]; exact lew x (by omega)
    · rw [r]; exact lew y (by omega)
    · rw [r]; exact lew z (by omega)
    · omega
  have de : d ≤ e := by
    have : w * d ≤ w * e := by
      calc w * d = v * e := by rw [← hd, he]
        _ ≤ w * e := Nat.mul_le_mul_right e vw
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have da : a ∣ m := ⟨x, by rw [ha]; ring⟩
  have db : b ∣ m := ⟨y, by rw [hb]; ring⟩
  have dc : c ∣ m := ⟨z, by rw [hc]; ring⟩
  have dd : d ∣ m := ⟨w, by rw [hd]; ring⟩
  have pa := (factor_pos m x a hm ha).2
  have pb := (factor_pos m y b hm hb).2
  have pc := (factor_pos m z c hm hc).2
  have pd := (factor_pos m w d hm hd).2
  clear ha hb hc hd hx hy hz hw h hor same lew
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact ⟨c, b, a, d, pd, pa, h1, h2, dc, db, da, dd, de, by linarith, by tauto⟩
  · exact ⟨c, b, a, d, pd, pa, h1, h2, dc, db, da, dd, de, by linarith, by tauto⟩
  · exact ⟨b, c, a, d, pd, pa, h3, h2, db, dc, da, dd, de, by linarith, by tauto⟩
  · exact ⟨b, a, c, d, pd, pc, h3, h1, db, da, dc, dd, de, by linarith, by tauto⟩
  · exact ⟨c, a, b, d, pd, pb, h1, h3, dc, da, db, dd, de, by linarith, by tauto⟩
  · exact ⟨a, c, b, d, pd, pb, h2, h3, da, dc, db, dd, de, by linarith, by tauto⟩
  · exact ⟨a, b, c, d, pd, pc, h2, h1, da, db, dc, dd, de, by linarith, by tauto⟩
  · exact ⟨a, b, c, d, pd, pc, h2, h1, da, db, dc, dd, de, by linarith, by tauto⟩

/-- If 72 | m, the divisor m/8 occurs: the 9 in 1^3 + 6^3 + 8^3 = 9^3, scaled up. -/
theorem eighth_mem (m q : ℕ) (hm : 0 < m) (hq : m = 72 * q) : 9 * q ∈ U m := by
  unfold U
  rw [Finset.mem_filter]
  have D : ∀ u k : ℕ, m = u * k → u ∈ m.divisors := fun u k s =>
    Nat.mem_divisors.mpr ⟨⟨k, s⟩, by omega⟩
  exact ⟨D _ 8 (by omega), q, D _ 72 (by omega), 6*q, D _ 12 (by omega), 8*q, D _ 9 (by omega),
    9*q, D _ 8 (by omega), by ring, by simp⟩

/-- In a term divisible by 72, every divisor up to m/8 occurs. -/
theorem below (m q v : ℕ) (ht : IsTerm m) (hm : 0 < m) (hq : m = 72 * q) (hv : v ∣ m)
    (hle : v ≤ 9 * q) : v ∈ U m :=
  ht.2.2 _ (eighth_mem m q hm hq) v (Nat.mem_divisors.mpr ⟨hv, by omega⟩) hle

theorem term_pos (m : ℕ) (ht : IsTerm m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with r | r
  · subst r
    obtain ⟨e, he⟩ := ht.1
    unfold U at he
    simp at he
  · exact r

/-- Conjecture 1 when 72 | m. -/
theorem conj1_of_72 (m : ℕ) (ht : IsTerm m) (h72 : 72 ∣ m) : 144 ∣ m := by
  have hm := term_pos m ht
  obtain ⟨q, hq⟩ := h72
  have mem := below m q (4*q) ht hm hq ⟨18, by omega⟩ (by omega)
  obtain ⟨a, b, c, d, pd, pc, hcb, hba, da, db, dc, dd, de, eqn, hor⟩ :=
    occurs m (4*q) 18 hm (by omega) mem
  rcases classify a b c d pd de hcb hba pc eqn with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · omega
  · omega
  · exact da

/-- A term divisible by 72 is never divisible by 7. -/
theorem not_seven (m : ℕ) (ht : IsTerm m) (h72 : 72 ∣ m) : ¬ 7 ∣ m := by
  intro h7
  have hm := term_pos m ht
  obtain ⟨q, hq⟩ := h72
  obtain ⟨r, hr⟩ : 7 ∣ q := by omega
  have mem := below m q (36*r) ht hm hq ⟨14, by omega⟩ (by omega)
  obtain ⟨a, b, c, d, pd, pc, hcb, hba, da, db, dc, dd, de, eqn, hor⟩ :=
    occurs m (36*r) 14 hm (by omega) mem
  rcases classify a b c d pd (by omega) hcb hba pc eqn with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega

/-- Conjecture 2 when 72 | m. -/
theorem conj2_of_72 (m : ℕ) (ht : IsTerm m) (h72 : 72 ∣ m) :
    (U m).card = m.divisors.card - 5 ∨ (U m).card = m.divisors.card - 6 := by
  have hm := term_pos m ht
  have h7 := not_seven m ht h72
  obtain ⟨q, hq⟩ := h72
  have hU : U m = m.divisors.filter (fun v => 8 * v ≤ m) := by
    ext v
    rw [Finset.mem_filter]
    constructor
    · intro hv
      refine ⟨?_, U_le m v hv⟩
      unfold U at hv
      exact (Finset.mem_filter.mp hv).1
    · rintro ⟨hv, hle⟩
      exact below m q v ht hm hq (Nat.mem_divisors.mp hv).1 (by omega)
  have split := Finset.card_filter_add_card_filter_not (s := m.divisors) (fun v => 8 * v ≤ m)
  have bij : (m.divisors.filter (fun v => ¬ 8 * v ≤ m)).card
      = ((Finset.Icc 1 7).filter (fun k => k ∣ m)).card := by
    apply Finset.card_bij' (fun v _ => m / v) (fun k _ => m / k)
    · intro v hv
      rw [Finset.mem_filter, Nat.mem_divisors] at hv
      obtain ⟨⟨⟨k, hk⟩, -⟩, hlt⟩ := hv
      have vk := factor_pos m v k hm hk
      have e : m / v = k := by rw [hk]; exact Nat.mul_div_cancel_left k vk.1
      rw [e, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨vk.2, ?_⟩, ⟨v, by rw [hk]; ring⟩⟩
      by_contra s
      have : v * 8 ≤ v * k := Nat.mul_le_mul_left v (by omega)
      omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨k1, k7⟩, ⟨v, hv⟩⟩ := hk
      have e : m / k = v := by rw [hv]; exact Nat.mul_div_cancel_left v k1
      rw [e, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨k, by rw [hv]; ring⟩, by omega⟩, ?_⟩
      intro s
      have : k * v ≤ 7 * v := Nat.mul_le_mul_right v k7
      omega
    · intro v hv
      rw [Finset.mem_filter, Nat.mem_divisors] at hv
      exact Nat.div_div_self hv.1.1 (by omega)
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Nat.div_div_self hk.2 (by omega)
  have cnt : ((Finset.Icc 1 7).filter (fun k => k ∣ m)).card = 5 ∨
      ((Finset.Icc 1 7).filter (fun k => k ∣ m)).card = 6 := by
    have d2 : 2 ∣ m := by omega
    have d3 : 3 ∣ m := by omega
    have d4 : 4 ∣ m := by omega
    have d6 : 6 ∣ m := by omega
    have I : Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) := by decide
    rw [I]
    by_cases h5 : 5 ∣ m
    · right
      simp [Finset.filter_insert, Finset.filter_singleton, d2, d3, d4, d6, h5, h7]
    · left
      simp [Finset.filter_insert, Finset.filter_singleton, d2, d3, d4, d6, h5, h7]
  rw [hU]
  rcases cnt with r | r <;> omega

/-- Both conjectures of A337036 hold for every term divisible by 72. -/
theorem both_of_72 (m : ℕ) (ht : IsTerm m) (h72 : 72 ∣ m) :
    144 ∣ m ∧ ((U m).card = m.divisors.card - 5 ∨ (U m).card = m.divisors.card - 6) :=
  ⟨conj1_of_72 m ht h72, conj2_of_72 m ht h72⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337036.main := by
  intro h1 h2
  have h72 : ∀ m : ℕ, IsTerm m → 72 ∣ m := by
    intro m ht
    have e8 := h1 m ht
    have e9 := h2 m ht
    omega
  exact ⟨fun m ht => (both_of_72 m ht (h72 m ht)).1, fun m ht => (both_of_72 m ht (h72 m ht)).2⟩

end OMA.R_oeis_a337036_R2
