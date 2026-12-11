import OMAStatements.S_oeis_a228858

/-!
The three differences between the semiperimeter and the sides are positive
integers for an integer-area triangle. In increasing order, they satisfy
`a * b * c * (a+b+c) = A^2`. The first two factors divide `A^2` and
their cubes are bounded by `A^2`. After they are fixed, the quadratic
equation determines `c`. The certificates count all triangles with each
area, including those above the longest-side cutoff in the OEIS program.
-/

namespace OMA.R_oeis_a228858_R1

open OMA.S_oeis_a228858

private def Good (A a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a * b * c * (a + b + c) = A ^ 2

private instance (A a b c : ℕ) : Decidable (Good A a b c) := by
  unfold Good
  infer_instance

private def factors (A : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | Good A t.1 t.2.1 t.2.2}

private def sides (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1 + t.2.1, t.1 + t.2.2, t.2.1 + t.2.2)

private theorem sides_mem {A a b c : ℕ} (h : Good A a b c) :
    sides (a, b, c) ∈ tri A := by
  rcases h with ⟨ha, hab, hbc, hh⟩
  change 0 < a + b ∧ a + b ≤ a + c ∧ a + c ≤ b + c ∧ _
  refine ⟨by omega, by omega, by omega, ?_⟩
  dsimp only [sides]
  push_cast
  have hh' : (a : ℤ) * b * c * (a + b + c) = (A : ℤ) ^ 2 := by
    exact_mod_cast hh
  linear_combination -16 * hh'

private theorem sides_injective : Function.Injective sides := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  change (a + b, a + c, b + c) = (d + e, d + f, e + f) at h
  simp only [Prod.mk.injEq] at h ⊢
  omega

private theorem sides_surj {A : ℕ} (hA : 0 < A) (t : ℕ × ℕ × ℕ) (ht : t ∈ tri A) :
    ∃ u ∈ factors A, sides u = t := by
  obtain ⟨x, y, z⟩ := t
  change 0 < x ∧ x ≤ y ∧ y ≤ z ∧ _ at ht
  obtain ⟨hx, hxy, hyz, hh⟩ := ht
  let s : ℤ := (x : ℤ) + y + z
  let a : ℤ := (x : ℤ) + y - z
  let b : ℤ := (x : ℤ) - y + z
  let c : ℤ := -(x : ℤ) + y + z
  change 16 * (A : ℤ) ^ 2 = s * c * b * a at hh
  have hs : 0 < s := by dsimp [s]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have ha : 0 < a := by
    by_contra! hn
    have hp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hs.le hc.le) hb.le) hn
    have hpos : 0 < 16 * (A : ℤ) ^ 2 := by positivity
    omega
  have he : s % 2 = 0 := by
    by_contra hne
    have odd_a : Odd a := by refine ⟨a / 2, ?_⟩; dsimp [a, s] at *; omega
    have odd_b : Odd b := by refine ⟨b / 2, ?_⟩; dsimp [b, s] at *; omega
    have odd_c : Odd c := by refine ⟨c / 2, ?_⟩; dsimp [c, s] at *; omega
    have odd_s : Odd s := ⟨s / 2, by omega⟩
    have ho := odd_s.mul (odd_c) |>.mul odd_b |>.mul odd_a
    rw [← hh] at ho
    obtain ⟨v, hv⟩ := ho
    omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hbc : b ≤ c := by dsimp [b, c]; omega
  let u : ℕ := (a / 2).toNat
  let v : ℕ := (b / 2).toNat
  let w : ℕ := (c / 2).toNat
  have hu : ((u : ℕ) : ℤ) = a / 2 := Int.toNat_of_nonneg (by omega)
  have hv : ((v : ℕ) : ℤ) = b / 2 := Int.toNat_of_nonneg (by omega)
  have hw : ((w : ℕ) : ℤ) = c / 2 := Int.toNat_of_nonneg (by omega)
  have eu : a = 2 * (u : ℤ) := by dsimp [a, s] at *; omega
  have ev : b = 2 * (v : ℤ) := by dsimp [b, s] at *; omega
  have ew : c = 2 * (w : ℤ) := by dsimp [c, s] at *; omega
  have es : s = 2 * ((u : ℤ) + v + w) := by dsimp [a, b, c, s] at *; omega
  have hprod : (u : ℤ) * v * w * (u + v + w) = (A : ℤ) ^ 2 := by
    rw [es, ew, ev, eu] at hh
    nlinarith only [hh]
  use (u, v, w)
  refine ⟨?_, ?_⟩
  · change Good A u v w
    exact ⟨by omega, by omega, by omega, by exact_mod_cast hprod⟩
  · change (u + v, u + w, v + w) = (x, y, z)
    simp only [Prod.mk.injEq]
    dsimp [a, b, c] at eu ev ew
    omega

private theorem count_eq_factors {A : ℕ} (hA : 0 < A) :
    (tri A).ncard = (factors A).ncard := by
  symm
  apply Set.ncard_congr (fun t _ => sides t)
  · rintro ⟨a, b, c⟩ h
    exact sides_mem h
  · exact fun _ _ _ _ h => sides_injective h
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := sides_surj hA t ht
    exact ⟨u, hu, rfl⟩

private def third (A a b : ℕ) : ℕ :=
  (Nat.sqrt ((a + b) ^ 2 + 4 * (A ^ 2 / (a * b))) - (a + b)) / 2

private theorem third_eq {A a b c : ℕ} (h : Good A a b c) : third A a b = c := by
  obtain ⟨ha, hab, _, he⟩ := h
  have hb : 0 < b := by omega
  have hd : A ^ 2 / (a * b) = c * (a + b + c) := by
    rw [← he, mul_assoc (a * b), Nat.mul_div_cancel_left _ (by positivity)]
  rw [third, hd, show (a + b) ^ 2 + 4 * (c * (a + b + c)) = (a + b + 2 * c) ^ 2 by ring,
    Nat.sqrt_eq']
  omega

private def cap (A : ℕ) : ℕ := 2 ^ ((A ^ 2).log2 / 3 + 1)

private theorem cap_spec (A : ℕ) : A ^ 2 < cap A ^ 3 := by
  calc
    A ^ 2 < 2 ^ ((A ^ 2).log2 + 1) := Nat.lt_log2_self
    _ ≤ cap A ^ 3 := by
      rw [cap, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem pair_bound {A a b c : ℕ} (h : Good A a b c) : a * b ^ 3 ≤ A ^ 2 := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  rw [← he]
  calc
    a * b ^ 3 = a * b * b * b := by ring
    _ ≤ a * b * c * (a + b + c) := by
      gcongr
      omega

private def candidates (A : ℕ) : List ℕ :=
  (List.range (cap A)).filter fun b => A ^ 2 % b == 0

private theorem mem_candidates {A a b c : ℕ} (h : Good A a b c) :
    a ∈ candidates A ∧ b ∈ candidates A := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  have hb : b < cap A := by
    have hmul : b ^ 3 ≤ A ^ 2 := by
      calc
        b ^ 3 = 1 * b ^ 3 := (one_mul _).symm
        _ ≤ a * b ^ 3 := Nat.mul_le_mul_right _ ha
        _ ≤ A ^ 2 := pair_bound ⟨ha, hab, hbc, he⟩
    exact lt_of_not_ge fun hn =>
      (not_lt_of_ge ((Nat.pow_le_pow_left hn 3).trans hmul)) (cap_spec A)
  have had : a ∣ A ^ 2 := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _
  have hbd : b ∣ A ^ 2 := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _
  simpa [candidates] using
    And.intro (show a < cap A ∧ A ^ 2 % a = 0 from ⟨by omega, Nat.mod_eq_zero_of_dvd had⟩)
      (show b < cap A ∧ A ^ 2 % b = 0 from ⟨hb, Nat.mod_eq_zero_of_dvd hbd⟩)

private def admissible (A a b : ℕ) : Prop := a ≤ b ∧ a * b ^ 3 ≤ A ^ 2 ∧ A ^ 2 % (a * b) = 0

private instance (A a b : ℕ) : Decidable (admissible A a b) := by
  unfold admissible
  infer_instance

private theorem admissible_of_good {A a b c : ℕ} (h : Good A a b c) : admissible A a b := by
  refine ⟨h.2.1, pair_bound h, Nat.mod_eq_zero_of_dvd ?_⟩
  rw [← h.2.2.2]
  exact dvd_mul_of_dvd_left (dvd_mul_right (a * b) c) _

private def triples (A : ℕ) : List (ℕ × ℕ × ℕ) :=
  let ds := candidates A
  (ds.flatMap fun a => (ds.filter fun b => decide (admissible A a b)).map
    fun b => (a, b, third A a b)).filter
    fun t => decide (Good A t.1 t.2.1 t.2.2)

private theorem triples_eq (A : ℕ) : (↑(triples A).toFinset : Set (ℕ × ℕ × ℕ)) = factors A := by
  ext t
  obtain ⟨a, b, c⟩ := t
  simp only [Finset.mem_coe, List.mem_toFinset, triples, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map, factors, Set.mem_ofPred_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hm := mem_candidates h
  exact ⟨a, hm.1, b, ⟨hm.2, admissible_of_good h⟩, by rw [third_eq h]⟩

private def count (A : ℕ) : ℕ := (triples A).toFinset.card

private theorem count_eq {A : ℕ} (hA : 0 < A) : (tri A).ncard = count A := by
  rw [count_eq_factors hA, ← triples_eq, Set.ncard_coe_finset, count]

private def witness (n : ℕ) : ℕ :=
  [0, 6, 12, 126, 60, 240, 210, 1080, 336, 1260, 924, 2016, 2640,
    5280, 11424, 420, 2520, 840, 5544, 3696, 14280, 3360,
    25200, 1680, 6720, 10920, 26880, 15960, 137280, 23100, 43680][n]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 30) :
    0 < witness n ∧ count (witness n) = n := by
  interval_cases n <;> decide +kernel

/-- Remaining odd multiplicities in the exact factor count. -/
def H1 : Prop := ∀ n : ℕ, 30 < n → Odd n → ∃ A : ℕ, 0 < A ∧ count A = n

/-- Remaining even multiplicities in the exact factor count. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → Even n → ∃ A : ℕ, 0 < A ∧ count A = n

/-- The complete count at the published thirteenth area. -/
theorem count_7980 : (tri 7980).ncard = 16 := by
  rw [count_eq (by decide : 0 < 7980)]
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228858.main := by
  intro hodd heven n hn
  suffices h : ∃ A : ℕ, 0 < A ∧ count A = n by
    obtain ⟨A, hA, h⟩ := h
    exact ⟨A, hA, (count_eq hA).trans h⟩
  by_cases h : n ≤ 30
  · exact ⟨witness n, checked n hn h⟩
  · rcases Nat.even_or_odd n with he | ho
    · exact heven n (by omega) he
    · exact hodd n (by omega) ho

end OMA.R_oeis_a228858_R1
