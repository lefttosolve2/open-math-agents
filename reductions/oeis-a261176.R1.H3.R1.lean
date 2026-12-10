import OMAReductions.R_oeis_a261176_R1

-- Reduction oeis-a261176.R1.H3.R1 of step oeis-a261176.R1.H3
-- Credit: @para1lel
-- The totient expansion gives sharp independent divisor bounds through order four.
-- At order five, seven divisor contributions are bounded independently.

namespace OMA.R_oeis_a261176_R1_H3_R1

open Finset OMA.S_oeis_a261176

private theorem pair_moment {α : Type} (s : Finset α) (x : α → ℤ) :
    ∑ p ∈ s, ∑ q ∈ s, (x p - x q) ^ 2 =
      2 * ((s.card : ℤ) * ∑ p ∈ s, x p ^ 2 - (∑ p ∈ s, x p) ^ 2) := by
  let S := ∑ p ∈ s, x p
  let Q := ∑ p ∈ s, x p ^ 2
  have inner (p : α) : ∑ q ∈ s, (x p - x q) ^ 2 =
      (s.card : ℤ) * x p ^ 2 + Q - (2 * x p) * S := by
    simp_rw [show ∀ q, (x p - x q) ^ 2 = x p ^ 2 + x q ^ 2 - (2 * x p) * x q from
      fun q => by ring, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rfl
  simp_rw [inner, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  change (s.card : ℤ) * Q + (s.card : ℤ) * Q - (2 * S) * S = _
  ring

private theorem centered_moment {α : Type} (s : Finset α) (x : α → ℤ) :
    ∑ p ∈ s, ((s.card : ℤ) * x p - ∑ q ∈ s, x q) ^ 2 =
      (s.card : ℤ) * ((s.card : ℤ) * ∑ p ∈ s, x p ^ 2 - (∑ p ∈ s, x p) ^ 2) := by
  let k : ℤ := s.card
  let S := ∑ p ∈ s, x p
  change ∑ p ∈ s, (k * x p - S) ^ 2 = _
  simp_rw [show ∀ p, (k * x p - S) ^ 2 = k ^ 2 * x p ^ 2 + S ^ 2 - (2 * k * S) * x p from
    fun p => by ring, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  change k ^ 2 * ∑ p ∈ s, x p ^ 2 + k * S ^ 2 - (2 * k * S) * S =
    k * (k * ∑ p ∈ s, x p ^ 2 - S ^ 2)
  ring

private def distance {n : ℕ} (p q : Fin n × Fin n) : ℕ :=
  (Int.natAbs ((p.1 : ℕ) - (q.1 : ℤ))) ^ 2 +
  (Int.natAbs ((p.2 : ℕ) - (q.2 : ℤ))) ^ 2

private def radius {n : ℕ} (k r c : ℕ) (p : Fin n × Fin n) : ℕ :=
  (Int.natAbs ((k : ℤ) * (p.1 : ℕ) - r)) ^ 2 +
  (Int.natAbs ((k : ℤ) * (p.2 : ℕ) - c)) ^ 2

private theorem cast_abs_square (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  rw [Nat.cast_pow]
  rcases Int.natAbs_eq z with h | h
  · exact congrArg (fun a : ℤ => a ^ 2) h.symm
  · calc
      (z.natAbs : ℤ) ^ 2 = (-(z.natAbs : ℤ)) ^ 2 := by ring
      _ = z ^ 2 := congrArg (fun a : ℤ => a ^ 2) h.symm

private theorem radius_identity {n : ℕ} (s : Finset (Fin n × Fin n)) :
    2 * (∑ p ∈ s, radius s.card (∑ q ∈ s, (q.1 : ℕ)) (∑ q ∈ s, (q.2 : ℕ)) p) =
      s.card * ∑ p ∈ s, ∑ q ∈ s, distance p q := by
  let x (p : Fin n × Fin n) : ℤ := (p.1 : ℕ)
  let y (p : Fin n × Fin n) : ℤ := (p.2 : ℕ)
  zify
  simp only [distance, radius, Nat.cast_add, cast_abs_square, Nat.cast_sum]
  change 2 * ∑ p ∈ s, (((s.card : ℤ) * x p - ∑ q ∈ s, x q) ^ 2 +
      ((s.card : ℤ) * y p - ∑ q ∈ s, y q) ^ 2) =
    (s.card : ℤ) * ∑ p ∈ s, ∑ q ∈ s, ((x p - x q) ^ 2 + (y p - y q) ^ 2)
  simp_rw [sum_add_distrib, centered_moment, pair_moment]
  ring

private theorem labels_surj {n : ℕ} {f : Fin n × Fin n → ℕ} (hi : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) {a : ℕ} (ha : 1 ≤ a ∧ a ≤ n ^ 2) :
    ∃ p, f p = a := by
  let enc (p : Fin n × Fin n) : Fin (n ^ 2) := ⟨f p - 1, by have := (hr p).2; omega⟩
  have he : Function.Injective enc := by
    intro p q h
    apply hi
    have hv := congrArg Fin.val h
    change f p - 1 = f q - 1 at hv
    have := (hr p).1
    have := (hr q).1
    omega
  have hs : Function.Surjective enc :=
    ((Fintype.bijective_iff_injective_and_card enc).mpr ⟨he, by simp [pow_two]⟩).2
  obtain ⟨p, hp⟩ := hs ⟨a - 1, by omega⟩
  have hh := congrArg Fin.val hp
  change f p - 1 = a - 1 at hh
  have := (hr p).1
  exact ⟨p, by omega⟩

private def divisorCells {n : ℕ} (f : Fin n × Fin n → ℕ) (d : ℕ) :
    Finset (Fin n × Fin n) := univ.filter fun p => d ∣ f p

private theorem divisorCells_card {n : ℕ} {f : Fin n × Fin n → ℕ} (hi : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) {d : ℕ} (hd : 0 < d) :
    (divisorCells f d).card = n ^ 2 / d := by
  classical
  have dvd_mem {p : Fin n × Fin n} (hp : p ∈ divisorCells f d) : d ∣ f p :=
    (mem_filter.mp hp).2
  calc
    (divisorCells f d).card = (Icc 1 (n ^ 2 / d)).card := by
      apply card_bij (fun p _ => f p / d)
      · intro p hp
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hr p).1 (dvd_mem hp)) hd,
          Nat.div_le_div_right (hr p).2⟩
      · intro p hp q hq h
        apply hi
        rw [← Nat.mul_div_cancel' (dvd_mem hp), ← Nat.mul_div_cancel' (dvd_mem hq), h]
      · intro a ha
        obtain ⟨ha₀, ha₁⟩ := mem_Icc.mp ha
        have hle : d * a ≤ n ^ 2 := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd).mp ha₁
        obtain ⟨p, hp⟩ := labels_surj hi hr ⟨Nat.mul_pos hd ha₀, hle⟩
        refine ⟨p, mem_filter.mpr ⟨mem_univ _, ⟨a, hp⟩⟩, ?_⟩
        rw [hp, Nat.mul_comm, Nat.mul_div_cancel _ hd]
    _ = _ := by simp

-- Each selected cell absorbs at most its share of the grid's total clipped distance.
-- A certificate checks a threshold t for each possible numerator of the centroid.
private def clipBound (n k b t r c : ℕ) : Prop :=
  k * b + (∑ p : Fin n × Fin n, (t - radius k r c p)) ≤ k * t

private instance (n k b t r c : ℕ) : Decidable (clipBound n k b t r c) := by
  unfold clipBound
  infer_instance

private theorem distance_lower {n k b : ℕ} (s : Finset (Fin n × Fin n)) (hk : 0 < k)
    (hcard : s.card = k)
    (hcheck : ∀ r c : Fin (k * (n - 1) + 1), ∃ t, clipBound n k b t r c) :
    2 * b ≤ ∑ p ∈ s, ∑ q ∈ s, distance p q := by
  have coord (x : Fin n × Fin n → Fin n) : ∑ p ∈ s, (x p : ℕ) ≤ k * (n - 1) := by
    calc
      _ ≤ ∑ _p ∈ s, (n - 1) := sum_le_sum fun p _ => Nat.le_sub_one_of_lt (x p).isLt
      _ = _ := by simp [hcard]
  let r := ∑ p ∈ s, (p.1 : ℕ)
  let c := ∑ p ∈ s, (p.2 : ℕ)
  obtain ⟨t, ht⟩ := hcheck ⟨r, Nat.lt_succ_of_le (coord Prod.fst)⟩
    ⟨c, Nat.lt_succ_of_le (coord Prod.snd)⟩
  change k * b + (∑ p : Fin n × Fin n, (t - radius k r c p)) ≤ k * t at ht
  have hsum : k * t ≤ (∑ p ∈ s, radius k r c p) + ∑ p ∈ s, (t - radius k r c p) := by
    rw [← sum_add_distrib]
    calc
      k * t = ∑ _p ∈ s, t := by simp [hcard]
      _ ≤ _ := sum_le_sum fun p _ => by omega
  have hmono : ∑ p ∈ s, (t - radius k r c p) ≤ ∑ p : Fin n × Fin n, (t - radius k r c p) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => Nat.zero_le _
  have hlower : k * b ≤ ∑ p ∈ s, radius k r c p := by omega
  have hmoment := radius_identity s
  rw [hcard] at hmoment
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k * (2 * b) = 2 * (k * b) := by ring
    _ ≤ 2 * ∑ p ∈ s, radius k r c p := Nat.mul_le_mul_left _ hlower
    _ = _ := hmoment

private def clipCheck (n k b r c : ℕ) (thresholds : List ℕ) : Bool :=
  thresholds.any fun t => decide (clipBound n k b t r c)

private theorem clipCheck_sound {n k b r c : ℕ} {thresholds : List ℕ}
    (h : clipCheck n k b r c thresholds = true) : ∃ t, clipBound n k b t r c := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact ⟨t, of_decide_eq_true ht⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_four_eight (r : Fin 25) :
    ∀ c : Fin 25, clipCheck 4 8 78 r c [148, 123] = true := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem certificate_four_five (r : Fin 16) :
    ∀ c : Fin 16, clipCheck 4 5 20 r c [40, 48, 29] = true := by
  fin_cases r <;> decide +kernel

private theorem certificate_four_four :
    ∀ r c : Fin 13, clipBound 4 4 8 12 r c := by decide +kernel

private theorem certificate_four_three :
    ∀ r c : Fin 10, clipBound 4 3 4 7 r c := by decide +kernel

private theorem certificate_four_two :
    ∀ r c : Fin 7, clipBound 4 2 1 2 r c := by decide +kernel

private theorem certificate_three_four :
    ∀ r c : Fin 9, clipBound 3 4 8 12 r c := by decide +kernel

private theorem certificate_three_three :
    ∀ r c : Fin 7, clipBound 3 3 4 7 r c := by decide +kernel

private theorem certificate_three_two :
    ∀ r c : Fin 5, clipBound 3 2 1 2 r c := by decide +kernel

private theorem certificate_two_two :
    ∀ r c : Fin 3, clipBound 2 2 1 2 r c := by decide +kernel

private theorem divisor_sum {n : ℕ} (f : Fin n × Fin n → ℕ) (d : ℕ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, if d ∣ f p ∧ d ∣ f q then distance p q else 0) =
      ∑ p ∈ divisorCells f d, ∑ q ∈ divisorCells f d, distance p q := by
  simp only [divisorCells, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : d ∣ f p <;> simp [hp]

private theorem divisor_lower {n d k b : ℕ} {f : Fin n × Fin n → ℕ}
    (hi : Function.Injective f) (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2)
    (hd : 0 < d) (hk : 0 < k) (hcard : n ^ 2 / d = k)
    (hcheck : ∀ r c : Fin (k * (n - 1) + 1), ∃ t, clipBound n k b t r c) :
    2 * b ≤ ∑ p ∈ divisorCells f d, ∑ q ∈ divisorCells f d, distance p q :=
  distance_lower _ hk ((divisorCells_card hi hr hd).trans hcard) hcheck

private theorem divisor_one {n : ℕ} (f : Fin n × Fin n → ℕ) :
    (∑ p ∈ divisorCells f 1, ∑ q ∈ divisorCells f 1, distance p q) =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, distance p q := by
  simp [divisorCells]

-- Lower bounds for the ordered-pair sums, indexed by divisor minus one.
private def profile : ℕ → List ℕ
  | 2 => [16, 2]
  | 3 => [216, 16, 8, 2]
  | 4 => [1280, 156, 40, 16, 8, 2, 2, 2]
  | _ => []

private theorem profile_lower {n d : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4)
    {f : Fin n × Fin n → ℕ} (hi : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) (hd : d ∈ Icc 1 (n ^ 2)) :
    (profile n).getD (d - 1) 0 ≤ ∑ p ∈ divisorCells f d, ∑ q ∈ divisorCells f d, distance p q := by
  obtain ⟨hd₀, hd₁⟩ := mem_Icc.mp hd
  interval_cases n
  · exact Nat.zero_le _
  · interval_cases d
    · rw [divisor_one]; decide +kernel
    · exact divisor_lower (d := 2) (k := 2) (b := 1) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨2, certificate_two_two r c⟩)
    all_goals exact Nat.zero_le _
  · interval_cases d
    · rw [divisor_one]; decide +kernel
    · exact divisor_lower (d := 2) (k := 4) (b := 8) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨12, certificate_three_four r c⟩)
    · exact divisor_lower (d := 3) (k := 3) (b := 4) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨7, certificate_three_three r c⟩)
    · exact divisor_lower (d := 4) (k := 2) (b := 1) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨2, certificate_three_two r c⟩)
    all_goals exact Nat.zero_le _
  · interval_cases d
    · rw [divisor_one]; decide +kernel
    · exact divisor_lower (d := 2) (k := 8) (b := 78) hi hr (by decide) (by decide) (by decide)
        (fun r c => clipCheck_sound (certificate_four_eight r c))
    · exact divisor_lower (d := 3) (k := 5) (b := 20) hi hr (by decide) (by decide) (by decide)
        (fun r c => clipCheck_sound (certificate_four_five r c))
    · exact divisor_lower (d := 4) (k := 4) (b := 8) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨12, certificate_four_four r c⟩)
    · exact divisor_lower (d := 5) (k := 3) (b := 4) hi hr (by decide) (by decide) (by decide)
        (fun r c => ⟨7, certificate_four_three r c⟩)
    all_goals first
      | exact Nat.zero_le _
      | exact divisor_lower (k := 2) (b := 1) hi hr (by decide) (by decide) (by decide)
          (fun r c => ⟨2, certificate_four_two r c⟩)

/-- The stated lower bound holds for every layout of the first four orders. -/
theorem small_lower {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) {f : Fin n × Fin n → ℕ}
    (hi : Function.Injective f) (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) :
    data.getD (n - 1) 0 ≤ cost n f := by
  rw [OMA.R_oeis_a261176_R1.cost_eq_sum_totient_distance n f hr]
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  calc
    data.getD (n - 1) 0 * 2 = ∑ d ∈ Icc 1 (n ^ 2), d.totient * (profile n).getD (d - 1) 0 := by
      interval_cases n <;> decide +kernel
    _ ≤ _ := sum_le_sum fun d hd => by
      apply Nat.mul_le_mul_left
      change _ ≤ ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        if d ∣ f p ∧ d ∣ f q then distance p q else 0
      rw [divisor_sum]
      exact profile_lower hn hn' hi hr hd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_five_four (r : Fin 17) :
    ∀ c : Fin 17, clipBound 5 4 8 12 r c := by
  fin_cases r <;> decide +kernel

private theorem certificate_five_three :
    ∀ r c : Fin 13, clipBound 5 3 4 7 r c := by decide +kernel

private theorem certificate_five_two :
    ∀ r c : Fin 9, clipBound 5 2 1 2 r c := by decide +kernel

private def independentDivisors : Finset ℕ := {1, 6, 8, 9, 10, 11, 12}

private def independentProfile : ℕ → ℕ
  | 1 => 5000
  | 6 => 16
  | 8 => 8
  | _ => 2

private theorem independent_lower {f : Fin 5 × Fin 5 → ℕ} (hi : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ 25) {d : ℕ} (hd : d ∈ independentDivisors) :
    independentProfile d ≤ ∑ p ∈ divisorCells f d, ∑ q ∈ divisorCells f d, distance p q := by
  simp only [independentDivisors, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [divisor_one]; decide +kernel
  · exact divisor_lower (d := 6) (k := 4) (b := 8) hi hr (by decide) (by decide) (by decide)
      (fun r c => ⟨12, certificate_five_four r c⟩)
  · exact divisor_lower (d := 8) (k := 3) (b := 4) hi hr (by decide) (by decide) (by decide)
      (fun r c => ⟨7, certificate_five_three r c⟩)
  all_goals
    exact divisor_lower (k := 2) (b := 1) hi hr (by decide) (by decide) (by decide)
      (fun r c => ⟨2, certificate_five_two r c⟩)

/-- It suffices at order five to lower-bound the combined contribution of divisors 2, 3, 4, 5 and 7. -/
def H1 : Prop := ∀ f : Fin 5 × Fin 5 → ℕ, Function.Injective f →
  (∀ p, 1 ≤ f p ∧ f p ≤ 25) →
    1204 ≤ ∑ d ∈ ({2, 3, 4, 5, 7} : Finset ℕ), d.totient *
      ∑ p : Fin 5 × Fin 5, ∑ q : Fin 5 × Fin 5,
        if d ∣ f p ∧ d ∣ f q then
          ((Int.natAbs (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))) ^ 2 +
           (Int.natAbs (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) ^ 2)
        else 0

/-- The coupled divisor bound suffices for every order-five layout. -/
theorem fifth_lower (h₅ : H1) {f : Fin 5 × Fin 5 → ℕ} (hi : Function.Injective f)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ 25) : data.getD 4 0 ≤ cost 5 f := by
  let coupled : Finset ℕ := {2, 3, 4, 5, 7}
  let w (d : ℕ) := d.totient * ∑ p ∈ divisorCells f d, ∑ q ∈ divisorCells f d, distance p q
  have hcoupled := h₅ f hi hr
  change 1204 ≤ ∑ d ∈ coupled, d.totient *
    ∑ p : Fin 5 × Fin 5, ∑ q : Fin 5 × Fin 5,
      if d ∣ f p ∧ d ∣ f q then distance p q else 0 at hcoupled
  simp only [divisor_sum] at hcoupled
  have hindependent : 5112 ≤ ∑ d ∈ independentDivisors, w d := by
    calc
      5112 = ∑ d ∈ independentDivisors, d.totient * independentProfile d := by decide +kernel
      _ ≤ _ := sum_le_sum fun d hd => Nat.mul_le_mul_left _ (independent_lower hi hr hd)
  rw [OMA.R_oeis_a261176_R1.cost_eq_sum_totient_distance 5 f hr]
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  change 6316 ≤ ∑ d ∈ Icc 1 25, d.totient *
    ∑ p : Fin 5 × Fin 5, ∑ q : Fin 5 × Fin 5,
      if d ∣ f p ∧ d ∣ f q then distance p q else 0
  simp only [divisor_sum]
  calc
    6316 = 1204 + 5112 := by decide
    _ ≤ (∑ d ∈ coupled, w d) + ∑ d ∈ independentDivisors, w d := Nat.add_le_add hcoupled hindependent
    _ = ∑ d ∈ coupled ∪ independentDivisors, w d := (sum_union (by decide)).symm
    _ ≤ ∑ d ∈ Icc 1 25, w d := sum_le_sum_of_subset_of_nonneg (by decide) fun _ _ _ => Nat.zero_le _

/-- The lower bounds for orders six through twenty-three. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 23 → ∀ f : Fin n × Fin n → ℕ,
  Function.Injective f → (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) → data.getD (n - 1) 0 ≤ cost n f

theorem main : H1 → H2 → OMA.R_oeis_a261176_R1.H3 := by
  intro h₅ hlarge n hn hn' f hi hr
  rw [← OMA.R_oeis_a261176_R1.cost_eq_sum_totient_distance n f hr]
  by_cases hsmall : n ≤ 4
  · exact small_lower hn hsmall hi hr
  by_cases h : n = 5
  · subst n
    exact fifth_lower h₅ hi hr
  exact hlarge n (by omega) hn' f hi hr

end OMA.R_oeis_a261176_R1_H3_R1
