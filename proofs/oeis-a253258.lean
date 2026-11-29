import OMAStatements.S_oeis_a253258
import Mathlib

open OMA.S_oeis_a253258

theorem OMA.a253258_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a253258_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a253258_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- For odd `n`, the width of leg `k` is the number of divisors `d` of `n` with `d ≤ k < 2 d`. -/
theorem OMA.a253258_width (n k : ℕ) (hn : n % 2 = 1) (hk : k ≤ n) :
    srsLegWidth n k = ((n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 n i else -a237048 n i) =
      (if i % 2 = 1 ∧ i ∣ n then (1 : ℤ) else 0) - (if i % 2 = 0 ∧ i ∣ (n - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hodd : ∀ i c : ℕ, n = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hn
    simp at hn
  have c1 : (Finset.Icc 1 k).filter (fun i => i % 2 = 1 ∧ i ∣ n) = n.divisors.filter (fun d => d ≤ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, _, h4⟩
      exact ⟨⟨h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, ⟨c, hc⟩⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : ((Finset.Icc 1 k).filter (fun i => i % 2 = 0 ∧ i ∣ (n - i / 2))).card =
      (n.divisors.filter (fun d => 2 * d ≤ k)).card := by
    apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.mem_divisors] at hi ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      have e : 2 * h / 2 = h := by omega
      rw [e] at h4 ⊢
      refine ⟨⟨?_, by omega⟩, h2⟩
      have hd : h ∣ n - h := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h4
      have h5 : h ∣ (n - h) + h := (Nat.dvd_add_right hd).mpr (dvd_refl h)
      rwa [Nat.sub_add_cancel (by omega)] at h5
    · intro h hh
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.mem_divisors] at hh ⊢
      obtain ⟨⟨⟨c, hc⟩, _⟩, h3⟩ := hh
      have e : 2 * h / 2 = h := by omega
      rw [e]
      have hc1 : c % 2 = 1 := hodd c h (by rw [hc]; ring)
      have hh1 : 1 ≤ h := by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · subst h0
          omega
        · exact h0
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
      refine ⟨s, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hs]
      ring
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hi
      show 2 * (i / 2) = i
      omega
    · intro h _
      show 2 * h / 2 = h
      omega
  rw [c1, c2]
  have hs := Finset.card_filter_add_card_filter_not (s := n.divisors.filter (fun d => d ≤ k))
    (fun d => 2 * d ≤ k)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : n.divisors.filter (fun d => d ≤ k ∧ 2 * d ≤ k) = n.divisors.filter (fun d => 2 * d ≤ k) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : n.divisors.filter (fun d => d ≤ k ∧ ¬ 2 * d ≤ k) = n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((n.divisors.filter (fun d => d ≤ k)).card : ℤ) =
      ((n.divisors.filter (fun d => 2 * d ≤ k)).card : ℤ) +
        ((n.divisors.filter (fun d => d ≤ k ∧ k < 2 * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

/-- Number of divisors `d` of `m` with `d ≤ j < 2 d`. -/
def OMA.a253258_g (m j : ℕ) : ℕ := (m.divisors.filter (fun d => d ≤ j ∧ j < 2 * d)).card

/-- The largest number of divisors of `m` in a window `(j/2, j]`. -/
def OMA.a253258_C (m : ℕ) : ℕ := (Finset.range (2 * m + 1)).sup (OMA.a253258_g m)

theorem OMA.a253258_g0 (m j : ℕ) (hj : 2 * m ≤ j) (hm : 1 ≤ m) : OMA.a253258_g m j = 0 := by
  unfold OMA.a253258_g
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  have := Nat.divisor_le hd
  omega

theorem OMA.a253258_gle (m j : ℕ) (hm : 1 ≤ m) : OMA.a253258_g m j ≤ OMA.a253258_C m := by
  by_cases h : j < 2 * m + 1
  · exact Finset.le_sup (f := OMA.a253258_g m) (Finset.mem_range.mpr h)
  · rw [OMA.a253258_g0 m j (by omega) hm]
    exact Nat.zero_le _

theorem OMA.a253258_div2 (p q a b d : ℕ) (hp : p.Prime) (hq : q.Prime) :
    d ∣ p ^ a * q ^ b ↔ ∃ i j, i ≤ a ∧ j ≤ b ∧ d = p ^ i * q ^ j := by
  constructor
  · intro h
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hz
    exact ⟨i, j, hi, hj, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact Nat.mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj)

/-- Multiplying by one more factor `p` raises the maximal window count by at most one. -/
theorem OMA.a253258_step (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) :
    OMA.a253258_C (p ^ (a + 1) * q ^ b) ≤ OMA.a253258_C (p ^ a * q ^ b) + 1 := by
  have hm : 1 ≤ p ^ a * q ^ b := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  show (Finset.range (2 * (p ^ (a + 1) * q ^ b) + 1)).sup (OMA.a253258_g (p ^ (a + 1) * q ^ b)) ≤ _
  apply Finset.sup_le
  intro j _
  have hsub : (p ^ (a + 1) * q ^ b).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) ⊆
      (p ^ a * q ^ b).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) ∪
        (p ^ (a + 1) * q ^ b).divisors.filter
          (fun d => (d ≤ j ∧ j < 2 * d) ∧ ¬ d ∣ p ^ a * q ^ b) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
    by_cases h : d ∣ p ^ a * q ^ b
    · left
      exact ⟨⟨h, by omega⟩, hd.2⟩
    · right
      exact ⟨hd.1, hd.2, h⟩
  have form : ∀ d, d ∈ (p ^ (a + 1) * q ^ b).divisors.filter
      (fun d => (d ≤ j ∧ j < 2 * d) ∧ ¬ d ∣ p ^ a * q ^ b) → ∃ t, d = p ^ (a + 1) * q ^ t := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨i, t, hi, ht, rfl⟩ := (OMA.a253258_div2 p q (a + 1) b d hp hq).mp hd.1.1
    have hia : i = a + 1 := by
      by_contra hne
      exact hd.2.2 ((OMA.a253258_div2 p q a b _ hp hq).mpr ⟨i, t, by omega, ht, rfl⟩)
    subst hia
    exact ⟨t, rfl⟩
  have key : ∀ t t' : ℕ, t < t' → 2 * (p ^ (a + 1) * q ^ t) ≤ p ^ (a + 1) * q ^ t' := by
    intro t t' h
    have h1 := Nat.pow_le_pow_right hq.pos (show t + 1 ≤ t' from h)
    rw [pow_succ] at h1
    have h2 : 2 * q ^ t ≤ q ^ t' := by
      refine le_trans ?_ h1
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hq.two_le
    calc 2 * (p ^ (a + 1) * q ^ t) = p ^ (a + 1) * (2 * q ^ t) := by ring
      _ ≤ p ^ (a + 1) * q ^ t' := Nat.mul_le_mul_left _ h2
  have hN : ((p ^ (a + 1) * q ^ b).divisors.filter
      (fun d => (d ≤ j ∧ j < 2 * d) ∧ ¬ d ∣ p ^ a * q ^ b)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d hd d' hd'
    obtain ⟨t, rfl⟩ := form d hd
    obtain ⟨t', rfl⟩ := form d' hd'
    rw [Finset.mem_filter] at hd hd'
    rcases Nat.lt_trichotomy t t' with h | h | h
    · have := key t t' h
      omega
    · rw [h]
    · have := key t' t h
      omega
  calc OMA.a253258_g (p ^ (a + 1) * q ^ b) j
      ≤ ((p ^ a * q ^ b).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) ∪
        (p ^ (a + 1) * q ^ b).divisors.filter
          (fun d => (d ≤ j ∧ j < 2 * d) ∧ ¬ d ∣ p ^ a * q ^ b)).card := Finset.card_le_card hsub
    _ ≤ ((p ^ a * q ^ b).divisors.filter (fun d => d ≤ j ∧ j < 2 * d)).card +
        ((p ^ (a + 1) * q ^ b).divisors.filter
          (fun d => (d ≤ j ∧ j < 2 * d) ∧ ¬ d ∣ p ^ a * q ^ b)).card := Finset.card_union_le _ _
    _ ≤ OMA.a253258_C (p ^ a * q ^ b) + 1 := Nat.add_le_add (OMA.a253258_gle _ j hm) hN

theorem OMA.a253258_ivt (c : ℕ → ℕ) (k T : ℕ) (h0 : c 0 ≤ k)
    (hs : ∀ t, t < T → c (t + 1) ≤ c t + 1) (hT : k ≤ c T) : ∃ t, t ≤ T ∧ c t = k := by
  induction T with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hT⟩
  | succ T ih =>
    by_cases h : k ≤ c T
    · obtain ⟨t, ht, hc⟩ := ih (fun t ht => hs t (by omega)) h
      exact ⟨t, by omega, hc⟩
    · have := hs T (by omega)
      exact ⟨T + 1, le_rfl, by omega⟩

theorem OMA.a253258_inj (i j i' j' : ℕ) (h : 3 ^ i * 5 ^ j = 3 ^ i' * 5 ^ j') : i = i' ∧ j = j' := by
  have c35 : ∀ x y : ℕ, Nat.Coprime (3 ^ x) (5 ^ y) := fun x y => Nat.Coprime.pow _ _ (by norm_num)
  have h1 : 3 ^ i ∣ 3 ^ i' := (c35 i j').dvd_of_dvd_mul_right ⟨5 ^ j, h.symm⟩
  have h2 : 3 ^ i' ∣ 3 ^ i := (c35 i' j).dvd_of_dvd_mul_right ⟨5 ^ j', h⟩
  have e : i = i' := le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1)
    ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2)
  subst e
  have h3 : 5 ^ j = 5 ^ j' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact ⟨rfl, Nat.pow_right_injective (by norm_num) h3⟩

/-- Pigeonhole: `3^A 5^A` has many divisors in a short range, so some window is crowded. -/
theorem OMA.a253258_big (k A : ℕ) (hk : 1 ≤ k) (hA : A = 4 * k) :
    k ≤ OMA.a253258_C (3 ^ A * 5 ^ A) := by
  have hM : 3 ^ A * 5 ^ A < 2 ^ (4 * A) := by
    rw [← mul_pow, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hmaps : ∀ x ∈ Finset.range (A + 1) ×ˢ Finset.range (A + 1),
      (fun x : ℕ × ℕ => Nat.log 2 (3 ^ x.1 * 5 ^ x.2)) x ∈ Finset.range (4 * A) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    rw [Finset.mem_range]
    apply Nat.log_lt_of_lt_pow (by positivity)
    calc 3 ^ x.1 * 5 ^ x.2 ≤ 3 ^ A * 5 ^ A :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ (4 * A) := hM
  have hcard : (Finset.range (4 * A)).card * (k - 1) <
      (Finset.range (A + 1) ×ˢ Finset.range (A + 1)).card := by
    rw [Finset.card_range, Finset.card_product, Finset.card_range]
    subst hA
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith
  obtain ⟨e, _, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun x : ℕ × ℕ => Nat.log 2 (3 ^ x.1 * 5 ^ x.2)) hmaps hcard
  have hm : 1 ≤ 3 ^ A * 5 ^ A := Nat.mul_pos (by positivity) (by positivity)
  have hle : ((Finset.range (A + 1) ×ˢ Finset.range (A + 1)).filter
      (fun x : ℕ × ℕ => Nat.log 2 (3 ^ x.1 * 5 ^ x.2) = e)).card ≤
      OMA.a253258_g (3 ^ A * 5 ^ A) (2 ^ (e + 1) - 1) := by
    unfold OMA.a253258_g
    apply Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => 3 ^ x.1 * 5 ^ x.2)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq,
        Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      have hd0 : 3 ^ x.1 * 5 ^ x.2 ≠ 0 := by positivity
      have l1 := Nat.pow_log_le_self 2 hd0
      have l2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ x.1 * 5 ^ x.2)
      rw [h3] at l1 l2
      rw [Nat.succ_eq_add_one] at l2
      have l3 : 2 ^ (e + 1) = 2 * 2 ^ e := by
        rw [pow_succ]
        ring
      refine ⟨⟨Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega)) (pow_dvd_pow 5 (by omega)), by omega⟩,
        by omega, by omega⟩
    · intro x _ y _ hxy
      have := OMA.a253258_inj x.1 x.2 y.1 y.2 hxy
      exact Prod.ext this.1 this.2
  have := OMA.a253258_gle (3 ^ A * 5 ^ A) (2 ^ (e + 1) - 1) hm
  omega

theorem OMA.a253258_exists (k : ℕ) (hk : 1 ≤ k) : ∃ a b : ℕ, OMA.a253258_C (3 ^ a * 5 ^ b) = k := by
  have hbig := OMA.a253258_big k (4 * k) hk rfl
  have h1 : OMA.a253258_C (3 ^ 0 * 5 ^ 0) ≤ 1 := by
    show (Finset.range (2 * (3 ^ 0 * 5 ^ 0) + 1)).sup (OMA.a253258_g (3 ^ 0 * 5 ^ 0)) ≤ 1
    apply Finset.sup_le
    intro j _
    unfold OMA.a253258_g
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  by_cases h : k ≤ OMA.a253258_C (3 ^ (4 * k) * 5 ^ 0)
  · obtain ⟨t, _, ht⟩ := OMA.a253258_ivt (fun t => OMA.a253258_C (3 ^ t * 5 ^ 0)) k (4 * k)
      (le_trans h1 hk) (fun t _ => OMA.a253258_step 3 5 t 0 Nat.prime_three Nat.prime_five) h
    exact ⟨t, 0, ht⟩
  · obtain ⟨t, _, ht⟩ := OMA.a253258_ivt (fun t => OMA.a253258_C (3 ^ (4 * k) * 5 ^ t)) k (4 * k)
      (by
        show OMA.a253258_C (3 ^ (4 * k) * 5 ^ 0) ≤ k
        omega)
      (fun t _ => by
        have := OMA.a253258_step 5 3 t (4 * k) Nat.prime_five Nat.prime_three
        rw [Nat.mul_comm (5 ^ (t + 1)), Nat.mul_comm (5 ^ t)] at this
        exact this) hbig
    exact ⟨4 * k, t, ht⟩

theorem OMA.a253258_odd3 (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ]
    omega

theorem OMA.a253258_odd5 (b : ℕ) : 5 ^ b % 2 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a253258.main := by
  intro k hk
  obtain ⟨a, b, hC⟩ := OMA.a253258_exists k hk
  have hm1 : 1 ≤ 3 ^ a * 5 ^ b := Nat.mul_pos (by positivity) (by positivity)
  have hmodd : (3 ^ a * 5 ^ b) % 2 = 1 := by
    rw [Nat.mul_mod, OMA.a253258_odd3, OMA.a253258_odd5]
  generalize 3 ^ a * 5 ^ b = m at hC hm1 hmodd
  obtain ⟨q, hq1, hqp⟩ := Nat.exists_infinite_primes (2 * m + 1)
  have hqodd : q % 2 = 1 := by
    rcases hqp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hnodd : (m * q) % 2 = 1 := by
    rw [Nat.mul_mod, hmodd, hqodd]
  refine ⟨m * q, Nat.odd_iff.mpr hnodd, ?_⟩
  have hr2 : 2 * m ≤ srsRowLen (m * q) := by
    apply (OMA.a253258_le _ _).mpr
    nlinarith [Nat.mul_le_mul_left (2 * m) hq1]
  have hrq : srsRowLen (m * q) < q := by
    by_contra hc
    have := (OMA.a253258_le (m * q) q).mp (by omega)
    nlinarith [Nat.mul_le_mul_left q hq1, hqp.pos]
  have hqn : q ≤ m * q := Nat.le_mul_of_pos_left q hm1
  have hW : ∀ j, 1 ≤ j → j ≤ srsRowLen (m * q) →
      srsLegWidth (m * q) j = (OMA.a253258_g m j : ℤ) := by
    intro j hj1 hjr
    rw [OMA.a253258_width _ _ hnodd (by omega)]
    unfold OMA.a253258_g
    have e : (m * q).divisors.filter (fun d => d ≤ j ∧ j < 2 * d) =
        m.divisors.filter (fun d => d ≤ j ∧ j < 2 * d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, h1, h2⟩
        refine ⟨⟨?_, by omega⟩, h1, h2⟩
        have hcop : Nat.Coprime d q := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact hcop.dvd_of_dvd_mul_right hd
      · rintro ⟨⟨hd, _⟩, h1, h2⟩
        exact ⟨⟨Dvd.dvd.mul_right hd q, Nat.mul_ne_zero (by omega) hqp.ne_zero⟩, h1, h2⟩
    rw [e]
  have hne : (Finset.Icc 1 (srsRowLen (m * q))).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  unfold srsMaxWidth
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_Icc] at hj
    rw [hW j hj.1 hj.2]
    have := OMA.a253258_gle m j hm1
    rw [hC] at this
    exact_mod_cast this
  · obtain ⟨j0, hj0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (2 * m + 1))
      ⟨0, Finset.mem_range.mpr (by omega)⟩ (OMA.a253258_g m)
    have hg : OMA.a253258_g m j0 = k := by
      rw [← hsup]
      exact hC
    rw [Finset.mem_range] at hj0
    have hj1 : 1 ≤ j0 := by
      by_contra hc
      have h0 : j0 = 0 := by omega
      subst h0
      have hz : OMA.a253258_g m 0 = 0 := by
        unfold OMA.a253258_g
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd h
        have := Nat.pos_of_mem_divisors hd
        omega
      omega
    apply Finset.le_max'
    rw [Finset.mem_image]
    exact ⟨j0, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, by rw [hW j0 hj1 (by omega), hg]⟩
