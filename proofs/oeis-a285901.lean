import OMAStatements.S_oeis_a285901
import Mathlib

-- Problem: OEIS A285901, conjecture of Omar E. Pol: the number of partitions of k <= n into an odd number of consecutive parts equals the number of subparts in an octant of the symmetric representations of sigma(k), k <= n.
-- Upstream: statements/oeis-a285901.lean (declaration OMA.S_oeis_a285901.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
--
-- Sketch. It is enough to show, for every k, that the partitions of k into an odd number of
-- consecutive parts and the octant subparts of row k are equally many. Both are counted by the
-- odd legs j of row k that carry a step. Write t(j) = j(j+1)/2 and c(j) = j(j-1)/2.
--
-- 1. The step increment of leg j is 1 when j >= 1, t(j) <= k and j divides k - c(j), and it is
--    0 otherwise (delta_eq). Such a leg satisfies j <= rowLen k (le_rowLen).
-- 2. The width of leg j is the alternating running sum of the increments, so it goes up by one
--    exactly at an odd leg with a step, and otherwise stays or goes down by one
--    (width_succ, width_step_le, width_up_iff).
-- 3. Widths are never negative (width_nonneg). The width of leg j is the number of odd steps up
--    to j minus the number of even steps up to j. If an even leg e has a step, then
--    2k = e * d with d odd, so the odd part o of e divides k, and t(o) <= t(e) <= k, so o has a
--    step. The map from e to its odd part is injective, because e is the odd part times the
--    full power of two dividing 2k (evens_le_odds).
-- 4. In layer h, a maximal interval of legs of width >= h is determined by its left end, and
--    every leg l with width >= h whose left neighbour has width < h starts exactly one such
--    interval (layer_card). Summing over the layers h = 1 .. maxWidth, a leg l is counted once
--    for each h with width(l - 1) < h <= width(l), which is once if the width goes up at l and
--    never otherwise (starts_count). So the subparts are counted by the odd steps (octant_eq).
-- 5. A partition of k into m consecutive parts starting at a means m * a + c(m) = k. For odd m
--    this says exactly that leg m has a step, and a is determined by m (oddConsec_eq).

namespace OMA.P285901

open OMA.S_oeis_a285901

/-- The triangular number of `j` is the previous one plus `j`. -/
theorem tri_succ (j : ℕ) (hj : 1 ≤ j) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h : (i + 1) * (i + 1 + 1) = (i + 1) * (i + 1 - 1) + 2 * (i + 1) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Triangular numbers are monotone. -/
theorem tri_mono (a b : ℕ) (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- The staircase height once the triangular number of `j` fits into `k`. -/
theorem stair_eq (k j : ℕ) (hj : 1 ≤ j) (h : j * (j + 1) / 2 ≤ k) :
    dyckStaircase k j = (k - j * (j - 1) / 2) / j := by
  unfold dyckStaircase
  rw [if_neg]
  rintro (h0 | h1)
  · omega
  · omega

theorem stair_zero (k j : ℕ) (h : k < j * (j + 1) / 2) : dyckStaircase k j = 0 := by
  unfold dyckStaircase
  rw [if_pos (Or.inr h)]

theorem stair_zero' (k : ℕ) : dyckStaircase k 0 = 0 := by
  unfold dyckStaircase
  rw [if_pos (Or.inl rfl)]

/-- The staircase height of the previous row, in the same range. -/
theorem stair_pred (k j : ℕ) (hj : 1 ≤ j) (h : j * (j + 1) / 2 ≤ k) :
    dyckStaircase (k - 1) j = (k - j * (j - 1) / 2 - 1) / j := by
  have ht := tri_succ j hj
  by_cases hk : k - 1 < j * (j + 1) / 2
  · rw [stair_zero _ _ hk]
    symm
    apply Nat.div_eq_of_lt
    omega
  · rw [stair_eq _ _ hj (by omega)]
    congr 1
    omega

/-- Two consecutive floors differ by one exactly at a multiple. -/
theorem div_succ_sub (x j : ℕ) (hx : 1 ≤ x) :
    ((x / j : ℕ) : ℤ) - (((x - 1) / j : ℕ) : ℤ) = if j ∣ x then 1 else 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_div]
  split_ifs <;> simp

/-- The step increment is an indicator. -/
theorem delta_eq (k j : ℕ) :
    dyckDelta k j =
      if (1 ≤ j ∧ j * (j + 1) / 2 ≤ k ∧ j ∣ k - j * (j - 1) / 2) then 1 else 0 := by
  unfold dyckDelta
  by_cases hj : 1 ≤ j
  · by_cases ht : j * (j + 1) / 2 ≤ k
    · rw [stair_eq k j hj ht, stair_pred k j hj ht]
      have htri := tri_succ j hj
      rw [div_succ_sub _ _ (by omega)]
      by_cases hd : j ∣ k - j * (j - 1) / 2
      · rw [if_pos hd, if_pos ⟨hj, ht, hd⟩]
      · rw [if_neg hd, if_neg (fun h => hd h.2.2)]
    · have h1 : k < j * (j + 1) / 2 := by omega
      have h2 : k - 1 < j * (j + 1) / 2 := by omega
      rw [stair_zero _ _ h1, stair_zero _ _ h2, if_neg (fun h => ht h.2.1)]
      simp
  · have h0 : j = 0 := by omega
    subst h0
    rw [stair_zero', stair_zero', if_neg (fun h => hj h.1)]
    simp

/-- The condition under which leg `j` of row `k` has a step. -/
def Up (k j : ℕ) : Prop := 1 ≤ j ∧ j * (j + 1) / 2 ≤ k ∧ j ∣ k - j * (j - 1) / 2

theorem delta_cases (k j : ℕ) : dyckDelta k j = 0 ∨ dyckDelta k j = 1 := by
  rw [delta_eq]
  split_ifs
  · right; rfl
  · left; rfl

theorem delta_one_iff (k j : ℕ) : dyckDelta k j = 1 ↔ Up k j := by
  rw [delta_eq]
  unfold Up
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by norm_num), fun h2 => absurd h2 h⟩

/-- A leg whose triangular number fits into `k` lies inside the row. -/
theorem le_rowLen (k j : ℕ) (h : j * (j + 1) / 2 ≤ k) : j ≤ rowLen k := by
  unfold rowLen
  have h2 : j * (j + 1) ≤ 2 * k := by
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self j
    omega
  have h3 : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  have h4 : 2 * j + 1 ≤ Nat.sqrt (8 * k + 1) := Nat.le_sqrt.mpr (by omega)
  omega

theorem width_zero (k : ℕ) : srsWidth k 0 = 0 := by
  simp [srsWidth]

theorem width_succ (k j : ℕ) :
    srsWidth k (j + 1) = srsWidth k j + (-1) ^ j * dyckDelta k (j + 1) := by
  unfold srsWidth
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

/-- The width goes up by at most one from one leg to the next. -/
theorem width_step_le (k l : ℕ) (hl : 1 ≤ l) : srsWidth k l ≤ srsWidth k (l - 1) + 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  rw [width_succ, Nat.add_sub_cancel]
  rcases delta_cases k (i + 1) with h0 | h1
  · rw [h0]; simp
  · rw [h1]
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> norm_num

/-- The width goes up by one exactly at an odd leg with a step. -/
theorem width_up_iff (k l : ℕ) (hl : 1 ≤ l) :
    srsWidth k l = srsWidth k (l - 1) + 1 ↔ (Odd l ∧ dyckDelta k l = 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  rw [width_succ, Nat.add_sub_cancel]
  rcases delta_cases k (i + 1) with h0 | h1
  · rw [h0]; simp
  · rw [h1]
    rcases Nat.even_or_odd i with he | ho
    · have hodd : Odd (i + 1) := by
        rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
      rw [he.neg_one_pow]
      simp [hodd]
    · have hnodd : ¬ Odd (i + 1) := by
        rw [Nat.odd_iff]; rw [Nat.odd_iff] at ho; omega
      rw [ho.neg_one_pow]
      simp [hnodd]

theorem width_le_max (k l : ℕ) (hl : l ∈ Finset.Icc 1 (rowLen k)) :
    srsWidth k l ≤ (maxWidth k : ℤ) := by
  have h1 : (srsWidth k l).toNat ≤ maxWidth k :=
    Finset.le_sup (f := fun j => (srsWidth k j).toNat) hl
  have h2 := Int.self_le_toNat (srsWidth k l)
  omega

/-- The width is the number of odd steps minus the number of even steps. -/
theorem width_eq_cards (k j : ℕ) :
    srsWidth k j =
      (((Finset.Icc 1 j).filter fun i => Odd i ∧ dyckDelta k i = 1).card : ℤ) -
      (((Finset.Icc 1 j).filter fun i => Even i ∧ dyckDelta k i = 1).card : ℤ) := by
  unfold srsWidth
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rcases delta_cases k i with h0 | h1
  · simp [h0]
  · rcases Nat.even_or_odd i with he | ho
    · have hodd : Odd (i - 1) := by
        rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
      have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr he
      simp [h1, he, hno, hodd.neg_one_pow]
    · have hev : Even (i - 1) := by
        rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
      have hne : ¬ Even i := Nat.not_even_iff_odd.mpr ho
      simp [h1, ho, hne, hev.neg_one_pow]

/-- A step at leg `j` gives a factorization of `2 * k`. -/
theorem up_two_mul (k j : ℕ) (hu : Up k j) : ∃ q, 2 * k = j * (2 * q + (j - 1)) := by
  obtain ⟨hj, ht, q, hq⟩ := hu
  refine ⟨q, ?_⟩
  have htri := tri_succ j hj
  have hev : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
    obtain ⟨r, hr⟩ := Nat.even_mul_pred_self j
    omega
  have hk : k = j * q + j * (j - 1) / 2 := by omega
  calc 2 * k = 2 * (j * q) + 2 * (j * (j - 1) / 2) := by rw [hk]; ring
    _ = j * (2 * q + (j - 1)) := by rw [hev]; ring

/-- An odd divisor of `k` whose triangular number is at most `k` gives a step. -/
theorem up_of_odd (k o : ℕ) (ho : Odd o) (ht : o * (o + 1) / 2 ≤ k) (hd : o ∣ k) : Up k o := by
  have ho1 : 1 ≤ o := ho.pos
  refine ⟨ho1, ht, ?_⟩
  have h2 : 2 ∣ o - 1 := by
    rw [Nat.odd_iff] at ho; omega
  have hc : o * (o - 1) / 2 = o * ((o - 1) / 2) := Nat.mul_div_assoc o h2
  rw [hc]
  exact Nat.dvd_sub hd (Dvd.intro _ rfl)

/-- The odd part of a number. -/
def oddPart (e : ℕ) : ℕ := e / 2 ^ e.factorization 2

theorem oddPart_mul (e : ℕ) : 2 ^ e.factorization 2 * oddPart e = e :=
  Nat.ordProj_mul_ordCompl_eq_self e 2

theorem oddPart_odd (e : ℕ) (he : e ≠ 0) : Odd (oddPart e) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two he

theorem oddPart_dvd (e : ℕ) : oddPart e ∣ e := Nat.ordCompl_dvd e 2

theorem oddPart_le (e : ℕ) : oddPart e ≤ e := Nat.div_le_self _ _

/-- Multiplying by an odd number does not change the exponent of two. -/
theorem fact_two_mul_odd (e d : ℕ) (he : e ≠ 0) (hd : Odd d) :
    (e * d).factorization 2 = e.factorization 2 := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  have h2 : ¬ 2 ∣ d := by
    rw [Nat.odd_iff] at hd; omega
  rw [Nat.factorization_mul he hd0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, add_zero]

/-- Sending an even step to its odd part is an injection into the odd steps. -/
theorem evens_le_odds (k j : ℕ) :
    ((Finset.Icc 1 j).filter fun i => Even i ∧ dyckDelta k i = 1).card ≤
      ((Finset.Icc 1 j).filter fun i => Odd i ∧ dyckDelta k i = 1).card := by
  apply Finset.card_le_card_of_injOn oddPart
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at he ⊢
    obtain ⟨⟨he1, he2⟩, hev, hdel⟩ := he
    rw [delta_one_iff] at hdel ⊢
    have he0 : e ≠ 0 := by omega
    have hodd := oddPart_odd e he0
    have hle := oddPart_le e
    obtain ⟨q, hq⟩ := up_two_mul k e hdel
    have hdvd : oddPart e ∣ 2 * k := by
      rw [hq]
      exact Dvd.dvd.mul_right (oddPart_dvd e) _
    have hdvdk : oddPart e ∣ k :=
      Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hodd) hdvd
    have ht : oddPart e * (oddPart e + 1) / 2 ≤ k := le_trans (tri_mono _ _ hle) hdel.2.1
    exact ⟨⟨hodd.pos, by omega⟩, hodd, up_of_odd k _ hodd ht hdvdk⟩
  · intro e1 h1 e2 h2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    obtain ⟨⟨ha1, ha2⟩, hev1, hdel1⟩ := h1
    obtain ⟨⟨hb1, hb2⟩, hev2, hdel2⟩ := h2
    rw [delta_one_iff] at hdel1 hdel2
    obtain ⟨q1, hq1⟩ := up_two_mul k e1 hdel1
    obtain ⟨q2, hq2⟩ := up_two_mul k e2 hdel2
    have hd1 : Odd (2 * q1 + (e1 - 1)) := by
      rw [Nat.odd_iff]; rw [Nat.even_iff] at hev1; omega
    have hd2 : Odd (2 * q2 + (e2 - 1)) := by
      rw [Nat.odd_iff]; rw [Nat.even_iff] at hev2; omega
    have hv1 := fact_two_mul_odd e1 _ (by omega) hd1
    have hv2 := fact_two_mul_odd e2 _ (by omega) hd2
    rw [← hq1] at hv1
    rw [← hq2] at hv2
    have hv : e1.factorization 2 = e2.factorization 2 := by rw [← hv1, ← hv2]
    calc e1 = 2 ^ e1.factorization 2 * oddPart e1 := (oddPart_mul e1).symm
      _ = 2 ^ e2.factorization 2 * oddPart e2 := by rw [hv, heq]
      _ = e2 := oddPart_mul e2

/-- Widths are never negative. -/
theorem width_nonneg (k j : ℕ) : 0 ≤ srsWidth k j := by
  rw [width_eq_cards]
  have h := evens_le_odds k j
  omega

/-- In one layer, a maximal interval is determined by its left end, and every start of a run
is the left end of exactly one maximal interval. This holds for any width function. -/
theorem layer_card (w : ℕ → ℤ) (R : ℕ) (h : ℤ) :
    ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ (∀ j ∈ Finset.Icc p.1 p.2, h ≤ w j) ∧
      (p.1 = 1 ∨ w (p.1 - 1) < h) ∧ (p.2 = R ∨ w (p.2 + 1) < h)).card =
    ((Finset.Icc 1 R).filter fun l => h ≤ w l ∧ (l = 1 ∨ w (l - 1) < h)).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7, h8⟩ := hp
    exact ⟨⟨h1, h2⟩, h6 p.1 ⟨le_refl _, h5⟩, h7⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    obtain ⟨⟨⟨hp1, hp2⟩, hp3, hp4⟩, hp5, hp6, hp7, hp8⟩ := hp
    obtain ⟨⟨⟨hq1, hq2⟩, hq3, hq4⟩, hq5, hq6, hq7, hq8⟩ := hq
    have hpq' : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
      · exfalso
        rcases hp8 with hR | hlt'
        · omega
        · have := hq6 (p.2 + 1) ⟨by omega, by omega⟩
          omega
      · exact heq
      · exfalso
        rcases hq8 with hR | hlt'
        · omega
        · have := hp6 (q.2 + 1) ⟨by omega, by omega⟩
          omega
    exact Prod.ext hpq' h2
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨hl1, hl2⟩, hl3, hl4⟩ := hl
    by_cases hex : ∃ r', l < r' ∧ r' ≤ R ∧ w r' < h
    · have hs := Nat.find_spec hex
      have hm : ∀ m, m < Nat.find hex → ¬ (l < m ∧ m ≤ R ∧ w m < h) :=
        fun m hm => Nat.find_min hex hm
      refine ⟨(l, Nat.find hex - 1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨hl1, hl2⟩, by omega, by omega⟩, by omega, ?_, hl4, Or.inr ?_⟩
      · intro j hj
        by_cases hjl : j = l
        · rw [hjl]; exact hl3
        · have hmj := hm j (by omega)
          by_contra hcon
          exact hmj ⟨by omega, by omega, not_le.mp hcon⟩
      · have hr : Nat.find hex - 1 + 1 = Nat.find hex := by omega
        rw [hr]; exact hs.2.2
    · refine ⟨(l, R), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨hl1, hl2⟩, by omega, le_refl _⟩, hl2, ?_, hl4, Or.inl trivial⟩
      intro j hj
      by_cases hjl : j = l
      · rw [hjl]; exact hl3
      · by_contra hcon
        exact hex ⟨j, by omega, hj.2, not_le.mp hcon⟩

/-- Double counting: summing the run starts over all layers counts the up-steps. -/
theorem starts_count (w : ℕ → ℤ) (R M : ℕ)
    (hnn : ∀ l, 0 ≤ w l) (hM : ∀ l ∈ Finset.Icc 1 R, w l ≤ (M : ℤ))
    (hstep : ∀ l, 1 ≤ l → w l ≤ w (l - 1) + 1) :
    ∑ h ∈ Finset.Icc 1 M,
        ((Finset.Icc 1 R).filter fun l => (h : ℤ) ≤ w l ∧ w (l - 1) < (h : ℤ)).card =
      ((Finset.Icc 1 R).filter fun l => w l = w (l - 1) + 1).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [← Finset.card_filter]
  have h1 := hnn (l - 1)
  have h2 := hM l hl
  have h3 := hstep l hl1
  by_cases hup : w l = w (l - 1) + 1
  · rw [if_pos hup, Finset.card_eq_one]
    refine ⟨(w l).toNat, ?_⟩
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h4, h5⟩
      omega
    · intro hh
      subst hh
      omega
  · rw [if_neg hup, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro h _
    omega

/-- The octant subparts of row `k` are counted by the odd steps of the row. -/
theorem octant_eq (k : ℕ) :
    octantSubparts k =
      ((Finset.Icc 1 (rowLen k)).filter fun l => Odd l ∧ dyckDelta k l = 1).card := by
  unfold octantSubparts
  have h1 : ∀ h ∈ Finset.Icc 1 (maxWidth k), layerSubparts k h =
      ((Finset.Icc 1 (rowLen k)).filter fun l =>
        (h : ℤ) ≤ srsWidth k l ∧ srsWidth k (l - 1) < (h : ℤ)).card := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    unfold layerSubparts
    rw [layer_card (srsWidth k) (rowLen k) (h : ℤ)]
    congr 1
    apply Finset.filter_congr
    intro l hl
    constructor
    · rintro ⟨h3, h4 | h4⟩
      · subst h4
        refine ⟨h3, ?_⟩
        rw [Nat.sub_self, width_zero]
        omega
      · exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨h3, Or.inr h4⟩
  rw [Finset.sum_congr rfl h1]
  rw [starts_count (srsWidth k) (rowLen k) (maxWidth k) (fun l => width_nonneg k l)
    (fun l hl => width_le_max k l hl) (fun l hl => width_step_le k l hl)]
  congr 1
  apply Finset.filter_congr
  intro l hl
  exact width_up_iff k l (Finset.mem_Icc.mp hl).1

/-- The sum of `m` consecutive numbers starting at `a`. -/
theorem sum_consec (a m : ℕ) :
    (Finset.range m).sum (fun i => a + i) = m * a + m * (m - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_range_id]

/-- The partitions of `k` into an odd number of consecutive parts are counted by the odd
steps of row `k`. -/
theorem oddConsec_eq (k : ℕ) :
    oddConsecPartitions k =
      ((Finset.Icc 1 (rowLen k)).filter fun m => Odd m ∧ dyckDelta k m = 1).card := by
  unfold oddConsecPartitions
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, sum_consec] at hp ⊢
    obtain ⟨⟨⟨ha1, ha2⟩, hm1, hm2⟩, hodd, hsum⟩ := hp
    have htri := tri_succ p.2 hm1
    have hmul : p.2 ≤ p.2 * p.1 := Nat.le_mul_of_pos_right _ ha1
    have ht : p.2 * (p.2 + 1) / 2 ≤ k := by omega
    refine ⟨⟨hm1, le_rowLen k p.2 ht⟩, hodd, ?_⟩
    rw [delta_one_iff]
    refine ⟨hm1, ht, p.1, ?_⟩
    omega
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, sum_consec] at hp hq
    obtain ⟨⟨⟨ha1, ha2⟩, hm1, hm2⟩, hodd, hsum⟩ := hp
    obtain ⟨⟨⟨hb1, hb2⟩, hn1, hn2⟩, hodd', hsum'⟩ := hq
    have hpq' : p.2 = q.2 := hpq
    rw [← hpq'] at hsum'
    have h1 : p.2 * p.1 = p.2 * q.1 := by omega
    have h2 : p.1 = q.1 := Nat.eq_of_mul_eq_mul_left hm1 h1
    exact Prod.ext h2 hpq'
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hm2⟩, hodd, hdel⟩ := hm
    rw [delta_one_iff] at hdel
    obtain ⟨_, ht, a, ha⟩ := hdel
    have htri := tri_succ m hm1
    refine ⟨(a, m), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, sum_consec]
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · subst h0
        rw [Nat.mul_zero] at ha
        omega
      · exact hpos
    have hmle : m ≤ m * a := Nat.le_mul_of_pos_right _ ha1
    have hale : a ≤ m * a := Nat.le_mul_of_pos_left _ hm1
    exact ⟨⟨⟨ha1, by omega⟩, hm1, by omega⟩, hodd, by omega⟩

/-- For every row the two counts agree. -/
theorem per_k (k : ℕ) : oddConsecPartitions k = octantSubparts k := by
  rw [oddConsec_eq k, octant_eq k]

end OMA.P285901

theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  unfold OMA.S_oeis_a285901.a285901
  apply Finset.sum_congr rfl
  intro k _
  exact OMA.P285901.per_k k
