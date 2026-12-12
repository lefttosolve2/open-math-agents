import FormalConjectures.ErdosProblems.«1186»

/-! Shorter proof of Erdős Problem 1186 (van der Waerden). -/

open Combinatorics Finset Filter Erdos1186

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.van_der_waerden := by
  classical
  intro k hk
  obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
  let M := Fintype.card ι
  have hM (c : ℕ → Bool) (A D : ℕ) :
      ∃ b s, 1 ≤ s ∧ s ≤ M ∧ b + s * (k - 1) ≤ M * (k - 1) ∧
        ∀ i < k, c (A + D * (b + s * i)) = c (A + D * b) := by
    obtain ⟨l, col, hl⟩ := hι fun v => c (A + D * ∑ i, (v i : ℕ))
    let s := (univ.filter fun i => l.idxFun i = none).card
    let b := ∑ i, (l ⟨0, by omega⟩ i : ℕ)
    have hsum (x : Fin k) : ∑ i, (l x i : ℕ) = b + s * x := by
      have he (i : ι) : (l x i : ℕ) = (l ⟨0, by omega⟩ i : ℕ) + if l.idxFun i = none then (x : ℕ) else 0 := by
        cases h : l.idxFun i <;> simp [h]
      simp only [he, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]; rfl
    refine ⟨b, s, card_pos.mpr ⟨l.proper.choose, mem_filter.mpr ⟨mem_univ _, l.proper.choose_spec⟩⟩,
      card_le_univ _, ?_, fun i hi => by
        simpa only [hsum ⟨i, hi⟩, hsum ⟨0, by omega⟩, mul_zero, add_zero] using
          (hl ⟨i, hi⟩).trans (hl ⟨0, by omega⟩).symm⟩
    exact hsum ⟨k - 1, by omega⟩ ▸
      (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (l ⟨k - 1, by omega⟩ i).2).trans_eq (by simp [M])
  set B := M * (k - 1)
  set K := (B + 1) * (M + 1)
  have hmin (n : ℕ) : ∃ c, monoCount k n c = minMonoCount k n :=
    Nat.sInf_mem (s := {m | ∃ c, monoCount k n c = m}) ⟨_, fun _ => true, rfl⟩
  refine lt_of_lt_of_le (show (0 : ℝ) < 1 / (4 * ((B : ℝ) + 1) ^ 2 * K) by positivity)
    (le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.mpr <|
      Eventually.of_forall fun n => by
        obtain ⟨c, hc⟩ := hmin n
        refine div_le_one_of_le₀ ?_ (by positivity)
        rw [sq]
        exact_mod_cast (show minMonoCount k n ≤ n * n by
          rw [← hc, monoCount]; exact (card_filter_le _ _).trans_eq (by simp))⟩)
      (eventually_atTop.mpr ⟨2 * (B + 1), fun n hn => ?_⟩))
  obtain ⟨c, hc⟩ := hmin n
  set q := n / (B + 1)
  choose bf sf h1 h2 h3 h4 using hM c
  let F : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    ((p.1 + p.2 * bf p.1 p.2, p.2 * sf p.1 p.2), (bf p.1 p.2, sf p.1 p.2))
  let T := (Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1
  have hcard : q * q ≤ minMonoCount k n * K := by
    have h := card_le_card_of_injOn (s := Icc 1 q ×ˢ Icc 1 q)
      (t := T ×ˢ (range (B + 1) ×ˢ range (M + 1))) F ?_ ?_
    · simpa [T, K, Nat.card_Icc, ← hc, monoCount] using h
    · rintro ⟨A, D⟩ hp
      simp only [mem_coe, mem_product, mem_Icc, mem_filter, mem_range, F, T] at hp ⊢
      have := h1 A D; have := h2 A D; have := h3 A D
      have : q * (B + 1) ≤ n := Nat.div_mul_le_self n (B + 1)
      have := Nat.mul_le_mul hp.2.2 (h3 A D)
      have := Nat.mul_pos hp.2.1 (h1 A D)
      have : D * sf A D ≤ (k - 1) * (D * sf A D) := Nat.le_mul_of_pos_left _ (by omega)
      have htot : A + D * bf A D + (k - 1) * (D * sf A D) ≤ n := by nlinarith
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, htot, fun i hi => ?_⟩,
        by omega, by omega⟩
      convert h4 A D i hi using 2; ring
    · rintro ⟨A, D⟩ _ ⟨A', D'⟩ _ hF
      simp only [F, Prod.mk.injEq] at hF
      obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
      have hD : D = D' := Nat.eq_of_mul_eq_mul_right (h1 A D) (hF4 ▸ hF2)
      subst hD
      rw [hF3] at hF1
      exact Prod.ext (by omega) rfl
  have hnat : n ^ 2 ≤ 4 * (B + 1) ^ 2 * K * minMonoCount k n := by
    have : n < (B + 1) * (q + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos B)
    have : 1 ≤ q := Nat.div_pos (by omega) (Nat.succ_pos B)
    have : n ≤ 2 * (B + 1) * q := by nlinarith
    nlinarith
  have hreal : (n : ℝ) ^ 2 ≤ 4 * ((B : ℝ) + 1) ^ 2 * K * minMonoCount k n := by exact_mod_cast hnat
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith
