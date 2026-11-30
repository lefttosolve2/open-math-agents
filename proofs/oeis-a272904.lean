import OMAStatements.S_oeis_a272904

open OMA.S_oeis_a272904

namespace OMA.X_oeis_a272904

private theorem fibProdLower (i j : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) :
    Nat.fib (i + j - 2) ≤ Nat.fib i * Nat.fib j := by
  obtain ⟨u, rfl⟩ : ∃ u, i = u + 2 := ⟨i - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, j = v + 1 := ⟨j - 1, by omega⟩
  rw [show u + 2 + (v + 1) - 2 = u + v + 1 by omega, Nat.fib_add,
    Nat.fib_add_two (n := u), add_mul]
  gcongr
  omega

private theorem fibProdUpper (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    Nat.fib i * Nat.fib j ≤ 2 * Nat.fib (i + j - 3) := by
  obtain ⟨v, rfl⟩ : ∃ v, j = v + 2 := ⟨j - 2, by omega⟩
  by_cases h : i = 2
  · subst i
    have := Nat.fib_le_fib_succ (n := v)
    rw [Nat.fib_two, one_mul, show 2 + (v + 2) - 3 = v + 1 by omega, Nat.fib_add_two]
    omega
  obtain ⟨u, rfl⟩ : ∃ u, i = u + 3 := ⟨i - 3, by omega⟩
  rw [show u + 3 + (v + 2) - 3 = u + (v + 1) + 1 by omega, Nat.fib_add u (v + 1),
    show Nat.fib (u + 3) = Nat.fib (u + 1) + (Nat.fib u + Nat.fib (u + 1)) by
      rw [show u + 3 = (u + 1) + 2 by omega, Nat.fib_add_two, Nat.fib_add_two (n := u)]]
  have h := Nat.mul_le_mul_left (Nat.fib u)
    (show Nat.fib (v + 2) ≤ 2 * Nat.fib (v + 1) by
      have := Nat.fib_le_fib_succ (n := v)
      rw [Nat.fib_add_two]
      omega)
  nlinarith

private theorem diagonal (i j m : ℕ) (hij : i ≤ j) (h : i + j = 2 * m) :
    (Nat.fib i * Nat.fib j ≤ Nat.fib m * Nat.fib m) ↔ i = m ∨ Even i := by
  by_cases hi : i = m
  · have hj : j = m := by omega
    simp [hi, hj]
  let d := m - i
  have hd : 0 < d := by dsimp [d]; omega
  have hid : (i : ℤ) + (d : ℤ) = (m : ℤ) := by omega
  have hjd : (i : ℤ) + 2 * (d : ℤ) = (j : ℤ) := by omega
  have he := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (i : ℤ) (d : ℤ)
  rw [hid, hjd] at he
  simp only [Int.fib_natCast, Int.natAbs_natCast] at he
  rcases Nat.even_or_odd i with heven | hodd
  · rw [heven.neg_one_pow] at he
    simp only [hi, false_or, heven, iff_true]
    exact_mod_cast (show (Nat.fib i : ℤ) * Nat.fib j ≤ (Nat.fib m : ℤ) * Nat.fib m by
      nlinarith [sq_nonneg (Nat.fib d : ℤ)])
  · rw [hodd.neg_one_pow] at he
    simp only [hi, false_or, Nat.not_even_iff_odd.mpr hodd, iff_false]
    have hdpos : (0 : ℤ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr hd
    intro hle
    have hle' : (Nat.fib i : ℤ) * Nat.fib j ≤ (Nat.fib m : ℤ) * Nat.fib m := by
      exact_mod_cast hle
    nlinarith

private theorem pairLE (N i j : ℕ) :
    (i, j) ∈ pairsLE N ↔ 2 ≤ i ∧ i ≤ j ∧ Nat.fib i * Nat.fib j ≤ N := by
  simp only [pairsLE, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hi, _⟩, _⟩, hij, h⟩
    exact ⟨hi, hij, h⟩
  · rintro ⟨hi, hij, h⟩
    have h₁ : 1 ≤ Nat.fib i := Nat.fib_pos.mpr (by omega)
    have h₂ : j ≤ N + 1 := by
      have hprod : Nat.fib j ≤ Nat.fib i * Nat.fib j := by
        simpa using Nat.mul_le_mul_right (Nat.fib j) h₁
      have := Nat.le_fib_add_one j
      omega
    exact ⟨⟨⟨hi, hij.trans h₂⟩, ⟨hi.trans hij, h₂⟩⟩, hij, h⟩

private def belowMap (p : Σ _ : ℕ, ℕ) : ℕ × ℕ := (p.1 + 2, p.1 + 2 + p.2)

private def below (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m - 2)).sigma fun i => Finset.range (2 * (m - 2 - i))).image belowMap

private def sameMap (m i : ℕ) : ℕ × ℕ := (2 * (i + 1), 2 * m - 2 * (i + 1))

private def same (m : ℕ) : Finset (ℕ × ℕ) :=
  insert (m, m) ((Finset.range ((m - 1) / 2)).image (sameMap m))

private theorem memBelow (m i j : ℕ) :
    (i, j) ∈ below m ↔ 2 ≤ i ∧ i ≤ j ∧ i + j < 2 * m := by
  simp only [below, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩
    simp only [belowMap, Prod.mk.injEq] at h
    dsimp at hu hv
    omega
  · rintro ⟨hi, hij, hs⟩
    refine ⟨⟨i - 2, j - i⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    simp only [belowMap, Prod.mk.injEq]
    omega

private theorem memSame (m i j : ℕ) (hm : 2 ≤ m) :
    (i, j) ∈ same m ↔ 2 ≤ i ∧ i ≤ j ∧ i + j = 2 * m ∧ (i = m ∨ Even i) := by
  simp only [same, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [hm, two_mul]
    · simp only [sameMap, Prod.mk.injEq] at h
      refine ⟨by omega, by omega, by omega, Or.inr ⟨u + 1, by omega⟩⟩
  · rintro ⟨hi, hij, hs, h | ⟨k, hk⟩⟩
    · exact Or.inl (Prod.ext h (by omega))
    · by_cases h : i = m
      · exact Or.inl (Prod.ext h (by omega))
      · exact Or.inr ⟨k - 1, by omega, Prod.ext (by simp [sameMap]; omega) (by simp [sameMap]; omega)⟩

private theorem belowSum (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 * (n - i))) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]
    ring

private theorem countBelow (m : ℕ) : (below m).card = (m - 2) * (m - 2 + 1) := by
  have hinj : Function.Injective belowMap := by
    rintro ⟨i, j⟩ ⟨u, v⟩ h
    simp only [belowMap, Prod.mk.injEq] at h
    obtain rfl : i = u := by omega
    obtain rfl : j = v := by omega
    rfl
  rw [below, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  simpa only [Finset.card_range] using belowSum (m - 2)

private theorem countSame (m : ℕ) : (same m).card = (m - 1) / 2 + 1 := by
  have hinj : Function.Injective (sameMap m) := by
    intro i j h
    have he := congrArg Prod.fst h
    dsimp [sameMap] at he
    omega
  rw [same, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj,
    Finset.card_range]
  intro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hi
  have hfst := congrArg Prod.fst he
  dsimp [sameMap] at hfst
  omega

private theorem rankDiagonal (m : ℕ) (hm : 2 ≤ m) :
    pos m m = (m - 2) * (m - 2 + 1) + ((m - 1) / 2 + 1) := by
  have hc : Disjoint (below m) (same m) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    have hb := (memBelow m i j).mp h₁
    have hs := (memSame m i j hm).mp h₂
    omega
  have he : pairsLE (Nat.fib m * Nat.fib m) = (below m).disjUnion (same m) hc := by
    ext ⟨i, j⟩
    rw [pairLE, Finset.mem_disjUnion, memBelow, memSame m i j hm]
    have hl : i + j < 2 * m → 2 ≤ i → i ≤ j →
        Nat.fib i * Nat.fib j ≤ Nat.fib m * Nat.fib m := by
      intro h hi hij
      have h₀ : 2 * Nat.fib (2 * m - 4) ≤ Nat.fib (2 * m - 2) := by
        have hmono := Nat.fib_le_fib_succ (n := 2 * m - 4)
        rw [show 2 * m - 2 = (2 * m - 4) + 2 by omega, Nat.fib_add_two]
        omega
      calc
        _ ≤ 2 * Nat.fib (i + j - 3) := fibProdUpper i j hi (hi.trans hij)
        _ ≤ 2 * Nat.fib (2 * m - 4) := Nat.mul_le_mul_left _ (Nat.fib_mono (by omega))
        _ ≤ Nat.fib (2 * m - 2) := h₀
        _ ≤ _ := by
          simpa [two_mul] using fibProdLower m m hm (by omega)
    have hu : 2 * m < i + j → 2 ≤ i → i ≤ j →
        Nat.fib m * Nat.fib m < Nat.fib i * Nat.fib j := by
      intro h hi hij
      have hm₁ : 0 < Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
      calc
        _ < Nat.fib (2 * m - 1) := by
          rw [show 2 * m - 1 = (m - 1) + (m - 1) + 1 by omega, Nat.fib_add,
            show m - 1 + 1 = m by omega]
          nlinarith
        _ ≤ Nat.fib (i + j - 2) := Nat.fib_mono (by omega)
        _ ≤ _ := fibProdLower i j hi (by omega)
    constructor
    · rintro ⟨hi, hij, h⟩
      rcases lt_trichotomy (i + j) (2 * m) with hlt | heq | hgt
      · exact Or.inl ⟨hi, hij, hlt⟩
      · exact Or.inr ⟨hi, hij, heq, (diagonal i j m hij heq).mp h⟩
      · exact ((hu hgt hi hij).not_ge h).elim
    · rintro (⟨hi, hij, h⟩ | ⟨hi, hij, heq, hr⟩)
      · exact ⟨hi, hij, hl h hi hij⟩
      · exact ⟨hi, hij, (diagonal i j m hij heq).mpr hr⟩
  rw [pos, he, Finset.card_disjUnion, countBelow, countSame]

private theorem minRank (m : ℕ) (hm : 2 ≤ m) : col1 (m - 1) = pos m m := by
  have hpos : 1 ≤ pos m m := by
    have h := Finset.card_pos.mpr ⟨(m, m), (pairLE _ _ _).mpr ⟨hm, le_rfl, le_rfl⟩⟩
    exact h
  have hmem : pos m m ∈ {k : ℕ | 1 ≤ k ∧ ∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧
      pos i j = k ∧ i = m - 1 + 1} :=
    ⟨hpos, m, m, hm, le_rfl, rfl, by omega⟩
  unfold col1
  refine le_antisymm (Nat.sInf_le hmem) ?_
  rcases Nat.sInf_mem ⟨_, hmem⟩ with ⟨_, i, j, _, hij, heq, hi⟩
  rw [← heq]
  have hi' : i = m := by omega
  rw [hi'] at hij ⊢
  apply Finset.card_le_card
  rintro ⟨a, b⟩ hx
  obtain ⟨ha, hab, h⟩ := (pairLE _ _ _).mp hx
  exact (pairLE _ _ _).mpr ⟨ha, hab, h.trans (Nat.mul_le_mul_left _ (Nat.fib_mono hij))⟩

private theorem bFormula (n : ℕ) : b n = (n : ℤ) * ((n : ℤ) - 1) + (n / 2 : ℕ) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [b, ih (k + 3) (by omega), ih (k + 1) (by omega), ih k (by omega)]
    push_cast
    ring_nf
    omega

end OMA.X_oeis_a272904

open OMA.X_oeis_a272904

theorem OMA.solution : type_of% @OMA.S_oeis_a272904.main := by
  intro n hn
  have hm : 2 ≤ n + 1 := by omega
  have h := minRank (n + 1) hm
  rw [Nat.add_sub_cancel] at h
  rw [h, rankDiagonal (n + 1) hm, bFormula,
    show n + 1 - 2 = n - 1 by omega, show n - 1 + 1 = n by omega, Nat.add_sub_cancel]
  push_cast [Nat.cast_sub hn]
  ring
