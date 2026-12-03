import OMAStatements.S_arxiv_2304_08346

namespace OMA.P2304

open Finset

/-- The indices other than `j` and `l`. -/
def R {n : ℕ} (j l : Fin n) : Finset (Fin n) := (univ.erase j).erase l

noncomputable def S {n : ℕ} (k : Fin n → ℝ) (j l : Fin n) : ℝ :=
  ∑ m ∈ R j l, ∑ p ∈ R j l, (k m - k p) ^ 2

theorem mem_R {n : ℕ} {j l m : Fin n} : m ∈ R j l ↔ m ≠ l ∧ m ≠ j := by
  simp [R]

theorem sum_R {n : ℕ} (j l : Fin n) (hjl : j ≠ l) (h : Fin n → ℝ) :
    ∑ m ∈ R j l, h m = ∑ m, h m - h j - h l := by
  rw [R, Finset.sum_erase_eq_sub (by simp [Ne.symm hjl]),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]

theorem S_nonneg {n : ℕ} (k : Fin n → ℝ) (j l : Fin n) : 0 ≤ S k j l := by
  unfold S; positivity

theorem row {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) (x : ℝ) :
    ∑ p, (x - k p) ^ 2 = (n : ℝ) * x ^ 2 + ∑ i, k i ^ 2 := by
  have e : ∀ p, (x - k p) ^ 2 = x ^ 2 + (-2 * x) * k p + k p ^ 2 := fun p => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem S_closed {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) (j l : Fin n) (hjl : j ≠ l) :
    S k j l = (2 * n - 4) * (∑ i, k i ^ 2) - 2 * n * (k j ^ 2 + k l ^ 2)
      + 2 * (k j - k l) ^ 2 := by
  unfold S
  simp_rw [sum_R j l hjl]
  simp only [Finset.sum_sub_distrib]
  have h1 : ∀ x, ∑ m, (k m - x) ^ 2 = (n : ℝ) * x ^ 2 + ∑ i, k i ^ 2 := by
    intro x; rw [← row k hs x]; congr 1; ext m; ring
  simp only [row k hs, h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `4 F = ∑ j, ∑ l, (k j - k l)² S(j,l)`. -/
theorem key {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) :
    ∑ j, ∑ l, (k j - k l) ^ 2 * S k j l =
      4 * (((n : ℝ) ^ 2 - 3 * n + 3) * (∑ i, k i ^ 2) ^ 2 - (n : ℝ) * (n - 1) * ∑ i, k i ^ 4) := by
  set N : ℝ := (n : ℝ)
  set p2 := ∑ i, k i ^ 2
  set p3 := ∑ i, k i ^ 3
  set p4 := ∑ i, k i ^ 4
  have hterm : ∀ j l, (k j - k l) ^ 2 * S k j l =
      (k j - k l) ^ 2 * ((2 * N - 4) * p2 - 2 * N * (k j ^ 2 + k l ^ 2) + 2 * (k j - k l) ^ 2) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl; simp
    · rw [S_closed k hs j l hjl]
  simp_rw [hterm]
  have inner : ∀ x : ℝ, ∑ l, (x - k l) ^ 2 * ((2 * N - 4) * p2 - 2 * N * (x ^ 2 + k l ^ 2)
      + 2 * (x - k l) ^ 2) =
      N * ((2 * N - 4) * p2 * x ^ 2 - (2 * N - 2) * x ^ 4)
        + ((2 * N - 4) * p2 - (4 * N - 12) * x ^ 2) * p2 + (4 * N - 8) * x * p3
        - (2 * N - 2) * p4 := by
    intro x
    have e : ∀ y : ℝ, (x - y) ^ 2 * ((2 * N - 4) * p2 - 2 * N * (x ^ 2 + y ^ 2)
        + 2 * (x - y) ^ 2) =
        ((2 * N - 4) * p2 * x ^ 2 - (2 * N - 2) * x ^ 4)
        + (-2 * (2 * N - 4) * p2 * x + (4 * N - 8) * x ^ 3) * y
        + ((2 * N - 4) * p2 - (4 * N - 12) * x ^ 2) * y ^ 2
        + ((4 * N - 8) * x) * y ^ 3 + (-(2 * N - 2)) * y ^ 4 := by intro y; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [inner]
  have e2 : ∀ x : ℝ, N * ((2 * N - 4) * p2 * x ^ 2 - (2 * N - 2) * x ^ 4)
        + ((2 * N - 4) * p2 - (4 * N - 12) * x ^ 2) * p2 + (4 * N - 8) * x * p3
        - (2 * N - 2) * p4 =
      ((2 * N - 4) * p2 * p2 - (2 * N - 2) * p4) + ((4 * N - 8) * p3) * x
        + (N * (2 * N - 4) * p2 - (4 * N - 12) * p2) * x ^ 2 + (-(N * (2 * N - 2))) * x ^ 4 := by
    intro x; ring
  simp_rw [e2, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OMA.P2304

open Finset OMA.S_arxiv_2304_08346 OMA.P2304 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hs
  rcases Nat.eq_or_lt_of_le hn with h3 | h4
  · subst h3
    have hinv : invariant k = -(6 * ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0)) ^ 2) := by
      simp only [invariant, if_true]
      simp [Fin.sum_univ_three]
      ring
    rw [hinv]
    refine ⟨by nlinarith [sq_nonneg ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0))], ?_⟩
    constructor
    · intro h
      have h0 : (k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0) = 0 := by
        have : ((k 0 - k 1) * (k 1 - k 2) * (k 2 - k 0)) ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h0 | h0
        · refine ⟨2, k 0, ?_⟩
          intro j hj; fin_cases j <;> simp_all <;> linarith
        · refine ⟨0, k 1, ?_⟩
          intro j hj; fin_cases j <;> simp_all <;> linarith
      · refine ⟨1, k 0, ?_⟩
        intro j hj; fin_cases j <;> simp_all <;> linarith
    · rintro ⟨i, c, hc⟩
      fin_cases i
      · have := hc 1 (by decide); have := hc 2 (by decide); simp_all
      · have := hc 0 (by decide); have := hc 2 (by decide); simp_all
      · have := hc 0 (by decide); have := hc 1 (by decide); simp_all
  · have hn4 : 4 ≤ n := h4
    have hne : n ≠ 3 := by omega
    set N : ℝ := (n : ℝ) with hN
    have hN4 : (4 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn4
    set F := ((n : ℝ) ^ 2 - 3 * n + 3) * (∑ i, k i ^ 2) ^ 2 - (n : ℝ) * (n - 1) * ∑ i, k i ^ 4
      with hF
    have hpos : 0 < N * (N - 1) := by nlinarith
    have hinv : invariant k = -F / (N * (N - 1)) := by
      simp only [invariant, if_neg hne]
      rw [hF, hN]
      have h1 : (n : ℝ) - 1 ≠ 0 := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      have h2 : (n : ℝ) ≠ 0 := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      field_simp
      ring
    have hkey := key k hs
    have hsum_nonneg : 0 ≤ ∑ j, ∑ l, (k j - k l) ^ 2 * S k j l := by
      apply Finset.sum_nonneg; intro j _; apply Finset.sum_nonneg; intro l _
      exact mul_nonneg (sq_nonneg _) (S_nonneg k j l)
    have hF0 : 0 ≤ F := by rw [hF]; linarith
    rw [hinv]
    refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le, ?_⟩
    have hiff : -F / (N * (N - 1)) = 0 ↔
        ∀ j l, (k j - k l) ^ 2 * S k j l = 0 := by
      rw [div_eq_zero_iff, neg_eq_zero, or_iff_left hpos.ne']
      constructor
      · intro h0 j l
        have hz : ∑ j, ∑ l, (k j - k l) ^ 2 * S k j l = 0 := by rw [hkey, ← hF, h0]; ring
        rw [Finset.sum_eq_zero_iff_of_nonneg] at hz
        · have hz2 := hz j (Finset.mem_univ _)
          rw [Finset.sum_eq_zero_iff_of_nonneg] at hz2
          · exact hz2 l (Finset.mem_univ _)
          · intro l _; exact mul_nonneg (sq_nonneg _) (S_nonneg k j l)
        · intro j _; apply Finset.sum_nonneg; intro l _
          exact mul_nonneg (sq_nonneg _) (S_nonneg k j l)
      · intro h0
        have : ∑ j, ∑ l, (k j - k l) ^ 2 * S k j l = 0 := by
          simp [h0]
        rw [hF]; linarith
    rw [hiff]
    -- S = 0 forces equality on R
    have hSzero : ∀ j l, S k j l = 0 → ∀ m ∈ R j l, ∀ p ∈ R j l, k m = k p := by
      intro j l h m hm p hp
      unfold S at h
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
        (fun _ _ => sq_nonneg _))] at h
      have h' := h m hm
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h'
      have := h' p hp
      have : k m - k p = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    have hcardR : ∀ j l : Fin n, j ≠ l → 1 < (R j l).card := by
      intro j l hjl
      rw [R, Finset.card_erase_of_mem (by simp [Ne.symm hjl]), Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    constructor
    · intro h0
      by_cases hall : ∀ j l, k j = k l
      · exact ⟨⟨0, by omega⟩, k ⟨0, by omega⟩, fun j _ => hall j _⟩
      push_neg at hall
      obtain ⟨j, l, hjl⟩ := hall
      have hjl' : j ≠ l := fun h => hjl (by rw [h])
      have hS : S k j l = 0 := by
        have := h0 j l
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by nlinarith [sq_nonneg (k j - k l)] : k j - k l = 0) (sub_ne_zero.mpr hjl)
        · exact h
      obtain ⟨m1, hm1, m2, hm2, hm12⟩ := Finset.one_lt_card.mp (hcardR j l hjl')
      have heqR := hSzero j l hS
      set c := k m1
      have hR : ∀ m ∈ R j l, k m = c := fun m hm => heqR m hm m1 hm1
      by_cases hjc : k j = c
      · refine ⟨l, c, fun j' hj' => ?_⟩
        by_cases h : j' = j
        · rw [h]; exact hjc
        · exact hR j' (mem_R.mpr ⟨hj', h⟩)
      by_cases hlc : k l = c
      · refine ⟨j, c, fun j' hj' => ?_⟩
        by_cases h : j' = l
        · rw [h]; exact hlc
        · exact hR j' (mem_R.mpr ⟨h, hj'⟩)
      exfalso
      have hm1' := mem_R.mp hm1
      have hm2' := mem_R.mp hm2
      have hjm1 : j ≠ m1 := fun h => hm1'.2 h.symm
      have hS2 : S k j m1 = 0 := by
        have := h0 j m1
        rcases mul_eq_zero.mp this with h | h
        · exfalso
          have : k j - k m1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
          exact hjc (by linarith)
        · exact h
      have hl : l ∈ R j m1 := mem_R.mpr ⟨fun h => hm1'.1 h.symm, Ne.symm hjl'⟩
      have hm2R : m2 ∈ R j m1 := mem_R.mpr ⟨Ne.symm hm12, hm2'.2⟩
      have := hSzero j m1 hS2 l hl m2 hm2R
      have := hR m2 hm2
      exact hlc (by linarith)
    · rintro ⟨i, c, hc⟩ j l
      by_cases hj : j = i
      · have : S k j l = 0 := by
          unfold S
          apply Finset.sum_eq_zero; intro m hm; apply Finset.sum_eq_zero; intro p hp
          rw [hc m (by rw [← hj]; exact (mem_R.mp hm).2),
            hc p (by rw [← hj]; exact (mem_R.mp hp).2)]
          ring
        rw [this, mul_zero]
      by_cases hl : l = i
      · have : S k j l = 0 := by
          unfold S
          apply Finset.sum_eq_zero; intro m hm; apply Finset.sum_eq_zero; intro p hp
          rw [hc m (by rw [← hl]; exact (mem_R.mp hm).1),
            hc p (by rw [← hl]; exact (mem_R.mp hp).1)]
          ring
        rw [this, mul_zero]
      rw [hc j hj, hc l hl]; ring
