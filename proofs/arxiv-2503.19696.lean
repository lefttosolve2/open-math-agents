import OMAStatements.S_arxiv_2503_19696

open scoped goldenRatio symmDiff
open OMA.S_arxiv_2503_19696

private noncomputable def upper (n : ℤ) : ℤ := beattySeq (φ ^ 2) n

private theorem upper_eq (n : ℤ) : upper n = lower n + n := by
  simp only [upper, lower, beattySeq, Real.goldenRatio_sq, mul_add, mul_one, Int.floor_add_intCast]

private theorem lower_strictMono : StrictMono lower := by
  intro a b hab
  have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  have hm := mul_le_mul_of_nonneg_right h Real.goldenRatio_pos.le
  have hn := Int.floor_mono (show (a : ℝ) * φ + 1 ≤ (b : ℝ) * φ by
    linarith [Real.one_lt_goldenRatio])
  rw [Int.floor_add_one] at hn
  change lower a + 1 ≤ lower b at hn
  omega

private theorem lower_pos (n : ℤ) (hn : 0 < n) : 0 < lower n := by
  simpa [lower, beattySeq] using lower_strictMono hn

private theorem wythoff_partition :
    {z : ℤ | ∃ n : ℤ, 0 < n ∧ lower n = z} ∆
      {z : ℤ | ∃ n : ℤ, 0 < n ∧ upper n = z} = {z : ℤ | 0 < z} := by
  apply Irrational.beattySeq_symmDiff_beattySeq_pos _ Real.goldenRatio_irrational
  apply (Real.holderConjugate_iff_eq_conjExponent Real.one_lt_goldenRatio).mpr
  apply (eq_div_iff (sub_ne_zero.mpr Real.one_lt_goldenRatio.ne')).mpr
  calc
    φ ^ 2 * (φ - 1) = (φ + 1) * (φ - 1) := by rw [Real.goldenRatio_sq]
    _ = φ ^ 2 - 1 := by ring
    _ = φ := by rw [Real.goldenRatio_sq]; ring

private theorem lower_compositions (n : ℤ) (hn : 0 < n) :
    lower (lower n) = lower n + n - 1 ∧ lower (upper n) = 2 * lower n + n := by
  have hirr : Irrational ((n : ℝ) * φ) :=
    irrational_intCast_mul_iff.mpr ⟨hn.ne', Real.goldenRatio_irrational⟩
  let δ := (n : ℝ) * φ - (lower n : ℝ)
  have hδ₀ : 0 < δ := by
    apply sub_pos.mpr
    exact lt_of_le_of_ne (Int.floor_le _) (hirr.ne_int (lower n)).symm
  have hδ₁ : δ < 1 := by
    exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hlow : (lower n : ℝ) * φ = (lower n : ℝ) + n - δ * (φ - 1) := by
    dsimp [δ]
    linear_combination (n : ℝ) * Real.goldenRatio_sq
  have hupp : (upper n : ℝ) * φ = 2 * (lower n : ℝ) + n + δ * (2 - φ) := by
    rw [upper_eq, Int.cast_add, add_mul, hlow]
    dsimp [δ]
    ring
  have h₁ := mul_pos hδ₀ (sub_pos.mpr Real.one_lt_goldenRatio)
  have h₂ : δ * (φ - 1) < 1 := by
    calc
      _ ≤ 1 * (φ - 1) := mul_le_mul_of_nonneg_right hδ₁.le (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
      _ < 1 := by linarith [Real.goldenRatio_lt_two]
  have h₃ := mul_pos hδ₀ (sub_pos.mpr Real.goldenRatio_lt_two)
  have h₄ : δ * (2 - φ) < 1 := by
    calc
      _ ≤ 1 * (2 - φ) := mul_le_mul_of_nonneg_right hδ₁.le (sub_nonneg.mpr Real.goldenRatio_lt_two.le)
      _ < 1 := by linarith [Real.one_lt_goldenRatio]
  constructor
  · change ⌊(lower n : ℝ) * φ⌋ = _
    rw [Int.floor_eq_iff, hlow]
    push_cast
    constructor <;> linarith
  · change ⌊(upper n : ℝ) * φ⌋ = _
    rw [Int.floor_eq_iff, hupp]
    push_cast
    constructor <;> linarith

private theorem term_strictMono (i : ℕ) (j : ℤ) : StrictMono (term i j) := by
  intro a b hab
  have h₁ : 0 < (Nat.fib (i + 1) : ℤ) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos i)
  have h₂ : 0 ≤ (Nat.fib i : ℤ) := by positivity
  unfold term
  exact sub_lt_sub_right
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lower_strictMono hab) h₁)
      (mul_le_mul_of_nonneg_left hab.le h₂)) j

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19696.main := by
  intro i j
  have left_term (n : ℤ) (hn : 0 < n) :
      term (i + 1) ((Nat.fib (i + 1) : ℤ) + j) n = term i j (lower n) := by
    unfold term
    rw [(lower_compositions n hn).1, Nat.fib_add_two (n := i)]
    push_cast
    ring
  have right_term (n : ℤ) (hn : 0 < n) :
      term (i + 2) j n = term i j (upper n) := by
    unfold term
    rw [(lower_compositions n hn).2, upper_eq, Nat.fib_add_two (n := i + 1),
      Nat.fib_add_two (n := i)]
    push_cast
    ring
  have hsplit (n : ℤ) (hn : 0 < n) :
      n ∈ ({z : ℤ | ∃ a : ℤ, 0 < a ∧ lower a = z} ∆
        {z : ℤ | ∃ b : ℤ, 0 < b ∧ upper b = z}) := by
    rw [wythoff_partition]
    exact hn
  constructor
  · ext z
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases Set.mem_symmDiff.mp (hsplit n hn) with ⟨⟨a, ha, he⟩, _⟩ | ⟨⟨b, hb, he⟩, _⟩
      · exact Or.inl ⟨a, ha, (left_term a ha).trans (congrArg (term i j) he)⟩
      · exact Or.inr ⟨b, hb, (right_term b hb).trans (congrArg (term i j) he)⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨lower n, lower_pos n hn, (left_term n hn).symm⟩
      · exact ⟨upper n, by rw [upper_eq]; have := lower_pos n hn; omega, (right_term n hn).symm⟩
  · rw [Set.disjoint_left]
    rintro z ⟨a, ha, hac⟩ ⟨b, hb, hbc⟩
    rw [left_term a ha] at hac
    rw [right_term b hb] at hbc
    have he := (term_strictMono i j).injective (hac.trans hbc.symm)
    rcases Set.mem_symmDiff.mp (hsplit (lower a) (lower_pos a ha)) with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot ⟨b, hb, he.symm⟩
    · exact hnot ⟨a, ha, rfl⟩
