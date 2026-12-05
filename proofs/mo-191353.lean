import OMAStatements.S_mo_191353

namespace OMA.S_mo_191353

noncomputable def lawD (p : ℕ → ℝ) : List Bool → ℝ
  | [] => 1
  | [_] => 1/2
  | b :: a :: w => lawD p (a :: w) * (if b = a then 1 - p w.length else p w.length)

lemma lawD_nonneg (p : ℕ → ℝ) (hp : ∀ n, 1/2 ≤ p n ∧ p n ≤ 1) :
    ∀ w, 0 ≤ lawD p w
  | [] => by simp [lawD]
  | [_] => by simp [lawD]
  | b :: a :: w => by
    have ih := lawD_nonneg p hp (a :: w)
    have h1 := hp w.length
    simp only [lawD]
    apply mul_nonneg ih
    split_ifs <;> linarith

lemma lawD_marg (p : ℕ → ℝ) : ∀ w, lawD p (true :: w) + lawD p (false :: w) = lawD p w
  | [] => by simp [lawD]; norm_num
  | a :: w => by
    cases a <;> simp [lawD] <;> ring

lemma lawD_one : ∀ w, lawD (fun _ => 1) w ≠ 0 ↔ w.IsChain (· ≠ ·)
  | [] => by simp [lawD]
  | [_] => by simp [lawD]
  | b :: a :: w => by
    have ih := lawD_one (a :: w)
    rw [List.isChain_cons_cons, ← ih]
    simp only [lawD]
    by_cases h : b = a <;> simp [h]

lemma lawD_half : ∀ w, lawD (fun _ => 1/2) w = (1/2)^w.length
  | [] => by simp [lawD]
  | [_] => by simp [lawD]
  | b :: a :: w => by
    have ih := lawD_half (a :: w)
    simp only [lawD, ih, List.length_cons]
    split_ifs <;> ring

end OMA.S_mo_191353

open OMA.S_mo_191353 in
theorem OMA.solution : type_of% @OMA.S_mo_191353.main := by
  refine ⟨lawD, fun p => ⟨by simp [lawD], fun b => by simp [lawD]⟩,
    fun p b a w => by simp [lawD],
    fun p w hp => ⟨lawD_nonneg p hp w, lawD_marg p w⟩, lawD_one, lawD_half,
    fun n => 1/2 + 1/(2*((n:ℝ)+1)), by norm_num, ?_, ?_, ?_⟩
  · intro n
    constructor
    · have : (0:ℝ) < 1/(2*((n:ℝ)+1)) := by positivity
      linarith
    · have : (1:ℝ) ≤ (n:ℝ)+1 := by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith
      have : 1/(2*((n:ℝ)+1)) ≤ 1/2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
  · intro m n h
    have : (m:ℝ) < n := by exact_mod_cast h
    have : 1/(2*((n:ℝ)+1)) < 1/(2*((m:ℝ)+1)) := by
      apply one_div_lt_one_div_of_lt <;> first | positivity | nlinarith
    simp only
    linarith
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2)
    have h2 := h.const_add (1/2)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr (fun n => ?_)
    field_simp
