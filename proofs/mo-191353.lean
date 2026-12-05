import OMAStatements.S_mo_191353

namespace OMA.S_mo_191353.Aux

noncomputable def law (p : ℕ → ℝ) : List Bool → ℝ
  | [] => 1
  | [_] => 1/2
  | b :: a :: w => law p (a :: w) * (if b = a then 1 - p w.length else p w.length)

lemma law_nonneg (p : ℕ → ℝ) (hp : ∀ n, 1/2 ≤ p n ∧ p n ≤ 1) : ∀ w, 0 ≤ law p w
  | [] => by simp [law]
  | [_] => by norm_num [law]
  | b :: a :: w => by
    simp only [law]
    have := law_nonneg p hp (a :: w)
    have h := hp w.length
    apply mul_nonneg this
    split_ifs <;> linarith

lemma law_one : ∀ w, law (fun _ => 1) w ≠ 0 ↔ w.IsChain (· ≠ ·)
  | [] => by simp [law]
  | [_] => by norm_num [law]
  | b :: a :: w => by
    rw [List.isChain_cons_cons, ← law_one (a :: w)]
    simp only [law]
    by_cases h : b = a <;> simp [h]

lemma law_half : ∀ w, law (fun _ => 1/2) w = (1/2)^w.length
  | [] => by simp [law]
  | [_] => by norm_num [law]
  | b :: a :: w => by
    simp only [law, law_half (a :: w), List.length_cons]
    split_ifs <;> ring

end OMA.S_mo_191353.Aux

open OMA.S_mo_191353.Aux Filter in
theorem OMA.solution : type_of% @OMA.S_mo_191353.main := by
  refine ⟨law, fun p => ⟨rfl, fun b => rfl⟩, fun p b a w => rfl, ?_, law_one, law_half, ?_⟩
  · intro p w hp
    refine ⟨law_nonneg p hp w, ?_⟩
    cases w with
    | nil => simp [law]; norm_num
    | cons a w =>
      simp only [law]
      cases a <;> simp <;> ring
  · refine ⟨fun n => (1 + 1/((n:ℝ)+1))/2, by norm_num, ?_, ?_, ?_⟩
    · intro n
      have h0 : (0:ℝ) < (n:ℝ)+1 := by positivity
      have h1 : 1/((n:ℝ)+1) ≤ 1 := by
        rw [div_le_one h0]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h2 : 0 ≤ 1/((n:ℝ)+1) := by positivity
      constructor <;> linarith
    · intro m n hmn
      have : (1:ℝ)/((n:ℝ)+1) < 1/((m:ℝ)+1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (m:ℝ) < n := by exact_mod_cast hmn
        linarith
      simp only
      linarith
    · have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1)) / 2) atTop (nhds ((1 + 0) / 2)) :=
        (h.const_add (1:ℝ)).div_const (2:ℝ)
      convert h2 using 2
      norm_num
