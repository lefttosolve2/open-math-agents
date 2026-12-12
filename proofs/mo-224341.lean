import OMAStatements.S_mo_224341

open OMA.S_mo_224341

lemma mo_sign_sq (x : Bool) : (sign x) ^ 2 = 1 := by
  cases x <;> norm_num [sign]

lemma mo_form_expand (a b : ℝ) (v : Bool × Bool) :
    form a b v = 2 * b * sign v.1 * sign v.2 := by
  rw [form, mo_sign_sq, mo_sign_sq]
  ring

lemma mo_form_ff (a b : ℝ) : form a b (false, false) = 2 * b := by
  rw [mo_form_expand]
  norm_num [sign]

lemma mo_form_ft (a b : ℝ) : form a b (false, true) = -(2 * b) := by
  rw [mo_form_expand]
  norm_num [sign]

lemma mo_form_tf (a b : ℝ) : form a b (true, false) = -(2 * b) := by
  rw [mo_form_expand]
  norm_num [sign]

lemma mo_form_tt (a b : ℝ) : form a b (true, true) = 2 * b := by
  rw [mo_form_expand]
  norm_num [sign]

lemma mo_two_le_count_of_nonneg (a b : ℝ) (hb : 0 ≤ b) : 2 ≤ count a b := by
  classical
  have hs : ({(true, true), (false, false)} : Finset (Bool × Bool)) ⊆
      Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mo_form_tt]
      nlinarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mo_form_ff]
      nlinarith
  have hc := Finset.card_le_card hs
  simpa [count] using hc

lemma mo_two_le_count_of_nonpos (a b : ℝ) (hb : b ≤ 0) : 2 ≤ count a b := by
  classical
  have hs : ({(true, false), (false, true)} : Finset (Bool × Bool)) ⊆
      Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mo_form_tf]
      nlinarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mo_form_ft]
      nlinarith
  have hc := Finset.card_le_card hs
  simpa [count] using hc

lemma mo_count_eq_two_of_pos (a b : ℝ) (hb : 0 < b) : count a b = 2 := by
  classical
  have hp : 0 ≤ 2 * b := by nlinarith
  have hn : ¬ 0 ≤ -(2 * b) := by nlinarith
  have hs : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) =
      ({(true, true), (false, false)} : Finset (Bool × Bool)) := by
    ext v
    rcases v with ⟨x, y⟩
    cases x <;> cases y <;>
      simp [mo_form_ff, mo_form_ft, mo_form_tf, mo_form_tt, hp, hn]
  unfold count
  rw [hs]
  norm_num

lemma mo_count_eq_two_of_neg (a b : ℝ) (hb : b < 0) : count a b = 2 := by
  classical
  have hp : ¬ 0 ≤ 2 * b := by nlinarith
  have hn : 0 ≤ -(2 * b) := by nlinarith
  have hs : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) =
      ({(true, false), (false, true)} : Finset (Bool × Bool)) := by
    ext v
    rcases v with ⟨x, y⟩
    cases x <;> cases y <;>
      simp [mo_form_ff, mo_form_ft, mo_form_tf, mo_form_tt, hp, hn]
  unfold count
  rw [hs]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  constructor
  · rcases le_total 0 b with hb | hb
    · exact mo_two_le_count_of_nonneg a b hb
    · exact mo_two_le_count_of_nonpos a b hb
  · intro hb
    rcases lt_or_gt_of_ne hb with h | h
    · exact mo_count_eq_two_of_neg a b h
    · exact mo_count_eq_two_of_pos a b h
