import OMAStatements.S_mo_252461
import Mathlib

open OMA.S_mo_252461 Set in
theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  intro S T
  let g : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 - 2 * max (2 * p.2 - p.1) 0 + 3 * max (p.2 - p.1) 0 + 2 * max (p.2 - 2 * p.1) 0,
     4 * p.2 - p.1 - 2 * max (2 * p.2 - p.1) 0 - 3 * max (p.2 - p.1) 0 + 2 * max (p.2 - 2 * p.1) 0)
  have hg : Continuous g := by fun_prop
  have heq : EqOn squarePower g S := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    simp only [squarePower, g]
    split_ifs with h1 h2 h3 <;>
      (refine Prod.ext ?_ ?_ <;> simp only [max_def] <;> split_ifs <;> linarith)
  refine ⟨hg.continuousOn.congr heq, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      rw [← hxy]
      simp only [squarePower]
      split_ifs with h1 h2 h3 <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      rcases lt_or_ge a b with hab | hab
      · rcases le_or_gt (-a) b with hb | hb
        · refine ⟨(b, (3 * b - a) / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [squarePower]
          rw [if_pos (by linarith), if_neg (by linarith)]
          ext <;> simp <;> ring
        · refine ⟨((b - 3 * a) / 4, -a), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [squarePower]
          rw [if_neg (by linarith), if_pos (by linarith)]
          ext <;> simp <;> ring
      · rcases le_or_gt (-b) a with hb | hb
        · refine ⟨(a, (a + b) / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          simp only [squarePower]
          rw [if_pos (by linarith), if_pos (by linarith)]
          ext <;> simp <;> ring
        · rcases eq_or_lt_of_le hab with he | hlt
          · subst he
            refine ⟨((b - 3 * b) / 4, -b), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            simp only [squarePower]
            rw [if_neg (by linarith), if_pos (by linarith)]
            ext <;> simp <;> ring
          · refine ⟨((-b - a) / 4, -b), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            simp only [squarePower]
            rw [if_neg (by linarith), if_neg (by linarith)]
            ext <;> simp <;> ring
  · simp [squarePower]
  · intro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; simp [squarePower]
    · simp only [squarePower]
      rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
      ext <;> simp
