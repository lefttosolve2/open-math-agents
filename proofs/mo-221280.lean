import OMAStatements.S_mo_221280
import Mathlib.Tactic

open OMA.S_mo_221280
private theorem into_pos (x : ℝ) (h : 0 < x) (k : x < 1) : 0 < x/(1-x) :=
  div_pos h (by linarith)
private theorem into_unit (x : ℝ) (h : 0 < x) : 0 < x/(1+x) ∧ x/(1+x) < 1 := by
  have hd : 0 < 1+x := by linarith
  exact ⟨div_pos h hd, (div_lt_one hd).2 (by linarith)⟩
private theorem left_id (x : ℝ) (h : x < 1) : (x/(1-x))/(1+x/(1-x)) = x := by
  have hd : 1-x ≠ 0 := by linarith
  have hsum : 1+x/(1-x) ≠ 0 := by intro hz; field_simp at hz; linarith
  field_simp
  ring
private theorem right_id (x : ℝ) (h : 0 < x) : (x/(1+x))/(1-x/(1+x)) = x := by
  have hd : 1+x ≠ 0 := by linarith
  have hsum : 1-x/(1+x) ≠ 0 := by linarith [(into_unit x h).2]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_221280.main := by
  intro c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨into_pos _ hp.1 hp.2.1, into_pos _ hp.2.2.1 hp.2.2.2⟩
  · intro p hp
    obtain ⟨hx,hy⟩ := hp
    simpa [strip,backward] using And.intro (into_unit _ hx).1
      (And.intro (into_unit _ hx).2 (into_unit _ hy))
  · intro p hp
    ext <;> simp [forward,backward,left_id _ hp.2.1,left_id _ hp.2.2.2]
  · intro p hp
    ext <;> simp [forward,backward,right_id _ hp.1,right_id _ hp.2]
  · intro p hp
    have h₁ : 1-p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.2.1)
    have h₂ : 1-(p.2-c*p.1^2) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.2.2.2)
    unfold forward
    fun_prop (disch := assumption)
  · intro p hp
    obtain ⟨hx,hy⟩ := hp
    have h₁ : 1+p.1 ≠ 0 := by linarith
    have h₂ : 1+p.2 ≠ 0 := by linarith
    unfold backward
    fun_prop (disch := assumption)
