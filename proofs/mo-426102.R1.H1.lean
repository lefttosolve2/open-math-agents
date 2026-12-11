import OMAReductions.R_mo_426102_R1

-- Step mo-426102.R1.H1: hypothesis H1 of reduction mo-426102.R1
-- Credit: @ordinarybob

open OMA.S_mo_426102

namespace OMA.P_mo_426102_R1_H1

private abbrev Step (x y : ℝ × ℝ) : Prop :=
  y = aProcess x ∨ y = bProcess x

private lemma step_a {p q : ℝ × ℝ} (h : Relation.ReflTransGen Step (0, 1) p)
    (hq : q = aProcess p) : Relation.ReflTransGen Step (0, 1) q :=
  h.tail (Or.inl hq)

private lemma step_b {p q : ℝ × ℝ} (h : Relation.ReflTransGen Step (0, 1) p)
    (hq : q = bProcess p) : Relation.ReflTransGen Step (0, 1) q :=
  h.tail (Or.inr hq)

private lemma reach_s : Relation.ReflTransGen Step (0, 1) ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
  step_b Relation.ReflTransGen.refl (by ext <;> simp [bProcess] <;> norm_num)

private lemma reach_As : Relation.ReflTransGen Step (0, 1) ((1 / 6 : ℝ), (2 / 3 : ℝ)) :=
  step_a reach_s (by ext <;> simp [aProcess] <;> norm_num)

private lemma reach_AAs : Relation.ReflTransGen Step (0, 1) ((1 / 14 : ℝ), (11 / 14 : ℝ)) :=
  step_a reach_As (by ext <;> simp [aProcess] <;> norm_num)

private lemma reach_BAAs : Relation.ReflTransGen Step (0, 1) ((2 / 7 : ℝ), (4 / 7 : ℝ)) :=
  step_b reach_AAs (by ext <;> simp [bProcess] <;> norm_num)

private lemma reach_ABAAs : Relation.ReflTransGen Step (0, 1) ((1 / 9 : ℝ), (13 / 18 : ℝ)) :=
  step_a reach_BAAs (by ext <;> simp [aProcess] <;> norm_num)

private lemma reach_AABAAs : Relation.ReflTransGen Step (0, 1) ((1 / 20 : ℝ), (33 / 40 : ℝ)) :=
  step_a reach_ABAAs (by ext <;> simp [aProcess] <;> norm_num)

private lemma reach_BAABAAs : Relation.ReflTransGen Step (0, 1) ((13 / 40 : ℝ), (11 / 20 : ℝ)) :=
  step_b reach_AABAAs (by ext <;> simp [bProcess] <;> norm_num)

private lemma reach_ABAABAAs :
    Relation.ReflTransGen Step (0, 1) ((13 / 106 : ℝ), (75 / 106 : ℝ)) :=
  step_a reach_BAABAAs (by ext <;> simp [aProcess] <;> norm_num)

private lemma reach_BABAABAAs :
    Relation.ReflTransGen Step (0, 1) ((11 / 53 : ℝ), (33 / 53 : ℝ)) :=
  step_b reach_ABAABAAs (by ext <;> simp [bProcess] <;> norm_num)

end OMA.P_mo_426102_R1_H1

theorem OMA.solution : OMA.R_mo_426102_R1.H1 := by
  intro r hr1 hr4
  interval_cases r
  · exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), OMA.P_mo_426102_R1_H1.reach_s, by norm_num, by norm_num⟩
  · exact ⟨((2 / 7 : ℝ), (4 / 7 : ℝ)), OMA.P_mo_426102_R1_H1.reach_BAAs, by norm_num, by norm_num⟩
  · exact ⟨((11 / 53 : ℝ), (33 / 53 : ℝ)), OMA.P_mo_426102_R1_H1.reach_BABAABAAs,
      by norm_num, by norm_num⟩
  · exact ⟨((1 / 6 : ℝ), (2 / 3 : ℝ)), OMA.P_mo_426102_R1_H1.reach_As, by norm_num, by norm_num⟩
