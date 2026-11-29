import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3
import Mathlib

/-!
In a decreasing relation with unique predecessors, any root is reachable to every
ancestor of a vertex reachable from it, hence bounds all such ancestors above.
-/

private lemma reflTransGen_le {R : ℕ → ℕ → Prop} (hdec : ∀ x y, R x y → y < x)
    {a b : ℕ} (h : Relation.ReflTransGen R a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact le_trans (le_of_lt (hdec _ _ hxy)) ih

private lemma reflTransGen_prefix {R : ℕ → ℕ → Prop}
    (huniq : ∀ x y z, R x z → R y z → x = y)
    {r : ℕ} (hroot : ∀ x, ¬ R x r)
    {t q : ℕ} (htq : Relation.ReflTransGen R t q) :
    Relation.ReflTransGen R r q → Relation.ReflTransGen R r t := by
  induction htq with
  | refl =>
    intro hrq
    exact hrq
  | tail _ hzq ih =>
    intro hrq
    cases hrq with
    | refl => exact False.elim (hroot _ hzq)
    | tail hry hyq =>
      have heq := huniq _ _ _ hyq hzq
      subst heq
      exact ih hry

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1 := by
  intro R hdec huniq r hroot q hrq t htq
  exact reflTransGen_le hdec (reflTransGen_prefix huniq hroot htq hrq)
