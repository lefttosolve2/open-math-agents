import OMAStatements.S_arxiv_2611_30952
import Mathlib

/-!
arxiv-2611.30952 (arXiv 2611.30952, Lemma 6.2, C. De Clercq): a matrix
obstruction modulo four. The units of `ZMod 4` are `1` and `3`, so the nine
entries leave 512 cases, each closed by kernel evaluation. (By hand: the first
three equations multiply to `a*b*d = e*g*h`, and with `a*e*g = -(b*d*h)` this
forces `1 = -1` in `ZMod 4`.)

AI-assisted (Claude). Credit @timlantin.
-/
namespace OMA.P2611_30952

theorem unit_cases (x : ZMod 4) (hx : IsUnit x) : x = 1 ∨ x = 3 := by
  obtain ⟨u, rfl⟩ := hx
  have key : ∀ p q : ZMod 4, p * q = 1 → p = 1 ∨ p = 3 := by decide
  exact key _ _ (by exact_mod_cast u.mul_inv)

end OMA.P2611_30952

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30952.main := by
  intro a b c d e f g h i ha hb hc hd he hf hg hh hi h1 h2 h3 h4
  rcases OMA.P2611_30952.unit_cases a ha with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases b hb with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases c hc with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases d hd with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases e he with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases f hf with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases g hg with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases h hh with rfl | rfl <;>
  rcases OMA.P2611_30952.unit_cases i hi with rfl | rfl <;>
  (revert h1 h2 h3 h4; decide)
