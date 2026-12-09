import OMAStatements.S_mo_431806
import Mathlib

/-!
Take x whose orbit under f ^ m is dense. Since g commutes with f and g ^ m = 1,
(g * f) ^ m = g ^ m * f ^ m = f ^ m, so (g * f) ^ (m * k) x = (f ^ m) ^ k x. The orbit of x
under g * f therefore contains a dense set, hence is dense.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431806.main := by
  intro S _ f g m _ _ hc hg ⟨x, hx⟩
  refine ⟨x, Dense.mono ?_ hx⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨(m : ℤ) * k, ?_⟩
  dsimp only
  rw [zpow_mul, zpow_natCast, hc.mul_pow, hg, one_mul]
