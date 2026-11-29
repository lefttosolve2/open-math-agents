import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

theorem high_not_seed {q a : ℕ} (hq : q.Prime) (h : 32 ∣ 1 + q) :
    ¬ q ∣ 2 ^ a + 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have h8 : q % 8 = 7 := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).2 hd
  push_cast at hz
  have he : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hh := hs.pow a
  rw [he] at hh
  exact ZMod.exists_sq_eq_neg_one_iff.mp hh (by omega)
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H1 := fun _ _ h d => high_not_seed h d
