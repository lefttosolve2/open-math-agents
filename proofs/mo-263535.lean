import OMAStatements.S_mo_263535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ hdegree
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdegree] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hproduct : 2 ∣ n * 3 := by
    refine ⟨G.edgeFinset.card, ?_⟩
    omega
  rcases (Nat.prime_two.dvd_mul).mp hproduct with hn | hthree
  · exact even_iff_two_dvd.mpr hn
  · norm_num at hthree
