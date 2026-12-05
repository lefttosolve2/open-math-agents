import OMAStatements.S_arxiv_1905_12123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [MeasureTheory.ae_all_iff]
  intro x
  -- the diagonal second intensity vanishes: the 2x2 matrix has equal rows
  have h0 : (∫⁻ ω, OMA.S_arxiv_1905_12123.jointCount m x x ω ∂μ) = 0 := by
    rw [hpair x x, Matrix.det_fin_two_of, sub_self, mul_zero, ENNReal.ofReal_zero]
  have hmeas : Measurable (fun ω => OMA.S_arxiv_1905_12123.jointCount m x x ω) := by
    have hF : Measurable (fun n : ℕ => ((n * (n - 1) : ℕ) : ENNReal)) :=
      measurable_of_countable _
    have hcomp := hF.comp (hm x)
    convert hcomp using 1
    funext ω
    simp [OMA.S_arxiv_1905_12123.jointCount]
  have h1 := (MeasureTheory.lintegral_eq_zero_iff hmeas).mp h0
  filter_upwards [h1] with ω hω
  simp only [Pi.zero_apply] at hω
  unfold OMA.S_arxiv_1905_12123.jointCount at hω
  rw [if_pos rfl] at hω
  have h2 : m ω x * (m ω x - 1) = 0 := by exact_mod_cast hω
  rcases Nat.mul_eq_zero.mp h2 with h | h <;> omega
