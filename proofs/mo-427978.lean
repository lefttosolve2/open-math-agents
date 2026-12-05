import OMAStatements.S_mo_427978
open OMA.S_mo_427978
open Set
namespace OMAAux_S_mo_427978
open Set
theorem main_aux : ∀ (k : ℕ) (f : ℝ → ℝ) (c : Fin k → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hm : MonotoneOn f (Icc 0 1)) (hc : StrictMono c) (hlo : ∀ i, f 0 < c i) (hhi : ∀ i, c i < f 1),
    ∃ a : Fin k → ℝ, (∀ i, a i ∈ Icc 0 1 ∧ f (a i) = c i) ∧ StrictMono a  := by
  intro k f c hf hm hc hlo hhi
  have h : ∀ i, ∃ a ∈ Icc (0 : ℝ) 1, f a = c i := fun i =>
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha hfa using h
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, fun i j hij => ?_⟩
  by_contra hcon
  have h1 := hm (ha j) (ha i) (not_lt.1 hcon)
  rw [hfa, hfa] at h1
  exact absurd (hc hij) (not_lt.2 h1)
end OMAAux_S_mo_427978

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by exact @OMAAux_S_mo_427978.main_aux
