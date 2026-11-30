import OMAStatements.S_mo_232650
import Mathlib

-- `S` is dense (it contains `{x ≠ 0}`) but not open at `(0, 0)`: points `(0, ε)` lie outside.
-- A compact neighbourhood of `(0, 0)` in `S` would be closed in `ℂ²` and contain
-- `ball ∩ S`, hence the whole ball, including `(0, ε / 2) ∉ S`.

namespace OMA.P232650

open OMA.S_mo_232650

theorem dense_S : Dense S := by
  have h : Dense ((Prod.fst : ℂ × ℂ → ℂ) ⁻¹' {0}ᶜ) :=
    (dense_compl_singleton (0 : ℂ)).preimage isOpenMap_fst
  exact h.mono fun p hp => Or.inl hp

theorem out (ε : ℝ) (hε : 0 < ε) : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∉ S := by
  rintro (h | h)
  · exact h rfl
  · have : (ε / 2 : ℝ) = 0 := by simpa using h
    linarith

theorem in_ball (ε : ℝ) (hε : 0 < ε) :
    ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball ((0 : ℂ × ℂ)) ε := by
  rw [Metric.mem_ball, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_self, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (by positivity)]
  exact max_lt hε (by linarith)

theorem not_open : ¬ IsOpen S := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h (0 : ℂ × ℂ) (Or.inr rfl)
  exact out ε hε (hb (in_ball ε hε))

end OMA.P232650

open OMA.P232650 OMA.S_mo_232650 in
theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [isLocallyClosed_iff_isOpen_coborder] at h
    have : coborder S = S := by
      rw [coborder, dense_S.closure_eq, ← Set.compl_eq_univ_diff, compl_compl]
    exact not_open (this ▸ h)
  · let q : S := ⟨0, Or.inr rfl⟩
    obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds q
    obtain ⟨U, hU, hUK⟩ := mem_nhds_subtype S q K |>.1 hK
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    have hK' : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
    have hsub : Metric.ball (0 : ℂ × ℂ) ε ∩ S ⊆ Subtype.val '' K := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨⟨p, hp2⟩, hUK (hb hp1), rfl⟩
    have h1 := dense_S.open_subset_closure_inter Metric.isOpen_ball (in_ball ε hε)
    have h2 := hK'.closure_subset_iff.2 hsub h1
    obtain ⟨z, -, hz⟩ := h2
    exact out ε hε (hz ▸ z.2)
