import OMAStatements.S_mo_232650
import Mathlib

open Topology

lemma OMA.core232650 (W V : Set (ℂ × ℂ)) (hW : IsClosed W) (hV : V ∈ 𝓝 ((0:ℂ),(0:ℂ)))
    (h : V ∩ OMA.S_mo_232650.S ⊆ W) : ∃ y : ℂ, y ≠ 0 ∧ ((0:ℂ), y) ∈ V ∩ W := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  have hε2 : (0:ℝ) < ε / 2 := by positivity
  refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact_mod_cast hε2.ne'
  · apply hεV
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε2]
    rw [max_lt_iff]
    constructor <;> linarith
  · by_contra hnW
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW.isOpen_compl _ hnW
    have hm : 0 < min δ ε := lt_min hδ hε
    have ht0 : (0:ℝ) < min δ ε / 2 := by positivity
    have htδ : min δ ε / 2 < δ := by
      have := min_le_left δ ε
      linarith
    have htε : min δ ε / 2 < ε := by
      have := min_le_right δ ε
      linarith
    have hmem : (((min δ ε / 2 : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ W := by
      apply h
      refine ⟨hεV ?_, Or.inl ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε2,
          abs_of_pos ht0]
        rw [max_lt_iff]
        constructor <;> linarith
      · show ((min δ ε / 2 : ℝ) : ℂ) ≠ 0
        exact_mod_cast ht0.ne'
    have hnmem : (((min δ ε / 2 : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Wᶜ := by
      apply hδW
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      rw [max_lt_iff]
      constructor <;> linarith
    exact hnmem hmem

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have h00 : ((0:ℂ),(0:ℂ)) ∈ OMA.S_mo_232650.S := Or.inr rfl
  have hnot : ∀ y : ℂ, y ≠ 0 → ((0:ℂ), y) ∉ OMA.S_mo_232650.S := by
    intro y hy hmem
    rcases hmem with h | h
    · exact h rfl
    · exact hy h
  constructor
  · rintro ⟨U, Z, hU, hZ, hS⟩
    have h00' : ((0:ℂ),(0:ℂ)) ∈ U ∩ Z := hS ▸ h00
    have hUn : U ∈ 𝓝 ((0:ℂ),(0:ℂ)) := hU.mem_nhds h00'.1
    obtain ⟨y, hy, hyU, hyZ⟩ := OMA.core232650 Z U hZ hUn (by
      rw [hS]
      exact fun p hp => hp.2.2)
    apply hnot y hy
    rw [hS]
    exact ⟨hyU, hyZ⟩
  · intro hlc
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (⟨((0:ℂ),(0:ℂ)), h00⟩ : OMA.S_mo_232650.S)
    obtain ⟨V, hV, hVK⟩ := (mem_nhds_subtype _ _ _).mp hKn
    have hW : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
    obtain ⟨y, hy, hyV, hyW⟩ := OMA.core232650 (Subtype.val '' K) V hW hV (by
      rintro p ⟨hpV, hpS⟩
      exact ⟨⟨p, hpS⟩, hVK hpV, rfl⟩)
    obtain ⟨k, hk, hkeq⟩ := hyW
    exact hnot y hy (hkeq ▸ k.2)
