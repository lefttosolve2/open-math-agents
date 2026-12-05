import OMAStatements.S_arxiv_2503_18827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have F1 : ∀ c : ι → ZMod p, (∑ i, c i • α i) ^ p - ∑ i, c i • α i =
      algebraMap K L (∑ i, c i • a i) := by
    intro c
    rw [sum_pow_char p, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_pow, ZMod.pow_card, ← smul_sub, hα i, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  have F2 : ∀ z : L, z ^ p = z → z ∈ Set.range (algebraMap K L) := by
    intro z hz
    have h1 : z ∈ (⊥ : Subfield L) := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hz
    have h2 : z ∈ (algebraMap K L).fieldRange := bot_le (a := (algebraMap K L).fieldRange) h1
    exact RingHom.mem_fieldRange.mp h2
  constructor
  · intro H c hc
    obtain ⟨x, hx⟩ := hc
    apply H c
    have h3 := F2 (∑ i, c i • α i - algebraMap K L x) (by
      rw [sub_pow_char]
      have := F1 c
      rw [← hx] at this
      simp only [map_sub, map_pow] at this
      linear_combination this)
    obtain ⟨y, hy⟩ := h3
    exact ⟨y + x, by rw [map_add, hy]; ring⟩
  · intro H c hc
    obtain ⟨y, hy⟩ := hc
    apply H c
    refine ⟨y, ?_⟩
    apply (algebraMap K L).injective
    rw [← F1 c, ← hy]
    simp
