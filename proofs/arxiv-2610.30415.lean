import OMAStatements.S_arxiv_2610_30415
import Mathlib

/-!
Since `(p i - 1) * κ i = N - s i * p i`, one has
`κmax * Q i - N = (p i - 1) * (κmax - κ i)`, which is nonnegative and vanishes exactly when
`κ i = κmax`. As `κmax > 0`, this says `Q i ≥ N / κmax` with equality exactly when
`κ i = κmax`, and the maximum is attained at some index.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415.main := by
  intro N n _ _ p s hp _ hsp κ κmax Q
  have hκdef : ∀ i, κ i = (N - s i * p i) / (p i - 1) := fun i => rfl
  have hQdef : ∀ i, Q i = p i - 1 + s i * p i / κmax := fun i => rfl
  have hκpos : ∀ i, 0 < κ i := by
    intro i
    rw [hκdef]
    exact div_pos (by linarith [hsp i]) (by linarith [hp i])
  have hle : ∀ i, κ i ≤ κmax := fun i => Finset.le_sup' κ (Finset.mem_univ i)
  have hmaxpos : 0 < κmax := lt_of_lt_of_le (hκpos 0) (hle 0)
  have key : ∀ i, κmax * Q i - N = (p i - 1) * (κmax - κ i) := by
    intro i
    have h1 : (p i - 1) * κ i = N - s i * p i := by
      rw [hκdef]
      exact mul_div_cancel₀ _ (sub_pos.mpr (hp i)).ne'
    have h2 : κmax * (s i * p i / κmax) = s i * p i := mul_div_cancel₀ _ hmaxpos.ne'
    rw [hQdef]
    linear_combination h2 + h1
  have hnn : ∀ i, 0 ≤ κmax * Q i - N := by
    intro i
    rw [key]
    exact mul_nonneg (by linarith [hp i]) (by linarith [hle i])
  have hiff : ∀ i, κmax * Q i - N = 0 ↔ κ i = κmax := by
    intro i
    rw [key, mul_eq_zero]
    constructor
    · rintro (h | h)
      · linarith [hp i]
      · linarith
    · intro h
      right
      linarith
  have hQiff : ∀ i, Q i = (N : ℝ) / κmax ↔ κ i = κmax := by
    intro i
    rw [← hiff i, eq_div_iff hmaxpos.ne', sub_eq_zero, mul_comm]
  refine ⟨fun i => ⟨key i, hnn i, hiff i⟩, ⟨?_, ?_⟩, hQiff⟩
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty κ
    exact ⟨j, (hQiff j).mpr hj.symm⟩
  · rintro _ ⟨i, rfl⟩
    rw [div_le_iff₀ hmaxpos]
    linarith [hnn i]
