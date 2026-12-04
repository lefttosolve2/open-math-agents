import OMAStatements.S_arxiv_2607_24637
import Mathlib

open OMA.S_arxiv_2607_24637

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π hP hQ hf hlump hπ μ
  have hfib : ∀ g : X → ℝ, (∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), g x) = ∑ x, g x :=
    fun g => Finset.sum_fiberwise Finset.univ f g
  have hsum : ∀ g : Y → ℝ, (∑ y, μ y * g y) = ∑ x, π x * g (f x) := by
    intro g
    rw [← hfib (fun x => π x * g (f x))]
    apply Finset.sum_congr rfl
    intro y _
    simp only [μ, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  have hstat : Stationary Q μ := by
    refine ⟨fun y => Finset.sum_nonneg (fun x _ => hπ.1 x), ?_, ?_⟩
    · have := hsum (fun _ => 1)
      simp only [mul_one] at this
      rw [this, hπ.2.1]
    · funext y'
      rw [Matrix.vecMul]
      simp only [dotProduct]
      rw [hsum (fun y => Q y y')]
      simp only [← hlump, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [μ]
      have hv := hπ.2.2
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs with hz
      · have := congrFun hv z
        rw [Matrix.vecMul, dotProduct] at this
        exact this
      · rfl
  refine ⟨hstat, ?_, ?_⟩
  · intro hu y
    simp only [μ, hu, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
  · intro ν _ huniq
    exact huniq μ hstat
