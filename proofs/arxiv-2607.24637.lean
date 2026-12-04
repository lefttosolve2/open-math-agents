import OMAStatements.S_arxiv_2607_24637
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π _ _ _ hPQ hπ μ
  have hstat : OMA.S_arxiv_2607_24637.Stationary Q μ := by
    obtain ⟨h0, h1, h2⟩ := hπ
    refine ⟨fun y => Finset.sum_nonneg (fun x _ => h0 x), ?_, ?_⟩
    · show (∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x) = 1
      rw [Finset.sum_fiberwise]
      exact h1
    · funext y
      show (∑ y', (∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x) * Q y' y)
        = ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x
      have e1 : (∑ y', (∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x) * Q y' y)
          = ∑ y', ∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x * Q (f x) y := by
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [(Finset.mem_filter.mp hx).2]
      rw [e1, Finset.sum_fiberwise (g := f) (f := fun x => π x * Q (f x) y)]
      have e2 : ∀ x, π x * Q (f x) y
          = ∑ z ∈ Finset.univ.filter (fun z => f z = y), π x * P x z := by
        intro x
        rw [← hPQ x y, Finset.mul_sum]
      simp_rw [e2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      have := congrFun h2 z
      simp only [Matrix.vecMul, dotProduct] at this
      exact this
  refine ⟨hstat, ?_, ?_⟩
  · intro hu y
    show (∑ x ∈ Finset.univ.filter (fun x => f x = y), π x) = _
    simp only [hu, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro ν _ huniq
    exact huniq μ hstat
