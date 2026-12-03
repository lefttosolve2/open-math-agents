import OMAStatements.S_arxiv_2610_30139
import Mathlib

/-!
Exchanging the two summations, `∑ e, c e * load e = ∑ p, x p * ∑ e ∈ roads p, c e`. Dividing by
`C` gives `cost count = reduced`. If `load e ≤ C * y e` for all `e`, then `count e ≤ y e`, and
since `c e ≥ 0` the cost of `y` is at least the cost of `count`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30139.main := by
  intro P E K V _ _ _ _ _ commodity roads transit d W f c C hC hc x hx load count cost reduced
  obtain ⟨hx0, _, _⟩ := hx
  have hload : ∀ e, 0 ≤ OMA.S_arxiv_2610_30139.edgeLoad roads x e := fun e =>
    Finset.sum_nonneg fun p _ => hx0 p
  have hkey : ∑ e, c e * OMA.S_arxiv_2610_30139.edgeLoad roads x e
      = ∑ p, x p * ∑ e ∈ roads p, c e := by
    unfold OMA.S_arxiv_2610_30139.edgeLoad
    calc ∑ e, c e * ∑ p ∈ Finset.univ.filter (fun p => e ∈ roads p), x p
        = ∑ e, ∑ p, if e ∈ roads p then c e * x p else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ p, ∑ e, if e ∈ roads p then c e * x p else 0 := Finset.sum_comm
      _ = ∑ p, x p * ∑ e ∈ roads p, c e := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e1 : ∑ e, c e * (OMA.S_arxiv_2610_30139.edgeLoad roads x e / C)
      = (∑ p, x p * ∑ e ∈ roads p, c e) / C := by
    rw [← hkey, Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e2 : ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v)
      = (∑ p, x p * ∑ e ∈ roads p, c e) / C + ∑ p, x p * ∑ v ∈ transit p, f v := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine ⟨fun e => ⟨div_nonneg (hload e) hC.le, (mul_div_cancel₀ _ hC.ne').symm⟩, ?_, ?_⟩
  · show (∑ e, c e * (OMA.S_arxiv_2610_30139.edgeLoad roads x e / C))
        + ∑ p, x p * (∑ v ∈ transit p, f v)
      = ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v)
    rw [e1, e2]
  · intro y hy
    show ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v)
      ≤ (∑ e, c e * y e) + ∑ p, x p * (∑ v ∈ transit p, f v)
    rw [e2, ← e1]
    have h3 : ∑ e, c e * (OMA.S_arxiv_2610_30139.edgeLoad roads x e / C) ≤ ∑ e, c e * y e := by
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hc e)
      rw [div_le_iff₀ hC]
      have h4 : OMA.S_arxiv_2610_30139.edgeLoad roads x e ≤ C * y e := hy e
      linarith
    linarith
