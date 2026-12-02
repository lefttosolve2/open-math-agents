import OMAStatements.S_mo_385925
import Mathlib

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ hnil
  intro D
  have hbr : ∀ a : L, ∀ d ∈ D, ⁅a, d⁆ = 0 := by
    intro a d hd
    have hd' : d ∈ Submodule.span k (Set.range fun p : L × L => ⁅p.1, p.2⁆) := hd
    clear hd
    induction hd' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact hnil a p.1 p.2
    | zero => exact lie_zero a
    | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    | smul c x _ hx => rw [lie_smul, hx, smul_zero]
  have hbr2 : ∀ d ∈ D, ∀ a : L, ⁅d, a⁆ = 0 := by
    intro d hd a
    rw [← lie_skew, hbr a d hd, neg_zero]
  have hcomm : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 D.mkQ_surjective)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    have h0 : D.mkQ (x - s (D.mkQ x)) = 0 := by rw [map_sub, hs', sub_self]
    exact (Submodule.Quotient.mk_eq_zero D).1 h0
  have hq0 : ∀ d ∈ D, D.mkQ d = 0 := fun d hd => (Submodule.Quotient.mk_eq_zero D).2 hd
  refine ⟨s, { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hmem x⟩)
               map_add' := fun x y => ?_
               map_smul' := fun c x => ?_
               invFun := fun p => s p.1 + (p.2 : L)
               left_inv := fun x => ?_
               right_inv := fun p => ?_ }, hs', fun x => rfl, fun x y => ⟨?_, ?_⟩⟩
  · refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
    show x + y - s (D.mkQ (x + y)) = (x - s (D.mkQ x)) + (y - s (D.mkQ y))
    rw [map_add, map_add]
    abel
  · refine Prod.ext (map_smul _ _ _) (Subtype.ext ?_)
    show c • x - s (D.mkQ (c • x)) = c • (x - s (D.mkQ x))
    rw [map_smul, map_smul, smul_sub]
  · show s (D.mkQ x) + (x - s (D.mkQ x)) = x
    abel
  · obtain ⟨q, d⟩ := p
    have h1 : D.mkQ (s q + (d : L)) = q := by rw [map_add, hs', hq0 d d.2, add_zero]
    refine Prod.ext h1 (Subtype.ext ?_)
    show s q + (d : L) - s (D.mkQ (s q + (d : L))) = d
    rw [h1]
    abel
  · exact hq0 _ (hcomm x y)
  · show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
    rw [hq0 _ (hcomm x y), map_zero, sub_zero]
    have hx : x = s (D.mkQ x) + (x - s (D.mkQ x)) := by abel
    have hy : y = s (D.mkQ y) + (y - s (D.mkQ y)) := by abel
    calc ⁅x, y⁆ = ⁅s (D.mkQ x) + (x - s (D.mkQ x)), s (D.mkQ y) + (y - s (D.mkQ y))⁆ := by
          rw [← hx, ← hy]
      _ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
          rw [add_lie, lie_add, hbr _ _ (hmem y), hbr2 _ (hmem x), add_zero, add_zero]
