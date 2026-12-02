import OMAStatements.S_mo_385925

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  classical
  intro k L _ _ _ h
  let D := commutators k L
  have central : ∀ d ∈ D, ∀ x : L, ⁅x, d⁆ = 0 := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
        rcases hd with ⟨⟨y, z⟩, rfl⟩
        exact fun x => h x y z
    | zero => simp
    | add a b ha hb ia ib => simp [lie_add, ia, ib]
    | smul a b hb ib => simp [lie_smul, ib]
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.mkQ_surjective)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => DFunLike.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQ (x - s (D.mkQ x)) = 0
    simp only [map_sub, hs', sub_self]
  have hd0 : ∀ d : D, D.mkQ (d : L) = 0 := by
    intro d
    exact (Submodule.Quotient.mk_eq_zero D).mpr d.property
  let e : L ≃ₗ[k] ((L ⧸ D) × D) :=
    { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hmem x⟩)
      invFun := fun p => s p.1 + p.2
      left_inv := by intro x; simp
      right_inv := by
        intro p
        rcases p with ⟨q, d⟩
        apply Prod.ext
        · change D.mkQ (s q + (d : L)) = q
          simp only [map_add, hs', hd0, add_zero]
        · apply Subtype.ext
          change s q + (d : L) - s (D.mkQ (s q + (d : L))) = d
          simp only [map_add, hs', hd0, add_zero, add_sub_cancel_left]
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · apply Subtype.ext
          change x + y - s (D.mkQ (x + y)) =
            (x - s (D.mkQ x)) + (y - s (D.mkQ y))
          simp only [map_add]
          abel
      map_smul' := by
        intro a x
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp [smul_sub] }
  refine ⟨s, e, hs', fun x => rfl, ?_⟩
  intro x y
  have hb : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x, y), rfl⟩
  have hq : D.mkQ ⁅x, y⁆ = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hb
  have hy : ⁅x, y⁆ = ⁅x, s (D.mkQ y)⁆ := by
    have hh := central (y - s (D.mkQ y)) (hmem y) x
    exact sub_eq_zero.mp (by simpa only [lie_sub] using hh)
  have hx : ⁅x, s (D.mkQ y)⁆ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
    have hh : ⁅x - s (D.mkQ x), s (D.mkQ y)⁆ = 0 := by
      rw [← lie_skew, central _ (hmem x), neg_zero]
    exact sub_eq_zero.mp (by simpa only [sub_lie] using hh)
  exact ⟨hq, by change ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = _; simpa [hq] using hy.trans hx⟩
