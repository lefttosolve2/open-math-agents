import OMAStatements.S_mo_385925

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h
  let D := commutators k L
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective D.range_mkQ
  have hq (q : L ⧸ D) : D.mkQ (s q) = q := by
    have he := DFunLike.congr_fun hs q
    exact he
  let r : L →ₗ[k] L := LinearMap.id - s.comp D.mkQ
  have hr (x : L) : D.mkQ (r x) = 0 := by
    change D.mkQ (x - s (D.mkQ x)) = 0
    rw [map_sub, hq, sub_self]
  have hrD (x : L) : r x ∈ D := by
    rw [← D.ker_mkQ, LinearMap.mem_ker]
    exact hr x
  let f : L →ₗ[k] (L ⧸ D) × D := D.mkQ.prod (r.codRestrict D hrD)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h₁ : D.mkQ x = D.mkQ y := congrArg Prod.fst hxy
      have h₂ : r x = r y := congrArg (fun z : (L ⧸ D) × D => (z.2 : L)) hxy
      change x - s (D.mkQ x) = y - s (D.mkQ y) at h₂
      simpa [h₁] using h₂
    · rintro ⟨q, d⟩
      have hd : D.mkQ d = 0 := by
        have hm : (d : L) ∈ LinearMap.ker D.mkQ := D.ker_mkQ.symm ▸ d.2
        exact hm
      have hsq : D.mkQ (s q + d) = q := by rw [map_add, hq, hd, add_zero]
      refine ⟨s q + d, Prod.ext hsq (Subtype.ext ?_)⟩
      change s q + (d : L) - s (D.mkQ (s q + d)) = d
      rw [hsq]
      abel
  let e : L ≃ₗ[k] ((L ⧸ D) × D) := LinearEquiv.ofBijective f hbij
  have hb (x y : L) : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x,y), rfl⟩
  have hc (x d : L) (hd : d ∈ D) : ⁅x, d⁆ = 0 := by
    have hle : D ≤ LinearMap.ker (LieAlgebra.ad k L x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,v⟩, rfl⟩
      exact h x u v
    exact hle hd
  have hc' (x d : L) (hd : d ∈ D) : ⁅d, x⁆ = 0 := by
    rw [← lie_skew, hc x d hd, neg_zero]
  refine ⟨s, e, hq, fun _ => rfl, ?_⟩
  intro x y
  have hxy : D.mkQ ⁅x, y⁆ = 0 := by
    have hm : ⁅x, y⁆ ∈ LinearMap.ker D.mkQ := D.ker_mkQ.symm ▸ hb x y
    exact hm
  refine ⟨hxy, ?_⟩
  change ⁅x,y⁆ - s (D.mkQ ⁅x,y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
  rw [hxy, map_zero, sub_zero]
  have hx : r x + s (D.mkQ x) = x := by simp [r, sub_add_cancel]
  have hy : r y + s (D.mkQ y) = y := by simp [r, sub_add_cancel]
  conv_lhs => rw [← hx, ← hy]
  simp [add_lie, lie_add, hc _ _ (hrD y), hc' _ _ (hrD x)]
