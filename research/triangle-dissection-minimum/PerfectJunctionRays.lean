import SixfoldSectors

open Set OMA.S_oeis_a290653
namespace TriLower

/-- At a sixfold vertex of a perfect dissection, each upright tile has an
adjacent inverted tile with a different side length. The two corner labels
give the ray as the ordered pair of distinct barycentric coordinates. -/
theorem sixfold_mismatched_rays {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {side : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (tile : ∀ i, OrientedTile b (T i)) {p : Plane} (J : Fin 6 ↪ Fin n)
    (corners : ∀ i, p ∈ (T (J i)).extremePoints ℝ) :
    ∃ (up down : Fin 3 → Fin n) (next : Fin 3 → Fin 3),
      ∀ r, next r ≠ r ∧ (tile (up r)).upright=true ∧ (tile (up r)).vertex r=p ∧
        (tile (down r)).upright=false ∧ (tile (down r)).vertex (next r)=p ∧
        (tile (up r)).signedWidth ≠ -(tile (down r)).signedWidth := by
  classical
  choose pick direction pos using sixfold_sectors shape apart tile J corners
  have widths : Function.Injective (fun i => (tile i).signedWidth) := by
    intro i j eq
    by_contra ne
    obtain ⟨v,hv⟩ := (tile i).translate_of_equal_signed_width (tile j) eq
    exact perfect i j ne v hv
  have labels (i : Fin n) : Function.Injective (tile i).vertex := by
    intro r s eq
    by_contra ne
    have h := congrArg (b.coord r) eq
    simp only [(tile i).vertex_coord,if_true,if_neg ne,add_zero] at h
    exact (tile i).signed_ne_zero (by linarith)
  have select (r : Fin 3) : ∃ s : Fin 3, s≠r ∧
      (tile (pick true r)).signedWidth ≠ -(tile (pick false s)).signedWidth := by
    obtain ⟨u,v,hu,hv,ne⟩ : ∃ u v : Fin 3, u≠r ∧ v≠r ∧ u≠v := by
      revert r
      decide
    by_contra! all
    have eq := widths (neg_injective ((all u hu).symm.trans (all v hv)))
    have common : (tile (pick false u)).vertex u = (tile (pick false u)).vertex v := by
      rw [pos false u,eq,pos false v]
    exact ne (labels _ common)
  choose next diff mismatch using select
  exact ⟨pick true,fun r => pick false (next r),next,fun r =>
    ⟨diff r,direction true r,pos true r,direction false _,pos false _,mismatch r⟩⟩

/-- Count three differing rays per marked point. A junction at which a tile edge
continues through the point can receive a ray from either endpoint of that edge. -/
theorem sixfold_junction_count {k j n boundary : ℕ}
    (charge : Fin k × Fin 3 ↪ Fin j × Bool)
    (corners : 6*k + 3*j + 3*boundary ≤ 3*n) : 7*k + 2*boundary ≤ 2*n := by
  have count := Fintype.card_le_of_injective charge charge.injective
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at count
  omega

end TriLower
#print axioms TriLower.sixfold_mismatched_rays
#print axioms TriLower.sixfold_junction_count
