import TenFullFaces

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Three open outer-side gaps cannot occur with six upright and four inverted tiles. -/
theorem strict_six_up_four_down_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (upCard : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card ≤ 6)
    (dnCard : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  obtain ⟨G⟩ := any_strict_boundary_config b t f T side shape cov dis per corn unique hL sides strict upCard
  obtain ⟨inj,small,_⟩ := corner_scales b T f t dis per corn
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  have ori := orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2
  let D (d : E) := Classical.choice ((ori d.val).resolve_left d.property)
  exact four_inverted_three_single_levels b T side shape cov dis per dnCard D
    (strict_levels_every_axis G corn inj small)

end TriLower
