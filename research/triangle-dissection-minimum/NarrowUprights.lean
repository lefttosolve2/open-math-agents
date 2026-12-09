import SixUprightsRequired
import DownTouch

open Set OMA.S_oeis_a290653
namespace TriLower

/-- If an inverted tile reaches an outer side, some upright at the level of its opposite
edge must be at least that wide, or two upright tiles must share the level. -/
theorem narrow_uprights_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {k : Fin 3} {d : Fin n} (D : DownTriangle b (T d)) (touch : FaceTouch b (T d) k)
    (unique : ∀ z (V : UpTriangle b (T z)), 0<V.a k → ∀ e (U : UpTriangle b (T e)), U.a k=V.a k → e=z)
    (narrow : ∀ z (V : UpTriangle b (T z)), 0<V.a k → V.g<V.a k) : False := by
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  obtain ⟨x,hx,hz⟩ := touch
  have width := (D.boundary_caps sub hx hz).1
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cover := down_edge_covered shape cov dis ori D ki kj ij
  obtain ⟨u,_⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
  obtain ⟨U,uh⟩ := u.property
  have pos : 0<U.a k := by rw [uh,width]; exact D.pos
  have full {p : Plane} (hp : p∈segment ℝ (D.v i) (D.v j)) : p∈T u.val := by
    obtain ⟨e,he⟩ := mem_iUnion.mp (cover hp)
    obtain ⟨V,vh⟩ := e.property
    exact unique u.val U pos e.val V (vh.trans uh.symm) ▸ he
  have low := (U.mem_iff _).1 (full (left_mem_segment ℝ _ _)) i
  have upper := U.upper_bound i _ (full (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at low
  rw [D.coords,if_neg ij] at upper
  have violated := narrow _ U pos
  linarith

end TriLower
