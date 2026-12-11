import SquareGrid
import SlopeJump
import GridPath
open Set OMA.S_oeis_a290653
namespace TriLower

theorem signed_apex_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (t : ∀ v, OrientedTile b (T v)) (i : Fin 3) (h : ℝ) :
    (∑ v,if (t v).level i+(t v).signedWidth=h then (1:ℝ) else 0)-
      (∑ v,if (t v).level i=h then (1:ℝ) else 0) =
      (if 1=h then 1 else 0)-(if 0=h then 1 else 0) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨E,hE,hs⟩ := regular_slice_total b hj.symm shape cov dis
  let outer : UpTriangle b (convexHull ℝ (range b)) :=
    ⟨b,fun _ => 0,1,by norm_num,rfl,by intro k l; simp [b.coord_apply]⟩
  let O : OrientedTile b (convexHull ℝ (range b)) := Sum.inl outer
  apply slope_balance_of_regular_sum (fun v => (t v).upright) (fun v => (t v).level i)
    (fun v => (t v).width) (fun v => (t v).width_pos.le) hE
  intro x hx
  have e := hs x hx
  simp_rw [OrientedTile.volume_slice (t _) hj.symm,OrientedTile.volume_slice O hj.symm] at e
  exact e

theorem vertex_grid_at {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (t : ∀ v, OrientedTile b (T v)) {D : ℕ} (w : Fin n → ℤ) (hD : 0<D)
    (wi : ∀ v,(D : ℝ)*(t v).signedWidth=w v) :
    ∃ a : Fin 3 → Fin n → ℤ,
      (∀ i v,(D : ℝ)*(t v).level i=a i v) ∧
      (∀ v i j,(D : ℝ)*b.coord i ((t v).vertex j)=
        (((a i v)+(if i=j then w v else 0) : ℤ) : ℝ)) ∧
      (∀ v (x : Plane), x∈T v ↔ if 0<w v then ∀ i,(a i v : ℝ)≤D*b.coord i x
        else ∀ i,D*b.coord i x≤(a i v : ℝ)) := by
  have ai (i) := integral_levels_of_balances (fun v => (t v).level i) (fun v => (t v).signedWidth) D
    (fun v => ⟨w v,wi v⟩) (fun v => (t v).signed_ne_zero) (signed_edge_balance b shape cov dis t i)
    (signed_apex_balance b shape cov dis t i)
  choose a ha using ai
  refine ⟨a,ha,?_,?_⟩
  · intro v i j
    rw [(t v).vertex_coord,mul_add,ha,Int.cast_add]
    by_cases e : i=j <;> simp [e,wi]
  · intro v x
    have pos : (0:ℝ)<D := by exact_mod_cast hD
    have eq := wi v
    have he (i) := ha i v
    cases h : t v with
    | inl U =>
      rw [h] at eq he
      change (D:ℝ)*U.g=(w v : ℝ) at eq
      have wpos : 0<w v := by exact_mod_cast (eq ▸ mul_pos pos U.pos : (0:ℝ)<(w v : ℝ))
      rw [if_pos wpos,U.mem_iff]
      apply forall_congr'
      intro i
      exact ((mul_le_mul_iff_right₀ pos).symm.trans (by rw [show (D:ℝ)*U.a i=(a i v : ℝ) from he i]))
    | inr V =>
      rw [h] at eq he
      change (D:ℝ)* -V.g=(w v : ℝ) at eq
      have wneg : w v<0 := by exact_mod_cast (eq ▸ mul_neg_of_pos_of_neg pos (neg_neg_of_pos V.pos) : (w v:ℝ)<0)
      rw [if_neg (not_lt.mpr wneg.le),V.mem_iff]
      apply forall_congr'
      intro i
      exact ((mul_le_mul_iff_right₀ pos).symm.trans (by rw [show (D:ℝ)*V.a i=(a i v : ℝ) from he i]))

/-- A perfect tiling fits on a triangular lattice with at most sqrt(3^n)
subdivisions of each outer side, including all three coordinates of all vertices. -/
theorem integer_vertex_grid {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v≠(fun x=>x+w) '' T u)
    (t : ∀ v, OrientedTile b (T v)) :
    ∃ (D : ℕ) (w : Fin n → ℤ) (a : Fin 3 → Fin n → ℤ), 0<D ∧ D^2≤3^n ∧
      (∀ v, (D : ℝ)*(t v).signedWidth=w v) ∧
      (∀ i v,(D : ℝ)*(t v).level i=a i v) ∧
      (∀ v i j,(D : ℝ)*b.coord i ((t v).vertex j)=
        (((a i v)+(if i=j then w v else 0) : ℤ) : ℝ)) ∧
      (∀ v (x : Plane), x∈T v ↔ if 0<w v then ∀ i,(a i v : ℝ)≤D*b.coord i x
        else ∀ i,D*b.coord i x≤(a i v : ℝ)) := by
  obtain ⟨P,_,pw⟩ := partition_profile_realizes b shape cov dis per t
  obtain ⟨D,w,hD,cap,ints⟩ := P.small_integer_grid
  rw [pw] at ints
  have wi (v) : (D : ℝ)*(t v).signedWidth=w v := ints v
  obtain ⟨a,ha,vtx,mem⟩ := vertex_grid_at b shape cov dis t w hD wi
  exact ⟨D,w,a,hD,cap,wi,ha,vtx,mem⟩

end TriLower
