import VertexGrid
import FiveDownEdges
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

structure AxisFlowData {n : ℕ} (scale : ℕ) (width : Fin n→ℤ) (start : Fin n→ℤ) : Prop where
  bounds : ∀ v, 0≤ start v ∧ start v< scale ∧ 0≤ start v+width v ∧ start v+width v≤ scale
  edge : ∀ h, (∑ v,if start v=h then width v else 0)=if h=0 then (scale:ℤ) else 0
  degree : ∀ h, ((Finset.univ.filter (fun v=>start v+width v=h)).card:ℤ)-
    (Finset.univ.filter (fun v=>start v=h)).card=(if (scale:ℤ)=h then 1 else 0)-(if 0=h then 1 else 0)
  outer : 2≤(Finset.univ.filter (fun v => start v=0)).card

theorem axis_flow_of_tiling {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n→Set Plane} {s : Fin n→ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (tile : ∀ v, OrientedTile b (T v)) {D : ℕ} (pd : 0<D) (w : Fin n→ℤ) (a : Fin n→ℤ) (i : Fin 3)
    (wi : ∀ v, (D:ℝ)*(tile v).signedWidth=w v) (ai : ∀ v,(D:ℝ)*(tile v).level i=a v)
    (owner : Fin 3 ↪ Fin n) (corner : ∀ j,b j∈T (owner j)) : AxisFlowData D w a := by
  classical
  have pd' : (0:ℝ)<D := by exact_mod_cast pd
  have sub (v) : T v⊆convexHull ℝ (range b) := cov ▸ subset_iUnion T v
  have bounds (v) := (tile v).level_bounds (sub v) i
  have apex (v) : (D:ℝ)*((tile v).level i+(tile v).signedWidth)=(a v+w v:ℤ) := by
    rw [mul_add,ai,wi,Int.cast_add]
  have scale_eq {x : ℝ} {z h : ℤ} (H : (D:ℝ)*x=z) : x=(h:ℝ)/D ↔ z=h := by
    rw [eq_div_iff pd'.ne',mul_comm,H,Int.cast_inj]
  have zero (h : ℤ) : (h:ℝ)/D=0 ↔ h=0 := by simp [pd'.ne']
  have terminal (h : ℤ) : 1=(h:ℝ)/D ↔ (D:ℤ)=h := by
    apply scale_eq
    simp
  constructor
  · intro v
    have base : (tile v).level i<1 := by
      cases eq : tile v with
      | inl U =>
        have h := (bounds v).2.2
        rw [eq] at h
        change U.a i+U.g≤1 at h
        change U.a i<1
        linarith [U.pos]
      | inr V => exact (V.upper_inside (sub v) i).2
    have s0 := mul_nonneg pd'.le (bounds v).1.1
    have s1 := mul_lt_mul_of_pos_left base pd'
    have t0 := mul_nonneg pd'.le (bounds v).2.1
    have t1 := mul_le_mul_of_nonneg_left (bounds v).2.2 pd'.le
    rw [ai] at s0 s1
    rw [apex] at t0 t1
    rw [mul_one] at s1 t1
    exact ⟨by exact_mod_cast s0,by exact_mod_cast s1,by exact_mod_cast t0,by exact_mod_cast t1⟩
  · intro h
    have H := signed_edge_balance b shape cov dis tile i ((h:ℝ)/D)
    change (∑ v, if (tile v).level i=(h:ℝ)/D then (tile v).signedWidth else 0)=_ at H
    simp_rw [scale_eq (ai _)] at H
    simp only [zero] at H
    have he := congrArg (fun r : ℝ => (D:ℝ)*r) H
    simp only [Finset.mul_sum,mul_ite,mul_zero,mul_one,wi] at he
    exact_mod_cast he
  · intro h
    have H := signed_apex_balance b shape cov dis tile i ((h:ℝ)/D)
    simp_rw [scale_eq (ai _),scale_eq (apex _)] at H
    simp only [terminal,show (0:ℝ)=(h:ℝ)/D ↔ (0:ℤ)=h by simpa [eq_comm] using zero h] at H
    simpa only [Finset.sum_boole] using (show
      ((∑ v,if a v+w v=h then (1:ℤ) else 0)-(∑ v,if a v=h then (1:ℤ) else 0))=
      (if (D:ℤ)=h then 1 else 0)-(if (0:ℤ)=h then 1 else 0) from by exact_mod_cast H)
  · obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3,i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
    have z (l) (il : i≠l) : a (owner l)=0 := by
      have eq := ((tile _).corner_iff (sub _) l).mp (corner l) i il
      have H := ai (owner l)
      rw [eq,mul_zero] at H
      exact_mod_cast H.symm
    have inc : {owner j,owner k}⊆ Finset.univ.filter (fun v => a v=0) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hh
      · simp [z j ij]
      · obtain rfl := Finset.mem_singleton.mp hh
        simp [z k ik]
    have bound := Finset.card_le_card inc
    simpa [owner.injective.ne jk] using bound

end TriLower
