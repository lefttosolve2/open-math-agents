import WidthJump
open Set MeasureTheory OMA.S_oeis_a290653
namespace TriLower

abbrev OrientedTile (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) :=
  UpTriangle b T ⊕ DownTriangle b T

namespace OrientedTile
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
def upright : OrientedTile b T → Bool := Sum.elim (fun _ => true) (fun _ => false)
def width : OrientedTile b T → ℝ := Sum.elim UpTriangle.g DownTriangle.g
def level (t : OrientedTile b T) (i : Fin 3) : ℝ := t.elim (fun U => U.a i) (fun D => D.a i)

theorem width_pos (t : OrientedTile b T) : 0 < t.width := by
  cases t with
  | inl U => exact U.pos
  | inr D => exact D.pos

private theorem sum_three (f : Fin 3 → ℝ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ x,f x = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

theorem volume_slice (t : OrientedTile b T) {i j : Fin 3} (ij : i≠j) (h : ℝ) :
    volume.real (slice b i j h T) = sectionWidth t.upright (t.level i) t.width h := by
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i≠k ∧ j≠k := by fin_cases i <;> fin_cases j <;> decide
  cases t with
  | inl U =>
    change _ = if U.a i ≤ h then max (U.a i+U.g-h) 0 else 0
    by_cases hh : U.a i ≤ h
    · rw [if_pos hh,U.slice_eq ij ik jk hh,Real.volume_real_Icc]
      have eq := U.sum_lower
      rw [sum_three U.a ij ik jk] at eq
      congr 1
      linarith
    · rw [if_neg hh,U.slice_empty i j (lt_of_not_ge hh)]
      simp
  | inr D =>
    change _ = if h ≤ D.a i then max (h-D.a i+D.g) 0 else 0
    by_cases hh : h ≤ D.a i
    · rw [if_pos hh,D.slice_eq ij ik jk hh,Real.volume_real_Icc]
      have eq := D.sum_upper
      rw [sum_three D.a ij ik jk] at eq
      congr 1
      linarith
    · rw [if_neg hh,D.slice_empty i j (lt_of_not_ge hh)]
      simp

end OrientedTile

/-- Across every positive internal level, the total width of upward bases equals the
total width of downward bases. At level zero the excess upward width is one. -/
theorem signed_edge_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v)) (cov : (⋃ v,T v) = convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (tiles : ∀ v, OrientedTile b (T v)) (i : Fin 3) (h : ℝ) :
    (∑ v, if (tiles v).level i=h then
        (if (tiles v).upright then (tiles v).width else -(tiles v).width) else 0) =
      if h=0 then 1 else 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨E,hE,hs⟩ := regular_slice_total b hj.symm shape cov dis
  let outer : UpTriangle b (convexHull ℝ (range b)) :=
    ⟨b,fun _ => 0,1,by norm_num,rfl,by intro k l; simp [b.coord_apply]⟩
  let O : OrientedTile b (convexHull ℝ (range b)) := Sum.inl outer
  apply width_balance_of_regular_sum _ _ _ (fun v => (tiles v).width_pos.le) hE
  intro x hx
  have e := hs x hx
  simp_rw [OrientedTile.volume_slice (tiles _) hj.symm,OrientedTile.volume_slice O hj.symm] at e
  exact e

end TriLower
