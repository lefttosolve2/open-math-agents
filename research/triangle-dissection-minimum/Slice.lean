import DownTriangle
open Set OMA.S_oeis_a290653
namespace TriLower

/-- The cross section at a fixed barycentric height, measured in a second coordinate. -/
def slice (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) (T : Set Plane) : Set ℝ :=
  {u | ∃ p ∈ T, b.coord i p = h ∧ b.coord j p = u}

private theorem third_coord (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p : Plane) :
    b.coord k p = 1-b.coord i p-b.coord j p := by
  have s := b.sum_coord_apply_eq_one p
  rw [Fin.sum_univ_three] at s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

private theorem coordinates_point (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i ≠ j)
    (x y : ℝ) : ∃ p : Plane, b.coord i p=x ∧ b.coord j p=y := by
  let w (t : Fin 3) := if t=i then x else if t=j then y else 1-x-y
  have total : ∑ t,w t = 1 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all [w] <;> ring
  let p := Finset.univ.affineCombination ℝ b w
  have v (t) : b.coord t p = w t := b.coord_apply_combination_of_mem (Finset.mem_univ _) total
  exact ⟨p,by simp [v,w],by simp [v,w,ij.symm]⟩

theorem UpTriangle.slice_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) {h : ℝ}
    (hh : U.a i ≤ h) : slice b i j h T = Icc (U.a j) (1-h-U.a k) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    have c := third_coord b ij ik jk p
    obtain h := (U.mem_iff p).1 hp
    exact ⟨hj ▸ h j, by linarith [h k]⟩
  · rintro ⟨hy0,hy1⟩
    obtain ⟨p,hi,hj⟩ := coordinates_point b ij h y
    have c := third_coord b ij ik jk p
    refine ⟨p,(U.mem_iff p).2 ?_,hi,hj⟩
    intro l
    have hl : l=i ∨ l=j ∨ l=k := by omega
    rcases hl with rfl|rfl|rfl <;> linarith

theorem DownTriangle.slice_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) {h : ℝ}
    (hh : h ≤ D.a i) : slice b i j h T = Icc (1-h-D.a k) (D.a j) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    have c := third_coord b ij ik jk p
    obtain h := (D.mem_iff p).1 hp
    exact ⟨by linarith [h k],hj ▸ h j⟩
  · rintro ⟨hy0,hy1⟩
    obtain ⟨p,hi,hj⟩ := coordinates_point b ij h y
    have c := third_coord b ij ik jk p
    refine ⟨p,(D.mem_iff p).2 ?_,hi,hj⟩
    intro l
    have hl : l=i ∨ l=j ∨ l=k := by omega
    rcases hl with rfl|rfl|rfl <;> linarith

theorem UpTriangle.slice_empty {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) (i j : Fin 3) {h : ℝ} (hh : h < U.a i) : slice b i j h T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,hp,hi,_⟩
  exact hh.not_ge (hi ▸ (U.mem_iff p).1 hp i)

theorem DownTriangle.slice_empty {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (i j : Fin 3) {h : ℝ} (hh : D.a i < h) : slice b i j h T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,hp,hi,_⟩
  exact hh.not_ge (hi ▸ (D.mem_iff p).1 hp i)

end TriLower
