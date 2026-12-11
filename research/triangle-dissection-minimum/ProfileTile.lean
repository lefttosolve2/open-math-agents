import EdgeBalance
import Three
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower.OrientedTile
variable {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}

def signedWidth (t : OrientedTile b S) : ℝ := if t.upright then t.width else -t.width

def vertex (t : OrientedTile b S) (i : Fin 3) : Plane := t.elim (fun U => U.v i) (fun D => D.v i)

theorem hull (t : OrientedTile b S) : S = convexHull ℝ (range t.vertex) := by
  cases t with
  | inl U => exact U.hull
  | inr D => exact D.hull

theorem vertex_coord (t : OrientedTile b S) (i j : Fin 3) :
    b.coord i (t.vertex j) = t.level i + if i=j then t.signedWidth else 0 := by
  cases t with
  | inl U => exact U.coords i j
  | inr D => exact D.coords i j

theorem signed_ne_zero (t : OrientedTile b S) : t.signedWidth ≠ 0 := by
  cases t with
  | inl U => exact U.pos.ne'
  | inr D => exact neg_ne_zero.mpr D.pos.ne'

theorem level_sum (t : OrientedTile b S) : t.signedWidth + ∑ i,t.level i = 1 := by
  cases t with
  | inl U => change U.g + ∑ i,U.a i = 1; rw [U.sum_lower]; ring
  | inr D => change -D.g + ∑ i,D.a i = 1; rw [D.sum_upper]; ring

theorem level_nonneg (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    0 ≤ t.level i := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hm : t.vertex j ∈ S := (Set.ext_iff.mp t.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
  have h := sub hm
  rw [b.convexHull_eq_nonneg_coord] at h
  simpa [t.vertex_coord,Ne.symm hj] using h i

theorem vertex_bounds (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i j : Fin 3) :
    b.coord i (t.vertex j) ∈ Icc (0:ℝ) 1 := by
  have hm : t.vertex j ∈ S := (Set.ext_iff.mp t.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j))
  have hc := sub hm
  rw [b.convexHull_eq_nonneg_coord] at hc
  have total := b.sum_coord_apply_eq_one (t.vertex j)
  rw [Fin.sum_univ_three] at total
  exact ⟨hc i, by fin_cases i <;> dsimp <;> linarith [hc 0,hc 1,hc 2]⟩

theorem level_bounds (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    t.level i ∈ Icc (0:ℝ) 1 ∧ t.level i+t.signedWidth ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨by simpa [t.vertex_coord,Ne.symm hj] using t.vertex_bounds sub i j,
    by simpa [t.vertex_coord] using t.vertex_bounds sub i i⟩

theorem corner_iff (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    b i ∈ S ↔ ∀ j, j≠i → t.level j=0 := by
  have bounds (j) := t.level_bounds sub j
  cases t with
  | inl U =>
    change b i ∈ S ↔ ∀ j,j≠i → U.a j=0
    rw [U.mem_iff]
    constructor
    · intro h j ne
      exact le_antisymm (by simpa [b.coord_apply,ne] using h j) (bounds j).1.1
    · intro h j
      by_cases ne : j=i
      · simpa [ne,b.coord_apply] using (show U.a i ≤ 1 from (bounds i).1.2)
      · simp [h j ne,b.coord_apply,ne]
  | inr D =>
    change b i ∈ S ↔ ∀ j,j≠i → D.a j=0
    obtain ⟨j,k,ji,ki,jk⟩ : ∃ j k : Fin 3,j≠i ∧ k≠i ∧ j≠k := by fin_cases i <;> decide
    have non (o) : D.g≤D.a o := by
      have H : 0≤ D.a o + -D.g := (bounds o).2.1
      linarith
    have sum : D.a i+D.a j+D.a k=1+D.g := by
      have e := D.sum_upper
      rw [Fin.sum_univ_three] at e
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    constructor
    · intro h
      have hi := (D.mem_iff _).1 h i
      rw [b.coord_apply,if_pos rfl] at hi
      exfalso
      linarith [non j,non k,D.pos]
    · intro h
      exfalso
      linarith [h j ji,non j,D.pos]

theorem translate_of_equal_signed_width (u : OrientedTile b S) (t : OrientedTile b T)
    (eq : u.signedWidth = t.signedWidth) : ∃ w : Plane, T=(fun x=>x+w) '' S := by
  let w := t.vertex 0 - u.vertex 0
  have move (j : Fin 3) : u.vertex j+w=t.vertex j := by
    apply b.ext_elem
    intro i
    have m := (b.coord i).map_vadd (u.vertex j) (t.vertex 0 -ᵥ u.vertex 0)
    rw [AffineMap.linearMap_vsub] at m
    change b.coord i (w+u.vertex j) = (b.coord i (t.vertex 0)-b.coord i (u.vertex 0))+b.coord i (u.vertex j) at m
    rw [add_comm _ w,m,t.vertex_coord,t.vertex_coord,u.vertex_coord,u.vertex_coord,eq]
    ring
  refine ⟨w,?_⟩
  let F := scaleAt 1 w
  have fe : (fun x : Plane => x+w) = F := by funext x; change _=(1:ℝ) • x+w; simp
  rw [fe,t.hull,u.hull,image_convexHull,←range_comp]
  congr 1
  apply congrArg range
  funext j
  change t.vertex j=(1:ℝ) • u.vertex j+w
  simpa using (move j).symm

end TriLower.OrientedTile
