import AxisCatalogueData
namespace TriLower

/-- At a common scale, the three base coordinates of a tile sum to the outer
side minus its signed width. -/
def axisRowsFit (x y z : AxisRow) : Bool :=
  (List.range x.width.length).all fun v =>
    x.width.getD v 0 + x.base.getD v 0 + y.base.getD v 0 + z.base.getD v 0 == (x.denom : ℤ)

def axisKeyEq (x y : AxisRow) : Bool := x.denom==y.denom && x.width==y.width

def catalogFits (rows : List AxisRow) : Bool := rows.any fun x =>
  let same := rows.filter (axisKeyEq x)
  same.any fun y => same.any fun z => axisRowsFit x y z

def axisRatKeyEq (x y : AxisRow) : Bool :=
  x.width.map (fun (w : ℤ) => w*y.denom) == y.width.map (fun (w : ℤ) => w*x.denom)

def catalogIsPrimitive (rows : List AxisRow) : Bool := rows.all fun x =>
  rows.all fun y => axisKeyEq x y || !axisRatKeyEq x y

private theorem catalogFits_of_rows {rows : List AxisRow} {x y z : AxisRow}
    (hx : x∈rows) (hy : y∈rows) (hz : z∈rows) (hxy : axisKeyEq x y=true)
    (hxz : axisKeyEq x z=true) (ok : axisRowsFit x y z=true) : catalogFits rows=true := by
  apply List.any_eq_true.mpr
  refine ⟨x,hx,List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,hxy⟩,?_⟩⟩
  exact List.any_eq_true.mpr ⟨z,List.mem_filter.mpr ⟨hz,hxz⟩,ok⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem rows_do_not_fit (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) :
    catalogFits (axisCatalog n)=false := by
  rcases hn with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem rows_are_primitive (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) :
    catalogIsPrimitive (axisCatalog n)=true := by
  rcases hn with rfl|rfl|rfl <;> decide +kernel

theorem axis_catalog_key_unique {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14) {x y : AxisRow}
    (hx : x∈axisCatalog n) (hy : y∈axisCatalog n) (rat : axisRatKeyEq x y=true) :
    x.denom=y.denom ∧ x.width=y.width := by
  have h := (List.all_eq_true.mp (List.all_eq_true.mp (rows_are_primitive n hn) x hx)) y hy
  simpa [rat,axisKeyEq] using h

private theorem getD_fn {n : ℕ} (a : Fin n→ℤ) (v : ℕ) (hv : v<n) :
    (List.ofFn a).getD v 0=a ⟨v,hv⟩ := by simp [List.getD,hv]

theorem no_axis_catalog_triple {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14)
    (D : ℕ) (w : Fin n→ℤ) (a : Fin 3→Fin n→ℤ)
    (mem : ∀ i, (⟨D,List.ofFn w,List.ofFn (a i)⟩ : AxisRow)∈axisCatalog n)
    (sum : ∀ v,w v+∑ i,a i v=D) : False := by
  let q (i : Fin 3) : AxisRow := ⟨D,List.ofFn w,List.ofFn (a i)⟩
  have fit : axisRowsFit (q 0) (q 1) (q 2)=true := by
    apply List.all_eq_true.mpr
    intro v hv
    have h : v<n := by simpa [q] using hv
    have s := sum ⟨v,h⟩
    rw [Fin.sum_univ_three] at s
    simp only [q,getD_fn _ v h,beq_iff_eq]
    linarith
  have yes := catalogFits_of_rows (mem 0) (mem 1) (mem 2) (by simp [axisKeyEq]) (by simp [axisKeyEq]) fit
  rw [rows_do_not_fit n hn] at yes
  contradiction

theorem no_axis_catalog_normalized_triple {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14)
    (D : Fin 3→ℕ) (w a : Fin 3→Fin n→ℤ)
    (mem : ∀ i, (⟨D i,List.ofFn (w i),List.ofFn (a i)⟩ : AxisRow)∈axisCatalog n)
    (same : ∀ i v,w i v*D 0=w 0 v*D i)
    (positive : ∀ i,0<D i)
    (sum : ∀ v,(w 0 v : ℝ)/(D 0)+∑ i,(a i v:ℝ)/(D i)=1) : False := by
  let q (i : Fin 3) : AxisRow := ⟨D i,List.ofFn (w i),List.ofFn (a i)⟩
  have equal (i : Fin 3) : D i=D 0 ∧ w i=w 0 := by
    have key : axisRatKeyEq (q i) (q 0)=true := by
      simp only [axisRatKeyEq,q,List.map_ofFn,beq_iff_eq]
      apply congrArg List.ofFn
      funext v
      exact same i v
    obtain ⟨d,ww⟩ := axis_catalog_key_unique hn (mem i) (mem 0) key
    exact ⟨d,List.ofFn_inj.mp ww⟩
  apply no_axis_catalog_triple hn (D 0) (w 0) a
  · intro i; simpa only [(equal i).1,(equal i).2] using mem i
  · intro v
    have h := sum v
    simp_rw [fun i => (equal i).1] at h
    rw [←Finset.sum_div,←add_div,div_eq_iff (by exact_mod_cast (positive 0).ne' : (D 0 : ℝ)≠0),one_mul] at h
    exact_mod_cast h

end TriLower
