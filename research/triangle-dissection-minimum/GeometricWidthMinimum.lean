import AxisWidthObstruction
import AxisFlowData
import WidthMomentMinimum

/-! The signed physical widths and their first-coordinate base heights produce
a single-axis integer flow at the original side length of the outer triangle. -/

open Finset Set OMA.S_oeis_a290653
namespace TriLower

/-- Reading the distinct widths at every base height gives a row system.
The tip balance forces a further occupied row except at the outer endpoint. -/
theorem axis_width_system_of_flow {n D : ℕ} {w a : Fin n → ℤ} (flow : AxisFlowData D w a)
    (inj : Function.Injective w) {W : List ℤ} (supplied : ∀ v, w v ∈ W) :
    Nonempty (AxisWidthSystem D W) := by
  classical
  let fiber (h : ℤ) := Finset.univ.filter fun v => a v=h
  let row (h : ℤ) := (fiber h).image w
  have mem (h z : ℤ) : z ∈ row h ↔ ∃ v, a v=h ∧ w v=z := by
    simp only [row,fiber,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨⟨row,?_,?_,?_,?_,?_⟩⟩
  · intro h z hz
    obtain ⟨v,_,rfl⟩ := (mem h z).mp hz
    exact supplied v
  · intro h k z hz kz
    obtain ⟨u,hu,uw⟩ := (mem h z).mp hz
    obtain ⟨v,hv,vw⟩ := (mem k z).mp kz
    obtain rfl := inj (uw.trans vw.symm)
    exact hu.symm.trans hv
  · intro h z hz
    obtain ⟨v,rfl,rfl⟩ := (mem h z).mp hz
    exact (flow.bounds v).2.2
  · intro h
    calc (row h).sum id = ∑ v∈fiber h, w v := Finset.sum_image inj.injOn
      _ = _ := by simpa only [fiber,Finset.sum_filter] using flow.edge h
  · intro h z hz different
    obtain ⟨v,hv,hw⟩ := (mem h z).mp hz
    have incoming : 0 < (Finset.univ.filter (fun u => a u+w u=h+z)).card :=
      Finset.card_pos.mpr ⟨v,by simp [hv,hw]⟩
    have bal := flow.degree (h+z)
    rw [if_neg different.symm] at bal
    have outgoing : 0 < (fiber (h+z)).card := by
      dsimp only [fiber]
      split at bal <;> omega
    obtain ⟨u,inFiber⟩ := Finset.card_pos.mp outgoing
    exact ⟨w u,Finset.mem_image_of_mem w inFiber⟩

/-- At the physical integer outer side, the same signed widths satisfy the
moment identities and the axis flow equations simultaneously. -/
theorem integral_tiles_axis_flow_at {n D : ℕ} (hn : 2 ≤ n) {S : Set Plane}
    {side : Fin n → ℕ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle (D:ℝ) S) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ w a : Fin n → ℤ, Function.Injective w ∧ (∀ i, w i ≠ 0) ∧
      (∑ i, w i) = D ∧ (∑ i, (w i)^2) = (D:ℤ)^2 ∧ AxisFlowData D w a := by
  classical
  obtain ⟨hD,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  let b := triangleBasis (equilateral_independent hD hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have cov : (⋃ i,T i)=convexHull ℝ (range b) := cover.trans (by rw [hr])
  have hv (i : Fin 3) : b i ∈ convexHull ℝ {A,B,C} := subset_convexHull ℝ _ (hr ▸ mem_range_self i)
  have hdv (i j : Fin 3) (ne : i ≠ j) : dist (b i) (b j) = D := by
    fin_cases i <;> fin_cases j <;> simp_all [b,dist_comm] <;> exact (dist_comm _ _).trans hCA
  obtain ⟨f,fi,corner⟩ := corner_owners hn ⟨hD,A,B,C,hAB,hBC,hCA,rfl⟩ shape cover dis b hv hdv
  obtain ⟨t,ht,_,eq⟩ := corner_shape hD hAB hBC hCA (shape (f 0)) (cover ▸ subset_iUnion T _) (corner 0)
  rw [←hr] at eq
  have orient := orientations_of_tiling b shape cov dis ht.ne' eq
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if hu : Nonempty (UpTriangle b (T v)) then Sum.inl hu.some else Sum.inr ((orient v).resolve_left hu).some
  obtain ⟨P,_,pw⟩ := partition_profile_realizes b shape cov dis per tile
  let w (v : Fin n) : ℤ := if 0 ≤ (tile v).signedWidth then (side v:ℤ) else -(side v:ℤ)
  have wi (v : Fin n) : (D:ℝ)*(tile v).signedWidth = (w v:ℝ) := by
    have metric := (tile v).metric_width hD hdv (shape v)
    by_cases h : 0 ≤ (tile v).signedWidth
    · simpa only [w,if_pos h,Int.cast_natCast,abs_of_nonneg h,mul_comm] using metric
    · rw [abs_of_neg (lt_of_not_ge h)] at metric
      simp only [w,if_neg h,Int.cast_neg,Int.cast_natCast]
      linarith
  have inj : Function.Injective w := by
    intro u v same
    apply P.distinct
    simp only [pw]
    exact mul_left_cancel₀ hD.ne' ((wi u).trans (same ▸ (wi v).symm))
  have nz (v) : w v ≠ 0 := by
    intro eq
    have z := wi v
    rw [eq,Int.cast_zero] at z
    exact (mul_ne_zero hD.ne' (tile v).signed_ne_zero) z
  have sum := P.total_signed
  have energy := P.area
  rw [pw] at sum energy
  have sumw : ∑ v, (w v : ℝ) = (D:ℝ) := by
    simp_rw [←wi,←Finset.mul_sum,sum,mul_one]
  have sumsq : ∑ v,(w v : ℝ)^2 = (D:ℝ)^2 := by
    simp_rw [←wi,mul_pow,←Finset.mul_sum,energy,mul_one]
  have pos : 0 < D := by exact_mod_cast hD
  obtain ⟨a,ha,_,_⟩ := vertex_grid_at b shape cov dis tile w pos wi
  exact ⟨w,a 0,inj,nz,by exact_mod_cast sumw,by exact_mod_cast sumsq,
    axis_flow_of_tiling b shape cov dis tile pos w (a 0) 0 wi (ha 0) ⟨f,fi⟩ corner⟩

/-- Fifteen perfect integral-sided tiles require outer side at least 23. The
unique moment candidate at 22 fails the first-axis balance conditions. -/
theorem fifteen_integral_tiles_outer_lower_twenty_three {L : ℝ} {S : Set Plane} {side : Fin 15 → ℕ} {T : Fin 15 → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ D : ℕ, 23 ≤ D ∧ (D:ℝ)=L := by
  classical
  obtain ⟨D,lo,eq⟩ := fifteen_integral_tiles_outer_lower outer shape cover dis per
  refine ⟨D,?_,eq⟩
  by_contra! bad
  have val : D=22 := by omega
  subst D
  have out22 : IsEquilateralTriangle ((22:ℕ):ℝ) S := eq.symm ▸ outer
  obtain ⟨w,a,inj,nz,ws,ww,flow⟩ := integral_tiles_axis_flow_at (by decide : 2 ≤ 15) out22 shape cover dis per
  let U := Finset.univ.image w
  have card : U.card=15 := by simp [U,Finset.card_image_of_injective _ inj]
  have miss : (0:ℤ) ∉ U := by
    intro mem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    exact nz i hi
  have widths := fifteen_widths_at_twenty_two U card miss
    ((Finset.sum_image inj.injOn).trans ws) ((Finset.sum_image inj.injOn).trans ww)
  apply no_axis_width_system_at_twenty_two (axis_width_system_of_flow flow inj ?_)
  intro v
  have mem : w v ∈ U := Finset.mem_image_of_mem w (Finset.mem_univ _)
  rw [widths] at mem
  have reorder : ({1,2,3,4,5,6,7,8,12,-1,-3,-4,-5,-6,-7} : Finset ℤ) =
      ([12,8,7,6,5,4,3,2,1,-7,-6,-5,-4,-3,-1] : List ℤ).toFinset := by decide
  exact List.mem_toFinset.mp (reorder ▸ mem)

end TriLower
#print axioms TriLower.axis_width_system_of_flow
#print axioms TriLower.integral_tiles_axis_flow_at

#print axioms TriLower.fifteen_integral_tiles_outer_lower_twenty_three
