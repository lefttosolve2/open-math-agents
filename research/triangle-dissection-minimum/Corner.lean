import OMAStatements.S_oeis_a290653

open Set Metric OMA.S_oeis_a290653

namespace TriLower

theorem dist_le_side {L : ℝ} {A B C x y : Plane} (hL : 0 ≤ L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A, B, C}) (hy : y ∈ convexHull ℝ {A, B, C}) :
    dist x y ≤ L := by
  obtain ⟨u,hu,v,hv,h⟩ := convexHull_exists_dist_ge2 hx hy
  apply h.trans
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact hAB.le | exact hBC.le | exact hCA.le | simpa [dist_comm] using hAB.le |
      simpa [dist_comm] using hBC.le | simpa [dist_comm] using hCA.le | simpa using hL

private theorem endpoint_in_generators {L : ℝ} {x y : Plane} {U : Set Plane}
    (hL : L ≠ 0) (h : convexHull ℝ U ⊆ closedBall y L) (hx : x ∈ convexHull ℝ U)
    (hd : dist x y = L) : x ∈ U := by
  have he : x ∈ (closedBall y L).extremePoints ℝ :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall y hL hd
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset h ⟨hx,he⟩)

theorem corner_of_full_distance {L : ℝ} {A B C x y : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A,B,C}) (hy : y ∈ convexHull ℝ {A,B,C})
    (hd : dist x y = L) : x ∈ ({A,B,C} : Set Plane) := by
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA hz hy) hx hd

theorem vertex_of_mem {L : ℝ} {A B C p q r : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hsub : convexHull ℝ {p,q,r} ⊆ convexHull ℝ {A,B,C})
    (hA : A ∈ convexHull ℝ {p,q,r}) : A = p ∨ A = q ∨ A = r := by
  have hB : B ∈ convexHull ℝ ({A,B,C} : Set Plane) := subset_convexHull ℝ _ (by simp)
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA (hsub hz) hB) hA hAB

theorem tile_eq_of_full_distance {L s : ℝ} {S T : Set Plane}
    (hS : IsEquilateralTriangle L S) (hT : IsEquilateralTriangle s T)
    (hsub : T ⊆ S) {x y : Plane} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y = L) : T = S := by
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have hvert : ({p,q,r} : Set Plane) ⊆ convexHull ℝ {p,q,r} := subset_convexHull ℝ _
  have hp := hvert (show p ∈ ({p,q,r} : Set Plane) by simp)
  have hq := hvert (show q ∈ ({p,q,r} : Set Plane) by simp)
  have hr := hvert (show r ∈ ({p,q,r} : Set Plane) by simp)
  have h1 := dist_le_side hs.le hpq hqr hrp hx hy
  have h2 := dist_le_side hL.le hAB hBC hCA (hsub hp) (hsub hq)
  have hsL : s = L := by linarith
  rw [hsL] at hpq hqr hrp
  have hp' := corner_of_full_distance hL hAB hBC hCA (hsub hp) (hsub hq) hpq
  have hq' := corner_of_full_distance hL hAB hBC hCA (hsub hq) (hsub hr) hqr
  have hr' := corner_of_full_distance hL hAB hBC hCA (hsub hr) (hsub hp) hrp
  have hpq' : p ≠ q := dist_pos.mp (hpq ▸ hL)
  have hqr' : q ≠ r := dist_pos.mp (hqr ▸ hL)
  have hrp' : r ≠ p := dist_pos.mp (hrp ▸ hL)
  congr 1
  ext z
  simp only [mem_insert_iff,mem_singleton_iff] at hp' hq' hr' ⊢
  grind

theorem equilateral_independent {L : ℝ} {A B C : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    AffineIndependent ℝ ![A, B, C] := by
  apply affineIndependent_iff_not_collinear_set.2
  intro hc
  have hAC : dist A C = L := (dist_comm _ _).trans hCA
  have hBA : dist B A = L := (dist_comm _ _).trans hAB
  have hCB : dist C B = L := (dist_comm _ _).trans hBC
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h <;> linarith [h.dist_add_dist]

theorem equilateral_interior_nonempty {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T) :
    (interior T).Nonempty := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,rfl⟩ := hT
  have hind := equilateral_independent hs hAB hBC hCA
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.2
  have hspan := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [Plane])
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hspan

theorem proper_tile {n : ℕ} (hn : 2 ≤ n) {S : Set Plane} {side : Fin n → ℕ}
    {T : Fin n → Set Plane} (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i : Fin n) :
    T i ≠ S := by
  let := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hsub : T j ⊆ S := hu ▸ subset_iUnion T j
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty (ht j)
  intro he
  exact Set.disjoint_left.mp (hd j i hj) hx (he ▸ interior_mono hsub hx)

theorem corner_owners {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane}
    {side : Fin n → ℕ} {T : Fin n → Set Plane} (hS : IsEquilateralTriangle L S)
    (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (v : Fin 3 → Plane) (hv : ∀ i, v i ∈ S)
    (hdv : ∀ i j, i ≠ j → dist (v i) (v j) = L) :
    ∃ owner : Fin 3 → Fin n, Function.Injective owner ∧ ∀ i, v i ∈ T (owner i) := by
  have hex (i : Fin 3) : ∃ j, v i ∈ T j := mem_iUnion.mp (hu ▸ hv i)
  choose owner ho using hex
  refine ⟨owner, ?_, ho⟩
  intro i j hij
  by_contra hne
  have hsub : T (owner i) ⊆ S := hu ▸ subset_iUnion T (owner i)
  exact proper_tile hn ht hu hd (owner i)
    (tile_eq_of_full_distance hS (ht _) hsub (ho i) (hij ▸ ho j) (hdv i j hne))

theorem not_two : ¬ HasPerfectDissection 2 := by
  rintro ⟨L,S,side,T,hS,ht,hu,hd,_⟩
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ := hS
  let v : Fin 3 → Plane := ![A,B,C]
  have hv (i : Fin 3) : v i ∈ S := by
    rw [hHull]
    apply subset_convexHull
    fin_cases i <;> simp [v]
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (v i) (v j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [v, dist_comm]
  obtain ⟨o,ho,_⟩ := corner_owners (n := 2) (by decide)
    ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ ht hu hd v hv hdv
  have hc := Fintype.card_le_of_injective o ho
  norm_num at hc

end TriLower
