import MarkedDissection

/-! A Euclidean triangle has three corner incidences. Six distinct incidences are
required at every marked sixfold point, and an outer corner consumes one more. -/

open Set OMA.S_oeis_a290653
namespace TriLower

/-- In any equilateral dissection with real side lengths, k distinct points incident
to six distinct tile vertices require at least 2k+1 tiles. -/
theorem sixfold_incidence_bound {n k : ℕ} {L : ℝ} {S : Set Plane} {side : Fin n → ℝ}
    {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (side i) (T i)) (cover : (⋃ i, T i) = S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ a, p j ∈ (T (J a)).extremePoints ℝ) : 2*k+1 ≤ n := by
  classical
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  have subset (i : Fin n) : T i ⊆ convexHull ℝ {A,B,C} := cover ▸ subset_iUnion T i
  have outerA : A ∈ convexHull ℝ {A,B,C} := subset_convexHull ℝ _ (by simp)
  obtain ⟨owner,owns⟩ := Set.mem_iUnion.mp (cover ▸ outerA)
  have only (i j : Fin n) (hi : A ∈ T i) (hj : A ∈ T j) : i=j := by
    by_contra ne
    let basis := triangleBasis (equilateral_independent hL hAB hBC hCA)
    have range_eq : Set.range basis = {A,B,C} := triangleBasis_range _
    obtain ⟨s,hs,_,is⟩ := corner_shape hL hAB hBC hCA (shape i) (subset i) hi
    obtain ⟨t,ht,_,jt⟩ := corner_shape hL hAB hBC hCA (shape j) (subset j) hj
    have different := apart i j ne
    rw [is,jt,←range_eq] at different
    exact same_corner_overlap basis (0 : Fin 3) hs ht different
  have triangle (i : Fin n) : ∃ a b c : Plane, T i = convexHull ℝ {a,b,c} := by
    obtain ⟨_,a,b,c,_,_,_,eq⟩ := shape i
    exact ⟨a,b,c,eq⟩
  choose a b c hull using triangle
  let point (r : Fin n × Fin 3) := ![a r.1,b r.1,c r.1] r.2
  have encode {z : Plane} {i : Fin n} (hz : z ∈ ({a i,b i,c i} : Set Plane)) :
      ∃ r : Fin 3, point (i,r) = z := by
    rcases hz with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  choose J vertex using six
  have code (j : Fin k) (u : Fin 6) : ∃ r : Fin 3, point (J j u,r) = p j := by
    apply encode
    exact extremePoints_convexHull_subset (hull _ ▸ vertex j u)
  choose corner corner_eq using code
  let put (r : Fin k × Fin 6) : Fin n × Fin 3 := (J r.1 r.2,corner r.1 r.2)
  have put_point (i : Fin k × Fin 6) : point (put i) = p i.1 := corner_eq _ _
  have injective : Function.Injective put := by
    rintro ⟨i,u⟩ ⟨j,w⟩ same
    have ij : i=j := p.injective ((put_point _).symm.trans ((congrArg point same).trans (put_point _)))
    subst j
    have uw : u=w := (J i).injective (congrArg Prod.fst same)
    exact Prod.ext rfl uw
  have unmarked (j : Fin k) : p j ≠ A := by
    intro eq
    have h0 : A ∈ T (J j 0) := eq ▸ extremePoints_subset (vertex j 0)
    have h1 : A ∈ T (J j 1) := eq ▸ extremePoints_subset (vertex j 1)
    have bad := (J j).injective (only _ _ h0 h1)
    exact (by decide : (0 : Fin 6) ≠ 1) bad
  have gen := vertex_of_mem hL hAB hBC hCA (hull owner ▸ subset owner) (hull owner ▸ owns)
  have mem : A ∈ ({a owner,b owner,c owner} : Set Plane) := gen
  obtain ⟨r,atA⟩ := encode mem
  have missed : ¬ Function.Surjective put := by
    intro onto
    obtain ⟨i,hi⟩ := onto (owner,r)
    exact unmarked i.1 ((put_point i).symm.trans ((congrArg point hi).trans atA))
  have count := Fintype.card_lt_of_injective_not_surjective put injective missed
  simp only [Fintype.card_prod,Fintype.card_fin] at count
  omega

/-- The incidence upper bound applies to any witness of `HasManySixfoldVertices`. -/
theorem HasManySixfoldVertices.incidence_bound {n k : ℕ} (h : HasManySixfoldVertices n k) : 2*k+1 ≤ n := by
  classical
  obtain ⟨D,S,s,T,outer,shape,cover,apart,_,p,six⟩ := h
  apply sixfold_incidence_bound outer shape cover apart p
  intro j
  let I := {i : Fin n // p j ∈ (T i).extremePoints ℝ}
  have card : Fintype.card I = 6 := by simpa [I,Nat.card_eq_fintype_card] using six j
  let e : Fin 6 ≃ I := (Fintype.equivFinOfCardEq card).symm
  exact ⟨⟨fun u => (e u).val,fun i l eq => e.injective (Subtype.ext eq)⟩,fun u => (e u).property⟩

end TriLower
