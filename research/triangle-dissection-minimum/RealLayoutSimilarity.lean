import RealDissectionGrid

open Set OMA.S_oeis_a290653
namespace TriLower

/-- Equal normalized layouts give a single Euclidean similarity carrying
each labeled tile to its mate, with the ratio of outer sides as scale. -/
theorem similarity_of_equal_real_layouts {n : ℕ} (b c : AffineBasis (Fin 3) ℝ Plane)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (sidesB : ∀ i j : Fin 3, i≠j → dist (b i) (b j)=L)
    (sidesC : ∀ i j : Fin 3, i≠j → dist (c i) (c j)=M)
    {T U : Fin n → Set Plane}
    (same : (fun v => (fun x i => b.coord i x) '' T v) =
      (fun v => (fun x i => c.coord i x) '' U v)) :
    ∃ e : Plane ≃ Plane, (∀ x y, L * dist (e x) (e y) = M * dist x y) ∧
      ∀ v, e '' T v = U v := by
  let f (b c : AffineBasis (Fin 3) ℝ Plane) (x : Plane) :=
    Finset.univ.affineCombination ℝ c (fun i => b.coord i x)
  have coords (b c : AffineBasis (Fin 3) ℝ Plane) (x : Plane) (i : Fin 3) :
      c.coord i (f b c x) = b.coord i x :=
    c.coord_apply_combination_of_mem (Finset.mem_univ _) (b.sum_coord_apply_eq_one _)
  let e : Plane ≃ Plane := ⟨f b c,f c b,
    fun x => b.ext_elem (fun i => (coords c b _ i).trans (coords b c x i)),
    fun x => c.ext_elem (fun i => (coords b c _ i).trans (coords c b x i))⟩
  have ec (x : Plane) (i : Fin 3) : c.coord i (e x) = b.coord i x := coords b c x i
  refine ⟨e,?_,?_⟩
  · intro x y
    have hb := equilateral_dist_sq b L sidesB x y
    have hc := equilateral_dist_sq c M sidesC (e x) (e y)
    simp only [ec] at hc
    apply (sq_eq_sq₀ (mul_nonneg hL.le dist_nonneg) (mul_nonneg hM.le dist_nonneg)).mp
    linear_combination (L^2/2)*hc - (M^2/2)*hb
  · intro v
    have inj : Function.Injective (fun (x : Plane) i => c.coord i x) :=
      fun _ _ h => c.ext_elem (congrFun h)
    apply Set.image_injective.mpr inj
    calc
      (fun x i => c.coord i x) '' (e '' T v) = (fun x i => b.coord i x) '' T v := by
        rw [Set.image_image]
        exact Set.image_congr (fun x _ => funext (ec x))
      _ = _ := congrFun same v

/-- Any family of pairwise non-similar real perfect tilings of a fixed order
injects into the finite catalog code type, even with arbitrary outer triangles. -/
theorem nonsimilar_real_tilings_embed {ι : Type*} {n : ℕ} {L : ι → ℝ} {S : ι → Set Plane}
    {side : ι → Fin n → ℝ} {T : ι → Fin n → Set Plane}
    (outer : ∀ u, IsEquilateralTriangle (L u) (S u))
    (shape : ∀ u i, IsEquilateralTriangle (side u i) (T u i))
    (cover : ∀ u, (⋃ i,T u i)=S u)
    (dis : ∀ u i j, i≠j → Disjoint (interior (T u i)) (interior (T u j)))
    (per : ∀ u i j, i≠j → ∀ v : Plane, T u j≠(fun x=>x+v) '' T u i)
    (separate : ∀ u v, (∃ e : Plane ≃ Plane, (∀ x y, L u * dist (e x) (e y) = L v * dist x y) ∧
      ∀ j, e '' T u j=T v j) → u=v) : Nonempty (ι ↪ RealLayoutCode n) := by
  classical
  have representation (u : ι) : ∃ b : AffineBasis (Fin 3) ℝ Plane,
      (∀ i j : Fin 3, i≠j → dist (b i) (b j)=L u) ∧
      ∃ k : RealLayoutCode n, decodeRealLayout k = (fun v => (fun x i => b.coord i x) '' T u v) := by
    obtain ⟨b,_,sides,k,hk⟩ := real_dissection_in_finite_catalog (outer u) (shape u) (cover u) (dis u) (per u)
    exact ⟨b,sides,k,hk⟩
  choose b hb using representation
  choose k hk using fun u => (hb u).2
  refine ⟨⟨k,fun u v eq => separate u v ?_⟩⟩
  apply similarity_of_equal_real_layouts (b u) (b v) (outer u).1 (outer v).1 (hb u).1 (hb v).1
  exact (hk u).symm.trans ((congrArg decodeRealLayout eq).trans (hk v))

end TriLower

#print axioms TriLower.similarity_of_equal_real_layouts
#print axioms TriLower.nonsimilar_real_tilings_embed
