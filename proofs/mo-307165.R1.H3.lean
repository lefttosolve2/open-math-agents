import OMAReductions.R_mo_307165_R1

-- Step mo-307165.R1.H3: hypothesis H3 of reduction mo-307165.R1
-- Credit: @para1lel
-- H3 := ∀ (d m : ℕ) (V : Finset (EuclideanSpace ℝ (Fin d))), 1 ≤ m →     IsFullDim V → IsVertexTransitive V → IsEdgeTransitive V →     ∃ (e : Fin m × Fin d ≃ Fin (d * m))       (W : Finset (EuclideanSpace ℝ (Fin (d * m)))),       (W : Set (EuclideanSpace ℝ (Fin (d * m)))) =         {x | ∀ j : Fin m, WithLp.toLp 2 (fun i : Fin d => x (e (j, i))) ∈ V} ∧       IsFullDim W ∧ IsVertexTransitive W ∧ IsEdgeTransitive W ∧       (vertices W).ncard = (vertices V).ncard ^ m  private theorem choose_strictMonoOn_half (n : ℕ) :     StrictMonoOn (fun k => n.choose k) (Set.Iic (n / 2)) := by   apply strictMonoOn_Iic_of_lt_succ   intro k hk   change n.choose k < n.choose (k + 1)   have hpos : 0 < n.choose k := Nat.choose_pos (by omega)   have hfactor : k + 1 < n - k := by omega   by_contra! h   have hmul := Nat.mul_le_mul_right (k + 1) h   rw [Nat.choose_succ_right_eq] at hmul   exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hfactor hpos)

open OMA.S_mo_307165

namespace PolytopePower

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d m n : ℕ}

-- Group the Euclidean coordinates into m blocks. The product on the right
-- is used only for its linear structure, never its sup norm.
private def blocks (e : Fin m × Fin d ≃ Fin n) : E n ≃ₗ[ℝ] (Fin m → E d) where
  toFun x j := WithLp.toLp 2 (fun i => x (e (j, i)))
  invFun y := WithLp.toLp 2 (fun k => y (e.symm k).1 (e.symm k).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply PiLp.ext
    intro k
    change x (e ((e.symm k).1, (e.symm k).2)) = x k
    rw [Prod.mk.eta, e.apply_symm_apply]
  right_inv y := by
    funext j
    apply PiLp.ext
    intro i
    change y (e.symm (e (j, i))).1 (e.symm (e (j, i))).2 = y j i
    rw [e.symm_apply_apply]

private theorem sum_dist (e : Fin m × Fin d ≃ Fin n) (x y : E n) :
    dist x y ^ 2 = ∑ j, dist (blocks e x j) (blocks e y j) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, ← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ =>
    (EuclideanSpace.dist_sq_eq (blocks e x j) (blocks e y j)).symm

variable (B : E n ≃ₗ[ℝ] (Fin m → E d)) (V : Finset (E d))

private def power : Finset (E n) :=
  (Fintype.piFinset fun _ : Fin m => V).map B.symm.toEquiv.toEmbedding

private theorem mem_power (x : E n) : x ∈ power B V ↔ ∀ i, B x i ∈ V := by
  rw [power, Finset.mem_map]
  change (∃ y ∈ _, B.symm y = x) ↔ _
  simp only [B.symm_apply_eq, exists_eq_right, Fintype.mem_piFinset]

private theorem mem_poly (x : E n) : x ∈ polytope (power B V) ↔ ∀ i, B x i ∈ polytope V := by
  have him : B.toLinearMap '' (power B V : Set (E n)) =
      Set.univ.pi (fun _ : Fin m => (V : Set (E d))) := by
    ext y
    rw [Set.mem_image_iff_of_inverse (f := B.toLinearMap) (g := B.symm)
      B.symm_apply_apply B.apply_symm_apply, Finset.mem_coe, mem_power,
      B.apply_symm_apply, Set.mem_pi]
    simp
  unfold polytope
  have hinj : Function.Injective B.toLinearMap := B.injective
  rw [← hinj.mem_set_image, B.toLinearMap.image_convexHull, him, convexHull_pi, Set.mem_pi]
  simp

-- Freeze all coordinates except i. This affine slice is used both for
-- passing to the affine span and for restricting an exposing functional.
private def axis (i : Fin m) : E d →ₗ[ℝ] E n :=
  B.symm.toLinearMap.comp (LinearMap.single ℝ (fun _ : Fin m => E d) i)

private def slice (x : E n) (i : Fin m) : E d →ᵃ[ℝ] E n :=
  (axis B i).toAffineMap + AffineMap.const ℝ (E d) (x - axis B i (B x i))

private theorem coord (x : E n) (i : Fin m) (z : E d) (j : Fin m) :
    B (slice B x i z) j = if j = i then z else B x j := by
  change B (axis B i z + (x - axis B i (B x i))) j = _
  simp only [axis, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.single_apply,
    map_add, map_sub, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split <;> simp_all

private theorem slice_self (x : E n) (i : Fin m) : slice B x i (B x i) = x := by
  apply B.injective
  funext j
  rw [coord]
  split <;> simp_all

private theorem slice_combo (x : E n) (i : Fin m) (u v : E d) {a b : ℝ} (h : a + b = 1) :
    a • slice B x i u + b • slice B x i v = slice B x i (a • u + b • v) := by
  apply B.injective
  funext j
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    coord, coord, coord]
  split
  · rfl
  · rw [← add_smul, h, one_smul]

private theorem in_slice {x : E n} (hx : x ∈ polytope (power B V)) (i : Fin m)
    {z : E d} (hz : z ∈ polytope V) : slice B x i z ∈ polytope (power B V) := by
  apply (mem_poly B V _).mpr
  intro j
  rw [coord]
  split
  · exact hz
  · exact (mem_poly B V x).mp hx j

-- Allow the entries in s to be arbitrary. Freeing one additional block
-- amounts to taking the affine span of a copy of V in that slice.
private theorem full (hv : IsFullDim V) : IsFullDim (power B V) := by
  let A := affineSpan ℝ (power B V : Set (E n))
  have aux (s : Finset (Fin m)) (x : E n) (hx : ∀ j ∉ s, B x j ∈ V) : x ∈ A := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      apply subset_affineSpan ℝ _
      exact (mem_power B V x).mpr (fun j => hx j (Finset.notMem_empty j))
    | @insert i s _ ih =>
      have hle : affineSpan ℝ (V : Set (E d)) ≤ A.comap (slice B x i) := by
        apply affineSpan_le.mpr
        intro z hz
        apply AffineSubspace.mem_comap.mpr
        apply ih
        intro j hj
        rw [coord]
        split
        · exact hz
        · exact hx j (by simp_all)
      rw [show affineSpan ℝ (V : Set (E d)) = ⊤ from hv] at hle
      have hs := AffineSubspace.mem_comap.mp (hle (AffineSubspace.mem_top ℝ (E d) (B x i)))
      rwa [slice_self] at hs
  apply top_unique
  exact fun x _ => aux Finset.univ x (by simp)

private theorem vertex (x : E n) : x ∈ vertices (power B V) ↔ ∀ i, B x i ∈ vertices V := by
  constructor
  · intro hx i
    refine ⟨(mem_poly B V x).mp hx.1 i, ?_⟩
    rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
    have hs := hx.2 (in_slice B V hx.1 i hu) (in_slice B V hx.1 i hv)
      ⟨a, b, ha, hb, hab, by rw [slice_combo B x i u v hab, he, slice_self]⟩
    simpa only [coord, if_true] using congrArg (fun y => B y i) hs
  · intro hx
    refine ⟨(mem_poly B V x).mpr (fun i => (hx i).1), ?_⟩
    rintro u hu v hv ⟨a, b, ha, hb, hab, he⟩
    apply B.injective
    funext i
    apply (hx i).2 ((mem_poly B V u).mp hu i) ((mem_poly B V v).mp hv i)
    exact ⟨a, b, ha, hb, hab, by rw [← he, map_add, map_smul, map_smul]; rfl⟩

private theorem count : (vertices (power B V)).ncard = (vertices V).ncard ^ m := by
  let f : vertices (power B V) ≃ (Fin m → vertices V) :=
    { toFun := fun x i => ⟨B x.val i, (vertex B V x.val).mp x.property i⟩
      invFun := fun y => ⟨B.symm (fun i => (y i).val), (vertex B V _).mpr (by
        rw [B.apply_symm_apply]; exact fun i => (y i).property)⟩
      left_inv := fun x => Subtype.ext (B.symm_apply_apply x.val)
      right_inv := fun y => by
        funext i
        apply Subtype.ext
        change B (B.symm (fun j => (y j).val)) i = (y i).val
        rw [B.apply_symm_apply] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr f, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

-- An exposed segment is closed under trading a block between its endpoints,
-- since the two new points have the same total value under the functional.
private theorem trade {x y : E n} (h : IsEdge (power B V) x y) (i : Fin m) :
    slice B x i (B y i) ∈ segment ℝ x y := by
  obtain ⟨_, hx, hy, ℓ, c, hle, hface⟩ := h
  have h₁ := in_slice B V hx.1 i ((mem_poly B V y).mp hy.1 i)
  have h₂ := in_slice B V hy.1 i ((mem_poly B V x).mp hx.1 i)
  have hsum : slice B x i (B y i) + slice B y i (B x i) = x + y := by
    apply B.injective
    funext j
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, coord, coord]
    split
    · subst j; exact add_comm _ _
    · rfl
  have hx' : ℓ x = c := (hface.symm ▸ left_mem_segment ℝ x y :
    x ∈ {z ∈ polytope (power B V) | ℓ z = c}).2
  have hy' : ℓ y = c := (hface.symm ▸ right_mem_segment ℝ x y :
    y ∈ {z ∈ polytope (power B V) | ℓ z = c}).2
  have hs := congrArg ℓ hsum
  rw [map_add, map_add, hx', hy'] at hs
  rw [← hface]
  exact ⟨h₁, by linarith [hle _ h₁, hle _ h₂]⟩

-- Agreement with one endpoint on a changing block forces equality there
-- and hence everywhere along the segment.
private theorem trade_eq {x y : E n} (h : IsEdge (power B V) x y) {i : Fin m}
    (hi : B x i ≠ B y i) : slice B x i (B y i) = y := by
  obtain ⟨a, b, _, _, hab, he⟩ := trade B V h i
  have he' := congrArg (fun z => B z i) he
  change B (a • x + b • y) i = B (slice B x i (B y i)) i at he'
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    coord, if_pos rfl] at he'
  have ha : a = 0 := by
    by_contra han
    apply hi
    apply smul_right_injective (E d) han
    apply add_right_cancel (b := b • B y i)
    rw [he', ← add_smul, hab, one_smul]
  rw [← he, ha, zero_smul, zero_add, show b = 1 by linarith, one_smul]

private theorem project_edge {x y : E n} (h : IsEdge (power B V) x y) :
    ∃ i, IsEdge V (B x i) (B y i) ∧ ∀ j, j ≠ i → B x j = B y j := by
  obtain ⟨i, hi⟩ : ∃ i, B x i ≠ B y i := by
    by_contra! he
    exact h.1 (B.injective (funext he))
  have hy' := trade_eq B V h hi
  obtain ⟨_, hx, hy, ℓ, c, hle, hface⟩ := h
  refine ⟨i, ?_, fun j hj => ?_⟩
  · let r := x - axis B i (B x i)
    let f := ℓ.comp (axis B i)
    have hval (z : E d) : ℓ (slice B x i z) = f z + ℓ r := map_add ℓ (axis B i z) r
    refine ⟨hi, (vertex B V x).mp hx i, (vertex B V y).mp hy i, f, c - ℓ r, ?_, ?_⟩
    · intro z hz
      rw [le_sub_iff_add_le, ← hval]
      exact hle _ (in_slice B V hx.1 i hz)
    · ext z
      refine Iff.trans (b := slice B x i z ∈ segment ℝ x y) ?_ ?_
      · rw [← hface, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hval, eq_sub_iff_add_eq]
        refine and_congr ?_ Iff.rfl
        exact ⟨in_slice B V hx.1 i, fun hz => by
          simpa only [coord, if_true] using (mem_poly B V _).mp hz i⟩
      · constructor
        · rintro ⟨a, b, ha, hb, hab, he⟩
          refine ⟨a, b, ha, hb, hab, ?_⟩
          simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, coord, if_true]
            using congrArg (fun w => B w i) he
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨a, b, ha, hb, hab, ?_⟩
          rw [← slice_combo B x i _ _ hab, slice_self, hy']
  · rw [← hy', coord, if_neg hj]

-- The prescribed block permutation may move the one changing coordinate.
-- All other choices are independent, even for symmetries with translation.
private theorem transport (hd : ∀ x y, dist x y ^ 2 = ∑ i, dist (B x i) (B y i) ^ 2)
    (σ : Equiv.Perm (Fin m)) (x y u v : E n)
    (h : ∀ i, ∃ g : E d ≃ᵢ E d, g '' polytope V = polytope V ∧
      g (B x (σ i)) = B u i ∧ g (B y (σ i)) = B v i) :
    ∃ G : E n ≃ᵢ E n, G '' polytope (power B V) = polytope (power B V) ∧
      G x = u ∧ G y = v := by
  choose g hg hx hy using h
  let perm := σ.symm.arrowCongr (Equiv.refl (E d))
  let act := Equiv.piCongrRight (fun i => (g i).toEquiv)
  let G := ((B.toEquiv.trans perm).trans act).trans B.symm.toEquiv
  have hG (z : E n) (i : Fin m) : B (G z) i = g i (B z (σ i)) := by
    change B (B.symm (fun j => g j (B z (σ j)))) i = _
    rw [B.apply_symm_apply]
  have hi : Isometry G := by
    apply Isometry.of_dist_eq
    intro z w
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd, hd z w, ← Equiv.sum_comp σ (fun i => dist (B z i) (B w i) ^ 2)]
    exact Finset.sum_congr rfl fun i _ => by rw [hG, hG, (g i).dist_eq]
  refine ⟨⟨G, hi⟩, ?_, B.injective (funext fun i => (hG x i).trans (hx i)),
    B.injective (funext fun i => (hG y i).trans (hy i))⟩
  ext w
  obtain ⟨z, rfl⟩ := G.surjective w
  change G z ∈ G '' polytope (power B V) ↔ G z ∈ polytope (power B V)
  rw [G.injective.mem_set_image, mem_poly, mem_poly]
  refine (σ.forall_congr_right (q := fun i => B z i ∈ polytope V)).symm.trans ?_
  apply forall_congr'
  intro i
  rw [hG, ← hg i, (g i).injective.mem_set_image, hg i]

private theorem transitive_vertices (hd : ∀ x y, dist x y ^ 2 = ∑ i, dist (B x i) (B y i) ^ 2)
    (hv : IsVertexTransitive V) : IsVertexTransitive (power B V) := by
  intro x hx u hu
  have h (i : Fin m) := hv _ ((vertex B V _).mp hx i) _ ((vertex B V _).mp hu i)
  obtain ⟨G, hG, hx', _⟩ := transport B V hd (Equiv.refl _) x x u u (fun i => by
    obtain ⟨g, hg, he⟩ := h i
    exact ⟨g, hg, he, he⟩)
  exact ⟨G, hG, hx'⟩

private theorem transitive_edges (hd : ∀ x y, dist x y ^ 2 = ∑ i, dist (B x i) (B y i) ^ 2)
    (hv : IsVertexTransitive V) (he : IsEdgeTransitive V) : IsEdgeTransitive (power B V) := by
  intro x y u v hxy huv
  obtain ⟨i, hi, h₁⟩ := project_edge B V hxy
  obtain ⟨j, hj, h₂⟩ := project_edge B V huv
  obtain ⟨g, hg, hpair⟩ := he _ _ _ _ hi hj
  let σ := Equiv.swap j i
  have hσ : σ j = i := Equiv.swap_apply_left _ _
  have send (a b : E n) (ha : a ∈ vertices (power B V))
      (hfix : ∀ k, k ≠ j → B a k = B b k)
      (hga : g (B x i) = B a j) (hgb : g (B y i) = B b j) :
      ∃ G : E n ≃ᵢ E n, G '' polytope (power B V) = polytope (power B V) ∧
        G x = a ∧ G y = b := by
    apply transport B V hd σ
    intro k
    by_cases hk : k = j
    · subst k
      rw [hσ]
      exact ⟨g, hg, hga, hgb⟩
    · have hki : σ k ≠ i := hσ ▸ σ.injective.ne hk
      obtain ⟨f, hf, hfa⟩ := hv _ ((vertex B V _).mp hxy.2.1 (σ k)) _ ((vertex B V _).mp ha k)
      exact ⟨f, hf, hfa, by rw [← h₁ _ hki, ← hfix _ hk, hfa]⟩
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨G, hG, h⟩ := send u v huv.2.1 h₂ hx hy
    exact ⟨G, hG, Set.pair_eq_pair_iff.mpr (Or.inl h)⟩
  · obtain ⟨G, hG, h⟩ := send v u huv.2.2.1 (fun k hk => (h₂ k hk).symm) hx hy
    exact ⟨G, hG, Set.pair_eq_pair_iff.mpr (Or.inr h)⟩

end

end PolytopePower

open PolytopePower in
theorem OMA.solution : OMA.R_mo_307165_R1.H3 := by
  intro d m V _ hfull hv he
  let e : Fin m × Fin d ≃ Fin (d * m) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨e, power (blocks e) V, ?_, full _ V hfull,
    transitive_vertices _ V (sum_dist e) hv, transitive_edges _ V (sum_dist e) hv he, count _ V⟩
  exact Set.ext fun x => mem_power (blocks e) V x

