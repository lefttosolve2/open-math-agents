import FormalConjectures.ErdosProblems.«22»

section
open Finset SimpleGraph Filter SzemerediRegularity
open scoped Classical

private abbrev F (n : ℕ) := Finset (Fin n)
private abbrev SG (n : ℕ) := SimpleGraph (Fin n)

private lemma ci {n : ℕ} {G : SG n} (hG : G.CliqueFree 4) {a b : Fin n} (hab : G.Adj a b) : G.IsIndepSet (G.commonNeighbors a b) :=
  fun _ hx _ hy _ hxy => hG _ ((is3Clique_triple_iff.2 ⟨hx.2, hy.2, hxy⟩).insert (a := a) fun v hv => by
    simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> first | exact hab | exact hx.1 | exact hy.1)

private lemma hc {n : ℕ} (G : SG n) (hG : G.CliqueFree 4) (X Y : F n) :
    2 * #(G.interedges X Y) ≤ #X * #Y + 3 * G.indepNum * n := by
  let N (x : Fin n) := Y.filter (G.Adj x); let H := X.filter fun x => #Y + G.indepNum < 2 * #(N x)
  have hH : G.IsIndepSet (H : Set (Fin n)) := fun x hx y hy _ hxy => by
    have hcx := (mem_filter.1 hx).2; have hcy := (mem_filter.1 hy).2
    have sub : ↑(N x ∩ N y) ⊆ G.commonNeighbors x y := fun v hv => ⟨(mem_filter.1 (mem_inter.1 hv).1).2, (mem_filter.1 (mem_inter.1 hv).2).2⟩
    have hi : #(N x ∩ N y) ≤ G.indepNum := IsIndepSet.card_le_indepNum (Set.Pairwise.mono sub (ci hG hxy))
    have hu : #(N x ∪ N y) ≤ #Y := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have := card_union_add_card_inter (N x) (N y); omega
  have ht := sum_le_sum fun x (hx : x ∈ X) =>
    (show 2 * #(N x) ≤ #Y + G.indepNum + if x ∈ H then 2 * #Y else 0 by
      split_ifs with hh
      · have := card_le_card (filter_subset (G.Adj x) Y); change 2 * #(Y.filter (G.Adj x)) ≤ _; omega
      · by_contra! h; exact hh (mem_filter.2 ⟨hx, by omega⟩))
  rw [← mul_sum, sum_add_distrib] at ht; simp only [sum_const, nsmul_eq_mul, sum_ite_mem, Nat.cast_id] at ht
  rw [inter_eq_right.2 (filter_subset _ _)] at ht
  have hx : #X ≤ n := by simpa using X.card_le_univ
  have hy : #Y ≤ n := by simpa using Y.card_le_univ
  rw [show #(G.interedges X Y) = ∑ x ∈ X, #(N x) by simp only [interedges_def, N, card_filter, sum_product]]
  change 2 * ∑ i ∈ X, #(N i) ≤ #X * (#Y + G.indepNum) + #H * (2 * #Y) at ht
  nlinarith [Nat.mul_le_mul_right G.indepNum hx, Nat.mul_le_mul hH.card_le_indepNum hy]

private lemma rc (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J : SG n, J.CliqueFree 3 →
      ∃ S : Finset (F n × F n), #S ≤ K ∧ (∑ z ∈ S, (#z.1 : ℝ) * #z.2) ≤ (n : ℝ) ^ 2 / 2 ∧
        2 * (#J.edgeFinset : ℝ) ≤ η * n ^ 2 + ∑ z ∈ S, (#(J.interedges z.1 z.2) : ℝ) := by
  let θ := min (η / 2) 1; have hθ : 0 < θ := lt_min (by positivity) zero_lt_one; let l := ⌈4 / θ⌉₊
  refine ⟨bound (θ / 8) l ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max l 1)] with n hn J hJ
  have hn' : 0 < n := (le_max_right ..).trans hn; let _ : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨P, hP, hlo, hhi, hreg⟩ := szemeredi_regularity J (by positivity : 0 < θ / 8) (by simpa using (le_max_left ..).trans hn : l ≤ Fintype.card (Fin n))
  let bk (U V : F n) := U ∈ P.parts ∧ V ∈ P.parts ∧ U ≠ V ∧ J.IsUniform (θ / 8) U V ∧ θ / 4 ≤ J.edgeDensity U V
  let B : SG n := ⟨fun x y => ∃ U V, bk U V ∧ x ∈ U ∧ y ∈ V,
    ⟨fun _ _ ⟨U, V, ⟨hu, hv, huv, hr, hd⟩, hx, hy⟩ => ⟨V, U, ⟨hv, hu, huv.symm, hr.symm, by rwa [J.edgeDensity_comm]⟩, hy, hx⟩⟩,
    ⟨fun _ ⟨U, V, ⟨hu, hv, huv, _⟩, hx, hy⟩ => disjoint_left.1 (P.disjoint hu hv huv) hx hy⟩⟩
  have hB : B.CliqueFree 3 := fun t ht3 => by
    obtain ⟨x, y, z, ⟨U, V, ⟨hu, hv, huv, ruv, duv⟩, hx, hy⟩, ⟨U', W, ⟨hu', hw, huw, ruw, duw⟩, hx', hz⟩, ⟨V', W', ⟨hv', hw', hvw, rvw, dvw⟩, hy', hz'⟩, _⟩ := is3Clique_iff.1 ht3
    obtain rfl := P.eq_of_mem_parts hu hu' hx hx'; obtain rfl := P.eq_of_mem_parts hv hv' hy hy'; obtain rfl := P.eq_of_mem_parts hw hw' hz hz'
    have e : 2 * (θ / 8) = θ / 4 := by ring
    have htc := J.triangle_counting (e ▸ duv) ruv (P.disjoint hu hv huv) (e ▸ duw) ruw (P.disjoint hu hw huw) (e ▸ dvw) rvw (P.disjoint hv hw hvw)
    rw [eq_empty_iff_forall_notMem.2 fun s hs => hJ s (mem_cliqueFinset_iff.1 hs), card_empty, Nat.cast_zero] at htc
    have := card_pos.2 ⟨x, hx⟩; have := card_pos.2 ⟨y, hy⟩; have := card_pos.2 ⟨z, hz⟩
    have : 0 < 1 - 2 * (θ / 8) := by have := min_le_right (η / 2) 1; dsimp [θ]; linarith
    exact (not_lt_of_ge htc) (by positivity)
  let S := (P.parts ×ˢ P.parts).filter fun z => bk z.1 z.2
  have mS z : z ∈ S ↔ bk z.1 z.2 := mem_filter.trans ⟨And.right, fun h => ⟨mem_product.2 ⟨h.1, h.2.1⟩, h⟩⟩
  have rk : #S ≤ bound (θ / 8) l ^ 2 := (card_le_card (filter_subset _ _)).trans ((by rw [card_product, sq] : _ = #P.parts ^ 2).trans_le (Nat.pow_le_pow_left hhi 2))
  have disj : (S : Set _).PairwiseDisjoint fun z : F n × F n => z.1 ×ˢ z.2 :=
    fun a ha b hb hne => disjoint_left.2 fun ⟨x, y⟩ hxa hxb => hne (Prod.ext
      (P.eq_of_mem_parts ((mS _).1 ha).1 ((mS _).1 hb).1 (mem_product.1 hxa).1 (mem_product.1 hxb).1)
      (P.eq_of_mem_parts ((mS _).1 ha).2.1 ((mS _).1 hb).2.1 (mem_product.1 hxa).2 (mem_product.1 hxb).2))
  have hun : S.biUnion (fun z => z.1 ×ˢ z.2) = univ.filter fun z : Fin n × Fin n => B.Adj z.1 z.2 := by ext ⟨x, y⟩; simp [B, mS, Prod.exists]
  have area : ∑ z ∈ S, (#z.1 : ℝ) * #z.2 = 2 * (#B.edgeFinset : ℝ) := by exact_mod_cast (show ∑ z ∈ S, #z.1 * #z.2 = 2 * #B.edgeFinset by rw [B.two_mul_card_edgeFinset, ← hun, card_biUnion disj]; simp)
  have hm := hB.card_edgeFinset_le (r := 2); simp only [Fintype.card_fin, Nat.reduceSub, mul_one, Nat.reduceMul] at hm
  have hm' : 4 * (#B.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (show 4 * #B.edgeFinset ≤ n ^ 2 by rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h] at hm <;> omega)
  refine ⟨S, rk, by linarith, ?_⟩
  let R := J.regularityReduced P (θ / 8) (θ / 4)
  have hc' : 2 * (#R.edgeFinset : ℝ) ≤ ∑ z ∈ S, (#(J.interedges z.1 z.2) : ℝ) := by
    exact_mod_cast (show 2 * #R.edgeFinset ≤ ∑ z ∈ S, #(J.interedges z.1 z.2) by
      rw [R.two_mul_card_edgeFinset]; refine (card_le_card (t := S.biUnion fun z => J.interedges z.1 z.2) ?_).trans card_biUnion_le
      rintro ⟨x, y⟩ hxy; obtain ⟨hxy, U, hu, V, hv, hx, hy, huv, ruv, duv⟩ := (mem_filter.1 hxy).2
      exact mem_biUnion.2 ⟨(U, V), (mS _).2 ⟨hu, hv, huv, ruv, duv⟩, J.mk_mem_interedges_iff.2 ⟨hx, hy, hxy⟩⟩)
  have hd := regularityReduced_edges_card_aux hθ hP hreg ((Nat.le_ceil _).trans (by exact_mod_cast hlo))
  change 2 * (↑(#J.edgeFinset) - ↑(#R.edgeFinset) : ℝ) < _ at hd; simp only [Fintype.card_fin, Nat.cast_pow] at hd
  have he : 2 * θ ≤ η := by have := min_le_left (η / 2) (1 : ℝ); dsimp [θ]; linarith
  nlinarith only [hd, hc', mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))]

theorem OMA.solution : type_of% @Erdos22.erdos_22.variants.szemeredi_upper := fun ε he => by
  let η := ε / 8
  have hη : 0 < η := by positivity
  obtain ⟨K, hK⟩ := rc η hη
  let δ := min (triangleRemovalBound η / 2) (ε / (K + 1))
  refine ⟨δ, lt_min (by have := triangleRemovalBound_pos hη; positivity) (by positivity), ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with n hcov hn G hG hα
  have hft : #(G.cliqueFinset 3) ≤ G.indepNum * n ^ 2 := by
    let E := (univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2
    let fb (e : Fin n × Fin n) := univ.filter fun x => G.Adj e.1 x ∧ G.Adj e.2 x
    have hsub : G.cliqueFinset 3 ⊆ E.biUnion fun e => (fb e).image fun z => {e.1, e.2, z} := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 (mem_cliqueFinset_iff.1 hs)
      exact mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab⟩, mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, hac, hbc⟩, rfl⟩⟩
    have hcb e (he : e ∈ E) : #(fb e) ≤ G.indepNum := IsIndepSet.card_le_indepNum (Set.Pairwise.mono (fun _ hx => (mem_filter.1 hx).2) (ci hG (mem_filter.1 he).2))
    calc _ ≤ #(E.biUnion fun e => (fb e).image fun z => {e.1, e.2, z}) := card_le_card hsub
      _ ≤ ∑ e ∈ E, #((fb e).image fun z => {e.1, e.2, z}) := card_biUnion_le
      _ ≤ ∑ _ ∈ E, G.indepNum := sum_le_sum fun e he => card_image_le.trans (hcb e he)
      _ = G.indepNum * #E := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [sq] using E.card_le_univ)
  have hs : (#(G.cliqueFinset 3) : ℝ) < triangleRemovalBound η * n ^ 3 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := triangleRemovalBound_pos hη
    calc (#(G.cliqueFinset 3) : ℝ) ≤ G.indepNum * (n : ℝ) ^ 2 := by exact_mod_cast hft
      _ ≤ (δ * n) * n ^ 2 := by gcongr
      _ = δ * n ^ 3 := by ring
      _ < _ := mul_lt_mul_of_pos_right ((min_le_left _ _).trans_lt (by linarith)) (by positivity)
  obtain ⟨J, hJG, inst, hloss, hfree⟩ := G.triangle_removal (by simpa using hs)
  obtain rfl : inst = fun x y => Classical.propDecidable (J.Adj x y) := Subsingleton.elim _ _
  have hl : (#G.edgeFinset : ℝ) - #J.edgeFinset < η * (n : ℝ) ^ 2 := by simpa using hloss
  obtain ⟨S, hS, ha, hj⟩ := hcov J hfree
  have ht := sum_le_sum (s := S) fun z _ => (show 2 * (#(J.interedges z.1 z.2) : ℝ) ≤ (#z.1 : ℝ) * #z.2 + 3 * G.indepNum * n by
    exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card (monotone_filter_right _ fun _ _ h => hJG h))).trans (hc G hG z.1 z.2))
  rw [← mul_sum, sum_add_distrib] at ht; simp only [sum_const, nsmul_eq_mul] at ht
  have hKδ : (K : ℝ) * δ ≤ ε := by
    have h1 : δ * (K + 1) ≤ ε := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).1 (min_le_right _ _)
    have h2 : 0 ≤ δ := le_min (by have := triangleRemovalBound_pos hη; positivity) (by positivity)
    linarith
  have he' : (#S : ℝ) * (3 * G.indepNum * n) ≤ 3 * ε * n ^ 2 := calc
    _ ≤ (K : ℝ) * (3 * (δ * n) * n) := by gcongr
    _ = (K * δ) * (3 * (n : ℝ) ^ 2) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hKδ (show (0 : ℝ) ≤ 3 * n ^ 2 by positivity)]
  dsimp [η] at hl hj; nlinarith only [hl, hj, ht, ha, he', show (0 : ℝ) ≤ ε * n ^ 2 by positivity]

end
