import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R3 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-- Number of spanning 2-forests of `G` separating `u` and `v`, i.e. the spanning-tree count
of the contraction `G / uv`. -/
private noncomputable def numTwoForests {k : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) : ℕ :=
  {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard

private lemma edgeSet_fromEdgeSet_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa using G.not_isDiag_of_mem_edgeSet (hS h)⟩⟩

private lemma edgeSet_fromEdgeSet_insert_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) {u v : Fin k} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) S)).edgeSet = insert s(u, v) S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with rfl | he
  · simpa [Sym2.mk_isDiag_iff] using huv
  · simpa using G.not_isDiag_of_mem_edgeSet (hS he)

private lemma walk_preserves_reach_or {k : ℕ} {F : Set (Sym2 (Fin k))} {u v : Fin k}
    {a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b) :
    ((SimpleGraph.fromEdgeSet F).Reachable u a ∨ (SimpleGraph.fromEdgeSet F).Reachable v a) →
    ((SimpleGraph.fromEdgeSet F).Reachable u b ∨ (SimpleGraph.fromEdgeSet F).Reachable v b) := by
  induction w with
  | nil => exact id
  | @cons x y z hxy w' ih =>
    intro hx
    apply ih
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl y)
      · exact Or.inl (SimpleGraph.Reachable.refl y)
    · have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
      exact hx.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))

private lemma walk_crossing_edge {k : ℕ} {T₀ F : Set (Sym2 (Fin k))} {u a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet T₀).Walk a b)
    (ha : (SimpleGraph.fromEdgeSet F).Reachable u a)
    (hb : ¬ (SimpleGraph.fromEdgeSet F).Reachable u b) :
    ∃ x y : Fin k, x ≠ y ∧ s(x, y) ∈ T₀ ∧
      (SimpleGraph.fromEdgeSet F).Reachable u x ∧
      ¬ (SimpleGraph.fromEdgeSet F).Reachable u y := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x y z hxy w' ih =>
    by_cases hy : (SimpleGraph.fromEdgeSet F).Reachable u y
    · exact ih hy hb
    · rw [SimpleGraph.fromEdgeSet_adj] at hxy
      exact ⟨x, y, hxy.2, hxy.1, ha, hy⟩

open Classical in
private lemma numTwoForests_le_mul_numSpanningTrees {k : ℕ} (G : SimpleGraph (Fin k))
    (u v : Fin k) (huv : u ≠ v) (hpos : 0 < numSpanningTrees G) :
    numTwoForests G u v ≤ k * numSpanningTrees G := by
  let Trees := {T : Set (Sym2 (Fin k)) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TwoF := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}
  have hT_ne : Trees.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨T₀, hT₀_sub, hT₀_tree⟩ := hT_ne
  have hT₀_edge : (SimpleGraph.fromEdgeSet T₀).edgeSet = T₀ := edgeSet_fromEdgeSet_of_sub hT₀_sub
  have hT₀_card_le : Fintype.card T₀ ≤ k := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT₀_tree).2
    rw [hT₀_edge, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  have hex : ∀ F : TwoF, ∃ e : T₀, e.1 ∉ F.1 ∧ insert e.1 F.1 ∈ Trees := by
    intro ⟨F, hF_sub, hF_not, hF_tree⟩
    let H := SimpleGraph.fromEdgeSet F
    let H' := SimpleGraph.fromEdgeSet (insert s(u, v) F)
    have hle : H ≤ H' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have hnot_reach : ¬ H.Reachable u v := by
      intro hreach
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      have hadj' : H'.Adj u v := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv⟩
      have hp1 : (p.mapLe hle).IsPath := hp.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h)
      have hp2 : (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv])
      have heq : p.mapLe hle = SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil :=
        (hF_tree.existsUnique_path u v).unique hp1 hp2
      have hmem : s(u, v) ∈ (p.mapLe hle).edges := by rw [heq]; simp
      have hmem' : s(u, v) ∈ p.edges := by
        simpa [SimpleGraph.Walk.edges_map] using hmem
      exact hF_not ((SimpleGraph.edgeSet_fromEdgeSet F ▸ p.edges_subset_edgeSet hmem').1)
    have hcov : ∀ z : Fin k, H.Reachable u z ∨ H.Reachable v z := by
      intro z
      obtain ⟨w⟩ := hF_tree.connected u z
      exact walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u))
    obtain ⟨w₀⟩ := hT₀_tree.connected u v
    obtain ⟨x, y, hxy_ne, hxy_mem, hux, hnuy⟩ :=
      walk_crossing_edge w₀ (SimpleGraph.Reachable.refl u) hnot_reach
    have hvy : H.Reachable v y := (hcov y).resolve_left hnuy
    have hxy_not : s(x, y) ∉ F := by
      intro hmem
      have hadj : H.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy_ne⟩
      exact hnuy (hux.trans hadj.reachable)
    let H'' := SimpleGraph.fromEdgeSet (insert s(x, y) F)
    have hle'' : H ≤ H'' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have huv'' : H''.Reachable u v := by
      have h1 : H''.Reachable u x := hux.map (SimpleGraph.Hom.ofLE hle'')
      have h2 : H''.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hxy_ne⟩
      have h3 : H''.Reachable y v := hvy.symm.map (SimpleGraph.Hom.ofLE hle'')
      exact (h1.trans h2.reachable).trans h3
    have hconn'' : H''.Connected := by
      have : Nonempty (Fin k) := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      have ha : H''.Reachable u a := (hcov a).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      have hb : H''.Reachable u b := (hcov b).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      exact ha.symm.trans hb
    have htree'' : H''.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn'', ?_⟩
      have hcard' := (SimpleGraph.isTree_iff_connected_and_card.mp hF_tree).2
      have he1 : H'.edgeSet = insert s(u, v) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub huv
      have he2 : H''.edgeSet = insert s(x, y) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub hxy_ne
      rw [he1, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hF_not (Set.toFinite F)] at hcard'
      rw [he2, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hxy_not (Set.toFinite F)]
      exact hcard'
    have hsub'' : insert s(x, y) F ⊆ G.edgeSet :=
      Set.insert_subset (hT₀_sub hxy_mem) hF_sub
    exact ⟨⟨s(x, y), hxy_mem⟩, hxy_not, ⟨hsub'', htree''⟩⟩
  choose f hf_not hf_mem using hex
  let φ : TwoF → T₀ × Trees := fun F => (f F, ⟨insert (f F).1 F.1, hf_mem F⟩)
  have hφ_inj : Function.Injective φ := by
    intro F₁ F₂ h
    have he : f F₁ = f F₂ := congrArg Prod.fst h
    have hs : insert (f F₁).1 F₁.1 = insert (f F₂).1 F₂.1 :=
      congrArg (fun p => p.2.1) h
    apply Subtype.ext
    have h1 : (insert (f F₁).1 F₁.1) \ {(f F₁).1} = F₁.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₁)
    have h2 : (insert (f F₂).1 F₂.1) \ {(f F₂).1} = F₂.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₂)
    rw [← h1, ← h2, hs, he]
  have hcard_le : Fintype.card TwoF ≤ Fintype.card T₀ * Fintype.card Trees := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj
  have h1 : numTwoForests G u v = Fintype.card TwoF := by
    unfold numTwoForests
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : numSpanningTrees G = Fintype.card Trees := by
    unfold numSpanningTrees
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [h1, h2]
  exact hcard_le.trans (Nat.mul_le_mul_right _ hT₀_card_le)

private lemma seq_ge_add (a : ℕ → ℕ) (hinc : ∀ j : ℕ, a j < a (j + 1)) :
    ∀ j : ℕ, a 0 + j ≤ a j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hinc j
    omega

private lemma exists_mod_in_dyadic (a : ℕ → ℕ)
    (hstep : ∀ j : ℕ, a j < a (j + 1) ∧ a (j + 1) ≤ 2 * a j)
    (X : ℕ) (hX : a 0 < X) :
    ∃ j : ℕ, X ≤ a j ∧ a j ≤ 2 * X := by
  classical
  have hinc : ∀ j : ℕ, a j < a (j + 1) := fun j => (hstep j).1
  have hex : ∃ j : ℕ, X ≤ a j := by
    refine ⟨X, ?_⟩
    have h := seq_ge_add a hinc X
    omega
  let j := Nat.find hex
  have hj_ge : X ≤ a j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_ge
    omega
  have hprev : a (j - 1) < X := by
    have hmin := Nat.find_min hex (show j - 1 < j by omega)
    omega
  have hle2 : a j ≤ 2 * X := by
    have h2 := (hstep (j - 1)).2
    have heq : (j - 1) + 1 = j := by omega
    rw [heq] at h2
    omega
  exact ⟨j, hj_ge, hle2⟩

/-- Gluing a two-terminal simple graph `(G, u, v)` on `k` vertices in parallel with a path
of length `t ≥ 2` yields a simple graph on at most `k + t` vertices with
`t * τ(G) + F_G(u, v)` spanning trees. -/
def H1 : Prop :=
  ∀ (k t : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
    u ≠ v → 2 ≤ t →
    α (t * numSpanningTrees G +
        {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard) ≤ k + t

/-- Dense modular two-terminal coverage along a 2-dense sequence without any coprimality
requirement (for instance a single prime-power base `a j = 2 ^ (E₀ + j)` or 2-prime-power
products `{2 ^ e * 3 ^ f}`): for every `δ > 0`, there exists a sequence `a` with `2 ≤ a 0`
and `a j < a (j + 1) ≤ 2 * a j` such that every residue class modulo `a j` is realized as
the 2-forest count `F_G(u, v) mod a j` of a simple graph `G` on `k ≤ δ * log (a j)`
vertices with `numSpanningTrees G = a j`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℕ → ℕ,
    2 ≤ a 0 ∧
    (∀ j : ℕ, a j < a (j + 1) ∧ a (j + 1) ≤ 2 * a j) ∧
    (∀ j : ℕ, ∀ x : ℕ, ∃ (k : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
      u ≠ v ∧ (k : ℝ) ≤ δ * Real.log (a j : ℝ) ∧
      numSpanningTrees G = a j ∧
      {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard ≡ x [MOD a j])

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  classical
  intro hpar hcov
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨a, ha0, hstep, hmod⟩ := hcov (ε / 10) (by positivity)
  have hinc : ∀ j : ℕ, a j < a (j + 1) := fun j => (hstep j).1
  have hage2 : ∀ j : ℕ, 2 ≤ a j := by
    intro j
    have h := seq_ge_add a hinc j
    omega
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_atTop : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
    rw [Asymptotics.isLittleO_iff] at hlo
    rw [Filter.tendsto_atTop_atTop]
    intro C
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have h1 := hlo (show 0 < 1 / M by positivity)
    rw [Filter.eventually_atTop] at h1
    obtain ⟨R, hR⟩ := h1
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 2)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : R ≤ (n : ℝ) := le_trans (le_max_left R 2)
      (le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast hn)))
    have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right R 2)
      (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hbound := hR (n : ℝ) hnR
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_pos (by linarith : (0 : ℝ) < n)] at hbound
    have hleM : M ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hbound hMpos.le
      have hcancel : M * (1 / M * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    exact le_trans (le_max_left C 1) hleM
  have hev1 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  have hev2 : ∀ᶠ n : ℕ in atTop, 25 / ε ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop (25 / ε)
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (ε / 2) * (max ((a 0 : ℝ) + 1) 4) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    hdiv_atTop.eventually_ge_atTop ((ε / 2) * (max ((a 0 : ℝ) + 1) 4))
  filter_upwards [hev1, hev2, hev3] with n hn3 hlog25 hdiv_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hεlog25 : (25 : ℝ) ≤ ε * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog25 hε.le
    have hcancel : ε * (25 / ε) = 25 := by field_simp
    linarith
  let Xr : ℝ := (2 * (n : ℝ)) / (ε * Real.log (n : ℝ))
  have hXr_eq : Xr = (2 / ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
    dsimp [Xr]; ring
  have hXr_ge_max : max ((a 0 : ℝ) + 1) 4 ≤ Xr := by
    rw [hXr_eq]
    have hmul := mul_le_mul_of_nonneg_left hdiv_big (show (0 : ℝ) ≤ 2 / ε by positivity)
    have hcancel : (2 / ε) * ((ε / 2) * max ((a 0 : ℝ) + 1) 4) = max ((a 0 : ℝ) + 1) 4 := by
      field_simp
    linarith
  have hXr_ge_a0 : (a 0 : ℝ) + 1 ≤ Xr := le_trans (le_max_left _ _) hXr_ge_max
  have hXr_ge4 : (4 : ℝ) ≤ Xr := le_trans (le_max_right _ _) hXr_ge_max
  let X : ℕ := Nat.ceil Xr
  have hX_ge : Xr ≤ (X : ℝ) := Nat.le_ceil Xr
  have hX_lt : (X : ℝ) < Xr + 1 := Nat.ceil_lt_add_one (by linarith)
  have ha0_lt_X : a 0 < X := by
    have : (a 0 : ℝ) < (X : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨j, haj_ge, haj_le2X⟩ := exists_mod_in_dyadic a hstep X ha0_lt_X
  have haj_pos : 0 < a j := lt_of_lt_of_le (by norm_num) (hage2 j)
  have haj_ge_Xr : Xr ≤ (a j : ℝ) := le_trans hX_ge (by exact_mod_cast haj_ge)
  have haj_le_52Xr : (a j : ℝ) ≤ (5 / 2 : ℝ) * Xr := by
    have h1 : (a j : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast haj_le2X
    linarith
  have h52Xr : (5 / 2 : ℝ) * Xr = (5 * (n : ℝ)) / (ε * Real.log (n : ℝ)) := by
    dsimp [Xr]; ring
  have haj_le_5n : (a j : ℝ) ≤ (5 * (n : ℝ)) / (ε * Real.log (n : ℝ)) := by
    rw [← h52Xr]; exact haj_le_52Xr
  have haj_le_n5 : (a j : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
    have h1 : (a j : ℝ) * (ε * Real.log (n : ℝ)) ≤ 5 * (n : ℝ) :=
      (le_div_iff₀ (mul_pos hε hlog_pos)).mp haj_le_5n
    have h2 : (25 : ℝ) * (a j : ℝ) ≤ (a j : ℝ) * (ε * Real.log (n : ℝ)) := by
      have ha0' : (0 : ℝ) ≤ (a j : ℝ) := by positivity
      nlinarith
    linarith
  have haj_le_n : (a j : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_aj_le : Real.log (a j : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast haj_pos) haj_le_n
  obtain ⟨k, G, u, v, huv, hk_le, htau, hcong⟩ := hmod j n
  have hk_bound : (k : ℝ) ≤ (ε / 10) * Real.log (n : ℝ) :=
    le_trans hk_le (mul_le_mul_of_nonneg_left hlog_aj_le (by positivity))
  let b : ℕ := numTwoForests G u v
  have hb_le_kaj : b ≤ k * a j := by
    have h := numTwoForests_le_mul_numSpanningTrees G u v huv (by rw [htau]; exact haj_pos)
    rw [htau] at h
    exact h
  have hb_le_half : (b : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have hb1 : (b : ℝ) ≤ (k : ℝ) * (a j : ℝ) := by exact_mod_cast hb_le_kaj
    have hb2 : (k : ℝ) * (a j : ℝ) ≤
        ((ε / 10) * Real.log (n : ℝ)) * ((5 * (n : ℝ)) / (ε * Real.log (n : ℝ))) :=
      mul_le_mul hk_bound haj_le_5n (by positivity) (by positivity)
    have hcancel :
        ((ε / 10) * Real.log (n : ℝ)) * ((5 * (n : ℝ)) / (ε * Real.log (n : ℝ))) =
          (1 / 2 : ℝ) * (n : ℝ) := by
      have hne : ε * Real.log (n : ℝ) ≠ 0 := ne_of_gt (mul_pos hε hlog_pos)
      field_simp
      ring
    linarith
  have h2aj_add_b_le : 2 * a j + b ≤ n := by
    have hreal : (2 * (a j : ℝ) + (b : ℝ)) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  have hb_le_n : b ≤ n := by omega
  have hdvd : a j ∣ (n - b) := (Nat.modEq_iff_dvd' hb_le_n).mp hcong
  let t : ℕ := (n - b) / a j
  have ht_mul : t * a j + b = n := by
    rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hb_le_n]
  have ht2 : 2 ≤ t := by
    have : 2 * a j ≤ n - b := by omega
    exact (Nat.le_div_iff_mul_le haj_pos).mpr this
  have ht_bound : (t : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have ht_le : (t : ℝ) * (a j : ℝ) ≤ (n : ℝ) := by
      have : t * a j ≤ n := by omega
      exact_mod_cast this
    have h1 : (t : ℝ) * Xr ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left haj_ge_Xr (by positivity)) ht_le
    dsimp [Xr] at h1
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hε hlog_pos)] at h1
    nlinarith
  have hα_le : α n ≤ k + t := by
    have h := hpar k t G u v huv ht2
    rw [htau] at h
    change α (t * a j + b) ≤ k + t at h
    rwa [ht_mul] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  have hα_real : (α n : ℝ) ≤ (k : ℝ) + (t : ℝ) := by exact_mod_cast hα_le
  linarith [hα_real, hk_bound, ht_bound, mul_pos hε hlog_pos]

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3
