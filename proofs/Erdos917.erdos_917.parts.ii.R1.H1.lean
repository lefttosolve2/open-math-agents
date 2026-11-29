import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1

-- Credit: @Oceanswave
/-! Unpacking `Erdos917.IsKCritical G 6`, ordered-edge double counting `= 2 * G.edgeSet.ncard`,
and `IsEquivalent` bridge (`Erdos917.erdos_917.parts.ii.R1.H1`). -/

open Filter Asymptotics SimpleGraph
open scoped Classical

private lemma ordered_edges_eq_twice_ncard {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card = 2 * G.edgeSet.ncard := by
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard, ← G.sum_degrees_eq_twice_card_edges]
  have hbi :
      (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2) =
      Finset.univ.biUnion fun v : Fin n =>
        (Finset.univ.filter fun w : Fin n => G.Adj v w).image (fun w => (v, w)) := by
    ext ⟨u, v⟩; simp
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), SimpleGraph.degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact huv (congrArg Prod.fst h2).symm

private lemma isKCritical_six_of_colorings {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hnot5 : ¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    (hcol6 : ∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    (hedge : ∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) :
    Erdos917.IsKCritical G 6 := by
  have hcol6' : G.Colorable 6 := by
    obtain ⟨f, hf⟩ := hcol6
    exact ⟨SimpleGraph.Coloring.mk f (fun h => hf _ _ h)⟩
  have hnot5' : ¬ G.Colorable 5 := by
    rintro ⟨c⟩; exact hnot5 ⟨c, fun u v h => c.valid h⟩
  have hchi6 : G.chromaticNumber = 6 := by
    apply le_antisymm
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol6'
    · by_contra hlt
      push Not at hlt
      have hle5 : G.chromaticNumber ≤ 5 := by
        cases h : G.chromaticNumber with
        | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe m =>
          rw [h] at hlt
          have hm : m < 6 := by exact_mod_cast hlt
          exact_mod_cast (by omega : m ≤ 5)
      exact hnot5' (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle5)
  refine ⟨⟨hchi6, ?_⟩, ?_⟩
  · intro v
    change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber < (⊤ : G.Subgraph).coe.chromaticNumber
    have htop_chi : (⊤ : G.Subgraph).coe.chromaticNumber = 6 := by
      have hiso : (⊤ : G.Subgraph).coe ≃g G := SimpleGraph.Subgraph.topIso
      apply le_antisymm
      · obtain ⟨c⟩ := hcol6'
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨c.comp hiso.toHom⟩
      · by_contra hlt
        push Not at hlt
        have hle5 : (⊤ : G.Subgraph).coe.chromaticNumber ≤ 5 := by
          cases h : (⊤ : G.Subgraph).coe.chromaticNumber with
          | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
          | coe m =>
            rw [h] at hlt
            have hm : m < 6 := by exact_mod_cast hlt
            exact_mod_cast (by omega : m ≤ 5)
        obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle5
        exact hnot5' ⟨c.comp hiso.symm.toHom⟩
    rw [htop_chi]
    obtain ⟨w, hvw⟩ := hdeg v
    obtain ⟨f, hf⟩ := hedge v w hvw
    have hdel_col5 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable 5 := by
      refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) ?_⟩
      intro x y hxy
      have hx_ne : x.1 ≠ v := by
        have hx := x.2
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
        exact hx
      have hy_ne : y.1 ≠ v := by
        have hy := y.2
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hy
        exact hy
      have hxy' : ((⊤ : G.Subgraph).deleteVerts {v}).Adj x.1 y.1 := hxy
      have hGxy : G.Adj x.1 y.1 := hxy'.adj_sub
      have hne_edge : s(x.1, y.1) ≠ s(v, w) := by
        intro heq
        have hv_mem : v ∈ s(v, w) := Sym2.mem_mk_left v w
        rw [← heq, Sym2.mem_iff] at hv_mem
        rcases hv_mem with h1 | h1
        · exact hx_ne h1.symm
        · exact hy_ne h1.symm
      exact hf x.1 y.1 hGxy hne_edge
    have hle5 : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ 5 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel_col5
    exact lt_of_le_of_lt hle5 (by decide : (5 : ℕ∞) < 6)
  · intro e he
    change (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber
    rw [hchi6]
    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hadj_out : G.Adj e.out.1 e.out.2 := by
      have hmem : s(e.out.1, e.out.2) ∈ G.edgeSet := by rwa [hout]
      simpa using hmem
    obtain ⟨f, hf⟩ := hedge e.out.1 e.out.2 hadj_out
    have hdel_col5 : (G.deleteEdges {e}).Colorable 5 := by
      refine ⟨SimpleGraph.Coloring.mk f ?_⟩
      intro x y hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy
      refine hf x y hxy.1 ?_
      rw [hout]
      exact hxy.2
    have hle5 : (G.deleteEdges {e}).chromaticNumber ≤ 5 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel_col5
    exact lt_of_le_of_lt hle5 (by decide : (5 : ℕ∞) < 6)

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R1.H1 := by
  rintro ⟨hup, hlow⟩
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / c)
  have hm1 : 1 ≤ m := by
    have h1 : (0 : ℝ) < 4 / c := by positivity
    have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
    have : 0 < m := by exact_mod_cast h2'
    omega
  obtain ⟨N₁, hN₁⟩ := hup m hm1
  obtain ⟨N₂, hN₂⟩ := hlow m hm1
  rw [eventually_atTop]
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨G₀, hG₀_deg, hG₀_not5, hG₀_col6, hG₀_edge, hG₀_lb⟩ := hN₂ n hn2
  have hG₀_crit : Erdos917.IsKCritical G₀ 6 :=
    isKCritical_six_of_colorings G₀ hG₀_deg hG₀_not5 hG₀_col6 hG₀_edge
  have hne : {k : ℕ | ∃ G : SimpleGraph (Fin n), Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = k}.Nonempty :=
    ⟨G₀.edgeSet.ncard, G₀, hG₀_crit, rfl⟩
  have hf_ge_G₀ : G₀.edgeSet.ncard ≤ Erdos917.f 6 n := Erdos917.edgeSet_ncard_le_f hG₀_crit
  rw [ordered_edges_eq_twice_ncard G₀] at hG₀_lb
  have hlb_nat : m * n ^ 2 ≤ 4 * m * Erdos917.f 6 n + 4 * n ^ 2 := by
    have h1 : 2 * m * (2 * G₀.edgeSet.ncard) ≤ 4 * m * Erdos917.f 6 n := by nlinarith
    omega
  have hub_nat : 4 * m * Erdos917.f 6 n ≤ (m + 4) * n ^ 2 := by
    have hf_le : Erdos917.f 6 n ≤ ((m + 4) * n ^ 2) / (4 * m) := by
      unfold Erdos917.f
      refine csSup_le hne ?_
      rintro k ⟨G, ⟨⟨hchi6, _⟩, hcrit_e⟩, rfl⟩
      have hnot5 : ¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v := by
        rintro ⟨f, hf⟩
        have hcol5 : G.Colorable 5 := ⟨SimpleGraph.Coloring.mk f (fun h => hf _ _ h)⟩
        have hle5 := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol5
        rw [hchi6] at hle5
        exact absurd hle5 (by decide)
      have hcol6 : ∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v := by
        have hcol6' : G.Colorable 6 :=
          SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi6])
        obtain ⟨col⟩ := hcol6'
        exact ⟨col, fun u v h => col.valid h⟩
      have hedge : ∀ u v : Fin n, G.Adj u v →
          ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y := by
        intro u v huv
        have hlt := hcrit_e s(u, v) huv
        change (G.deleteEdges {s(u, v)}).chromaticNumber < G.chromaticNumber at hlt
        rw [hchi6] at hlt
        have hle5 : (G.deleteEdges {s(u, v)}).chromaticNumber ≤ 5 := by
          cases h : (G.deleteEdges {s(u, v)}).chromaticNumber with
          | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
          | coe q =>
            rw [h] at hlt
            have hq : q < 6 := by exact_mod_cast hlt
            exact_mod_cast (by omega : q ≤ 5)
        obtain ⟨col⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle5
        refine ⟨col, fun x y hxy hne_e => ?_⟩
        exact col.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne_e⟩)
      have hord := hN₁ n hn1 G hnot5 hcol6 hedge
      rw [ordered_edges_eq_twice_ncard G] at hord
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * m)).mpr (by linarith)
    have h1 : 4 * m * (((m + 4) * n ^ 2) / (4 * m)) ≤ (m + 4) * n ^ 2 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    exact (Nat.mul_le_mul_left (4 * m) hf_le).trans h1
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlb_r : (m : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) * (Erdos917.f 6 n : ℝ) + 4 * (n : ℝ) ^ 2 := by
    exact_mod_cast hlb_nat
  have hub_r : 4 * (m : ℝ) * (Erdos917.f 6 n : ℝ) ≤ ((m : ℝ) + 4) * (n : ℝ) ^ 2 := by
    exact_mod_cast hub_nat
  change |(Erdos917.f 6 n : ℝ) - (n : ℝ) ^ 2 / 4| ≤ c * |(n : ℝ) ^ 2 / 4|
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4)]
  have h4m1 : (4 * (m : ℝ)) * (1 / (m : ℝ)) = 4 := by field_simp
  have habs : |(Erdos917.f 6 n : ℝ) - (n : ℝ) ^ 2 / 4| ≤ (1 / (m : ℝ)) * (n : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hinv : 1 / (m : ℝ) ≤ c / 4 := by
    have h1 := (div_lt_iff₀ hc).mp hm
    rw [div_le_iff₀ hm_r]
    linarith
  calc
    |(Erdos917.f 6 n : ℝ) - (n : ℝ) ^ 2 / 4| ≤ (1 / (m : ℝ)) * (n : ℝ) ^ 2 := habs
    _ ≤ (c / 4) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    _ = c * ((n : ℝ) ^ 2 / 4) := by ring
