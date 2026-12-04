import OMAStatements.S_mo_492338

namespace OMA.P_mo_492338

open OMA.S_mo_492338

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section

@[simp] lemma cross_adj {n : ℕ} (w : Sample n) (i j : Fin n) :
    (graph w).Adj (.inl i) (.inr j) ↔ w (i, j) = true := by
  simp [graph, SimpleGraph.fromRel_adj]

def respectsParts {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  (∀ i j, ¬ G.Adj (.inl i) (.inl j)) ∧ (∀ i j, ¬ G.Adj (.inr i) (.inr j))

lemma graph_respectsParts {n : ℕ} (w : Sample n) : respectsParts (graph w) := by
  constructor <;> intro i j <;> simp [graph, SimpleGraph.fromRel_adj]

def sampleOf {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) : Sample n := by
  classical
  exact fun e => decide (G.Adj (.inl e.1) (.inr e.2))

lemma sampleOf_graph {n : ℕ} (w : Sample n) : sampleOf (graph w) = w := by
  funext e
  rcases e with ⟨i, j⟩
  simp [sampleOf]

lemma graph_sampleOf {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (h : respectsParts G) :
    graph (sampleOf G) = G := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [(graph_respectsParts (sampleOf G)).1 i j, h.1 i j]
    | inr j => simp [sampleOf]
  | inr j =>
    cases y with
    | inl i => rw [(graph (sampleOf G)).adj_comm, G.adj_comm]; simp [sampleOf]
    | inr i => simp [(graph_respectsParts (sampleOf G)).2 j i, h.2 j i]

def labelledBipartiteEquiv (n : ℕ) :
    Sample n ≃ {G : SimpleGraph (Fin n ⊕ Fin n) // respectsParts G} where
  toFun w := ⟨graph w, graph_respectsParts w⟩
  invFun G := sampleOf G.1
  left_inv := sampleOf_graph
  right_inv G := Subtype.ext (graph_sampleOf G.1 G.2)

lemma density_pos_of_edge {n : ℕ} {w : Sample n} {e : Edge n} (he : w e = true) :
    0 < density (graph w) Finset.univ Finset.univ := by
  classical
  have hn : 0 < n := e.1.pos
  have hc : 0 < edgeCount (graph w) Finset.univ Finset.univ := by
    apply Finset.card_pos.mpr
    exact ⟨e, by simpa [cross_adj] using he⟩
  unfold density
  apply div_pos
  · exact_mod_cast hc
  · simp only [Finset.card_univ, Fintype.card_fin]
    positivity

lemma not_regular_of_degree {n : ℕ} {w : Sample n} {ε : ℝ} (hε : ε < 1)
    (hdeg : ∀ i j l, w (i, j) = true → w (i, l) = true → j = l)
    {X Y : Finset (Fin n)} (hX : 2 ≤ X.card) (hs : X.card = Y.card)
    (hd : 0 < density (graph w) X Y) : ¬ Regular (graph w) ε X Y := by
  classical
  let t := X.card / 2
  have ht0 : 0 < t := by dsimp [t]; omega
  have htX : t < X.card := by dsimp [t]; omega
  obtain ⟨X₀, hX₀, hx⟩ := Finset.exists_subset_card_eq htX.le
  let N (i : Fin n) := Y.filter fun j => w (i, j) = true
  have hN (i : Fin n) : (N i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj l hl
    exact hdeg i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
  let U := X₀.biUnion N
  have hu : U.card ≤ t := calc
    _ ≤ ∑ i ∈ X₀, (N i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ X₀, (1 : ℕ) := Finset.sum_le_sum fun i _ => hN i
    _ = t := by simp [hx]
  have hUy : (U ∩ Y).card ≤ t :=
    (Finset.card_le_card Finset.inter_subset_left).trans hu
  have hyc : Y.card - t ≤ (Y \ U).card := by rw [Finset.card_sdiff]; omega
  obtain ⟨Y₀, hY₀, hy⟩ := Finset.exists_subset_card_eq hyc
  have hY₀Y : Y₀ ⊆ Y := hY₀.trans Finset.sdiff_subset
  have hzero : edgeCount (graph w) X₀ Y₀ = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heprod, heedge⟩ := Finset.mem_filter.mp he
    obtain ⟨hei, hej⟩ := Finset.mem_product.mp heprod
    have hmem : e.2 ∈ U := Finset.mem_biUnion.mpr
      ⟨e.1, hei, Finset.mem_filter.mpr ⟨hY₀Y hej, (cross_adj ..).mp heedge⟩⟩
    exact (Finset.mem_sdiff.mp (hY₀ hej)).2 hmem
  let α : ℝ := (t : ℝ) / (X.card : ℝ)
  have hXR : 0 < (X.card : ℝ) := by exact_mod_cast (show 0 < X.card by omega)
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht0
  have htXR : (t : ℝ) < X.card := by exact_mod_cast htX
  have hα : α ∈ Ioo 0 1 :=
    ⟨div_pos htR hXR, (div_lt_one hXR).2 htXR⟩
  have hαx : α * (X.card : ℝ) = (t : ℝ) := div_mul_cancel₀ _ hXR.ne'
  have hαy : (Y₀.card : ℝ) = (1 - α) * (Y.card : ℝ) := by
    rw [hy, Nat.cast_sub (by omega : t ≤ Y.card), ← hs, sub_mul, one_mul, hαx]
  intro H
  have hl := (H α hα X₀ hX₀ Y₀ hY₀Y (by rw [hx, hαx]) hαy).1
  have hdz : density (graph w) X₀ Y₀ = 0 := by simp [density, hzero]
  rw [hdz] at hl
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hε.le) hd.le)) hl

lemma everywhere_of_degree {n m : ℕ} {w : Sample n} {ε : ℝ} (hm : 2 ≤ m)
    (hε : ε < 1) (hdeg : ∀ i j l, w (i, j) = true → w (i, l) = true → j = l)
    (hd : 0 < density (graph w) Finset.univ Finset.univ) : everywhere (graph w) ε m := by
  intro X Y hX hs hthreshold
  have hn : 0 < n := by
    have hXn : X.card ≤ n := by simpa using Finset.card_le_univ X
    omega
  have hmn : 0 < (m : ℝ) / (n : ℝ) := by positivity
  exact not_regular_of_degree hε hdeg (hm.trans hX) hs
    ((mul_pos hd hmn).trans_le hthreshold)

end
noncomputable section

lemma coe_parameterNN (p : unitInterval) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
  calc
    _ = ENNReal.ofReal (unitInterval.toNNReal p : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = _ := rfl

lemma coin_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
  exact coe_parameterNN p

lemma coin_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
  exact coe_parameterNN (unitInterval.symm p)

lemma cylinder {n : ℕ} (p : unitInterval) (s : Finset (Edge n)) (a : Sample n) :
    law n p {w | ∀ e ∈ s, w e = a e} = ∏ e ∈ s, bernoulliMeasure true false p {a e} := by
  classical
  let A (e : Edge n) : Set Bool := if e ∈ s then {a e} else univ
  have hset : {w : Sample n | ∀ e ∈ s, w e = a e} = univ.pi A := by
    ext w
    simp only [mem_ofPred_eq, mem_pi, mem_univ, forall_const]
    constructor
    · intro h e
      by_cases he : e ∈ s
      · simp [A, he, h e he]
      · simp [A, he]
    · intro h e he
      simpa [A, he] using h e
  have hfactor (e : Edge n) : bernoulliMeasure true false p (A e) =
      if e ∈ s then bernoulliMeasure true false p {a e} else 1 := by
    by_cases he : e ∈ s <;> simp [A, he]
  rw [hset, law, Measure.pi_pi]
  simp only [hfactor]
  rw [← Finset.prod_filter]
  simp

lemma true_cylinder {n : ℕ} (p : unitInterval) (s : Finset (Edge n)) :
    law n p {w | ∀ e ∈ s, w e = true} = ENNReal.ofReal (p : ℝ) ^ s.card := by
  rw [cylinder p s (fun _ => true)]
  simp only [coin_true, Finset.prod_const]

def emptyGraphSamples (n : ℕ) : Set (Sample n) := {w | ∀ e, w e = false}

lemma empty_mass (n : ℕ) (p : unitInterval) :
    law n p (emptyGraphSamples n) = ENNReal.ofReal ((1 - (p : ℝ)) ^ (n * n)) := by
  have hset : emptyGraphSamples n = (univ : Set (Edge n)).pi (fun _ => ({false} : Set Bool)) := by
    ext w
    simp [emptyGraphSamples]
  rw [hset, law, Measure.pi_pi, ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  simp only [coin_false, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

def doubleEdge {n : ℕ} (v : Fin n × Fin n × Fin n) : Set (Sample n) :=
  {w | v.2.1 ≠ v.2.2 ∧ w (v.1, v.2.1) = true ∧ w (v.1, v.2.2) = true}

lemma doubleEdge_mass_le {n : ℕ} (p : unitInterval) (v : Fin n × Fin n × Fin n) :
    law n p (doubleEdge v) ≤ ENNReal.ofReal (p : ℝ) ^ 2 := by
  classical
  rcases v with ⟨i, j, l⟩
  by_cases h : j = l
  · subst l
    simp [doubleEdge]
  · have hp : (i, j) ≠ (i, l) := fun h' => h (congrArg Prod.snd h')
    have hset : doubleEdge (i, j, l) =
        {w : Sample n | ∀ e ∈ ({(i, j), (i, l)} : Finset (Edge n)), w e = true} := by
      ext w
      simp [doubleEdge, h]
    rw [hset, true_cylinder]
    simp [hp]

lemma doubles_mass (n : ℕ) (p : unitInterval) :
    law n p (⋃ v : Fin n × Fin n × Fin n, doubleEdge v) ≤
      ENNReal.ofReal ((n : ℝ) ^ 3 * (p : ℝ) ^ 2) := by
  calc
    _ ≤ ∑' v : Fin n × Fin n × Fin n, law n p (doubleEdge v) := measure_iUnion_le _
    _ ≤ ∑' _v : Fin n × Fin n × Fin n, ENNReal.ofReal (p : ℝ) ^ 2 :=
      ENNReal.tsum_le_tsum fun v => doubleEdge_mass_le p v
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow p.2.1]
      simp [tsum_fintype, Fintype.card_prod, pow_succ, mul_assoc, mul_comm]

lemma parameter_eq {k : ℕ} (hk : 2 ≤ k) : (parameter k : ℝ) = ((k : ℝ) ^ 5)⁻¹ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  change (max (k : ℝ) 1 ^ 5)⁻¹ = ((k : ℝ) ^ 5)⁻¹
  rw [max_eq_left hk']

lemma empty_mass_bound {k : ℕ} (hk : 2 ≤ k) :
    law (k ^ 3) (parameter k) (emptyGraphSamples (k ^ 3)) ≤
      ENNReal.ofReal ((k : ℝ)⁻¹) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [empty_mass]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (- (parameter k : ℝ)) ^ (k ^ 3 * k ^ 3) :=
      pow_le_pow_left₀ (sub_nonneg.mpr (parameter k).2.2) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (- (k : ℝ)) := by
      rw [← Real.exp_nat_mul, parameter_eq hk]
      congr 1
      push_cast
      field_simp
    _ ≤ (k : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hkR (by linarith [Real.add_one_le_exp (k : ℝ)])

lemma doubles_mass_bound {k : ℕ} (hk : 2 ≤ k) :
    law (k ^ 3) (parameter k) (⋃ v : Fin (k ^ 3) × Fin (k ^ 3) × Fin (k ^ 3),
      doubleEdge v) ≤ ENNReal.ofReal ((k : ℝ)⁻¹) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine (doubles_mass _ _).trans_eq ?_
  congr 1
  rw [parameter_eq hk]
  push_cast
  field_simp

lemma complement_subset {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε < 1) :
    (counterexampleEvent k ε)ᶜ ⊆ emptyGraphSamples (k ^ 3) ∪
      (⋃ v : Fin (k ^ 3) × Fin (k ^ 3) × Fin (k ^ 3), doubleEdge v) := by
  intro w hw
  by_cases hzero : w ∈ emptyGraphSamples (k ^ 3)
  · exact Or.inl hzero
  by_cases htwo : w ∈ ⋃ v : Fin (k ^ 3) × Fin (k ^ 3) × Fin (k ^ 3), doubleEdge v
  · exact Or.inr htwo
  exfalso
  apply hw
  have hedge : ∃ e, w e = true := by
    by_contra! h
    apply hzero
    intro e
    cases he : w e
    · rfl
    · exact (h e he).elim
  obtain ⟨e, he⟩ := hedge
  have hd := density_pos_of_edge he
  have hdeg i j l (hj : w (i, j) = true) (hl : w (i, l) = true) : j = l := by
    by_contra hne
    exact htwo (Set.mem_iUnion.mpr ⟨(i, j, l), hne, hj, hl⟩)
  have hm : 2 ≤ k ^ 2 := calc
    2 ≤ k := hk
    _ ≤ k ^ 2 := by nlinarith
  exact ⟨hd, everywhere_of_degree hm hε hdeg hd⟩

lemma actual_bound : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    law (k ^ 3) (parameter k) (counterexampleEvent k ε)ᶜ ≤ (2 : ℝ≥0∞) / k := by
  intro k hk ε _ hε
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnonneg : 0 ≤ (k : ℝ)⁻¹ := by positivity
  calc
    _ ≤ law (k ^ 3) (parameter k) (emptyGraphSamples (k ^ 3) ∪
        (⋃ v : Fin (k ^ 3) × Fin (k ^ 3) × Fin (k ^ 3), doubleEdge v)) :=
      measure_mono (complement_subset hk hε)
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((k : ℝ)⁻¹) + ENNReal.ofReal ((k : ℝ)⁻¹) :=
      add_le_add (empty_mass_bound hk) (doubles_mass_bound hk)
    _ = _ := by
      rw [← ENNReal.ofReal_add hnonneg hnonneg, ← two_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hkR]
      simp [div_eq_mul_inv]

lemma answer : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (1 : ℝ≥0∞) - 2 / k ≤ law (k ^ 3) (parameter k) (counterexampleEvent k ε) := by
  intro k hk ε hε hε'
  let μ := law (k ^ 3) (parameter k)
  have : IsProbabilityMeasure μ := by dsimp [μ, law]; infer_instance
  let S := counterexampleEvent k ε
  have hs : MeasurableSet S := (Set.toFinite S).measurableSet
  apply tsub_le_iff_right.mpr
  calc
    1 = μ S + μ Sᶜ := by rw [measure_add_measure_compl hs, measure_univ]
    _ ≤ μ S + 2 / k := add_le_add_right (actual_bound k hk ε hε hε') _

end

end OMA.P_mo_492338

theorem OMA.solution : type_of% @OMA.S_mo_492338.main := OMA.P_mo_492338.answer
