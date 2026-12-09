import OMAStatements.S_mo_408968

open MeasureTheory

namespace OMA.S_mo_408968

lemma sum_vol {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C) {n : ℕ}
    {P : Fin n → Set (EuclideanSpace ℝ (Fin 2))} (hP : IsDivision C n P) :
    ∑ i, (volume (P i)).toReal = (volume C).toReal := by
  obtain ⟨hconv, hunion, hdisj⟩ := hP
  have h1 : volume C = ∑ i, volume (P i) := by
    rw [← hunion, measure_iUnion₀]
    · exact tsum_fintype _
    · intro i j hij
      exact hdisj hij
    · intro i
      exact (hconv i).nullMeasurableSet (μ := volume)
  have hfin : ∀ i, volume (P i) ≠ ⊤ := by
    intro i
    refine ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono ?_)
    rw [← hunion]
    exact Set.subset_iUnion P i
  rw [h1, ENNReal.toReal_sum (fun i _ => hfin i)]

lemma equalize {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (V : ℝ) (hsum : ∑ i, a i = V)
    (hle : ∑ i, a i ^ 2 ≤ V ^ 2 / n) : ∀ i j, a i = a j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set m : ℝ := V / n with hm
  have hexp : ∑ i, (a i - m) ^ 2 = ∑ i, a i ^ 2 - 2 * m * V + n * m ^ 2 := by
    have : ∀ i, (a i - m) ^ 2 = a i ^ 2 - 2 * m * a i + m ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp
  have hnm : (n : ℝ) * m = V := by rw [hm]; field_simp
  have hle' : ∑ i, (a i - m) ^ 2 ≤ 0 := by
    rw [hexp]
    have : V ^ 2 / n = n * m ^ 2 := by rw [hm]; field_simp
    rw [this] at hle
    have h2 : 2 * m * V = 2 * n * m ^ 2 := by rw [← hnm]; ring
    rw [h2]
    nlinarith
  have hz : ∀ i, a i = m := by
    intro i
    have h0 : ∀ i ∈ Finset.univ, 0 ≤ (a i - m) ^ 2 := fun i _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg h0).mp (le_antisymm hle' (Finset.sum_nonneg h0)) i
      (Finset.mem_univ i)
    nlinarith [sq_nonneg (a i - m)]
  intro i j
  rw [hz i, hz j]


section meas

lemma meas_lt (a : ℝ) : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | a < z 0} :=
  measurableSet_lt measurable_const (by fun_prop)

lemma meas_le (a : ℝ) : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ a} :=
  measurableSet_le (by fun_prop) measurable_const

lemma slab_bound (C : Set (EuclideanSpace ℝ (Fin 2))) (M s t : ℝ)
    (hC : ∀ z ∈ C, |z 1| ≤ M) :
    volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}) ≤
      ENNReal.ofReal (t - s) * ENNReal.ofReal (2 * M) := by
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Set.Ioc s t, Set.Icc (-M) M]
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun i => by
    fin_cases i
    · exact measurableSet_Ioc
    · exact measurableSet_Icc)
  have hsub : C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t} ⊆ WithLp.ofLp ⁻¹' B := by
    rintro z ⟨hz, h1, h2⟩
    simp only [Set.mem_preimage, B, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two]
    exact ⟨⟨h1, h2⟩, abs_le.mp (hC z hz)⟩
  calc volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t})
      ≤ volume (WithLp.ofLp ⁻¹' B) := measure_mono hsub
    _ = volume B := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hB.nullMeasurableSet
    _ = ENNReal.ofReal (t - s) * ENNReal.ofReal (2 * M) := by
      show volume (Set.pi Set.univ ![Set.Ioc s t, Set.Icc (-M) M]) = _
      rw [volume_pi_pi]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioc,
        Real.volume_Icc]
      congr 2
      ring


noncomputable def G (C : Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ) : ℝ :=
  (volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ t})).toReal

lemma G_add {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsCompact C) (hconv : Convex ℝ C)
    {s t : ℝ} (hst : s ≤ t) :
    G C t = G C s + (volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t})).toReal := by
  have hsplit : C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ t} =
      (C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ s}) ∪
        (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hz, h⟩
      by_cases hs : z 0 ≤ s
      · exact Or.inl ⟨hz, hs⟩
      · exact Or.inr ⟨hz, not_le.mp hs, h⟩
    · rintro (⟨hz, h⟩ | ⟨hz, _, h⟩)
      · exact ⟨hz, h.trans hst⟩
      · exact ⟨hz, h⟩
  have hnm : NullMeasurableSet (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}) volume :=
    (hconv.nullMeasurableSet (μ := volume)).inter
      ((meas_lt s).inter (meas_le t)).nullMeasurableSet
  have hdis : AEDisjoint volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ s})
      (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}) := by
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2, _⟩
    exact absurd h1 (not_le.mpr h2)
  have hf1 : volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ s}) ≠ ⊤ :=
    ne_top_of_le_ne_top hCc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
  have hf2 : volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}) ≠ ⊤ :=
    ne_top_of_le_ne_top hCc.measure_lt_top.ne (measure_mono Set.inter_subset_left)
  unfold G
  rw [hsplit, measure_union₀ hnm hdis, ENNReal.toReal_add hf1 hf2]

lemma G_mono {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsCompact C) (hconv : Convex ℝ C)
    {s t : ℝ} (hst : s ≤ t) : G C s ≤ G C t := by
  rw [G_add hCc hconv hst]
  linarith [ENNReal.toReal_nonneg (a := volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | s < z 0 ∧ z 0 ≤ t}))]

lemma G_lip {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsCompact C) (hconv : Convex ℝ C)
    {M : ℝ} (hM : 0 ≤ M) (hC : ∀ z ∈ C, |z 1| ≤ M) :
    LipschitzWith ⟨2 * M, by positivity⟩ (G C) := by
  have key : ∀ s t : ℝ, s ≤ t → |G C t - G C s| ≤ 2 * M * |t - s| := by
    intro s t hst
    rw [G_add hCc hconv hst, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    have h1 := slab_bound C M s t hC
    have hfin : ENNReal.ofReal (t - s) * ENNReal.ofReal (2 * M) ≠ ⊤ := by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hst),
      ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  refine LipschitzWith.of_dist_le_mul (fun s t => ?_)
  simp only [Real.dist_eq]
  show |G C s - G C t| ≤ 2 * M * |s - t|
  rcases le_total s t with h | h
  · rw [abs_sub_comm (G C s), abs_sub_comm s]; exact key s t h
  · exact key t s h

lemma G_cont {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsCompact C) (hconv : Convex ℝ C)
    {M : ℝ} (hM : 0 ≤ M) (hC : ∀ z ∈ C, |z 1| ≤ M) : Continuous (G C) :=
  (G_lip hCc hconv hM hC).continuous


lemma convex_slab (a b : ℝ) : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | a < z 0 ∧ z 0 ≤ b} := by
  have h1 : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | a < z 0} :=
    convex_halfSpace_gt (f := fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear a
  have h2 : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ b} :=
    convex_halfSpace_le (f := fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear b
  exact h1.inter h2

lemma exists_equal {C : Set (EuclideanSpace ℝ (Fin 2))} (hCc : IsCompact C) (hconv : Convex ℝ C)
    (hV : 0 < volume C) {n : ℕ} (hn : 0 < n) :
    ∃ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C n P ∧
      ∀ i, (volume (P i)).toReal = (volume C).toReal / n := by
  obtain ⟨M, hM0⟩ := hCc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨z0, hz0⟩ := MeasureTheory.nonempty_of_measure_ne_zero hV.ne'
  have hM : 0 ≤ M := by
    have := hM0 hz0
    rw [mem_closedBall_zero_iff] at this
    exact (norm_nonneg _).trans this
  have hcoord : ∀ z ∈ C, ∀ i : Fin 2, |z i| ≤ M := by
    intro z hz i
    have := hM0 hz
    rw [mem_closedBall_zero_iff] at this
    exact (PiLp.norm_apply_le z i).trans this
  have hC1 : ∀ z ∈ C, |z 1| ≤ M := fun z hz => hcoord z hz 1
  have hcont := G_cont hCc hconv hM hC1
  set V : ℝ := (volume C).toReal with hVdef
  have hVpos : 0 < V := ENNReal.toReal_pos hV.ne' hCc.measure_lt_top.ne
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG0 : G C (-M - 1) = 0 := by
    unfold G
    have : C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ -M - 1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz, h⟩
      have := (abs_le.mp (hcoord z hz 0)).1
      simp only [Set.mem_ofPred_eq] at h
      linarith
    rw [this]; simp
  have hGV : G C (M + 1) = V := by
    unfold G
    have : C ∩ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ M + 1} = C := by
      rw [Set.inter_eq_left]
      intro z hz
      have := (abs_le.mp (hcoord z hz 0)).2
      simp only [Set.mem_ofPred_eq]
      linarith
    rw [this]
  have hex : ∀ k : ℕ, ∃ τ : ℝ, (k = 0 → τ = -M - 1) ∧ (n ≤ k → τ = M + 1) ∧
      (0 < k → k < n → G C τ = k * V / n) := by
    intro k
    by_cases h0 : k = 0
    · exact ⟨-M - 1, fun _ => rfl, fun h => by omega, fun h => by omega⟩
    by_cases h1 : n ≤ k
    · exact ⟨M + 1, fun h => absurd h h0, fun _ => rfl, fun _ h => by omega⟩
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hkn : (k : ℝ) < n := by exact_mod_cast not_le.mp h1
      have hmem : (k : ℝ) * V / n ∈ Set.Icc (G C (-M - 1)) (G C (M + 1)) := by
        rw [hG0, hGV]
        constructor
        · positivity
        · rw [div_le_iff₀ hn']
          nlinarith
      obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc (by linarith : -M - 1 ≤ M + 1)
        hcont.continuousOn hmem
      exact ⟨τ, fun h => absurd h h0, fun h => absurd h h1, fun _ _ => hτ⟩
  choose t ht0 htn htm using hex
  have hGt : ∀ k, k ≤ n → G C (t k) = k * V / n := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [ht0 0 rfl, hG0]; simp
    by_cases h1 : k = n
    · subst h1; rw [htn k le_rfl, hGV]; field_simp
    · exact htm k (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hk h1)
  have hlt : ∀ k, k < n → t k < t (k + 1) := by
    intro k hk
    by_contra hcon
    push Not at hcon
    have h1 := G_mono hCc hconv hcon
    rw [hGt k hk.le, hGt (k + 1) hk] at h1
    push_cast at h1
    have : (k : ℝ) * V / n < ((k : ℝ) + 1) * V / n := by
      rw [div_lt_div_iff_of_pos_right hn']
      nlinarith
    linarith
  have hmono : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
      intro hj
      exact (ih (by omega)).trans (hlt j (by omega)).le
  refine ⟨fun k => C ∩ {z : EuclideanSpace ℝ (Fin 2) | t k < z 0 ∧ z 0 ≤ t (k + 1)}, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact hconv.inter (convex_slab _ _)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun k => Set.inter_subset_left) ?_
    intro z hz
    have hz0 := abs_le.mp (hcoord z hz 0)
    have hex2 : ∃ m, z 0 ≤ t m := ⟨n, by rw [htn n le_rfl]; linarith [hz0.2]⟩
    have hspec := Nat.find_spec hex2
    have hmn : Nat.find hex2 ≤ n := Nat.find_min' hex2 (by rw [htn n le_rfl]; linarith [hz0.2])
    have hm0 : Nat.find hex2 ≠ 0 := by
      intro h
      rw [h, ht0 0 rfl] at hspec
      linarith [hz0.1]
    have hk : Nat.find hex2 - 1 < n := by omega
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex2 - 1, hk⟩, hz, ?_, ?_⟩
    · have := Nat.find_min hex2 (m := Nat.find hex2 - 1) (by omega)
      exact not_le.mp this
    · have h5 : Nat.find hex2 - 1 + 1 = Nat.find hex2 := by omega
      simp only [h5]
      exact hspec
  · intro i j hij
    have key : ∀ i j : Fin n, i < j →
        volume ((C ∩ {z : EuclideanSpace ℝ (Fin 2) | t i < z 0 ∧ z 0 ≤ t (i + 1)}) ∩
          (C ∩ {z : EuclideanSpace ℝ (Fin 2) | t j < z 0 ∧ z 0 ≤ t (j + 1)})) = 0 := by
      intro i j hlt'
      have : (C ∩ {z : EuclideanSpace ℝ (Fin 2) | t i < z 0 ∧ z 0 ≤ t (i + 1)}) ∩
          (C ∩ {z : EuclideanSpace ℝ (Fin 2) | t j < z 0 ∧ z 0 ≤ t (j + 1)}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨⟨_, _, h1⟩, ⟨_, h2, _⟩⟩
        have := hmono (i + 1) j (by exact_mod_cast hlt') j.2.le
        linarith
      rw [this]; simp
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [Set.inter_comm]; exact key j i h
  · intro k
    have h := G_add hCc hconv (hlt k k.2).le
    rw [hGt k k.2.le, hGt (k + 1) k.2] at h
    push_cast at h
    have h2 : (volume (C ∩ {z : EuclideanSpace ℝ (Fin 2) | t k < z 0 ∧ z 0 ≤ t (k + 1)})).toReal =
        ((k : ℝ) + 1) * V / n - k * V / n := by linarith
    rw [h2]
    field_simp
    ring

end meas

end OMA.S_mo_408968

theorem OMA.solution : type_of% @OMA.S_mo_408968.main := by
  intro C n hn hconv hCc hV
  obtain ⟨P0, hP0, hvol0⟩ := OMA.S_mo_408968.exists_equal hCc hconv hV hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : ∀ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)), ∀ i,
      OMA.S_mo_408968.Q (P i) = (volume (P i)).toReal ^ 2 := fun P i => rfl
  have hlow : ∀ P : Fin n → Set (EuclideanSpace ℝ (Fin 2)), OMA.S_mo_408968.IsDivision C n P →
      (volume C).toReal ^ 2 / n ≤ ∑ i, OMA.S_mo_408968.Q (P i) := by
    intro P hP
    have h1 := OMA.S_mo_408968.sum_vol hCc hP
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (volume (P i)).toReal)
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    simp only [hQ]
    rw [div_le_iff₀ hn']
    linarith
  have hval0 : ∑ i, OMA.S_mo_408968.Q (P0 i) = (volume C).toReal ^ 2 / n := by
    simp only [hQ, hvol0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨⟨P0, hP0, fun P' hP' => ?_⟩, fun P hP hmin i j => ?_⟩
  · rw [hval0]
    exact mul_le_mul_of_nonneg_left (hlow P' hP') (by positivity)
  · have h1 := hmin P0 hP0
    rw [hval0] at h1
    have h2 : ∑ i, OMA.S_mo_408968.Q (P i) ≤ (volume C).toReal ^ 2 / n := by
      have := mul_le_mul_of_nonneg_left h1 hn'.le
      simp only [one_div] at this
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul, one_mul] at this
      exact this
    have h3 := OMA.S_mo_408968.equalize hn (fun i => (volume (P i)).toReal) (volume C).toReal
      (OMA.S_mo_408968.sum_vol hCc hP) (by simpa only [hQ] using h2) i j
    simp only [hQ]
    rw [h3]
