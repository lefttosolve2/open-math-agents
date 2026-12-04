import OMAStatements.S_mo_331944

open MeasureTheory Finset OMA.S_mo_331944

private lemma degreeMass_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    0 ≤ degreeMass G j := by
  unfold degreeMass
  positivity

private lemma degreeMass_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    degreeMass G j ≤ 1 := by
  unfold degreeMass
  by_cases h0 : Fintype.card V = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    have hcard : (degreeClass G j).card ≤ Fintype.card V := by
      unfold degreeClass
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard

private lemma tree_sum_degrees {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    letI := Classical.decRel G.Adj
    ∑ v : V, G.degree v = 2 * (Fintype.card V - 1) := by
  classical
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  omega

private lemma tree_mean_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ j ∈ range N, (j : ℝ) * degreeMass G j = 2 - 2 / (Fintype.card V : ℝ) := by
  classical
  have hne : Nonempty V := hG.connected.nonempty
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hcard_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hsum_deg : ∑ j ∈ range N, (j : ℝ) * ((degreeClass G j).card : ℝ) =
      ∑ v : V, (G.degree v : ℝ) := by
    have hfib : ∑ j ∈ range N, ∑ v ∈ univ.filter (fun v : V => G.degree v = j), (G.degree v : ℝ) =
        ∑ v : V, (G.degree v : ℝ) := by
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro v _
      rw [Finset.mem_range]
      exact lt_of_lt_of_le (G.degree_lt_card_verts v) hN
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ v ∈ univ.filter (fun v : V => G.degree v = j), (G.degree v : ℝ) =
        ∑ _v ∈ univ.filter (fun v : V => G.degree v = j), (j : ℝ) :=
      Finset.sum_congr rfl fun v hv => by
        rw [Finset.mem_filter] at hv; rw [hv.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
  have hsum_val : (∑ v : V, (G.degree v : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have hnat : ∑ v : V, G.degree v = 2 * (Fintype.card V - 1) := tree_sum_degrees G hG
    have hcast : ((∑ v : V, G.degree v : ℕ) : ℝ) = ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hcard_pos] at hcast
    exact hcast
  calc ∑ j ∈ range N, (j : ℝ) * degreeMass G j
      = (∑ j ∈ range N, (j : ℝ) * ((degreeClass G j).card : ℝ)) / (Fintype.card V : ℝ) := by
        unfold degreeMass
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by rw [hsum_deg]
    _ = (2 * ((Fintype.card V : ℝ) - 1)) / (Fintype.card V : ℝ) := by rw [hsum_val]
    _ = 2 - 2 / (Fintype.card V : ℝ) := by field_simp [hcard_rpos.ne']

private lemma tree_card_one_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hc : Fintype.card V = 1) (v : V) :
    letI := Classical.decRel G.Adj
    G.degree v = 0 := by
  classical
  have := G.degree_lt_card_verts v
  omega

private lemma tree_card_two_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hc : Fintype.card V = 2) (v : V) :
    letI := Classical.decRel G.Adj
    G.degree v = 1 := by
  classical
  have hsum := tree_sum_degrees G hG
  rw [hc] at hsum
  have hle : ∀ u : V, G.degree u ≤ 1 := fun u => by
    have := G.degree_lt_card_verts u; omega
  have hsum_erase := Finset.add_sum_erase Finset.univ (fun u => G.degree u) (Finset.mem_univ v)
  have herase_le : ∑ u ∈ Finset.univ.erase v, G.degree u ≤ (Finset.univ.erase v).card * 1 := by
    calc ∑ u ∈ Finset.univ.erase v, G.degree u
        ≤ ∑ _u ∈ Finset.univ.erase v, 1 := Finset.sum_le_sum fun u _ => hle u
      _ = (Finset.univ.erase v).card * 1 := by simp
  have hcard_erase : (Finset.univ.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hc]
  have hv_le := hle v
  omega

private lemma degreeMass_const_of_all_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hne : 0 < Fintype.card V) (d : ℕ)
    (hall : ∀ v : V, letI := Classical.decRel G.Adj; G.degree v = d) (j : ℕ) :
    degreeMass G j = if j = d then 1 else 0 := by
  classical
  unfold degreeMass degreeClass
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.ne'
  by_cases hj : j = d
  · subst hj
    have hfilt : (Finset.univ.filter fun v : V => G.degree v = j) = Finset.univ := by
      ext v; simp [hall v]
    simp [hfilt, hpos]
  · have hfilt : (Finset.univ.filter fun v : V => G.degree v = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      rw [hall v]
      exact Ne.symm hj
    simp [hj, hfilt]

theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  intro Ω _ μ ν _ _ n k w _ T hT S hS hμ hν
  classical
  have hS_ex : ∃ ω, (degreeClass (T ω) k).Nonempty ∧
      IsMinimumTree (fun u v => w ω u.val v.val) (S ω) := hS.exists
  obtain ⟨ω₀, hω₀_ne, _⟩ := hS_ex
  have hn_pos : 0 < n := by
    have hne : Nonempty (Fin n) := (hT ω₀).1.1.connected.nonempty
    exact Fintype.card_pos_iff.mpr hne |> fun h => by simpa using h
  constructor
  · intro heq
    by_contra hgt
    push_neg at hgt
    have hn3 : 3 ≤ n := hgt
    have hT_int : ∀ j : ℕ, Integrable (fun ω => (j : ℝ) * degreeMass (T ω) j) μ := fun j =>
      ((Integrable.of_bound (hμ j) 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (degreeMass_nonneg _ _)]
        exact degreeMass_le_one _ _)).const_mul (j : ℝ))
    have hS_int : ∀ j : ℕ, Integrable (fun ω => (j : ℝ) * degreeMass (S ω) j) ν := fun j =>
      ((Integrable.of_bound (hν j) 1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (degreeMass_nonneg _ _)]
        exact degreeMass_le_one _ _)).const_mul (j : ℝ))
    have hsum_eq :
        (∫ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (T ω) j ∂μ) =
        ∫ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (S ω) j ∂ν := by
      rw [integral_finset_sum _ (fun j _ => hT_int j),
        integral_finset_sum _ (fun j _ => hS_int j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_const_mul, heq j]
    have hT_val : (∫ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (T ω) j ∂μ) = 2 - 2 / (n : ℝ) := by
      have hconst : ∀ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (T ω) j = 2 - 2 / (n : ℝ) := by
        intro ω
        have h := tree_mean_degree (T ω) (hT ω).1.1 n (by simp)
        simpa using h
      simp_rw [hconst]
      simp
    have hcard_lt : ∀ ω, (degreeClass (T ω) k).card < n := by
      intro ω
      have hle : (degreeClass (T ω) k).card ≤ n := by
        unfold degreeClass
        exact (Finset.card_filter_le _ _).trans (by simp)
      by_contra hnot
      have hcard_eq : (degreeClass (T ω) k).card = n := by omega
      have hall : ∀ v : Fin n, (T ω).degree v = k := by
        have hsub : degreeClass (T ω) k ⊆ Finset.univ := Finset.subset_univ _
        have heq_univ : degreeClass (T ω) k = Finset.univ :=
          Finset.eq_of_subset_of_card_le hsub (by simp [hcard_eq])
        intro v
        have hv : v ∈ degreeClass (T ω) k := heq_univ ▸ Finset.mem_univ v
        unfold degreeClass at hv
        rw [Finset.mem_filter] at hv
        exact hv.2
      have hsum_deg := tree_sum_degrees (T ω) (hT ω).1.1
      simp only [Fintype.card_fin] at hsum_deg
      have hsum_k : ∑ v : Fin n, (T ω).degree v = n * k := by
        simp [hall]
      rw [hsum_k] at hsum_deg
      have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases this with rfl | rfl | hk2
      · omega
      · omega
      · have hge : n * 2 ≤ n * k := Nat.mul_le_mul_left n hk2
        omega
    have hS_le : (∫ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (S ω) j ∂ν) ≤
        2 - 2 / ((n - 1 : ℕ) : ℝ) := by
      have hae : ∀ᵐ ω ∂ν, ∑ j ∈ range n, (j : ℝ) * degreeMass (S ω) j ≤
          2 - 2 / ((n - 1 : ℕ) : ℝ) := by
        filter_upwards [hS] with ω ⟨hne, hSmin⟩
        have hcard_lt' := hcard_lt ω
        have hcard_le : Fintype.card ↥(degreeClass (T ω) k) ≤ n := by
          rw [Fintype.card_coe]; exact le_of_lt hcard_lt'
        rw [tree_mean_degree (S ω) hSmin.1 n hcard_le, Fintype.card_coe]
        have hm_pos : (0 : ℝ) < ((degreeClass (T ω) k).card : ℝ) :=
          Nat.cast_pos.mpr hne.card_pos
        have hm_le : ((degreeClass (T ω) k).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (degreeClass (T ω) k).card ≤ n - 1 by omega)
        have hdiv : 2 / ((n - 1 : ℕ) : ℝ) ≤ 2 / ((degreeClass (T ω) k).card : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hm_pos hm_le
        linarith
      have hint_sum : Integrable (fun ω => ∑ j ∈ range n, (j : ℝ) * degreeMass (S ω) j) ν :=
        integrable_finset_sum _ fun j _ => hS_int j
      calc (∫ ω, ∑ j ∈ range n, (j : ℝ) * degreeMass (S ω) j ∂ν)
          ≤ ∫ _ω, (2 - 2 / ((n - 1 : ℕ) : ℝ)) ∂ν :=
            integral_mono_ae hint_sum (integrable_const _) hae
        _ = 2 - 2 / ((n - 1 : ℕ) : ℝ) := by simp
    have hstrict : 2 - 2 / ((n - 1 : ℕ) : ℝ) < 2 - 2 / (n : ℝ) := by
      have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      have hdiv : 2 / (n : ℝ) < 2 / ((n - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) h1 h2
      linarith
    linarith
  · intro hn2 j
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · have hT_all : ∀ ω (v : Fin 1), (T ω).degree v = 0 := fun ω v =>
        tree_card_one_deg (T ω) (hT ω).1.1 (Fintype.card_fin 1) v
      have hT_mass : ∀ ω, degreeMass (T ω) j = if j = 0 then 1 else 0 := fun ω =>
        degreeMass_const_of_all_eq (T ω) (by simp) 0 (hT_all ω) j
      have hS_mass : ∀ᵐ ω ∂ν, degreeMass (S ω) j = if j = 0 then 1 else 0 := by
        filter_upwards [hS] with ω ⟨hne, hSmin⟩
        have hcard1 : (degreeClass (T ω) k).card = 1 := by
          have hpos : 1 ≤ (degreeClass (T ω) k).card := hne.card_pos
          have hle : (degreeClass (T ω) k).card ≤ 1 := by
            unfold degreeClass
            exact (Finset.card_filter_le _ _).trans (by simp)
          omega
        have hfc : Fintype.card ↥(degreeClass (T ω) k) = 1 := by
          rw [Fintype.card_coe, hcard1]
        exact degreeMass_const_of_all_eq (S ω) (by omega) 0
          (fun v => tree_card_one_deg (S ω) hSmin.1 hfc v) j
      simp_rw [hT_mass]
      rw [integral_congr_ae hS_mass]
      simp
    · have hT_all : ∀ ω (v : Fin 2), (T ω).degree v = 1 := fun ω v =>
        tree_card_two_deg (T ω) (hT ω).1.1 (Fintype.card_fin 2) v
      have hT_mass : ∀ ω, degreeMass (T ω) j = if j = 1 then 1 else 0 := fun ω =>
        degreeMass_const_of_all_eq (T ω) (by simp) 1 (hT_all ω) j
      have hk1 : k = 1 := by
        obtain ⟨v, hv⟩ := hω₀_ne
        unfold degreeClass at hv
        rw [Finset.mem_filter] at hv
        rw [hT_all ω₀ v] at hv
        exact hv.2.symm
      have hS_mass : ∀ᵐ ω ∂ν, degreeMass (S ω) j = if j = 1 then 1 else 0 := by
        filter_upwards [hS] with ω ⟨_, hSmin⟩
        have hcard2 : (degreeClass (T ω) k).card = 2 := by
          have heq : degreeClass (T ω) k = Finset.univ := by
            ext v; unfold degreeClass; simp [hT_all ω v, hk1]
          rw [heq, Finset.card_univ, Fintype.card_fin]
        have hfc : Fintype.card ↥(degreeClass (T ω) k) = 2 := by
          rw [Fintype.card_coe, hcard2]
        exact degreeMass_const_of_all_eq (S ω) (by omega) 1
          (fun v => tree_card_two_deg (S ω) hSmin.1 hfc v) j
      simp_rw [hT_mass]
      rw [integral_congr_ae hS_mass]
      simp
