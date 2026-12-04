import OMAStatements.S_mo_46708

open scoped BigOperators Classical
open Filter Topology
open OMA.S_mo_46708

namespace Mo46708Proof

/-! ### Helper lemmas for `edges` and `spinValue` -/

lemma edges_bot (n : ℕ) : edges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext e
  simp [edges]

lemma spinValue_bot_one {q : ℕ} (W : Fin q → Fin q → ℝ) :
    spinValue W (⊥ : SimpleGraph (Fin 1)) = (q : ℝ) := by
  unfold spinValue
  rw [edges_bot]
  simp

/-! ### Part 1: Compactness characterization of `HasUniformEdgeModel` -/

private def c4e01 : Edge 4 := ⟨(0, 1), by decide⟩
private def c4e12 : Edge 4 := ⟨(1, 2), by decide⟩
private def c4e23 : Edge 4 := ⟨(2, 3), by decide⟩
private def c4e03 : Edge 4 := ⟨(0, 3), by decide⟩

lemma edges_cycleGraph4 :
    edges (SimpleGraph.cycleGraph 4) = {c4e01, c4e12, c4e23, c4e03} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq,
    c4e01, c4e12, c4e23, c4e03, SimpleGraph.cycleGraph_adj]
  fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.cycleGraph_adj] <;> decide

lemma spinValue_cycleGraph4 {q : ℕ} (W : Fin q → Fin q → ℝ)
    (hW : ∀ i j, W i j = W j i) :
    spinValue W (SimpleGraph.cycleGraph 4) =
      ∑ a : Fin q, ∑ c : Fin q, (∑ b : Fin q, W a b * W b c) ^ 2 := by
  unfold spinValue
  rw [edges_cycleGraph4]
  have hprod : ∀ label : Fin 4 → Fin q,
      (∏ e ∈ ({c4e01, c4e12, c4e23, c4e03} : Finset (Edge 4)),
        W (label e.val.1) (label e.val.2)) =
        (W (label 0) (label 1) * W (label 1) (label 2)) *
        (W (label 0) (label 3) * W (label 3) (label 2)) := by
    intro label
    have h1 : c4e01 ∉ ({c4e12, c4e23, c4e03} : Finset (Edge 4)) := by decide
    have h2 : c4e12 ∉ ({c4e23, c4e03} : Finset (Edge 4)) := by decide
    have h3 : c4e23 ∉ ({c4e03} : Finset (Edge 4)) := by decide
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]
    simp only [c4e01, c4e12, c4e23, c4e03]
    rw [hW (label 2) (label 3)]
    ring
  simp_rw [hprod]
  let e4 : (Fin 4 → Fin q) ≃ (Fin q × Fin q) × (Fin q × Fin q) :=
    { toFun := fun f => ((f 0, f 2), (f 1, f 3))
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.1.2
        | ⟨3, _⟩ => p.2.2
      left_inv := fun f => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => rfl }
  rw [← Equiv.sum_comp e4.symm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1; ext a
  congr 1; ext c
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ b : Fin q, ∑ d : Fin q, (W a b * W b c) * (W a d * W d c)) =
        (∑ b : Fin q, W a b * W b c) * (∑ d : Fin q, W a d * W d c) := by
    rw [Finset.sum_mul]
    congr 1; ext b
    rw [Finset.mul_sum]
  simpa [e4, sq] using hsplit

lemma spinValue_cycleGraph4_nonneg {q : ℕ} (W : Fin q → Fin q → ℝ)
    (hW : ∀ i j, W i j = W j i) :
    0 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
  rw [spinValue_cycleGraph4 W hW]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma abs_le_fourth_root_cycleGraph4 {q : ℕ} (W : Fin q → Fin q → ℝ)
    (hW : ∀ i j, W i j = W j i) (i j : Fin q) :
    |W i j| ≤ Real.sqrt (Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4))) := by
  have h1 : (W i j) ^ 2 ≤ ∑ b : Fin q, W i b * W b i := by
    have hterm : W i j * W j i ≤ ∑ b : Fin q, W i b * W b i :=
      Finset.single_le_sum (f := fun b => W i b * W b i)
        (fun b _ => by rw [hW b i]; exact mul_self_nonneg (W i b)) (Finset.mem_univ j)
    simpa [hW j i, sq] using hterm
  have h2 : ((W i j) ^ 2) ^ 2 ≤ (∑ b : Fin q, W i b * W b i) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (∑ b : Fin q, W i b * W b i) ^ 2 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
    rw [spinValue_cycleGraph4 W hW]
    have hinner : (∑ b : Fin q, W i b * W b i) ^ 2 ≤
        ∑ c : Fin q, (∑ b : Fin q, W i b * W b c) ^ 2 :=
      Finset.single_le_sum (f := fun c => (∑ b : Fin q, W i b * W b c) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_trans hinner (Finset.single_le_sum
      (f := fun a => ∑ c : Fin q, (∑ b : Fin q, W a b * W b c) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h4 : ((W i j) ^ 2) ^ 2 ≤ spinValue W (SimpleGraph.cycleGraph 4) := le_trans h2 h3
  have h5 : (W i j) ^ 2 ≤ Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4)) := by
    rw [← Real.sqrt_sq (sq_nonneg (W i j))]
    exact Real.sqrt_le_sqrt h4
  have h6 : |W i j| ≤ Real.sqrt (Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4))) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h5
  exact h6

lemma continuous_spinValue {n q : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous (fun W : Fin q → Fin q → ℝ => spinValue W G) := by
  unfold spinValue
  refine continuous_finset_sum _ fun label _ => ?_
  refine continuous_finset_prod _ fun e _ => ?_
  exact (continuous_apply (label e.val.2)).comp (continuous_apply (label e.val.1))

lemma part1 (f : GraphParameter) :
    HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1) := by
  constructor
  · rintro ⟨q, W, hWsymm, hWf⟩
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [← hWf 1 ⊥, spinValue_bot_one]
    · rw [← hWf 4 (SimpleGraph.cycleGraph 4)]
      exact spinValue_cycleGraph4_nonneg W hWsymm
    · intro N
      refine ⟨W, fun i j => ⟨hWsymm i j, ?_⟩, fun n G _ => ?_⟩
      · rw [← hWf 4 (SimpleGraph.cycleGraph 4)]
        exact abs_le_fourth_root_cycleGraph4 W hWsymm i j
      · rw [hWf n G, sub_self, abs_zero]
        positivity
  · rintro ⟨q, _, _, happrox⟩
    choose Wseq hWbd hWerr using happrox
    let R : ℝ := Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))
    let K : Set (Fin q → Fin q → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
    have hK_compact : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hWseq_mem : ∀ N, Wseq N ∈ K := by
      intro N i _ j _
      exact abs_le.mp (hWbd N i j).2
    obtain ⟨W, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hWseq_mem
    refine ⟨q, W, ?_, ?_⟩
    · intro i j
      have h1 : Tendsto (fun k => Wseq (φ k) i j) atTop (nhds (W i j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_tendsto i) j
      have h2 : Tendsto (fun k => Wseq (φ k) j i) atTop (nhds (W j i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_tendsto j) i
      have heq : (fun k => Wseq (φ k) i j) = (fun k => Wseq (φ k) j i) := by
        funext k; exact (hWbd (φ k) i j).1
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · intro n G
      have h1 : Tendsto (fun k => spinValue (Wseq (φ k)) G) atTop (nhds (spinValue W G)) :=
        (continuous_spinValue G).continuousAt.tendsto.comp hφ_tendsto
      have h2 : Tendsto (fun k => spinValue (Wseq (φ k)) G) atTop (nhds (f n G)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ε)
        refine ⟨max n K₀, fun k hk => ?_⟩
        have hnk : n ≤ φ k := le_trans (le_of_max_le_left hk) (hφ_mono.id_le k)
        have hK₀k : K₀ ≤ φ k := le_trans (le_of_max_le_right hk) (hφ_mono.id_le k)
        rw [Real.dist_eq]
        have herr := hWerr (φ k) n G hnk
        have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
        have hlt : 1 / ((φ k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hpos]
          have h1' : 1 / ε < (φ k : ℝ) + 1 := by
            have : (K₀ : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hK₀k
            linarith
          have h2' := (div_lt_iff₀ hε).mp h1'
          linarith
        exact lt_of_le_of_lt herr hlt
      exact tendsto_nhds_unique h1 h2

/-! ### Part 2: Fortuin–Kasteleyn expansion of the random-cluster / Potts model -/

lemma spanningGraph_adj_iff {n : ℕ} (A : Finset (Edge n)) (u v : Fin n) :
    (spanningGraph A).Adj u v ↔
      ∃ p ∈ A, (p.val.1 = u ∧ p.val.2 = v) ∨ (p.val.1 = v ∧ p.val.2 = u) := by
  unfold spanningGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨p, hpA, hpeq⟩, _⟩
    refine ⟨p, hpA, ?_⟩
    have := Sym2.eq_iff.mp hpeq.symm
    tauto
  · rintro ⟨p, hpA, hpuv⟩
    refine ⟨⟨p, hpA, ?_⟩, ?_⟩
    · rcases hpuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · rcases hpuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ne_of_lt p.property
      · exact ne_of_gt p.property

lemma constant_label_card {n q : ℕ} (A : Finset (Edge n)) :
    (Finset.univ.filter (fun label : Fin n → Fin q =>
      ∀ e ∈ A, label e.val.1 = label e.val.2)).card =
      q ^ Nat.card (spanningGraph A).ConnectedComponent := by
  letI : Fintype (spanningGraph A).ConnectedComponent :=
    Fintype.ofSurjective (spanningGraph A).connectedComponentMk
      (fun c => SimpleGraph.ConnectedComponent.ind (fun u => ⟨u, rfl⟩) c)
  let e : {label : Fin n → Fin q // ∀ p ∈ A, label p.val.1 = label p.val.2} ≃
      ((spanningGraph A).ConnectedComponent → Fin q) :=
    { toFun := fun label =>
        SimpleGraph.ConnectedComponent.lift label.val (fun u v p hp => by
          induction p with
          | nil => rfl
          | cons hadj _ ih =>
            rw [spanningGraph_adj_iff] at hadj
            rcases hadj with ⟨e', he'A, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact (label.property e' he'A).trans (ih hp.of_cons)
            · exact (label.property e' he'A).symm.trans (ih hp.of_cons))
      invFun := fun g =>
        ⟨fun u => g ((spanningGraph A).connectedComponentMk u), fun p hpA => by
          apply congrArg g
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact SimpleGraph.Adj.reachable ((spanningGraph_adj_iff A p.val.1 p.val.2).mpr
            ⟨p, hpA, Or.inl ⟨rfl, rfl⟩⟩)⟩
      left_inv := fun label => by
        ext u
        rfl
      right_inv := fun g => by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | _ u => rfl }
  have h1 : (Finset.univ.filter (fun label : Fin n → Fin q =>
      ∀ p ∈ A, label p.val.1 = label p.val.2)).card =
      Fintype.card {label : Fin n → Fin q // ∀ p ∈ A, label p.val.1 = label p.val.2} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

lemma part2 (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)) :
    randomCluster (q : ℝ) v n G =
      spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G := by
  unfold randomCluster spinValue
  have hexp : ∀ label : Fin n → Fin q,
      (∏ e ∈ edges G, (1 + if label e.val.1 = label e.val.2 then v else 0)) =
        ∑ A ∈ (edges G).powerset,
          ∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0) := by
    intro label
    have hcomm : (∏ e ∈ edges G, (1 + if label e.val.1 = label e.val.2 then v else 0)) =
        ∏ e ∈ edges G, ((if label e.val.1 = label e.val.2 then v else 0) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hinner : ∀ label : Fin n → Fin q,
      (∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0)) =
        if ∀ e ∈ A, label e.val.1 = label e.val.2 then v ^ A.card else 0 := by
    intro label
    by_cases h : ∀ e ∈ A, label e.val.1 = label e.val.2
    · rw [if_pos h]
      calc (∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0))
          = ∏ _e ∈ A, v := Finset.prod_congr rfl fun e he => if_pos (h e he)
        _ = v ^ A.card := Finset.prod_const v
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨e, heA, hne⟩
      exact Finset.prod_eq_zero heA (if_neg hne)
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [constant_label_card A]
  push_cast
  rfl

/-! ### Part 3: Characterization of `HasUniformEdgeModel (randomCluster q v)` -/

lemma randomCluster_bot_one (q v : ℝ) :
    randomCluster q v 1 (⊥ : SimpleGraph (Fin 1)) = q := by
  unfold randomCluster
  rw [edges_bot, Finset.powerset_empty, Finset.sum_singleton]
  have hcard : Nat.card (spanningGraph (∅ : Finset (Edge 1))).ConnectedComponent = 1 := by
    haveI : Unique (spanningGraph (∅ : Finset (Edge 1))).ConnectedComponent :=
      { default := (spanningGraph ∅).connectedComponentMk 0
        uniq := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ u =>
            fin_cases u
            rfl }
    exact Nat.card_unique
  rw [hcard]
  simp

lemma part3 (q v : ℝ) :
    HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ) := by
  constructor
  · rintro ⟨m, W, _, hW⟩
    refine ⟨m, ?_⟩
    have h := hW 1 ⊥
    rw [spinValue_bot_one, randomCluster_bot_one] at h
    exact h.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun i j : Fin m => 1 + (if i = j then v else 0), ?_, ?_⟩
    · intro i j
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    · intro n G
      exact (part2 n m v G).symm

/-! ### Part 4: Local-label spin representation of the matching polynomial -/

def IsSymmetricLabel {n : ℕ} {G : SimpleGraph (Fin n)} (label : LocalLabels G) : Prop :=
  ∀ u v : Fin n, PointsTo label u v ↔ PointsTo label v u

lemma pointsTo_adj {n : ℕ} {G : SimpleGraph (Fin n)} {label : LocalLabels G} {u v : Fin n}
    (h : PointsTo label u v) : G.Adj u v := by
  rcases h with ⟨x, _, rfl⟩
  exact x.property

lemma pointsTo_unique {n : ℕ} {G : SimpleGraph (Fin n)} {label : LocalLabels G} {u v₁ v₂ : Fin n}
    (h1 : PointsTo label u v₁) (h2 : PointsTo label u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨x₁, hx₁, rfl⟩
  rcases h2 with ⟨x₂, hx₂, rfl⟩
  have := Option.some.inj (hx₁.symm.trans hx₂)
  exact congrArg Subtype.val this

lemma pointsTo_ne {n : ℕ} {G : SimpleGraph (Fin n)} {label : LocalLabels G} {u v : Fin n}
    (h : PointsTo label u v) : u ≠ v :=
  G.ne_of_adj (pointsTo_adj h)

lemma prod_zero_of_not_symmetric {n : ℕ} (G : SimpleGraph (Fin n)) (w : Edge n → ℝ)
    (label : LocalLabels G) (hnot : ¬ IsSymmetricLabel label) :
    (∏ e ∈ edges G,
      if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) = 0 := by
  unfold IsSymmetricLabel at hnot
  push_neg at hnot
  rcases hnot with ⟨u, v, huv⟩
  have hadj : G.Adj u v := by
    rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact pointsTo_adj h1
    · exact (pointsTo_adj h2).symm
  have hne : u ≠ v := G.ne_of_adj hadj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let e : Edge n := ⟨(u, v), hlt⟩
    have he : e ∈ edges G := by simp [edges, e, hadj]
    refine Finset.prod_eq_zero he ?_
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [e, h1, h2]
    · simp [e, h1, h2]
  · let e : Edge n := ⟨(v, u), hgt⟩
    have he : e ∈ edges G := by simp [edges, e, hadj.symm]
    refine Finset.prod_eq_zero he ?_
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [e, h1, h2]
    · simp [e, h1, h2]

noncomputable def matchingOfLabel {n : ℕ} {G : SimpleGraph (Fin n)} (label : LocalLabels G) :
    Finset (Edge n) := by
  classical
  exact (edges G).filter (fun e => PointsTo label e.val.1 e.val.2)

lemma matchingOfLabel_mem {n : ℕ} {G : SimpleGraph (Fin n)} {label : LocalLabels G}
    (hsym : IsSymmetricLabel label) :
    matchingOfLabel label ∈ (edges G).powerset.filter DisjointEdges := by
  classical
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro e he f hf hne
  simp only [matchingOfLabel, Finset.mem_filter] at he hf
  have he12 : PointsTo label e.val.1 e.val.2 := he.2
  have he21 : PointsTo label e.val.2 e.val.1 := (hsym _ _).mp he12
  have hf12 : PointsTo label f.val.1 f.val.2 := hf.2
  have hf21 : PointsTo label f.val.2 f.val.1 := (hsym _ _).mp hf12
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : e.val.2 = f.val.2 := pointsTo_unique (h ▸ he12) hf12
    exact hne (Subtype.ext (Prod.ext h h2))
  · intro h
    have h2 : e.val.2 = f.val.1 := pointsTo_unique (h ▸ he12) hf21
    have he_lt : e.val.1 < e.val.2 := e.property
    have hf_lt : f.val.1 < f.val.2 := f.property
    rw [h, h2] at he_lt
    exact lt_irrefl _ (lt_trans hf_lt he_lt)
  · intro h
    have h2 : e.val.1 = f.val.2 := pointsTo_unique (h ▸ he21) hf12
    have he_lt : e.val.1 < e.val.2 := e.property
    have hf_lt : f.val.1 < f.val.2 := f.property
    rw [h, h2] at he_lt
    exact lt_irrefl _ (lt_trans he_lt hf_lt)
  · intro h
    have h2 : e.val.1 = f.val.1 := pointsTo_unique (h ▸ he21) hf21
    exact hne (Subtype.ext (Prod.ext h2 h))

lemma prod_eq_of_symmetric {n : ℕ} (G : SimpleGraph (Fin n)) (w : Edge n → ℝ)
    (label : LocalLabels G) (hsym : IsSymmetricLabel label) :
    (∏ e ∈ edges G,
      if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) =
      ∏ e ∈ matchingOfLabel label, w e := by
  classical
  have h1 : ∀ e ∈ edges G,
      (if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) =
        if PointsTo label e.val.1 e.val.2 then w e else 1 := by
    intro e _
    by_cases h : PointsTo label e.val.1 e.val.2
    · simp [h, (hsym _ _).mp h]
    · have h' : ¬ PointsTo label e.val.2 e.val.1 := fun hc => h ((hsym _ _).mpr hc)
      simp [h, h']
  rw [Finset.prod_congr rfl h1]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rfl

noncomputable def labelOfMatching {n : ℕ} {G : SimpleGraph (Fin n)} (A : Finset (Edge n))
    (hA : A ⊆ edges G) : LocalLabels G := by
  classical
  intro u
  exact if h : ∃ e ∈ A, e.val.1 = u ∨ e.val.2 = u then
    let e := Classical.choose h
    have he := Classical.choose_spec h
    have hadj : G.Adj e.val.1 e.val.2 := by
      have := hA he.1
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    if h1 : e.val.1 = u then
      some ⟨e.val.2, h1 ▸ hadj⟩
    else
      have h2 : e.val.2 = u := he.2.resolve_left h1
      some ⟨e.val.1, h2 ▸ hadj.symm⟩
  else
    none

lemma pointsTo_labelOfMatching_iff {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)}
    (hA : A ⊆ edges G) (hdisj : DisjointEdges A) (u v : Fin n) :
    PointsTo (labelOfMatching A hA) u v ↔
      ∃ e ∈ A, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u) := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold labelOfMatching at hx
    dsimp only at hx
    split_ifs at hx with h h1
    · injection hx with hx'
      subst hx'
      exact ⟨Classical.choose h, (Classical.choose_spec h).1, Or.inl ⟨h1, rfl⟩⟩
    · injection hx with hx'
      subst hx'
      have h2 : (Classical.choose h).val.2 = u := (Classical.choose_spec h).2.resolve_left h1
      exact ⟨Classical.choose h, (Classical.choose_spec h).1, Or.inr ⟨rfl, h2⟩⟩
  · rintro ⟨e, heA, heuv⟩
    have hex : ∃ e' ∈ A, e'.val.1 = u ∨ e'.val.2 = u := by
      rcases heuv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨e, heA, Or.inl h1⟩
      · exact ⟨e, heA, Or.inr h2⟩
    have hchoose_eq : Classical.choose hex = e := by
      by_contra hne
      have hd := hdisj _ (Classical.choose_spec hex).1 e heA hne
      rcases (Classical.choose_spec hex).2 with h1 | h2 <;>
        rcases heuv with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact hd.1 (h1.trans h3.symm)
      · exact hd.2.1 (h1.trans h4.symm)
      · exact hd.2.2.1 (h2.trans h3.symm)
      · exact hd.2.2.2 (h2.trans h4.symm)
    unfold PointsTo labelOfMatching
    rw [dif_pos hex]
    dsimp only
    split_ifs with h1
    · refine ⟨_, rfl, ?_⟩
      simp only [hchoose_eq] at h1 ⊢
      rcases heuv with ⟨_, h2⟩ | ⟨h2, h3⟩
      · exact h2
      · exfalso; exact ne_of_lt e.property (h1.trans h3.symm)
    · refine ⟨_, rfl, ?_⟩
      simp only [hchoose_eq] at h1 ⊢
      rcases heuv with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact absurd h2 h1
      · exact h2

lemma labelOfMatching_symmetric {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)}
    (hA : A ⊆ edges G) (hdisj : DisjointEdges A) :
    IsSymmetricLabel (labelOfMatching A hA) := by
  intro u v
  rw [pointsTo_labelOfMatching_iff hA hdisj u v, pointsTo_labelOfMatching_iff hA hdisj v u]
  constructor <;> (rintro ⟨e, heA, h | h⟩; exact ⟨e, heA, Or.inr h⟩; exact ⟨e, heA, Or.inl h⟩)

lemma part4 (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) :
    matchingSpinValue G w = matchingValue G w := by
  classical
  unfold matchingSpinValue matchingValue
  have hfilter :
      (∑ label : LocalLabels G, ∏ e ∈ edges G,
        if PointsTo label e.val.1 e.val.2 then
          (if PointsTo label e.val.2 e.val.1 then w e else 0)
        else
          (if PointsTo label e.val.2 e.val.1 then 0 else 1)) =
      ∑ label ∈ (Finset.univ : Finset (LocalLabels G)).filter IsSymmetricLabel, ∏ e ∈ matchingOfLabel label, w e := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LocalLabels G)) IsSymmetricLabel]
    have hzero :
        (∑ label ∈ (Finset.univ : Finset (LocalLabels G)).filter (fun l => ¬ IsSymmetricLabel l), ∏ e ∈ edges G,
          if PointsTo label e.val.1 e.val.2 then
            (if PointsTo label e.val.2 e.val.1 then w e else 0)
          else
            (if PointsTo label e.val.2 e.val.1 then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun label hl => ?_
      rw [Finset.mem_filter] at hl
      exact prod_zero_of_not_symmetric G w label hl.2
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun label hl => ?_
    rw [Finset.mem_filter] at hl
    exact prod_eq_of_symmetric G w label hl.2
  rw [hfilter]
  refine Finset.sum_nbij matchingOfLabel ?_ ?_ ?_ ?_
  · intro label hl
    rw [Finset.mem_filter] at hl
    exact matchingOfLabel_mem hl.2
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
    funext u
    cases h1 : l₁ u with
    | none =>
      cases h2 : l₂ u with
      | none => rfl
      | some x₂ =>
        exfalso
        have hpt2 : PointsTo l₂ u x₂.val := ⟨x₂, h2, rfl⟩
        have hadj : G.Adj u x₂.val := x₂.property
        have hpt1 : PointsTo l₁ u x₂.val := by
          rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
          · let e : Edge n := ⟨(u, x₂.val), hlt⟩
            have he2 : e ∈ matchingOfLabel l₂ := by
              simp [matchingOfLabel, edges, e, hadj, hpt2]
            rw [← heq] at he2
            simp only [matchingOfLabel, Finset.mem_filter] at he2
            exact he2.2
          · let e : Edge n := ⟨(x₂.val, u), hgt⟩
            have he2 : e ∈ matchingOfLabel l₂ := by
              simp [matchingOfLabel, edges, e, hadj.symm, (hl₂.2 _ _).mp hpt2]
            rw [← heq] at he2
            simp only [matchingOfLabel, Finset.mem_filter] at he2
            exact (hl₁.2 _ _).mp he2.2
        rcases hpt1 with ⟨x₁, hx₁, _⟩
        rw [h1] at hx₁
        cases hx₁
    | some x₁ =>
      have hpt1 : PointsTo l₁ u x₁.val := ⟨x₁, h1, rfl⟩
      have hadj : G.Adj u x₁.val := x₁.property
      have hpt2 : PointsTo l₂ u x₁.val := by
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
        · let e : Edge n := ⟨(u, x₁.val), hlt⟩
          have he1 : e ∈ matchingOfLabel l₁ := by
            simp [matchingOfLabel, edges, e, hadj, hpt1]
          rw [heq] at he1
          simp only [matchingOfLabel, Finset.mem_filter] at he1
          exact he1.2
        · let e : Edge n := ⟨(x₁.val, u), hgt⟩
          have he1 : e ∈ matchingOfLabel l₁ := by
            simp [matchingOfLabel, edges, e, hadj.symm, (hl₁.2 _ _).mp hpt1]
          rw [heq] at he1
          simp only [matchingOfLabel, Finset.mem_filter] at he1
          exact (hl₂.2 _ _).mp he1.2
      rcases hpt2 with ⟨x₂, hx₂, hxval⟩
      rw [hx₂]
      congr 1
      exact Subtype.ext hxval.symm
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA
    refine ⟨labelOfMatching A hA.1, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, labelOfMatching_symmetric hA.1 hA.2⟩
    · ext e
      simp only [matchingOfLabel, Finset.mem_filter]
      rw [pointsTo_labelOfMatching_iff hA.1 hA.2]
      constructor
      · rintro ⟨_, ⟨e', he'A, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
        · have : e' = e := Subtype.ext (Prod.ext h1 h2)
          exact this ▸ he'A
        · exfalso
          have he'_lt : e'.val.1 < e'.val.2 := e'.property
          have he_lt : e.val.1 < e.val.2 := e.property
          rw [h1, h2] at he'_lt
          exact lt_irrefl _ (lt_trans he_lt he'_lt)
      · intro heA
        exact ⟨hA.1 heA, ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro _ _
    rfl

end Mo46708Proof

theorem OMA.solution : type_of% @OMA.S_mo_46708.main :=
  ⟨Mo46708Proof.part1, Mo46708Proof.part2, Mo46708Proof.part3, Mo46708Proof.part4⟩
