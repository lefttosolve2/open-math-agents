import OMAStatements.S_mo_179780

namespace OMA.P_mo_179780

open OMA.S_mo_179780 Filter Topology
open scoped OnePoint

private lemma stoneCech_extend_aux {α B : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] (f : α → B) :
    ∃ g : StoneCech α → B, Continuous g ∧ ∀ x : α, g (stoneCechUnit x) = f x :=
  ⟨stoneCechExtend (continuous_of_discreteTopology (f := f)),
    continuous_stoneCechExtend (continuous_of_discreteTopology (f := f)),
    fun x => congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := f))) x⟩

theorem solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  constructor
  · rintro ⟨⟨C, hC, hbound⟩, htail⟩
    let B : Type := Metric.closedBall (0 : ℂ) C
    have hB_comp : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) C)
    let fn : ∀ n, slice n → B := fun n x =>
      ⟨f ⟨n, x⟩, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hbound ⟨n, x⟩⟩
    have hex : ∀ n, ∃ g : StoneCech (slice n) → B,
        Continuous g ∧ ∀ x : slice n, g (stoneCechUnit x) = fn n x :=
      fun n => @stoneCech_extend_aux (slice n) B _ _ _ inferInstance hB_comp (fn n)
    choose Gn hGn_cont hGn_unit using hex
    let G : (Σ n, StoneCech (slice n)) → ℂ := fun p => (Gn p.1 p.2).1
    have hG_cont : Continuous G := by
      rw [continuous_sigma_iff]
      intro n
      exact continuous_subtype_val.comp (hGn_cont n)
    have hG_unit : ∀ n (x : slice n), G ⟨n, stoneCechUnit x⟩ = f ⟨n, x⟩ := fun n x =>
      congrArg Subtype.val (hGn_unit n x)
    have hG_cocomp : Tendsto G (cocompact (Σ n, StoneCech (slice n))) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
      let K : Set (Σ n, StoneCech (slice n)) :=
        ⋃ n ∈ Finset.range N, Sigma.mk n '' (Set.univ : Set (StoneCech (slice n)))
      have hK_comp : IsCompact K := by
        refine (Finset.finite_toSet (Finset.range N)).isCompact_biUnion fun n _ => ?_
        exact isCompact_univ.image continuous_sigmaMk
      have hsub : Kᶜ ⊆ {p | dist (G p) 0 < ε} := by
        rintro ⟨n, y⟩ hp
        have hn_ge : N ≤ n := by
          by_contra hlt
          push Not at hlt
          apply hp
          exact Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨y, Set.mem_univ _, rfl⟩
        have hle_half : ∀ z : StoneCech (slice n), ‖G ⟨n, z⟩‖ ≤ ε / 2 := by
          have hclosed : IsClosed {z : StoneCech (slice n) | ‖G ⟨n, z⟩‖ ≤ ε / 2} :=
            isClosed_le (continuous_norm.comp (hG_cont.comp continuous_sigmaMk)) continuous_const
          have hdense : DenseRange (stoneCechUnit : slice n → StoneCech (slice n)) :=
            denseRange_stoneCechUnit
          intro z
          have hmem : ∀ x : slice n, stoneCechUnit x ∈ {z : StoneCech (slice n) | ‖G ⟨n, z⟩‖ ≤ ε / 2} := by
            intro x
            change ‖G ⟨n, stoneCechUnit x⟩‖ ≤ ε / 2
            rw [hG_unit n x]
            exact (hN n hn_ge x).le
          exact hdense.induction_on z hclosed hmem
        simp only [Set.mem_ofPred_eq, dist_zero_right]
        linarith [hle_half y]
      exact Filter.mem_of_superset hK_comp.compl_mem_cocompact hsub
    let Ffun : OnePoint (Σ n, StoneCech (slice n)) → ℂ := fun p =>
      match p with
      | ∞ => 0
      | (q : Σ n, StoneCech (slice n)) => G q
    have hF_cont : Continuous Ffun :=
      (OnePoint.continuous_iff Ffun).mpr ⟨by rwa [coclosedCompact_eq_cocompact], hG_cont⟩
    refine ⟨⟨Ffun, hF_cont⟩, ⟨rfl, fun n x => hG_unit n x⟩, ?_⟩
    rintro F' ⟨hF'inf, hF'unit⟩
    ext p
    cases p with
    | infty => exact hF'inf
    | coe q =>
      rcases q with ⟨n, y⟩
      have hclosed : IsClosed {z : StoneCech (slice n) | F' ↑(⟨n, z⟩ : Σ m, StoneCech (slice m)) =
          G ⟨n, z⟩} :=
        isClosed_eq (F'.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk))
          (hG_cont.comp continuous_sigmaMk)
      exact denseRange_stoneCechUnit.induction_on y hclosed fun x => by
        change F' ↑(⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m)) = G ⟨n, stoneCechUnit x⟩
        rw [hF'unit n x, hG_unit n x]
  · rintro ⟨F, ⟨hFinf, hFunit⟩, _⟩
    constructor
    · have hcomp : IsCompact (Set.range (fun p => ‖F p‖)) :=
        isCompact_range (continuous_norm.comp F.continuous)
      obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
      rcases p with ⟨n, x⟩
      have h1 : ‖F ↑(⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m))‖ ∈ Metric.closedBall (0 : ℝ) C :=
        hC ⟨_, rfl⟩
      rw [hFunit n x, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1 (le_max_left _ _)
    · intro ε hε
      have hcocomp : Tendsto (fun q : Σ n, StoneCech (slice n) => F (q : OnePoint _))
          (cocompact (Σ n, StoneCech (slice n))) (𝓝 0) := by
        have h := ((OnePoint.continuous_iff F).mp F.continuous).1
        rw [coclosedCompact_eq_cocompact] at h
        simpa [hFinf] using h
      have hev : ∀ᶠ q : Σ n, StoneCech (slice n) in cocompact (Σ n, StoneCech (slice n)),
          dist (F (q : OnePoint _)) 0 < ε :=
        hcocomp.eventually (Metric.ball_mem_nhds 0 hε)
      rw [Filter.Eventually, mem_cocompact] at hev
      obtain ⟨K, hKcomp, hKsub⟩ := hev
      have hcov : K ⊆ ⋃ n : ℕ, (@Sigma.mk ℕ (fun m => StoneCech (slice m)) n) '' Set.univ := by
        rintro ⟨n, y⟩ _
        exact Set.mem_iUnion.mpr ⟨n, y, Set.mem_univ _, rfl⟩
      have hopen : ∀ n : ℕ, IsOpen ((@Sigma.mk ℕ (fun m => StoneCech (slice m)) n) '' Set.univ) := by
        intro n
        rw [isOpen_sigma_iff]
        intro m
        by_cases hmn : m = n
        · subst hmn
          have : Sigma.mk m ⁻¹' ((@Sigma.mk ℕ (fun k => StoneCech (slice k)) m) '' Set.univ) = Set.univ := by
            ext y; simp
          rw [this]; exact isOpen_univ
        · have : Sigma.mk m ⁻¹' ((@Sigma.mk ℕ (fun k => StoneCech (slice k)) n) '' Set.univ) = ∅ := by
            ext y; simp [hmn]
          rw [this]; exact isOpen_empty
      obtain ⟨t, ht⟩ := hKcomp.elim_finite_subcover _ hopen hcov
      let N : ℕ := (t.sup id) + 1
      refine ⟨N, fun n hn x => ?_⟩
      have hnotK : (⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m)) ∉ K := by
        intro hmem
        have hmem_t := ht hmem
        simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and] at hmem_t
        rcases hmem_t with ⟨m, hm, y, heq⟩
        have hmn : m = n := congrArg Sigma.fst heq
        subst hmn
        have hle : m ≤ t.sup id := Finset.le_sup (f := id) hm
        omega
      have hdist : dist (F ↑(⟨n, stoneCechUnit x⟩ : Σ m, StoneCech (slice m))) 0 < ε := hKsub hnotK
      simpa [hFunit n x, dist_zero_right] using hdist

end OMA.P_mo_179780

theorem OMA.solution : type_of% @OMA.S_mo_179780.main :=
  OMA.P_mo_179780.solution
