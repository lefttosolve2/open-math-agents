import OMAStatements.S_mo_179002
import Mathlib

open Filter Topology TopologicalSpace Metric

universe u

namespace OMA.Helpers

section Glue

variable {X : Type u} [MetricSpace X]

/-- Height weight of the piece with index `k`. -/
noncomputable def gw (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma gw_pos (k : ℕ) : 0 < gw k := by unfold gw; positivity

lemma gw_nonneg (k : ℕ) : 0 ≤ gw k := (gw_pos k).le

/-- The space `X` with one extra point `none`, whose neighbourhoods are the tails of the pieces. -/
def Glue (_ : X → ℕ) : Type u := Option X

noncomputable def gdist (ι : X → ℕ) : Option X → Option X → ℝ
  | none, none => 0
  | none, some y => gw (ι y)
  | some x, none => gw (ι x)
  | some x, some y => if ι x = ι y then min (dist x y) (gw (ι x)) else gw (ι x) + gw (ι y)

lemma gdist_ss (ι : X → ℕ) (x y : X) : gdist ι (some x) (some y) =
    if ι x = ι y then min (dist x y) (gw (ι x)) else gw (ι x) + gw (ι y) := rfl

lemma gdist_sn (ι : X → ℕ) (x : X) : gdist ι (some x) none = gw (ι x) := rfl

lemma gdist_ns (ι : X → ℕ) (x : X) : gdist ι none (some x) = gw (ι x) := rfl

lemma gdist_nn (ι : X → ℕ) : gdist ι none none = 0 := rfl

lemma gdist_nonneg (ι : X → ℕ) : ∀ a b, 0 ≤ gdist ι a b
  | none, none => le_rfl
  | none, some y => gw_nonneg _
  | some x, none => gw_nonneg _
  | some x, some y => by
      rw [gdist_ss]
      split_ifs
      · exact le_min dist_nonneg (gw_nonneg _)
      · exact add_nonneg (gw_nonneg _) (gw_nonneg _)

lemma gdist_comm (ι : X → ℕ) : ∀ a b, gdist ι a b = gdist ι b a
  | none, none => rfl
  | none, some y => rfl
  | some x, none => rfl
  | some x, some y => by
      rw [gdist_ss, gdist_ss]
      by_cases h : ι x = ι y
      · rw [if_pos h, if_pos h.symm, dist_comm, h]
      · rw [if_neg h, if_neg (Ne.symm h), add_comm]

lemma gdist_tri_ssS (ι : X → ℕ) (x y z : X) :
    gdist ι (some x) (some z) ≤ gdist ι (some x) (some y) + gdist ι (some y) (some z) := by
  rw [gdist_ss, gdist_ss, gdist_ss]
  by_cases h1 : ι x = ι y <;> by_cases h2 : ι y = ι z
  · have h3 : ι x = ι z := h1.trans h2
    rw [if_pos h1, if_pos h2, if_pos h3, ← h1] at *
    have a1 := min_le_left (dist x z) (gw (ι x))
    have a2 := min_le_right (dist x z) (gw (ι x))
    have a3 := min_le_left (dist x y) (gw (ι x))
    have a4 := min_le_right (dist x y) (gw (ι x))
    have a5 := min_le_left (dist y z) (gw (ι x))
    have a6 := min_le_right (dist y z) (gw (ι x))
    have a7 := dist_triangle x y z
    rcases le_total (dist x y) (gw (ι x)) with b1 | b1 <;>
    rcases le_total (dist y z) (gw (ι x)) with b2 | b2
    · rw [min_eq_left b1, min_eq_left b2]; exact le_trans a1 a7
    · rw [min_eq_right b2]; have := dist_nonneg (x := x) (y := y); linarith [min_le_right (dist x z) (gw (ι x)), dist_nonneg (x := x) (y := y), min_eq_left b1]
    · rw [min_eq_right b1]; have := dist_nonneg (x := y) (y := z); linarith [min_le_right (dist x z) (gw (ι x)), dist_nonneg (x := y) (y := z), min_eq_left b2]
    · rw [min_eq_right b1]; have := gw_nonneg (ι x); linarith [min_le_right (dist x z) (gw (ι x)), le_min dist_nonneg (gw_nonneg (ι x)) (a := dist y z)]
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (h1.symm.trans h))]
    rw [← h1]
    have := le_min (dist_nonneg (x := x) (y := y)) (gw_nonneg (ι x))
    linarith
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (h.trans h2.symm))]
    rw [h2]
    have := le_min (dist_nonneg (x := y) (y := z)) (gw_nonneg (ι z))
    linarith [gw_nonneg (ι y)]
  · rw [if_neg h1, if_neg h2]
    split_ifs
    · have := le_min (dist_nonneg (x := x) (y := z)) (gw_nonneg (ι x))
      linarith [min_le_right (dist x z) (gw (ι x)), gw_nonneg (ι y), gw_nonneg (ι z), gw_nonneg (ι x)]
    · linarith [gw_nonneg (ι y)]

lemma gdist_triangle (ι : X → ℕ) : ∀ a b c, gdist ι a c ≤ gdist ι a b + gdist ι b c
  | none, none, none => by simp [gdist_nn]
  | none, none, some z => by rw [gdist_nn, gdist_ns]; simp [gw_nonneg]
  | none, some y, none => by rw [gdist_nn]; exact add_nonneg (gw_nonneg _) (gw_nonneg _)
  | none, some y, some z => by
      rw [gdist_ns, gdist_ns, gdist_ss]
      split_ifs with h
      · rw [h]; have := le_min (dist_nonneg (x := y) (y := z)) (gw_nonneg (ι z)); linarith
      · linarith [gw_nonneg (ι y)]
  | some x, none, none => by rw [gdist_nn, gdist_sn]; simp
  | some x, none, some z => by
      rw [gdist_sn, gdist_ns, gdist_ss]
      split_ifs with h
      · rw [h]; linarith [min_le_right (dist x z) (gw (ι z)), gw_nonneg (ι z)]
      · exact le_rfl
  | some x, some y, none => by
      rw [gdist_sn, gdist_ss, gdist_sn]
      split_ifs with h
      · rw [h]; have := le_min (dist_nonneg (x := x) (y := y)) (gw_nonneg (ι y)); linarith
      · linarith [gw_nonneg (ι y)]
  | some x, some y, some z => gdist_tri_ssS ι x y z

lemma gdist_eq_zero (ι : X → ℕ) : ∀ a b, gdist ι a b = 0 → a = b
  | none, none, _ => rfl
  | none, some y, h => by rw [gdist_ns] at h; exact absurd h (gw_pos _).ne'
  | some x, none, h => by rw [gdist_sn] at h; exact absurd h (gw_pos _).ne'
  | some x, some y, h => by
      rw [gdist_ss] at h
      split_ifs at h with h1
      · have : dist x y = 0 := by
          rcases min_choice (dist x y) (gw (ι x)) with h2 | h2
          · rwa [h2] at h
          · rw [h2] at h; exact absurd h (gw_pos _).ne'
        rw [dist_eq_zero.1 this]
      · exact absurd h (add_pos (gw_pos _) (gw_pos _)).ne'

noncomputable instance instMetricGlue (ι : X → ℕ) : MetricSpace (Glue ι) where
  dist := gdist ι
  dist_self a := by
    rcases a with _ | x
    · exact gdist_nn ι
    · show gdist ι (some x) (some x) = 0
      rw [gdist_ss, if_pos rfl, dist_self]
      exact min_eq_left (gw_nonneg _)
  dist_comm := gdist_comm ι
  dist_triangle := gdist_triangle ι
  eq_of_dist_eq_zero := fun {a b} h => gdist_eq_zero ι a b h

/-- The point of `X` inside the glued space. -/
def gs (ι : X → ℕ) (x : X) : Glue ι := Option.some x

/-- The added point of the glued space. -/
def gn (ι : X → ℕ) : Glue ι := Option.none

section Topo

variable {ι : X → ℕ}

lemma dist_gs_gn (x : X) : dist (gs ι x) (gn ι) = gw (ι x) := rfl

lemma dist_gn_gs (x : X) : dist (gn ι) (gs ι x) = gw (ι x) := rfl

lemma dist_gs_gs (x y : X) : dist (gs ι x) (gs ι y) =
    if ι x = ι y then min (dist x y) (gw (ι x)) else gw (ι x) + gw (ι y) := rfl

lemma dist_gn_gn : dist (gn ι) (gn ι) = 0 := rfl

lemma gs_injective : Function.Injective (gs ι) := fun x y h => Option.some.inj h

lemma glue_cases (y : Glue ι) : y = gn ι ∨ ∃ x, y = gs ι x := by
  rcases y with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl⟩

lemma gs_ne_gn (x : X) : gs ι x ≠ gn ι := fun h => Option.some_ne_none x h

lemma comap_gs_nhds (hι : IsLocallyConstant ι) (x : X) :
    comap (gs ι) (𝓝 (gs ι x)) = 𝓝 x := by
  ext s
  rw [mem_comap]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
    have hP : {y | ι y = ι x} ∈ 𝓝 x := (hι.isOpen_fiber _).mem_nhds rfl
    filter_upwards [ball_mem_nhds x hε, hP] with y hy hy2
    apply hts
    apply hball
    rw [Metric.mem_ball, dist_gs_gs, if_pos hy2]
    exact lt_of_le_of_lt (min_le_left _ _) hy
  · intro hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨ball (gs ι x) (min ε (gw (ι x))), ball_mem_nhds _ (lt_min hε (gw_pos _)), ?_⟩
    intro y hy
    apply hball
    rw [Set.mem_preimage, Metric.mem_ball, dist_gs_gs] at hy
    rw [Metric.mem_ball]
    split_ifs at hy with h
    · rw [h] at hy
      by_contra hc
      push_neg at hc
      have := min_le_min hc (le_refl (gw (ι x)))
      linarith
    · have := min_le_right ε (gw (ι x))
      linarith [gw_pos (ι y)]

lemma range_gs : Set.range (gs ι) = {gn ι}ᶜ := by
  ext y
  rcases glue_cases y with rfl | ⟨x, rfl⟩
  · simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
      iff_false, not_exists]
    exact fun x h => gs_ne_gn x h
  · simp [gs_ne_gn]

lemma isOpenEmbedding_gs (hι : IsLocallyConstant ι) : IsOpenEmbedding (gs ι) := by
  refine ⟨⟨Topology.isInducing_iff_nhds.2 (fun x => (comap_gs_nhds hι x).symm),
    gs_injective⟩, ?_⟩
  rw [range_gs]
  exact isOpen_compl_singleton

lemma not_accPt_gn_compl (y : Glue ι) : ¬ AccPt y (𝓟 (Set.range (gs ι))ᶜ) := by
  rw [range_gs, compl_compl, accPt_iff_nhds]
  push_neg
  by_cases hy : y = gn ι
  · subst hy
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    intro z hz
    exact hz.2
  · refine ⟨{gn ι}ᶜ, isOpen_compl_singleton.mem_nhds hy, ?_⟩
    intro z hz
    exact absurd hz.2 hz.1

lemma mem_ball_gn_gs (ε : ℝ) (x : X) : gs ι x ∈ ball (gn ι) ε ↔ gw (ι x) < ε := Iff.rfl

lemma gw_lt_of_lt {N k : ℕ} (h : N < k) : gw k < 1 / ((N : ℝ) + 1) := by
  unfold gw
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (N : ℝ) < k := by exact_mod_cast h
  linarith

lemma one_le_of_gw_lt_one {k : ℕ} (h : gw k < 1) : 1 ≤ k := by
  by_contra hk
  have : k = 0 := by omega
  subst this
  simp [gw] at h

lemma isCompact_ball_gn [LocallyCompactSpace X] (hι : IsLocallyConstant ι)
    (hK : ∀ k, 1 ≤ k → IsCompact (ι ⁻¹' {k})) : IsCompact (ball (gn ι) 1) := by
  have hemb := isOpenEmbedding_gs hι
  refine isCompact_of_finite_subcover (fun {J} U hU hcov => ?_)
  classical
  have h0 : gn ι ∈ ⋃ j, U j := hcov (mem_ball_self one_pos)
  obtain ⟨j0, hj0⟩ := Set.mem_iUnion.1 h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU j0) _ hj0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hKc : IsCompact (gs ι '' (⋃ k ∈ Set.Icc 1 N, ι ⁻¹' {k})) :=
    ((Set.finite_Icc 1 N).isCompact_biUnion (fun k hk => hK k hk.1)).image hemb.continuous
  have hsub : gs ι '' (⋃ k ∈ Set.Icc 1 N, ι ⁻¹' {k}) ⊆ ⋃ j, U j := by
    refine Set.Subset.trans ?_ hcov
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    rw [mem_ball_gn_gs]
    unfold gw
    rw [hxk]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU hsub
  refine ⟨insert j0 t, ?_⟩
  intro y hy
  rcases glue_cases y with rfl | ⟨x, rfl⟩
  · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hj0
  · by_cases hx : ι x ≤ N
    · have hx1 : 1 ≤ ι x := one_le_of_gw_lt_one hy
      have : gs ι x ∈ gs ι '' (⋃ k ∈ Set.Icc 1 N, ι ⁻¹' {k}) :=
        ⟨x, Set.mem_biUnion (x := ι x) ⟨hx1, hx⟩ rfl, rfl⟩
      have h2 := ht this
      simp only [Set.mem_iUnion] at h2 ⊢
      obtain ⟨j, hj, hjx⟩ := h2
      exact ⟨j, Finset.mem_insert_of_mem hj, hjx⟩
    · push_neg at hx
      have : gs ι x ∈ ball (gn ι) ε := by
        rw [mem_ball_gn_gs]
        exact lt_trans (gw_lt_of_lt hx) hN
      simp only [Set.mem_iUnion]
      exact ⟨j0, Finset.mem_insert_self _ _, hball this⟩

lemma locallyCompact_glue [LocallyCompactSpace X] (hι : IsLocallyConstant ι)
    (hK : ∀ k, 1 ≤ k → IsCompact (ι ⁻¹' {k})) : LocallyCompactSpace (Glue ι) := by
  have hemb := isOpenEmbedding_gs hι
  have : WeaklyLocallyCompactSpace (Glue ι) := by
    refine ⟨fun y => ?_⟩
    rcases glue_cases y with rfl | ⟨x, rfl⟩
    · exact ⟨ball (gn ι) 1, isCompact_ball_gn hι hK, ball_mem_nhds _ one_pos⟩
    · obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
      refine ⟨gs ι '' K, hKc.image hemb.continuous, ?_⟩
      rw [← hemb.map_nhds_eq]
      exact image_mem_map hKn
  infer_instance

lemma isTopologicalBasis_glue' (hι : IsLocallyConstant ι)
    (hX : IsTopologicalBasis {s : Set X | IsClopen s}) :
    IsTopologicalBasis {s : Set (Glue ι) | IsClopen s} := by
  have hemb := isOpenEmbedding_gs hι
  refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.isOpen) ?_
  intro a u ha hu
  rcases glue_cases a with rfl | ⟨x, rfl⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu _ ha
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨ball (gn ι) (1 / ((N : ℝ) + 1)), ⟨?_, isOpen_ball⟩,
      mem_ball_self (by positivity), ?_⟩
    · rw [← isOpen_compl_iff]
      have : (ball (gn ι) (1 / ((N : ℝ) + 1)))ᶜ = gs ι '' (ι ⁻¹' Set.Iic N) := by
        ext y
        rcases glue_cases y with rfl | ⟨x, rfl⟩
        · simp only [Set.mem_compl_iff, mem_ball_self (show (0:ℝ) < 1 / ((N : ℝ) + 1) by positivity),
            not_true_eq_false, false_iff, Set.mem_image, not_exists, not_and]
          exact fun x _ h => gs_ne_gn x h
        · rw [Set.mem_compl_iff, mem_ball_gn_gs, not_lt]
          constructor
          · intro h
            refine ⟨x, ?_, rfl⟩
            by_contra hx
            exact absurd (gw_lt_of_lt (not_le.1 hx)) (not_lt.2 h)
          · rintro ⟨x', hx', hxx⟩
            have := gs_injective hxx
            subst this
            have hx'' : ι x' ≤ N := hx'
            unfold gw
            apply one_div_le_one_div_of_le (by positivity)
            have : (ι x' : ℝ) ≤ N := by exact_mod_cast hx''
            linarith
      rw [this]
      exact hemb.isOpenMap _ (hι.continuous.isOpen_preimage _ (isOpen_discrete _))
    · exact (Metric.ball_subset_ball hN.le).trans hball
  · have hu' : IsOpen (gs ι ⁻¹' u ∩ ι ⁻¹' {ι x}) :=
      (hemb.continuous.isOpen_preimage _ hu).inter
        (hι.continuous.isOpen_preimage _ (isOpen_discrete _))
    obtain ⟨C, hC, hxC, hCsub⟩ := hX.exists_subset_of_mem_open
      (show x ∈ gs ι ⁻¹' u ∩ ι ⁻¹' {ι x} from ⟨ha, rfl⟩) hu'
    refine ⟨gs ι '' C, ⟨?_, hemb.isOpenMap _ hC.isOpen⟩, ⟨x, hxC, rfl⟩, ?_⟩
    · apply isClosed_of_closure_subset
      intro y hy
      rcases glue_cases y with rfl | ⟨x', rfl⟩
      · exfalso
        obtain ⟨b, ⟨c, hc, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hy (gw (ι x)) (gw_pos _)
        have h : ι c = ι x := (hCsub hc).2
        rw [dist_gn_gs, h] at hb
        exact lt_irrefl _ hb
      · have : x' ∈ closure C := by
          rw [hemb.isInducing.closure_eq_preimage_closure_image]; exact hy
        rw [hC.isClosed.closure_eq] at this
        exact ⟨x', this, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (hCsub hc).1

lemma accPt_gn {A : Set X} (hA : ∀ N, ∃ a ∈ A, N < ι a) :
    AccPt (gn ι) (𝓟 (gs ι '' A)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨a, haA, haN⟩ := hA N
  refine ⟨gs ι a, ⟨hball ?_, ⟨a, haA, rfl⟩⟩, gs_ne_gn a⟩
  rw [mem_ball_gn_gs]
  exact lt_trans (gw_lt_of_lt haN) hN

end Topo

section Pieces

variable {X : Type u} [MetricSpace X]

lemma exists_cpt_open [LocallyCompactSpace X] (hX : IsTopologicalBasis {s : Set X | IsClopen s})
    (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ G : Set X, IsCompact G ∧ IsOpen G ∧ x ∈ G ∧ G ⊆ ball x r := by
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
  have hu : IsOpen (interior K ∩ ball x r) := isOpen_interior.inter isOpen_ball
  obtain ⟨v, hv, hxv, hvu⟩ := hX.exists_subset_of_mem_open
    (show x ∈ interior K ∩ ball x r from ⟨mem_interior_iff_mem_nhds.2 hKn, mem_ball_self hr⟩) hu
  exact ⟨v, hKc.of_isClosed_subset hv.isClosed
    ((hvu.trans Set.inter_subset_left).trans interior_subset), hv.isOpen, hxv,
    hvu.trans Set.inter_subset_right⟩

lemma exists_eps_of_noAcc {C : Set X} (hC : ∀ x, ¬ AccPt x (𝓟 C)) (x : X) :
    ∃ ε > 0, ∀ y ∈ C, dist y x < ε → y = x := by
  have := hC x
  rw [accPt_iff_nhds] at this
  push_neg at this
  obtain ⟨U, hU, h⟩ := this
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ε, hε, fun y hy hd => h y ⟨hb hd, hy⟩⟩

lemma exists_pieces [LocallyCompactSpace X] (hX : IsTopologicalBasis {s : Set X | IsClopen s})
    (A B : Set X) (hA : A.Infinite) (hAc : A.Countable) (hB : B.Infinite) (hBc : B.Countable)
    (hAacc : ∀ x : X, ¬ AccPt x (𝓟 A)) (hBacc : ∀ x : X, ¬ AccPt x (𝓟 B)) :
    ∃ ι : X → ℕ, IsLocallyConstant ι ∧ (∀ k, 1 ≤ k → IsCompact (ι ⁻¹' {k})) ∧
      (∀ N, ∃ a ∈ A, N < ι a) ∧ (∀ N, ∃ b ∈ B, N < ι b) := by
  classical
  set C := A ∪ B with hCdef
  have hCinf : C.Infinite := hA.mono Set.subset_union_left
  have hCc : C.Countable := hAc.union hBc
  haveI : Infinite C := hCinf.to_subtype
  haveI : Countable C := hCc.to_subtype
  obtain ⟨e0⟩ : Nonempty (ℕ ≃ C) := nonempty_equiv_of_countable
  let c : ℕ → X := fun n => (e0 n : X)
  have hc_inj : Function.Injective c := fun m n h => e0.injective (Subtype.ext h)
  have hc_mem : ∀ n, c n ∈ C := fun n => (e0 n).2
  have hc_surj : ∀ y ∈ C, ∃ n, c n = y := fun y hy => ⟨e0.symm ⟨y, hy⟩, by simp [c]⟩
  have hdisc : ∀ x, ∃ ε > 0, ∀ y ∈ C, dist y x < ε → y = x := by
    intro x
    obtain ⟨ε1, h1, hε1⟩ := exists_eps_of_noAcc hAacc x
    obtain ⟨ε2, h2, hε2⟩ := exists_eps_of_noAcc hBacc x
    refine ⟨min ε1 ε2, lt_min h1 h2, fun y hy hd => ?_⟩
    rcases hy with hy | hy
    · exact hε1 y hy (lt_of_lt_of_le hd (min_le_left _ _))
    · exact hε2 y hy (lt_of_lt_of_le hd (min_le_right _ _))
  choose ε hεpos hε using fun n => hdisc (c n)
  let ρ : ℕ → ℝ := fun n => min (1 / ((n : ℝ) + 1)) (ε n / 3)
  have hρpos : ∀ n, 0 < ρ n := fun n => lt_min (by positivity) (by linarith [hεpos n])
  have hρ1 : ∀ n, ρ n ≤ 1 / ((n : ℝ) + 1) := fun n => min_le_left _ _
  have hρ2 : ∀ n, ρ n ≤ ε n / 3 := fun n => min_le_right _ _
  choose G hGc hGo hGmem hGsub using fun n => exists_cpt_open hX (c n) (hρpos n)
  have key : ∀ m n, ε n ≤ ε m → ∀ y, y ∈ G m → y ∈ G n → m = n := by
    intro m n hmn y hym hyn
    have h1 : dist y (c m) < ρ m := hGsub m hym
    have h2 : dist y (c n) < ρ n := hGsub n hyn
    have h3 : dist (c n) (c m) < ε m := by
      calc dist (c n) (c m) ≤ dist (c n) y + dist y (c m) := dist_triangle _ _ _
        _ < ρ n + ρ m := by rw [dist_comm (c n) y]; linarith
        _ < ε m := by linarith [hρ2 n, hρ2 m, hεpos m]
    exact (hc_inj (hε m (c n) (hc_mem n) h3)).symm
  have hdisj : ∀ m n y, y ∈ G m → y ∈ G n → m = n := by
    intro m n y hm hn
    rcases le_total (ε n) (ε m) with h | h
    · exact key m n h y hm hn
    · exact (key n m h y hn hm).symm
  have hlf : ∀ x, ∃ r > 0, ∃ N, ∀ n, N ≤ n → ∀ y ∈ ball x r, y ∉ G n := by
    intro x
    obtain ⟨ε0, h0, hε0⟩ := hdisc x
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε0 / 2 by linarith)
    obtain ⟨N1, hN1⟩ : ∃ N1, ∀ n, N1 ≤ n → c n ≠ x := by
      by_cases h : ∃ n0, c n0 = x
      · obtain ⟨n0, hn0⟩ := h
        exact ⟨n0 + 1, fun n hn hcn => by have := hc_inj (hcn.trans hn0.symm); omega⟩
      · exact ⟨0, fun n _ hcn => h ⟨n, hcn⟩⟩
    refine ⟨ε0 / 2, by linarith, max N0 N1, fun n hn y hy hyG => ?_⟩
    apply hN1 n (le_trans (le_max_right _ _) hn)
    apply hε0 _ (hc_mem n)
    have h1 : dist y (c n) < ρ n := hGsub n hyG
    have h2 : dist y x < ε0 / 2 := hy
    have h3 : ρ n ≤ 1 / ((N0 : ℝ) + 1) := by
      refine (hρ1 n).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      have : (N0 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
      linarith
    calc dist (c n) x ≤ dist (c n) y + dist y x := dist_triangle _ _ _
      _ < ε0 := by rw [dist_comm (c n) y]; linarith
  let ι : X → ℕ := fun x => if h : ∃ n, x ∈ G n then Nat.find h + 1 else 0
  have hι_mem : ∀ {x n}, x ∈ G n → ι x = n + 1 := by
    intro x n hx
    have h : ∃ n, x ∈ G n := ⟨n, hx⟩
    simp only [ι, dif_pos h]
    congr 1
    exact hdisj _ _ x (Nat.find_spec h) hx
  have hι_zero : ∀ {x}, (∀ n, x ∉ G n) → ι x = 0 := by
    intro x hx
    have h : ¬ ∃ n, x ∈ G n := by push_neg; exact hx
    simp only [ι, dif_neg h]
  have hι_pos : ∀ {x}, ι x ≠ 0 → ∃ n, x ∈ G n := by
    intro x hx
    by_contra h
    push_neg at h
    exact hx (hι_zero h)
  have hlc : IsLocallyConstant ι := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : ∃ n, x ∈ G n
    · obtain ⟨n, hn⟩ := hx
      exact ⟨G n, hGo n, hn, fun x' hx' => by rw [hι_mem hx', hι_mem hn]⟩
    · push_neg at hx
      obtain ⟨r, hr, N, hN⟩ := hlf x
      have hcl : IsClosed (⋃ n ∈ Set.Iio N, G n) :=
        (Set.finite_Iio N).isClosed_biUnion (fun n _ => (hGc n).isClosed)
      refine ⟨ball x r ∩ (⋃ n ∈ Set.Iio N, G n)ᶜ, isOpen_ball.inter hcl.isOpen_compl,
        ⟨mem_ball_self hr, ?_⟩, ?_⟩
      · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro n _
        exact hx n
      · rintro x' ⟨hx1, hx2⟩
        rw [hι_zero (fun n hn => ?_), hι_zero hx]
        by_cases hnN : n < N
        · exact hx2 (Set.mem_biUnion (x := n) hnN hn)
        · exact hN n (not_lt.1 hnN) x' hx1 hn
  have hfib : ∀ k, 1 ≤ k → ι ⁻¹' {k} = G (k - 1) := by
    intro k hk
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hι_pos (by omega : ι x ≠ 0)
      have := hι_mem hn
      have hnk : n = k - 1 := by omega
      rw [← hnk]
      exact hn
    · intro h
      rw [hι_mem h]
      omega
  have hacc : ∀ S : Set X, S.Infinite → S ⊆ C → ∀ N, ∃ a ∈ S, N < ι a := by
    intro S hS hSC N
    have hfin : (c '' Set.Iio N).Finite := (Set.finite_Iio N).image c
    obtain ⟨a, haS, hna⟩ := (hS.diff hfin).nonempty
    refine ⟨a, haS, ?_⟩
    obtain ⟨n, hn⟩ := hc_surj a (hSC haS)
    have : ι a = n + 1 := by rw [← hn]; exact hι_mem (hGmem n)
    rw [this]
    by_contra hle
    exact hna ⟨n, by simp only [Set.mem_Iio]; omega, hn⟩
  exact ⟨ι, hlc, fun k hk => by rw [hfib k hk]; exact hGc _,
    hacc A hA Set.subset_union_left, hacc B hB Set.subset_union_right⟩

end Pieces

end Glue

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  intro X _ _ _ hX A B hA hAc hB hBc hAacc hBacc
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨ι, hι, hK, hAι, hBι⟩ :=
    OMA.Helpers.exists_pieces hX A B hA hAc hB hBc hAacc hBacc
  refine ⟨OMA.Helpers.Glue ι, inferInstance, OMA.Helpers.gs ι,
    (OMA.Helpers.isOpenEmbedding_gs hι).toIsEmbedding, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OMA.Helpers.range_gs, compl_compl]
    exact Set.countable_singleton _
  · rw [OMA.Helpers.range_gs, compl_compl]
    exact ⟨_, rfl⟩
  · exact OMA.Helpers.not_accPt_gn_compl
  · exact OMA.Helpers.locallyCompact_glue hι hK
  · infer_instance
  · exact OMA.Helpers.isTopologicalBasis_glue' hι hX
  · intro y hy
    rw [OMA.Helpers.range_gs, compl_compl] at hy
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨OMA.Helpers.accPt_gn hAι, OMA.Helpers.accPt_gn hBι⟩
