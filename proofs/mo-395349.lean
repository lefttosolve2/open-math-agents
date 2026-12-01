import OMAStatements.S_mo_395349
import Mathlib

open MeasureTheory Set Topology

namespace FatThomae

/-- Closed with empty interior. -/
def Thin (F : Set ℝ) : Prop := IsClosed F ∧ interior F = ∅

lemma thin_union {F G : Set ℝ} (hF : Thin F) (hG : Thin G) : Thin (F ∪ G) :=
  ⟨hF.1.union hG.1, by rw [interior_union_isClosed_of_interior_empty hF.1 hG.2, hF.2]⟩

lemma thin_empty : Thin ∅ := ⟨isClosed_empty, interior_empty⟩

lemma fat (a b : ℝ) (hab : a < b) : ∃ K, Thin K ∧ K ⊆ Ioo a b ∧ 0 < volume K := by
  have hQ : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  have h4 : (0 : ℝ) < (b - a) / 4 := by linarith
  obtain ⟨U, hQU, hU, hUv⟩ := exists_isOpen_lt_of_lt (range ((↑) : ℚ → ℝ))
    (ENNReal.ofReal ((b - a) / 4)) (by rw [hQ]; exact ENNReal.ofReal_pos.2 h4)
  refine ⟨Icc (a + (b - a) / 4) (b - (b - a) / 4) \ U, ⟨isClosed_Icc.sdiff hU, ?_⟩, ?_, ?_⟩
  · ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨V, hVsub, hVo, hxV⟩ := mem_interior.1 hx
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hVo ⟨x, hxV⟩
    exact (hVsub hq).2 (hQU ⟨q, rfl⟩)
  · intro x hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  · have h1 : volume (Icc (a + (b - a) / 4) (b - (b - a) / 4)) = ENNReal.ofReal ((b - a) / 2) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hlt : volume U < volume (Icc (a + (b - a) / 4) (b - (b - a) / 4)) := by
      rw [h1]
      exact lt_trans hUv ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    exact lt_of_lt_of_le (tsub_pos_of_lt hlt) le_measure_diff

lemma fat_avoid (F : Set ℝ) (hF : Thin F) (a b : ℝ) (hab : a < b) :
    ∃ K, Thin K ∧ K ⊆ Ioo a b ∧ Disjoint K F ∧ 0 < volume K := by
  have hne : (Ioo a b \ F).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, diff_eq_empty] at h
    have h2 := interior_mono h
    rw [interior_Ioo, hF.2] at h2
    exact (nonempty_Ioo.2 hab).ne_empty (subset_empty_iff.1 h2)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hF.1) x hx
  obtain ⟨K, hK, hKs, hKv⟩ := fat (x - ε) (x + ε) (by linarith)
  have hsub : ∀ y ∈ K, y ∈ Ioo a b \ F := fun y hy =>
    hball (by rw [Real.ball_eq_Ioo]; exact hKs hy)
  exact ⟨K, hK, fun y hy => (hsub y hy).1, Set.disjoint_left.2 fun y hy => (hsub y hy).2, hKv⟩

open Classical in
noncomputable def pick (I : ℚ × ℚ) (F : Set ℝ) : Set ℝ :=
  if h : 0 ≤ (I.1 : ℝ) ∧ (I.1 : ℝ) < I.2 ∧ (I.2 : ℝ) ≤ 1 ∧ Thin F then
    Classical.choose (fat_avoid F h.2.2.2 (I.1 : ℝ) I.2 h.2.1)
  else ∅

lemma pick_thin (I : ℚ × ℚ) (F : Set ℝ) : Thin (pick I F) := by
  unfold pick
  split_ifs with h
  · exact (Classical.choose_spec (fat_avoid F h.2.2.2 (I.1 : ℝ) I.2 h.2.1)).1
  · exact thin_empty

lemma pick_disj (I : ℚ × ℚ) (F : Set ℝ) : Disjoint (pick I F) F := by
  unfold pick
  split_ifs with h
  · exact (Classical.choose_spec (fat_avoid F h.2.2.2 (I.1 : ℝ) I.2 h.2.1)).2.2.1
  · exact Set.empty_disjoint F

lemma pick_mem {I : ℚ × ℚ} {F : Set ℝ} {x : ℝ} (hx : x ∈ pick I F) :
    0 ≤ (I.1 : ℝ) ∧ (I.2 : ℝ) ≤ 1 ∧ (I.1 : ℝ) < x ∧ x < I.2 := by
  unfold pick at hx
  split_ifs at hx with h
  · have h2 := (Classical.choose_spec (fat_avoid F h.2.2.2 (I.1 : ℝ) I.2 h.2.1)).2.1 hx
    exact ⟨h.1, h.2.2.1, h2.1, h2.2⟩
  · simp at hx

lemma pick_pos {I : ℚ × ℚ} {F : Set ℝ} (h : 0 ≤ (I.1 : ℝ) ∧ (I.1 : ℝ) < I.2 ∧ (I.2 : ℝ) ≤ 1)
    (hF : Thin F) : 0 < volume (pick I F) := by
  unfold pick
  rw [dif_pos ⟨h.1, h.2.1, h.2.2, hF⟩]
  exact (Classical.choose_spec (fat_avoid F hF (I.1 : ℝ) I.2 h.2.1)).2.2.2

noncomputable def J (m : ℕ) : ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm m

lemma J_surj (r : ℚ × ℚ) : ∃ m, J m = r := (Denumerable.eqv (ℚ × ℚ)).symm.surjective r

noncomputable def S : ℕ → Set ℝ
  | 0 => ∅
  | m + 1 => S m ∪ pick (J m) (S m) ∪ pick (J m) (S m ∪ pick (J m) (S m))

noncomputable def C (m : ℕ) : Set ℝ := pick (J m) (S m)

noncomputable def D (m : ℕ) : Set ℝ := pick (J m) (S m ∪ C m)

lemma S_succ (m : ℕ) : S (m + 1) = S m ∪ C m ∪ D m := rfl

lemma S_thin : ∀ m, Thin (S m)
  | 0 => thin_empty
  | m + 1 => by
    rw [S_succ]
    exact thin_union (thin_union (S_thin m) (pick_thin _ _)) (pick_thin _ _)

lemma S_mono : Monotone S :=
  monotone_nat_of_le_succ fun m => by
    rw [S_succ]
    exact fun x hx => Or.inl (Or.inl hx)

lemma C_sub_S {j k : ℕ} (h : j < k) : C j ⊆ S k := fun x hx =>
  S_mono (Nat.succ_le_of_lt h) (by rw [S_succ]; exact Or.inl (Or.inr hx))

lemma D_sub_S {j k : ℕ} (h : j < k) : D j ⊆ S k := fun x hx =>
  S_mono (Nat.succ_le_of_lt h) (by rw [S_succ]; exact Or.inr hx)

lemma C_disj_S (m : ℕ) : Disjoint (C m) (S m) := pick_disj _ _

lemma C_disj {j k : ℕ} (h : j ≠ k) : Disjoint (C j) (C k) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Set.disjoint_of_subset_left (C_sub_S h) (C_disj_S k).symm
  · exact Set.disjoint_of_subset_right (C_sub_S h) (C_disj_S j)

lemma D_disj_C (m k : ℕ) : Disjoint (D m) (C k) := by
  have hD : Disjoint (D m) (S m ∪ C m) := pick_disj _ _
  rcases lt_trichotomy k m with h | h | h
  · exact Set.disjoint_of_subset_right ((C_sub_S h).trans subset_union_left) hD
  · subst h
    exact Set.disjoint_of_subset_right subset_union_right hD
  · exact Set.disjoint_of_subset_left (D_sub_S h) (C_disj_S k).symm

lemma C_exists_dense (m : ℕ) : ∃ t ⊆ C m, t.Countable ∧ C m ⊆ closure t :=
  TopologicalSpace.IsSeparable.exists_countable_dense_subset
    ((TopologicalSpace.isSeparable_univ_iff.2 inferInstance).mono (subset_univ _))

noncomputable def Z (m : ℕ) : Set ℝ := Classical.choose (C_exists_dense m)

lemma Z_sub (m : ℕ) : Z m ⊆ C m := (Classical.choose_spec (C_exists_dense m)).1

lemma Z_count (m : ℕ) : (Z m).Countable := (Classical.choose_spec (C_exists_dense m)).2.1

lemma Z_dense (m : ℕ) : C m ⊆ closure (Z m) := (Classical.choose_spec (C_exists_dense m)).2.2

open Classical in
noncomputable def f (x : ℝ) : ℝ := if h : ∃ m, x ∈ Z m then (1 / 2 : ℝ) ^ Nat.find h else 0

lemma f_of_mem {m : ℕ} {x : ℝ} (hx : x ∈ Z m) : f x = (1 / 2 : ℝ) ^ m := by
  classical
  have h : ∃ m, x ∈ Z m := ⟨m, hx⟩
  unfold f
  rw [dif_pos h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.1 (C_disj hne) (Z_sub _ (Nat.find_spec h)) (Z_sub _ hx)

lemma f_of_not {x : ℝ} (hx : ∀ m, x ∉ Z m) : f x = 0 := by
  classical
  unfold f
  rw [dif_neg (not_exists.2 hx)]

lemma C_icc {m : ℕ} {x : ℝ} (hx : x ∈ C m) : x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := pick_mem hx
  exact ⟨by linarith, by linarith⟩

lemma disc {m : ℕ} {x : ℝ} (hx : x ∈ C m) : ¬ ContinuousWithinAt f (Icc 0 1) x := by
  intro hc
  rw [Metric.continuousWithinAt_iff] at hc
  by_cases hz : ∃ k, x ∈ Z k
  · obtain ⟨k, hk⟩ := hz
    obtain ⟨δ, hδ, h⟩ := hc ((1 / 2 : ℝ) ^ k) (by positivity)
    obtain ⟨h1, h2, h3, h4⟩ := pick_mem hx
    have hZZ : (⋃ j, Z j).Countable := countable_iUnion Z_count
    have hV : IsOpen (Ioo ((J m).1 : ℝ) (J m).2 ∩ Metric.ball x δ) :=
      isOpen_Ioo.inter Metric.isOpen_ball
    obtain ⟨y, hy, hyV⟩ := (hZZ.dense_compl ℝ).exists_mem_open hV
      ⟨x, ⟨h3, h4⟩, Metric.mem_ball_self hδ⟩
    have hy0 : f y = 0 := f_of_not fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hyV.1.1], by linarith [hyV.1.2]⟩
    have := h hyI hyV.2
    rw [hy0, f_of_mem hk, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)] at this
    exact lt_irrefl _ this
  · push_neg at hz
    obtain ⟨δ, hδ, h⟩ := hc ((1 / 2 : ℝ) ^ m) (by positivity)
    obtain ⟨z, hz', hxz⟩ := Metric.mem_closure_iff.1 (Z_dense m hx) δ hδ
    have := h (C_icc (Z_sub m hz')) (by rw [dist_comm]; exact hxz)
    rw [f_of_mem hz', f_of_not hz, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    exact lt_irrefl _ this

lemma cont {x : ℝ} (hx : ∀ m, x ∉ C m) : ContinuousWithinAt f (Icc 0 1) x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hF : IsClosed (⋃ m ∈ Finset.range (k + 1), C m) :=
    isClosed_biUnion_finset fun m _ => (pick_thin _ _).1
  have hxF : x ∉ ⋃ m ∈ Finset.range (k + 1), C m := by
    simp only [mem_iUnion, not_exists]
    exact fun m _ => hx m
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hxF
  refine ⟨δ, hδ, fun y _ hy => ?_⟩
  have hx0 : f x = 0 := f_of_not fun m hm => hx m (Z_sub m hm)
  rw [hx0]
  by_cases hz : ∃ j, y ∈ Z j
  · obtain ⟨j, hj⟩ := hz
    have hkj : k < j := by
      by_contra hle
      push_neg at hle
      apply hball (Metric.mem_ball.2 hy)
      simp only [mem_iUnion]
      exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hle), Z_sub j hj⟩
    rw [f_of_mem hj, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj.le) hk
  · push_neg at hz
    rw [f_of_not hz, dist_self]
    exact hε

lemma hae : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  have hZZ : volume (⋃ j, Z j) = 0 := (countable_iUnion Z_count).measure_zero _
  have h0 : volume.restrict (Icc (0 : ℝ) 1) (⋃ j, Z j) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hZZ.le) zero_le
  refine ae_iff.2 (measure_mono_null ?_ h0)
  intro x hx
  by_contra hnot
  exact hx (f_of_not fun j hj => hnot (mem_iUnion.2 ⟨j, hj⟩))

end FatThomae

open FatThomae in

theorem OMA.solution : type_of% @OMA.S_mo_395349.main := by
  show ∃ f : ℝ → ℝ, AEMeasurable f (volume.restrict (Icc 0 1)) ∧
      Icc 0 1 = {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) x ∧
        ∃ g : ℝ → ℝ, AEMeasurable g (volume.restrict (Icc 0 1)) ∧
          g =ᵐ[volume.restrict (Icc 0 1)] f ∧ ContinuousWithinAt g (Icc 0 1) x} ∪
        {x ∈ Icc (0 : ℝ) 1 | ContinuousWithinAt f (Icc 0 1) x} ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        0 < volume (Ioo a b ∩ {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) x ∧
          ∃ g : ℝ → ℝ, AEMeasurable g (volume.restrict (Icc 0 1)) ∧
            g =ᵐ[volume.restrict (Icc 0 1)] f ∧ ContinuousWithinAt g (Icc 0 1) x}) ∧
        0 < volume (Ioo a b ∩ {x ∈ Icc (0 : ℝ) 1 | ContinuousWithinAt f (Icc 0 1) x})
  have hrem : ∀ x : ℝ, ∃ g : ℝ → ℝ, AEMeasurable g (volume.restrict (Icc 0 1)) ∧
      g =ᵐ[volume.restrict (Icc 0 1)] f ∧ ContinuousWithinAt g (Icc 0 1) x :=
    fun x => ⟨0, aemeasurable_zero, hae.symm, continuousWithinAt_const⟩
  refine ⟨f, aemeasurable_zero.congr hae.symm, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      by_cases hc : ContinuousWithinAt f (Icc 0 1) x
      · exact Or.inr ⟨hx, hc⟩
      · exact Or.inl ⟨hx, hc, hrem x⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro a b ha hab hb
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    obtain ⟨m, hJ⟩ := J_surj (p, q)
    have hcond : 0 ≤ ((J m).1 : ℝ) ∧ ((J m).1 : ℝ) < (J m).2 ∧ ((J m).2 : ℝ) ≤ 1 := by
      rw [hJ]
      exact ⟨by linarith, hpq, by linarith⟩
    have hin : ∀ y, y ∈ pick (J m) (S m) ∨ y ∈ pick (J m) (S m ∪ C m) → y ∈ Ioo a b := by
      intro y hy
      rcases hy with hy | hy <;>
      · obtain ⟨_, _, h3, h4⟩ := pick_mem hy
        rw [hJ] at h3 h4
        exact ⟨by linarith, by linarith⟩
    constructor
    · refine lt_of_lt_of_le (pick_pos hcond (S_thin m)) (measure_mono ?_)
      intro y hy
      exact ⟨hin y (Or.inl hy), C_icc hy, disc hy, hrem y⟩
    · refine lt_of_lt_of_le (pick_pos (F := S m ∪ C m) hcond
        (thin_union (S_thin m) (pick_thin (J m) (S m)))) (measure_mono ?_)
      intro y hy
      have hyD : y ∈ D m := hy
      obtain ⟨h1, h2, h3, h4⟩ := pick_mem hy
      exact ⟨hin y (Or.inr hy), ⟨by linarith, by linarith⟩,
        cont fun k hk => Set.disjoint_left.1 (D_disj_C m k) hyD hk⟩
