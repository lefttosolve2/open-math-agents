import OMAStatements.S_mo_208488
import Mathlib

namespace OMA.P208488
open BoxIntegral

variable {ι : Type} [Fintype ι]

noncomputable def V (J : Box ι) : ℝ := ∏ j, (J.upper j - J.lower j)

lemma V_nonneg (J : Box ι) : 0 ≤ V J :=
  Finset.prod_nonneg fun j _ => sub_nonneg.2 (J.lower_le_upper j)

lemma isum (g : (ι → ℝ) → ℝ) {I : Box ι} (π : TaggedPrepartition I) :
    integralSum g BoxAdditiveMap.volume π = ∑ J ∈ π.boxes, V J * g (π.tag J) := by
  unfold integralSum
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [BoxAdditiveMap.volume_apply, smul_eq_mul]; rfl

lemma vsum {J0 : Box ι} (π : Prepartition J0) (h : π.IsPartition) :
    ∑ J ∈ π.boxes, V J = V J0 := by
  have := (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).toBoxAdditive.sum_partition_boxes
    le_top h
  rw [Box.volume_apply] at this
  show _ = ∏ i, _
  rw [← this]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Box.volume_apply]; rfl

lemma osc {I : Box ι} {g : (ι → ℝ) → ℝ}
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ π : TaggedPrepartition I, π.IsPartition → π.IsHenstock →
      (∀ J ∈ π, Box.Icc J ⊆ Metric.closedBall (π.tag J) δ) →
      ∀ q : Box ι → (ι → ℝ), (∀ J ∈ π, q J ∈ Box.Icc J) →
      ∑ J ∈ π.boxes, V J * |g (π.tag J) - g (q J)| ≤ ε := by
  classical
  obtain ⟨r, hr, H⟩ := integrable_iff_cauchy_basis.1 hg ε hε
  refine ⟨(r 0 0 : ℝ) / 2, half_pos (r 0 0).2, ?_⟩
  intro π hπ hH hsub q hq
  have key : ∀ σ : TaggedPrepartition I, σ.toPrepartition = π.toPrepartition →
      (∀ J ∈ π, σ.tag J ∈ Box.Icc J) → IntegrationParams.Riemann.MemBaseSet I 0 (r 0) σ := by
    intro σ hσ ht
    have hmem : ∀ J, J ∈ σ ↔ J ∈ π := fun J => by
      rw [← TaggedPrepartition.mem_toPrepartition, hσ, TaggedPrepartition.mem_toPrepartition]
    refine ⟨?_, fun _ J hJ => ht J ((hmem J).1 hJ), fun h => by simp [IntegrationParams.Riemann] at h,
      fun h => by simp [IntegrationParams.Riemann] at h⟩
    intro J hJ x hx
    have hJ' := (hmem J).1 hJ
    rw [Metric.mem_closedBall, hr 0 rfl (σ.tag J)]
    have d1 : dist x (π.tag J) ≤ (r 0 0 : ℝ) / 2 := hsub J hJ' hx
    have d2 : dist (σ.tag J) (π.tag J) ≤ (r 0 0 : ℝ) / 2 := hsub J hJ' (ht J hJ')
    calc dist x (σ.tag J) ≤ dist x (π.tag J) + dist (π.tag J) (σ.tag J) := dist_triangle _ _ _
      _ ≤ (r 0 0 : ℝ) / 2 + (r 0 0 : ℝ) / 2 := add_le_add d1 (by rw [dist_comm]; exact d2)
      _ = (r 0 0 : ℝ) := add_halves _
  let P : Box ι → Prop := fun J => J ∈ π ∧ g (π.tag J) < g (q J)
  let πu : TaggedPrepartition I :=
    { toPrepartition := π.toPrepartition
      tag := fun J => if P J then q J else π.tag J
      tag_mem_Icc := fun J => by
        split_ifs with h
        · exact Box.le_iff_Icc.1 (π.le_of_mem h.1) (hq J h.1)
        · exact π.tag_mem_Icc J }
  let πw : TaggedPrepartition I :=
    { toPrepartition := π.toPrepartition
      tag := fun J => if P J then π.tag J else (if J ∈ π then q J else π.tag J)
      tag_mem_Icc := fun J => by
        split_ifs with h h'
        · exact π.tag_mem_Icc J
        · exact Box.le_iff_Icc.1 (π.le_of_mem h') (hq J h')
        · exact π.tag_mem_Icc J }
  have hu : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πu := key πu rfl (fun J hJ => by
    show (if P J then q J else π.tag J) ∈ Box.Icc J
    split_ifs
    · exact hq J hJ
    · exact hH J hJ)
  have hw : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πw := key πw rfl (fun J hJ => by
    show (if P J then π.tag J else (if J ∈ π then q J else π.tag J)) ∈ Box.Icc J
    split_ifs
    · exact hH J hJ
    · exact hq J hJ)
  have hd := H 0 0 πu πw hu hπ hw hπ
  rw [Real.dist_eq, isum, isum] at hd
  have he : ∑ J ∈ πu.boxes, V J * g (πu.tag J) - ∑ J ∈ πw.boxes, V J * g (πw.tag J) =
      ∑ J ∈ π.boxes, V J * |g (π.tag J) - g (q J)| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    show V J * g (if P J then q J else π.tag J) -
      V J * g (if P J then π.tag J else (if J ∈ π then q J else π.tag J)) = _
    by_cases hP : g (π.tag J) < g (q J)
    · have : P J := ⟨hJ, hP⟩
      rw [if_pos this, if_pos this, abs_of_neg (sub_neg.2 hP)]; ring
    · have : ¬ P J := fun h => hP h.2
      rw [if_neg this, if_neg this, if_pos (show J ∈ π from hJ), abs_of_nonneg (sub_nonneg.2 (not_lt.1 hP))]; ring
  rw [← he]
  exact (le_abs_self _).trans hd

lemma refine_bound {I : Box ι} {g : (ι → ℝ) → ℝ} {ε δ : ℝ}
    (hosc : ∀ π : TaggedPrepartition I, π.IsPartition → π.IsHenstock →
      (∀ J ∈ π, Box.Icc J ⊆ Metric.closedBall (π.tag J) δ) →
      ∀ q : Box ι → (ι → ℝ), (∀ J ∈ π, q J ∈ Box.Icc J) →
      ∑ J ∈ π.boxes, V J * |g (π.tag J) - g (q J)| ≤ ε)
    (π : TaggedPrepartition I) (hπ : π.IsPartition) (hH : π.IsHenstock)
    (hs : ∀ J ∈ π, Box.Icc J ⊆ Metric.closedBall (π.tag J) δ)
    (π' : Prepartition I) (hπ' : π'.IsPartition) :
    abs (integralSum (fun x => |g x|) BoxAdditiveMap.volume π -
      ∑ J ∈ (π.toPrepartition ⊓ π').boxes, V J * |g J.upper|) ≤ ε := by
  classical
  have hp : ∀ J1 : Box ι, ∃ p ∈ Box.Icc J1, ∀ J ∈ (π'.restrict J1).boxes,
      |g (π.tag J1) - g J.upper| ≤ |g (π.tag J1) - g p| := by
    intro J1
    rcases (π'.restrict J1).boxes.eq_empty_or_nonempty with h | h
    · exact ⟨J1.upper, J1.upper_mem_Icc, by simp [h]⟩
    · obtain ⟨J0, hJ0, hmax⟩ :=
        Finset.exists_max_image _ (fun J : Box ι => |g (π.tag J1) - g J.upper|) h
      exact ⟨J0.upper, Box.le_iff_Icc.1 (Prepartition.le_of_mem _ hJ0) J0.upper_mem_Icc, hmax⟩
  choose q hq hqmax using hp
  have h1 := hosc π hπ hH hs q (fun J _ => hq J)
  rw [← integralSum_inf_partition _ _ π hπ', isum]
  rw [show (π.infPrepartition π').boxes = (π.toPrepartition ⊓ π').boxes from rfl,
    ← Finset.sum_sub_distrib,
    show (π.toPrepartition ⊓ π').boxes = π.boxes.biUnion (fun J => (π'.restrict J).boxes) from rfl,
    Prepartition.sum_biUnion_boxes]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h1)
  refine Finset.sum_le_sum fun J1 hJ1 => ?_
  have hpart : (π'.restrict J1).IsPartition := hπ'.restrict (π.le_of_mem hJ1)
  rw [← vsum _ hpart, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
  have htag : (π.infPrepartition π').tag J = π.tag J1 := by
    show π.tag (π.toPrepartition.biUnionIndex (fun J => π'.restrict J) J) = π.tag J1
    rw [Prepartition.biUnionIndex_of_mem _ hJ1 hJ]
  rw [htag, ← mul_sub, abs_mul, abs_of_nonneg (V_nonneg J)]
  refine mul_le_mul_of_nonneg_left ?_ (V_nonneg J)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hqmax J1 J hJ)

lemma abs_int {I : Box ι} {g : (ι → ℝ) → ℝ}
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x => |g x|) BoxAdditiveMap.volume := by
  refine integrable_iff_cauchy_basis.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hosc⟩ := osc hg (half_pos hε)
  refine ⟨fun _ _ => ⟨δ, hδ⟩, fun _ _ _ => rfl, ?_⟩
  intro c1 c2 π1 π2 h1 hp1 h2 hp2
  have e1 := refine_bound hosc π1 hp1 (h1.isHenstock rfl) (fun J hJ => h1.isSubordinate J hJ)
    π2.toPrepartition hp2
  have e2 := refine_bound hosc π2 hp2 (h2.isHenstock rfl) (fun J hJ => h2.isSubordinate J hJ)
    π1.toPrepartition hp1
  rw [inf_comm] at e2
  rw [Real.dist_eq]
  calc _ ≤ _ := abs_sub_le _
        (∑ J ∈ (π1.toPrepartition ⊓ π2.toPrepartition).boxes, V J * |g J.upper|) _
    _ ≤ ε / 2 + ε / 2 := add_le_add e1 (by rw [abs_sub_comm]; exact e2)
    _ = ε := add_halves ε

lemma phi (a b u : ℝ) (h : (a = u ∧ b = u) ∨ (a = u ∧ b = 0) ∨ (a = 0 ∧ b = u)) :
    u = 1 / 2 * (a + b) + 1 / 2 * (|1 / 2 * (a + b + |a - b|)| - |1 / 2 * (a + b - |a - b|)|) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp; ring
  · rcases le_total 0 a with h | h
    · rw [sub_zero, add_zero, abs_of_nonneg h, sub_self, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 * (a + a))]; simp; ring
    · rw [sub_zero, add_zero, abs_of_nonpos h, add_neg_cancel, sub_neg_eq_add, abs_of_nonpos (by linarith : 1 / 2 * (a + a) ≤ 0)]; simp; ring
  · rcases le_total 0 b with h | h
    · rw [zero_sub, zero_add, abs_neg, abs_of_nonneg h, sub_self, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 * (b + b))]; simp; ring
    · rw [zero_sub, zero_add, abs_neg, abs_of_nonpos h, add_neg_cancel, sub_neg_eq_add, abs_of_nonpos (by linarith : 1 / 2 * (b + b) ≤ 0)]; simp; ring

end OMA.P208488

theorem OMA.solution : type_of% @OMA.S_mo_208488.main := by
  intro n I D1 D2 f _ _ _ h1 h2
  have hs := h1.add h2
  have hd := OMA.P208488.abs_int (h1.sub h2)
  have hM := OMA.P208488.abs_int ((hs.add hd).smul (1 / 2 : ℝ))
  have hm := OMA.P208488.abs_int ((hs.sub hd).smul (1 / 2 : ℝ))
  have := (hs.smul (1 / 2 : ℝ)).add ((hM.sub hm).smul (1 / 2 : ℝ))
  convert this using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply OMA.P208488.phi
  by_cases h1 : x ∈ D1 <;> by_cases h2 : x ∈ D2 <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]
