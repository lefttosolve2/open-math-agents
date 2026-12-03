import OMAStatements.S_arxiv_2412_17385

/-!
Full affine inf-distance ratio, Proposition2.4 of Kosuke Ishizuka,
An application of the spherical completion to finite-dimensional normed
spaces, arXiv:2412.17385v1; Bulletin of the Belgian Mathematical Society
Simon Stevin32(2)(2025)212–271, DOI10.36045/j.bbms.241223 (refereed journal).
Uses: #140055 — canonical statement by @unbowedgod.

The proof is newly written: strict immediate approximation rules out a
closest base-field point, the ultrametric inequality gives equal distances
to every base-field element, and affine reindexing scales the infimum.
Completeness is used for closedness and a positive denominator. No external
Lean proof is copied. This is the exact root proposition, not a general
classification of strictly epicompact sets from the abstract.
-/

namespace OMA.Affine241217385

open Metric

variable {L : Type} [NormedField L] (K : Subfield L)

lemma field_nonempty : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩

lemma not_attained
    (him : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w-(k:L)‖ < ‖w‖)
    {y : L} (hy : y ∉ K) (k : K) : infDist y K < dist y (k:L) := by
  have hne : y-(k:L) ≠ 0 := by
    intro h
    apply hy
    rw [sub_eq_zero.mp h]
    exact k.property
  obtain ⟨t, ht⟩ := him (y-(k:L)) hne
  calc
    infDist y K  ≤  dist y ((k+t:K):L) := infDist_le_dist_of_mem (k+t).property
    _  <  dist y (k:L) := by
      simpa only [dist_eq_norm, Subfield.coe_add, sub_add_eq_sub_sub] using ht

lemma equidistant [IsUltrametricDist L]
    (him : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w-(k:L)‖ < ‖w‖)
    {y z : L} (hy : y ∉ K) (hz : dist y z ≤ infDist y K) (k : K) :
    dist z (k:L)=dist y (k:L) := by
  have hlt : dist y z < dist (k:L) y := by
    rw [dist_comm (k:L) y]
    exact hz.trans_lt (not_attained K him hy k)
  calc
    dist z (k:L)=dist (k:L) z := dist_comm _ _
    _ = max (dist (k:L) y) (dist y z) :=
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ (Ne.symm hlt.ne)
    _ = dist (k:L) y := max_eq_left hlt.le
    _ = dist y (k:L) := dist_comm _ _

lemma affine_infDist (x : L) (a b : K) (ha : a ≠ 0) :
    ‖(a:L)‖*infDist x K=infDist ((a:L)*x+b) K := by
  have hac : (a:L) ≠ 0 := by exact_mod_cast ha
  have han : 0 < ‖(a:L)‖ := norm_pos_iff.mpr hac
  have heq (t : K) :
      dist ((a:L)*x+b) ((a*t+b:K):L)=‖(a:L)‖*dist x (t:L) := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
    congr 1
    push_cast
    ring
  apply le_antisymm
  · apply (le_infDist (field_nonempty K)).mpr
    intro w hw
    let t : K := (⟨w,hw⟩-b)/a
    have hsur : a*t+b=⟨w,hw⟩ := by
      dsimp [t]
      field_simp [ha] <;> ring
    have ht : ‖(a:L)‖*infDist x K  ≤  ‖(a:L)‖*dist x (t:L) :=
      mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem t.property) han.le
    rw [← heq t] at ht
    simpa only [hsur] using ht
  · have hdiv : infDist ((a:L)*x+b) K/‖(a:L)‖ ≤ infDist x K := by
      apply (le_infDist (field_nonempty K)).mpr
      intro t ht
      apply (div_le_iff₀ han).mpr
      have h := infDist_le_dist_of_mem (x:=((a:L)*x+b))
        ((a*⟨t,ht⟩+b:K).property)
      rw [heq ⟨t,ht⟩] at h
      simpa only [mul_comm] using h
    simpa only [mul_comm] using (div_le_iff₀ han).mp hdiv

theorem full_target : ∀ (L : Type) [NormedField L] [IsUltrametricDist L] (K : Subfield L)
    [CompleteSpace K] (x y : L) (a b : K),
    (∀ w : L, w  ≠  0 → ∃ k : K, ‖w - (k : L)‖  <  ‖w‖) →
    x  ∉  K → y  ∉  K →
    dist y ((a : L) * x + b)  ≤  infDist y K →
    ‖(a : L)‖ = infDist y K / infDist x K := by
  intro L _ _ K _ x y a b him hx hy hdist
  have hclosed : IsClosed (K : Set L) := by
    have h := (isometry_subtype_coe : Isometry (fun t : K =>  (t:L))).isClosedEmbedding.isClosed_range
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h
  have hxpos : 0 < infDist x K :=
    (hclosed.notMem_iff_infDist_pos (field_nonempty K)).mp hx
  have ha : a ≠ 0 := by
    intro h
    subst a
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hdist
    exact (not_le.mpr (not_attained K him hy b)) hdist
  have hi : infDist ((a:L)*x+b) K=infDist y K := by
    rw [infDist_eq_iInf, infDist_eq_iInf]
    apply iInf_congr
    intro k
    exact equidistant K him hy hdist k
  apply (eq_div_iff (ne_of_gt hxpos)).mpr
  exact (affine_infDist K x a b ha).trans hi

end OMA.Affine241217385

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main :=
  OMA.Affine241217385.full_target
