import OMAStatements.S_mo_393133
import Mathlib.Tactic

open OMA.S_mo_393133 Metric Set
namespace D7Snow393133

universe u

lemma map_sup_at_max {ι : Type*} (f : ι → ℝ) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Ici 0)) (hn : ∀ i, 0 ≤ f i)
    (i : ι) (hi : ∀ j, f j ≤ f i) : (⨆ j, g (f j)) = g (f i) := by
  change sSup (range (fun j => g (f j))) = _
  apply IsGreatest.csSup_eq
  refine ⟨⟨i,rfl⟩, ?_⟩
  rintro z ⟨j,rfl⟩
  exact hg (hn j) (hn i) (hi j)

lemma map_inf_at_min {ι : Type*} (f : ι → ℝ) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Ici 0)) (hn : ∀ i, 0 ≤ f i)
    (i : ι) (hi : ∀ j, f i ≤ f j) : (⨅ j, g (f j)) = g (f i) := by
  change sInf (range (fun j => g (f j))) = _
  apply IsLeast.csInf_eq
  refine ⟨⟨i,rfl⟩, ?_⟩
  rintro z ⟨j,rfl⟩
  exact hg (hn i) (hn j) (hi j)

lemma inf_power {X : Type*} [MetricSpace X] {A : Set X}
    (hc : IsCompact A) (hne : A.Nonempty) (α : ℝ) (hα : 0 ≤ α) (x : X) :
    (⨅ a : A, dist (a : X) x ^ α) = infDist x A ^ α := by
  obtain ⟨a,ha,he⟩ := hc.exists_infDist_eq_dist hne x
  have hg : MonotoneOn (fun t : ℝ => t^α) (Ici 0) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy hα
  have hh := map_inf_at_min (fun a : A => dist (a : X) x) (fun t => t^α)
    hg (fun _ => dist_nonneg) ⟨a,ha⟩ (fun b => by
      rw [dist_comm a x, ← he]
      simpa only [dist_comm] using (infDist_le_dist_of_mem b.property : infDist x A ≤ dist x b))
  simpa only [dist_comm a x, ← he] using hh

lemma full {X : Type u} [MetricSpace X] (α : ℝ) (hα : 0 ≤ α)
    (A B : Set X) (hAc : IsCompact A) (hBc : IsCompact B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    snowD α A B = hausdorffDist A B ^ α ∧ snowD α A B = snowflakeHausdorff α A B := by
  obtain ⟨a,ha,hamax⟩ := hAc.exists_isMaxOn hA (continuous_infDist_pt B).continuousOn
  obtain ⟨b,hb,hbmax⟩ := hBc.exists_isMaxOn hB (continuous_infDist_pt A).continuousOn
  have hma : ∀ x ∈ A, infDist x B ≤ infDist a B := hamax
  have hmb : ∀ x ∈ B, infDist x A ≤ infDist b A := hbmax
  have hg : MonotoneOn (fun t : ℝ => t^α) (Ici 0) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy hα
  have hsA : (⨆ x : A, infDist (x : X) B ^ α) = infDist a B ^ α :=
    map_sup_at_max (fun x : A => infDist (x : X) B) (fun t => t^α) hg
      (fun _ => infDist_nonneg) ⟨a,ha⟩ (fun x => hma x x.property)
  have hsB : (⨆ x : B, infDist (x : X) A ^ α) = infDist b A ^ α :=
    map_sup_at_max (fun x : B => infDist (x : X) A) (fun t => t^α) hg
      (fun _ => infDist_nonneg) ⟨b,hb⟩ (fun x => hmb x x.property)
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAc.isBounded hBc.isBounded
  have hfin' := hausdorffEDist_ne_top_of_nonempty_of_bounded hB hA hBc.isBounded hAc.isBounded
  have haH : infDist a B ≤ hausdorffDist A B := infDist_le_hausdorffDist_of_mem ha hfin
  have hbH : infDist b A ≤ hausdorffDist A B := by
    simpa only [hausdorffDist_comm] using (infDist_le_hausdorffDist_of_mem hb hfin')
  have hH : hausdorffDist A B = max (infDist b A) (infDist a B) := by
    refine le_antisymm ?_ (max_le hbH haH)
    apply hausdorffDist_le_of_infDist (le_trans infDist_nonneg (le_max_left _ _))
    · exact fun x hx => (hma x hx).trans (le_max_right _ _)
    · exact fun x hx => (hmb x hx).trans (le_max_left _ _)
  constructor
  · rw [snowD, hsA, hsB, hH, Real.rpow_max infDist_nonneg infDist_nonneg hα]
  · unfold snowD snowflakeHausdorff
    simp_rw [inf_power hAc hA α hα, inf_power hBc hB α hα]

lemma root : ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (α : ℝ), 0 < α →
    ∀ A B : Set X, IsClosed A → IsClosed B → A.Nonempty → B.Nonempty →
      snowD α A B = hausdorffDist A B ^ α ∧ snowD α A B = snowflakeHausdorff α A B := by
  intro X _ _ α hα A B hAc hBc hA hB
  exact full α hα.le A B hAc.isCompact hBc.isCompact hA hB

end D7Snow393133

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := D7Snow393133.root
