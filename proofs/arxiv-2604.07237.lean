import OMAStatements.S_arxiv_2604_07237
import Mathlib

open OMA.S_arxiv_2604_07237

lemma OMA.aux_walk_2604 {X : Type*} [MetricSpace X] (ρ : ℝ) (U : Set X) :
    ∀ (a b : U) (p : (stepGraph ρ U).Walk a b), dist a.val b.val ≤ p.length * ρ := by
  intro a b p
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 : dist u.val v.val ≤ ρ := (show u ≠ v ∧ dist u.val v.val ≤ ρ from h).2
    have h2 := dist_triangle u.val v.val w.val
    have h3 : (((SimpleGraph.Walk.cons h p).length : ℕ) : ℝ) * ρ = p.length * ρ + ρ := by
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      ring
    rw [h3]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237.main := by
  intro X _ d hbg hU r hr
  classical
  obtain ⟨U, N, hcov, hN⟩ := hU (r + 1) (by linarith)
  refine ⟨fun i => {S | ∃ C : (stepGraph (r + 1) (U i)).ConnectedComponent,
    S = Subtype.val '' C.supp}, N * (r + 1), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, _, ⟨(stepGraph (r + 1) (U i)).connectedComponentMk ⟨x, hi⟩, rfl⟩,
      ⟨⟨x, hi⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩
  · rintro i S ⟨C, rfl⟩ x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have hab : (stepGraph (r + 1) (U i)).Reachable a b := by
      rw [← SimpleGraph.ConnectedComponent.eq, ha, hb]
    obtain ⟨w⟩ := hab
    have hp := w.bypass_isPath
    have hlen : dist a.val b.val ≤ w.bypass.length * (r + 1) :=
      OMA.aux_walk_2604 (r + 1) (U i) a b w.bypass
    have hsub : (w.bypass.support.toFinset : Set (U i)) ⊆ C.supp := by
      intro v hv
      have hv' : v ∈ w.bypass.support := by simpa using hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← ha, SimpleGraph.ConnectedComponent.eq]
      exact (w.bypass.takeUntil v hv').reachable.symm
    have hcard : w.bypass.length + 1 ≤ N := by
      have h1 := Set.encard_le_encard hsub
      rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hp.support_nodup,
        SimpleGraph.Walk.length_support] at h1
      exact_mod_cast h1.trans (hN i C)
    have hcard' : (w.bypass.length : ℝ) + 1 ≤ N := by exact_mod_cast hcard
    have hr1 : 0 ≤ r + 1 := by linarith
    calc dist a.val b.val ≤ w.bypass.length * (r + 1) := hlen
      _ ≤ N * (r + 1) := by gcongr; linarith
  · rintro i S T ⟨C, rfl⟩ ⟨C', rfl⟩ hne
    refine ⟨r + 1, by linarith, ?_⟩
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    by_contra hlt
    push_neg at hlt
    apply hne
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have hCC : C = C' := by
      rw [← ha, ← hb]
      by_cases hab : a = b
      · rw [hab]
      · have hadj : (stepGraph (r + 1) (U i)).Adj a b := And.intro hab hlt.le
        exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    rw [hCC]
