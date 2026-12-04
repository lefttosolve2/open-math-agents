import OMAStatements.S_mo_338340

namespace OMA.X_mo_338340

open OMA.S_mo_338340

theorem le_iff_not (x : ℕ∞) (t : ℕ) : x ≤ (t : ℕ∞) ↔ ¬ (((t + 1 : ℕ) : ℕ∞) ≤ x) := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

theorem sub_step {V : Type*} (G : SimpleGraph V) (t : ℕ) (X : Set V) :
    X ⊆ bootstrapStep G t X := Set.subset_union_left

theorem step_mono {V : Type*} (G : SimpleGraph V) (t : ℕ) {X Y : Set V} (h : X ⊆ Y) :
    bootstrapStep G t X ⊆ bootstrapStep G t Y := by
  intro v hv
  rcases hv with hv | hv
  · exact Or.inl (h hv)
  · right
    exact le_trans hv (Set.encard_le_encard (Set.inter_subset_inter_right _ h))

theorem iter_mono {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) :
    Monotone (fun n : ℕ => (bootstrapStep G t)^[n] A) := by
  apply monotone_nat_of_le_succ
  intro n
  show (bootstrapStep G t)^[n] A ⊆ (bootstrapStep G t)^[n + 1] A
  rw [Function.iterate_succ_apply']
  exact sub_step G t _

theorem step_eq_of_bounds {V : Type*} (G : SimpleGraph V) (t : ℕ) (B : Set V)
    (hB : BoundsOutside G t B) : bootstrapStep G t B = B := by
  apply Set.Subset.antisymm _ (sub_step G t B)
  intro v hv
  rcases hv with hv | hv
  · exact hv
  · by_contra hn
    exact (le_iff_not _ t).mp (hB v hn) hv

end OMA.X_mo_338340

open OMA.X_mo_338340 OMA.S_mo_338340 in
theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  intro V G t A
  have hmin : ∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B := by
    intro B hAB hB
    apply Set.iUnion_subset
    intro n
    induction n with
    | zero => simpa using hAB
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_mono G t ih).trans (step_eq_of_bounds G t B hB).le
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hmin, ?_⟩
  · intro hB
    have h := step_eq_of_bounds G t A hB
    unfold bootstrapClosure
    simp only [Function.iterate_fixed h, Set.iUnion_const]
  · intro hc v hv
    rw [le_iff_not]
    intro hle
    apply hv
    rw [← hc]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    simp only [Function.iterate_one]
    exact Or.inr hle
  · intro v hv
    exact Set.mem_iUnion.mpr ⟨0, hv⟩
  · intro v hv
    rw [le_iff_not]
    intro hle
    obtain ⟨s, hs, hsc⟩ := Set.exists_subset_encard_eq hle
    have hfin : s.Finite := Set.finite_of_encard_eq_coe hsc
    have hex : ∀ x ∈ s, ∃ n, x ∈ (bootstrapStep G t)^[n] A := by
      intro x hx
      exact Set.mem_iUnion.mp (hs hx).2
    choose! f hf using hex
    obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ s, f x ≤ N := by
      refine ⟨hfin.toFinset.sup f, fun x hx => ?_⟩
      exact Finset.le_sup (f := f) (hfin.mem_toFinset.mpr hx)
    have hsub : s ⊆ G.neighborSet v ∩ (bootstrapStep G t)^[N] A := by
      intro x hx
      exact ⟨(hs hx).1, iter_mono G t A (hN x hx) (hf x hx)⟩
    apply hv
    refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    right
    rw [← hsc]
    exact Set.encard_le_encard hsub
  · intro d hd
    constructor
    · intro hB v hv
      have h1 := Set.encard_sdiff_add_encard_inter (G.neighborSet v) A
      rw [hd v, Set.diff_eq] at h1
      have h2 := hB v hv
      generalize (G.neighborSet v ∩ A).encard = a at h1 h2
      generalize (G.neighborSet v ∩ Aᶜ).encard = b at h1 ⊢
      induction a using ENat.recTopCoe with
      | top => simp at h2
      | coe a =>
        induction b using ENat.recTopCoe with
        | top => simp at h1
        | coe b => norm_cast at h1 h2 ⊢; omega
    · intro hB v hv
      have h1 := Set.encard_sdiff_add_encard_inter (G.neighborSet v) A
      rw [hd v, Set.diff_eq] at h1
      have h2 := hB v hv
      generalize (G.neighborSet v ∩ A).encard = a at h1 ⊢
      generalize (G.neighborSet v ∩ Aᶜ).encard = b at h1 h2
      induction a using ENat.recTopCoe with
      | top => simp at h1
      | coe a =>
        induction b using ENat.recTopCoe with
        | top => simp at h1
        | coe b => norm_cast at h1 h2 ⊢; omega
