import OMAStatements.S_mo_338340
import Mathlib

open OMA.S_mo_338340 in
theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  intro V G t A
  have infl : ∀ X : Set V, X ⊆ bootstrapStep G t X := fun X => Set.subset_union_left
  have mono : ∀ X Y : Set V, X ⊆ Y → bootstrapStep G t X ⊆ bootstrapStep G t Y := by
    intro X Y h
    refine Set.union_subset_union h ?_
    intro v hv
    exact le_trans hv (Set.encard_le_encard (Set.inter_subset_inter_right _ h))
  have imono : ∀ X : Set V, Monotone (fun n => (bootstrapStep G t)^[n] X) := by
    intro X
    refine monotone_nat_of_le_succ (fun n => ?_)
    show (bootstrapStep G t)^[n] X ⊆ (bootstrapStep G t)^[n+1] X
    rw [Function.iterate_succ_apply']
    exact infl _
  have fixed : ∀ B : Set V, BoundsOutside G t B → bootstrapStep G t B = B := by
    intro B hB
    refine Set.Subset.antisymm (Set.union_subset le_rfl ?_) (infl B)
    intro v hv
    by_contra hvB
    have h1 := hB v hvB
    have h2 : ((t + 1 : ℕ) : ℕ∞) ≤ ((t : ℕ) : ℕ∞) := le_trans hv h1
    have h3 : t + 1 ≤ t := Nat.cast_le.mp h2
    omega
  have p2 : A ⊆ bootstrapClosure G t A := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, hx⟩
  have p4 : ∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B := by
    intro B hAB hB
    refine Set.iUnion_subset (fun n => ?_)
    induction n with
    | zero => exact hAB
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc bootstrapStep G t ((bootstrapStep G t)^[n] A) ⊆ bootstrapStep G t B := mono _ _ ih
        _ = B := fixed B hB
  have p3 : BoundsOutside G t (bootstrapClosure G t A) := by
    intro v hv
    by_contra h
    push_neg at h
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ bootstrapClosure G t A).encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt h
    obtain ⟨S, hSsub, hScard⟩ := Set.exists_subset_encard_eq hle
    have hSfin : S.Finite := Set.finite_of_encard_eq_coe hScard
    have hSU : ∀ s ∈ S, ∃ n, s ∈ (bootstrapStep G t)^[n] A := by
      intro s hs
      exact Set.mem_iUnion.mp (hSsub hs).2
    choose! g hg using hSU
    obtain ⟨N, hN⟩ := (hSfin.image g).bddAbove
    have hSN : S ⊆ (bootstrapStep G t)^[N] A := by
      intro s hs
      exact imono A (hN ⟨s, hs, rfl⟩) (hg s hs)
    apply hv
    refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    right
    show ((t + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ (bootstrapStep G t)^[N] A).encard
    rw [← hScard]
    exact Set.encard_le_encard (Set.subset_inter (hSsub.trans Set.inter_subset_left) hSN)
  refine ⟨⟨fun h => Set.Subset.antisymm (p4 A le_rfl h) p2, fun h => h ▸ p3⟩, p2, p3, p4, ?_⟩
  intro d hd
  refine forall_congr' (fun v => imp_congr_right (fun hvA => ?_))
  have hdisj : Disjoint (G.neighborSet v ∩ A) (G.neighborSet v ∩ Aᶜ) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
  have hsum : (G.neighborSet v ∩ A).encard + (G.neighborSet v ∩ Aᶜ).encard = ((d : ℕ) : ℕ∞) := by
    rw [← Set.encard_union_eq hdisj, ← Set.inter_union_distrib_left, Set.union_compl_self,
      Set.inter_univ, hd v]
  have hA : (G.neighborSet v ∩ A).encard ≠ ⊤ := by
    intro h; rw [h, top_add] at hsum; exact ENat.top_ne_coe d hsum
  have hB : (G.neighborSet v ∩ Aᶜ).encard ≠ ⊤ := by
    intro h; rw [h, add_top] at hsum; exact ENat.top_ne_coe d hsum
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hA
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hB
  rw [← ha, ← hb] at hsum ⊢
  have hab : a + b = d := by exact_mod_cast hsum
  constructor
  · intro h
    have : a ≤ t := by exact_mod_cast h
    have : d - t ≤ b := by omega
    exact_mod_cast this
  · intro h
    have : d - t ≤ b := by exact_mod_cast h
    have : a ≤ t := by omega
    exact_mod_cast this
