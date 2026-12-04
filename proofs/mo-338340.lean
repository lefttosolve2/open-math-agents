import OMAStatements.S_mo_338340
import Mathlib

/-!
The closure is the increasing union of the stages. A set with the bound is fixed by one step, which
gives part 1 and minimality by induction on the stages; the closure has the bound because t+1
neighbours inside it already lie in one stage (finitely many points, increasing stages). In the
regular case the two neighbour counts add up to d, so the bounds translate by natural arithmetic.
-/

open OMA.S_mo_338340 in
theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  intro V G t A
  have F0 : ∀ x : ℕ∞, ¬ (((t + 1 : ℕ) : ℕ∞) ≤ x) ↔ x ≤ (t : ℕ∞) := by
    intro x
    rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top t)]
  have F1 : ∀ B : Set V, B ⊆ bootstrapStep G t B := fun _ => Set.subset_union_left
  have F2 : ∀ n, (bootstrapStep G t)^[n] A ⊆ (bootstrapStep G t)^[n + 1] A := by
    intro n
    rw [Function.iterate_succ_apply']
    exact F1 _
  have Fm : Monotone (fun n => (bootstrapStep G t)^[n] A) := monotone_nat_of_le_succ F2
  have F3 : ∀ B : Set V, BoundsOutside G t B → bootstrapStep G t B = B := by
    intro B hB
    apply Set.Subset.antisymm _ (F1 B)
    intro v hv
    rcases hv with hv | hv
    · exact hv
    · by_contra hvB
      exact (F0 _).mpr (hB v hvB) hv
  have Fstep : ∀ n, (bootstrapStep G t)^[n] A ⊆ bootstrapClosure G t A :=
    fun n => Set.subset_iUnion (fun n => (bootstrapStep G t)^[n] A) n
  have P1 : BoundsOutside G t A ↔ bootstrapClosure G t A = A := by
    constructor
    · intro hA
      have hfix : ∀ n, (bootstrapStep G t)^[n] A = A := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, F3 A hA]
      unfold bootstrapClosure
      simp only [hfix, Set.iUnion_const]
    · intro h v hv
      by_contra hc
      have hv1 : v ∈ bootstrapStep G t A :=
        Or.inr (by
          by_contra h'
          exact hc ((F0 _).mp h'))
      have h2 := Fstep 1 hv1
      rw [h] at h2
      exact hv h2
  have P3 : BoundsOutside G t (bootstrapClosure G t A) := by
    intro v hv
    by_contra hc
    have hc' : ((t + 1 : ℕ) : ℕ∞) ≤ (G.neighborSet v ∩ bootstrapClosure G t A).encard := by
      by_contra h
      exact hc ((F0 _).mp h)
    obtain ⟨F, hFs, hFc⟩ := Set.exists_subset_encard_eq hc'
    have hFf : F.Finite := Set.finite_of_encard_eq_coe hFc
    have hex : ∀ x ∈ F, ∃ n, x ∈ (bootstrapStep G t)^[n] A :=
      fun x hx => Set.mem_iUnion.mp (hFs hx).2
    choose! f hf using hex
    obtain ⟨N, hN⟩ := (hFf.image f).bddAbove
    have hFN : F ⊆ G.neighborSet v ∩ (bootstrapStep G t)^[N] A :=
      fun x hx => ⟨(hFs hx).1, Fm (hN ⟨x, hx, rfl⟩) (hf x hx)⟩
    have hle := Set.encard_le_encard hFN
    rw [hFc] at hle
    have hvN : v ∈ (bootstrapStep G t)^[N + 1] A := by
      rw [Function.iterate_succ_apply']
      exact Or.inr hle
    exact hv (Fstep _ hvN)
  have P4 : ∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B := by
    intro B hAB hB
    unfold bootstrapClosure
    apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact hAB
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases hv with hv | hv
      · exact ih hv
      · by_contra hvB
        exact (F0 _).mpr (hB v hvB)
          (le_trans hv (Set.encard_le_encard (Set.inter_subset_inter (Set.Subset.refl _) ih)))
  have P5 : ∀ d : ℕ, (∀ v : V, (G.neighborSet v).encard = (d : ℕ)) →
      (BoundsOutside G t A ↔ ∀ v ∉ A, (d - t : ℕ) ≤ (G.neighborSet v ∩ Aᶜ).encard) := by
    intro d hd
    have key : ∀ v, ∃ x y : ℕ, (G.neighborSet v ∩ A).encard = x ∧
        (G.neighborSet v ∩ Aᶜ).encard = y ∧ x + y = d := by
      intro v
      have hsum : (G.neighborSet v ∩ Aᶜ).encard + (G.neighborSet v ∩ A).encard = d := by
        rw [← hd v]
        exact Set.encard_sdiff_add_encard_inter _ _
      have hle1 : (G.neighborSet v ∩ A).encard ≤ (d : ℕ∞) := by
        rw [← hsum]
        exact le_add_self
      have hle2 : (G.neighborSet v ∩ Aᶜ).encard ≤ (d : ℕ∞) := by
        rw [← hsum]
        exact le_self_add
      obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle1)
      obtain ⟨y, hy⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle2)
      refine ⟨x, y, hx.symm, hy.symm, ?_⟩
      rw [← hx, ← hy] at hsum
      have h2 : y + x = d := by exact_mod_cast hsum
      omega
    constructor
    · intro hA v hv
      obtain ⟨x, y, hx, hy, hxy⟩ := key v
      have h1 := hA v hv
      rw [hx] at h1
      rw [hy]
      have h2 : x ≤ t := by exact_mod_cast h1
      exact_mod_cast (show d - t ≤ y by omega)
    · intro h v hv
      obtain ⟨x, y, hx, hy, hxy⟩ := key v
      have h1 := h v hv
      rw [hy] at h1
      rw [hx]
      have h2 : d - t ≤ y := by exact_mod_cast h1
      exact_mod_cast (show x ≤ t by omega)
  exact ⟨P1, Fstep 0, P3, P4, P5⟩
