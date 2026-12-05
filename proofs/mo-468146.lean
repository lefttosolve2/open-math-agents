import OMAStatements.S_mo_468146
import Mathlib

/-!
A partition `P` corresponds to its indicator vector `T ↦ decide (T ∈ P)`, and a binary vector `x`
corresponds to the set of columns where it is `true`. Covering each element exactly once is the
row condition, the number of blocks is the cardinality row, and the costs agree term by term.
-/

open OMA.S_mo_468146 in
theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  have hmemcols : ∀ T, T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
    intro T
    rw [columns, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  have hsub : ∀ P : Finset (Finset α), (∀ T ∈ P, T.Nonempty ∧ T ⊆ S) → P ⊆ columns S :=
    fun P h T hT => (hmemcols T).mpr (h T hT)
  have hfil : ∀ P : Finset (Finset α), P ⊆ columns S →
      (columns S).filter (fun T => T ∈ P) = P := by
    intro P h
    ext T
    rw [Finset.mem_filter]
    exact ⟨fun hT => hT.2, fun hT => ⟨h hT, hT⟩⟩
  have hsumP : ∀ (w : Finset α → ℝ) (P : Finset (Finset α)), P ⊆ columns S →
      (∑ T ∈ columns S, if decide (T ∈ P) = true then w T else 0) = ∑ T ∈ P, w T := by
    intro w P h
    simp only [decide_eq_true_eq]
    rw [← Finset.sum_filter, hfil P h]
  have hone : ∀ (P : Finset (Finset α)) (a : α),
      (P.filter (fun T => a ∈ T)).card = 1 ↔ ∃! T, T ∈ P ∧ a ∈ T := by
    intro P a
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨T0, hT0⟩
      have hm : T0 ∈ P.filter (fun T => a ∈ T) := by
        rw [hT0]
        exact Finset.mem_singleton_self T0
      rw [Finset.mem_filter] at hm
      refine ⟨T0, hm, fun T hT => ?_⟩
      have hT' : T ∈ P.filter (fun T => a ∈ T) := Finset.mem_filter.mpr hT
      rw [hT0, Finset.mem_singleton] at hT'
      exact hT'
    · rintro ⟨T0, h0, huniq⟩
      refine ⟨T0, ?_⟩
      ext T
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hT => huniq T hT, fun hT => hT ▸ h0⟩
  have fwd : ∀ P : Finset (Finset α), PartitionOK S g z D P →
      BinaryOK S g z D (fun T => decide (T ∈ P)) := by
    rintro P ⟨h1, h2, h3, h4⟩
    have hPc := hsub P h1
    refine ⟨fun T hT => hPc (of_decide_eq_true hT), fun a ha => ?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      rw [← Finset.card_filter]
      have heq : (columns S).filter (fun T => T ∈ P ∧ a ∈ T) = P.filter (fun T => a ∈ T) := by
        ext T
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hPc h.1, h⟩⟩
      rw [heq]
      exact (hone P a).mpr (h2 a ha)
    · simp only [decide_eq_true_eq]
      rw [← Finset.card_filter, hfil P hPc]
      exact h3
    · rw [hsumP z P hPc]
      exact h4
  have bwd : ∀ x : Finset α → Bool, BinaryOK S g z D x →
      PartitionOK S g z D ((columns S).filter (fun T => x T = true)) := by
    rintro x ⟨k1, k2, k3, k4⟩
    refine ⟨fun T hT => (hmemcols T).mp (Finset.mem_filter.mp hT).1, fun a ha => ?_, ?_, ?_⟩
    · have k := k2 a ha
      rw [← Finset.card_filter] at k
      have heq : (columns S).filter (fun T => x T = true ∧ a ∈ T) =
          ((columns S).filter (fun T => x T = true)).filter (fun T => a ∈ T) := by
        rw [Finset.filter_filter]
      rw [heq] at k
      exact (hone _ a).mp k
    · rw [Finset.card_filter]
      exact k3
    · rw [Finset.sum_filter]
      exact k4
  refine ⟨{ toFun := fun P => ⟨fun T => decide (T ∈ P.val), fwd P.val P.property⟩,
            invFun := fun x => ⟨(columns S).filter (fun T => x.val T = true), bwd x.val x.property⟩,
            left_inv := fun P => Subtype.ext (by
              show (columns S).filter (fun T => decide (T ∈ P.val) = true) = P.val
              simp only [decide_eq_true_eq]
              exact hfil P.val (hsub P.val P.property.1)),
            right_inv := fun x => Subtype.ext (funext fun T => by
              show decide (T ∈ (columns S).filter (fun T => x.val T = true)) = x.val T
              rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨x.property.1 T h, h⟩⟩) },
    fun P => ⟨fun _ => decide_eq_true_iff, hsumP z P.val (hsub P.val P.property.1),
      hsumP u P.val (hsub P.val P.property.1)⟩⟩
