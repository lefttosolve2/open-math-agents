import OMAStatements.S_mo_464445

-- Problem: even and odd spanning subgraphs under symmetric difference (MathOverflow 464445)
-- Upstream: formal-conjectures statements/mo-464445.lean (declaration OMA.S_mo_464445.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- deg (A △ B) v + 2 deg (A ∩ B) v = deg A v + deg B v, so degrees add mod 2; F ↦ O △ F is an
-- involution.

namespace OMA.P464445

open OMA.S_mo_464445

variable {V : Type} [DecidableEq V]

theorem card_symm (X Y : Finset (Sym2 V)) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 : symmDiff X Y = (X \ Y) ∪ (Y \ X) := Finset.symmDiff_def X Y
  have hd : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  rw [h1, Finset.card_union_of_disjoint hd]
  have a := Finset.card_sdiff_add_card_inter X Y
  have b := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at b
  omega

theorem deg_symm (A B : Finset (Sym2 V)) (v : V) :
    deg (symmDiff A B) v + 2 * deg (A ∩ B) v = deg A v + deg B v := by
  unfold deg
  have e1 : (symmDiff A B).filter (fun e => v ∈ e) =
      symmDiff (A.filter (fun e => v ∈ e)) (B.filter (fun e => v ∈ e)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [e1, Finset.filter_inter_distrib]
  exact card_symm _ _

theorem sub_symm {S A B : Finset (Sym2 V)} (hA : A ⊆ S) (hB : B ⊆ S) : symmDiff A B ⊆ S := by
  intro e he
  rcases Finset.mem_symmDiff.1 he with h | h
  · exact hA h.1
  · exact hB h.1

end OMA.P464445

theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  have par := fun (A B : Finset (Sym2 V)) (v : V) => OMA.P464445.deg_symm A B v
  refine ⟨⟨Finset.empty_subset _, fun v => ?_⟩, ?_, ?_⟩
  · simp [OMA.S_mo_464445.deg]
  · rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨OMA.P464445.sub_symm hA hB, fun v => ?_⟩
    have := par A B v
    have a := Nat.even_iff.1 (hA' v)
    have b := Nat.even_iff.1 (hB' v)
    rw [Nat.even_iff]
    omega
  · rintro O ⟨hO, hO'⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro F ⟨hF, hF'⟩
      refine ⟨OMA.P464445.sub_symm hO hF, fun v => ?_⟩
      show Odd (OMA.S_mo_464445.deg (symmDiff O F) v)
      have := par O F v
      have a := Nat.odd_iff.1 (hO' v)
      have b := Nat.even_iff.1 (hF' v)
      rw [Nat.odd_iff]
      omega
    · intro F1 _ F2 _ h
      have := congrArg (fun X => symmDiff O X) h
      simpa only [symmDiff_symmDiff_cancel_left] using this
    · rintro H ⟨hH, hH'⟩
      refine ⟨symmDiff O H, ⟨OMA.P464445.sub_symm hO hH, fun v => ?_⟩,
        symmDiff_symmDiff_cancel_left O H⟩
      have := par O H v
      have a := Nat.odd_iff.1 (hO' v)
      have b := Nat.odd_iff.1 (hH' v)
      rw [Nat.even_iff]
      omega
