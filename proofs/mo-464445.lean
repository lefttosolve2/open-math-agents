import OMAStatements.S_mo_464445
import Mathlib

namespace OMA.S_mo_464445.Aux

lemma card_sd_mod {α : Type} [DecidableEq α] (X Y : Finset α) :
    (symmDiff X Y).card % 2 = (X.card + Y.card) % 2 := by
  have h1 : (symmDiff X Y) = (X \ Y) ∪ (Y \ X) := rfl
  have h2 : Disjoint (X \ Y) (Y \ X) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  have h3 := Finset.card_sdiff_add_card_inter X Y
  have h4 := Finset.card_sdiff_add_card_inter Y X
  have h5 : Y ∩ X = X ∩ Y := Finset.inter_comm _ _
  rw [h5] at h4
  rw [h1, Finset.card_union_of_disjoint h2]
  omega

lemma deg_sd {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V) :
    deg (symmDiff A B) v % 2 = (deg A v + deg B v) % 2 := by
  have : (symmDiff A B).filter (fun e => v ∈ e)
      = symmDiff (A.filter (fun e => v ∈ e)) (B.filter (fun e => v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  unfold deg
  rw [this]
  exact card_sd_mod _ _

lemma sd_sub {V : Type} [DecidableEq V] (A B E : Finset (Sym2 V)) (hA : A ⊆ E) (hB : B ⊆ E) :
    symmDiff A B ⊆ E := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rcases hx with h | h
  · exact hA h.1
  · exact hB h.1

end OMA.S_mo_464445.Aux

open OMA.S_mo_464445 OMA.S_mo_464445.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  refine ⟨⟨by simp, fun v => by simp [deg]⟩, ?_, ?_⟩
  · intro A B hA hB
    refine ⟨sd_sub _ _ _ hA.1 hB.1, fun v => ?_⟩
    have h := deg_sd A B v
    have a := hA.2 v
    have b := hB.2 v
    rw [Nat.even_iff] at a b ⊢
    omega
  · intro O hO
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      show IsOddSub G (symmDiff O F)
      refine ⟨sd_sub _ _ _ hO.1 hF.1, fun v => ?_⟩
      have h := deg_sd O F v
      have a := hO.2 v
      have b := hF.2 v
      rw [Nat.even_iff] at b
      rw [Nat.odd_iff] at a ⊢
      omega
    · intro F _ F' _ h
      exact (symmDiff_right_inj).1 h
    · intro G' hG'
      refine ⟨symmDiff O G', ⟨sd_sub _ _ _ hO.1 hG'.1, fun v => ?_⟩, ?_⟩
      · have h := deg_sd O G' v
        have a := hO.2 v
        have b := hG'.2 v
        rw [Nat.odd_iff] at a b
        rw [Nat.even_iff]
        omega
      · exact symmDiff_symmDiff_cancel_left _ _
