import OMAStatements.S_mo_42850
import Mathlib

namespace OMA.P_mo_42850

open OMA.S_mo_42850

noncomputable def e : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

lemma e_ne : e ≠ 0 := by
  intro h
  have := congrArg (fun v : Plane => v 0) h
  simp [e] at this

lemma fits_const (c : Plane) (hc : c = 0 ∨ c = e) :
    fits (n := 1) (fun _ => 0) (fun _ => e) (fun _ => c) := by
  intro i
  rcases hc with rfl | rfl
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma minimax_const (c : Plane) (hc : c = 0 ∨ c = e) :
    minimax (n := 1) (fun _ => 0) (fun _ => e) ((fun _ => c), 0) := by
  refine ⟨⟨fits_const c hc, fun i => by simp [edgeLength]⟩, fun p t hb => ?_⟩
  exact le_trans dist_nonneg (hb.2 0)

end OMA.P_mo_42850

open OMA.S_mo_42850 OMA.P_mo_42850 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  have hiff := h 1 one_pos (fun _ => 0) (fun _ => e) (by
    intro i h0 hl
    exfalso
    fin_cases i
    · exact h0 rfl
    · exact hl rfl)
  have rhs : ∃ p t, critical (n := 1) (fun _ => 0) (fun _ => e) p t := by
    refine ⟨fun _ => 0, 0, fits_const 0 (Or.inl rfl), fun i => by simp [edgeLength], ?_⟩
    intro other hb i
    exact le_antisymm (hb.2 i) dist_nonneg
  obtain ⟨q, _, huniq⟩ := hiff.2 rhs
  have h1 := huniq _ (minimax_const 0 (Or.inl rfl))
  have h2 := huniq _ (minimax_const e (Or.inr rfl))
  have h3 := h1.trans h2.symm
  have h4 := congrArg (fun r : (Fin 2 → Plane) × ℝ => r.1 0) h3
  exact e_ne h4.symm
