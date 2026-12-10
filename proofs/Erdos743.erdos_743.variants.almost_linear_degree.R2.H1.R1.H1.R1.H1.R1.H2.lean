import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R1 (refuted)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Filter Finset SimpleGraph
open scoped Classical

namespace OMA.AuxStep

theorem card_bound (s t : Finset (Fin 1)) :
    |(t.card:ℝ) - 2 ^ s.card * (1:ℕ)| ≤ 2 * (2 ^ s.card * (1:ℕ)) := by
  have hc : s.card ≤ 1 := by simpa using Finset.card_le_univ s
  have ht : t.card ≤ 1 := by simpa using Finset.card_le_univ t
  have hb : (t.card:ℝ) ≤ 1 := by exact_mod_cast ht
  have hn : 0 ≤ (t.card:ℝ) := by positivity
  interval_cases s.card <;> norm_num <;> apply abs_le.mpr <;> constructor <;> linarith

end OMA.AuxStep

theorem OMA.disproof : ¬ (OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1.H2) := by
  classical
  intro h
  let S := Set.Icc (2:ℕ) 1
  have he (k : S) : False := by
    have hk := k.property
    change 2 ≤ k.val ∧ k.val ≤ 1 at hk
    omega
  let : IsEmpty S := ⟨he⟩
  let C : (k:S) → Set (Fin k) := fun k => (he k).elim
  let par : (k:S) → {v : Fin k // v ∉ C k} → C k := fun k => (he k).elim
  let f : (k:S) → C k ↪ Fin 1 := fun k => (he k).elim
  specialize h 1 (by norm_num) (by norm_num) 2 1 1 (fun _ => ⊥) C par f
  dsimp only at h
  obtain ⟨D, b, M, hasym, _, _, hM, _, _, _, hdeg, _⟩ := h
    (by intro u; simp [S])
    (by intro s _; exact OMA.AuxStep.card_bound s _)
    (by intro u k; exact (he k).elim)
    (by intro u k; exact (he k).elim)
    (by intro u y huy; exact (huy (Subsingleton.elim u y)).elim)
    (by intro k; exact (he k).elim)
  have hd : D 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hm
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    exact hasym 0 0 hm hm
  have hh := hdeg 0
  rw [hd] at hh
  norm_num at hh
  have hb : 2 ≤ (b + 2 * M : ℕ) := by omega
  have hb' : (2:ℝ) ≤ (↑(b + 2 * M) : ℝ) := by exact_mod_cast hb
  push_cast at hb'
  linarith only [hh, hb']
