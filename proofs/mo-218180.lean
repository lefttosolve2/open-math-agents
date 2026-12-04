import OMAStatements.S_mo_218180
import Mathlib

namespace OMA.P_mo_218180

open OMA.S_mo_218180

lemma run_of_not_mem {V : Type} [DecidableEq V] (t : QueryTree V) (h : V)
    (hh : h ∉ t.misses.1) : t.run h = t.misses.2 := by
  induction t with
  | answer a => rfl
  | query q hit miss ih_hit ih_miss =>
    simp only [QueryTree.misses, List.mem_cons, not_or] at hh
    have hq : ¬ q = h := fun e => hh.1 e.symm
    simp only [QueryTree.run, QueryTree.misses, if_neg hq]
    exact ih_miss hh.2

lemma objective_vertex_ne {n : ℕ} (v w : Fin n → Bool) (hne : w ≠ v) :
    objective v (vertex w) = 2 := by
  unfold objective
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
    cases w i <;> cases v i <;> simp <;> norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 := norm_le_pi_norm (vertex w - vertex v) i
    have h2 : ‖(vertex w - vertex v) i‖ = 2 := by
      simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
      cases hw : w i <;> cases hv : v i <;> simp_all <;> norm_num
    linarith

lemma card_bound {n : ℕ} (t : QueryTree (Fin n → Bool)) (ht : ∀ v, t.run v = v) :
    2 ^ n - 1 ≤ t.misses.1.length := by
  have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆
      insert t.misses.2 t.misses.1.toFinset := by
    intro v _
    by_cases hv : v ∈ t.misses.1
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
    · have h := run_of_not_mem t v hv
      rw [ht v] at h
      rw [h]
      exact Finset.mem_insert_self _ _
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
  have h3 := List.toFinset_card_le t.misses.1
  rw [Finset.card_univ, hcard] at h1
  omega

end OMA.P_mo_218180

open OMA.S_mo_218180 OMA.P_mo_218180

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
  · have h := convexOn_univ_dist (vertex v)
    simp only [dist_eq_norm] at h
    exact h
  · intro w
    by_cases hwv : w = v
    · subst hwv
      simp [objective]
    · rw [if_neg hwv]
      exact objective_vertex_ne v w hwv
  · intro t ht
    exact card_bound t ht
