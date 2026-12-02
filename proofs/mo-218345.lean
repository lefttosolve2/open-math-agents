import OMAStatements.S_mo_218345
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_218345.main := by
  intro a b hab x hx hv
  have hc := ((convex_univ : Convex ℝ (univ : Set ℝ)).image_deriv (fun t _ => hx t)).isPreconnected
  have constancy : ∀ t, deriv x t = deriv x 0 := by
    intro t
    by_contra hn
    have tr : ∀ z, deriv x z ∈ deriv x '' (univ : Set ℝ) := fun z => ⟨z, mem_univ _, rfl⟩
    have hm : (a+b)/2 ∈ deriv x '' (univ : Set ℝ) := by
      have h₁ := hv t
      have h₂ := hv 0
      simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
      rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
      · exact (hn (ha.trans hb.symm)).elim
      · exact hc.ordConnected.out (ha ▸ tr t) (hb ▸ tr 0) ⟨by linarith, by linarith⟩
      · exact hc.ordConnected.out (hb ▸ tr 0) (ha ▸ tr t) ⟨by linarith, by linarith⟩
      · exact (hn (ha.trans hb.symm)).elim
    obtain ⟨z, _, hz⟩ := hm
    have h := hv z
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h|h <;> linarith
  exact ⟨fun _ => deriv x 0, continuous_const, fun _ => hv 0, fun t => constancy t⟩
