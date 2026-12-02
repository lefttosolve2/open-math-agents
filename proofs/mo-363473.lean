import OMAStatements.S_mo_363473
import Mathlib

open OMA.S_mo_363473

theorem OMA.solution : type_of% @OMA.S_mo_363473.main := by
  intro B A T _ _ _ c hd
  have h := c.proof_mp c.falseCode c.indexVar
  rw [c.proof_exfalso, top_inf_eq, c.closed_false] at h
  have hc := (c.quantify _ _).1 (h.trans (le_sup_left (b := c.hasProof (c.negCode c.indexVar))))
  have hz : c.box ⊥ = ⊥ := by
    unfold D at hd
    have he := congrArg (fun x : B => xᶜ) hd
    simp only [compl_compl, compl_top] at he
    rw [he] at hc
    exact le_bot_iff.mp hc
  obtain ⟨g, hg⟩ := c.goedel_fixed_point
  have mono {p q : B} (hp : p ≤ q) : c.box p ≤ c.box q := by
    have ht : p ⇨ q = ⊤ := himp_eq_top_iff.mpr hp
    have hm := c.distribute p q
    rw [c.necessitate ht, top_le_iff, himp_eq_top_iff] at hm
    exact hm
  have hneg : g ≤ c.box g ⇨ ⊥ := by simp [himp_eq, hg.symm]
  have hm := (mono hneg).trans (c.distribute (c.box g) ⊥)
  have hz' : c.box g ≤ c.box ⊥ := by
    have hh := (le_himp_iff.mp hm)
    exact (le_inf le_rfl (c.introspect g)).trans hh
  rw [hz] at hz'
  have hgb := le_bot_iff.mp hz'
  have hgt : g = ⊤ := by rw [hg, hgb, compl_bot]
  exact top_ne_bot ((c.necessitate hgt).symm.trans hgb)
