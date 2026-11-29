import OMAStatements.S_mo_218459
import Mathlib

open OMA.S_mo_218459

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  intro Pprev Pn P Aprev An A F _ _ _ _ _ _ _ i q δprev δn δ φ ιprev ιn πprev πn
    _ _ hq_surj hδn_bij hδprev hδn hcomplex hprev _ _ hιprev_πn
  have hc : ∀ p, φ (δ p) = 0 := fun p => by
    have := congrArg (fun f => f p) hcomplex
    simpa using this
  intro a
  constructor
  · intro ha
    obtain ⟨pn, hpn⟩ := hδn_bij.2 (πn a)
    obtain ⟨p, rfl⟩ := hq_surj pn
    have h0 : πn (δ p) = δn (q p) := by
      have := congrArg (fun f => f p) hδn
      simpa using this
    have h1 : πn (a - δ p) = 0 := by
      rw [map_sub, h0, hpn, sub_self]
    obtain ⟨a', ha'⟩ := (hιprev_πn (a - δ p)).1 h1
    have h2 : (φ.comp ιprev) a' = 0 := by
      rw [AddMonoidHom.comp_apply, ha', map_sub, ha, hc, sub_self]
    obtain ⟨p', hp'⟩ := (hprev a').1 h2
    refine ⟨p + i p', ?_⟩
    have h3 : δ (i p') = ιprev (δprev p') := by
      have := congrArg (fun f => f p') hδprev
      simpa using this
    rw [map_add, h3, hp', ha']
    abel
  · rintro ⟨p, rfl⟩
    exact hc p
