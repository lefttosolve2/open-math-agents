import OMAStatements.S_mo_34949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  intro h
  rcases h with ⟨n, f, h01, h12, h02⟩
  have hstep : ∀ {x y : Fin n → Bool},
      OMA.S_mo_34949.HypercubeEdge x y →
      OMA.S_mo_34949.hweight y = OMA.S_mo_34949.hweight x + 1 := by
    intro x y hxy
    rcases hxy with ⟨i, hi, rfl⟩
    unfold OMA.S_mo_34949.hweight
    have hnot : i ∉ Finset.univ.filter (fun j : Fin n => x j = true) := by
      intro hmem
      have hxi : x i = true := (Finset.mem_filter.mp hmem).2
      rw [hi] at hxi
      cases hxi
    have hfilter : (Finset.univ.filter (fun j : Fin n => Function.update x i true j = true)) =
        insert i (Finset.univ.filter (fun j : Fin n => x j = true)) := by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update, h]
    rw [hfilter]
    simp [hnot]
  have e01 : OMA.S_mo_34949.hweight (f 1) = OMA.S_mo_34949.hweight (f 0) + 1 := hstep h01
  have e12 : OMA.S_mo_34949.hweight (f 2) = OMA.S_mo_34949.hweight (f 1) + 1 := hstep h12
  have e02 : OMA.S_mo_34949.hweight (f 2) = OMA.S_mo_34949.hweight (f 0) + 1 := hstep h02
  omega
