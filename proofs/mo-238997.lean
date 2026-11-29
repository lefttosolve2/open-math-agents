import OMAStatements.S_mo_238997
import Mathlib

open OMA.S_mo_238997

open Set

theorem OMA.solution : type_of% @OMA.S_mo_238997.main := by
  intro f g a b c d
  constructor
  · constructor
    · intro H x y u v hx hy hu hv hxy hlen he
      have h₁ : x + (u-x) = u := by ring
      have h₂ : y + (u-x) = v := by linarith
      have bad := H (u-x) (g u-f x) x y hxy hx hy (h₁.symm ▸ hu) (h₂.symm ▸ hv)
      rw [h₁,h₂] at bad
      exact bad (by ring) (by linarith)
    · intro H h k x y hxy hx hy hu hv e₁ e₂
      exact H x y (x+h) (y+h) hx hy hu hv hxy (by ring) (by linarith)
  · intro cf cg df dg hd h k x y hxy hx hy hu hv e₁ e₂
    have ht : x+h < y+h := by linarith
    obtain ⟨s,hs,es⟩ := exists_deriv_eq_slope f hxy
      (cf.mono (Icc_subset_Icc hx.1 hy.2)) (df.mono (Ioo_subset_Ioo hx.1 hy.2))
    obtain ⟨t,ht',et⟩ := exists_deriv_eq_slope g ht
      (cg.mono (Icc_subset_Icc hu.1 hv.2)) (dg.mono (Ioo_subset_Ioo hu.1 hv.2))
    have same : deriv f s = deriv g t := by
      rw [es, et, ← e₁, ← e₂]
      ring
    exact Set.disjoint_left.mp hd
      ⟨s, Ioo_subset_Ioo hx.1 hy.2 hs, rfl⟩
      ⟨t, Ioo_subset_Ioo hu.1 hv.2 ht', same.symm⟩
