import OMAStatements.S_mo_282701
import Mathlib

/-!
At a critical point the derivative is not injective, so every composite with a row selection is a
non-injective endomorphism and its determinant (the minor) vanishes. Hence the map G of chosen minors
is zero on the whole critical set. At a critical point x, G has an invertible derivative, so G does
not take the value 0 on a punctured neighbourhood of x: x is isolated in the critical set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F _ _ _ hcrit
  have hzero : ∀ y ∈ OMA.S_mo_282701.critical n m U F, ∀ rows : Fin n ↪ Fin m,
      OMA.S_mo_282701.minor F rows y = 0 := by
    intro y hy rows
    have hy' : y ∈ U ∧ ¬ Function.Injective (fderiv ℂ F y) := hy
    rw [OMA.S_mo_282701.minor, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hk
    apply hy'.2
    have hinj := LinearMap.ker_eq_bot.1 hk
    rw [LinearMap.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  rw [discreteTopology_subtype_iff]
  intro x hx
  obtain ⟨rows, D, hD⟩ := hcrit x hx
  have hev := hD.hasFDerivAt.eventually_ne (c := (0 : OMA.S_mo_282701.CSpace n))
    ⟨_, D.antilipschitz⟩
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hev] with z hz hzc
  exact hz (funext fun i => hzero z hzc (rows i))
