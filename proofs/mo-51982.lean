import OMAStatements.S_mo_51982
import Mathlib

/-!
Induction on `n`, generalising over `x`. For `n = 0` the target is `⊤ • ⊤ = ⊤`. For the step,
`m ^ (n + 2) = m ^ (n + 1) * m`, so it suffices to treat products `a * b` (and sums): by the
Leibniz rule `D (a * b) = a • D b + b • D a`, the first term lies in `m ^ (n + 1) • ⊤` and the
second in `m • (m ^ n • ⊤) = m ^ (n + 1) • ⊤` by the induction hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ (Submodule.smul_mem_smul ha Submodule.mem_top) ?_
      have h := Submodule.smul_mem_smul hb (ih a ha)
      rwa [← Submodule.mul_smul, ← pow_succ'] at h
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
