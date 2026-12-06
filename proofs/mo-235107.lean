import OMAStatements.S_mo_235107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n hn hnil
  apply hinj
  rw [h0]
  funext p
  set f := germ u p
  set e := line p
  set r := e (f (e.symm 1))
  have h1 : ∀ m, e (f m) = e m * r := by
    intro m
    have : m = (e m) • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [this]
    rw [map_smul, map_smul, smul_eq_mul]
  have hk : ∀ k m, e ((f ^ k) m) = e m * r ^ k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h1, pow_succ, mul_assoc, mul_comm r]
  have hr : r ^ n = 0 := by
    have := hk n (e.symm 1)
    rw [hnil p] at this
    simpa using this.symm
  have hr0 : r = 0 := IsNilpotent.eq_zero ⟨n, hr⟩
  ext m
  have := h1 m
  rw [hr0, mul_zero] at this
  simpa using this
