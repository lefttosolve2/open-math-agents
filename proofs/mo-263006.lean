import OMAStatements.S_mo_263006
import Mathlib

/-!
The statement is false: take the identity automorphism. A block relation for the identity
reads b i = cos a • b i + sin a • b j, and reading the i-th coordinate in the basis b gives
cos a = 1, so each angle is an integer multiple of 2π. Their sum cannot be π.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro h
  obtain ⟨b, p, q, r, -, -, -, -, -, -, -, hsum, -, hp, hq, hr⟩ :=
    h (LinearEquiv.refl ℝ OMA.S_mo_263006.Oct) ⟨rfl, fun _ _ => rfl⟩
  have key : ∀ (a : ℝ) (i j : Fin 8), i ≠ j →
      OMA.S_mo_263006.block (LinearEquiv.refl ℝ OMA.S_mo_263006.Oct) a (b i) (b j) →
      ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = a := by
    intro a i j hij hb
    have h1 : b.repr (b i) i = b.repr (Real.cos a • b i + Real.sin a • b j) i :=
      congrArg (fun v => b.repr v i) hb.1
    rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, smul_eq_mul, smul_eq_mul] at h1
    have hc : Real.cos a = 1 := by linarith
    exact (Real.cos_eq_one_iff a).mp hc
  obtain ⟨n1, rfl⟩ := key p 2 3 (by decide) hp
  obtain ⟨n2, rfl⟩ := key q 4 5 (by decide) hq
  obtain ⟨n3, rfl⟩ := key r 6 7 (by decide) hr
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : (((n1 + n2 + n3) * 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    apply mul_right_cancel₀ hpi
    linear_combination hsum
  have h3 : (n1 + n2 + n3) * 2 = (1 : ℤ) := by exact_mod_cast h2
  omega
