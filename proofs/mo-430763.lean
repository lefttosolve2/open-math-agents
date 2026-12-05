import OMAStatements.S_mo_430763

/-!
In the length-graded submonoid of ℕ × ℤ/6, the degree-one elements a and b
with residues 1 and 0 satisfy a⁶ = b⁶. Therefore
q = a² - ab + b² annihilates the nonzero p = a⁴ + a³b - ab³ - b⁴.
The augmentation of q is 1, so multiplication by 1 - q puts p in every
power of the augmentation ideal.
-/

section

private def gradedMonoid : AddSubmonoid (ℕ × ZMod 6) where
  carrier := {x | x.1 = 0 → x.2 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy h
    change x.1 + y.1 = 0 at h
    change x.2 + y.2 = 0
    rw [hx (by omega), hy (by omega), add_zero]

private abbrev CounterexampleMonoid := Multiplicative gradedMonoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  let M := CounterexampleMonoid
  let length (x : M) : ℕ := x.toAdd.val.1
  have hlength (x : M) (hx : length x = 0) : x = 1 := by
    change x.toAdd = (1 : M).toAdd
    apply Subtype.ext
    exact Prod.ext hx (x.toAdd.property hx)
  let a : M := Multiplicative.ofAdd ⟨(1, 1), by intro hz; cases hz⟩
  let b : M := Multiplicative.ofAdd ⟨(1, 0), by intro hz; cases hz⟩
  let A : MonoidAlgebra ℤ M := MonoidAlgebra.single a 1
  let B : MonoidAlgebra ℤ M := MonoidAlgebra.single b 1
  have hab : a ^ 6 = b ^ 6 := by decide
  have hAB : A ^ 6 = B ^ 6 := by
    simp [A, B, MonoidAlgebra.single_pow, hab]
  let q := A ^ 2 - A * B + B ^ 2
  let p := A ^ 4 + A ^ 3 * B - A * B ^ 3 - B ^ 4
  have hqp : q * p = 0 := by
    calc
      q * p = A ^ 6 - B ^ 6 := by dsimp [q, p]; ring
      _ = 0 := sub_eq_zero.mpr hAB
  have hfix : (1 - q) * p = p := by rw [sub_mul, one_mul, hqp, sub_zero]
  have hI : 1 - q ∈ OMA.S_mo_430763.augIdeal M := by
    change MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (1 - q) = 0
    simp [q, A, B, MonoidAlgebra.lift_single]
  have hpowers (n : ℕ) : p ∈ OMA.S_mo_430763.idealPow (OMA.S_mo_430763.augIdeal M) n := by
    induction n with
    | zero => exact AddSubgroup.mem_top p
    | succ n ih =>
      apply AddSubgroup.subset_closure
      exact ⟨1 - q, hI, p, ih, hfix.symm⟩
  have h1 : a ^ 3 * b ≠ a ^ 4 := by decide
  have h2 : a * b ^ 3 ≠ a ^ 4 := by decide
  have h3 : b ^ 4 ≠ a ^ 4 := by decide
  have hcoeff : p.coeff (a ^ 4) = 1 := by
    simp only [p, A, B, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, one_pow, one_mul,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [h1, h2, h3]
  have hp := h M length rfl (fun _ _ => rfl) hlength p (fun n _ => hpowers n)
  rw [hp] at hcoeff
  exact zero_ne_one hcoeff

end
