import OMAStatements.S_mo_172530

-- Reduction mo-172530.R1 of Kaplansky's unit conjecture and unique products
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_172530_R1

/-- Normal forms `a^x b^y z^c r^odd` for the Fibonacci group H₄, with
`r² = z`. See Dietrich–Lee–Nies–Vinyals, arXiv:2603.22640, Sections 5–6. -/
private structure Fibonacci where
  x : ℤ
  y : ℤ
  c : ℤ
  odd : Bool
  deriving DecidableEq

private def sign (b : Bool) : ℤ := if b then -1 else 1

private def carry (a b : Bool) : ℤ := if a && b then 1 else 0

private def product (u v : Fibonacci) : Fibonacci :=
  ⟨u.x + sign u.odd * v.x, u.y + sign u.odd * v.y,
    u.c + v.c + 2 * u.y * (sign u.odd * v.x) + carry u.odd v.odd,
    Bool.xor u.odd v.odd⟩

private def identity : Fibonacci := ⟨0, 0, 0, false⟩

private def inverse (u : Fibonacci) : Fibonacci :=
  ⟨-(sign u.odd * u.x), -(sign u.odd * u.y),
    -u.c + 2 * u.y * u.x - carry u.odd u.odd, u.odd⟩

local instance : Group Fibonacci where
  mul := product
  one := identity
  inv := inverse
  mul_assoc := by
    intro u v w
    change product (product u v) w = product u (product v w)
    rcases u with ⟨a, b, c, e⟩
    rcases v with ⟨d, f, g, h⟩
    rcases w with ⟨i, j, k, l⟩
    cases e <;> cases h <;> cases l <;>
      simp [product, sign, carry] <;> ring_nf <;> simp
  one_mul := by
    intro u
    change product identity u = u
    rcases u with ⟨a, b, c, e⟩
    cases e <;> simp [product, identity, sign, carry]
  mul_one := by
    intro u
    change product u identity = u
    rcases u with ⟨a, b, c, e⟩
    cases e <;> simp [product, identity, sign, carry]
  inv_mul_cancel := by
    intro u
    change product (inverse u) u = identity
    rcases u with ⟨a, b, c, e⟩
    cases e <;> simp [product, identity, inverse, sign, carry]
    all_goals ring_nf

private theorem mul_eq (u v : Fibonacci) : u * v = product u v := rfl

private theorem one_eq : (1 : Fibonacci) = identity := rfl

private def axis (i : Fin 3) (t : ℤ) : Fibonacci :=
  ⟨if i = 0 then t else 0, if i = 1 then t else 0,
    if i = 2 then t else 0, false⟩

private def axisHom (i : Fin 3) : Multiplicative ℤ →* Fibonacci where
  toFun n := axis i n.toAdd
  map_one' := by simp [axis, one_eq, identity]
  map_mul' u v := by
    fin_cases i <;> simp [axis, mul_eq, product, sign, carry]

private theorem axis_zpow (i : Fin 3) (n : ℤ) : (axis i 1) ^ n = axis i n := by
  change axisHom i (Multiplicative.ofAdd 1) ^ n = axisHom i (Multiplicative.ofAdd n)
  rw [← map_zpow]
  congr 1
  simp [← ofAdd_zsmul]

private def turn : Fibonacci := ⟨0, 0, 0, true⟩

private theorem fg : Group.FG Fibonacci := by
  let S : Set Fibonacci := {axis 0 1, axis 1 1, axis 2 1, turn}
  refine Group.fg_iff.mpr ⟨S, top_unique ?_, by simp [S]⟩
  rintro ⟨a, b, c, e⟩ _
  have ha : axis 0 a ∈ Subgroup.closure S := by
    rw [← axis_zpow]
    exact (Subgroup.closure S).zpow_mem (Subgroup.subset_closure (by simp [S])) a
  have hb : axis 1 b ∈ Subgroup.closure S := by
    rw [← axis_zpow]
    exact (Subgroup.closure S).zpow_mem (Subgroup.subset_closure (by simp [S])) b
  have hc : axis 2 c ∈ Subgroup.closure S := by
    rw [← axis_zpow]
    exact (Subgroup.closure S).zpow_mem (Subgroup.subset_closure (by simp [S])) c
  have he : turn ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have habc := (Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem ha hb) hc
  cases e
  · simpa [axis, mul_eq, product, sign, carry] using habc
  · simpa [axis, turn, mul_eq, product, sign, carry] using
      (Subgroup.closure S).mul_mem habc he

private theorem pow_even (u : Fibonacci) (hu : u.odd = false) (n : ℕ) :
    (u ^ n).odd = false ∧ (u ^ n).x = (n : ℤ) * u.x ∧ (u ^ n).y = (n : ℤ) * u.y := by
  induction n with
  | zero => simp [one_eq, identity]
  | succ n ih =>
    simp [pow_succ, mul_eq, product, sign, hu, ih.1, ih.2.1, ih.2.2, Nat.cast_succ]
    ring_nf
    simp

private theorem no_torsion_even (u : Fibonacci) (hu : u.odd = false) {n : ℕ}
    (hn : 0 < n) (hp : u ^ n = 1) : u = 1 := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hcoords := pow_even u hu n
  rw [hp, one_eq] at hcoords
  have hx : u.x = 0 := (mul_eq_zero.mp hcoords.2.1.symm).resolve_left hn'
  have hy : u.y = 0 := (mul_eq_zero.mp hcoords.2.2.symm).resolve_left hn'
  have hc : u = axis 2 u.c := by cases u; simp_all [axis]
  rw [hc, ← axis_zpow] at hp
  rw [← zpow_natCast, ← zpow_mul, axis_zpow, one_eq] at hp
  have hz : u.c * (n : ℤ) = 0 := congrArg Fibonacci.c hp
  have : u.c = 0 := (mul_eq_zero.mp hz).resolve_right hn'
  rw [hc, this]
  rfl

private theorem no_torsion (u : Fibonacci) (n : ℕ) (hn : 0 < n) (hp : u ^ n = 1) :
    u = 1 := by
  cases h : u.odd
  · exact no_torsion_even u h hn hp
  · have hs : (u * u) ^ n = 1 := by
      rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
    have he : (u * u).odd = false := by simp [mul_eq, product, h]
    have hz := congrArg Fibonacci.c (no_torsion_even (u * u) he hn hs)
    simp [mul_eq, product, sign, carry, h, one_eq, identity] at hz
    have ho : 2 * (u.c - u.y * u.x) + 1 = 0 := by
      ring_nf at hz ⊢
      exact hz
    omega

/-- Reproduce the nonunique-product certificate for this group (Proposition 7.1). -/
def H1 : Prop := ¬ UniqueProds Fibonacci

/-- The remaining unit problem for the complex group ring of this fixed group. -/
def H2 : Prop := ∀ u : (MonoidAlgebra ℂ Fibonacci)ˣ,
  ∃ (c : ℂ) (g : Fibonacci), c ≠ 0 ∧ u.val = MonoidAlgebra.single g c

theorem main : H1 → H2 → type_of% @OMA.S_mo_172530.main := by
  intro hProduct hUnits
  exact ⟨Fibonacci, inferInstance, fg, no_torsion, hProduct, hUnits⟩

end OMA.R_mo_172530_R1
