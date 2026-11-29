import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

/-!
A compatible two-division tower forces an infinite two-primary subgroup and imposes
a divisibility condition on every torsion layer. We use these obstructions in the
low and high analytic rank cases, respectively.

Credit: @samuelkahessay
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

/-- Modularity supplies a weight-two cusp form with the elliptic Dirichlet coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The low analytic rank finiteness input from Gross–Zagier and Kolyvagin. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    Finite {a : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • a = 0}

/-- At a central zero of order at least two, some torsion layer has cardinality
indivisible by its defining power of two. This is the open arithmetic input. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∃ n : ℕ, ¬ 2 ^ (n + 1) ∣ Nat.card {a : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • a = 0}

/-- Each division step in a tower starting at a point of order two doubles the order. -/
theorem tower_order {A : Type*} [AddCommGroup A] (x : ℕ → A) (hne : x 0 ≠ 0)
    (htwo : 2 • x 0 = 0) (hstep : ∀ n, 2 • x (n + 1) = x n) (n : ℕ) :
    addOrderOf (x n) = 2 ^ (n + 1) := by
  have hbase : ∀ k : ℕ, (2 ^ k : ℕ) • x k = x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rwa [pow_succ, mul_smul, hstep]
  apply addOrderOf_eq_prime_pow
  · rwa [hbase]
  · rwa [pow_succ', mul_smul, hbase]

/-- Distinct orders embed the tower indices in the two-primary torsion. -/
theorem infinite_primary_of_tower_order {A : Type*} [AddCommGroup A] (x : ℕ → A)
    (ho : ∀ n, addOrderOf (x n) = 2 ^ (n + 1)) :
    Infinite {a : A // ∃ k : ℕ, (2 ^ k : ℕ) • a = 0} := by
  let lift (n : ℕ) : {a : A // ∃ k : ℕ, (2 ^ k : ℕ) • a = 0} :=
    ⟨x n, n + 1, ho n ▸ addOrderOf_nsmul_eq_zero (x n)⟩
  apply Infinite.of_injective lift
  intro m n h
  have heq : addOrderOf (x m) = addOrderOf (x n) :=
    congrArg addOrderOf (congrArg Subtype.val h)
  rw [ho, ho] at heq
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < 2) heq)

/-- Lagrange's theorem in the kernel of multiplication by the order of an element.
For an infinite kernel the divisibility still holds, since its natural cardinality is zero. -/
theorem order_dvd_layer_card {A : Type*} [AddCommGroup A] (a : A) {d : ℕ}
    (hd : addOrderOf a = d) : d ∣ Nat.card {b : A // d • b = 0} := by
  let K := (nsmulAddMonoidHom (α := A) d).ker
  have ha : a ∈ K := by
    change d • a = 0
    rw [← hd, addOrderOf_nsmul_eq_zero]
  calc
    d = addOrderOf a := hd.symm
    _ ∣ Nat.card K := K.addOrderOf_dvd_natCard ha

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  intro h1 h2 h3 E hE
  obtain ⟨N, hN, f, hc⟩ := h1 E
  have : NeZero N := ⟨hN.ne'⟩
  rintro ⟨x, hne, htwo, hstep⟩
  have ho := tower_order x hne htwo hstep
  by_cases hlow : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0
  · exact (not_finite_iff_infinite.mpr (infinite_primary_of_tower_order x ho)) (h2 E N f hc hlow)
  · push Not at hlow
    obtain ⟨n, hn⟩ := h3 E N f hc hlow.1 hlow.2
    exact hn (order_dvd_layer_card (x n) (ho n))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1
