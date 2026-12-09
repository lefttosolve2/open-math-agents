import OMAStatements.S_mo_155460

/-!
# Disproof of MO 155460

We refute both questions of MathOverflow 155460 using the 2-dimensional algebraic torus
`G = Res_{E/F}(𝔾_m)` over the non-archimedean local field `F = ℚ_[3]` (`q = 3`) and its
unramified quadratic extension `E = ℚ_3(i)`.

Its coordinate Hopf algebra `H3` is the fixed `ℚ_[3]`-subalgebra of `E[ℤ²]` under the Galois
involution `τ` swapping the two coordinates and conjugating coefficients, giving
`E ⊗[ℚ_[3]] H3 ≃ₐ[E] E[ℤ²]`, character lattice `Ψ(G) = ⟨normCharH3⟩ ≅ ℤ` (`r = 1`), and
topological group of `ℚ_[3]`-points `G(ℚ_[3]) ≃ₜ Eˣ` with `normCharH3(z) = z.re^2 + z.im^2`.
- Question 1 fails because `-1` is a nonsquare in `ZMod 3`, so `v_3(x^2 + y^2)` is always even;
  hence the pairing `β` takes only even integer values and never hits `1`.
- Question 2 fails because the smooth order-4 quasi-character `chiE3 : Eˣ →* ℂˣ` (trivial on the
  open compact subgroup `K0 = { z : Eˣ | ‖z.re - 1‖ < 1 ∧ ‖z.im‖ < 1 }`) satisfies
  `chiE3(i) = -1` while `normCharH3(i) = 1`.
-/

open scoped TensorProduct
open OMA.S_mo_155460

private local instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Q3 := ℚ_[3]
private abbrev Z3 := ℤ_[3]

private noncomputable def v3 (u : Q3ˣ) : ℤ := (u : Q3).valuation

private lemma v3_mul (u w : Q3ˣ) : v3 (u * w) = v3 u + v3 w :=
  Padic.valuation_mul u.ne_zero w.ne_zero

private lemma v3_zpow (u : Q3ˣ) (a : ℤ) : v3 (u ^ a) = a * v3 u := by
  induction a using Int.induction_on with
  | zero =>
    simp [v3]
  | succ m ih =>
    rw [zpow_add, zpow_one, v3_mul, ih]
    ring
  | pred m ih =>
    have hinv : v3 u⁻¹ = -v3 u := by
      have h0 : v3 (u * u⁻¹) = 0 := by simp [v3]
      rw [v3_mul] at h0; omega
    rw [zpow_sub, zpow_one, v3_mul, ih, hinv]
    ring

private lemma z3_sq_add_sq_mod3 (u w : Z3) :
    PadicInt.toZMod (u ^ 2 + w ^ 2) = 0 →
      PadicInt.toZMod u = 0 ∧ PadicInt.toZMod w = 0 := by
  intro h
  have h' : (PadicInt.toZMod u) ^ 2 + (PadicInt.toZMod w) ^ 2 = 0 := by
    simpa [map_add, map_pow] using h
  generalize PadicInt.toZMod u = a at h' ⊢
  generalize PadicInt.toZMod w = b at h' ⊢
  revert a b h'
  decide

private lemma padic_norm_sq_add_sq_of_max_eq_one {x y : Q3}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hmax : ‖x‖ = 1 ∨ ‖y‖ = 1) :
    ‖x ^ 2 + y ^ 2‖ = 1 := by
  let u : Z3 := ⟨x, hx⟩
  let w : Z3 := ⟨y, hy⟩
  have hne : PadicInt.toZMod (u ^ 2 + w ^ 2) ≠ 0 := by
    intro hz
    obtain ⟨hu, hw⟩ := z3_sq_add_sq_mod3 u w hz
    rcases hmax with hx1 | hy1
    · have hmem : u ∈ IsLocalRing.maximalIdeal Z3 := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hu
      have hlt : ‖(u : Q3)‖ < 1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
        exact lt_of_le_of_ne u.2 hmem
      linarith
    · have hmem : w ∈ IsLocalRing.maximalIdeal Z3 := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hw
      have hlt : ‖(w : Q3)‖ < 1 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
        exact lt_of_le_of_ne w.2 hmem
      linarith
  have hunit : IsUnit (u ^ 2 + w ^ 2) := by
    by_contra hnu
    have hmem : u ^ 2 + w ^ 2 ∈ IsLocalRing.maximalIdeal Z3 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
    exact hne hmem
  have h1 : ‖u ^ 2 + w ^ 2‖ = 1 := (PadicInt.isUnit_iff).mp hunit
  have hcoe : ((u ^ 2 + w ^ 2 : Z3) : Q3) = x ^ 2 + y ^ 2 := rfl
  rw [← hcoe]
  exact h1

private lemma q3_sq_add_sq_ne_zero {x y : Q3} (h : x ≠ 0 ∨ y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · have hy0 : y ≠ 0 := by
      intro hy; rw [hy, norm_zero] at hxy
      have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm hxy (norm_nonneg x))
      exact h.elim (fun h' => h' hx0) (fun h' => h' hy)
    have hdiv : ‖(x / y) ^ 2 + (1 : Q3) ^ 2‖ = 1 := by
      apply padic_norm_sq_add_sq_of_max_eq_one
      · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy0)).mpr hxy
      · simp
      · right; simp
    intro h0
    have : (x / y) ^ 2 + (1 : Q3) ^ 2 = 0 := by
      field_simp [hy0]
      simpa using h0
    rw [this, norm_zero] at hdiv
    norm_num at hdiv
  · have hx0 : x ≠ 0 := by
      intro hx; rw [hx, norm_zero] at hyx
      have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hyx (norm_nonneg y))
      exact h.elim (fun h' => h' hx) (fun h' => h' hy0)
    have hdiv : ‖(1 : Q3) ^ 2 + (y / x) ^ 2‖ = 1 := by
      apply padic_norm_sq_add_sq_of_max_eq_one
      · simp
      · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hx0)).mpr hyx
      · left; simp
    intro h0
    have : (1 : Q3) ^ 2 + (y / x) ^ 2 = 0 := by
      field_simp [hx0]
      simpa using h0
    rw [this, norm_zero] at hdiv
    norm_num at hdiv

private lemma q3_sq_add_sq_norm (x y : Q3) : ‖x ^ 2 + y ^ 2‖ = max ‖x‖ ‖y‖ ^ 2 := by
  by_cases h : x = 0 ∧ y = 0
  · simp [h.1, h.2]
  · have hor : x ≠ 0 ∨ y ≠ 0 := not_and_or.mp h
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · have hy0 : y ≠ 0 := by
        intro hy; rw [hy, norm_zero] at hxy
        have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm hxy (norm_nonneg x))
        exact hor.elim (fun h' => h' hx0) (fun h' => h' hy)
      rw [max_eq_right hxy]
      have hdiv : ‖(x / y) ^ 2 + (1 : Q3) ^ 2‖ = 1 := by
        apply padic_norm_sq_add_sq_of_max_eq_one
        · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy0)).mpr hxy
        · simp
        · right; simp
      have heq : x ^ 2 + y ^ 2 = y ^ 2 * ((x / y) ^ 2 + 1 ^ 2) := by
        field_simp [hy0]
      rw [heq, norm_mul, norm_pow, hdiv, mul_one]
    · have hx0 : x ≠ 0 := by
        intro hx; rw [hx, norm_zero] at hyx
        have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hyx (norm_nonneg y))
        exact hor.elim (fun h' => h' hx) (fun h' => h' hy0)
      rw [max_eq_left hyx]
      have hdiv : ‖(1 : Q3) ^ 2 + (y / x) ^ 2‖ = 1 := by
        apply padic_norm_sq_add_sq_of_max_eq_one
        · simp
        · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hx0)).mpr hyx
        · left; simp
      have heq : x ^ 2 + y ^ 2 = x ^ 2 * (1 ^ 2 + (y / x) ^ 2) := by
        field_simp [hx0]
      rw [heq, norm_mul, norm_pow, hdiv, mul_one]

private lemma q3_sq_add_sq_valuation_even {x y : Q3} (h : x ≠ 0 ∨ y ≠ 0) :
    Even (x ^ 2 + y ^ 2).valuation := by
  have hne : x ^ 2 + y ^ 2 ≠ 0 := q3_sq_add_sq_ne_zero h
  have hnorm : ‖x ^ 2 + y ^ 2‖ = max ‖x‖ ‖y‖ ^ 2 := q3_sq_add_sq_norm x y
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · have hy0 : y ≠ 0 := by
      intro hy; rw [hy, norm_zero] at hxy
      have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm hxy (norm_nonneg x))
      exact h.elim (fun h' => h' hx0) (fun h' => h' hy)
    rw [max_eq_right hxy] at hnorm
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.norm_eq_zpow_neg_valuation hy0] at hnorm
    norm_cast at hnorm
    have hpow : ((3 : ℝ) ^ (-(x ^ 2 + y ^ 2).valuation)) = ((3 : ℝ) ^ (-(2 * y.valuation))) := by
      rw [hnorm, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    have hval : -(x ^ 2 + y ^ 2).valuation = -(2 * y.valuation) :=
      (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)).mp hpow
    exact ⟨y.valuation, by omega⟩
  · have hx0 : x ≠ 0 := by
      intro hx; rw [hx, norm_zero] at hyx
      have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hyx (norm_nonneg y))
      exact h.elim (fun h' => h' hx) (fun h' => h' hy0)
    rw [max_eq_left hyx] at hnorm
    rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.norm_eq_zpow_neg_valuation hx0] at hnorm
    norm_cast at hnorm
    have hpow : ((3 : ℝ) ^ (-(x ^ 2 + y ^ 2).valuation)) = ((3 : ℝ) ^ (-(2 * x.valuation))) := by
      rw [hnorm, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    have hval : -(x ^ 2 + y ^ 2).valuation = -(2 * x.valuation) :=
      (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)).mp hpow
    exact ⟨x.valuation, by omega⟩

private lemma norm_three_Q3 : ‖(3 : Q3)‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

private lemma isNonArchLocalField_Q3 : IsNonArchLocalField Q3 3 v3 := by
  refine ⟨by norm_num, inferInstance, inferInstance, v3_mul, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Units.mk0 ((3 : Q3) ^ n) (zpow_ne_zero n (by norm_num)), ?_⟩
    change ((3 : Q3) ^ n).valuation = n
    have hnorm : ‖(3 : Q3) ^ n‖ = (3 : ℝ) ^ (-n) := by
      rw [norm_zpow, norm_three_Q3, inv_zpow, zpow_neg]
    rw [Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero n (by norm_num))] at hnorm
    norm_cast at hnorm
    have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)).mp hnorm
    omega
  · intro u
    simpa [v3] using Padic.norm_eq_zpow_neg_valuation u.ne_zero
  · have hcompact : IsCompact (Set.univ : Set Z3) := isCompact_univ
    have himg : (Subtype.val : Z3 → Q3) '' Set.univ = { x : Q3 | ‖x‖ ≤ 1 } := by
      ext x; simp
    rw [← himg]
    exact hcompact.image continuous_subtype_val
  · refine ⟨ZMod 3, inferInstance, inferInstance, by decide,
      fun x => PadicInt.toZMod (⟨x.1, x.2⟩ : Z3),
      ZMod.ringHom_surjective PadicInt.toZMod, ?_⟩
    intro x y
    let ux : Z3 := ⟨x.1, x.2⟩
    let uy : Z3 := ⟨y.1, y.2⟩
    constructor
    · intro h
      have h' : PadicInt.toZMod ux = PadicInt.toZMod uy := h
      have hsub : PadicInt.toZMod (ux - uy) = 0 := by
        rw [map_sub, h', sub_self]
      have hmem : (ux - uy) ∈ IsLocalRing.maximalIdeal Z3 := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hsub
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
      have hle : ‖ux - uy‖ ≤ 1 := (ux - uy).2
      exact lt_of_le_of_ne hle hmem
    · intro hlt
      have hnu : ¬ IsUnit (ux - uy) := by
        rw [PadicInt.isUnit_iff]; exact ne_of_lt hlt
      have hmem : (ux - uy) ∈ IsLocalRing.maximalIdeal Z3 :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
      exact hmem

-- ---- The unramified quadratic extension `E = ℚ_3(i)` ----

private structure E3 where
  re : Q3
  im : Q3

private lemma E3.ext {z w : E3} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

private def E3.equivProd : E3 ≃ Q3 × Q3 where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instTopologicalSpaceE3 : TopologicalSpace E3 :=
  TopologicalSpace.induced E3.equivProd inferInstance

private noncomputable def E3.homeoProd : E3 ≃ₜ Q3 × Q3 where
  toEquiv := E3.equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private noncomputable def E3.i : E3 := ⟨0, 1⟩

private noncomputable instance instCommRingE3 : CommRing E3 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add z w := ⟨z.re + w.re, z.im + w.im⟩
  neg z := ⟨-z.re, -z.im⟩
  sub z w := ⟨z.re - w.re, z.im - w.im⟩
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
  nsmul n z := ⟨n • z.re, n • z.im⟩
  zsmul n z := ⟨n • z.re, n • z.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := E3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := E3.ext (zero_add _) (zero_add _)
  add_zero a := E3.ext (add_zero _) (add_zero _)
  nsmul_zero a := E3.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := E3.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := E3.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := E3.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.re = (n : ℤ) • a.re + a.re
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by
    change ((n + 1 : ℕ) : ℤ) • a.im = (n : ℤ) • a.im + a.im
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := E3.ext (by
    change (Int.negSucc n) • a.re = -(((n + 1 : ℕ) : ℤ) • a.re)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
    (by
    change (Int.negSucc n) • a.im = -(((n + 1 : ℕ) : ℤ) • a.im)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel a := E3.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := E3.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := E3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := E3.ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one_mul a := E3.ext (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := E3.ext (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := E3.ext (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  left_distrib a b c := E3.ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := E3.ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
          (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := E3.ext (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := E3.ext (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  natCast_zero := E3.ext (Nat.cast_zero) rfl
  natCast_succ n := E3.ext (Nat.cast_succ n) (by change (0 : Q3) = 0 + 0; ring)
  intCast_ofNat n := E3.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := E3.ext (by
    change ((Int.negSucc n : ℤ) : Q3) = -((n + 1 : ℕ) : Q3)
    exact Int.cast_negSucc n) (by change (0 : Q3) = -0; ring)

private noncomputable instance instFieldE3 : Field E3 where
  __ := instCommRingE3
  inv z := ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩
  nnqsmul q z := ⟨q • z.re, q • z.im⟩
  qsmul q z := ⟨q • z.re, q • z.im⟩
  nnratCast q := ⟨q, 0⟩
  ratCast q := ⟨q, 0⟩
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => by
    have := congrArg E3.re h; exact zero_ne_one this⟩
  mul_inv_cancel a ha := by
    have hor : a.re ≠ 0 ∨ a.im ≠ 0 := by
      by_contra h; push Not at h; exact ha (E3.ext h.1 h.2)
    have hns : a.re ^ 2 + a.im ^ 2 ≠ 0 := q3_sq_add_sq_ne_zero hor
    apply E3.ext
    · change a.re * (a.re / (a.re ^ 2 + a.im ^ 2)) - a.im * (-a.im / (a.re ^ 2 + a.im ^ 2)) = 1
      field_simp [hns]; ring
    · change a.re * (-a.im / (a.re ^ 2 + a.im ^ 2)) + a.im * (a.re / (a.re ^ 2 + a.im ^ 2)) = 0
      field_simp [hns]; ring
  inv_zero := E3.ext
    (by change (0 : Q3) / (0 ^ 2 + 0 ^ 2) = 0; simp)
    (by change -(0 : Q3) / (0 ^ 2 + 0 ^ 2) = 0; simp)
  nnqsmul_def q a := E3.ext
    (by change q • a.re = (q : Q3) * a.re - 0 * a.im; rw [NNRat.smul_def]; ring)
    (by change q • a.im = (q : Q3) * a.im + 0 * a.re; rw [NNRat.smul_def]; ring)
  qsmul_def q a := E3.ext
    (by change q • a.re = (q : Q3) * a.re - 0 * a.im; rw [Rat.smul_def]; ring)
    (by change q • a.im = (q : Q3) * a.im + 0 * a.re; rw [Rat.smul_def]; ring)
  nnratCast_def q := E3.ext (by
    change (q : Q3) = (q.num : Q3) * ((q.den : Q3) / ((q.den : Q3) ^ 2 + 0 ^ 2)) -
      0 * (-0 / ((q.den : Q3) ^ 2 + 0 ^ 2))
    rw [NNRat.cast_def]
    have hd : (q.den : Q3) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    field_simp [hd]; ring)
    (by change (0 : Q3) = (q.num : Q3) * (-0 / ((q.den : Q3) ^ 2 + 0 ^ 2)) +
          0 * ((q.den : Q3) / ((q.den : Q3) ^ 2 + 0 ^ 2)); ring)
  ratCast_def q := E3.ext (by
    change (q : Q3) = (q.num : Q3) * ((q.den : Q3) / ((q.den : Q3) ^ 2 + 0 ^ 2)) -
      0 * (-0 / ((q.den : Q3) ^ 2 + 0 ^ 2))
    rw [Rat.cast_def]
    have hd : (q.den : Q3) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    field_simp [hd]; ring)
    (by change (0 : Q3) = (q.num : Q3) * (-0 / ((q.den : Q3) ^ 2 + 0 ^ 2)) +
          0 * ((q.den : Q3) / ((q.den : Q3) ^ 2 + 0 ^ 2)); ring)

private lemma E3_zero_re : (0 : E3).re = 0 := rfl
private lemma E3_zero_im : (0 : E3).im = 0 := rfl
private lemma E3_one_re : (1 : E3).re = 1 := rfl
private lemma E3_one_im : (1 : E3).im = 0 := rfl

private lemma E3.continuous_re : Continuous E3.re :=
  continuous_fst.comp E3.homeoProd.continuous

private lemma E3.continuous_im : Continuous E3.im :=
  continuous_snd.comp E3.homeoProd.continuous

private lemma E3.continuous_mk {X : Type} [TopologicalSpace X] {f g : X → Q3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => E3.mk (f x) (g x)) :=
  E3.homeoProd.symm.continuous.comp (hf.prodMk hg)

private noncomputable instance instIsTopologicalRingE3 : IsTopologicalRing E3 where
  continuous_add := E3.continuous_mk
    ((E3.continuous_re.comp continuous_fst).add (E3.continuous_re.comp continuous_snd))
    ((E3.continuous_im.comp continuous_fst).add (E3.continuous_im.comp continuous_snd))
  continuous_mul := E3.continuous_mk
    (((E3.continuous_re.comp continuous_fst).mul (E3.continuous_re.comp continuous_snd)).sub
      ((E3.continuous_im.comp continuous_fst).mul (E3.continuous_im.comp continuous_snd)))
    (((E3.continuous_re.comp continuous_fst).mul (E3.continuous_im.comp continuous_snd)).add
      ((E3.continuous_im.comp continuous_fst).mul (E3.continuous_re.comp continuous_snd)))
  continuous_neg := E3.continuous_mk E3.continuous_re.neg E3.continuous_im.neg

private noncomputable instance instAlgebraQ3E3 : Algebra Q3 E3 where
  smul c z := ⟨c * z.re, c * z.im⟩
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => E3.ext (by change a * b = a * b - 0 * 0; ring)
        (by change (0 : Q3) = a * 0 + 0 * b; ring)
      map_zero' := rfl
      map_add' := fun a b => E3.ext rfl (by change (0 : Q3) = 0 + 0; ring) }
  commutes' _ _ := mul_comm _ _
  smul_def' c z := E3.ext (by change c * z.re = c * z.re - 0 * z.im; ring)
    (by change c * z.im = c * z.im + 0 * z.re; ring)

private lemma finiteDimensional_E3 : FiniteDimensional Q3 E3 := by
  let b : E3 ≃ₗ[Q3] (Fin 2 → Q3) :=
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      left_inv := fun z => E3.ext rfl rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun z w => by ext i; fin_cases i <;> rfl
      map_smul' := fun c z => by ext i; fin_cases i <;> rfl }
  exact Module.Finite.equiv b.symm

-- Conjugation `σ : E3 ≃ₐ[Q3] E3`
private noncomputable def conjE3 : E3 ≃ₐ[Q3] E3 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := E3.ext rfl (neg_neg z.im)
  right_inv z := E3.ext rfl (neg_neg z.im)
  map_mul' z w := E3.ext
    (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im); ring)
    (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re; ring)
  map_add' z w := E3.ext rfl (neg_add z.im w.im)
  commutes' c := E3.ext rfl neg_zero

private lemma conjE3_conjE3 (c : E3) : conjE3 (conjE3 c) = c :=
  E3.ext rfl (neg_neg c.im)

private lemma conjE3_i : conjE3 E3.i = -E3.i :=
  E3.ext (by change (0 : Q3) = -0; ring) rfl

private lemma i_mul_i : E3.i * E3.i = -1 :=
  E3.ext (by change (0 : Q3) * 0 - 1 * 1 = -1; ring) (by change (0 : Q3) * 1 + 1 * 0 = 0; ring)

private lemma mul_conjE3 (z : E3) : z * conjE3 z = algebraMap Q3 E3 (z.re ^ 2 + z.im ^ 2) :=
  E3.ext (by change z.re * z.re - z.im * (-z.im) = z.re ^ 2 + z.im ^ 2; ring)
    (by change z.re * (-z.im) + z.im * z.re = 0; ring)

-- ---- Coordinate Hopf algebra `H` of the torus `Res_{E3/Q3}(𝔾_m)` ----

private abbrev Lat2 := Fin 2 → ℤ
private abbrev L3 := AddMonoidAlgebra E3 Lat2

private def swap2 : Lat2 ≃+ Lat2 where
  toFun k := ![k 1, k 0]
  invFun k := ![k 1, k 0]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv k := by ext i; fin_cases i <;> rfl
  map_add' k₁ k₂ := by ext i; fin_cases i <;> rfl

private lemma swap2_swap2 (k : Lat2) : swap2 (swap2 k) = k := by
  ext i; fin_cases i <;> rfl

-- Involution `τ : L3 ≃ₐ[Q3] L3` via Mathlib's `mapAlgEquiv` and `domCongr`.
private noncomputable def tauL3 : L3 ≃ₐ[Q3] L3 :=
  (AddMonoidAlgebra.mapAlgEquiv Q3 Lat2 conjE3).trans (AddMonoidAlgebra.domCongr Q3 E3 swap2)

private lemma tauL3_single (k : Lat2) (c : E3) :
    tauL3 (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (swap2 k) (conjE3 c) := by
  simp [tauL3]

private lemma tauL3_invol (f : L3) : tauL3 (tauL3 f) = f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add k c g _ _ ih =>
    rw [map_add, map_add, ih, tauL3_single, tauL3_single, swap2_swap2, conjE3_conjE3]

private lemma tauL3_smul_E3 (c : E3) (f : L3) :
    tauL3 (c • f) = conjE3 c • tauL3 f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add k d g _ _ ih =>
    rw [smul_add, map_add, map_add, smul_add, ih, AddMonoidAlgebra.smul_single, smul_eq_mul,
      tauL3_single, tauL3_single, AddMonoidAlgebra.smul_single, smul_eq_mul, map_mul]

private lemma coeff_tauL3 (f : L3) (k : Lat2) :
    (tauL3 f).coeff k = conjE3 (f.coeff (swap2 k)) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add m c g _ _ ih =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, map_add, ih, tauL3_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : m = swap2 k ↔ swap2 m = k := by
      constructor
      · rintro rfl; exact swap2_swap2 k
      · rintro rfl; exact (swap2_swap2 m).symm
    by_cases h : swap2 m = k
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun hm => h (hiff.mp hm)), map_zero]

-- The fixed subalgebra `H3 = { f : L3 | tauL3 f = f }` over `Q3`
private noncomputable def H3Sub : Subalgebra Q3 L3 where
  carrier := { f : L3 | tauL3 f = f }
  mul_mem' {a b} ha hb := by change tauL3 (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one tauL3
  add_mem' {a b} ha hb := by change tauL3 (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero tauL3
  algebraMap_mem' c := tauL3.commutes c

private abbrev H3 := (H3Sub : Type)

-- `Q3`-linear projections `L3 →ₗ[Q3] H3`
private noncomputable def projRe : L3 →ₗ[Q3] H3 where
  toFun f := ⟨(2⁻¹ : Q3) • (f + tauL3 f), by
    change tauL3 ((2⁻¹ : Q3) • (f + tauL3 f)) = (2⁻¹ : Q3) • (f + tauL3 f)
    rw [map_smul, map_add, tauL3_invol, add_comm]⟩
  map_add' f g := by
    apply Subtype.ext; dsimp
    rw [map_add, ← smul_add]; congr 1; abel
  map_smul' c f := by
    apply Subtype.ext; dsimp
    rw [map_smul, ← smul_add, smul_comm]

private noncomputable def projIm : L3 →ₗ[Q3] H3 where
  toFun f := ⟨(-(2⁻¹ : Q3)) • (E3.i • f + tauL3 (E3.i • f)), by
    change tauL3 ((-(2⁻¹ : Q3)) • (E3.i • f + tauL3 (E3.i • f))) =
      (-(2⁻¹ : Q3)) • (E3.i • f + tauL3 (E3.i • f))
    rw [map_smul, map_add, tauL3_invol, add_comm]⟩
  map_add' f g := by
    apply Subtype.ext; dsimp
    simp only [smul_add, map_add]; abel
  map_smul' c f := by
    apply Subtype.ext; dsimp
    have hsm : E3.i • (c • f) = c • (E3.i • f) := by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hsm, map_smul, ← smul_add, smul_comm]

private lemma projRe_add_i_projIm (f : L3) :
    (projRe f : L3) + E3.i • (projIm f : L3) = f := by
  dsimp [projRe, projIm]
  rw [← algebraMap_smul E3 (2⁻¹ : Q3), ← algebraMap_smul E3 (-(2⁻¹ : Q3)),
    tauL3_smul_E3, conjE3_i, neg_smul, smul_add, smul_add, smul_add,
    smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : algebraMap Q3 E3 (2⁻¹ : Q3) + E3.i * algebraMap Q3 E3 (-(2⁻¹ : Q3)) * E3.i = 1 := by
    rw [map_neg]
    have h2 : algebraMap Q3 E3 (2⁻¹ : Q3) * 2 = 1 := by
      rw [show (2 : E3) = algebraMap Q3 E3 2 from by apply E3.ext <;> rfl, ← map_mul]
      norm_num
    calc algebraMap Q3 E3 2⁻¹ + E3.i * -algebraMap Q3 E3 2⁻¹ * E3.i
        = algebraMap Q3 E3 2⁻¹ * (1 - E3.i * E3.i) := by ring
      _ = algebraMap Q3 E3 2⁻¹ * (1 - (-1)) := by rw [i_mul_i]
      _ = algebraMap Q3 E3 2⁻¹ * 2 := by ring
      _ = 1 := h2
  have h2 : algebraMap Q3 E3 (2⁻¹ : Q3) - E3.i * algebraMap Q3 E3 (-(2⁻¹ : Q3)) * E3.i = 0 := by
    rw [map_neg]
    calc algebraMap Q3 E3 2⁻¹ - E3.i * -algebraMap Q3 E3 2⁻¹ * E3.i
        = algebraMap Q3 E3 2⁻¹ * (1 + E3.i * E3.i) := by ring
      _ = algebraMap Q3 E3 2⁻¹ * (1 + (-1)) := by rw [i_mul_i]
      _ = 0 := by ring
  calc algebraMap Q3 E3 2⁻¹ • f + algebraMap Q3 E3 2⁻¹ • tauL3 f +
        ((E3.i * algebraMap Q3 E3 (-2⁻¹) * E3.i) • f +
         -((E3.i * algebraMap Q3 E3 (-2⁻¹) * E3.i) • tauL3 f))
      = (algebraMap Q3 E3 2⁻¹ + E3.i * algebraMap Q3 E3 (-2⁻¹) * E3.i) • f +
        (algebraMap Q3 E3 2⁻¹ - E3.i * algebraMap Q3 E3 (-2⁻¹) * E3.i) • tauL3 f := by
        rw [add_smul, sub_smul]; abel
    _ = (1 : E3) • f + (0 : E3) • tauL3 f := by rw [h1, h2]
    _ = f := by simp

private lemma projRe_smul_H3 (c : E3) (h : H3) : projRe (c • (h : L3)) = c.re • h := by
  apply Subtype.ext
  change (2⁻¹ : Q3) • (c • (h : L3) + tauL3 (c • (h : L3))) = c.re • (h : L3)
  rw [tauL3_smul_E3, h.2, ← algebraMap_smul E3 (2⁻¹ : Q3), ← algebraMap_smul E3 c.re,
    ← add_smul, smul_smul]
  congr 1
  apply E3.ext
  · change 2⁻¹ * (c.re + c.re) - 0 * (c.im + -c.im) = c.re; ring
  · change 2⁻¹ * (c.im + -c.im) + 0 * (c.re + c.re) = 0; ring

private lemma projIm_smul_H3 (c : E3) (h : H3) : projIm (c • (h : L3)) = c.im • h := by
  apply Subtype.ext
  change (-(2⁻¹ : Q3)) • (E3.i • (c • (h : L3)) + tauL3 (E3.i • (c • (h : L3)))) =
    c.im • (h : L3)
  rw [smul_smul, tauL3_smul_E3, h.2, ← algebraMap_smul E3 (-(2⁻¹ : Q3)),
    ← algebraMap_smul E3 c.im, ← add_smul, smul_smul]
  congr 1
  apply E3.ext
  · change -2⁻¹ * ((0 * c.re - 1 * c.im) + (0 * c.re - 1 * c.im)) -
      0 * ((0 * c.im + 1 * c.re) + -(0 * c.im + 1 * c.re)) = c.im; ring
  · change -2⁻¹ * ((0 * c.im + 1 * c.re) + -(0 * c.im + 1 * c.re)) +
      0 * ((0 * c.re - 1 * c.im) + (0 * c.re - 1 * c.im)) = 0; ring

private lemma projRe_i_smul (f : L3) : projRe (E3.i • f) = -projIm f := by
  apply Subtype.ext; dsimp [projRe, projIm]
  rw [neg_smul, neg_neg]

private lemma projIm_i_smul (f : L3) : projIm (E3.i • f) = projRe f := by
  apply Subtype.ext; dsimp [projRe, projIm]
  rw [smul_smul, i_mul_i, neg_one_smul, map_neg, ← neg_add, smul_neg, neg_smul, neg_neg]

private lemma projRe_H3 (h : H3) : projRe (h : L3) = h := by
  have := projRe_smul_H3 1 h
  rw [one_smul] at this
  exact this.trans (one_smul Q3 h)

private lemma projIm_H3 (h : H3) : projIm (h : L3) = 0 := by
  have := projIm_smul_H3 1 h
  rw [one_smul] at this
  exact this.trans (zero_smul Q3 h)

private lemma projRe_smul_E3 (c : E3) (f : L3) :
    projRe (c • f) = c.re • projRe f - c.im • projIm f := by
  have hc : c = algebraMap Q3 E3 c.re + algebraMap Q3 E3 c.im * E3.i := by
    apply E3.ext
    · change c.re = c.re + (c.im * 0 - 0 * 1); ring
    · change c.im = 0 + (c.im * 1 + 0 * 0); ring
  conv_lhs => rw [hc, add_smul, mul_smul]
  rw [map_add, algebraMap_smul E3 c.re f, algebraMap_smul E3 c.im (E3.i • f),
    map_smul, map_smul, projRe_i_smul, smul_neg, sub_eq_add_neg]

private lemma projIm_smul_E3 (c : E3) (f : L3) :
    projIm (c • f) = c.re • projIm f + c.im • projRe f := by
  have hc : c = algebraMap Q3 E3 c.re + algebraMap Q3 E3 c.im * E3.i := by
    apply E3.ext
    · change c.re = c.re + (c.im * 0 - 0 * 1); ring
    · change c.im = 0 + (c.im * 1 + 0 * 0); ring
  conv_lhs => rw [hc, add_smul, mul_smul]
  rw [map_add, algebraMap_smul E3 c.re f, algebraMap_smul E3 c.im (E3.i • f),
    map_smul, map_smul, projIm_i_smul]

-- `E3`-algebra isomorphism `splitEquiv : E3 ⊗[Q3] H3 ≃ₐ[E3] L3`
private noncomputable def splitAlgHom : (E3 ⊗[Q3] H3) →ₐ[E3] L3 :=
  Algebra.TensorProduct.lift (Algebra.ofId E3 L3) H3Sub.val (fun _ _ => Commute.all _ _)

private lemma splitAlgHom_tmul (c : E3) (h : H3) :
    splitAlgHom (c ⊗ₜ[Q3] h) = c • (h : L3) := by
  simp [splitAlgHom, Algebra.smul_def]

private noncomputable def splitEquiv : (E3 ⊗[Q3] H3) ≃ₐ[E3] L3 :=
  { splitAlgHom with
    invFun := fun f => (1 : E3) ⊗ₜ[Q3] projRe f + E3.i ⊗ₜ[Q3] projIm f
    left_inv := fun x => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · change (1 : E3) ⊗ₜ[Q3] projRe (splitAlgHom 0) + E3.i ⊗ₜ[Q3] projIm (splitAlgHom 0) = 0
        simp
      · intro c h
        change (1 : E3) ⊗ₜ[Q3] projRe (splitAlgHom (c ⊗ₜ[Q3] h)) +
          E3.i ⊗ₜ[Q3] projIm (splitAlgHom (c ⊗ₜ[Q3] h)) = c ⊗ₜ[Q3] h
        rw [splitAlgHom_tmul, projRe_smul_H3, projIm_smul_H3, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          ← TensorProduct.add_tmul]
        congr 1
        apply E3.ext
        · change c.re * 1 + c.im * 0 = c.re; ring
        · change c.re * 0 + c.im * 1 = c.im; ring
      · intro x y hx hy
        change (1 : E3) ⊗ₜ[Q3] projRe (splitAlgHom x) + E3.i ⊗ₜ[Q3] projIm (splitAlgHom x) = x at hx
        change (1 : E3) ⊗ₜ[Q3] projRe (splitAlgHom y) + E3.i ⊗ₜ[Q3] projIm (splitAlgHom y) = y at hy
        change (1 : E3) ⊗ₜ[Q3] projRe (splitAlgHom (x + y)) +
          E3.i ⊗ₜ[Q3] projIm (splitAlgHom (x + y)) = x + y
        rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
        conv_rhs => rw [← hx, ← hy]
        abel
    right_inv := fun f => by
      change splitAlgHom ((1 : E3) ⊗ₜ[Q3] projRe f + E3.i ⊗ₜ[Q3] projIm f) = f
      rw [map_add, splitAlgHom_tmul, splitAlgHom_tmul, one_smul, projRe_add_i_projIm] }

private lemma splitEquiv_tmul (c : E3) (h : H3) :
    splitEquiv (c ⊗ₜ[Q3] h) = c • (h : L3) :=
  splitAlgHom_tmul c h

private lemma splitEquiv_symm_apply (f : L3) :
    splitEquiv.symm f = (1 : E3) ⊗ₜ[Q3] projRe f + E3.i ⊗ₜ[Q3] projIm f :=
  rfl

-- Embedding `iota2Alg : H3 ⊗[Q3] H3 →ₐ[Q3] L3 ⊗[E3] L3` and `Complexify` left inverses
private noncomputable def iota2Alg : (H3 ⊗[Q3] H3) →ₐ[Q3] (L3 ⊗[E3] L3) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : L3 →ₐ[E3] L3 ⊗[E3] L3).restrictScalars Q3).comp
      H3Sub.val)
    (((Algebra.TensorProduct.includeRight : L3 →ₐ[E3] L3 ⊗[E3] L3).restrictScalars Q3).comp
      H3Sub.val)
    (fun _ _ => Commute.all _ _)

private lemma iota2Alg_tmul (h₁ h₂ : H3) :
    iota2Alg (h₁ ⊗ₜ[Q3] h₂) = (h₁ : L3) ⊗ₜ[E3] (h₂ : L3) := by
  dsimp [iota2Alg]
  simp

private structure Complexify (V : Type) where
  re : V
  im : V

private lemma Complexify.ext {V : Type} {x y : Complexify V}
    (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance instAddCommGroupComplexify (V : Type) [AddCommGroup V] :
    AddCommGroup (Complexify V) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc _ _ _ := Complexify.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Complexify.ext (zero_add _) (zero_add _)
  add_zero _ := Complexify.ext (add_zero _) (add_zero _)
  nsmul_zero _ := Complexify.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Complexify.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Complexify.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Complexify.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.re = (n : ℤ) • a.re + a.re
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by
    change ((n + 1 : ℕ) : ℤ) • a.im = (n : ℤ) • a.im + a.im
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := Complexify.ext (by
    change (Int.negSucc n) • a.re = -(((n + 1 : ℕ) : ℤ) • a.re)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
    (by
    change (Int.negSucc n) • a.im = -(((n + 1 : ℕ) : ℤ) • a.im)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel _ := Complexify.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Complexify.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Complexify.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private noncomputable instance instModuleE3Complexify (V : Type) [AddCommGroup V] [Module Q3 V] :
    Module E3 (Complexify V) where
  smul c x := ⟨c.re • x.re - c.im • x.im, c.re • x.im + c.im • x.re⟩
  one_smul x := Complexify.ext
    (by change (1 : Q3) • x.re - (0 : Q3) • x.im = x.re; simp)
    (by change (1 : Q3) • x.im + (0 : Q3) • x.re = x.im; simp)
  mul_smul c d x := Complexify.ext
    (by
      change (c.re * d.re - c.im * d.im) • x.re - (c.re * d.im + c.im * d.re) • x.im =
        c.re • (d.re • x.re - d.im • x.im) - c.im • (d.re • x.im + d.im • x.re)
      simp only [sub_smul, add_smul, mul_smul, smul_sub, smul_add]; abel)
    (by
      change (c.re * d.re - c.im * d.im) • x.im + (c.re * d.im + c.im * d.re) • x.re =
        c.re • (d.re • x.im + d.im • x.re) + c.im • (d.re • x.re - d.im • x.im)
      simp only [sub_smul, add_smul, mul_smul, smul_sub, smul_add]; abel)
  smul_zero c := Complexify.ext
    (by change c.re • (0 : V) - c.im • (0 : V) = 0; simp)
    (by change c.re • (0 : V) + c.im • (0 : V) = 0; simp)
  smul_add c x y := Complexify.ext
    (by
      change c.re • (x.re + y.re) - c.im • (x.im + y.im) =
        (c.re • x.re - c.im • x.im) + (c.re • y.re - c.im • y.im)
      simp only [smul_add]; abel)
    (by
      change c.re • (x.im + y.im) + c.im • (x.re + y.re) =
        (c.re • x.im + c.im • x.re) + (c.re • y.im + c.im • y.re)
      simp only [smul_add]; abel)
  add_smul c d x := Complexify.ext
    (by
      change (c.re + d.re) • x.re - (c.im + d.im) • x.im =
        (c.re • x.re - c.im • x.im) + (d.re • x.re - d.im • x.im)
      simp only [add_smul]; abel)
    (by
      change (c.re + d.re) • x.im + (c.im + d.im) • x.re =
        (c.re • x.im + c.im • x.re) + (d.re • x.im + d.im • x.re)
      simp only [add_smul]; abel)
  zero_smul x := Complexify.ext
    (by change (0 : Q3) • x.re - (0 : Q3) • x.im = 0; simp)
    (by change (0 : Q3) • x.im + (0 : Q3) • x.re = 0; simp)

private noncomputable def complexifyTensor {V W : Type}
    [AddCommGroup V] [Module Q3 V] [AddCommGroup W] [Module Q3 W] :
    Complexify V →ₗ[E3] Complexify W →ₗ[E3] Complexify (V ⊗[Q3] W) :=
  LinearMap.mk₂ E3
    (fun x y => ⟨x.re ⊗ₜ[Q3] y.re - x.im ⊗ₜ[Q3] y.im, x.re ⊗ₜ[Q3] y.im + x.im ⊗ₜ[Q3] y.re⟩)
    (fun x₁ x₂ y => Complexify.ext
      (by
        change (x₁.re + x₂.re) ⊗ₜ[Q3] y.re - (x₁.im + x₂.im) ⊗ₜ[Q3] y.im =
          (x₁.re ⊗ₜ[Q3] y.re - x₁.im ⊗ₜ[Q3] y.im) + (x₂.re ⊗ₜ[Q3] y.re - x₂.im ⊗ₜ[Q3] y.im)
        simp only [TensorProduct.add_tmul]; abel)
      (by
        change (x₁.re + x₂.re) ⊗ₜ[Q3] y.im + (x₁.im + x₂.im) ⊗ₜ[Q3] y.re =
          (x₁.re ⊗ₜ[Q3] y.im + x₁.im ⊗ₜ[Q3] y.re) + (x₂.re ⊗ₜ[Q3] y.im + x₂.im ⊗ₜ[Q3] y.re)
        simp only [TensorProduct.add_tmul]; abel))
    (fun c x y => Complexify.ext
      (by
        change (c.re • x.re - c.im • x.im) ⊗ₜ[Q3] y.re -
            (c.re • x.im + c.im • x.re) ⊗ₜ[Q3] y.im =
          c.re • (x.re ⊗ₜ[Q3] y.re - x.im ⊗ₜ[Q3] y.im) -
            c.im • (x.re ⊗ₜ[Q3] y.im + x.im ⊗ₜ[Q3] y.re)
        simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          smul_sub, smul_add]; abel)
      (by
        change (c.re • x.re - c.im • x.im) ⊗ₜ[Q3] y.im +
            (c.re • x.im + c.im • x.re) ⊗ₜ[Q3] y.re =
          c.re • (x.re ⊗ₜ[Q3] y.im + x.im ⊗ₜ[Q3] y.re) +
            c.im • (x.re ⊗ₜ[Q3] y.re - x.im ⊗ₜ[Q3] y.im)
        simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          smul_sub, smul_add]; abel))
    (fun x y₁ y₂ => Complexify.ext
      (by
        change x.re ⊗ₜ[Q3] (y₁.re + y₂.re) - x.im ⊗ₜ[Q3] (y₁.im + y₂.im) =
          (x.re ⊗ₜ[Q3] y₁.re - x.im ⊗ₜ[Q3] y₁.im) + (x.re ⊗ₜ[Q3] y₂.re - x.im ⊗ₜ[Q3] y₂.im)
        simp only [TensorProduct.tmul_add]; abel)
      (by
        change x.re ⊗ₜ[Q3] (y₁.im + y₂.im) + x.im ⊗ₜ[Q3] (y₁.re + y₂.re) =
          (x.re ⊗ₜ[Q3] y₁.im + x.im ⊗ₜ[Q3] y₁.re) + (x.re ⊗ₜ[Q3] y₂.im + x.im ⊗ₜ[Q3] y₂.re)
        simp only [TensorProduct.tmul_add]; abel))
    (fun c x y => Complexify.ext
      (by
        change x.re ⊗ₜ[Q3] (c.re • y.re - c.im • y.im) -
            x.im ⊗ₜ[Q3] (c.re • y.im + c.im • y.re) =
          c.re • (x.re ⊗ₜ[Q3] y.re - x.im ⊗ₜ[Q3] y.im) -
            c.im • (x.re ⊗ₜ[Q3] y.im + x.im ⊗ₜ[Q3] y.re)
        simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          smul_sub, smul_add]; abel)
      (by
        change x.re ⊗ₜ[Q3] (c.re • y.im + c.im • y.re) +
            x.im ⊗ₜ[Q3] (c.re • y.re - c.im • y.im) =
          c.re • (x.re ⊗ₜ[Q3] y.im + x.im ⊗ₜ[Q3] y.re) +
            c.im • (x.re ⊗ₜ[Q3] y.re - x.im ⊗ₜ[Q3] y.im)
        simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          smul_sub, smul_add]; abel))

private noncomputable def projC : L3 →ₗ[E3] Complexify H3 where
  toFun f := ⟨projRe f, projIm f⟩
  map_add' f g := Complexify.ext (map_add projRe f g) (map_add projIm f g)
  map_smul' c f := Complexify.ext (projRe_smul_E3 c f) (projIm_smul_E3 c f)

private noncomputable def lift2C : (L3 ⊗[E3] L3) →ₗ[E3] Complexify (H3 ⊗[Q3] H3) :=
  TensorProduct.lift (LinearMap.compl₁₂ complexifyTensor projC projC)

private noncomputable def re2 : (L3 ⊗[E3] L3) →ₗ[Q3] (H3 ⊗[Q3] H3) where
  toFun z := (lift2C z).re
  map_add' z₁ z₂ := by rw [map_add]; rfl
  map_smul' c z := by
    rw [← algebraMap_smul E3 c z, map_smul]
    change c • (lift2C z).re - (0 : Q3) • (lift2C z).im = c • (lift2C z).re
    simp

private lemma re2_tmul (u v : L3) :
    re2 (u ⊗ₜ[E3] v) = projRe u ⊗ₜ[Q3] projRe v - projIm u ⊗ₜ[Q3] projIm v :=
  rfl

private lemma lift2C_iota2Alg (x : H3 ⊗[Q3] H3) : lift2C (iota2Alg x) = ⟨x, 0⟩ := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp; rfl
  · intro h₁ h₂
    rw [iota2Alg_tmul]
    apply Complexify.ext
    · change projRe (h₁ : L3) ⊗ₜ[Q3] projRe (h₂ : L3) -
        projIm (h₁ : L3) ⊗ₜ[Q3] projIm (h₂ : L3) = h₁ ⊗ₜ[Q3] h₂
      rw [projRe_H3, projRe_H3, projIm_H3, projIm_H3]; simp
    · change projRe (h₁ : L3) ⊗ₜ[Q3] projIm (h₂ : L3) +
        projIm (h₁ : L3) ⊗ₜ[Q3] projRe (h₂ : L3) = 0
      rw [projRe_H3, projRe_H3, projIm_H3, projIm_H3]; simp
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
    apply Complexify.ext rfl (add_zero 0)

private lemma re2_iota2Alg (x : H3 ⊗[Q3] H3) : re2 (iota2Alg x) = x :=
  congrArg Complexify.re (lift2C_iota2Alg x)

private lemma iota2Alg_injective : Function.Injective iota2Alg :=
  Function.LeftInverse.injective re2_iota2Alg

-- Define `comulH3`, `counitH3`, `antipodeH3`
private noncomputable def comulH3 : H3 →ₗ[Q3] (H3 ⊗[Q3] H3) :=
  re2.comp (((Coalgebra.comul (R := E3) (A := L3)).restrictScalars Q3).comp H3Sub.val.toLinearMap)

private noncomputable def counitH3 : H3 →ₗ[Q3] Q3 where
  toFun h := (Coalgebra.counit (R := E3) (h : L3)).re
  map_add' h₁ h₂ := by
    change (Coalgebra.counit (R := E3) ((h₁ : L3) + (h₂ : L3))).re = _
    rw [map_add]; rfl
  map_smul' c h := by
    rw [Subalgebra.coe_smul, ← algebraMap_smul E3 c (h : L3), map_smul]
    change c * (Coalgebra.counit (R := E3) (h : L3)).re -
        0 * (Coalgebra.counit (R := E3) (h : L3)).im =
      c * (Coalgebra.counit (R := E3) (h : L3)).re
    ring

private lemma comul_E3 (c : E3) : Coalgebra.comul (R := E3) c = c ⊗ₜ[E3] (1 : E3) := by
  change (1 : E3) ⊗ₜ[E3] c = c ⊗ₜ[E3] (1 : E3)
  calc (1 : E3) ⊗ₜ[E3] c
      = (1 : E3) ⊗ₜ[E3] (c • (1 : E3)) := by rw [smul_eq_mul, mul_one]
    _ = (c • (1 : E3)) ⊗ₜ[E3] (1 : E3) := (TensorProduct.smul_tmul c (1 : E3) (1 : E3)).symm
    _ = c ⊗ₜ[E3] (1 : E3) := by rw [smul_eq_mul, mul_one]

private lemma comul_single_L3 (k : Lat2) (c : E3) :
    Coalgebra.comul (R := E3) (AddMonoidAlgebra.single k c) =
      c • (AddMonoidAlgebra.single k (1 : E3) ⊗ₜ[E3] AddMonoidAlgebra.single k (1 : E3)) := by
  rw [AddMonoidAlgebra.comul_single, comul_E3, TensorProduct.map_tmul]
  simp [AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.smul_single, TensorProduct.smul_tmul']

private lemma counit_tauL3 (f : L3) :
    Coalgebra.counit (R := E3) (tauL3 f) = conjE3 (Coalgebra.counit (R := E3) f) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add k c f' _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih, tauL3_single]
    simp [AddMonoidAlgebra.counit_single]

private lemma algebraMap_counitH3 (h : H3) :
    algebraMap Q3 E3 (counitH3 h) = Coalgebra.counit (R := E3) (h : L3) := by
  have hfix : conjE3 (Coalgebra.counit (R := E3) (h : L3)) =
      Coalgebra.counit (R := E3) (h : L3) := by
    rw [← counit_tauL3, h.2]
  apply E3.ext
  · rfl
  · have him := congrArg E3.im hfix
    change -(Coalgebra.counit (R := E3) (h : L3)).im =
      (Coalgebra.counit (R := E3) (h : L3)).im at him
    have h0 : (Coalgebra.counit (R := E3) (h : L3)).im +
        (Coalgebra.counit (R := E3) (h : L3)).im = 0 := by
      nth_rw 1 [← him]
      exact neg_add_cancel _
    rw [← two_mul] at h0
    have h2 : (2 : Q3) ≠ 0 := by norm_num
    exact ((mul_eq_zero.mp h0).resolve_left h2).symm

private lemma iota2Alg_comulH3 (h : H3) :
    iota2Alg (comulH3 h) = Coalgebra.comul (R := E3) (h : L3) := by
  have hkey : ∀ f : L3,
      iota2Alg (re2 (Coalgebra.comul (R := E3) (f + tauL3 f))) =
        Coalgebra.comul (R := E3) (f + tauL3 f) := by
    intro f
    induction f using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add k c f' _ _ ih =>
      rw [map_add tauL3, show AddMonoidAlgebra.single k c + f' +
          (tauL3 (AddMonoidAlgebra.single k c) + tauL3 f') =
          (AddMonoidAlgebra.single k c + tauL3 (AddMonoidAlgebra.single k c)) +
          (f' + tauL3 f') by abel]
      rw [map_add, map_add, map_add, ih]
      congr 1
      rw [tauL3_single, map_add, comul_single_L3, comul_single_L3]
      set u : L3 := AddMonoidAlgebra.single k 1
      set a : H3 := projRe u
      set b : H3 := projIm u
      have htau_u : AddMonoidAlgebra.single (swap2 k) 1 = tauL3 u := by
        dsimp [u]; rw [tauL3_single, map_one]
      have hru : projRe (tauL3 u) = a := by
        apply Subtype.ext; dsimp [a, projRe]; rw [tauL3_invol, add_comm]
      have hiu : projIm (tauL3 u) = -b := by
        apply Subtype.ext; dsimp [b, projIm]
        have h1 : E3.i • tauL3 u = -tauL3 (E3.i • u) := by
          rw [tauL3_smul_E3, conjE3_i, neg_smul, neg_neg]
        rw [h1, map_neg, tauL3_invol, ← neg_add, smul_neg, add_comm]
      have hu_decomp : u = (a : L3) + E3.i • (b : L3) :=
        (projRe_add_i_projIm u).symm
      have htau_u_decomp : tauL3 u = (a : L3) - E3.i • (b : L3) := by
        rw [← projRe_add_i_projIm (tauL3 u), hru, hiu, Subalgebra.coe_neg, smul_neg,
          sub_eq_add_neg]
      rw [htau_u]
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_add]
      have hcre : (conjE3 c).re = c.re := rfl
      have hcim : (conjE3 c).im = -c.im := rfl
      have h1 : projRe (conjE3 c • tauL3 u) = c.re • a - c.im • b := by
        rw [projRe_smul_E3, hru, hiu, hcre, hcim, neg_smul_neg]
      have h2 : projIm (conjE3 c • tauL3 u) = -(c.re • b + c.im • a) := by
        rw [projIm_smul_E3, hru, hiu, hcre, hcim, smul_neg, neg_smul]
        abel
      have hre_eq : re2 ((conjE3 c • tauL3 u) ⊗ₜ[E3] tauL3 u) = re2 ((c • u) ⊗ₜ[E3] u) := by
        rw [re2_tmul, re2_tmul, h1, h2, projRe_smul_E3, projIm_smul_E3, hru, hiu,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg]
        dsimp only [a, b]
        abel
      rw [hre_eq, re2_tmul, projRe_smul_E3, projIm_smul_E3]
      have hqL : ∀ (r : Q3) (x y : H3),
          ((r • x : H3) : L3) ⊗ₜ[E3] (y : L3) =
            algebraMap Q3 E3 r • ((x : L3) ⊗ₜ[E3] (y : L3)) :=
        fun r x y => by
          rw [Subalgebra.coe_smul, ← algebraMap_smul E3 r (x : L3), TensorProduct.smul_tmul']
      simp only [map_add, map_sub, TensorProduct.sub_tmul, TensorProduct.add_tmul,
        iota2Alg_tmul, hqL]
      set aa : L3 ⊗[E3] L3 := (a : L3) ⊗ₜ[E3] (a : L3)
      set ab : L3 ⊗[E3] L3 := (a : L3) ⊗ₜ[E3] (b : L3)
      set ba : L3 ⊗[E3] L3 := (b : L3) ⊗ₜ[E3] (a : L3)
      set bb : L3 ⊗[E3] L3 := (b : L3) ⊗ₜ[E3] (b : L3)
      have hneg_smul : ∀ (r : E3) (x : L3 ⊗[E3] L3), (-r) • x = -(r • x) := fun r x =>
        eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul])
      have hsub_smul : ∀ (r s : E3) (x : L3 ⊗[E3] L3), (r - s) • x = r • x - s • x :=
        fun r s x => by rw [sub_eq_add_neg, add_smul, hneg_smul, ← sub_eq_add_neg]
      have hs1 : c + conjE3 c = algebraMap Q3 E3 c.re + algebraMap Q3 E3 c.re := by
        apply E3.ext
        · change c.re + c.re = c.re + c.re; rfl
        · change c.im + -c.im = 0 + 0; ring
      have hs2 : c * E3.i - conjE3 c * E3.i =
          -(algebraMap Q3 E3 c.im + algebraMap Q3 E3 c.im) := by
        apply E3.ext
        · change (c.re * 0 - c.im * 1) - (c.re * 0 - -c.im * 1) = -(c.im + c.im); ring
        · change (c.re * 1 + c.im * 0) - (c.re * 1 + -c.im * 0) = -(0 + 0); ring
      have hs3 : c * E3.i * E3.i + conjE3 c * E3.i * E3.i =
          -(algebraMap Q3 E3 c.re + algebraMap Q3 E3 c.re) := by
        rw [mul_assoc, mul_assoc, i_mul_i, mul_neg_one, mul_neg_one, ← neg_add, hs1]
      have hrhs : (c • u) ⊗ₜ[E3] u + (conjE3 c • tauL3 u) ⊗ₜ[E3] tauL3 u =
          (c + conjE3 c) • aa + (c * E3.i - conjE3 c * E3.i) • ab +
            (c * E3.i - conjE3 c * E3.i) • ba +
            (c * E3.i * E3.i + conjE3 c * E3.i * E3.i) • bb := by
        rw [htau_u_decomp, hu_decomp]
        simp only [smul_add, smul_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul,
          TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', smul_smul, add_smul, hsub_smul]
        have hm1 : E3.i * c = c * E3.i := mul_comm _ _
        have hm2 : E3.i * conjE3 c = conjE3 c * E3.i := mul_comm _ _
        have hm3 : E3.i * (c * E3.i) = c * E3.i * E3.i := mul_comm _ _
        have hm4 : E3.i * (conjE3 c * E3.i) = conjE3 c * E3.i * E3.i := mul_comm _ _
        rw [hm3, hm4, hm1, hm2]
        abel
      rw [hrhs, hs1, hs2, hs3]
      simp only [hneg_smul, add_smul]
      abel
  have h2 : (h : L3) + (h : L3) = (h : L3) + tauL3 (h : L3) := by
    rw [h.2]
  have h2ne : (2 : Q3) ≠ 0 := by norm_num
  have hadd : iota2Alg (comulH3 h) + iota2Alg (comulH3 h) =
      Coalgebra.comul (R := E3) (h : L3) + Coalgebra.comul (R := E3) (h : L3) := by
    dsimp [comulH3]
    rw [← map_add iota2Alg, ← map_add re2, ← map_add (Coalgebra.comul (R := E3)), h2]
    exact hkey (h : L3)
  have hmul : (2 : Q3) • iota2Alg (comulH3 h) =
      (2 : Q3) • Coalgebra.comul (R := E3) (h : L3) := by
    rw [two_smul, two_smul]
    exact hadd
  have hinv := congrArg ((2⁻¹ : Q3) • ·) hmul
  simpa [smul_smul, inv_mul_cancel₀ h2ne] using hinv

-- Embedding `iota3R : H3 ⊗ (H3 ⊗ H3) → L3 ⊗ (L3 ⊗ L3)` is injective via `re3R`
private noncomputable def iota3R : (H3 ⊗[Q3] (H3 ⊗[Q3] H3)) →ₗ[Q3] (L3 ⊗[E3] (L3 ⊗[E3] L3)) :=
  TensorProduct.lift
    (LinearMap.mk₂ Q3
      (fun (h : H3) (x : H3 ⊗[Q3] H3) => (h : L3) ⊗ₜ[E3] iota2Alg x)
      (fun h₁ h₂ x => by rw [Subalgebra.coe_add, TensorProduct.add_tmul])
      (fun c h x => by
        rw [Subalgebra.coe_smul, ← algebraMap_smul E3 c (h : L3),
          TensorProduct.smul_tmul', algebraMap_smul])
      (fun h x₁ x₂ => by rw [map_add, TensorProduct.tmul_add])
      (fun c h x => by rw [map_smul, TensorProduct.tmul_smul]))

private noncomputable def lift3RC :
    (L3 ⊗[E3] (L3 ⊗[E3] L3)) →ₗ[E3] Complexify (H3 ⊗[Q3] (H3 ⊗[Q3] H3)) :=
  TensorProduct.lift
    (LinearMap.compl₁₂ (complexifyTensor (V := H3) (W := H3 ⊗[Q3] H3)) projC lift2C)

private noncomputable def re3R :
    (L3 ⊗[E3] (L3 ⊗[E3] L3)) →ₗ[Q3] (H3 ⊗[Q3] (H3 ⊗[Q3] H3)) where
  toFun z := (lift3RC z).re
  map_add' z₁ z₂ := by rw [map_add]; rfl
  map_smul' c z := by
    rw [← algebraMap_smul E3 c z, map_smul]
    change c • (lift3RC z).re - (0 : Q3) • (lift3RC z).im = c • (lift3RC z).re
    simp

private lemma re3R_iota3R (x : H3 ⊗[Q3] (H3 ⊗[Q3] H3)) : re3R (iota3R x) = x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro h₁ y
    change projRe (h₁ : L3) ⊗ₜ[Q3] (lift2C (iota2Alg y)).re -
      projIm (h₁ : L3) ⊗ₜ[Q3] (lift2C (iota2Alg y)).im = h₁ ⊗ₜ[Q3] y
    rw [projRe_H3, projIm_H3, lift2C_iota2Alg]
    simp
  · intro a b ha hb; rw [map_add, map_add, ha, hb]

private lemma iota3R_injective : Function.Injective iota3R :=
  Function.LeftInverse.injective re3R_iota3R

private noncomputable instance instCoalgebraH3 : Coalgebra Q3 H3 where
  comul := comulH3
  counit := counitH3
  coassoc := by
    apply LinearMap.ext
    intro h
    apply iota3R_injective
    have hL : iota3R (TensorProduct.assoc Q3 H3 H3 H3 ((comulH3.rTensor H3) (comulH3 h))) =
        TensorProduct.assoc E3 L3 L3 L3
          (((Coalgebra.comul (R := E3) (A := L3)).rTensor L3)
            (Coalgebra.comul (R := E3) (h : L3))) := by
      rw [← iota2Alg_comulH3 h]
      generalize comulH3 h = x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · rw [map_zero (comulH3.rTensor H3), LinearEquiv.map_zero, map_zero iota3R,
          map_zero iota2Alg, map_zero ((Coalgebra.comul (R := E3) (A := L3)).rTensor L3),
          LinearEquiv.map_zero]
      · intro h₁ h₂
        simp only [LinearMap.rTensor_tmul, iota2Alg_tmul, ← iota2Alg_comulH3 h₁]
        generalize comulH3 h₁ = y
        refine TensorProduct.induction_on y ?_ ?_ ?_
        · rw [map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
            LinearEquiv.map_zero, LinearEquiv.map_zero, map_zero]
        · intro a b
          simp [iota2Alg_tmul, iota3R]
        · intro u v hu hv
          simp only [map_add, TensorProduct.add_tmul, hu, hv]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    have hR : iota3R ((comulH3.lTensor H3) (comulH3 h)) =
        ((Coalgebra.comul (R := E3) (A := L3)).lTensor L3)
          (Coalgebra.comul (R := E3) (h : L3)) := by
      rw [← iota2Alg_comulH3 h]
      generalize comulH3 h = x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro h₁ h₂
        simp only [LinearMap.lTensor_tmul, iota2Alg_tmul, ← iota2Alg_comulH3 h₂, iota3R,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    exact hL.trans ((Coalgebra.coassoc_apply (R := E3) (h : L3)).trans hR.symm)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro h
    apply (TensorProduct.lid Q3 H3).injective
    apply Subtype.ext
    have hL : ((TensorProduct.lid Q3 H3) ((counitH3.rTensor H3) (comulH3 h)) : L3) =
        (TensorProduct.lid E3 L3)
          (((Coalgebra.counit (R := E3) (A := L3)).rTensor L3)
            (Coalgebra.comul (R := E3) (h : L3))) := by
      rw [← iota2Alg_comulH3 h]
      generalize comulH3 h = x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro h₁ h₂
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, iota2Alg_tmul,
          ← algebraMap_counitH3]
        rw [Subalgebra.coe_smul, algebraMap_smul]
      · intro u v hu hv
        simp only [map_add, Subalgebra.coe_add, hu, hv]
    change ((TensorProduct.lid Q3 H3) ((counitH3.rTensor H3) (comulH3 h)) : L3) = _
    rw [hL, Coalgebra.rTensor_counit_comul (R := E3) (h : L3)]
    simp
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro h
    apply (TensorProduct.rid Q3 H3).injective
    apply Subtype.ext
    have hL : ((TensorProduct.rid Q3 H3) ((counitH3.lTensor H3) (comulH3 h)) : L3) =
        (TensorProduct.rid E3 L3)
          (((Coalgebra.counit (R := E3) (A := L3)).lTensor L3)
            (Coalgebra.comul (R := E3) (h : L3))) := by
      rw [← iota2Alg_comulH3 h]
      generalize comulH3 h = x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro h₁ h₂
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, iota2Alg_tmul,
          ← algebraMap_counitH3]
        rw [Subalgebra.coe_smul, algebraMap_smul]
      · intro u v hu hv
        simp only [map_add, Subalgebra.coe_add, hu, hv]
    change ((TensorProduct.rid Q3 H3) ((counitH3.lTensor H3) (comulH3 h)) : L3) = _
    rw [hL, Coalgebra.lTensor_counit_comul (R := E3) (h : L3)]
    simp

private noncomputable instance instBialgebraH3 : Bialgebra Q3 H3 :=
  Bialgebra.mk' Q3 H3
    (by
      change (Coalgebra.counit (R := E3) (1 : L3)).re = 1
      rw [Bialgebra.counit_one]; rfl)
    (fun {a b} => by
      have ha := algebraMap_counitH3 a
      have hb := algebraMap_counitH3 b
      have hab := algebraMap_counitH3 (a * b)
      have hmul : algebraMap Q3 E3 (counitH3 (a * b)) =
          algebraMap Q3 E3 (counitH3 a * counitH3 b) := by
        rw [hab, map_mul, ha, hb, ← Bialgebra.counit_mul]; rfl
      exact congrArg E3.re hmul)
    (by
      apply iota2Alg_injective
      change iota2Alg (comulH3 1) = iota2Alg 1
      rw [iota2Alg_comulH3, map_one]
      exact Bialgebra.comul_one)
    (fun {a b} => by
      apply iota2Alg_injective
      change iota2Alg (comulH3 (a * b)) = iota2Alg (comulH3 a * comulH3 b)
      rw [iota2Alg_comulH3, map_mul, iota2Alg_comulH3, iota2Alg_comulH3]
      exact Bialgebra.comul_mul (a : L3) (b : L3))

private lemma antipode_tauL3 (f : L3) :
    HopfAlgebra.antipode E3 (tauL3 f) = tauL3 (HopfAlgebra.antipode E3 f) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add k c f' _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih, tauL3_single,
      AddMonoidAlgebra.antipode_single, AddMonoidAlgebra.antipode_single, tauL3_single,
      CommSemiring.antipode_eq_id, LinearMap.id_apply, LinearMap.id_apply, swap2.map_neg]

private noncomputable def antipodeH3 : H3 →ₐ[Q3] H3 where
  toFun h := ⟨HopfAlgebra.antipode E3 (h : L3), by
    change tauL3 (HopfAlgebra.antipode E3 (h : L3)) = HopfAlgebra.antipode E3 (h : L3)
    rw [← antipode_tauL3, h.2]⟩
  map_one' := Subtype.ext (HopfAlgebra.antipode_one (R := E3))
  map_mul' a b := Subtype.ext (by
    change HopfAlgebra.antipode E3 ((a : L3) * (b : L3)) = _
    rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]; rfl)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by
    change HopfAlgebra.antipode E3 (algebraMap Q3 L3 c) = algebraMap Q3 L3 c
    have hsm : algebraMap Q3 L3 c = algebraMap Q3 E3 c • (1 : L3) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [hsm, map_smul, HopfAlgebra.antipode_one])

private noncomputable instance instHopfAlgebraH3 : HopfAlgebra Q3 H3 :=
  HopfAlgebra.ofAlgHom antipodeH3
    (by
      apply AlgHom.ext; intro h; apply Subtype.ext
      have hL : ((Algebra.TensorProduct.lift antipodeH3 (.id Q3 H3) fun _ => Commute.all _)
          (comulH3 h) : L3) =
          LinearMap.mul' E3 L3
            ((HopfAlgebra.antipode E3).rTensor L3 (Coalgebra.comul (R := E3) (h : L3))) := by
        rw [← iota2Alg_comulH3 h]
        generalize comulH3 h = x
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · simp
        · intro a b; simp [iota2Alg_tmul, antipodeH3]
        · intro u v hu hv; simp only [map_add, Subalgebra.coe_add, hu, hv]
      change ((Algebra.TensorProduct.lift antipodeH3 (.id Q3 H3) fun _ => Commute.all _)
          (comulH3 h) : L3) = algebraMap Q3 L3 (counitH3 h)
      rw [hL, HopfAlgebra.mul_antipode_rTensor_comul_apply, ← algebraMap_counitH3]
      rfl)
    (by
      apply AlgHom.ext; intro h; apply Subtype.ext
      have hL : ((Algebra.TensorProduct.lift (.id Q3 H3) antipodeH3 fun _ _ => Commute.all _ _)
          (comulH3 h) : L3) =
          LinearMap.mul' E3 L3
            ((HopfAlgebra.antipode E3).lTensor L3 (Coalgebra.comul (R := E3) (h : L3))) := by
        rw [← iota2Alg_comulH3 h]
        generalize comulH3 h = x
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · simp
        · intro a b; simp [iota2Alg_tmul, antipodeH3]
        · intro u v hu hv; simp only [map_add, Subalgebra.coe_add, hu, hv]
      change ((Algebra.TensorProduct.lift (.id Q3 H3) antipodeH3 fun _ _ => Commute.all _ _)
          (comulH3 h) : L3) = algebraMap Q3 L3 (counitH3 h)
      rw [hL, HopfAlgebra.mul_antipode_lTensor_comul_apply, ← algebraMap_counitH3]
      rfl)

private lemma isAlgebraicTorus_H3 : IsAlgebraicTorus Q3 H3 := by
  have : FiniteDimensional Q3 E3 := finiteDimensional_E3
  have : Algebra.IsSeparable Q3 E3 := inferInstance
  refine ⟨2, E3, inferInstance, inferInstance, by norm_num, inferInstance, inferInstance,
    splitEquiv, ?_, ?_⟩
  · intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp
    · intro c h
      rw [splitEquiv_tmul, TensorProduct.counit_tmul]
      change Coalgebra.counit (R := E3) (c • (h : L3)) = counitH3 h • c
      rw [map_smul, ← algebraMap_counitH3, smul_eq_mul, Algebra.smul_def, mul_comm]
    · intro a b ha hb; simp only [map_add, ha, hb]
  · intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp
    · intro c h
      rw [splitEquiv_tmul, TensorProduct.comul_tmul]
      change Coalgebra.comul (R := E3) (c • (h : L3)) =
        (Algebra.TensorProduct.map splitEquiv.toAlgHom splitEquiv.toAlgHom)
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm Q3 E3 Q3 E3 E3 E3 H3 H3
            ((Coalgebra.comul (R := E3) c) ⊗ₜ[Q3] (comulH3 h)))
      rw [comul_E3 c, map_smul, ← iota2Alg_comulH3 h]
      generalize comulH3 h = y
      refine TensorProduct.induction_on y ?_ ?_ ?_
      · rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero, map_zero, smul_zero]
      · intro h₁ h₂
        simp only [iota2Alg_tmul,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
          Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul']
        change (c • (h₁ : L3)) ⊗ₜ[E3] (h₂ : L3) =
          splitEquiv (c ⊗ₜ[Q3] h₁) ⊗ₜ[E3] splitEquiv ((1 : E3) ⊗ₜ[Q3] h₂)
        rw [splitEquiv_tmul, splitEquiv_tmul, one_smul]
      · intro u v hu hv
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, map_add, map_add, smul_add, hu, hv]
    · intro a b ha hb; simp only [map_add, ha, hb]

-- ---- Algebraic character lattice `GroupLike Q3 H3 ≅ ℤ` ----

private lemma groupLike_L3_eq_single (f : L3) (hf : IsGroupLikeElem E3 f) :
    ∃ k : Lat2, f = AddMonoidAlgebra.single k 1 := by
  let coeffPair (a b : Lat2) : (L3 ⊗[E3] L3) →ₗ[E3] E3 :=
    TensorProduct.lift
      (LinearMap.mk₂ E3 (fun u v : L3 => u.coeff a * v.coeff b)
        (fun u₁ u₂ v => by simp [add_mul])
        (fun c u v => by simp [mul_assoc])
        (fun u v₁ v₂ => by simp [mul_add])
        (fun c u v => by simp [mul_left_comm]))
  have hcp : ∀ a b : Lat2, f.coeff a * f.coeff b = if a = b then f.coeff a else 0 := fun a b => by
    have h1 : coeffPair a b (f ⊗ₜ[E3] f) = f.coeff a * f.coeff b := rfl
    have h2 : ∀ g : L3, coeffPair a b (Coalgebra.comul (R := E3) g) =
        if a = b then g.coeff a else 0 := fun g => by
      induction g using AddMonoidAlgebra.induction with
      | zero => simp
      | single_add k c f' _ _ ih =>
        rw [map_add, map_add, ih, comul_single_L3, map_smul]
        have hsing : coeffPair a b (AddMonoidAlgebra.single k (1 : E3) ⊗ₜ[E3]
            AddMonoidAlgebra.single k (1 : E3)) = if k = a ∧ k = b then 1 else 0 := by
          change (AddMonoidAlgebra.single k (1 : E3)).coeff a *
            (AddMonoidAlgebra.single k (1 : E3)).coeff b = _
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases hka : k = a <;> by_cases hkb : k = b <;> simp [hka, hkb]
        rw [hsing, smul_eq_mul, mul_ite, mul_one, mul_zero]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hab : a = b
        · subst hab
          by_cases hka : k = a <;> simp [hka]
        · have hne : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
          simp [hab, hne]
    rw [← h1, ← hf.comul_eq_tmul_self, h2 f]
  have hne : f.coeff ≠ 0 := by
    intro h0
    have hf0 : f = 0 := by ext k; exact congrFun (congrArg DFunLike.coe h0) k
    have := hf.counit_eq_one; rw [hf0, map_zero] at this; exact zero_ne_one this
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hk₀_ne : f.coeff k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
  have hfk₀ : f.coeff k₀ = 1 := by
    have h := hcp k₀ k₀
    simp only [↓reduceIte] at h
    exact mul_right_cancel₀ hk₀_ne (h.trans (one_mul (f.coeff k₀)).symm)
  refine ⟨k₀, ?_⟩
  ext k
  by_cases hk : k = k₀
  · subst hk; simp [hfk₀]
  · have h := hcp k k₀
    rw [if_neg hk, hfk₀, mul_one] at h
    simp [h, Ne.symm hk]

private noncomputable def normCharH3 : GroupLike Q3 H3 :=
  ⟨⟨AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3), by
      change tauL3 (AddMonoidAlgebra.single ![1, 1] 1) = AddMonoidAlgebra.single ![1, 1] 1
      have hs : swap2 ![1, 1] = ![1, 1] := by ext i; fin_cases i <;> rfl
      rw [tauL3_single, map_one, hs]⟩,
    { counit_eq_one := by
        change (Coalgebra.counit (R := E3)
          (AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3))).re = 1
        rw [AddMonoidAlgebra.counit_single, Bialgebra.counit_one, E3_one_re]
      comul_eq_tmul_self := by
        apply iota2Alg_injective
        change iota2Alg (comulH3 _) = _
        rw [iota2Alg_comulH3, iota2Alg_tmul]
        change Coalgebra.comul (R := E3) (AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3)) = _
        rw [comul_single_L3, one_smul] }⟩

private lemma normCharH3_zpow_coe (n : ℤ) :
    ((normCharH3 ^ n).1 : L3) = AddMonoidAlgebra.single ![n, n] 1 := by
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero]
    change (1 : L3) = AddMonoidAlgebra.single ![0, 0] 1
    have : (![0, 0] : Lat2) = 0 := by ext i; fin_cases i <;> rfl
    rw [this]; rfl
  | succ m ih =>
    rw [zpow_add, zpow_one]
    change ((normCharH3 ^ (m : ℤ)).1 : L3) * (normCharH3.1 : L3) = _
    rw [ih]
    change AddMonoidAlgebra.single ![(m : ℤ), (m : ℤ)] (1 : E3) *
      AddMonoidAlgebra.single ![1, 1] 1 = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext i; fin_cases i <;> simp
  | pred m ih =>
    rw [zpow_sub, zpow_one]
    change ((normCharH3 ^ (-(m : ℤ))).1 : L3) * ((normCharH3⁻¹).1 : L3) = _
    rw [ih]
    have hinv : ((normCharH3⁻¹).1 : L3) = AddMonoidAlgebra.single ![-1, -1] 1 := by
      change HopfAlgebra.antipode E3 (AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3)) = _
      rw [AddMonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]
      congr 1; ext i; fin_cases i <;> simp
    rw [hinv, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext i; fin_cases i <;> simp <;> ring

private lemma groupLike_H3_eq_zpow (ν : GroupLike Q3 H3) :
    ∃ a : ℤ, ν = normCharH3 ^ a := by
  have hgl : IsGroupLikeElem E3 (ν.1 : L3) :=
    { counit_eq_one := by
        have hc : counitH3 ν.1 = 1 := ν.2.counit_eq_one
        rw [← algebraMap_counitH3, hc, map_one]
      comul_eq_tmul_self := by
        have hd : comulH3 ν.1 = ν.1 ⊗ₜ[Q3] ν.1 := ν.2.comul_eq_tmul_self
        rw [← iota2Alg_comulH3, hd, iota2Alg_tmul] }
  obtain ⟨k, hk⟩ := groupLike_L3_eq_single (ν.1 : L3) hgl
  have hswap : swap2 k = k := by
    have htau := ν.1.2
    change tauL3 (ν.1 : L3) = (ν.1 : L3) at htau
    rw [hk, tauL3_single, map_one] at htau
    have hval := congrArg (fun f : L3 => f.coeff (swap2 k)) htau
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at hval
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hval
    exact one_ne_zero hval
  have hk01 : k 1 = k 0 := by
    have := congrFun hswap 0
    simpa [swap2] using this
  refine ⟨k 0, ?_⟩
  apply GroupLike.ext; apply Subtype.ext
  rw [normCharH3_zpow_coe, hk]
  congr 1; ext i; fin_cases i
  · rfl
  · exact hk01

private lemma isCharBasis_normCharH3 :
    IsCharBasis (r := 1) (fun _ : Fin 1 => normCharH3) := by
  constructor
  · intro m₁ m₂ h
    ext i; fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h
    have h' := congrArg (fun ν : GroupLike Q3 H3 => (ν.1 : L3).coeff ![m₁ 0, m₁ 0]) h
    rw [normCharH3_zpow_coe, normCharH3_zpow_coe] at h'
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at h'
    by_contra hne
    have hne' : (![m₂ 0, m₂ 0] : Lat2) ≠ ![m₁ 0, m₁ 0] := fun heq => hne (congrFun heq 0).symm
    rw [if_neg hne'] at h'
    exact one_ne_zero h'
  · intro ν
    obtain ⟨a, rfl⟩ := groupLike_H3_eq_zpow ν
    exact ⟨fun _ => a, by simp⟩

-- ---- Points model `E3ˣ ≃ₜ (H3 →ₐ[Q3] Q3)` ----

private noncomputable def evalL3 (z : E3ˣ) : L3 →ₐ[E3] E3 :=
  AddMonoidAlgebra.lift E3 E3 Lat2
    { toFun := fun k => (z : E3) ^ (k.toAdd 0) * (conjE3 (z : E3)) ^ (k.toAdd 1)
      map_one' := by simp
      map_mul' := fun k₁ k₂ => by
        change (z : E3) ^ (k₁.toAdd 0 + k₂.toAdd 0) *
            (conjE3 (z : E3)) ^ (k₁.toAdd 1 + k₂.toAdd 1) =
          ((z : E3) ^ (k₁.toAdd 0) * (conjE3 (z : E3)) ^ (k₁.toAdd 1)) *
          ((z : E3) ^ (k₂.toAdd 0) * (conjE3 (z : E3)) ^ (k₂.toAdd 1))
        have hz : (z : E3) ≠ 0 := z.ne_zero
        have hcz : conjE3 (z : E3) ≠ 0 :=
          fun h => hz (conjE3.injective (h.trans (map_zero _).symm))
        rw [zpow_add₀ hz, zpow_add₀ hcz]; ring }

private lemma evalL3_single (z : E3ˣ) (k : Lat2) (c : E3) :
    evalL3 z (AddMonoidAlgebra.single k c) =
      c * ((z : E3) ^ (k 0) * (conjE3 (z : E3)) ^ (k 1)) := by
  dsimp [evalL3]
  simp [AddMonoidAlgebra.lift_single]

private lemma evalL3_tauL3 (z : E3ˣ) (f : L3) :
    evalL3 z (tauL3 f) = conjE3 (evalL3 z f) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add k c f' _ _ ih =>
    rw [map_add, map_add, map_add, map_add, ih, tauL3_single, evalL3_single, evalL3_single]
    have hs0 : swap2 k 0 = k 1 := rfl
    have hs1 : swap2 k 1 = k 0 := rfl
    rw [hs0, hs1]
    simp only [map_mul, map_zpow₀, conjE3_conjE3]
    ring

private lemma evalL3_H3_im_zero (z : E3ˣ) (h : H3) : (evalL3 z (h : L3)).im = 0 := by
  have hfix : conjE3 (evalL3 z (h : L3)) = evalL3 z (h : L3) := by
    rw [← evalL3_tauL3, h.2]
  have him := congrArg E3.im hfix
  change -(evalL3 z (h : L3)).im = (evalL3 z (h : L3)).im at him
  have h0 : (evalL3 z (h : L3)).im + (evalL3 z (h : L3)).im = 0 := by
    nth_rw 1 [← him]
    exact neg_add_cancel _
  rw [← two_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

private lemma algebraMap_evalL3_re (z : E3ˣ) (h : H3) :
    algebraMap Q3 E3 (evalL3 z (h : L3)).re = evalL3 z (h : L3) :=
  E3.ext rfl (evalL3_H3_im_zero z h).symm

private noncomputable def ptsFun (z : E3ˣ) : H3 →ₐ[Q3] Q3 where
  toFun h := (evalL3 z (h : L3)).re
  map_one' := by change (evalL3 z 1).re = 1; rw [map_one]; rfl
  map_mul' a b := by
    have ha := algebraMap_evalL3_re z a
    have hb := algebraMap_evalL3_re z b
    have hab := algebraMap_evalL3_re z (a * b)
    have hmul : algebraMap Q3 E3 (evalL3 z ((a * b : H3) : L3)).re =
        algebraMap Q3 E3 ((evalL3 z (a : L3)).re * (evalL3 z (b : L3)).re) := by
      rw [hab, map_mul, ha, hb, ← map_mul]; rfl
    exact congrArg E3.re hmul
  map_zero' := by change (evalL3 z 0).re = 0; rw [map_zero]; rfl
  map_add' a b := by
    change (evalL3 z ((a : L3) + (b : L3))).re = _; rw [map_add]; rfl
  commutes' c := by
    change (evalL3 z (algebraMap Q3 L3 c)).re = c
    rw [show algebraMap Q3 L3 c = algebraMap E3 L3 (algebraMap Q3 E3 c) from rfl,
      AlgHom.commutes]
    rfl

private noncomputable def ptsInv (φ : H3 →ₐ[Q3] Q3) : E3ˣ :=
  let φE : L3 →ₐ[E3] E3 :=
    (Algebra.TensorProduct.lift (AlgHom.id E3 E3)
      ((Algebra.ofId Q3 E3).comp φ) (fun _ _ => Commute.all _ _)).comp splitEquiv.symm.toAlgHom
  let z : E3 := φE (AddMonoidAlgebra.single (![1, 0] : Lat2) 1)
  let zinv : E3 := φE (AddMonoidAlgebra.single (![-1, 0] : Lat2) 1)
  { val := z
    inv := zinv
    val_inv := by
      dsimp [z, zinv]
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
      have : (![1, 0] : Lat2) + ![-1, 0] = 0 := by ext i; fin_cases i <;> simp
      rw [this]; exact map_one φE
    inv_val := by
      dsimp [z, zinv]
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
      have : (![-1, 0] : Lat2) + ![1, 0] = 0 := by ext i; fin_cases i <;> simp
      rw [this]; exact map_one φE }

private lemma ptsInv_ptsFun (z : E3ˣ) : ptsInv (ptsFun z) = z := by
  apply Units.ext
  set φE : L3 →ₐ[E3] E3 :=
    (Algebra.TensorProduct.lift (AlgHom.id E3 E3)
      ((Algebra.ofId Q3 E3).comp (ptsFun z)) (fun _ _ => Commute.all _ _)).comp
      splitEquiv.symm.toAlgHom
  have hφE : φE = evalL3 z := by
    apply AlgHom.ext; intro f
    dsimp [φE]
    rw [splitEquiv_symm_apply, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul]
    change (1 : E3) * algebraMap Q3 E3 (evalL3 z (projRe f : L3)).re +
      E3.i * algebraMap Q3 E3 (evalL3 z (projIm f : L3)).re = evalL3 z f
    rw [algebraMap_evalL3_re, algebraMap_evalL3_re, one_mul, ← smul_eq_mul, ← map_smul,
      ← map_add, projRe_add_i_projIm]
  change φE (AddMonoidAlgebra.single (![1, 0] : Lat2) 1) = (z : E3)
  rw [hφE, evalL3_single]
  simp

private lemma ptsFun_ptsInv (φ : H3 →ₐ[Q3] Q3) : ptsFun (ptsInv φ) = φ := by
  let φE : L3 →ₐ[E3] E3 :=
    (Algebra.TensorProduct.lift (AlgHom.id E3 E3)
      ((Algebra.ofId Q3 E3).comp φ) (fun _ _ => Commute.all _ _)).comp splitEquiv.symm.toAlgHom
  have hφE_apply : ∀ f : L3,
      φE f = (1 : E3) * algebraMap Q3 E3 (φ (projRe f)) +
        E3.i * algebraMap Q3 E3 (φ (projIm f)) := fun f => by
    dsimp [φE]
    rw [splitEquiv_symm_apply, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul]
    rfl
  have hφE_H3 : ∀ h : H3, φE (h : L3) = algebraMap Q3 E3 (φ h) := fun h => by
    rw [hφE_apply, projRe_H3, projIm_H3, map_zero, map_zero, mul_zero, add_zero, one_mul]
  have hφE_tau : ∀ f : L3, φE (tauL3 f) = conjE3 (φE f) := fun f => by
    have hre : projRe (tauL3 f) = projRe f := by
      apply Subtype.ext; dsimp [projRe]; rw [tauL3_invol, add_comm]
    have him : projIm (tauL3 f) = -projIm f := by
      apply Subtype.ext; dsimp [projIm]
      have h1 : E3.i • tauL3 f = -tauL3 (E3.i • f) := by
        rw [tauL3_smul_E3, conjE3_i, neg_smul, neg_neg]
      rw [h1, map_neg, tauL3_invol, ← neg_add, smul_neg, add_comm]
    rw [hφE_apply, hφE_apply, hre, him, map_neg, map_neg, map_add, map_mul, map_mul, map_one,
      conjE3_i, conjE3.commutes, conjE3.commutes]
    ring
  have hφE_eq : φE = evalL3 (ptsInv φ) := by
    let u1 : L3ˣ :=
      Units.mk (AddMonoidAlgebra.single (![1, 0] : Lat2) (1 : E3))
        (AddMonoidAlgebra.single (![-1, 0] : Lat2) 1)
        (by rw [AddMonoidAlgebra.single_mul_single, one_mul]
            have : (![1, 0] : Lat2) + ![-1, 0] = 0 := by ext i; fin_cases i <;> simp
            rw [this]; rfl)
        (by rw [AddMonoidAlgebra.single_mul_single, one_mul]
            have : (![-1, 0] : Lat2) + ![1, 0] = 0 := by ext i; fin_cases i <;> simp
            rw [this]; rfl)
    let u2 : L3ˣ :=
      Units.mk (AddMonoidAlgebra.single (![0, 1] : Lat2) (1 : E3))
        (AddMonoidAlgebra.single (![0, -1] : Lat2) 1)
        (by rw [AddMonoidAlgebra.single_mul_single, one_mul]
            have : (![0, 1] : Lat2) + ![0, -1] = 0 := by ext i; fin_cases i <;> simp
            rw [this]; rfl)
        (by rw [AddMonoidAlgebra.single_mul_single, one_mul]
            have : (![0, -1] : Lat2) + ![0, 1] = 0 := by ext i; fin_cases i <;> simp
            rw [this]; rfl)
    have hu1 : ∀ n : ℤ, ((u1 ^ n : L3ˣ) : L3) = AddMonoidAlgebra.single ![n, 0] 1 := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Units.val_one]
        have : (![0, 0] : Lat2) = 0 := by ext i; fin_cases i <;> rfl
        rw [this]; rfl
      | succ m ih =>
        rw [zpow_add, zpow_one, Units.val_mul, ih]
        change AddMonoidAlgebra.single ![(m : ℤ), 0] (1 : E3) *
          AddMonoidAlgebra.single ![1, 0] 1 = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; ext i; fin_cases i <;> simp
      | pred m ih =>
        rw [zpow_sub, zpow_one, Units.val_mul, ih]
        change AddMonoidAlgebra.single ![-(m : ℤ), 0] (1 : E3) *
          AddMonoidAlgebra.single ![-1, 0] 1 = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; ext i; fin_cases i
        · simp; ring
        · simp
    have hu2 : ∀ n : ℤ, ((u2 ^ n : L3ˣ) : L3) = AddMonoidAlgebra.single ![0, n] 1 := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Units.val_one]
        have : (![0, 0] : Lat2) = 0 := by ext i; fin_cases i <;> rfl
        rw [this]; rfl
      | succ m ih =>
        rw [zpow_add, zpow_one, Units.val_mul, ih]
        change AddMonoidAlgebra.single ![0, (m : ℤ)] (1 : E3) *
          AddMonoidAlgebra.single ![0, 1] 1 = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; ext i; fin_cases i <;> simp
      | pred m ih =>
        rw [zpow_sub, zpow_one, Units.val_mul, ih]
        change AddMonoidAlgebra.single ![0, -(m : ℤ)] (1 : E3) *
          AddMonoidAlgebra.single ![0, -1] 1 = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; ext i; fin_cases i
        · simp
        · simp; ring
    have hmap_u1 : Units.map φE.toMonoidHom u1 = ptsInv φ := by
      apply Units.ext; rfl
    have hmap_u2 : Units.map φE.toMonoidHom u2 = Units.map conjE3.toMonoidHom (ptsInv φ) := by
      apply Units.ext
      change φE (AddMonoidAlgebra.single (![0, 1] : Lat2) 1) =
        conjE3 (φE (AddMonoidAlgebra.single (![1, 0] : Lat2) 1))
      have htau : tauL3 (AddMonoidAlgebra.single (![1, 0] : Lat2) (1 : E3)) =
          AddMonoidAlgebra.single (![0, 1] : Lat2) 1 := by
        have hs : swap2 ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> rfl
        rw [tauL3_single, map_one, hs]
      rw [← htau, hφE_tau]
    apply AlgHom.ext; intro f
    induction f using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add k c f' _ _ ih =>
      rw [map_add, map_add, ih]
      congr 1
      have hdecomp : AddMonoidAlgebra.single k c =
          c • (((u1 ^ (k 0) : L3ˣ) : L3) * ((u2 ^ (k 1) : L3ˣ) : L3)) := by
        rw [hu1, hu2, AddMonoidAlgebra.single_mul_single, one_mul,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        congr 1; ext i; fin_cases i <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_smul, map_mul, evalL3_single, smul_eq_mul]
      congr 1
      have h1 : φE ((u1 ^ (k 0) : L3ˣ) : L3) = (ptsInv φ : E3) ^ (k 0) := by
        have h := congrArg Units.val (map_zpow (Units.map φE.toMonoidHom) u1 (k 0))
        rw [hmap_u1, Units.coe_map, Units.val_zpow_eq_zpow_val] at h
        exact h
      have h2 : φE ((u2 ^ (k 1) : L3ˣ) : L3) = (conjE3 (ptsInv φ : E3)) ^ (k 1) := by
        have h := congrArg Units.val (map_zpow (Units.map φE.toMonoidHom) u2 (k 1))
        rw [hmap_u2, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
        exact h
      rw [h1, h2]
  apply AlgHom.ext; intro h
  change (evalL3 (ptsInv φ) (h : L3)).re = φ h
  rw [← hφE_eq, hφE_H3 h]
  rfl

private noncomputable def ptsHomeo : @Homeomorph E3ˣ (H3 →ₐ[Q3] Q3) _ (pointTop Q3 H3) :=
  letI : TopologicalSpace (H3 →ₐ[Q3] Q3) := pointTop Q3 H3
  { toFun := ptsFun
    invFun := ptsInv
    left_inv := ptsInv_ptsFun
    right_inv := ptsFun_ptsInv
    continuous_toFun := by
      rw [continuous_induced_rng]
      rw [continuous_pi_iff]
      intro h
      have hcont : Continuous (fun z : E3ˣ => evalL3 z (h : L3)) := by
        induction (h : L3) using AddMonoidAlgebra.induction with
        | zero => simpa using continuous_const
        | single_add k c f' _ _ ih =>
          have hsing : Continuous (fun z : E3ˣ => evalL3 z (AddMonoidAlgebra.single k c)) := by
            simp_rw [evalL3_single]
            have hpow1 : Continuous (fun z : E3ˣ => (z : E3) ^ (k 0)) := by
              have : (fun z : E3ˣ => (z : E3) ^ (k 0)) =
                  (fun z : E3ˣ => ((z ^ (k 0) : E3ˣ) : E3)) := by
                ext z; simp
              rw [this]
              exact Units.continuous_val.comp (continuous_zpow (k 0))
            have hpow2 : Continuous (fun z : E3ˣ => (conjE3 (z : E3)) ^ (k 1)) := by
              let conjU : E3ˣ →* E3ˣ := Units.map conjE3.toMonoidHom
              have hconjU : Continuous conjU := by
                rw [Units.continuous_iff]
                have hc : Continuous conjE3 :=
                  E3.continuous_mk E3.continuous_re E3.continuous_im.neg
                exact ⟨hc.comp Units.continuous_val, hc.comp Units.continuous_coe_inv⟩
              have : (fun z : E3ˣ => (conjE3 (z : E3)) ^ (k 1)) =
                  (fun z : E3ˣ => (((conjU z) ^ (k 1) : E3ˣ) : E3)) := by
                ext z; simp [conjU]
              rw [this]
              exact Units.continuous_val.comp ((continuous_zpow (k 1)).comp hconjU)
            exact continuous_const.mul (hpow1.mul hpow2)
          simp_rw [map_add]
          exact hsing.add ih
      exact E3.continuous_re.comp hcont
    continuous_invFun := by
      rw [Units.continuous_iff]
      have hev : ∀ h : H3, @Continuous (H3 →ₐ[Q3] Q3) Q3 (pointTop Q3 H3) _ (fun φ => φ h) :=
        fun h => (continuous_apply h).comp continuous_induced_dom
      have hmk : ∀ (f : L3) (φ : H3 →ₐ[Q3] Q3),
          ((Algebra.TensorProduct.lift (AlgHom.id E3 E3)
            ((Algebra.ofId Q3 E3).comp φ) (fun _ _ => Commute.all _ _)).comp
            splitEquiv.symm.toAlgHom) f = E3.mk (φ (projRe f)) (φ (projIm f)) := fun f φ => by
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, splitEquiv_symm_apply,
          map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        apply E3.ext
        · change 1 * φ (projRe f) - 0 * 0 + (0 * φ (projIm f) - 1 * 0) = φ (projRe f); ring
        · change (1 * 0 + 0 * φ (projRe f)) + (0 * 0 + 1 * φ (projIm f)) = φ (projIm f); ring
      constructor
      · change @Continuous (H3 →ₐ[Q3] Q3) E3 (pointTop Q3 H3) _ (fun φ => (ptsInv φ).val)
        simp_rw [show ∀ φ, (ptsInv φ).val =
          E3.mk (φ (projRe (AddMonoidAlgebra.single (![1, 0] : Lat2) 1)))
            (φ (projIm (AddMonoidAlgebra.single (![1, 0] : Lat2) 1))) from
          fun φ => hmk (AddMonoidAlgebra.single (![1, 0] : Lat2) 1) φ]
        exact E3.continuous_mk (hev _) (hev _)
      · change @Continuous (H3 →ₐ[Q3] Q3) E3 (pointTop Q3 H3) _ (fun φ => ((ptsInv φ)⁻¹).val)
        simp_rw [show ∀ φ, ((ptsInv φ)⁻¹).val =
          E3.mk (φ (projRe (AddMonoidAlgebra.single (![-1, 0] : Lat2) 1)))
            (φ (projIm (AddMonoidAlgebra.single (![-1, 0] : Lat2) 1))) from
          fun φ => hmk (AddMonoidAlgebra.single (![-1, 0] : Lat2) 1) φ]
        exact E3.continuous_mk (hev _) (hev _) }

private lemma isPointsModel_ptsHomeo : IsPointsModel ptsHomeo := by
  constructor
  · apply AlgHom.ext; intro h
    change (evalL3 1 (h : L3)).re = counitH3 h
    have hev1 : evalL3 1 (h : L3) = Coalgebra.counit (R := E3) (h : L3) := by
      induction (h : L3) using AddMonoidAlgebra.induction with
      | zero => simp
      | single_add k c f' _ _ ih =>
        rw [map_add, map_add, ih, evalL3_single, AddMonoidAlgebra.counit_single]
        simp
    rw [hev1]; rfl
  · intro z₁ z₂
    apply AlgHom.ext; intro h
    change (evalL3 (z₁ * z₂) (h : L3)).re = (pointMul (ptsFun z₁) (ptsFun z₂)) h
    have hmul_L : evalL3 (z₁ * z₂) (h : L3) =
        (Algebra.TensorProduct.lmul' E3)
          ((Algebra.TensorProduct.map (evalL3 z₁) (evalL3 z₂))
            (Coalgebra.comul (R := E3) (h : L3))) := by
      induction (h : L3) using AddMonoidAlgebra.induction with
      | zero => simp
      | single_add k c f' _ _ ih =>
        rw [map_add, map_add, map_add, map_add, ih, comul_single_L3,
          map_smul, map_smul, evalL3_single]
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          evalL3_single, one_mul, smul_eq_mul, Units.val_mul, map_mul]
        rw [mul_zpow, mul_zpow]
        ring
    have hrhs : algebraMap Q3 E3 ((pointMul (ptsFun z₁) (ptsFun z₂)) h) =
        (Algebra.TensorProduct.lmul' E3)
          ((Algebra.TensorProduct.map (evalL3 z₁) (evalL3 z₂))
            (Coalgebra.comul (R := E3) (h : L3))) := by
      dsimp [pointMul]
      change algebraMap Q3 E3 ((Algebra.TensorProduct.lmul' Q3)
          ((Algebra.TensorProduct.map (ptsFun z₁) (ptsFun z₂)) (comulH3 h))) = _
      rw [← iota2Alg_comulH3 h]
      generalize comulH3 h = x
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro h₁ h₂
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          iota2Alg_tmul, map_mul]
        change algebraMap Q3 E3 (evalL3 z₁ (h₁ : L3)).re *
          algebraMap Q3 E3 (evalL3 z₂ (h₂ : L3)).re = _
        rw [algebraMap_evalL3_re, algebraMap_evalL3_re]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    have heq : algebraMap Q3 E3 (evalL3 (z₁ * z₂) (h : L3)).re =
        algebraMap Q3 E3 ((pointMul (ptsFun z₁) (ptsFun z₂)) h) := by
      rw [algebraMap_evalL3_re, hmul_L, ← hrhs]
    exact congrArg E3.re heq

private lemma evalChar_normCharH3 (z : E3ˣ) :
    (evalChar ptsHomeo normCharH3 z : Q3) = (z : E3).re ^ 2 + (z : E3).im ^ 2 := by
  change (evalL3 z (AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3))).re = _
  rw [evalL3_single]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, one_mul, mul_conjE3]
  rfl

-- ---- Disproof of Q1 ----

private lemma not_Q1 : ¬ Q1 := by
  intro hQ1
  have hnt : Nontrivial (GroupLike Q3 H3) := by
    refine ⟨⟨1, normCharH3, ?_⟩⟩
    intro h
    have h' := congrArg (fun ν : GroupLike Q3 H3 => (ν.1 : L3).coeff ![1, 1]) h
    have h1 : ((1 : GroupLike Q3 H3).1 : L3).coeff ![1, 1] = 0 := by
      change (AddMonoidAlgebra.single (0 : Lat2) (1 : E3)).coeff ![1, 1] = 0
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [if_neg]
      intro h0
      have := congrFun h0 0
      norm_num at this
    have h2 : (normCharH3.1 : L3).coeff ![1, 1] = 1 := by
      change (AddMonoidAlgebra.single (![1, 1] : Lat2) (1 : E3)).coeff ![1, 1] = 1
      simp
    rw [h1, h2] at h'
    exact zero_ne_one h'
  obtain ⟨β, hβ_eq, hβ_surj⟩ := hQ1 Q3 3 v3 isNonArchLocalField_Q3 H3 isAlgebraicTorus_H3 hnt
    E3ˣ ptsHomeo isPointsModel_ptsHomeo
  have h1mem : (1 : ℤ) ∈ Set.range (Function.uncurry β) := by rw [hβ_surj]; trivial
  obtain ⟨⟨ν, qg⟩, hqg⟩ := h1mem
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective qg
  dsimp [Function.uncurry] at hqg
  rw [hβ_eq] at hqg
  obtain ⟨a, rfl⟩ := groupLike_H3_eq_zpow ν
  have hev : evalChar ptsHomeo (normCharH3 ^ a) z = (evalChar ptsHomeo normCharH3 z) ^ a := by
    dsimp [evalChar]
    rw [map_zpow, map_zpow]
  rw [hev, v3_zpow] at hqg
  have hval_even : Even (v3 (evalChar ptsHomeo normCharH3 z)) := by
    change Even (evalChar ptsHomeo normCharH3 z : Q3).valuation
    rw [evalChar_normCharH3]
    apply q3_sq_add_sq_valuation_even
    by_contra h
    push Not at h
    exact z.ne_zero (E3.ext h.1 h.2)
  obtain ⟨m, hm⟩ := hval_even
  have heven1 : Even (1 : ℤ) := by
    rw [← hqg]
    exact ⟨-(a * m), by rw [hm]; ring⟩
  obtain ⟨k, hk⟩ := heven1
  omega

-- ---- Explicit order-4 quasi-character on `E3ˣ` for Disproof of Q2 ----

private def psiU9Idx (a b : ZMod 3) : Fin 4 :=
  if b = 0 then 0 else if a = 0 then 2 else if a = b then 1 else 3

private def addFin4 (x y : Fin 4) : Fin 4 :=
  ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩

private lemma psiU9Idx_mul (a b c d : ZMod 3) (h1 : a ≠ 0 ∨ b ≠ 0) (h2 : c ≠ 0 ∨ d ≠ 0) :
    psiU9Idx (a * c - b * d) (a * d + b * c) = addFin4 (psiU9Idx a b) (psiU9Idx c d) := by
  revert a b c d h1 h2; decide

private def iPow : Fin 4 → ℂˣ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Units.mk Complex.I (-Complex.I) (by simp) (by simp)
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => Units.mk (-Complex.I) Complex.I (by simp) (by simp)

private lemma iPow_add (x y : Fin 4) : iPow (addFin4 x y) = iPow x * iPow y := by
  apply Units.ext
  fin_cases x <;> fin_cases y <;> dsimp [addFin4, iPow] <;> simp [Complex.I_mul_I]

private def psiU9 (a b : ZMod 3) : ℂˣ := iPow (psiU9Idx a b)

private lemma psiU9_mul (a b c d : ZMod 3) (h1 : a ≠ 0 ∨ b ≠ 0) (h2 : c ≠ 0 ∨ d ≠ 0) :
    psiU9 (a * c - b * d) (a * d + b * c) = psiU9 a b * psiU9 c d := by
  rw [psiU9, psiU9, psiU9, psiU9Idx_mul a b c d h1 h2, iPow_add]

private noncomputable def valE3 (z : E3ˣ) : ℤ :=
  ((z : E3).re ^ 2 + (z : E3).im ^ 2).valuation / 2

private lemma valE3_mul (z w : E3ˣ) : valE3 (z * w) = valE3 z + valE3 w := by
  have hns_mul : ((z : E3) * (w : E3)).re ^ 2 + ((z : E3) * (w : E3)).im ^ 2 =
      ((z : E3).re ^ 2 + (z : E3).im ^ 2) * ((w : E3).re ^ 2 + (w : E3).im ^ 2) := by
    change ((z : E3).re * (w : E3).re - (z : E3).im * (w : E3).im) ^ 2 +
      ((z : E3).re * (w : E3).im + (z : E3).im * (w : E3).re) ^ 2 = _
    ring
  have hz : (z : E3).re ^ 2 + (z : E3).im ^ 2 ≠ 0 := by
    apply q3_sq_add_sq_ne_zero; by_contra h; push Not at h; exact z.ne_zero (E3.ext h.1 h.2)
  have hw : (w : E3).re ^ 2 + (w : E3).im ^ 2 ≠ 0 := by
    apply q3_sq_add_sq_ne_zero; by_contra h; push Not at h; exact w.ne_zero (E3.ext h.1 h.2)
  have hez : Even ((z : E3).re ^ 2 + (z : E3).im ^ 2).valuation := by
    apply q3_sq_add_sq_valuation_even; by_contra h; push Not at h; exact z.ne_zero (E3.ext h.1 h.2)
  have hew : Even ((w : E3).re ^ 2 + (w : E3).im ^ 2).valuation := by
    apply q3_sq_add_sq_valuation_even; by_contra h; push Not at h; exact w.ne_zero (E3.ext h.1 h.2)
  dsimp [valE3]
  rw [hns_mul, Padic.valuation_mul hz hw]
  obtain ⟨mz, hmz⟩ := hez
  obtain ⟨mw, hmw⟩ := hew
  omega

private lemma norm_scaled_re_im (z : E3ˣ) :
    ‖(3 : Q3) ^ (-valE3 z) * (z : E3).re‖ ≤ 1 ∧
    ‖(3 : Q3) ^ (-valE3 z) * (z : E3).im‖ ≤ 1 ∧
    (‖(3 : Q3) ^ (-valE3 z) * (z : E3).re‖ = 1 ∨
     ‖(3 : Q3) ^ (-valE3 z) * (z : E3).im‖ = 1) := by
  have hz : (z : E3).re ^ 2 + (z : E3).im ^ 2 ≠ 0 := by
    apply q3_sq_add_sq_ne_zero; by_contra h; push Not at h; exact z.ne_zero (E3.ext h.1 h.2)
  have hez : Even ((z : E3).re ^ 2 + (z : E3).im ^ 2).valuation := by
    apply q3_sq_add_sq_valuation_even; by_contra h; push Not at h; exact z.ne_zero (E3.ext h.1 h.2)
  obtain ⟨m, hm⟩ := hez
  have hval : valE3 z = m := by dsimp [valE3]; omega
  have hnorm : max ‖(z : E3).re‖ ‖(z : E3).im‖ = (3 : ℝ) ^ (-m) := by
    have hsq := q3_sq_add_sq_norm (z : E3).re (z : E3).im
    rw [Padic.norm_eq_zpow_neg_valuation hz, hm] at hsq
    norm_cast at hsq
    have hsq' : max ‖(z : E3).re‖ ‖(z : E3).im‖ ^ 2 = ((3 : ℝ) ^ (-m)) ^ 2 := by
      rw [← hsq, ← zpow_natCast, ← zpow_mul]
      congr 1; omega
    have hnn1 : 0 ≤ max ‖(z : E3).re‖ ‖(z : E3).im‖ := le_max_of_le_left (norm_nonneg _)
    have hnn2 : 0 ≤ (3 : ℝ) ^ (-m) := zpow_nonneg (by norm_num) _
    nlinarith [sq_nonneg (max ‖(z : E3).re‖ ‖(z : E3).im‖ - (3 : ℝ) ^ (-m))]
  have h3norm : ‖(3 : Q3) ^ (-valE3 z)‖ = (3 : ℝ) ^ m := by
    rw [hval, norm_zpow, norm_three_Q3, inv_zpow, zpow_neg, inv_inv]
  have hmax1 : max ‖(3 : Q3) ^ (-valE3 z) * (z : E3).re‖
      ‖(3 : Q3) ^ (-valE3 z) * (z : E3).im‖ = 1 := by
    rw [norm_mul, norm_mul, h3norm, ← mul_max_of_nonneg _ _ (zpow_nonneg (by norm_num) m),
      hnorm, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  refine ⟨le_trans (le_max_left _ _) (le_of_eq hmax1),
    le_trans (le_max_right _ _) (le_of_eq hmax1), ?_⟩
  rcases max_choice ‖(3 : Q3) ^ (-valE3 z) * (z : E3).re‖
      ‖(3 : Q3) ^ (-valE3 z) * (z : E3).im‖ with hL | hR
  · left; rw [← hL, hmax1]
  · right; rw [← hR, hmax1]

private noncomputable def scaledRe (z : E3ˣ) : Z3 :=
  ⟨(3 : Q3) ^ (-valE3 z) * (z : E3).re, (norm_scaled_re_im z).1⟩

private noncomputable def scaledIm (z : E3ˣ) : Z3 :=
  ⟨(3 : Q3) ^ (-valE3 z) * (z : E3).im, (norm_scaled_re_im z).2.1⟩

private noncomputable def chiE3 : E3ˣ →* ℂˣ where
  toFun z := psiU9 (PadicInt.toZMod (scaledRe z)) (PadicInt.toZMod (scaledIm z))
  map_one' := by
    have h0 : valE3 (1 : E3ˣ) = 0 := by
      dsimp [valE3]
      rw [E3_one_re, E3_one_im]
      simp
    have hre1 : scaledRe (1 : E3ˣ) = 1 := by
      apply Subtype.ext; change (3 : Q3) ^ (-valE3 1) * (1 : E3).re = 1
      rw [h0, E3_one_re]; simp
    have him0 : scaledIm (1 : E3ˣ) = 0 := by
      apply Subtype.ext; change (3 : Q3) ^ (-valE3 1) * (1 : E3).im = 0
      rw [E3_one_im, mul_zero]
    rw [hre1, him0, map_one, map_zero]
    simp [psiU9, psiU9Idx, iPow]
  map_mul' z w := by
    have hre : scaledRe (z * w) = scaledRe z * scaledRe w - scaledIm z * scaledIm w := by
      apply Subtype.ext
      change (3 : Q3) ^ (-valE3 (z * w)) *
          ((z : E3).re * (w : E3).re - (z : E3).im * (w : E3).im) =
        ((3 : Q3) ^ (-valE3 z) * (z : E3).re) * ((3 : Q3) ^ (-valE3 w) * (w : E3).re) -
        ((3 : Q3) ^ (-valE3 z) * (z : E3).im) * ((3 : Q3) ^ (-valE3 w) * (w : E3).im)
      rw [valE3_mul, neg_add, zpow_add₀ (by norm_num : (3 : Q3) ≠ 0)]
      ring
    have him : scaledIm (z * w) = scaledRe z * scaledIm w + scaledIm z * scaledRe w := by
      apply Subtype.ext
      change (3 : Q3) ^ (-valE3 (z * w)) *
          ((z : E3).re * (w : E3).im + (z : E3).im * (w : E3).re) =
        ((3 : Q3) ^ (-valE3 z) * (z : E3).re) * ((3 : Q3) ^ (-valE3 w) * (w : E3).im) +
        ((3 : Q3) ^ (-valE3 z) * (z : E3).im) * ((3 : Q3) ^ (-valE3 w) * (w : E3).re)
      rw [valE3_mul, neg_add, zpow_add₀ (by norm_num : (3 : Q3) ≠ 0)]
      ring
    rw [hre, him, map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
    have hnz : ∀ (u v : Z3), (‖(u : Q3)‖ = 1 ∨ ‖(v : Q3)‖ = 1) →
        PadicInt.toZMod u ≠ 0 ∨ PadicInt.toZMod v ≠ 0 := fun u v h => by
      rcases h with hu | hv
      · left; intro hz
        have hmem : u ∈ IsLocalRing.maximalIdeal Z3 := by
          rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hz
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
        exact hmem hu
      · right; intro hz
        have hmem : v ∈ IsLocalRing.maximalIdeal Z3 := by
          rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hz
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
        exact hmem hv
    exact psiU9_mul _ _ _ _ (hnz (scaledRe z) (scaledIm z) (norm_scaled_re_im z).2.2)
      (hnz (scaledRe w) (scaledIm w) (norm_scaled_re_im w).2.2)

private lemma chiE3_apply (z : E3ˣ) :
    chiE3 z = psiU9 (PadicInt.toZMod (scaledRe z)) (PadicInt.toZMod (scaledIm z)) :=
  rfl

-- Open compact subgroup `K0 = { z : E3ˣ | ‖z.re - 1‖ < 1 ∧ ‖z.im‖ < 1 }`
private noncomputable def K0 : Subgroup E3ˣ where
  carrier := { z : E3ˣ | ‖(z : E3).re - 1‖ < 1 ∧ ‖(z : E3).im‖ < 1 }
  one_mem' := by
    change ‖((1 : E3ˣ) : E3).re - 1‖ < 1 ∧ ‖((1 : E3ˣ) : E3).im‖ < 1
    rw [Units.val_one, E3_one_re, E3_one_im]
    simp
  mul_mem' {z w} hz hw := by
    have hzre : ‖(z : E3).re‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ((z : E3).re - 1) 1
      simpa using le_trans this (max_le (le_of_lt hz.1) (by simp))
    have hwre : ‖(w : E3).re‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ((w : E3).re - 1) 1
      simpa using le_trans this (max_le (le_of_lt hw.1) (by simp))
    constructor
    · change ‖(z : E3).re * (w : E3).re - (z : E3).im * (w : E3).im - 1‖ < 1
      have hid : (z : E3).re * (w : E3).re - (z : E3).im * (w : E3).im - 1 =
          (((z : E3).re - 1) * (w : E3).re + ((w : E3).re - 1)) +
          (-((z : E3).im * (w : E3).im)) := by ring
      rw [hid]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hw.1)
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hwre) hz.1
      · rw [norm_neg, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (le_of_lt hw.2)) hz.2
    · change ‖(z : E3).re * (w : E3).im + (z : E3).im * (w : E3).re‖ < 1
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hzre) hw.2
      · rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hwre) hz.2
  inv_mem' {z} hz := by
    have hzre1 : ‖(z : E3).re‖ = 1 := by
      have := Padic.norm_eq_of_norm_sub_lt_right (z1 := (z : E3).re) (z2 := 1) (by simpa using hz.1)
      simpa using this
    have hns : ‖(z : E3).re ^ 2 + (z : E3).im ^ 2‖ = 1 := by
      rw [q3_sq_add_sq_norm, max_eq_left (by rw [hzre1]; exact le_of_lt hz.2), hzre1, one_pow]
    have hns_sub : ‖(z : E3).re ^ 2 + (z : E3).im ^ 2 - 1‖ < 1 := by
      have hid : (z : E3).re ^ 2 + (z : E3).im ^ 2 - 1 =
          ((z : E3).re - 1) * ((z : E3).re + 1) + (z : E3).im ^ 2 := by ring
      rw [hid]
      have hre1 : ‖(z : E3).re + 1‖ ≤ 1 :=
        le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (le_of_eq hzre1) (by simp))
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hre1) hz.1
      · rw [norm_pow, sq]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz.2 (le_of_lt hz.2)
    have hns0 : (z : E3).re ^ 2 + (z : E3).im ^ 2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hns; norm_num at hns
    constructor
    · change ‖((z⁻¹ : E3ˣ) : E3).re - 1‖ < 1
      rw [Units.val_inv_eq_inv_val]
      change ‖(z : E3).re / ((z : E3).re ^ 2 + (z : E3).im ^ 2) - 1‖ < 1
      have hid : (z : E3).re / ((z : E3).re ^ 2 + (z : E3).im ^ 2) - 1 =
          (((z : E3).re - 1) - ((z : E3).re ^ 2 + (z : E3).im ^ 2 - 1)) /
            ((z : E3).re ^ 2 + (z : E3).im ^ 2) := by
        field_simp [hns0]; ring
      rw [hid, norm_div, hns, div_one, sub_eq_add_neg]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt hz.1 (by rw [norm_neg]; exact hns_sub))
    · change ‖((z⁻¹ : E3ˣ) : E3).im‖ < 1
      rw [Units.val_inv_eq_inv_val]
      change ‖-(z : E3).im / ((z : E3).re ^ 2 + (z : E3).im ^ 2)‖ < 1
      rw [norm_div, norm_neg, hns, div_one]
      exact hz.2

private lemma isQuasiChar_chiE3 : IsQuasiChar chiE3 := by
  refine ⟨K0, ?_, ?_, ?_⟩
  · have h1 : IsOpen { z : E3ˣ | ‖(z : E3).re - 1‖ < 1 } :=
      isOpen_lt
        (continuous_norm.comp ((E3.continuous_re.comp Units.continuous_val).sub continuous_const))
        continuous_const
    have h2 : IsOpen { z : E3ˣ | ‖(z : E3).im‖ < 1 } :=
      isOpen_lt (continuous_norm.comp (E3.continuous_im.comp Units.continuous_val)) continuous_const
    exact h1.inter h2
  · let S : Set (Z3 × Z3) := { p | ‖(p.1 : Q3) - 1‖ ≤ (3 : ℝ)⁻¹ ∧ ‖(p.2 : Q3)‖ ≤ (3 : ℝ)⁻¹ }
    have hS_closed : IsClosed S :=
      (isClosed_le
        (continuous_norm.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
        continuous_const).inter
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const)
    have hS_compact : IsCompact S := hS_closed.isCompact
    have hns_pos : ∀ p ∈ S, (p.1 : Q3) ^ 2 + (p.2 : Q3) ^ 2 ≠ 0 := fun p hp => by
      apply q3_sq_add_sq_ne_zero; left
      intro h0
      have hp1 : ‖(p.1 : Q3) - 1‖ ≤ (3 : ℝ)⁻¹ := hp.1
      rw [h0, zero_sub, norm_neg, norm_one] at hp1
      linarith
    let toU : S → E3ˣ := fun p =>
      Units.mk0 ⟨(p.1.1 : Q3), (p.1.2 : Q3)⟩ (fun h => by
        have hre : (p.1.1 : Q3) = 0 := congrArg E3.re h
        have h1 : ‖(p.1.1 : Q3) - 1‖ ≤ (3 : ℝ)⁻¹ := p.2.1
        rw [hre, zero_sub, norm_neg, norm_one] at h1
        linarith)
    have hcont : Continuous toU := by
      rw [Units.continuous_iff]
      have hfst : Continuous (fun p : S => (p.1.1 : Q3)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hsnd : Continuous (fun p : S => (p.1.2 : Q3)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hval : Continuous (fun p : S => (toU p).val) :=
        E3.continuous_mk hfst hsnd
      have hinv : Continuous (fun p : S => ((toU p)⁻¹).val) := by
        have hdenom : Continuous (fun p : S => (p.1.1 : Q3) ^ 2 + (p.1.2 : Q3) ^ 2) :=
          (hfst.pow 2).add (hsnd.pow 2)
        have hinv_eq : (fun p : S => ((toU p)⁻¹).val) =
            (fun p : S => E3.mk ((p.1.1 : Q3) / ((p.1.1 : Q3) ^ 2 + (p.1.2 : Q3) ^ 2))
              (-(p.1.2 : Q3) / ((p.1.1 : Q3) ^ 2 + (p.1.2 : Q3) ^ 2))) := by
          funext p
          rw [Units.val_inv_eq_inv_val]
          rfl
        rw [hinv_eq]
        exact E3.continuous_mk
          (hfst.div hdenom (fun p => hns_pos p.1 p.2))
          (hsnd.neg.div hdenom (fun p => hns_pos p.1 p.2))
      exact ⟨hval, hinv⟩
    have hrange : Set.range toU = (K0 : Set E3ˣ) := by
      ext z
      constructor
      · rintro ⟨⟨⟨u, w⟩, hu, hw⟩, rfl⟩
        exact ⟨lt_of_le_of_lt hu (by norm_num), lt_of_le_of_lt hw (by norm_num)⟩
      · rintro ⟨hz1, hz2⟩
        have hlt_le : ∀ x : Q3, ‖x‖ < 1 → ‖x‖ ≤ (3 : ℝ)⁻¹ := fun x hx => by
          by_cases hx0 : x = 0
          · simp [hx0]
          · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
            norm_cast at hx ⊢
            have hv : 0 < x.valuation := by
              by_contra hle; push Not at hle
              have : (1 : ℝ) ≤ (3 : ℝ) ^ (-x.valuation) :=
                one_le_zpow₀ (by norm_num) (by omega)
              linarith
            have : (3 : ℝ) ^ (-x.valuation) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            simpa [zpow_neg_one] using this
        have hre_le : ‖(z : E3).re‖ ≤ 1 := by
          have := IsUltrametricDist.norm_add_le_max ((z : E3).re - 1) 1
          simpa using le_trans this (max_le (le_of_lt hz1) (by simp))
        refine ⟨⟨⟨⟨(z : E3).re, hre_le⟩, ⟨(z : E3).im, le_of_lt hz2⟩⟩,
          hlt_le _ hz1, hlt_le _ hz2⟩, ?_⟩
        apply Units.ext; rfl
    rw [← hrange, ← Set.image_univ]
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
    exact isCompact_univ.image hcont
  · intro z hz
    have hzre1 : ‖(z : E3).re‖ = 1 := by
      have := Padic.norm_eq_of_norm_sub_lt_right (z1 := (z : E3).re) (z2 := 1) (by simpa using hz.1)
      simpa using this
    have hns : ‖(z : E3).re ^ 2 + (z : E3).im ^ 2‖ = 1 := by
      rw [q3_sq_add_sq_norm, max_eq_left (by rw [hzre1]; exact le_of_lt hz.2), hzre1, one_pow]
    have hns0 : (z : E3).re ^ 2 + (z : E3).im ^ 2 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hns; norm_num at hns
    have hval0 : valE3 z = 0 := by
      rw [Padic.norm_eq_zpow_neg_valuation hns0] at hns
      norm_cast at hns
      have hv : ((z : E3).re ^ 2 + (z : E3).im ^ 2).valuation = 0 := by
        have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)).mp
          (hns.trans (zpow_zero (3 : ℝ)).symm)
        omega
      dsimp [valE3]; rw [hv]; rfl
    rw [chiE3_apply]
    have hre_mod : PadicInt.toZMod (scaledRe z) = 1 := by
      have hsub : scaledRe z - 1 ∈ IsLocalRing.maximalIdeal Z3 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
        have hlt : ‖scaledRe z - 1‖ < 1 := by
          change ‖(3 : Q3) ^ (-valE3 z) * (z : E3).re - 1‖ < 1
          simpa [hval0] using hz.1
        exact ne_of_lt hlt
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hsub
      exact hsub
    have him_mod : PadicInt.toZMod (scaledIm z) = 0 := by
      have hmem : scaledIm z ∈ IsLocalRing.maximalIdeal Z3 := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
        have hlt : ‖scaledIm z‖ < 1 := by
          change ‖(3 : Q3) ^ (-valE3 z) * (z : E3).im‖ < 1
          simpa [hval0] using hz.2
        exact ne_of_lt hlt
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
      exact hmem
    rw [hre_mod, him_mod]
    simp [psiU9, psiU9Idx, iPow]

-- ---- Disproof of Q2 ----

private lemma not_Q2 : ¬ Q2 := by
  intro hQ2
  obtain ⟨ω, _, hω⟩ := hQ2 Q3 3 v3 isNonArchLocalField_Q3 H3 isAlgebraicTorus_H3
    E3ˣ ptsHomeo isPointsModel_ptsHomeo 1 (fun _ => normCharH3) (by norm_num)
    isCharBasis_normCharH3 chiE3 isQuasiChar_chiE3
  let zI : E3ˣ := Units.mk E3.i (-E3.i)
    (by rw [mul_neg, i_mul_i, neg_neg]) (by rw [neg_mul, i_mul_i, neg_neg])
  have hvalI : evalChar ptsHomeo normCharH3 zI = 1 := by
    apply Units.ext
    rw [evalChar_normCharH3]
    change (0 : Q3) ^ 2 + (1 : Q3) ^ 2 = 1
    norm_num
  have hchiI : chiE3 zI = -1 := by
    have hv0 : valE3 zI = 0 := by
      dsimp [valE3]
      have h1 : ((zI : E3).re ^ 2 + (zI : E3).im ^ 2) = 1 := by
        change (0 : Q3) ^ 2 + 1 ^ 2 = 1; norm_num
      rw [h1]; simp
    rw [chiE3_apply]
    have hre0 : scaledRe zI = 0 := by
      apply Subtype.ext; change (3 : Q3) ^ (-valE3 zI) * 0 = 0; simp
    have him1 : scaledIm zI = 1 := by
      apply Subtype.ext; change (3 : Q3) ^ (-valE3 zI) * 1 = 1; simp [hv0]
    rw [hre0, him1, map_zero, map_one]
    simp [psiU9, psiU9Idx, iPow]
  have hspec := hω zI
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hvalI, map_one,
    hchiI] at hspec
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  exact hne (congrArg Units.val hspec)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155460.main) :=
  not_or.mpr ⟨not_Q1, not_Q2⟩
